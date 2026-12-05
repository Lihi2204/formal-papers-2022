module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v1),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.FiniteDiff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multivariate Constructive Numerical Derivatives on Stratified Grids

Recursive tensor-product finite-difference stencils, block-transport equivariance, polynomial
exactness, and $O(k^{-(r - |\alpha|)})$ error bounds on $[0, 1]^s$ for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v1`), under
standard Lean axioms:

- Node count $l_{r,\alpha} = \prod_{i=0}^{|\alpha|_0 - 1} (r - i)$, constructive recursive
  block-localized tensor-product stencil `numDerivStencil`, and numerical derivative operator
  $\widehat{D}^\alpha_k f(c)$ (`lemma:num_deriv2`, `eq:deriv`, `paper.tex:752-775`, `1945-2075`).
- Stencil grid membership, locality $\|c - c^{(q)}\|_\infty \le (r - 1) / k$, inactive coordinate
  invariance, factorization of weights in $\mathcal{W}_r$, and interior block-transport
  equivariance (`paper.tex:758-766`).
- Uniform error bound $|\widehat{D}^\alpha_k f(c) - D^\alpha f(c)| \le C_{|\alpha|, s} \|f\|_r
  k^{-(r - |\alpha|)}$ and exactness when $\|f\|_r = 0$ (`paper.tex:767-773`).

## Main declarations

- `Papers.«arxiv-2210.01554».numDerivNodeCount`, `Papers.«arxiv-2210.01554».numDerivStencil`,
  `Papers.«arxiv-2210.01554».numDerivCube`, `Papers.«arxiv-2210.01554».numDerivErrorConst`,
  `Papers.«arxiv-2210.01554».numDerivStencil_snd_mem_gridFinset`,
  `Papers.«arxiv-2210.01554».numDerivStencil_snd_dist_le`,
  `Papers.«arxiv-2210.01554».numDerivStencil_snd_eq_of_apply_eq_zero`,
  `Papers.«arxiv-2210.01554».numDerivStencil_fst_eq_prod_weightAlphabet`,
  `Papers.«arxiv-2210.01554».numDerivStencil_block_invariant`,
  `Papers.«arxiv-2210.01554».abs_numDerivCube_sub_partialDerivCube_le`,
  `Papers.«arxiv-2210.01554».numDerivCube_eq_partialDerivCube_of_crNorm_eq_zero`.

## Source correspondence

- `paper.tex:752-785` (`\label{lemma:num_deriv2}`, `\label{eq:deriv}`) and
  `paper.tex:1945-2075` (`\label{app:p-lemma:num_deriv2}`).
- Condition (3) of `lemma:num_deriv2` (`paper.tex:761`) is jointly unsatisfiable with
  Condition (1) (`paper.tex:759`) when $r \ge 3$, $s \ge 2$, $|\alpha|_0 \ge 2$, and $k \ge r$;
  the constructive tensor-product stencil `numDerivStencil` satisfies Conditions (1)–(2) and all
  conclusions of `lemma:num_deriv2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Recursive Tensor-Product Stencil and Geometric Properties -/

section MultivariateStencil

private def supportFinset {s : ℕ} (α : MultiIndex s) : Finset (Fin s) :=
  Finset.univ.filter fun i : Fin s ↦ α i ≠ 0

private lemma card_supportFinset {s : ℕ} (α : MultiIndex s) :
    (supportFinset α).card = supportCard α := by
  rw [supportFinset, supportCard_def]

private lemma supportCard_update_zero {s : ℕ} {α : MultiIndex s} {p : Fin s} (hp : α p ≠ 0) :
    supportCard (Function.update α p 0) + 1 = supportCard α := by
  have hfilt : supportFinset (Function.update α p 0) = (supportFinset α).erase p := by
    ext i
    simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  have hmem : p ∈ supportFinset α := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  rw [← card_supportFinset, hfilt, Finset.card_erase_add_one hmem, card_supportFinset]

private lemma degree_update_zero_add {s : ℕ} (α : MultiIndex s) (p : Fin s) :
    MultiIndex.degree (Function.update α p 0) + α p = α.degree := by
  have heq : (Function.update α p 0 : MultiIndex s) + Pi.single p (α p) = α := by
    ext i
    by_cases hip : i = p
    · subst hip; simp
    · simp [hip]
  have hdeg := congrArg MultiIndex.degree heq
  simpa only [MultiIndex.degree_add, MultiIndex.degree_single] using hdeg

private lemma range_prod_split (r n : ℕ) :
    ∏ i ∈ Finset.range (n + 1), (r - i) = (r - n) * ∏ i ∈ Finset.range n, (r - i) := by
  rw [Finset.prod_range_succ, Nat.mul_comm]

private def numDerivStencilAux {s : ℕ} : (n r k : ℕ) → (c : Fin s → ℝ) → (α : MultiIndex s) →
    Fin (∏ i ∈ Finset.range n, (r - i)) → ℝ × (Fin s → ℝ)
  | 0, _, _, c, _, _ => (1, c)
  | n + 1, r, k, c, α, q =>
    if hsupp : (supportFinset α).Nonempty then
      let p : Fin s := (supportFinset α).max' hsupp
      let α' : MultiIndex s := Function.update α p 0
      let l : ℕ := r - α'.degree
      let m : ℤ := gridCoordIdx k (c p)
      let pair := finProdFinEquiv.symm (Fin.cast (range_prod_split r n) q)
      let t : Fin (r - n) := pair.1
      let q' : Fin (∏ i ∈ Finset.range n, (r - i)) := pair.2
      if ht : t.1 < l then
        let κ : Fin l → ℤ := canonicalShift r k l m
        let w1 : ℝ := fdWeights (fun i ↦ (κ i : ℝ)) (α p) ⟨t.1, ht⟩
        let c1 : Fin s → ℝ :=
          Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))
        let recPair := numDerivStencilAux n r k c1 α' q'
        (w1 * recPair.1, recPair.2)
      else
        (0, c)
    else
      (0, c)

private lemma numDerivStencilAux_succ_of_nonempty {s n r k : ℕ} (c : Fin s → ℝ) (α : MultiIndex s)
    (hne : (supportFinset α).Nonempty) (q : Fin (∏ i ∈ Finset.range (n + 1), (r - i))) :
    numDerivStencilAux (n + 1) r k c α q =
      let p : Fin s := (supportFinset α).max' hne
      let α' : MultiIndex s := Function.update α p 0
      let l : ℕ := r - α'.degree
      let m : ℤ := gridCoordIdx k (c p)
      let pair := finProdFinEquiv.symm (Fin.cast (range_prod_split r n) q)
      let t : Fin (r - n) := pair.1
      let q' : Fin (∏ i ∈ Finset.range n, (r - i)) := pair.2
      if ht : t.1 < l then
        let κ : Fin l → ℤ := canonicalShift r k l m
        let w1 : ℝ := fdWeights (fun i ↦ (κ i : ℝ)) (α p) ⟨t.1, ht⟩
        let c1 : Fin s → ℝ :=
          Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))
        let recPair := numDerivStencilAux n r k c1 α' q'
        (w1 * recPair.1, recPair.2)
      else
        (0, c) := by
  conv_lhs => unfold numDerivStencilAux
  split_ifs
  rfl

/-- Total number of stencil nodes $l_{r,\alpha} := \prod_{i=0}^{|\alpha|_0 - 1} (r - i)$
(`paper.tex:756`). -/
def numDerivNodeCount {s : ℕ} (r : ℕ) (α : MultiIndex s) : ℕ :=
  ∏ i ∈ Finset.range (supportCard α), (r - i)

theorem numDerivNodeCount_def {s : ℕ} (r : ℕ) (α : MultiIndex s) :
    numDerivNodeCount r α = ∏ i ∈ Finset.range (supportCard α), (r - i) := by
  rw [numDerivNodeCount]

/-- Constructive tensor-product finite-difference stencil $(w_q, c^{(q)})_{q=0}^{l_{r,\alpha}-1}$
at grid point $c \in \mathfrak{C}_{0,k}$ for multi-index $\alpha$
(`eq:deriv`, `paper.tex:756-774`). -/
def numDerivStencil {s : ℕ} (r k : ℕ) (c : Fin s → ℝ) (α : MultiIndex s) :
    Fin (numDerivNodeCount r α) → ℝ × (Fin s → ℝ) :=
  numDerivStencilAux (supportCard α) r k c α

/-- Multivariate numerical derivative estimator
$\widehat{D}^\alpha_k f(c) := k^{|\alpha|} \sum_{q=0}^{l_{r,\alpha}-1} w_q f(c^{(q)})$
(`eq:deriv`, `paper.tex:771-773`). -/
def numDerivCube {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) (α : MultiIndex s) : ℝ :=
  ((k : ℝ) ^ α.degree) *
    ∑ q : Fin (numDerivNodeCount r α),
      (numDerivStencil r k c α q).1 * f (numDerivStencil r k c α q).2

theorem numDerivCube_def {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ)
    (α : MultiIndex s) :
    numDerivCube r k f c α =
      ((k : ℝ) ^ α.degree) *
        ∑ q : Fin (numDerivNodeCount r α),
          (numDerivStencil r k c α q).1 * f (numDerivStencil r k c α q).2 := by
  rw [numDerivCube]

private lemma numDerivCube_eq_aux {s : ℕ} (n r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (c : Fin s → ℝ) (α : MultiIndex s) (hsupp : supportCard α = n) :
    numDerivCube r k f c α =
      ((k : ℝ) ^ α.degree) *
        ∑ q : Fin (∏ i ∈ Finset.range n, (r - i)),
          (numDerivStencilAux n r k c α q).1 * f (numDerivStencilAux n r k c α q).2 := by
  subst hsupp
  rfl

@[simp, grind =]
theorem numDerivCube_zero {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    numDerivCube r k f c 0 = f c := by
  rw [numDerivCube_eq_aux 0 r k f c 0 supportCard_zero]
  have h1 : ∏ i ∈ Finset.range 0, (r - i) = 1 := rfl
  rw [← Equiv.sum_comp (finCongr h1.symm)]
  simp [numDerivStencilAux]

private lemma numDerivStencilAux_props {s : ℕ} :
    ∀ (n r k : ℕ) {c : Fin s → ℝ} {α : MultiIndex s},
      2 ≤ r → r ≤ k → c ∈ gridFinset s 0 k →
      supportCard α = n → α.degree < r →
      ∀ (q : Fin (∏ i ∈ Finset.range n, (r - i))),
      (numDerivStencilAux n r k c α q).2 ∈ gridFinset s 0 k ∧
      (∀ i : Fin s, |c i - (numDerivStencilAux n r k c α q).2 i| ≤ ((r : ℝ) - 1) / (k : ℝ)) ∧
      (∀ i : Fin s, α i = 0 → (numDerivStencilAux n r k c α q).2 i = c i) ∧
      ∃ w : Fin n → ℝ, (∀ i : Fin n, w i ∈ weightAlphabet r) ∧
        (numDerivStencilAux n r k c α q).1 = ∏ i : Fin n, w i
  | 0, r, k, c, α, hr, _, hc, _, _, q => by
    refine ⟨hc, fun i ↦ ?_, fun _ _ ↦ rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by
      simp [numDerivStencilAux]⟩
    simp only [numDerivStencilAux, sub_self, abs_zero]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ r))) (Nat.cast_nonneg k)
  | n + 1, r, k, c, α, hr, hrk, hc, hsupp, hdeg, q => by
    have hk_pos : 0 < k := by omega
    have hne : (supportFinset α).Nonempty :=
      Finset.card_pos.mp (by rw [card_supportFinset, hsupp]; omega)
    rw [numDerivStencilAux_succ_of_nonempty c α hne q]
    dsimp only
    set p : Fin s := (supportFinset α).max' hne
    set α' : MultiIndex s := Function.update α p 0
    set l : ℕ := r - α'.degree
    set m : ℤ := gridCoordIdx k (c p)
    set pair := finProdFinEquiv.symm (Fin.cast (range_prod_split r n) q)
    set t : Fin (r - n) := pair.1
    set q' : Fin (∏ i ∈ Finset.range n, (r - i)) := pair.2
    have hp_ne : α p ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem (supportFinset α) hne)).2
    have hsupp' : supportCard α' = n := by
      have h1 := supportCard_update_zero hp_ne
      change supportCard α' + 1 = supportCard α at h1
      omega
    have hdeg_eq : α'.degree + α p = α.degree := degree_update_zero_add α p
    have hl2 : 2 ≤ l := by omega
    have hlr : l ≤ r := by omega
    have ha1 : 1 ≤ α p := Nat.pos_of_ne_zero hp_ne
    have hal : α p < l := by omega
    have hm_bds := gridCoordIdx_mem_Ico hk_pos hc p
    have hκ_mem : canonicalShift r k l m ∈ intShiftFinset l :=
      canonicalShift_mem_intShiftFinset hl2 hlr hrk hm_bds.1 hm_bds.2
    split_ifs with ht
    · dsimp only
      set idx : Fin l := ⟨t.1, ht⟩
      set δ : ℤ := canonicalShift r k l m idx
      set w1 : ℝ := fdWeights (fun i ↦ (canonicalShift r k l m i : ℝ)) (α p) idx
      set c1 : Fin s → ℝ := Function.update c p (c p + (δ : ℝ) / (k : ℝ))
      have hc1 : c1 ∈ gridFinset s 0 k := by
        have hδ_bds := canonicalShift_grid_bounds hl2 hlr hrk hm_bds.1 hm_bds.2 idx
        let j : Fin s → ℤ := fun i ↦ gridCoordIdx k (c i)
        have hj_eq : gridPoint k j = c := gridPoint_gridCoordIdx_of_mem hk_pos hc
        have hc1_eq : c1 = gridPoint k (Function.update j p (j p + δ)) := by
          rw [gridPoint_update_eq_add hk_pos j p δ, hj_eq]
        rw [hc1_eq, mem_gridFinset_iff]
        refine ⟨Function.update j p (j p + δ), ?_, rfl⟩
        rw [mem_gridIndexFinset_iff]
        intro i
        by_cases hip : i = p
        · subst hip
          simp only [Function.update_self, Nat.cast_zero, neg_zero, add_zero]
          exact hδ_bds
        · simp only [Function.update_of_ne hip, Nat.cast_zero, neg_zero, add_zero]
          exact gridCoordIdx_mem_Ico hk_pos hc i
      obtain ⟨ih_mem, ih_dist, ih_zero, w', hw'_mem, hw'_prod⟩ :=
        numDerivStencilAux_props n r k hr hrk hc1 hsupp' (by omega) q'
      have hα'p : α' p = 0 := Function.update_self p 0 α
      have hrec_p : (numDerivStencilAux n r k c1 α' q').2 p = c1 p := ih_zero p hα'p
      refine ⟨ih_mem, fun i ↦ ?_, fun i hi ↦ ?_, Fin.cons w1 w', fun i ↦ ?_, ?_⟩
      · by_cases hip : i = p
        · subst hip
          rw [hrec_p]
          simp only [c1, Function.update_self, sub_add_cancel_left, abs_neg, abs_div,
            Nat.abs_cast]
          have hδ_abs : |(δ : ℝ)| ≤ (r : ℝ) - 1 := by
            have hb := (mem_intShiftFinset_iff.mp hκ_mem).1 idx
            have hb1 : -((r : ℤ) - 1) ≤ δ := by omega
            have hb2 : δ ≤ (r : ℤ) - 1 := by omega
            rw [abs_le]
            exact ⟨by exact_mod_cast hb1, by exact_mod_cast hb2⟩
          exact div_le_div_of_nonneg_right hδ_abs (Nat.cast_nonneg k)
        · have hc1_i : c1 i = c i := Function.update_of_ne hip _ _
          simpa only [hc1_i] using ih_dist i
      · have hip : i ≠ p := fun h ↦ hp_ne (h ▸ hi)
        have hα'i : α' i = 0 := by simp [α', hip, hi]
        rw [ih_zero i hα'i]
        exact Function.update_of_ne hip _ _
      · refine Fin.cases ?_ (fun j ↦ hw'_mem j) i
        exact fdWeights_mem_weightAlphabet hl2 hlr hκ_mem ha1 hal idx
      · rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hw'_prod]
    · have hzero_mem : (0 : ℝ) ∈ weightAlphabet r := by
        have ht_bound := t.2
        have hr3 : 3 ≤ r := by omega
        exact zero_mem_weightAlphabet_of_three_le hr3
      refine ⟨hc, fun i ↦ ?_, fun _ _ ↦ rfl, fun _ ↦ 0, fun _ ↦ hzero_mem, ?_⟩
      · simp only [sub_self, abs_zero]
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ r)))
          (Nat.cast_nonneg k)
      · simp

/-- Every stencil node $c^{(q)}$ lies in the grid $\mathfrak{C}_{0,k}$. -/
theorem numDerivStencil_snd_mem_gridFinset {r k s : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) {α : MultiIndex s} (hdeg : α.degree < r)
    (q : Fin (numDerivNodeCount r α)) :
    (numDerivStencil r k c α q).2 ∈ gridFinset s 0 k :=
  (numDerivStencilAux_props (supportCard α) r k hr hrk hc rfl hdeg q).1

/-- Locality bound $\|c - c^{(q)}\|_\infty \le (r - 1) / k$ (Condition (1) of `lemma:num_deriv2`,
`paper.tex:759`). -/
theorem numDerivStencil_snd_dist_le {r k s : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) {α : MultiIndex s} (hdeg : α.degree < r)
    (q : Fin (numDerivNodeCount r α)) (i : Fin s) :
    |c i - (numDerivStencil r k c α q).2 i| ≤ ((r : ℝ) - 1) / (k : ℝ) :=
  (numDerivStencilAux_props (supportCard α) r k hr hrk hc rfl hdeg q).2.1 i

/-- Inactive coordinates $\alpha_i = 0$ remain fixed: $c^{(q)}_i = c_i$
(Condition (2) of `lemma:num_deriv2`, `paper.tex:760`). -/
theorem numDerivStencil_snd_eq_of_apply_eq_zero {r k s : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) {α : MultiIndex s} (hdeg : α.degree < r)
    (q : Fin (numDerivNodeCount r α)) {i : Fin s} (hi : α i = 0) :
    (numDerivStencil r k c α q).2 i = c i :=
  (numDerivStencilAux_props (supportCard α) r k hr hrk hc rfl hdeg q).2.2.1 i hi

/-- Each stencil weight $w_q$ is a product of $|\alpha|_0$ elements of the $s$-independent
alphabet $\mathcal{W}_r$ (`paper.tex:765`). -/
theorem numDerivStencil_fst_eq_prod_weightAlphabet {r k s : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k) {α : MultiIndex s} (hdeg : α.degree < r)
    (q : Fin (numDerivNodeCount r α)) :
    ∃ w : Fin (supportCard α) → ℝ,
      (∀ i : Fin (supportCard α), w i ∈ weightAlphabet r) ∧
      (numDerivStencil r k c α q).1 = ∏ i : Fin (supportCard α), w i :=
  (numDerivStencilAux_props (supportCard α) r k hr hrk hc rfl hdeg q).2.2.2

private lemma numDerivStencilAux_block_invariant {s : ℕ} :
    ∀ (n r k₁ k₂ : ℕ) {c₁ c₂ : Fin s → ℝ} {α : MultiIndex s},
      2 ≤ r → r ≤ k₁ → r ≤ k₂ →
      c₁ ∈ gridFinset s 0 k₁ → c₂ ∈ gridFinset s 0 k₂ →
      supportCard α = n → α.degree < r →
      (∀ i : Fin s, α i ≠ 0 →
        r * ((gridCoordIdx k₁ (c₁ i)).toNat / r) + r ≤ k₁ ∧
        r * ((gridCoordIdx k₂ (c₂ i)).toNat / r) + r ≤ k₂ ∧
        (gridCoordIdx k₁ (c₁ i)).toNat % r = (gridCoordIdx k₂ (c₂ i)).toNat % r) →
      ∀ (q : Fin (∏ i ∈ Finset.range n, (r - i))),
      (numDerivStencilAux n r k₁ c₁ α q).1 = (numDerivStencilAux n r k₂ c₂ α q).1 ∧
      (k₁ : ℝ) • ((numDerivStencilAux n r k₁ c₁ α q).2 - c₁) =
        (k₂ : ℝ) • ((numDerivStencilAux n r k₂ c₂ α q).2 - c₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [numDerivStencilAux]
  | n + 1, r, k₁, k₂, c₁, c₂, α, hr, hrk₁, hrk₂, hc₁, hc₂, hsupp, hdeg, hblk, q => by
    have hk₁_pos : 0 < k₁ := by omega
    have hk₂_pos : 0 < k₂ := by omega
    have hne : (supportFinset α).Nonempty :=
      Finset.card_pos.mp (by rw [card_supportFinset, hsupp]; omega)
    rw [numDerivStencilAux_succ_of_nonempty c₁ α hne q,
      numDerivStencilAux_succ_of_nonempty c₂ α hne q]
    dsimp only
    set p : Fin s := (supportFinset α).max' hne
    set α' : MultiIndex s := Function.update α p 0
    set l : ℕ := r - α'.degree
    set pair := finProdFinEquiv.symm (Fin.cast (range_prod_split r n) q)
    set t : Fin (r - n) := pair.1
    set q' : Fin (∏ i ∈ Finset.range n, (r - i)) := pair.2
    have hp_ne : α p ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem (supportFinset α) hne)).2
    have hsupp' : supportCard α' = n := by
      have h1 := supportCard_update_zero hp_ne
      change supportCard α' + 1 = supportCard α at h1
      omega
    have hdeg_eq : α'.degree + α p = α.degree := degree_update_zero_add α p
    have hl2 : 2 ≤ l := by omega
    have hlr : l ≤ r := by omega
    have hblkp := hblk p hp_ne
    have hκ_eq : canonicalShift r k₁ l (gridCoordIdx k₁ (c₁ p)) =
        canonicalShift r k₂ l (gridCoordIdx k₂ (c₂ p)) := by
      rw [canonicalShift_of_block_le hblkp.1, canonicalShift_of_block_le hblkp.2.1, hblkp.2.2]
    split_ifs with ht
    · dsimp only
      set idx : Fin l := ⟨t.1, ht⟩
      set δ : ℤ := canonicalShift r k₁ l (gridCoordIdx k₁ (c₁ p)) idx
      have hδ_eq : canonicalShift r k₂ l (gridCoordIdx k₂ (c₂ p)) idx = δ := by
        rw [← hκ_eq]
      let c₁' : Fin s → ℝ := Function.update c₁ p (c₁ p + (δ : ℝ) / (k₁ : ℝ))
      let c₂' : Fin s → ℝ := Function.update c₂ p (c₂ p + (δ : ℝ) / (k₂ : ℝ))
      have hc₂'_rw : Function.update c₂ p
          (c₂ p + (canonicalShift r k₂ l (gridCoordIdx k₂ (c₂ p)) idx : ℝ) / (k₂ : ℝ)) = c₂' := by
        simp only [c₂', hδ_eq]
      rw [hc₂'_rw]
      have hstep : ∀ (k : ℕ), 0 < k → ∀ c : Fin s → ℝ, c ∈ gridFinset s 0 k →
          0 ≤ gridCoordIdx k (c p) + δ → gridCoordIdx k (c p) + δ < (k : ℤ) →
          Function.update c p (c p + (δ : ℝ) / (k : ℝ)) ∈ gridFinset s 0 k := by
        intro k hk_pos c hc hb0 hbk
        let j : Fin s → ℤ := fun i ↦ gridCoordIdx k (c i)
        have hj_eq : gridPoint k j = c := gridPoint_gridCoordIdx_of_mem hk_pos hc
        have hc'_eq : Function.update c p (c p + (δ : ℝ) / (k : ℝ)) =
            gridPoint k (Function.update j p (j p + δ)) := by
          rw [gridPoint_update_eq_add hk_pos j p δ, hj_eq]
        rw [hc'_eq, mem_gridFinset_iff]
        refine ⟨Function.update j p (j p + δ), ?_, rfl⟩
        rw [mem_gridIndexFinset_iff]
        intro i
        by_cases hip : i = p
        · subst hip
          simp only [Function.update_self, Nat.cast_zero, neg_zero, add_zero]
          exact ⟨hb0, hbk⟩
        · simp only [Function.update_of_ne hip, Nat.cast_zero, neg_zero, add_zero]
          exact gridCoordIdx_mem_Ico hk_pos hc i
      have hbds₁ := canonicalShift_grid_bounds hl2 hlr hrk₁
        (gridCoordIdx_mem_Ico hk₁_pos hc₁ p).1 (gridCoordIdx_mem_Ico hk₁_pos hc₁ p).2 idx
      have hbds₂ : 0 ≤ gridCoordIdx k₂ (c₂ p) + δ ∧ gridCoordIdx k₂ (c₂ p) + δ < (k₂ : ℤ) := by
        have := canonicalShift_grid_bounds hl2 hlr hrk₂
          (gridCoordIdx_mem_Ico hk₂_pos hc₂ p).1 (gridCoordIdx_mem_Ico hk₂_pos hc₂ p).2 idx
        rwa [hδ_eq] at this
      have hc₁' : c₁' ∈ gridFinset s 0 k₁ := hstep k₁ hk₁_pos c₁ hc₁ hbds₁.1 hbds₁.2
      have hc₂' : c₂' ∈ gridFinset s 0 k₂ := hstep k₂ hk₂_pos c₂ hc₂ hbds₂.1 hbds₂.2
      have hblk' : ∀ i : Fin s, α' i ≠ 0 →
          r * ((gridCoordIdx k₁ (c₁' i)).toNat / r) + r ≤ k₁ ∧
          r * ((gridCoordIdx k₂ (c₂' i)).toNat / r) + r ≤ k₂ ∧
          (gridCoordIdx k₁ (c₁' i)).toNat % r = (gridCoordIdx k₂ (c₂' i)).toNat % r := by
        intro i hi
        have hip : i ≠ p := fun h ↦ hi (by simp [α', h])
        have hαi : α i ≠ 0 := by
          simpa [α', hip] using hi
        have hc₁i : c₁' i = c₁ i := Function.update_of_ne hip _ _
        have hc₂i : c₂' i = c₂ i := Function.update_of_ne hip _ _
        simpa only [hc₁i, hc₂i] using hblk i hαi
      obtain ⟨ih_w, ih_shift⟩ :=
        numDerivStencilAux_block_invariant n r k₁ k₂ hr hrk₁ hrk₂ hc₁' hc₂' hsupp' (by omega)
          hblk' q'
      refine ⟨?_, ?_⟩
      · dsimp only [c₁', c₂'] at ih_w ⊢
        rw [hκ_eq, ih_w]
      · ext i
        have hi_eq := congrFun ih_shift i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi_eq ⊢
        by_cases hip : i = p
        · subst hip
          dsimp only [c₁', c₂'] at hi_eq ⊢
          rw [Function.update_self, Function.update_self] at hi_eq
          have hk₁_ne : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁_pos.ne'
          have hk₂_ne : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂_pos.ne'
          have h1 : (k₁ : ℝ) * ((numDerivStencilAux n r k₁ c₁' α' q').2 p -
              (c₁ p + (δ : ℝ) / (k₁ : ℝ))) =
              (k₁ : ℝ) * ((numDerivStencilAux n r k₁ c₁' α' q').2 p - c₁ p) - (δ : ℝ) := by
            field_simp
            ring
          have h2 : (k₂ : ℝ) * ((numDerivStencilAux n r k₂ c₂' α' q').2 p -
              (c₂ p + (δ : ℝ) / (k₂ : ℝ))) =
              (k₂ : ℝ) * ((numDerivStencilAux n r k₂ c₂' α' q').2 p - c₂ p) - (δ : ℝ) := by
            field_simp
            ring
          dsimp only [c₁', c₂'] at h1 h2
          linarith
        · dsimp only [c₁', c₂'] at hi_eq ⊢
          rw [Function.update_of_ne hip, Function.update_of_ne hip] at hi_eq
          exact hi_eq
    · simp

/-- Block-transport equivariance and $k$-independence of `numDerivStencil`: across all full
`(r/k)`-blocks (where `r * (j_i / r) + r ≤ k`), the weights $w_q$ and scaled offsets
$k (c^{(q)} - c)$ depend on $(c, k)$ solely through the block remainder $j_i \bmod r$. -/
theorem numDerivStencil_block_invariant {r k₁ k₂ s : ℕ} (hr : 2 ≤ r)
    (hrk₁ : r ≤ k₁) (hrk₂ : r ≤ k₂)
    {c₁ : Fin s → ℝ} (hc₁ : c₁ ∈ gridFinset s 0 k₁)
    {c₂ : Fin s → ℝ} (hc₂ : c₂ ∈ gridFinset s 0 k₂)
    {α : MultiIndex s} (hdeg : α.degree < r)
    (hblk : ∀ i : Fin s,
      r * ((gridCoordIdx k₁ (c₁ i)).toNat / r) + r ≤ k₁ ∧
      r * ((gridCoordIdx k₂ (c₂ i)).toNat / r) + r ≤ k₂ ∧
      (gridCoordIdx k₁ (c₁ i)).toNat % r = (gridCoordIdx k₂ (c₂ i)).toNat % r)
    (q : Fin (numDerivNodeCount r α)) :
    (numDerivStencil r k₁ c₁ α q).1 = (numDerivStencil r k₂ c₂ α q).1 ∧
    (k₁ : ℝ) • ((numDerivStencil r k₁ c₁ α q).2 - c₁) =
      (k₂ : ℝ) • ((numDerivStencil r k₂ c₂ α q).2 - c₂) :=
  numDerivStencilAux_block_invariant (supportCard α) r k₁ k₂ hr hrk₁ hrk₂ hc₁ hc₂ rfl hdeg
    (fun i _ ↦ hblk i) q

private lemma numDerivCube_succ_supportCard {n r k s : ℕ} (_hr : 2 ≤ r) (_hrk : r ≤ k)
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) (α : MultiIndex s)
    (hsupp : supportCard α = n + 1) (_hdeg : α.degree < r) :
    let hne : (supportFinset α).Nonempty :=
      Finset.card_pos.mp (by rw [card_supportFinset, hsupp]; omega)
    let p : Fin s := (supportFinset α).max' hne
    let α' : MultiIndex s := Function.update α p 0
    let l : ℕ := r - α'.degree
    let κ : Fin l → ℤ := canonicalShift r k l (gridCoordIdx k (c p))
    numDerivCube r k f c α =
      ((k : ℝ) ^ (α p)) *
        ∑ t : Fin l,
          fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
            numDerivCube r k f (Function.update c p (c p + (κ t : ℝ) / (k : ℝ))) α' := by
  intro hne p α' l κ
  have hp_ne : α p ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem (supportFinset α) hne)).2
  have hsupp' : supportCard α' = n := by
    have := supportCard_update_zero hp_ne
    dsimp only [α']
    omega
  have hdeg_eq : α'.degree + α p = α.degree := degree_update_zero_add α p
  have hl_le : l ≤ r - n := by
    have hn_le : n ≤ α'.degree := by
      rw [← hsupp']
      exact supportCard_le_degree α'
    dsimp only [l]
    omega
  rw [numDerivCube_eq_aux (n + 1) r k f c α hsupp]
  have hcast_sum :
      (∑ q : Fin (∏ i ∈ Finset.range (n + 1), (r - i)),
        (numDerivStencilAux (n + 1) r k c α q).1 * f (numDerivStencilAux (n + 1) r k c α q).2) =
      ∑ pair : Fin (r - n) × Fin (∏ i ∈ Finset.range n, (r - i)),
        let q := (Fin.cast (range_prod_split r n).symm (finProdFinEquiv pair))
        (numDerivStencilAux (n + 1) r k c α q).1 *
          f (numDerivStencilAux (n + 1) r k c α q).2 := by
    let e : Fin (r - n) × Fin (∏ i ∈ Finset.range n, (r - i)) ≃
        Fin (∏ i ∈ Finset.range (n + 1), (r - i)) :=
      finProdFinEquiv.trans (finCongr (range_prod_split r n).symm)
    rw [← Equiv.sum_comp e]
    rfl
  rw [hcast_sum, Fintype.sum_prod_type]
  have hterm : ∀ t : Fin (r - n),
      (∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
        let q := (Fin.cast (range_prod_split r n).symm (finProdFinEquiv (t, q')))
        (numDerivStencilAux (n + 1) r k c α q).1 * f (numDerivStencilAux (n + 1) r k c α q).2) =
      if ht : t.1 < l then
        fdWeights (fun i ↦ (κ i : ℝ)) (α p) ⟨t.1, ht⟩ *
          ∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
            (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))) α' q').1 *
            f (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))) α' q').2
      else 0 := by
    intro t
    have hsimp_pair : ∀ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
        finProdFinEquiv.symm
          (Fin.cast (range_prod_split r n)
            (Fin.cast (range_prod_split r n).symm (finProdFinEquiv (t, q')))) =
        (t, q') := fun q' ↦ by simp
    split_ifs with ht
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      dsimp only
      rw [numDerivStencilAux_succ_of_nonempty c α hne]
      dsimp only
      rw [hsimp_pair q']
      dsimp only
      split_ifs with ht'
      · dsimp only [p, α', l, κ]
        ring
      · exact (ht' ht).elim
    · refine Finset.sum_eq_zero fun q' _ ↦ ?_
      dsimp only
      rw [numDerivStencilAux_succ_of_nonempty c α hne]
      dsimp only
      rw [hsimp_pair q']
      dsimp only
      split_ifs with ht'
      · exact (ht ht').elim
      · simp
  simp_rw [hterm]
  have hsum_t : (∑ t : Fin (r - n),
      if ht : t.1 < l then
        fdWeights (fun i ↦ (κ i : ℝ)) (α p) ⟨t.1, ht⟩ *
          ∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
            (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))) α' q').1 *
            f (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨t.1, ht⟩ : ℝ) / (k : ℝ))) α' q').2
      else 0) =
      ∑ t : Fin l,
        fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          ∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
            (numDerivStencilAux n r k
              (Function.update c p (c p + (κ t : ℝ) / (k : ℝ))) α' q').1 *
            f (numDerivStencilAux n r k
              (Function.update c p (c p + (κ t : ℝ) / (k : ℝ))) α' q').2 := by
    let gNat : ℕ → ℝ := fun j ↦
      if hj : j < l then
        fdWeights (fun i ↦ (κ i : ℝ)) (α p) ⟨j, hj⟩ *
          ∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
            (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨j, hj⟩ : ℝ) / (k : ℝ))) α' q').1 *
            f (numDerivStencilAux n r k
              (Function.update c p (c p + (κ ⟨j, hj⟩ : ℝ) / (k : ℝ))) α' q').2
      else 0
    have hlhs : (∑ t : Fin (r - n), gNat t.1) = ∑ j ∈ Finset.range (r - n), gNat j := by
      rw [Fin.sum_univ_eq_sum_range]
    have hrhs : (∑ j ∈ Finset.range l, gNat j) =
        ∑ t : Fin l,
          fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
            ∑ q' : Fin (∏ i ∈ Finset.range n, (r - i)),
              (numDerivStencilAux n r k
                (Function.update c p (c p + (κ t : ℝ) / (k : ℝ))) α' q').1 *
              f (numDerivStencilAux n r k
                (Function.update c p (c p + (κ t : ℝ) / (k : ℝ))) α' q').2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht_lt : t.1 < l := t.2
      dsimp only [gNat]
      split_ifs
      rfl
    have hsub : ∑ j ∈ Finset.range l, gNat j = ∑ j ∈ Finset.range (r - n), gNat j :=
      Finset.sum_subset (Finset.range_mono hl_le) fun j _ hj_not ↦ by
        have hnl : ¬ j < l := fun hlt ↦ hj_not (Finset.mem_range.mpr hlt)
        dsimp only [gNat]
        split_ifs
        rfl
    calc
      (∑ t : Fin (r - n), gNat t.1) = ∑ j ∈ Finset.range (r - n), gNat j := hlhs
      _ = ∑ j ∈ Finset.range l, gNat j := hsub.symm
      _ = _ := hrhs
  rw [hsum_t, ← hdeg_eq, add_comm, pow_add, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [numDerivCube_eq_aux n r k f _ α' hsupp']
  ring

end MultivariateStencil

/-! ### 1D Coordinate Slices and Multivariate Error Bound (`lemma:num_deriv2`) -/

section MultivariateErrorBound

private def insertAt {s : ℕ} (c : Fin s → ℝ) (p : Fin s) : ℝ →ᴬ[ℝ] (Fin s → ℝ) :=
  ContinuousAffineMap.lineMap (Function.update c p 0) (Function.update c p 1)

private lemma insertAt_apply {s : ℕ} (c : Fin s → ℝ) (p : Fin s) (t : ℝ) :
    insertAt c p t = Function.update c p t := by
  ext i
  simp only [insertAt, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module',
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hip : i = p
  · subst hip; simp
  · simp [hip]

private lemma insertAt_contLinear {s : ℕ} (c : Fin s → ℝ) (p : Fin s) (v : ℝ) :
    (insertAt c p).contLinear v = v • Pi.single p (1 : ℝ) := by
  ext i
  simp [insertAt]
  by_cases hip : i = p
  · subst hip; simp
  · simp [hip]

private lemma update_mem_unitCube {s : ℕ} {c : Fin s → ℝ} (hc : c ∈ QMC.unitCube s)
    (p : Fin s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.update c p t ∈ QMC.unitCube s := by
  rw [QMC.unitCube_def] at hc ⊢
  intro i _
  by_cases hip : i = p
  · subst hip; simpa using ht
  · simpa [hip] using hc i (mem_univ i)

private lemma hasDerivWithinAt_update_partialDerivCube {r a s : ℕ} {β : MultiIndex s}
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    (hdeg : β.degree + (a + 1) ≤ r) {c : Fin s → ℝ} (hc : c ∈ QMC.unitCube s)
    (p : Fin s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u' ↦ partialDerivCube β f (Function.update c p u'))
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin β.degree ↦ Fin s → ℝ) ℝ (dirTuple β) ∘L
        ContinuousMultilinearMap.curryLeft
          (iteratedFDerivWithin ℝ (β.degree + 1) f (QMC.unitCube s) (insertAt c p t)))
        (Pi.single p (1 : ℝ)))
      (Icc (0 : ℝ) 1) t := by
  set x := insertAt c p t
  have hx_mem : x ∈ QMC.unitCube s := by
    dsimp only [x]
    rw [insertAt_apply]
    exact update_mem_unitCube hc p ht
  have hft_has : HasFDerivWithinAt
      (fun y ↦ iteratedFDerivWithin ℝ β.degree f (QMC.unitCube s) y)
      (ContinuousMultilinearMap.curryLeft
        (iteratedFDerivWithin ℝ (β.degree + 1) f (QMC.unitCube s) x))
      (QMC.unitCube s) x :=
    (hf.ftaylorSeriesWithin uniqueDiffOn_unitCube).fderivWithin β.degree
      (by exact_mod_cast (by omega : β.degree < r)) x hx_mem
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin β.degree ↦ Fin s → ℝ) ℝ (dirTuple β)
  have hpd_has : HasFDerivWithinAt (partialDerivCube β f)
      (ev.comp (ContinuousMultilinearMap.curryLeft
        (iteratedFDerivWithin ℝ (β.degree + 1) f (QMC.unitCube s) x)))
      (QMC.unitCube s) x := by
    have hpd_ev : partialDerivCube β f =
        ev ∘ fun y ↦ iteratedFDerivWithin ℝ β.degree f (QMC.unitCube s) y := by
      funext y
      rw [partialDerivCube_def, partialDerivWithin_def]
      rfl
    rw [hpd_ev]
    exact ev.hasFDerivAt.comp_hasFDerivWithinAt x hft_has
  have hins_has : HasDerivWithinAt (insertAt c p) (Pi.single p (1 : ℝ)) (Icc (0 : ℝ) 1) t := by
    have hd := ((insertAt c p).hasFDerivAt (x := t)).hasDerivAt.hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    simpa only [insertAt_contLinear, one_smul] using hd
  have hmaps : MapsTo (insertAt c p) (Icc (0 : ℝ) 1) (QMC.unitCube s) := fun u' hu' ↦ by
    rw [insertAt_apply]
    exact update_mem_unitCube hc p hu'
  have hcomp : HasDerivWithinAt (partialDerivCube β f ∘ insertAt c p)
      ((ev.comp (ContinuousMultilinearMap.curryLeft
        (iteratedFDerivWithin ℝ (β.degree + 1) f (QMC.unitCube s) x)))
        (Pi.single p (1 : ℝ))) (Icc (0 : ℝ) 1) t :=
    hpd_has.comp_hasDerivWithinAt t hins_has hmaps
  have hfun_eq : (fun u' ↦ partialDerivCube β f (Function.update c p u')) =
      partialDerivCube β f ∘ insertAt c p := by
    funext u'
    rw [Function.comp_apply, insertAt_apply]
  rwa [hfun_eq]

private lemma derivWithin_update_partialDerivCube {r a s : ℕ} {β : MultiIndex s}
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    (hdeg : β.degree + (a + 1) ≤ r) {c : Fin s → ℝ} (hc : c ∈ QMC.unitCube s)
    (p : Fin s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun u' ↦ partialDerivCube β f (Function.update c p u')) (Icc (0 : ℝ) 1) t =
      partialDerivCube (β + Pi.single p 1) f (Function.update c p t) := by
  have hcomp := hasDerivWithinAt_update_partialDerivCube hf hdeg hc p ht
  rw [hcomp.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  have hx_mem : insertAt c p t ∈ QMC.unitCube s := by
    rw [insertAt_apply]
    exact update_mem_unitCube hc p ht
  have hdir : Fin.cons (Pi.single p (1 : ℝ)) (dirTuple β) =
      fun j : Fin (β.degree + 1) ↦
        (Pi.single (@Fin.cons β.degree (fun _ ↦ Fin s) p (dirIndex β) j)
          (1 : ℝ) : Fin s → ℝ) := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · simp [dirTuple_apply]
  rw [hdir, iteratedFDerivWithin_unitCube_eq_partialDerivCube
    (hf.of_le (by norm_cast; omega)) hx_mem, insertAt_apply]
  congr 1
  ext i
  simp only [countFun_apply, Pi.add_apply]
  have hsplit :
      (Finset.univ.filter fun j : Fin (β.degree + 1) ↦
        @Fin.cons β.degree (fun _ ↦ Fin s) p (dirIndex β) j = i) =
      (if p = i then {0} else ∅) ∪
      (Finset.univ.filter fun k : Fin β.degree ↦ dirIndex β k = i).image Fin.succ := by
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · by_cases hp : p = i <;> simp [hp]
    · by_cases hp : p = i <;> simp [hp]
  rw [hsplit, Finset.card_union_of_disjoint (by split_ifs <;> simp)]
  have himg : ((Finset.univ.filter fun k : Fin β.degree ↦ dirIndex β k = i).image Fin.succ).card =
      (Finset.univ.filter fun k : Fin β.degree ↦ dirIndex β k = i).card :=
    Finset.card_image_of_injective _ (Fin.succ_injective _)
  rw [himg, ← countFun_apply, countFun_dirIndex]
  by_cases hip : i = p
  · subst hip; simp [add_comm]
  · simp [hip, Ne.symm hip]

private lemma contDiffOn_update_partialDerivCube {r m s : ℕ} :
    ∀ {β : MultiIndex s} {f : (Fin s → ℝ) → ℝ},
      ContDiffOn ℝ r f (QMC.unitCube s) → β.degree + m ≤ r →
      ∀ {c : Fin s → ℝ}, c ∈ QMC.unitCube s → ∀ (p : Fin s),
      ContDiffOn ℝ m (fun u' ↦ partialDerivCube β f (Function.update c p u'))
        (Icc (0 : ℝ) 1) := by
  induction m with
  | zero =>
    intro β f hf hdeg c hc p
    rw [Nat.cast_zero, contDiffOn_zero]
    have hcont : ContinuousOn (partialDerivCube β f) (QMC.unitCube s) :=
      continuousOn_partialDerivCube hf (by omega)
    have hfun : (fun u' ↦ partialDerivCube β f (Function.update c p u')) =
        partialDerivCube β f ∘ insertAt c p := by
      funext u'
      rw [Function.comp_apply, insertAt_apply]
    rw [hfun]
    exact hcont.comp (insertAt c p).continuous.continuousOn fun u' hu' ↦ by
      rw [insertAt_apply]
      exact update_mem_unitCube hc p hu'
  | succ m ih =>
    intro β f hf hdeg c hc p
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one]
    refine ⟨fun t ht ↦
        (hasDerivWithinAt_update_partialDerivCube hf hdeg hc p ht).differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hdeg' : (β + Pi.single p 1).degree + m ≤ r := by
      simp only [MultiIndex.degree_add, MultiIndex.degree_single]
      omega
    have ih_step := ih hf hdeg' hc p
    have hcongr : EqOn
        (derivWithin (fun u' ↦ partialDerivCube β f (Function.update c p u')) (Icc (0 : ℝ) 1))
        (fun u' ↦ partialDerivCube (β + Pi.single p 1) f (Function.update c p u'))
        (Icc (0 : ℝ) 1) := fun u' hu' ↦
      derivWithin_update_partialDerivCube hf hdeg hc p hu'
    exact ih_step.congr hcongr

private lemma iteratedDerivWithin_update_partialDerivCube {r a s : ℕ} :
    ∀ {β : MultiIndex s} {f : (Fin s → ℝ) → ℝ},
      ContDiffOn ℝ r f (QMC.unitCube s) → β.degree + a ≤ r →
      ∀ {c : Fin s → ℝ}, c ∈ QMC.unitCube s → ∀ (p : Fin s) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      iteratedDerivWithin a (fun u' ↦ partialDerivCube β f (Function.update c p u'))
        (Icc (0 : ℝ) 1) t =
        partialDerivCube (β + Pi.single p a) f (Function.update c p t) := by
  induction a with
  | zero =>
    intro β f _ _ c _ p t _
    simp
  | succ a ih =>
    intro β f hf hdeg c hc p t ht
    rw [iteratedDerivWithin_succ']
    have hcongr : EqOn
        (derivWithin (fun u' ↦ partialDerivCube β f (Function.update c p u')) (Icc (0 : ℝ) 1))
        (fun u' ↦ partialDerivCube (β + Pi.single p 1) f (Function.update c p u'))
        (Icc (0 : ℝ) 1) := fun u' hu' ↦
      derivWithin_update_partialDerivCube hf hdeg hc p hu'
    rw [iteratedDerivWithin_congr hcongr ht]
    have hdeg' : (β + Pi.single p 1).degree + a ≤ r := by
      simp only [MultiIndex.degree_add, MultiIndex.degree_single]
      omega
    rw [ih hf hdeg' hc p ht]
    congr 1
    ext i
    by_cases hip : i = p
    · subst hip; simp; omega
    · simp [hip]

/-- Recursive uniform error constant $C_{r, d}$ independent of $s$, $f$, and $k$. -/
def numDerivErrorConst (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => (Finset.Icc 2 r).fold max 0 fun l ↦
      univarConst l * (1 + numDerivErrorConst r d)

theorem numDerivErrorConst_nonneg (r : ℕ) : ∀ d : ℕ, 0 ≤ numDerivErrorConst r d
  | 0 => le_rfl
  | d + 1 => by
    rw [numDerivErrorConst, Finset.le_fold_max]
    exact Or.inl le_rfl

private theorem numDerivErrorConst_le_succ (r : ℕ) :
    ∀ d : ℕ, numDerivErrorConst r d ≤ numDerivErrorConst r (d + 1)
  | 0 => numDerivErrorConst_nonneg r 1
  | d + 1 => by
    rw [numDerivErrorConst, Finset.fold_max_le]
    refine ⟨numDerivErrorConst_nonneg r (d + 2), fun l hl ↦ ?_⟩
    rw [numDerivErrorConst, Finset.le_fold_max]
    refine Or.inr ⟨l, hl, ?_⟩
    have hih := numDerivErrorConst_le_succ r d
    exact mul_le_mul_of_nonneg_left (by linarith) (univarConst_nonneg l)

theorem numDerivErrorConst_mono (r : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    numDerivErrorConst r d₁ ≤ numDerivErrorConst r d₂ := by
  induction d₂ with
  | zero =>
    have hd : d₁ = 0 := by omega
    subst hd
    exact le_rfl
  | succ m ih =>
    by_cases h1 : d₁ = m + 1
    · subst h1; exact le_rfl
    · exact (ih (by omega)).trans (numDerivErrorConst_le_succ r m)

private lemma abs_numDerivCube_sub_partialDerivCube_aux {s : ℕ} :
    ∀ (n r k : ℕ) {c : Fin s → ℝ} {α : MultiIndex s} {f : (Fin s → ℝ) → ℝ},
      2 ≤ r → r ≤ k → c ∈ gridFinset s 0 k → supportCard α = n → α.degree < r →
      ContDiffOn ℝ r f (QMC.unitCube s) →
      |numDerivCube r k f c α - partialDerivCube α f c| ≤
        numDerivErrorConst r α.degree * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹
  | 0, r, k, c, α, f, _, _, _, hsupp, _, _ => by
    have hα0 : α = 0 := by
      ext i
      by_contra hi
      rw [supportCard_def] at hsupp
      have hpos : 0 < (Finset.univ.filter fun j : Fin s ↦ α j ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      omega
    subst hα0
    simp only [numDerivCube_zero, partialDerivCube_zero, sub_self, abs_zero,
      MultiIndex.degree_zero, numDerivErrorConst, zero_mul]
    exact le_rfl
  | n + 1, r, k, c, α, f, hr, hrk, hc, hsupp, hdeg, hf => by
    have hk_pos : 0 < k := by omega
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hne : (supportFinset α).Nonempty :=
      Finset.card_pos.mp (by rw [card_supportFinset, hsupp]; omega)
    let p : Fin s := (supportFinset α).max' hne
    let α' : MultiIndex s := Function.update α p 0
    let l : ℕ := r - α'.degree
    let m : ℤ := gridCoordIdx k (c p)
    let κ : Fin l → ℤ := canonicalShift r k l m
    have hp_ne : α p ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem (supportFinset α) hne)).2
    have hsupp' : supportCard α' = n := by
      have := supportCard_update_zero hp_ne
      dsimp only [α']
      omega
    have hdeg_eq : α'.degree + α p = α.degree := degree_update_zero_add α p
    have hl2 : 2 ≤ l := by dsimp only [l]; omega
    have hlr : l ≤ r := by dsimp only [l]; omega
    have ha1 : 1 ≤ α p := Nat.pos_of_ne_zero hp_ne
    have hal : α p < l := by dsimp only [l]; omega
    have hm_bds := gridCoordIdx_mem_Ico hk_pos hc p
    have hκ_mem : κ ∈ intShiftFinset l :=
      canonicalShift_mem_intShiftFinset hl2 hlr hrk hm_bds.1 hm_bds.2
    have hκ_inj : Function.Injective (fun i : Fin l ↦ (κ i : ℝ)) :=
      Int.cast_injective.comp (mem_intShiftFinset_iff.mp hκ_mem).2
    let c_t (t : Fin l) : Fin s → ℝ := Function.update c p (c p + (κ t : ℝ) / (k : ℝ))
    have hc_t : ∀ t : Fin l, c_t t ∈ gridFinset s 0 k := by
      intro t
      have hδ_bds := canonicalShift_grid_bounds hl2 hlr hrk hm_bds.1 hm_bds.2 t
      let j : Fin s → ℤ := fun i ↦ gridCoordIdx k (c i)
      have hj_eq : gridPoint k j = c := gridPoint_gridCoordIdx_of_mem hk_pos hc
      have hc'_eq : c_t t = gridPoint k (Function.update j p (j p + κ t)) := by
        rw [gridPoint_update_eq_add hk_pos j p (κ t), hj_eq]
      rw [hc'_eq, mem_gridFinset_iff]
      refine ⟨Function.update j p (j p + κ t), ?_, rfl⟩
      rw [mem_gridIndexFinset_iff]
      intro i
      by_cases hip : i = p
      · subst hip
        simp only [Function.update_self, Nat.cast_zero, neg_zero, add_zero]
        exact hδ_bds
      · simp only [Function.update_of_ne hip, Nat.cast_zero, neg_zero, add_zero]
        exact gridCoordIdx_mem_Ico hk_pos hc i
    have hc_cube : c ∈ QMC.unitCube s := mem_unitCube_of_mem_gridFinset hk_pos hc
    have hcp_Icc : c p ∈ Icc (0 : ℝ) 1 := by
      rw [QMC.unitCube_def] at hc_cube
      exact hc_cube p (mem_univ p)
    let g : ℝ → ℝ := fun u' ↦ partialDerivCube α' f (Function.update c p u')
    have hg_cd : ContDiffOn ℝ l g (Icc (0 : ℝ) 1) :=
      contDiffOn_update_partialDerivCube hf (by dsimp only [l]; omega) hc_cube p
    have hct_p : ∀ t : Fin l, c p + (κ t : ℝ) * (k : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 := by
      intro t
      have ht_cube := mem_unitCube_of_mem_gridFinset hk_pos (hc_t t)
      rw [QMC.unitCube_def] at ht_cube
      have hmem := ht_cube p (mem_univ p)
      simpa only [c_t, Function.update_self, div_eq_mul_inv] using hmem
    have h1d := lemma_num_deriv hl2 ha1 hal hκ_inj hg_cd hcp_Icc (inv_pos.mpr hk_r) hct_p
    have h1d_lhs : (∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
        g (c p + (κ t : ℝ) * (k : ℝ)⁻¹)) / ((k : ℝ)⁻¹) ^ (α p) =
        (k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          partialDerivCube α' f (c_t t) := by
      simp only [g, c_t, div_eq_mul_inv, inv_pow, inv_inv]
      ring
    have h1d_deriv : iteratedDerivWithin (α p) g (Icc (0 : ℝ) 1) (c p) =
        partialDerivCube α f c := by
      rw [iteratedDerivWithin_update_partialDerivCube hf (by omega) hc_cube p hcp_Icc]
      have hupd : Function.update c p (c p) = c := Function.update_eq_self p c
      have hα_eq : α' + Pi.single p (α p) = α := by
        ext i
        by_cases hip : i = p
        · subst hip; simp [α']
        · simp [α', hip]
      rw [hupd, hα_eq]
    have h1d_sup : sSup ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) ≤
        crNorm r f := by
      have hcont_l : ContinuousOn (fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|)
          (Icc (0 : ℝ) 1) :=
        (hg_cd.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).abs
      have hbdd_l : BddAbove ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) :=
        (isCompact_Icc.image_of_continuousOn hcont_l).bddAbove
      rw [csSup_le_iff hbdd_l ⟨|iteratedDerivWithin l g (Icc (0 : ℝ) 1) 0|, 0,
        ⟨le_rfl, zero_le_one⟩, rfl⟩]
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [g]
      rw [iteratedDerivWithin_update_partialDerivCube hf (by dsimp only [l]; omega) hc_cube p ht]
      have hdeg_r : (α' + Pi.single p l).degree = r := by
        simp only [MultiIndex.degree_add, MultiIndex.degree_single]
        dsimp only [l]
        omega
      exact abs_partialDerivCube_le_crNorm hf hdeg_r (update_mem_unitCube hc_cube p ht)
    have h1d_err : |(k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
        partialDerivCube α' f (c_t t) - partialDerivCube α f c| ≤
        univarConst l * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ := by
      rw [h1d_lhs, h1d_deriv] at h1d
      have hpow_eq : ((k : ℝ)⁻¹) ^ (l - α p) = ((k : ℝ) ^ (r - α.degree))⁻¹ := by
        rw [inv_pow, show l - α p = r - α.degree by dsimp only [l]; omega]
      rw [hpow_eq] at h1d
      have hC_l := sum_abs_fdWeights_mul_pow_le_univarConst hκ_mem ha1 hal
      have hnonneg : 0 ≤ ((k : ℝ) ^ (r - α.degree))⁻¹ * crNorm r f :=
        mul_nonneg (by positivity) (crNorm_nonneg r f)
      calc
        |(k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
            partialDerivCube α' f (c_t t) - partialDerivCube α f c|
          ≤ ((k : ℝ) ^ (r - α.degree))⁻¹ *
              sSup ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) *
              ∑ j : Fin l, |fdWeights (fun i ↦ (κ i : ℝ)) (α p) j * (κ j : ℝ) ^ l| := h1d
        _ ≤ ((k : ℝ) ^ (r - α.degree))⁻¹ * crNorm r f * univarConst l := by
            have h1 := mul_le_mul_of_nonneg_left h1d_sup (by positivity :
              0 ≤ ((k : ℝ) ^ (r - α.degree))⁻¹)
            exact mul_le_mul h1 hC_l (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hnonneg
        _ = univarConst l * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ := by ring
    have hrec_step := numDerivCube_succ_supportCard hr hrk f c α hsupp hdeg
    dsimp only at hrec_step
    rw [hrec_step]
    have hdecomp : (k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
        numDerivCube r k f (c_t t) α' - partialDerivCube α f c =
        ((k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          partialDerivCube α' f (c_t t) - partialDerivCube α f c) +
        (k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hih_sum : |(k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
        (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t))| ≤
        univarConst l * numDerivErrorConst r α'.degree * crNorm r f *
          ((k : ℝ) ^ (r - α.degree))⁻¹ := by
      rw [abs_mul, abs_of_pos (pow_pos hk_r (α p))]
      have hterm_t : ∀ t : Fin l,
          |fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
            (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t))| ≤
          |fdWeights (fun i ↦ (κ i : ℝ)) (α p) t| *
            (numDerivErrorConst r α'.degree * crNorm r f * ((k : ℝ) ^ (r - α'.degree))⁻¹) := by
        intro t
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_numDerivCube_sub_partialDerivCube_aux n r k hr hrk (hc_t t) hsupp' (by omega) hf)
          (abs_nonneg _)
      have hsum_t : |∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t))| ≤
          (∑ t : Fin l, |fdWeights (fun i ↦ (κ i : ℝ)) (α p) t|) *
            (numDerivErrorConst r α'.degree * crNorm r f * ((k : ℝ) ^ (r - α'.degree))⁻¹) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun t _ ↦ hterm_t t).trans_eq (Finset.sum_mul _ _ _).symm)
      have hpow_comb : (k : ℝ) ^ (α p) * ((k : ℝ) ^ (r - α'.degree))⁻¹ =
          ((k : ℝ) ^ (r - α.degree))⁻¹ := by
        have hsub : (r - α.degree) + α p = r - α'.degree := by omega
        rw [← hsub, pow_add, mul_inv, mul_comm ((k : ℝ) ^ (r - α.degree))⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (α p) hk_r.ne'), one_mul]
      have hCw := sum_abs_fdWeights_le_univarConst hκ_mem ha1 hal
      have hB0 : 0 ≤
          numDerivErrorConst r α'.degree * crNorm r f * ((k : ℝ) ^ (r - α'.degree))⁻¹ :=
        mul_nonneg (mul_nonneg (numDerivErrorConst_nonneg r _) (crNorm_nonneg r f))
          (by positivity)
      calc
        (k : ℝ) ^ (α p) * |∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
            (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t))|
          ≤ (k : ℝ) ^ (α p) * ((∑ t : Fin l, |fdWeights (fun i ↦ (κ i : ℝ)) (α p) t|) *
              (numDerivErrorConst r α'.degree * crNorm r f * ((k : ℝ) ^ (r - α'.degree))⁻¹)) :=
            mul_le_mul_of_nonneg_left hsum_t (pow_nonneg hk_r.le _)
        _ ≤ (k : ℝ) ^ (α p) * (univarConst l *
              (numDerivErrorConst r α'.degree * crNorm r f * ((k : ℝ) ^ (r - α'.degree))⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCw hB0) (pow_nonneg hk_r.le _)
        _ = univarConst l * numDerivErrorConst r α'.degree * crNorm r f *
              ((k : ℝ) ^ (α p) * ((k : ℝ) ^ (r - α'.degree))⁻¹) := by ring
        _ = univarConst l * numDerivErrorConst r α'.degree * crNorm r f *
              ((k : ℝ) ^ (r - α.degree))⁻¹ := by rw [hpow_comb]
    have hconst_le : univarConst l * (1 + numDerivErrorConst r α'.degree) ≤
        numDerivErrorConst r α.degree := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : α.degree ≠ 0) with ⟨d, hd⟩
      rw [hd, numDerivErrorConst, Finset.le_fold_max]
      refine Or.inr ⟨l, Finset.mem_Icc.mpr ⟨hl2, hlr⟩, ?_⟩
      have hmono := numDerivErrorConst_mono r (by omega : α'.degree ≤ d)
      exact mul_le_mul_of_nonneg_left (by linarith) (univarConst_nonneg l)
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    have hsum_err : univarConst l * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ +
        univarConst l * numDerivErrorConst r α'.degree * crNorm r f *
          ((k : ℝ) ^ (r - α.degree))⁻¹ =
        (univarConst l * (1 + numDerivErrorConst r α'.degree)) * crNorm r f *
          ((k : ℝ) ^ (r - α.degree))⁻¹ := by ring
    calc
      |(k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          partialDerivCube α' f (c_t t) - partialDerivCube α f c| +
        |(k : ℝ) ^ (α p) * ∑ t : Fin l, fdWeights (fun i ↦ (κ i : ℝ)) (α p) t *
          (numDerivCube r k f (c_t t) α' - partialDerivCube α' f (c_t t))|
        ≤ (univarConst l * (1 + numDerivErrorConst r α'.degree)) * crNorm r f *
            ((k : ℝ) ^ (r - α.degree))⁻¹ := by
          linarith [h1d_err, hih_sum, hsum_err]
      _ ≤ numDerivErrorConst r α.degree * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ := by
          have htail : 0 ≤ crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ :=
            mul_nonneg (crNorm_nonneg r f) (by positivity)
          have := mul_le_mul_of_nonneg_right hconst_le htail
          have h1 : (univarConst l * (1 + numDerivErrorConst r α'.degree)) *
              crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ =
            (univarConst l * (1 + numDerivErrorConst r α'.degree)) *
              (crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹) := by ring
          have h2 : numDerivErrorConst r α.degree * crNorm r f *
              ((k : ℝ) ^ (r - α.degree))⁻¹ =
              numDerivErrorConst r α.degree * (crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹) := by
            ring
          linarith [this, h1, h2]

/-- **Multivariate Numerical Derivative Error Bound** (Lemma 2, `lemma:num_deriv2`,
`paper.tex:752-775`): there exist constants $C_{i, s} \ge 0$ independent of $f$ and $k$ such
that for all $k \ge r$, $c \in \mathfrak{C}_{0,k}$, $|\alpha| < r$, and
$f \in \mathcal{C}^r([0, 1]^s)$,
$|\widehat{D}^\alpha_k f(c) - D^\alpha f(c)| \le C_{|\alpha|, s}\, \|f\|_r\, k^{-(r - |\alpha|)}$.
-/
theorem abs_numDerivCube_sub_partialDerivCube_le {r : ℕ} (hr : 2 ≤ r) :
    ∃ C : ℕ → ℕ → ℝ,
      (∀ i s : ℕ, 0 ≤ C i s) ∧
      ∀ {s k : ℕ} {c : Fin s → ℝ} {α : MultiIndex s} {f : (Fin s → ℝ) → ℝ},
        r ≤ k → c ∈ gridFinset s 0 k → α.degree < r →
        ContDiffOn ℝ r f (QMC.unitCube s) →
        |numDerivCube r k f c α - partialDerivCube α f c| ≤
          C α.degree s * crNorm r f * ((k : ℝ) ^ (r - α.degree))⁻¹ := by
  refine ⟨fun i _ ↦ numDerivErrorConst r i, fun i _ ↦ numDerivErrorConst_nonneg r i, ?_⟩
  intro s k c α f hrk hc hα hf
  exact abs_numDerivCube_sub_partialDerivCube_aux (supportCard α) r k hr hrk hc rfl hα hf

/-- Exactness of `numDerivCube` on functions with $\|f\|_r = 0$ (in particular, polynomials of
total degree $< r$). -/
theorem numDerivCube_eq_partialDerivCube_of_crNorm_eq_zero {r k s : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k) {c : Fin s → ℝ} (hc : c ∈ gridFinset s 0 k)
    {α : MultiIndex s} (hα : α.degree < r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hnorm : crNorm r f = 0) :
    numDerivCube r k f c α = partialDerivCube α f c := by
  obtain ⟨C, _, hC⟩ := abs_numDerivCube_sub_partialDerivCube_le hr
  have hle := hC hrk hc hα hf
  rw [hnorm, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

end MultivariateErrorBound

end Papers.arxiv_2210_01554
