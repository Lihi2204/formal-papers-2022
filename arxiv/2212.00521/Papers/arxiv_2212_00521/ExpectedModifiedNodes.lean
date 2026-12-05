module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Alexander Fedorov, Trevor
   Brown, Vitaly Aksenov, "Unexpected Scaling in Path Copying Trees", arXiv:2212.00521,
   https://arxiv.org/abs/2212.00521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2212_00521.PathCopyingBST
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Modified Nodes and Retry Cost under Uniform Path Copying

Formalization of the probabilistic cache-miss analysis in Section 3.1 (`main.tex:401-402`) and
Appendix A (`main.tex:581-594`, Fig. `modified-levels-pic`) of Kokorin, Fedorov, Brown, and
Aksenov, *Unexpected Scaling in Path Copying Trees* (`arXiv:2212.00521`).

## Main definitions

* `Papers.arxiv_2212_00521.fullModified`, `Papers.arxiv_2212_00521.internalModified`: exact
  number of path-copied nodes along `x` after an update along `y` (for all `h + 1` path nodes and
  for the `h = log₂ N` internal routing nodes, respectively).
* `Papers.arxiv_2212_00521.uniformProb`, `Papers.arxiv_2212_00521.uniformExpect`: uniform
  probability and expectation over `LeafPath h = Fin h → Bool`, bridged to
  `Cslib.Probability.PMF.uniformOfFintype`.
* `Papers.arxiv_2212_00521.retryFetchCost`: total fetch cost of a retry incurring `misses`
  uncached RAM loads (cost `R`) and `h - misses` cached loads (cost `1`).

## Main results

* `Papers.arxiv_2212_00521.finite_arith_geom_sum`,
  `Papers.arxiv_2212_00521.hasSum_arith_geom_succ`,
  `Papers.arxiv_2212_00521.tsum_arith_geom_eq_two`,
  `Papers.arxiv_2212_00521.finite_arith_geom_sum_le_tsum`: exact evaluation
  `∑_{k=1}^h k / 2^k = 2 - (h + 2) / 2^h ≤ ∑_{k=1}^∞ k / 2^k = 2` (`main.tex:592`).
* `Papers.arxiv_2212_00521.prob_fullModified_eq`,
  `Papers.arxiv_2212_00521.prob_fullModified_top`,
  `Papers.arxiv_2212_00521.prob_internalModified_eq`,
  `Papers.arxiv_2212_00521.prob_internalModified_top`: exact distribution of modified path nodes
  under a uniformly random concurrent update (`main.tex:583-590`).
* `Papers.arxiv_2212_00521.expected_fullModified_eq`,
  `Papers.arxiv_2212_00521.expected_fullModified_lt_two`,
  `Papers.arxiv_2212_00521.expected_internalModified_eq`,
  `Papers.arxiv_2212_00521.expected_internalModified_lt_two`: exact expected modified node counts
  (`2 - 1 / 2^h < 2` for all nodes; `2 - 1 / 2^(h - 1) < 2` for internal nodes; `main.tex:592`).
* `Papers.arxiv_2212_00521.expected_pathCopy_retry_cost_eq`,
  `Papers.arxiv_2212_00521.expected_pathCopy_retry_cost_le`: connecting `ExtTree.pathCopy` and
  `uncachedLoads` directly to the paper's upper bound `2 * R + h - 2` (`main.tex:402, 594`).
-/

public section

namespace Papers.arxiv_2212_00521

open BigOperators

universe u

/-! ### Arithmetico-geometric series (`main.tex:592`) -/

/-- Exact closed form for the truncated arithmetico-geometric sum:
`∑_{k=1}^h k / 2^k = 2 - (h + 2) / 2^h` (`main.tex:592`). -/
theorem finite_arith_geom_sum (h : ℕ) :
    ∑ k ∈ Finset.Icc 1 h, (k : ℝ) / (2 : ℝ) ^ k = 2 - (h + 2 : ℝ) / (2 : ℝ) ^ h := by
  induction h with
  | zero =>
    simp
  | succ h ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos h), ih]
    push_cast
    have hpow : (2 : ℝ) ^ h ≠ 0 := by positivity
    field_simp
    ring

/-- Upper bound `∑_{k=1}^h k / 2^k ≤ 2` (`main.tex:592`). -/
theorem finite_arith_geom_sum_le_two (h : ℕ) :
    ∑ k ∈ Finset.Icc 1 h, (k : ℝ) / (2 : ℝ) ^ k ≤ 2 := by
  rw [finite_arith_geom_sum]
  have hnonneg : 0 ≤ (h + 2 : ℝ) / (2 : ℝ) ^ h := by positivity
  linarith

/-- Infinite series evaluation `∑_{k=0}^∞ k / 2^k = 2` (`main.tex:592`). -/
theorem hasSum_arith_geom_nat : HasSum (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have hval : (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Infinite series evaluation `∑_{k=1}^∞ k / 2^k = 2` (1-indexed via `k + 1`, `main.tex:592`). -/
theorem hasSum_arith_geom_succ :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) 2 := by
  have h := (hasSum_nat_add_iff' 1 (f := fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k)).mpr
    hasSum_arith_geom_nat
  simpa using h

/-- `tsum` form of `∑_{k=1}^∞ k / 2^k = 2` (`main.tex:592`). -/
theorem tsum_arith_geom_eq_two :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = 2 :=
  hasSum_arith_geom_succ.tsum_eq

/-- Direct displayed inequality from `main.tex:592`:
`∑_{k=1}^h k / 2^k ≤ ∑_{k=1}^∞ k / 2^k`. -/
theorem finite_arith_geom_sum_le_tsum (h : ℕ) :
    ∑ k ∈ Finset.Icc 1 h, (k : ℝ) / (2 : ℝ) ^ k ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  rw [tsum_arith_geom_eq_two]
  exact finite_arith_geom_sum_le_two h

/-! ### Uniform probability and expectation on `LeafPath h = Fin h → Bool` -/

/-- Exact number of modified nodes among all `h + 1` nodes (root through leaf) along `x` after
path copying along `y` (`main.tex:581-594`). -/
@[expose]
def fullModified {h : ℕ} (x y : LeafPath h) : ℕ :=
  commonPrefixLen x y + 1

/-- Exact number of modified internal routing nodes (among `h = log₂ N` internal nodes) along `x`
after path copying along `y` (`main.tex:390, 581-594`). -/
@[expose]
def internalModified {h : ℕ} (x y : LeafPath h) : ℕ :=
  min (commonPrefixLen x y + 1) h

/-- Uniform probability of an event `P` on the `2^h` leaves `LeafPath h`. -/
@[expose]
noncomputable def uniformProb {h : ℕ} (P : LeafPath h → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ h

/-- Uniform expectation of a real-valued random variable `f` on `LeafPath h`. -/
@[expose]
noncomputable def uniformExpect {h : ℕ} (f : LeafPath h → ℝ) : ℝ :=
  (∑ y : LeafPath h, f y) / (2 : ℝ) ^ h

theorem card_leafPath (h : ℕ) : Fintype.card (LeafPath h) = 2 ^ h := by
  change Fintype.card (Fin h → Bool) = 2 ^ h
  simp

/-- Equivalence between `LeafPath (h + 1)` and `Bool × LeafPath h` splitting off the root bit. -/
private def leafPathEquiv (h : ℕ) : LeafPath (h + 1) ≃ Bool × LeafPath h where
  toFun p := (p 0, tailPath p)
  invFun bt i := Fin.cases bt.1 bt.2 i
  left_inv p := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv bt := by
    rcases bt with ⟨b, t⟩
    ext
    · rfl
    · rfl

/-- Bridge to `Cslib.Probability.PMF.uniformOfFintype`: the PMF expectation of `f` under the
uniform distribution on `LeafPath h` coincides with `uniformExpect f`. -/
theorem pmfExpect_eq_uniformExpect (h : ℕ) (f : LeafPath h → ℝ) :
    ∑ y : LeafPath h,
        ((Cslib.Probability.PMF.uniformOfFintype (LeafPath h)) y).toReal * f y =
      uniformExpect f := by
  have hcard : Fintype.card (LeafPath h) = 2 ^ h := card_leafPath h
  have hprob : ∀ y : LeafPath h,
      ((Cslib.Probability.PMF.uniformOfFintype (LeafPath h)) y).toReal = ((2 : ℝ) ^ h)⁻¹ := by
    intro y
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hprob, ← Finset.mul_sum, uniformExpect, div_eq_inv_mul]

/-- Exact count of leaf paths `y` sharing a common prefix of exact length `d < h` with `x`:
`2^(h - 1 - d)` paths (`main.tex:583-590`). -/
theorem card_commonPrefixLen_eq {h d : ℕ} (hd : d < h) (x : LeafPath h) :
    (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = d).card =
      2 ^ (h - 1 - d) := by
  induction h generalizing d with
  | zero => omega
  | succ h ih =>
    have hbij : (Finset.univ.filter fun y : LeafPath (h + 1) => commonPrefixLen x y = d).card =
        (Finset.univ.filter fun bt : Bool × LeafPath h =>
          (if x 0 = bt.1 then commonPrefixLen (tailPath x) bt.2 + 1 else 0) = d).card := by
      refine Finset.card_bij (fun y _ => leafPathEquiv h y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ heq
        exact (leafPathEquiv h).injective heq
      · intro bt hbt
        refine ⟨(leafPathEquiv h).symm bt, ?_, (leafPathEquiv h).apply_symm_apply bt⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbt ⊢
        have h0 : ((leafPathEquiv h).symm bt) 0 = bt.1 := rfl
        have ht : tailPath ((leafPathEquiv h).symm bt) = bt.2 := rfl
        simpa only [commonPrefixLen_succ, h0, ht] using hbt
    rw [hbij]
    cases d with
    | zero =>
      have hfilt : (Finset.univ.filter fun bt : Bool × LeafPath h =>
            (if x 0 = bt.1 then commonPrefixLen (tailPath x) bt.2 + 1 else 0) = 0) =
          ({!(x 0)} : Finset Bool) ×ˢ (Finset.univ : Finset (LeafPath h)) := by
        ext ⟨b, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
        by_cases hb : x 0 = b
        · simp [hb]
        · have hb' : b = !(x 0) := by cases hx : x 0 <;> cases b <;> simp_all
          simp [hb']
      rw [hfilt, Finset.card_product, Finset.card_singleton, Finset.card_univ]
      simp
    | succ d' =>
      have hd' : d' < h := by omega
      have hfilt : (Finset.univ.filter fun bt : Bool × LeafPath h =>
            (if x 0 = bt.1 then commonPrefixLen (tailPath x) bt.2 + 1 else 0) = d' + 1) =
          ({x 0} : Finset Bool) ×ˢ
            (Finset.univ.filter fun t : LeafPath h => commonPrefixLen (tailPath x) t = d') := by
        ext ⟨b, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton]
        by_cases hb : x 0 = b
        · simp [hb, eq_comm]
        · have hb' : b ≠ x 0 := Ne.symm hb
          simp [hb, hb']
      rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, ih hd' (tailPath x)]
      congr 1
      omega

/-- Exact characterization of maximal common prefix length: `commonPrefixLen x y = h ↔ y = x`. -/
theorem commonPrefixLen_eq_height_iff {h : ℕ} (x y : LeafPath h) :
    commonPrefixLen x y = h ↔ y = x := by
  induction h with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ h ih =>
    constructor
    · intro hc
      rw [commonPrefixLen_succ] at hc
      split_ifs at hc with h0
      have ht : tailPath y = tailPath x := (ih (tailPath x) (tailPath y)).mp (by omega)
      funext i
      refine Fin.cases h0.symm ?_ i
      intro j
      exact congrFun ht j
    · rintro rfl
      exact commonPrefixLen_self _

theorem card_commonPrefixLen_eq_height {h : ℕ} (x : LeafPath h) :
    (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h).card = 1 := by
  have hfilt : (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h) = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      commonPrefixLen_eq_height_iff]
  rw [hfilt, Finset.card_singleton]

/-- **Exact probability distribution of modified path nodes (`1 ≤ k ≤ h`, `main.tex:583-590`)**:
for any fixed leaf `x` and `1 ≤ k ≤ h`, the probability over a uniformly random concurrent update
`y` that `k` nodes on `x`'s full root-to-leaf path are modified is `1 / 2^k`. -/
theorem prob_fullModified_eq {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) (x : LeafPath h) :
    uniformProb (fun y : LeafPath h => fullModified x y = k) = 1 / (2 : ℝ) ^ k := by
  unfold uniformProb fullModified
  have hfilt : (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y + 1 = k) =
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = k - 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt, card_commonPrefixLen_eq (by omega)]
  have hexp : h = (h - 1 - (k - 1)) + k := by omega
  have hden : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1 - (k - 1)) * (2 : ℝ) ^ k := by
    rw [← pow_add, ← hexp]
  rw [hden]
  push_cast
  have h1 : (2 : ℝ) ^ (h - 1 - (k - 1)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Boundary case (`k = h + 1`): the probability that the concurrent update targets the exact
same leaf (`y = x`, modifying all `h + 1` nodes) is `1 / 2^h`. -/
theorem prob_fullModified_top (h : ℕ) (x : LeafPath h) :
    uniformProb (fun y : LeafPath h => fullModified x y = h + 1) = 1 / (2 : ℝ) ^ h := by
  unfold uniformProb fullModified
  have hfilt : (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y + 1 = h + 1) =
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt, card_commonPrefixLen_eq_height]
  simp

/-- Exact distribution for the `h` internal routing nodes (`1 ≤ k < h`): `Pr = 1 / 2^k`. -/
theorem prob_internalModified_eq {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k < h) (x : LeafPath h) :
    uniformProb (fun y : LeafPath h => internalModified x y = k) = 1 / (2 : ℝ) ^ k := by
  unfold uniformProb internalModified
  have hfilt : (Finset.univ.filter fun y : LeafPath h => min (commonPrefixLen x y + 1) h = k) =
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = k - 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt, card_commonPrefixLen_eq (by omega)]
  have hexp : h = (h - 1 - (k - 1)) + k := by omega
  have hden : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1 - (k - 1)) * (2 : ℝ) ^ k := by
    rw [← pow_add, ← hexp]
  rw [hden]
  push_cast
  have h1 : (2 : ℝ) ^ (h - 1 - (k - 1)) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Boundary case for internal routing nodes (`k = h`, `h ≥ 1`): both `y = x` and its sibling
modify all `h` internal nodes, so `Pr[internalModified x y = h] = 1 / 2^(h - 1)`. -/
theorem prob_internalModified_top {h : ℕ} (hh : 1 ≤ h) (x : LeafPath h) :
    uniformProb (fun y : LeafPath h => internalModified x y = h) = 1 / (2 : ℝ) ^ (h - 1) := by
  unfold uniformProb internalModified
  have hdisj : Disjoint
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h - 1)
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h) := by
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    omega
  have hunion : (Finset.univ.filter fun y : LeafPath h => min (commonPrefixLen x y + 1) h = h) =
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h - 1) ∪
      (Finset.univ.filter fun y : LeafPath h => commonPrefixLen x y = h) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hle := commonPrefixLen_le x y
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_commonPrefixLen_eq (by omega),
    card_commonPrefixLen_eq_height]
  have hsub : h - 1 - (h - 1) = 0 := Nat.sub_self _
  rw [hsub, pow_zero]
  have hexp : h = (h - 1) + 1 := by omega
  have hden : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
    rw [← pow_succ, ← hexp]
  rw [hden]
  push_cast
  have hpow : (2 : ℝ) ^ (h - 1) ≠ 0 := by positivity
  field_simp

/-! ### Exact expected number of modified nodes (`< 2`, `main.tex:401, 592`) -/

private theorem sum_leafPath_split {h : ℕ} (f : LeafPath (h + 1) → ℝ) :
    ∑ y : LeafPath (h + 1), f y =
      ∑ t : LeafPath h, f ((leafPathEquiv h).symm (false, t)) +
      ∑ t : LeafPath h, f ((leafPathEquiv h).symm (true, t)) := by
  rw [Fintype.sum_equiv (leafPathEquiv h) _ (fun bt => f ((leafPathEquiv h).symm bt))
    (fun y => by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Exact total count `∑_{y ∈ {0,1}^h} fullModified x y = 2 · 2^h - 1`. -/
theorem sum_fullModified (h : ℕ) (x : LeafPath h) :
    ∑ y : LeafPath h, (fullModified x y : ℝ) = 2 * (2 : ℝ) ^ h - 1 := by
  induction h with
  | zero =>
    simp [fullModified, commonPrefixLen_zero]
    norm_num
  | succ h ih =>
    rw [sum_leafPath_split]
    have hcard : (∑ _ : LeafPath h, (1 : ℝ)) = (2 : ℝ) ^ h := by
      simp
    cases hx0 : x 0
    · -- `x 0 = false`
      have hfalse : ∀ t : LeafPath h,
          (fullModified x ((leafPathEquiv h).symm (false, t)) : ℝ) =
            (fullModified (tailPath x) t : ℝ) + 1 := by
        intro t
        have h0 : ((leafPathEquiv h).symm (false, t)) 0 = false := rfl
        have ht : tailPath ((leafPathEquiv h).symm (false, t)) = t := rfl
        simp [fullModified, commonPrefixLen_succ_of_eq (hx0.trans h0.symm), ht]
      have htrue : ∀ t : LeafPath h,
          (fullModified x ((leafPathEquiv h).symm (true, t)) : ℝ) = 1 := by
        intro t
        have hne : x 0 ≠ ((leafPathEquiv h).symm (true, t)) 0 := by
          rw [hx0]; exact Bool.false_ne_true
        simp [fullModified, commonPrefixLen_succ_of_ne hne]
      simp_rw [hfalse, htrue, Finset.sum_add_distrib, ih (tailPath x), hcard]
      rw [pow_succ]
      ring
    · -- `x 0 = true`
      have hfalse : ∀ t : LeafPath h,
          (fullModified x ((leafPathEquiv h).symm (false, t)) : ℝ) = 1 := by
        intro t
        have hne : x 0 ≠ ((leafPathEquiv h).symm (false, t)) 0 := by
          rw [hx0]; exact Bool.noConfusion
        simp [fullModified, commonPrefixLen_succ_of_ne hne]
      have htrue : ∀ t : LeafPath h,
          (fullModified x ((leafPathEquiv h).symm (true, t)) : ℝ) =
            (fullModified (tailPath x) t : ℝ) + 1 := by
        intro t
        have h0 : ((leafPathEquiv h).symm (true, t)) 0 = true := rfl
        have ht : tailPath ((leafPathEquiv h).symm (true, t)) = t := rfl
        simp [fullModified, commonPrefixLen_succ_of_eq (hx0.trans h0.symm), ht]
      simp_rw [hfalse, htrue, Finset.sum_add_distrib, ih (tailPath x), hcard]
      rw [pow_succ]
      ring

/-- Exact total count `∑_{y ∈ {0,1}^h} internalModified x y = 2 · 2^h - 2` for `h ≥ 1`. -/
theorem sum_internalModified {h : ℕ} (hh : 1 ≤ h) (x : LeafPath h) :
    ∑ y : LeafPath h, (internalModified x y : ℝ) = 2 * (2 : ℝ) ^ h - 2 := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero =>
      rw [sum_leafPath_split]
      have hcard : (∑ _ : LeafPath 0, (1 : ℝ)) = 1 := by simp
      have hval : ∀ b : Bool, ∀ t : LeafPath 0,
          (internalModified x ((leafPathEquiv 0).symm (b, t)) : ℝ) = 1 := by
        intro b t
        unfold internalModified
        have hle := commonPrefixLen_le x ((leafPathEquiv 0).symm (b, t))
        have hmin : min (commonPrefixLen x ((leafPathEquiv 0).symm (b, t)) + 1) 1 = 1 := by omega
        rw [hmin]
        norm_num
      simp_rw [hval, hcard]
      norm_num
    | succ h' =>
      rw [sum_leafPath_split]
      have hcard : (∑ _ : LeafPath (h' + 1), (1 : ℝ)) = (2 : ℝ) ^ (h' + 1) := by
        simp
      have hih := ih (Nat.succ_pos h') (tailPath x)
      cases hx0 : x 0
      · have hfalse : ∀ t : LeafPath (h' + 1),
            (internalModified x ((leafPathEquiv (h' + 1)).symm (false, t)) : ℝ) =
              (internalModified (tailPath x) t : ℝ) + 1 := by
          intro t
          have h0 : ((leafPathEquiv (h' + 1)).symm (false, t)) 0 = false := rfl
          have ht : tailPath ((leafPathEquiv (h' + 1)).symm (false, t)) = t := rfl
          have hcpl : commonPrefixLen x ((leafPathEquiv (h' + 1)).symm (false, t)) =
              commonPrefixLen (tailPath x) t + 1 := by
            rw [commonPrefixLen_succ_of_eq (hx0.trans h0.symm), ht]
          unfold internalModified
          rw [hcpl]
          have hmin : min (commonPrefixLen (tailPath x) t + 1 + 1) (h' + 1 + 1) =
              min (commonPrefixLen (tailPath x) t + 1) (h' + 1) + 1 := by omega
          rw [hmin]
          push_cast
          rfl
        have htrue : ∀ t : LeafPath (h' + 1),
            (internalModified x ((leafPathEquiv (h' + 1)).symm (true, t)) : ℝ) = 1 := by
          intro t
          have hne : x 0 ≠ ((leafPathEquiv (h' + 1)).symm (true, t)) 0 := by
            rw [hx0]; exact Bool.false_ne_true
          unfold internalModified
          rw [commonPrefixLen_succ_of_ne hne]
          have hmin : min (0 + 1) (h' + 1 + 1) = 1 := by omega
          rw [hmin]
          norm_num
        simp_rw [hfalse, htrue, Finset.sum_add_distrib, hih, hcard]
        rw [pow_succ]
        ring
      · have hfalse : ∀ t : LeafPath (h' + 1),
            (internalModified x ((leafPathEquiv (h' + 1)).symm (false, t)) : ℝ) = 1 := by
          intro t
          have hne : x 0 ≠ ((leafPathEquiv (h' + 1)).symm (false, t)) 0 := by
            rw [hx0]; exact Bool.noConfusion
          unfold internalModified
          rw [commonPrefixLen_succ_of_ne hne]
          have hmin : min (0 + 1) (h' + 1 + 1) = 1 := by omega
          rw [hmin]
          norm_num
        have htrue : ∀ t : LeafPath (h' + 1),
            (internalModified x ((leafPathEquiv (h' + 1)).symm (true, t)) : ℝ) =
              (internalModified (tailPath x) t : ℝ) + 1 := by
          intro t
          have h0 : ((leafPathEquiv (h' + 1)).symm (true, t)) 0 = true := rfl
          have ht : tailPath ((leafPathEquiv (h' + 1)).symm (true, t)) = t := rfl
          have hcpl : commonPrefixLen x ((leafPathEquiv (h' + 1)).symm (true, t)) =
              commonPrefixLen (tailPath x) t + 1 := by
            rw [commonPrefixLen_succ_of_eq (hx0.trans h0.symm), ht]
          unfold internalModified
          rw [hcpl]
          have hmin : min (commonPrefixLen (tailPath x) t + 1 + 1) (h' + 1 + 1) =
              min (commonPrefixLen (tailPath x) t + 1) (h' + 1) + 1 := by omega
          rw [hmin]
          push_cast
          rfl
        simp_rw [hfalse, htrue, Finset.sum_add_distrib, hih, hcard]
        rw [pow_succ]
        ring

/-- Exact expected number of modified nodes on the full root-to-leaf path (`h + 1` nodes):
`E[fullModified x y] = 2 - 1 / 2^h` (`main.tex:592`). -/
theorem expected_fullModified_eq (h : ℕ) (x : LeafPath h) :
    uniformExpect (fun y : LeafPath h => (fullModified x y : ℝ)) = 2 - 1 / (2 : ℝ) ^ h := by
  unfold uniformExpect
  rw [sum_fullModified]
  have hpow : (2 : ℝ) ^ h ≠ 0 := by positivity
  field_simp

/-- Expected number of modified nodes on the full path is strictly less than `2`
(`main.tex:401, 592`). -/
theorem expected_fullModified_lt_two (h : ℕ) (x : LeafPath h) :
    uniformExpect (fun y : LeafPath h => (fullModified x y : ℝ)) < 2 := by
  rw [expected_fullModified_eq]
  have hpos : 0 < 1 / (2 : ℝ) ^ h := by positivity
  linarith

/-- Exact expected number of modified internal routing nodes (`h = log₂ N` nodes, `h ≥ 1`):
`E[internalModified x y] = 2 - 1 / 2^(h - 1)` (`main.tex:592`). -/
theorem expected_internalModified_eq {h : ℕ} (hh : 1 ≤ h) (x : LeafPath h) :
    uniformExpect (fun y : LeafPath h => (internalModified x y : ℝ)) =
      2 - 1 / (2 : ℝ) ^ (h - 1) := by
  unfold uniformExpect
  rw [sum_internalModified hh]
  have hexp : h = (h - 1) + 1 := by omega
  have hden : (2 : ℝ) ^ h = (2 : ℝ) ^ (h - 1) * 2 := by
    rw [← pow_succ, ← hexp]
  rw [hden]
  have hpow : (2 : ℝ) ^ (h - 1) ≠ 0 := by positivity
  field_simp

/-- Expected number of modified internal routing nodes is strictly less than `2`
(`main.tex:401, 592`). -/
theorem expected_internalModified_lt_two {h : ℕ} (hh : 1 ≤ h) (x : LeafPath h) :
    uniformExpect (fun y : LeafPath h => (internalModified x y : ℝ)) < 2 := by
  rw [expected_internalModified_eq hh]
  have hpos : 0 < 1 / (2 : ℝ) ^ (h - 1) := by positivity
  linarith

/-! ### Expected subsequent retry fetch cost (`main.tex:402, 594`) -/

/-- Fetch time for a path of `h` nodes incurring `misses` uncached RAM fetches (cost `R` each)
and `h - misses` cached fetches (cost `1` each) (`main.tex:594`). -/
@[expose]
def retryFetchCost (h : ℕ) (R : ℝ) (misses : ℕ) : ℝ :=
  (misses : ℝ) * R + ((h : ℝ) - (misses : ℝ))

/-- Exact expected fetch time of a subsequent retry on `ExtTree α h` after a uniformly random
concurrent path-copying update `y` (`main.tex:594`). -/
theorem expected_pathCopy_retry_cost_eq {α : Type u} {h : ℕ} (hh : 1 ≤ h)
    {nextAddr : ℕ} {t : ExtTree α h} {cache : Finset ℕ}
    (x : LeafPath h) (v : α) (R : ℝ)
    (hcached : ∀ a ∈ t.internalPathAddrs x, a ∈ cache)
    (hfresh : ∀ a ∈ cache, a < nextAddr) :
    uniformExpect (fun y : LeafPath h =>
        retryFetchCost h R
          (uncachedLoads cache ((t.pathCopy nextAddr y v).1.internalPathAddrs x))) =
      (2 - 1 / (2 : ℝ) ^ (h - 1)) * (R - 1) + (h : ℝ) := by
  have hcongr : ∀ y : LeafPath h,
      retryFetchCost h R
          (uncachedLoads cache ((t.pathCopy nextAddr y v).1.internalPathAddrs x)) =
        (internalModified x y : ℝ) * (R - 1) + (h : ℝ) := by
    intro y
    rw [ExtTree.uncachedLoads_pathCopy_internal x y v hcached hfresh]
    unfold retryFetchCost internalModified
    ring
  unfold uniformExpect
  simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hconst : (∑ _ : LeafPath h, (h : ℝ)) = (2 : ℝ) ^ h * (h : ℝ) := by
    simp
  rw [hconst, add_div, mul_div_right_comm]
  have hpow : (2 : ℝ) ^ h ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hpow]
  have hexp := expected_internalModified_eq hh x
  unfold uniformExpect at hexp
  rw [hexp]

/-- **Upper bound on expected subsequent retry time** (`main.tex:402, 594`): for `h ≥ 1` and
uncached load latency `R ≥ 1`, the expected time to traverse `h = log₂ N` internal nodes on a
subsequent retry after one uniformly random path-copying update is at most `2 * R + h - 2`. -/
theorem expected_pathCopy_retry_cost_le {α : Type u} {h : ℕ} (hh : 1 ≤ h)
    {nextAddr : ℕ} {t : ExtTree α h} {cache : Finset ℕ}
    (x : LeafPath h) (v : α) {R : ℝ} (hR : 1 ≤ R)
    (hcached : ∀ a ∈ t.internalPathAddrs x, a ∈ cache)
    (hfresh : ∀ a ∈ cache, a < nextAddr) :
    uniformExpect (fun y : LeafPath h =>
        retryFetchCost h R
          (uncachedLoads cache ((t.pathCopy nextAddr y v).1.internalPathAddrs x))) ≤
      2 * R + (h : ℝ) - 2 := by
  rw [expected_pathCopy_retry_cost_eq hh x v R hcached hfresh]
  have hpos : 0 ≤ 1 / (2 : ℝ) ^ (h - 1) := by positivity
  have hR' : 0 ≤ R - 1 := by linarith
  nlinarith

end Papers.arxiv_2212_00521
