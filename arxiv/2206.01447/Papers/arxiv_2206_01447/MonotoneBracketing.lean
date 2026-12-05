module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laya Ghodrati, Victor M. Panaretos,
   "Minimax Rate for Optimal Transport Regression Between Distributions", arXiv:2206.01447v1,
   https://arxiv.org/abs/2206.01447. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01447.Defs
public import Papers.arxiv_2206_01447.IsotonicEmbedding
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing

/-!
# $L^2(\mathrm{Unif}([0, 1]))$ Bracketing Entropy of Monotone Transport Maps

Formalization of the $O(1/\eta)$ bracketing entropy bound of van der Vaart & Wellner (1996,
Theorem 2.7.5) for monotone maps $[0, 1] \to [0, 1]$, used on lines 232–236 of
`paper.tex` (`arXiv:2206.01447v1`):
- Recursive adaptive dyadic partition tree (`DyadicTree`, `buildTree`) splitting every interval up
  to depth $2k$ and subdividing further up to depth $6k$ whenever vertical oscillation exceeds
  $2 \cdot 2^{-\mathrm{precExp}(k, r)}$ with
  $\mathrm{precExp}(k, r) = 2k - \lfloor (r - 2k)/2 \rfloor$.
- Conversion of each leaf partition and monotone boundary grid sequence on $\{0, \dots, 2^{2k}\}$
  into a measurable step-function bracket `(l, u)` sandwiching $T$ everywhere on $[0, 1]$.
- Squared $L^2(\mathrm{Unif}([0, 1]))$ width bound $\int (u - l)^2 \le 276 \cdot 2^{-4k} \le
  (17 \cdot 2^{-2k})^2$ via telescoping jump counts at each depth.
- Injectivity of the binary-tree plus stars-and-bars encoding into
  $\mathcal{P}(\mathrm{Fin}\,N_1) \times \mathcal{P}(\mathrm{Fin}\,N_2)$ with
  $N_1 + N_2 \le 22 \cdot 2^{2k}$, yielding $\log |\mathcal{B}| \le (1496 \log 2)/\eta$.

## Main declarations

- `exists_monotone_l2BracketingCover`: existence of a universal constant $K > 0$ such that
  `optimalTransportMapSet 0 1 unitIntervalUniform` admits a finite measurable
  $L^2(\mathrm{Unif}([0, 1]))$ $\eta$-bracketing cover $\mathcal{B}$ with
  $\log |\mathcal{B}| \le K / \eta$ for all $\eta \in (0, 1]$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2206.01447v1`), Section 3,
lines 232–236 (citing van der Vaart & Wellner 1996, Theorem 2.7.5).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_01447

open scoped Papers.arxiv_2206_01447

section DyadicPartition

/-- Clamping a real number into `DomainInterval 0 1`. -/
private def clamp01 (x : ℝ) : DomainInterval 0 1 :=
  ⟨max 0 (min 1 x), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩
private lemma clamp01_val_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clamp01 x : ℝ) = x := by simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]
private lemma clamp01_mono : Monotone clamp01 :=
  fun _ _ hxy ↦ Subtype.coe_le_coe.mp (max_le_max le_rfl (min_le_min le_rfl hxy))

/-- Closed dyadic subinterval $[j \cdot 2^{-r}, (j + 1) \cdot 2^{-r}] \subseteq \mathbb{R}$. -/
private def dyadicIcc (r j : ℕ) : Set ℝ :=
  Set.Icc ((j : ℝ) / (2 : ℝ) ^ r) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)
private lemma dyadicIcc_subset_Icc_zero_one {r j : ℕ} (hj : j < 2 ^ r) :
    dyadicIcc r j ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.succ_le_of_lt hj))⟩
private lemma dyadicIcc_left_le_right (r j : ℕ) :
    (j : ℝ) / (2 : ℝ) ^ r ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity)
private lemma dyadicIcc_sub (r j : ℕ) :
    ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r - (j : ℝ) / (2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℤ)) := by
  push_cast; rw [← sub_div, add_sub_cancel_left, one_div, zpow_neg, zpow_natCast]

/-- Left dyadic endpoint of $(r, j)$ clamped into $[0, 1]$. -/
private def leftPt (r j : ℕ) : DomainInterval 0 1 := clamp01 ((j : ℝ) / (2 : ℝ) ^ r)
/-- Right dyadic endpoint of $(r, j)$ clamped into $[0, 1]$. -/
private def rightPt (r j : ℕ) : DomainInterval 0 1 := clamp01 (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)
private lemma leftPt_le_rightPt (r j : ℕ) : leftPt r j ≤ rightPt r j :=
  clamp01_mono (dyadicIcc_left_le_right r j)
private lemma leftPt_left_child (r j : ℕ) : leftPt (r + 1) (2 * j) = leftPt r j := by
  simp only [leftPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ']; congr 1; ring

private lemma rightPt_right_child (r j : ℕ) : rightPt (r + 1) (2 * j + 1) = rightPt r j := by
  simp only [rightPt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ']
  congr 1; ring

private lemma rightPt_left_child_eq_leftPt_right_child (r j : ℕ) :
    rightPt (r + 1) (2 * j) = leftPt (r + 1) (2 * j + 1) := rfl

private lemma leftPt_le_of_mem_dyadicIcc {r j : ℕ} {x : DomainInterval 0 1}
    (hx : (x : ℝ) ∈ dyadicIcc r j) : leftPt r j ≤ x := by
  rw [← Subtype.ext (clamp01_val_of_mem_Icc x.2)]; exact clamp01_mono hx.1

private lemma le_rightPt_of_mem_dyadicIcc {r j : ℕ} {x : DomainInterval 0 1}
    (hx : (x : ℝ) ∈ dyadicIcc r j) : x ≤ rightPt r j := by
  rw [← Subtype.ext (clamp01_val_of_mem_Icc x.2)]; exact clamp01_mono hx.2

private lemma mem_dyadicIcc_children {r j : ℕ} {x : ℝ} (hx : x ∈ dyadicIcc r j) :
    x ∈ dyadicIcc (r + 1) (2 * j) ∨ x ∈ dyadicIcc (r + 1) (2 * j + 1) := by
  have hL : (j : ℝ) / (2 : ℝ) ^ r = ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) := by
    push_cast; rw [pow_succ']; ring
  have hR : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ r =
      (((2 * j + 1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1) := by
    push_cast; rw [pow_succ']; ring
  rcases le_or_gt x (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) with hle | hgt
  · exact Or.inl ⟨hL ▸ hx.1, hle⟩
  · exact Or.inr ⟨hgt.le, hR ▸ hx.2⟩

/-- Vertical precision exponent at depth $r \ge 2k$: $p(r) = 2k - \lfloor (r - 2k)/2 \rfloor$. -/
private def precExp (k r : ℕ) : ℕ := 2 * k - (r - 2 * k) / 2

private lemma precExp_le_two_mul (k r : ℕ) : precExp k r ≤ 2 * k := Nat.sub_le _ _
private lemma precExp_two_mul (k : ℕ) : precExp k (2 * k) = 2 * k := by simp [precExp]
private lemma precExp_pred_le_succ (k r : ℕ) : precExp k (r - 1) ≤ precExp k r + 1 := by
  simp only [precExp]; omega
private lemma precExp_add_depth_ge {k d : ℕ} (hd : d < 4 * k) :
    4 * k + d / 2 ≤ precExp k (2 * k + d) + (2 * k + d) := by simp only [precExp]; omega
private lemma precExp_le_two_mul_sub_half {k d : ℕ} (hd : d < 4 * k) :
    precExp k (2 * k + d) ≤ 2 * k - d / 2 := by simp only [precExp]; omega
private lemma precExp_six_mul_sub_one {k : ℕ} (hk : 1 ≤ k) : precExp k (6 * k - 1) = 1 := by
  simp only [precExp]; omega

/-- Binary tree representing an adaptive dyadic partition of $[0, 1]$. -/
private inductive DyadicTree
  | leaf (r j : ℕ)
  | node (left right : DyadicTree)

/-- Recursive dyadic partition tree for $f : [0, 1] \to [0, 1]$ at scale parameter $k \ge 1$. -/
private def buildTree (k : ℕ) (f : DomainInterval 0 1 → ℝ) (r j : ℕ) : DyadicTree :=
  if hr : r < 6 * k then
    if r < 2 * k then
      .node (buildTree k f (r + 1) (2 * j)) (buildTree k f (r + 1) (2 * j + 1))
    else
      let p := precExp k r
      let a := Nat.floor ((2 : ℝ) ^ p * f (leftPt r j))
      let b := Nat.ceil ((2 : ℝ) ^ p * f (rightPt r j))
      if 2 < b - a then
        .node (buildTree k f (r + 1) (2 * j)) (buildTree k f (r + 1) (2 * j + 1))
      else .leaf r j
  else .leaf r j
termination_by 6 * k - r

private def DyadicTree.toLeaves : DyadicTree → List (ℕ × ℕ)
  | .leaf r j => [(r, j)]
  | .node L R => L.toLeaves ++ R.toLeaves

private lemma DyadicTree.toLeaves_ne_nil (t : DyadicTree) : t.toLeaves ≠ [] := by
  induction t <;> simp [DyadicTree.toLeaves, *]

private def DyadicTree.nodeCount : DyadicTree → ℕ
  | .leaf _ _ => 1
  | .node L R => 1 + L.nodeCount + R.nodeCount

private def DyadicTree.leafCount : DyadicTree → ℕ
  | .leaf _ _ => 1
  | .node L R => L.leafCount + R.leafCount

private def DyadicTree.splitCount : DyadicTree → ℕ
  | .leaf _ _ => 0
  | .node L R => 1 + L.splitCount + R.splitCount

private lemma DyadicTree.length_toLeaves (t : DyadicTree) : t.toLeaves.length = t.leafCount := by
  induction t <;> simp [DyadicTree.toLeaves, DyadicTree.leafCount, *]

private lemma DyadicTree.leafCount_eq_splitCount_add_one (t : DyadicTree) :
    t.leafCount = t.splitCount + 1 := by
  induction t <;> simp [DyadicTree.leafCount, DyadicTree.splitCount, *]; omega

private lemma DyadicTree.nodeCount_eq_two_mul_splitCount_add_one (t : DyadicTree) :
    t.nodeCount = 2 * t.splitCount + 1 := by
  induction t <;> simp [DyadicTree.nodeCount, DyadicTree.splitCount, *]; omega

private def DyadicTree.splitCountAt : ℕ → DyadicTree → ℕ
  | _, .leaf _ _ => 0
  | 0, .node _ _ => 1
  | d + 1, .node L R => L.splitCountAt d + R.splitCountAt d

private def DyadicTree.leafCountAt : ℕ → DyadicTree → ℕ
  | 0, .leaf _ _ => 1
  | _ + 1, .leaf _ _ => 0
  | 0, .node _ _ => 0
  | d + 1, .node L R => L.leafCountAt d + R.leafCountAt d

private lemma DyadicTree.leafCountAt_succ_le (d : ℕ) (t : DyadicTree) :
    t.leafCountAt (d + 1) ≤ 2 * t.splitCountAt d := by
  induction t generalizing d with
  | leaf _ _ => simp [DyadicTree.leafCountAt, DyadicTree.splitCountAt]
  | node L R ihL ihR =>
    cases d with
    | zero =>
      have hL : L.leafCountAt 0 ≤ 1 := by cases L <;> simp [DyadicTree.leafCountAt]
      have hR : R.leafCountAt 0 ≤ 1 := by cases R <;> simp [DyadicTree.leafCountAt]
      simp only [DyadicTree.leafCountAt, DyadicTree.splitCountAt]; omega
    | succ d =>
      simp only [DyadicTree.leafCountAt, DyadicTree.splitCountAt]
      have := ihL d; have := ihR d; omega

/-- Structural validity stating that `t` covers the dyadic node `(r, j)` with depths `≤ D`. -/
private def ValidTree (D r j : ℕ) : DyadicTree → Prop
  | .leaf r' j' => r' = r ∧ j' = j ∧ r ≤ D
  | .node L R => r < D ∧ ValidTree D (r + 1) (2 * j) L ∧ ValidTree D (r + 1) (2 * j + 1) R

private lemma validTree_buildTree (k : ℕ) (f : DomainInterval 0 1 → ℝ) {r j : ℕ}
    (hr : r ≤ 6 * k) : ValidTree (6 * k) r j (buildTree k f r j) := by
  unfold buildTree
  by_cases h1 : r < 6 * k
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : r < 2 * k
    · simp only [h2, ↓reduceIte]
      exact ⟨h1, validTree_buildTree k f (by omega), validTree_buildTree k f (by omega)⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 2 < Nat.ceil ((2 : ℝ) ^ precExp k r * f (rightPt r j)) -
          Nat.floor ((2 : ℝ) ^ precExp k r * f (leftPt r j))
      · simp only [h3, ↓reduceIte]
        exact ⟨h1, validTree_buildTree k f (by omega), validTree_buildTree k f (by omega)⟩
      · simp only [h3, ↓reduceIte]; exact ⟨rfl, rfl, hr⟩
  · simp only [h1, ↓reduceDIte]; exact ⟨rfl, rfl, hr⟩
termination_by 6 * k - r

private lemma splitCount_eq_sum_splitCountAt {D r j : ℕ} {t : DyadicTree}
    (hv : ValidTree D r j t) :
    t.splitCount = ∑ d ∈ Finset.range (D - r), t.splitCountAt d := by
  induction t generalizing r j with
  | leaf _ _ => simp [DyadicTree.splitCount, DyadicTree.splitCountAt]
  | node L R ihL ihR =>
    rcases hv with ⟨hrD, hvL, hvR⟩
    have hsub : D - r = (D - (r + 1)) + 1 := by omega
    rw [hsub, Finset.sum_range_succ', DyadicTree.splitCount, DyadicTree.splitCountAt,
      ihL hvL, ihR hvR]
    simp only [DyadicTree.splitCountAt, Finset.sum_add_distrib]; omega

private lemma sum_toLeaves_depth_eq {D r j : ℕ} {t : DyadicTree} (hv : ValidTree D r j t)
    (w : ℕ → ℝ) :
    (t.toLeaves.map (fun p ↦ w p.1)).sum =
      ∑ d ∈ Finset.range (D - r + 1), (t.leafCountAt d : ℝ) * w (r + d) := by
  induction t generalizing r j with
  | leaf r' j' =>
    rcases hv with ⟨hr', hj', hrD⟩; subst r' j'
    rw [show D - r + 1 = (D - r) + 1 from rfl, Finset.sum_range_succ']
    simp [DyadicTree.toLeaves, DyadicTree.leafCountAt]
  | node L R ihL ihR =>
    rcases hv with ⟨hrD, hvL, hvR⟩
    have hsub : D - r + 1 = (D - (r + 1) + 1) + 1 := by omega
    rw [hsub, Finset.sum_range_succ', DyadicTree.toLeaves, List.map_append, List.sum_append,
      ihL hvL, ihR hvR, ← Finset.sum_add_distrib]
    simp only [DyadicTree.leafCountAt, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hr1 : r + 1 + d = r + (d + 1) := by omega
    rw [hr1]; ring

private lemma validTree_leaf_props {D r j : ℕ} {t : DyadicTree} (hv : ValidTree D r j t)
    (hj : j < 2 ^ r) {p : ℕ × ℕ} (hp : p ∈ t.toLeaves) :
    r ≤ p.1 ∧ p.1 ≤ D ∧ p.2 < 2 ^ p.1 := by
  induction t generalizing r j with
  | leaf r' j' =>
    rcases hv with ⟨hr', hj', hrD⟩; subst r' j'
    simp only [DyadicTree.toLeaves, List.mem_singleton] at hp; rw [hp]; exact ⟨le_rfl, hrD, hj⟩
  | node L R ihL ihR =>
    rcases hv with ⟨_, hvL, hvR⟩
    simp only [DyadicTree.toLeaves, List.mem_append] at hp
    rcases hp with hpL | hpR
    · obtain ⟨h1, h2, h3⟩ := ihL hvL (by rw [pow_succ']; omega) hpL; exact ⟨by omega, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ihR hvR (by rw [pow_succ']; omega) hpR; exact ⟨by omega, h2, h3⟩

private lemma validTree_covers_point {D r j : ℕ} {t : DyadicTree} (hv : ValidTree D r j t)
    {x : DomainInterval 0 1} (hx : (x : ℝ) ∈ dyadicIcc r j) :
    ∃ p ∈ t.toLeaves, (x : ℝ) ∈ dyadicIcc p.1 p.2 := by
  induction t generalizing r j with
  | leaf r' j' =>
    rcases hv with ⟨hr', hj', _⟩; subst r' j'; exact ⟨(r, j), by simp [DyadicTree.toLeaves], hx⟩
  | node L R ihL ihR =>
    rcases hv with ⟨_, hvL, hvR⟩
    rcases mem_dyadicIcc_children hx with hxL | hxR
    · obtain ⟨p, hp, hxp⟩ := ihL hvL hxL; exact ⟨p, List.mem_append_left _ hp, hxp⟩
    · obtain ⟨p, hp, hxp⟩ := ihR hvR hxR; exact ⟨p, List.mem_append_right _ hp, hxp⟩

private lemma validTree_endpoints_and_chain {D r j : ℕ} {t : DyadicTree}
    (hv : ValidTree D r j t) :
    (∀ p, t.toLeaves.head? = some p → leftPt p.1 p.2 = leftPt r j) ∧
    (∀ p, t.toLeaves.getLast? = some p → rightPt p.1 p.2 = rightPt r j) ∧
    t.toLeaves.IsChain (fun p₁ p₂ ↦ rightPt p₁.1 p₁.2 = leftPt p₂.1 p₂.2) := by
  induction t generalizing r j with
  | leaf r' j' =>
    rcases hv with ⟨hr', hj', _⟩; subst hr' hj'; simp [DyadicTree.toLeaves]
  | node L R ihL ihR =>
    rcases hv with ⟨_, hvL, hvR⟩
    obtain ⟨hheadL, hlastL, hchainL⟩ := ihL hvL
    obtain ⟨hheadR, hlastR, hchainR⟩ := ihR hvR
    simp only [DyadicTree.toLeaves]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [List.head?_append_of_ne_nil _ (DyadicTree.toLeaves_ne_nil L)] at hp
      exact (hheadL p hp).trans (leftPt_left_child r j)
    · intro p hp
      rw [List.getLast?_append_of_ne_nil _ (DyadicTree.toLeaves_ne_nil R)] at hp
      exact (hlastR p hp).trans (rightPt_right_child r j)
    · refine hchainL.append hchainR fun p₁ hp₁ p₂ hp₂ ↦ ?_
      rw [(hlastL p₁ hp₁), (hheadR p₂ hp₂), rightPt_left_child_eq_leftPt_right_child]

private lemma buildTree_leaf_props (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) {r j : ℕ} (hr : r ≤ 6 * k) {p : ℕ × ℕ}
    (hp : p ∈ (buildTree k f r j).toLeaves) :
    2 * k ≤ p.1 ∧ p.1 ≤ 6 * k ∧
      (p.1 < 6 * k → f (rightPt p.1 p.2) - f (leftPt p.1 p.2) ≤
        2 * (2 : ℝ) ^ (-(precExp k p.1 : ℤ))) := by
  unfold buildTree at hp
  by_cases h1 : r < 6 * k
  · simp only [h1, ↓reduceDIte] at hp
    by_cases h2 : r < 2 * k
    · simp only [h2, ↓reduceIte, DyadicTree.toLeaves, List.mem_append] at hp
      rcases hp with hpL | hpR
      · exact buildTree_leaf_props k hf0 (by omega) hpL
      · exact buildTree_leaf_props k hf0 (by omega) hpR
    · simp only [h2, ↓reduceIte] at hp
      by_cases h3 : 2 < Nat.ceil ((2 : ℝ) ^ precExp k r * f (rightPt r j)) -
          Nat.floor ((2 : ℝ) ^ precExp k r * f (leftPt r j))
      · simp only [h3, ↓reduceIte, DyadicTree.toLeaves, List.mem_append] at hp
        rcases hp with hpL | hpR
        · exact buildTree_leaf_props k hf0 (by omega) hpL
        · exact buildTree_leaf_props k hf0 (by omega) hpR
      · simp only [h3, ↓reduceIte, DyadicTree.toLeaves, List.mem_singleton] at hp; subst hp
        refine ⟨by omega, hr, fun _ ↦ ?_⟩
        set q := precExp k r
        set a := Nat.floor ((2 : ℝ) ^ q * f (leftPt r j))
        set b := Nat.ceil ((2 : ℝ) ^ q * f (rightPt r j))
        have hba : b - a ≤ 2 := by omega
        have ha : (a : ℝ) ≤ (2 : ℝ) ^ q * f (leftPt r j) :=
          Nat.floor_le (mul_nonneg (by positivity) (hf0 _))
        have hb : (2 : ℝ) ^ q * f (rightPt r j) ≤ (b : ℝ) := Nat.le_ceil _
        have hba_real : (b : ℝ) - (a : ℝ) ≤ 2 := by
          by_cases hab : a ≤ b
          · rw [← Nat.cast_sub hab]; exact_mod_cast hba
          · push Not at hab; have hlt : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hab; linarith
        have hmul : (2 : ℝ) ^ q * (f (rightPt r j) - f (leftPt r j)) ≤ 2 := by linarith
        simpa only [div_eq_mul_inv, zpow_neg, zpow_natCast] using
          (le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)).mpr hmul
  · simp only [h1, ↓reduceDIte, DyadicTree.toLeaves, List.mem_singleton] at hp; subst hp
    exact ⟨by omega, hr, fun hlt ↦ absurd hlt h1⟩
termination_by 6 * k - r

private lemma leafCountAt_buildTree_eq_zero_of_lt (k : ℕ) (f : DomainInterval 0 1 → ℝ)
    {r j d : ℕ} (hrd : r ≤ d) (hd2k : d < 2 * k) :
    (buildTree k f r j).leafCountAt (d - r) = 0 := by
  unfold buildTree
  simp only [show r < 6 * k by omega, ↓reduceDIte, show r < 2 * k by omega, ↓reduceIte]
  rcases eq_or_lt_of_le hrd with rfl | hlt
  · simp [DyadicTree.leafCountAt]
  · rw [show d - r = (d - (r + 1)) + 1 by omega, DyadicTree.leafCountAt,
      leafCountAt_buildTree_eq_zero_of_lt k f (r := r + 1) (j := 2 * j) (by omega) hd2k,
      leafCountAt_buildTree_eq_zero_of_lt k f (r := r + 1) (j := 2 * j + 1) (by omega) hd2k]
termination_by 6 * k - r

private lemma splitCountAt_buildTree_le_two_pow (k : ℕ) (f : DomainInterval 0 1 → ℝ)
    {r j d : ℕ} (hrd : r ≤ d) :
    ((buildTree k f r j).splitCountAt (d - r) : ℝ) ≤ (2 : ℝ) ^ (d - r) := by
  unfold buildTree
  by_cases h1 : r < 6 * k
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : r < 2 * k
    · simp only [h2, ↓reduceIte]
      rcases eq_or_lt_of_le hrd with rfl | hlt
      · simp [DyadicTree.splitCountAt]
      · rw [show d - r = (d - (r + 1)) + 1 by omega, DyadicTree.splitCountAt, Nat.cast_add,
          pow_succ]
        have ihL := splitCountAt_buildTree_le_two_pow k f (r := r + 1) (j := 2 * j) (d := d)
          (by omega)
        have ihR := splitCountAt_buildTree_le_two_pow k f (r := r + 1) (j := 2 * j + 1) (d := d)
          (by omega)
        linarith
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 2 < Nat.ceil ((2 : ℝ) ^ precExp k r * f (rightPt r j)) -
          Nat.floor ((2 : ℝ) ^ precExp k r * f (leftPt r j))
      · simp only [h3, ↓reduceIte]
        rcases eq_or_lt_of_le hrd with rfl | hlt
        · simp [DyadicTree.splitCountAt]
        · rw [show d - r = (d - (r + 1)) + 1 by omega, DyadicTree.splitCountAt, Nat.cast_add,
            pow_succ]
          have ihL := splitCountAt_buildTree_le_two_pow k f (r := r + 1) (j := 2 * j) (d := d)
            (by omega)
          have ihR := splitCountAt_buildTree_le_two_pow k f (r := r + 1) (j := 2 * j + 1) (d := d)
            (by omega)
          linarith
      · simp only [h3, ↓reduceIte, DyadicTree.splitCountAt, Nat.cast_zero]; positivity
  · simp only [h1, ↓reduceDIte, DyadicTree.splitCountAt, Nat.cast_zero]; positivity
termination_by 6 * k - r

private lemma splitCountAt_buildTree_le_jump (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) {r j d : ℕ}
    (hrd : r ≤ d) (hd2k : 2 * k ≤ d) :
    ((buildTree k f r j).splitCountAt (d - r) : ℝ) ≤
      (2 : ℝ) ^ (precExp k d) * (f (rightPt r j) - f (leftPt r j)) := by
  have hnonneg : 0 ≤ (2 : ℝ) ^ (precExp k d) * (f (rightPt r j) - f (leftPt r j)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hf_mono (leftPt_le_rightPt r j)))
  unfold buildTree
  by_cases h1 : r < 6 * k
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : r < 2 * k
    · simp only [h2, ↓reduceIte]
      have hlt : r < d := by omega
      rw [show d - r = (d - (r + 1)) + 1 by omega, DyadicTree.splitCountAt, Nat.cast_add]
      have ihL := splitCountAt_buildTree_le_jump k hf_mono hf0 (r := r + 1) (j := 2 * j)
        (d := d) (by omega) hd2k
      have ihR := splitCountAt_buildTree_le_jump k hf_mono hf0 (r := r + 1) (j := 2 * j + 1)
        (d := d) (by omega) hd2k
      rw [leftPt_left_child, rightPt_left_child_eq_leftPt_right_child] at ihL
      rw [rightPt_right_child] at ihR; linarith
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 2 < Nat.ceil ((2 : ℝ) ^ precExp k r * f (rightPt r j)) -
          Nat.floor ((2 : ℝ) ^ precExp k r * f (leftPt r j))
      · simp only [h3, ↓reduceIte]
        rcases eq_or_lt_of_le hrd with rfl | hlt
        · simp only [Nat.sub_self, DyadicTree.splitCountAt, Nat.cast_one]
          set q := precExp k r
          set a := Nat.floor ((2 : ℝ) ^ q * f (leftPt r j))
          set b := Nat.ceil ((2 : ℝ) ^ q * f (rightPt r j))
          have ha : (2 : ℝ) ^ q * f (leftPt r j) - 1 < (a : ℝ) := Nat.sub_one_lt_floor _
          have hb : (b : ℝ) < (2 : ℝ) ^ q * f (rightPt r j) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg (by positivity) (hf0 _))
          have hba : (3 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
            rw [← Nat.cast_sub (by omega : a ≤ b)]; exact_mod_cast h3
          linarith
        · rw [show d - r = (d - (r + 1)) + 1 by omega, DyadicTree.splitCountAt, Nat.cast_add]
          have ihL := splitCountAt_buildTree_le_jump k hf_mono hf0 (r := r + 1) (j := 2 * j)
            (d := d) (by omega) hd2k
          have ihR := splitCountAt_buildTree_le_jump k hf_mono hf0 (r := r + 1) (j := 2 * j + 1)
            (d := d) (by omega) hd2k
          rw [leftPt_left_child, rightPt_left_child_eq_leftPt_right_child] at ihL
          rw [rightPt_right_child] at ihR; linarith
      · simp only [h3, ↓reduceIte, DyadicTree.splitCountAt, Nat.cast_zero]; exact hnonneg
  · simp only [h1, ↓reduceDIte, DyadicTree.splitCountAt, Nat.cast_zero]; exact hnonneg
termination_by 6 * k - r

private lemma splitCountAt_root_le_two_pow_precExp (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {d : ℕ} (hd2k : 2 * k ≤ d) :
    ((buildTree k f 0 0).splitCountAt d : ℝ) ≤ (2 : ℝ) ^ (precExp k d) := by
  have h := splitCountAt_buildTree_le_jump k hf_mono hf0 (r := 0) (j := 0) (d := d)
    (Nat.zero_le d) hd2k
  simp only [Nat.sub_zero] at h
  have hdiff : f (rightPt 0 0) - f (leftPt 0 0) ≤ 1 := by
    linarith [hf1 (rightPt 0 0), hf0 (leftPt 0 0)]
  exact h.trans (mul_le_of_le_one_right (by positivity) hdiff)

end DyadicPartition

section GeometricBounds

private lemma sum_range_div_two_le (g : ℕ → ℝ) (hg : ∀ q, 0 ≤ g q) (m : ℕ) :
    (∑ d ∈ Finset.range m, g (d / 2)) ≤ 2 * ∑ q ∈ Finset.range (m / 2 + 1), g q := by
  have hsub : Finset.range m ⊆
      (Finset.range (m / 2 + 1)).biUnion (fun q ↦ {2 * q, 2 * q + 1}) := by
    intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_biUnion]
    refine ⟨d / 2, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hdisj : ((Finset.range (m / 2 + 1) : Set ℕ)).PairwiseDisjoint
      (fun q ↦ ({2 * q, 2 * q + 1} : Finset ℕ)) := fun q₁ _ q₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2; omega
  calc (∑ d ∈ Finset.range m, g (d / 2))
      ≤ ∑ d ∈ (Finset.range (m / 2 + 1)).biUnion (fun q ↦ {2 * q, 2 * q + 1}), g (d / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg _
    _ = ∑ q ∈ Finset.range (m / 2 + 1), ∑ d ∈ ({2 * q, 2 * q + 1} : Finset ℕ), g (d / 2) :=
        Finset.sum_biUnion hdisj
    _ = 2 * ∑ q ∈ Finset.range (m / 2 + 1), g q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_pair (by omega), show (2 * q) / 2 = q by omega,
          show (2 * q + 1) / 2 = q by omega]; ring

private lemma sum_two_pow_sub_half_le {n m : ℕ} (hm : m ≤ 2 * n) :
    (∑ d ∈ Finset.range m, (2 : ℝ) ^ (n - d / 2)) ≤ 4 * (2 : ℝ) ^ n := by
  have hpair := sum_range_div_two_le (fun q ↦ (2 : ℝ) ^ (n - q)) (fun _ ↦ by positivity) m
  have hgeom : ∀ M : ℕ, M ≤ n + 1 →
      (∑ q ∈ Finset.range M, (2 : ℝ) ^ (n - q)) ≤ 2 * (2 : ℝ) ^ n := by
    intro M hM
    suffices h : (∑ q ∈ Finset.range M, (2 : ℝ) ^ (n - q)) +
        (if M = 0 then (2 : ℝ) ^ n else (2 : ℝ) ^ (n + 1 - M)) ≤ 2 * (2 : ℝ) ^ n by
      have hpos : 0 ≤ (if M = 0 then (2 : ℝ) ^ n else (2 : ℝ) ^ (n + 1 - M)) := by
        split_ifs <;> positivity
      linarith
    induction M with
    | zero => simp
    | succ M ih =>
      have ih' := ih (by omega); rw [Finset.sum_range_succ]
      rcases eq_or_ne M 0 with rfl | hM0
      · simp; linarith
      · simp only [hM0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih' ⊢
        have hrel : (2 : ℝ) ^ (n + 1 - M) =
            (2 : ℝ) ^ (n - M) + (2 : ℝ) ^ (n + 1 - (M + 1)) := by
          rw [show n + 1 - M = (n - M) + 1 by omega, show n + 1 - (M + 1) = n - M by omega,
            pow_succ']; ring
        linarith
  linarith [hgeom (m / 2 + 1) (by omega)]

private lemma sum_zpow_neg_half_le (m : ℕ) :
    (∑ d ∈ Finset.range m, (2 : ℝ) ^ (-(((d / 2 : ℕ) : ℤ)))) ≤ 4 := by
  have hpair := sum_range_div_two_le (fun q ↦ (2 : ℝ) ^ (-(q : ℤ))) (fun _ ↦ by positivity) m
  have hgeom : ∀ M : ℕ, (∑ q ∈ Finset.range M, (2 : ℝ) ^ (-(q : ℤ))) ≤
      2 - (2 : ℝ) ^ (1 - (M : ℤ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hrel : (2 : ℝ) ^ (1 - (M : ℤ)) =
          (2 : ℝ) ^ (-(M : ℤ)) + (2 : ℝ) ^ (1 - ((M + 1 : ℕ) : ℤ)) := by
        have h1 : (1 - (M : ℤ)) = (-(M : ℤ)) + 1 := by ring
        have h2 : (1 - ((M + 1 : ℕ) : ℤ)) = -(M : ℤ) := by push_cast; ring
        rw [h1, h2, zpow_add₀ (by norm_num), zpow_one]; ring
      linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - ((m / 2 + 1 : ℕ) : ℤ)) := by positivity
  linarith [hgeom (m / 2 + 1)]

private lemma splitCount_buildTree_le (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (buildTree k f 0 0).splitCount ≤ 5 * 2 ^ (2 * k) := by
  set t := buildTree k f 0 0
  have hv : ValidTree (6 * k) 0 0 t := validTree_buildTree k f (Nat.zero_le _)
  have hsum : (t.splitCount : ℝ) = ∑ d ∈ Finset.range (6 * k), (t.splitCountAt d : ℝ) := by
    have := splitCount_eq_sum_splitCountAt hv; simp only [Nat.sub_zero] at this; exact_mod_cast this
  have hsplit_range : (∑ d ∈ Finset.range (6 * k), (t.splitCountAt d : ℝ)) =
      (∑ d ∈ Finset.range (2 * k), (t.splitCountAt d : ℝ)) +
        (∑ m ∈ Finset.range (4 * k), (t.splitCountAt (2 * k + m) : ℝ)) := by
    rw [show 6 * k = 2 * k + 4 * k by omega, Finset.sum_range_add]
  have hpart1 : (∑ d ∈ Finset.range (2 * k), (t.splitCountAt d : ℝ)) ≤ (2 : ℝ) ^ (2 * k) := by
    calc (∑ d ∈ Finset.range (2 * k), (t.splitCountAt d : ℝ))
        ≤ ∑ d ∈ Finset.range (2 * k), (2 : ℝ) ^ d := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          simpa using splitCountAt_buildTree_le_two_pow k f (r := 0) (j := 0) (d := d)
            (Nat.zero_le d)
      _ = (2 : ℝ) ^ (2 * k) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (2 * k); linarith
      _ ≤ (2 : ℝ) ^ (2 * k) := by linarith
  have hpart2 : (∑ m ∈ Finset.range (4 * k), (t.splitCountAt (2 * k + m) : ℝ)) ≤
      4 * (2 : ℝ) ^ (2 * k) := by
    calc (∑ m ∈ Finset.range (4 * k), (t.splitCountAt (2 * k + m) : ℝ))
        ≤ ∑ m ∈ Finset.range (4 * k), (2 : ℝ) ^ (2 * k - m / 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          exact (splitCountAt_root_le_two_pow_precExp k hf_mono hf0 hf1 (by omega)).trans
            (pow_le_pow_right₀ (by norm_num) (precExp_le_two_mul_sub_half hm))
      _ ≤ 4 * (2 : ℝ) ^ (2 * k) := sum_two_pow_sub_half_le (by omega)
  have hreal : (t.splitCount : ℝ) ≤ ((5 * 2 ^ (2 * k) : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast hreal

end GeometricBounds

section StepBrackets

/-- A single piecewise-constant bracket interval on `[j * 2^(-r), (j + 1) * 2^(-r)]`. -/
private structure LeafInterval where
  r : ℕ
  j : ℕ
  hj : j < 2 ^ r
  lo : ℝ
  hi : ℝ
  hlo0 : 0 ≤ lo
  hlo1 : lo ≤ 1
  hhi0 : 0 ≤ hi
  hhi1 : hi ≤ 1

/-- Lower step function formed by taking the pointwise maximum over active `LeafInterval`s. -/
private def lowerList : List LeafInterval → DomainInterval 0 1 → ℝ
  | [], _ => 0
  | L :: Ls, x =>
      @ite _ ((x : ℝ) ∈ dyadicIcc L.r L.j) (Classical.propDecidable _)
        (max L.lo (lowerList Ls x)) (lowerList Ls x)

/-- Upper step function formed by taking the pointwise minimum over active `LeafInterval`s. -/
private def upperList : List LeafInterval → DomainInterval 0 1 → ℝ
  | [], _ => 1
  | L :: Ls, x =>
      @ite _ ((x : ℝ) ∈ dyadicIcc L.r L.j) (Classical.propDecidable _)
        (min L.hi (upperList Ls x)) (upperList Ls x)

private lemma measurable_lowerList (Ls : List LeafInterval) : Measurable (lowerList Ls) := by
  classical
  induction Ls with
  | nil => exact measurable_const
  | cons L Ls ih =>
    change Measurable fun x : DomainInterval 0 1 ↦
      if (x : ℝ) ∈ dyadicIcc L.r L.j then max L.lo (lowerList Ls x) else lowerList Ls x
    exact Measurable.ite (measurableSet_Icc.preimage continuous_subtype_val.measurable)
      (measurable_const.max ih) ih

private lemma measurable_upperList (Ls : List LeafInterval) : Measurable (upperList Ls) := by
  classical
  induction Ls with
  | nil => exact measurable_const
  | cons L Ls ih =>
    change Measurable fun x : DomainInterval 0 1 ↦
      if (x : ℝ) ∈ dyadicIcc L.r L.j then min L.hi (upperList Ls x) else upperList Ls x
    exact Measurable.ite (measurableSet_Icc.preimage continuous_subtype_val.measurable)
      (measurable_const.min ih) ih

private lemma lowerList_mem_Icc (Ls : List LeafInterval) (x : DomainInterval 0 1) :
    0 ≤ lowerList Ls x ∧ lowerList Ls x ≤ 1 := by
  induction Ls with
  | nil => exact ⟨le_rfl, zero_le_one⟩
  | cons L Ls ih =>
    simp only [lowerList]; split_ifs
    · exact ⟨le_max_of_le_right ih.1, max_le L.hlo1 ih.2⟩
    · exact ih

private lemma upperList_mem_Icc (Ls : List LeafInterval) (x : DomainInterval 0 1) :
    0 ≤ upperList Ls x ∧ upperList Ls x ≤ 1 := by
  induction Ls with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons L Ls ih =>
    simp only [upperList]; split_ifs
    · exact ⟨le_min L.hhi0 ih.1, min_le_of_left_le L.hhi1⟩
    · exact ih

private lemma le_lowerList_of_mem {Ls : List LeafInterval} {L : LeafInterval} (hL : L ∈ Ls)
    {x : DomainInterval 0 1} (hx : (x : ℝ) ∈ dyadicIcc L.r L.j) :
    L.lo ≤ lowerList Ls x := by
  induction Ls with
  | nil => cases hL
  | cons L' Ls ih =>
    simp only [lowerList]
    rcases List.mem_cons.mp hL with rfl | hL'
    · split_ifs; exact le_max_left _ _
    · split_ifs
      · exact le_max_of_le_right (ih hL')
      · exact ih hL'

private lemma upperList_le_of_mem {Ls : List LeafInterval} {L : LeafInterval} (hL : L ∈ Ls)
    {x : DomainInterval 0 1} (hx : (x : ℝ) ∈ dyadicIcc L.r L.j) :
    upperList Ls x ≤ L.hi := by
  induction Ls with
  | nil => cases hL
  | cons L' Ls ih =>
    simp only [upperList]
    rcases List.mem_cons.mp hL with rfl | hL'
    · split_ifs; exact min_le_left _ _
    · split_ifs
      · exact min_le_of_right_le (ih hL')
      · exact ih hL'

private lemma lowerList_le_of_forall {Ls : List LeafInterval} {x : DomainInterval 0 1} {y : ℝ}
    (hy0 : 0 ≤ y) (h : ∀ L ∈ Ls, (x : ℝ) ∈ dyadicIcc L.r L.j → L.lo ≤ y) :
    lowerList Ls x ≤ y := by
  induction Ls with
  | nil => exact hy0
  | cons L Ls ih =>
    simp only [lowerList]; split_ifs with hx
    · exact max_le (h L List.mem_cons_self hx)
        (ih fun L' hL' hx' ↦ h L' (List.mem_cons_of_mem _ hL') hx')
    · exact ih fun L' hL' hx' ↦ h L' (List.mem_cons_of_mem _ hL') hx'

private lemma le_upperList_of_forall {Ls : List LeafInterval} {x : DomainInterval 0 1} {y : ℝ}
    (hy1 : y ≤ 1) (h : ∀ L ∈ Ls, (x : ℝ) ∈ dyadicIcc L.r L.j → y ≤ L.hi) :
    y ≤ upperList Ls x := by
  induction Ls with
  | nil => exact hy1
  | cons L Ls ih =>
    simp only [upperList]; split_ifs with hx
    · exact le_min (h L List.mem_cons_self hx)
        (ih fun L' hL' hx' ↦ h L' (List.mem_cons_of_mem _ hL') hx')
    · exact ih fun L' hL' hx' ↦ h L' (List.mem_cons_of_mem _ hL') hx'

private lemma memLp_lowerList (Ls : List LeafInterval) :
    MemLp (lowerList Ls) 2 unitIntervalUniform :=
  MemLp.of_bound (measurable_lowerList Ls).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (lowerList_mem_Icc Ls x).1]; exact (lowerList_mem_Icc Ls x).2)

private lemma memLp_upperList (Ls : List LeafInterval) :
    MemLp (upperList Ls) 2 unitIntervalUniform :=
  MemLp.of_bound (measurable_upperList Ls).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (upperList_mem_Icc Ls x).1]; exact (upperList_mem_Icc Ls x).2)

private lemma unitIntervalUniform_preimage_dyadicIcc {r j : ℕ} (hj : j < 2 ^ r) :
    unitIntervalUniform ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc r j) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r : ℤ))) := by
  have hm : MeasurableSet ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc r j) :=
    measurableSet_Icc.preimage continuous_subtype_val.measurable
  have hunif : unitIntervalUniform =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).comap Subtype.val := rfl
  rw [hunif, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs ↦
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs) _ hm]
  have himg : (Subtype.val : DomainInterval 0 1 → ℝ) ''
      ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc r j) = dyadicIcc r j := by
    ext y; simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨dyadicIcc_subset_Icc_zero_one hj hy, hy⟩⟩
  have hsub := dyadicIcc_subset_Icc_zero_one hj
  unfold dyadicIcc at hsub
  rw [himg, dyadicIcc, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hsub, Real.volume_Icc, dyadicIcc_sub]

private def leafIndicatorSum : List LeafInterval → DomainInterval 0 1 → ℝ
  | [], _ => 0
  | L :: Ls, x =>
      ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc L.r L.j).indicator
        (fun _ ↦ (L.hi - L.lo) ^ 2) x + leafIndicatorSum Ls x

private lemma integrable_leafIndicatorSum (Ls : List LeafInterval) :
    Integrable (leafIndicatorSum Ls) unitIntervalUniform := by
  induction Ls with
  | nil => exact integrable_zero _ _ _
  | cons L Ls ih =>
    have hm : MeasurableSet ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc L.r L.j) :=
      measurableSet_Icc.preimage continuous_subtype_val.measurable
    exact ((integrable_const ((L.hi - L.lo) ^ 2)).indicator hm).add ih

private lemma integral_leafIndicatorSum (Ls : List LeafInterval) :
    (∫ x, leafIndicatorSum Ls x ∂unitIntervalUniform) =
      (Ls.map fun L ↦ (L.hi - L.lo) ^ 2 * (2 : ℝ) ^ (-(L.r : ℤ))).sum := by
  induction Ls with
  | nil => simp [leafIndicatorSum]
  | cons L Ls ih =>
    have hm : MeasurableSet ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc L.r L.j) :=
      measurableSet_Icc.preimage continuous_subtype_val.measurable
    simp only [leafIndicatorSum, List.map_cons, List.sum_cons]
    rw [integral_add ((integrable_const _).indicator hm) (integrable_leafIndicatorSum Ls),
      integral_indicator_const _ hm, ih, Measure.real,
      unitIntervalUniform_preimage_dyadicIcc L.hj,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

private lemma leafIndicatorSum_nonneg (Ls : List LeafInterval) (x : DomainInterval 0 1) :
    0 ≤ leafIndicatorSum Ls x := by
  induction Ls with
  | nil => exact le_rfl
  | cons L Ls ih => exact add_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) ih

private lemma le_leafIndicatorSum_of_mem {Ls : List LeafInterval} {L : LeafInterval} (hL : L ∈ Ls)
    {x : DomainInterval 0 1} (hx : (x : ℝ) ∈ dyadicIcc L.r L.j) :
    (L.hi - L.lo) ^ 2 ≤ leafIndicatorSum Ls x := by
  induction Ls with
  | nil => cases hL
  | cons L' Ls ih =>
    simp only [leafIndicatorSum]
    rcases List.mem_cons.mp hL with rfl | hL'
    · rw [indicator_of_mem (show x ∈ (Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹'
        dyadicIcc L.r L.j from hx)]
      linarith [leafIndicatorSum_nonneg Ls x]
    · have h0 : 0 ≤ ((Subtype.val : DomainInterval 0 1 → ℝ) ⁻¹' dyadicIcc L'.r L'.j).indicator
          (fun _ ↦ (L'.hi - L'.lo) ^ 2) x := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      linarith [ih hL']

private lemma integral_upper_sub_lower_sq_le (Ls : List LeafInterval)
    (hle : ∀ x : DomainInterval 0 1, lowerList Ls x ≤ upperList Ls x)
    (hcov : ∀ x : DomainInterval 0 1, ∃ L ∈ Ls, (x : ℝ) ∈ dyadicIcc L.r L.j) :
    (∫ x, (upperList Ls x - lowerList Ls x) ^ 2 ∂unitIntervalUniform) ≤
      (Ls.map fun L ↦ (L.hi - L.lo) ^ 2 * (2 : ℝ) ^ (-(L.r : ℤ))).sum := by
  have hint_lhs : Integrable (fun x ↦ (upperList Ls x - lowerList Ls x) ^ 2)
      unitIntervalUniform :=
    ((memLp_upperList Ls).sub (memLp_lowerList Ls)).integrable_sq
  rw [← integral_leafIndicatorSum Ls]
  refine integral_mono hint_lhs (integrable_leafIndicatorSum Ls) fun x ↦ ?_
  obtain ⟨L, hL, hx⟩ := hcov x
  have hlo : L.lo ≤ lowerList Ls x := le_lowerList_of_mem hL hx
  have hhi : upperList Ls x ≤ L.hi := upperList_le_of_mem hL hx
  have hdiff : 0 ≤ upperList Ls x - lowerList Ls x := sub_nonneg.mpr (hle x)
  exact (sq_le_sq.mpr (by rw [abs_of_nonneg hdiff, abs_of_nonneg (by linarith)]; linarith)).trans
    (le_leafIndicatorSum_of_mem hL hx)

end StepBrackets

section EncodingAndDecoding

/-- Preorder boolean serialization of a `DyadicTree`. -/
private def encodeTree : DyadicTree → List Bool
  | .leaf _ _ => [false]
  | .node L R => true :: (encodeTree L ++ encodeTree R)

private lemma length_encodeTree (t : DyadicTree) : (encodeTree t).length = t.nodeCount := by
  induction t with
  | leaf _ _ => rfl
  | node L R ihL ihR =>
    simp only [encodeTree, List.length_cons, List.length_append, DyadicTree.nodeCount]; omega

private lemma encodeTree_injective_aux {D r j : ℕ} {t₁ t₂ : DyadicTree}
    (hv₁ : ValidTree D r j t₁) (hv₂ : ValidTree D r j t₂) {rest₁ rest₂ : List Bool}
    (h : encodeTree t₁ ++ rest₁ = encodeTree t₂ ++ rest₂) :
    t₁ = t₂ ∧ rest₁ = rest₂ := by
  induction t₁ generalizing r j t₂ rest₁ rest₂ with
  | leaf r₁ j₁ =>
    rcases hv₁ with ⟨hr₁, hj₁, _⟩; subst hr₁ hj₁
    cases t₂ with
    | leaf r₂ j₂ =>
      rcases hv₂ with ⟨hr₂, hj₂, _⟩; subst hr₂ hj₂
      simp only [encodeTree, List.singleton_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | node L₂ R₂ => simp [encodeTree] at h
  | node L₁ R₁ ihL ihR =>
    rcases hv₁ with ⟨_, hvL₁, hvR₁⟩
    cases t₂ with
    | leaf r₂ j₂ => simp [encodeTree] at h
    | node L₂ R₂ =>
      rcases hv₂ with ⟨_, hvL₂, hvR₂⟩
      simp only [encodeTree, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨hL, hrest1⟩ := ihL hvL₁ hvL₂ h
      obtain ⟨hR, hrest2⟩ := ihR hvR₁ hvR₂ hrest1
      exact ⟨by rw [hL, hR], hrest2⟩

private lemma encodeTree_injective {D r j : ℕ} {t₁ t₂ : DyadicTree}
    (hv₁ : ValidTree D r j t₁) (hv₂ : ValidTree D r j t₂)
    (h : encodeTree t₁ = encodeTree t₂) : t₁ = t₂ := by
  have h' : encodeTree t₁ ++ [] = encodeTree t₂ ++ [] := by simpa using h
  exact (encodeTree_injective_aux hv₁ hv₂ h').1

/-- Injectively embed a boolean list of length `< N` into `Finset (Fin N)` via a length sentinel. -/
private def boolListToFinset (N : ℕ) (bs : List Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦
    (i : ℕ) = bs.length ∨ ∃ h : (i : ℕ) < bs.length, bs[(i : ℕ)] = true

private lemma boolListToFinset_injective {N : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length < N) (h2 : bs₂.length < N)
    (heq : boolListToFinset N bs₁ = boolListToFinset N bs₂) :
    bs₁ = bs₂ := by
  have hlen : bs₁.length = bs₂.length := by
    have hmem1 : ⟨bs₁.length, h1⟩ ∈ boolListToFinset N bs₁ := by simp [boolListToFinset]
    rw [heq] at hmem1
    simp only [boolListToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
    have hle1 : bs₁.length ≤ bs₂.length := by rcases hmem1 with h | ⟨h, _⟩ <;> omega
    have hmem2 : ⟨bs₂.length, h2⟩ ∈ boolListToFinset N bs₂ := by simp [boolListToFinset]
    rw [← heq] at hmem2
    simp only [boolListToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem2
    have hle2 : bs₂.length ≤ bs₁.length := by rcases hmem2 with h | ⟨h, _⟩ <;> omega
    omega
  refine List.ext_getElem hlen fun idx hidx1 hidx2 ↦ ?_
  have hiff : bs₁[idx] = true ↔ bs₂[idx] = true := by
    have hmem : (⟨idx, lt_trans hidx1 h1⟩ ∈ boolListToFinset N bs₁) ↔
        (⟨idx, lt_trans hidx1 h1⟩ ∈ boolListToFinset N bs₂) := by rw [heq]
    simp only [boolListToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    constructor
    · intro hb1; rcases hmem.mp (Or.inr ⟨hidx1, hb1⟩) with h | ⟨_, hb2⟩ <;> [omega; exact hb2]
    · intro hb2; rcases hmem.mpr (Or.inr ⟨hidx2, hb2⟩) with h | ⟨_, hb1⟩ <;> [omega; exact hb1]
  cases hb1 : bs₁[idx] <;> cases hb2 : bs₂[idx] <;> simp_all

/-- Stars-and-bars encoding of a non-decreasing list `ys` into `Finset (Fin N)`. -/
private def natListToFinset (N : ℕ) (ys : List ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦
    ∃ (idx : ℕ) (h : idx < ys.length), ys[idx] + idx = (i : ℕ)

private lemma natListToFinset_injective {N : ℕ} {ys₁ ys₂ : List ℕ}
    (hp₁ : ys₁.Pairwise (· ≤ ·)) (hp₂ : ys₂.Pairwise (· ≤ ·))
    (hb₁ : ∀ y ∈ ys₁, y + ys₁.length ≤ N) (hb₂ : ∀ y ∈ ys₂, y + ys₂.length ≤ N)
    (heq : natListToFinset N ys₁ = natListToFinset N ys₂) :
    ys₁ = ys₂ := by
  have hcard_eq : ∀ (ys : List ℕ), ys.Pairwise (· ≤ ·) → (∀ y ∈ ys, y + ys.length ≤ N) →
      (natListToFinset N ys).card = ys.length := by
    intro ys hp hb
    let emb : Fin ys.length → Fin N := fun idx ↦
      ⟨ys[idx.1] + idx.1, by
        have hy := hb ys[idx.1] (List.getElem_mem idx.2)
        have hidx : idx.1 < ys.length := idx.2
        omega⟩
    have hinj : Function.Injective emb := by
      intro i j hij
      have hval : ys[i.1] + i.1 = ys[j.1] + j.1 := congrArg Fin.val hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
      · have hle : ys[i.1] ≤ ys[j.1] := List.Pairwise.rel_get_of_lt hp (Fin.mk_lt_mk.mpr hlt)
        omega
      · exact Fin.ext heq'
      · have hle : ys[j.1] ≤ ys[i.1] := List.Pairwise.rel_get_of_lt hp (Fin.mk_lt_mk.mpr hgt)
        omega
    have himg : natListToFinset N ys = Finset.univ.image emb := by
      ext i; simp only [natListToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Fin.ext_iff, emb]
      exact ⟨fun ⟨idx, h, hval⟩ ↦ ⟨⟨idx, h⟩, hval⟩, fun ⟨⟨idx, h⟩, hval⟩ ↦ ⟨idx, h, hval⟩⟩
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hlen : ys₁.length = ys₂.length := by
    rw [← hcard_eq ys₁ hp₁ hb₁, heq, hcard_eq ys₂ hp₂ hb₂]
  have h_step : ∀ (as bs : List ℕ), as.length = bs.length →
      as.Pairwise (· ≤ ·) → bs.Pairwise (· ≤ ·) →
      (∀ y ∈ as, y + as.length ≤ N) →
      natListToFinset N as = natListToFinset N bs →
      ∀ idx (ha : idx < as.length) (hb : idx < bs.length),
      (∀ j < idx, ∀ (ha' : j < as.length) (hb' : j < bs.length), as[j] = bs[j]) →
      bs[idx] ≤ as[idx] := by
    intro as bs hlen' hpa hpb hba heq' idx ha hb ih
    have hltN : as[idx] + idx < N := by have := hba as[idx] (List.getElem_mem ha); omega
    have hmem : (⟨as[idx] + idx, hltN⟩ : Fin N) ∈ natListToFinset N bs := by
      rw [← heq']; simp only [natListToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨idx, ha, rfl⟩
    simp only [natListToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hj, hval⟩
    have hval' : bs[j] + j = as[idx] + idx := hval
    by_cases hji : j < idx
    · have hih_eq := ih j hji (by omega) hj
      have hlt_as : as[j] ≤ as[idx] :=
        List.pairwise_iff_getElem.mp hpa j idx (by omega) ha hji
      omega
    · have hle_bs : bs[idx] ≤ bs[j] := by
        rcases eq_or_lt_of_le (show idx ≤ j by omega) with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpb idx j hb hj hlt
      omega
  refine List.ext_getElem hlen fun idx h1 h2 ↦ ?_
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    exact le_antisymm
      (h_step ys₂ ys₁ hlen.symm hp₂ hp₁ hb₂ heq.symm idx h2 h1
        fun j hj h2' h1' ↦ (ih j hj h1' h2').symm)
      (h_step ys₁ ys₂ hlen hp₁ hp₂ hb₁ heq idx h1 h2 ih)

end EncodingAndDecoding

section BracketConstruction

/-- Quantized grid coordinate in $\{0, \dots, 2^{2k}\}$ for `f x`. -/
private def gridY (k : ℕ) (f : DomainInterval 0 1 → ℝ) (x : DomainInterval 0 1) : ℕ :=
  min (2 ^ (2 * k)) (Nat.floor ((2 : ℝ) ^ (2 * k) * f x))

private lemma gridY_le (k : ℕ) (f : DomainInterval 0 1 → ℝ) (x : DomainInterval 0 1) :
    gridY k f x ≤ 2 ^ (2 * k) := min_le_left _ _

private lemma gridY_mono (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf_mono : Monotone f) :
    Monotone (gridY k f) := fun _ _ hxy ↦
  min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_left (hf_mono hxy) (by positivity)))

private lemma gridY_cast_le (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (x : DomainInterval 0 1) : (gridY k f x : ℝ) ≤ (2 : ℝ) ^ (2 * k) * f x :=
  (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (by positivity) (hf0 x)))

private lemma le_gridY_cast (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf1 : ∀ x, f x ≤ 1)
    (x : DomainInterval 0 1) : (2 : ℝ) ^ (2 * k) * f x - 1 ≤ (gridY k f x : ℝ) := by
  by_cases hlt : Nat.floor ((2 : ℝ) ^ (2 * k) * f x) < 2 ^ (2 * k)
  · rw [show gridY k f x = Nat.floor ((2 : ℝ) ^ (2 * k) * f x) from min_eq_right hlt.le]
    exact (Nat.sub_one_lt_floor _).le
  · push Not at hlt
    rw [show gridY k f x = 2 ^ (2 * k) from min_eq_left hlt]
    have h1 : (2 : ℝ) ^ (2 * k) * f x ≤ (2 : ℝ) ^ (2 * k) :=
      mul_le_of_le_one_right (by positivity) (hf1 x)
    push_cast; linarith

private lemma gridY_lower_le (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (x : DomainInterval 0 1) : (gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k) ≤ f x :=
  (div_le_iff₀' (by positivity)).mpr (gridY_cast_le k hf0 x)

private lemma le_gridY_upper (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf1 : ∀ x, f x ≤ 1)
    (x : DomainInterval 0 1) :
    f x ≤ min 1 (((gridY k f x + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) := by
  refine le_min (hf1 x) ((le_div_iff₀' (by positivity)).mpr ?_)
  have := le_gridY_cast k hf1 x; push_cast; linarith

private lemma gridY_width_le (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (x y : DomainInterval 0 1) :
    min 1 (((gridY k f y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) -
        (gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k) ≤
      (f y - f x) + 2 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
  have hy_le := gridY_cast_le k hf0 y
  have hx_ge := le_gridY_cast k hf1 x
  have hmin : min 1 (((gridY k f y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) ≤
      ((gridY k f y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := min_le_right _ _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have hnum : ((gridY k f y : ℝ) - (gridY k f x : ℝ)) + 1 ≤
      (2 : ℝ) ^ (2 * k) * (f y - f x) + 2 := by
    have hmul : (2 : ℝ) ^ (2 * k) * (f y - f x) =
        (2 : ℝ) ^ (2 * k) * f y - (2 : ℝ) ^ (2 * k) * f x := by ring
    linarith
  calc min 1 (((gridY k f y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) -
          (gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k)
      ≤ ((gridY k f y + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) -
          (gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k) := sub_le_sub_right hmin _
    _ = (((gridY k f y : ℝ) - (gridY k f x : ℝ)) + 1) / (2 : ℝ) ^ (2 * k) := by push_cast; ring
    _ ≤ ((2 : ℝ) ^ (2 * k) * (f y - f x) + 2) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_right hnum hpos.le
    _ = (f y - f x) + 2 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
          rw [add_div, mul_div_cancel_left₀ _ hpos.ne', div_eq_mul_inv, zpow_neg, zpow_natCast]

/-- Sequence of quantized grid values at the $m + 1$ partition points of `t`. -/
private def ysOfTree (k : ℕ) (f : DomainInterval 0 1 → ℝ) (t : DyadicTree) : List ℕ :=
  gridY k f (leftPt 0 0) :: t.toLeaves.map (fun p ↦ gridY k f (rightPt p.1 p.2))

private lemma length_ysOfTree (k : ℕ) (f : DomainInterval 0 1 → ℝ) (t : DyadicTree) :
    (ysOfTree k f t).length = t.leafCount + 1 := by
  simp [ysOfTree, DyadicTree.length_toLeaves]

private lemma mem_ysOfTree_le (k : ℕ) (f : DomainInterval 0 1 → ℝ) (t : DyadicTree)
    {y : ℕ} (hy : y ∈ ysOfTree k f t) : y ≤ 2 ^ (2 * k) := by
  simp only [ysOfTree, List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | ⟨p, _, rfl⟩ <;> exact gridY_le k f _

private lemma pairwise_ys_aux (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf_mono : Monotone f)
    (ps : List (ℕ × ℕ)) (z₀ : DomainInterval 0 1)
    (hhead : ∀ p, ps.head? = some p → z₀ ≤ leftPt p.1 p.2)
    (hchain : ps.IsChain (fun p₁ p₂ ↦ rightPt p₁.1 p₁.2 = leftPt p₂.1 p₂.2)) :
    (gridY k f z₀ :: ps.map (fun p ↦ gridY k f (rightPt p.1 p.2))).Pairwise (· ≤ ·) := by
  induction ps generalizing z₀ with
  | nil => simp
  | cons p rest ih =>
    have hz_le : z₀ ≤ rightPt p.1 p.2 := (hhead p rfl).trans (leftPt_le_rightPt p.1 p.2)
    have hrest := ih (rightPt p.1 p.2)
      (fun q hq ↦ by
        rcases rest with _ | ⟨q', rest'⟩
        · simp at hq
        · simp only [List.head?_cons, Option.some.injEq] at hq; subst hq
          exact ((List.isChain_cons_cons.mp hchain).1).le)
      (List.isChain_cons.mp hchain).2
    refine List.Pairwise.cons (fun y hy ↦ ?_) hrest
    have h0 : gridY k f z₀ ≤ gridY k f (rightPt p.1 p.2) := gridY_mono k hf_mono hz_le
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h0
    · exact h0.trans (List.Pairwise.rel_head hrest (List.mem_cons_of_mem _ hy'))

private lemma pairwise_ysOfTree (k : ℕ) {f : DomainInterval 0 1 → ℝ} (hf_mono : Monotone f)
    {t : DyadicTree} (hv : ValidTree (6 * k) 0 0 t) :
    (ysOfTree k f t).Pairwise (· ≤ ·) := by
  obtain ⟨hhead, _, hchain⟩ := validTree_endpoints_and_chain hv
  exact pairwise_ys_aux k hf_mono t.toLeaves (leftPt 0 0) (fun p hp ↦ (hhead p hp).symm.le) hchain

/-- Convert a leaf list and boundary grid values into `LeafInterval`s. -/
private def intervalsOfCode (k : ℕ) : List (ℕ × ℕ) → List ℕ → List LeafInterval
  | (r, j) :: rest, y₀ :: y₁ :: ys =>
      if hj : j < 2 ^ r then
        { r := r, j := j, hj := hj,
          lo := min 1 ((y₀ : ℝ) / (2 : ℝ) ^ (2 * k)),
          hi := min 1 (((y₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)),
          hlo0 := le_min zero_le_one (by positivity), hlo1 := min_le_left _ _,
          hhi0 := le_min zero_le_one (by positivity), hhi1 := min_le_left _ _ } ::
          intervalsOfCode k rest (y₁ :: ys)
      else []
  | _, _ => []

private lemma min_one_gridY_div (k : ℕ) (f : DomainInterval 0 1 → ℝ) (x : DomainInterval 0 1) :
    min 1 ((gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k)) =
      (gridY k f x : ℝ) / (2 : ℝ) ^ (2 * k) :=
  min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast gridY_le k f x))

private lemma intervalsOfCode_mem_iff (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (ps : List (ℕ × ℕ)) (z₀ : DomainInterval 0 1)
    (hb : ∀ p ∈ ps, p.2 < 2 ^ p.1)
    (hhead : ∀ p, ps.head? = some p → leftPt p.1 p.2 = z₀)
    (hchain : ps.IsChain (fun p₁ p₂ ↦ rightPt p₁.1 p₁.2 = leftPt p₂.1 p₂.2)) :
    let Ls := intervalsOfCode k ps
      (gridY k f z₀ :: ps.map (fun p ↦ gridY k f (rightPt p.1 p.2)))
    (∀ p ∈ ps, ∃ L ∈ Ls, L.r = p.1 ∧ L.j = p.2 ∧
      L.lo = (gridY k f (leftPt p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * k) ∧
      L.hi = min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k))) ∧
    (∀ L ∈ Ls, ∃ p ∈ ps, L.r = p.1 ∧ L.j = p.2 ∧
      L.lo = (gridY k f (leftPt p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * k) ∧
      L.hi = min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k))) := by
  induction ps generalizing z₀ with
  | nil => simp [intervalsOfCode]
  | cons p rest ih =>
    have hj : p.2 < 2 ^ p.1 := hb p List.mem_cons_self
    have hz0 : leftPt p.1 p.2 = z₀ := hhead p rfl
    have hstep : intervalsOfCode k (p :: rest)
        (gridY k f z₀ :: (p :: rest).map (fun q ↦ gridY k f (rightPt q.1 q.2))) =
        { r := p.1, j := p.2, hj := hj,
          lo := min 1 ((gridY k f z₀ : ℝ) / (2 : ℝ) ^ (2 * k)),
          hi := min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)),
          hlo0 := le_min zero_le_one (by positivity), hlo1 := min_le_left _ _,
          hhi0 := le_min zero_le_one (by positivity), hhi1 := min_le_left _ _ } ::
        intervalsOfCode k rest
          (gridY k f (rightPt p.1 p.2) :: rest.map (fun q ↦ gridY k f (rightPt q.1 q.2))) := by
      simp [intervalsOfCode, hj]
    obtain ⟨ih1, ih2⟩ := ih (rightPt p.1 p.2)
      (fun q hq ↦ hb q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ by
        rcases rest with _ | ⟨q', rest'⟩
        · simp at hq
        · simp only [List.head?_cons, Option.some.injEq] at hq; subst hq
          exact (List.isChain_cons_cons.mp hchain).1.symm)
      (List.isChain_cons.mp hchain).2
    dsimp only; rw [hstep]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨_, List.mem_cons_self, rfl, rfl, ?_, rfl⟩
        simp only [hz0, min_one_gridY_div]
      · obtain ⟨L, hL, hr, hj', hlo, hhi⟩ := ih1 q hq'
        exact ⟨L, List.mem_cons_of_mem _ hL, hr, hj', hlo, hhi⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL'
      · refine ⟨p, List.mem_cons_self, rfl, rfl, ?_, rfl⟩
        simp only [hz0, min_one_gridY_div]
      · obtain ⟨q, hq, hr, hj', hlo, hhi⟩ := ih2 L hL'
        exact ⟨q, List.mem_cons_of_mem _ hq, hr, hj', hlo, hhi⟩

private lemma intervalsOfCode_sandwich (k : ℕ) {f : DomainInterval 0 1 → ℝ}
    (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    let t := buildTree k f 0 0
    let Ls := intervalsOfCode k t.toLeaves (ysOfTree k f t)
    (∀ x : DomainInterval 0 1, lowerList Ls x ≤ f x ∧ f x ≤ upperList Ls x) ∧
    (∀ x : DomainInterval 0 1, ∃ L ∈ Ls, (x : ℝ) ∈ dyadicIcc L.r L.j) := by
  intro t Ls
  have hv : ValidTree (6 * k) 0 0 t := validTree_buildTree k f (Nat.zero_le _)
  obtain ⟨hhead, _, hchain⟩ := validTree_endpoints_and_chain hv
  have hb : ∀ p ∈ t.toLeaves, p.2 < 2 ^ p.1 := fun p hp ↦
    (validTree_leaf_props hv (by norm_num) hp).2.2
  obtain ⟨hmem1, hmem2⟩ := intervalsOfCode_mem_iff (f := f) k t.toLeaves (leftPt 0 0)
    hb hhead hchain
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · refine lowerList_le_of_forall (hf0 x) fun L hL hx ↦ ?_
    obtain ⟨p, _, hr, hj, hlo, _⟩ := hmem2 L hL; rw [hlo]
    have hx' : (x : ℝ) ∈ dyadicIcc p.1 p.2 := by rwa [← hr, ← hj]
    exact (gridY_lower_le k hf0 (leftPt p.1 p.2)).trans
      (hf_mono (leftPt_le_of_mem_dyadicIcc hx'))
  · refine le_upperList_of_forall (hf1 x) fun L hL hx ↦ ?_
    obtain ⟨p, _, hr, hj, _, hhi⟩ := hmem2 L hL; rw [hhi]
    have hx' : (x : ℝ) ∈ dyadicIcc p.1 p.2 := by rwa [← hr, ← hj]
    exact (hf_mono (le_rightPt_of_mem_dyadicIcc hx')).trans
      (le_gridY_upper k hf1 (rightPt p.1 p.2))
  · have hx0 : (x : ℝ) ∈ dyadicIcc 0 0 := by simp [dyadicIcc]
    obtain ⟨p, hp, hxp⟩ := validTree_covers_point hv hx0
    obtain ⟨L, hL, hr, hj, _, _⟩ := hmem1 p hp
    exact ⟨L, hL, by rwa [hr, hj]⟩

private lemma sum_intervalsOfCode_le (k : ℕ) (f : DomainInterval 0 1 → ℝ) (w : ℕ → ℝ)
    (ps : List (ℕ × ℕ)) (z₀ : DomainInterval 0 1)
    (hb : ∀ p ∈ ps, p.2 < 2 ^ p.1)
    (hhead : ∀ p, ps.head? = some p → leftPt p.1 p.2 = z₀)
    (hchain : ps.IsChain (fun p₁ p₂ ↦ rightPt p₁.1 p₁.2 = leftPt p₂.1 p₂.2))
    (hterm : ∀ p ∈ ps,
      (min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) -
        (gridY k f (leftPt p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 *
          (2 : ℝ) ^ (-(p.1 : ℤ)) ≤ w p.1) :
    ((intervalsOfCode k ps
        (gridY k f z₀ :: ps.map (fun p ↦ gridY k f (rightPt p.1 p.2)))).map
      fun L ↦ (L.hi - L.lo) ^ 2 * (2 : ℝ) ^ (-(L.r : ℤ))).sum ≤
    (ps.map fun p ↦ w p.1).sum := by
  induction ps generalizing z₀ with
  | nil => simp [intervalsOfCode]
  | cons p rest ih =>
    have hj : p.2 < 2 ^ p.1 := hb p List.mem_cons_self
    have hz0 : leftPt p.1 p.2 = z₀ := hhead p rfl
    simp only [intervalsOfCode, hj, ↓reduceDIte, List.map_cons, List.sum_cons, min_one_gridY_div]
    have h1 : (min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k)) -
        (gridY k f z₀ : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 * (2 : ℝ) ^ (-(p.1 : ℤ)) ≤ w p.1 := by
      have h0 := hterm p List.mem_cons_self
      simp only [hz0] at h0; exact h0
    have h2 := ih (rightPt p.1 p.2)
      (fun q hq ↦ hb q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ by
        rcases rest with _ | ⟨q', rest'⟩
        · simp at hq
        · simp only [List.head?_cons, Option.some.injEq] at hq; subst hq
          exact (List.isChain_cons_cons.mp hchain).1.symm)
      (List.isChain_cons.mp hchain).2
      (fun q hq ↦ hterm q (List.mem_cons_of_mem _ hq))
    linarith

private lemma intervalsOfCode_l2Norm_le {k : ℕ} (hk : 1 ≤ k)
    {f : DomainInterval 0 1 → ℝ} (hf_mono : Monotone f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) :
    let t := buildTree k f 0 0
    let Ls := intervalsOfCode k t.toLeaves (ysOfTree k f t)
    l2Norm unitIntervalUniform (fun x ↦ upperList Ls x - lowerList Ls x) ≤
      17 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
  intro t Ls
  have hv : ValidTree (6 * k) 0 0 t := validTree_buildTree k f (Nat.zero_le _)
  obtain ⟨hsand, hcov⟩ := intervalsOfCode_sandwich k hf_mono hf0 hf1
  obtain ⟨hhead, _, hchain⟩ := validTree_endpoints_and_chain hv
  have hb : ∀ p ∈ t.toLeaves, p.2 < 2 ^ p.1 := fun p hp ↦
    (validTree_leaf_props hv (by norm_num) hp).2.2
  let w : ℕ → ℝ := fun r ↦
    if r < 6 * k then 16 * (2 : ℝ) ^ (-((2 * precExp k r + r : ℕ) : ℤ))
    else (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ))
  have hLs_le_leaves :
      (Ls.map fun L ↦ (L.hi - L.lo) ^ 2 * (2 : ℝ) ^ (-(L.r : ℤ))).sum ≤
        (t.toLeaves.map fun p ↦ w p.1).sum := by
    refine sum_intervalsOfCode_le k f w t.toLeaves (leftPt 0 0) hb hhead hchain fun p hp ↦ ?_
    obtain ⟨_, hr6k, hspread⟩ := buildTree_leaf_props k hf0 (Nat.zero_le _) hp
    set lo := (gridY k f (leftPt p.1 p.2) : ℝ) / (2 : ℝ) ^ (2 * k)
    set hi := min 1 (((gridY k f (rightPt p.1 p.2) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k))
    have hdiff0 : 0 ≤ hi - lo := by
      have h1 := gridY_lower_le k hf0 (leftPt p.1 p.2)
      have h2 := le_gridY_upper k hf1 (rightPt p.1 p.2)
      have h3 := hf_mono (leftPt_le_rightPt p.1 p.2)
      linarith
    by_cases hlt : p.1 < 6 * k
    · simp only [w, hlt, ↓reduceIte]
      have h1 : hi - lo ≤ (f (rightPt p.1 p.2) - f (leftPt p.1 p.2)) +
          2 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) :=
        gridY_width_le k hf0 hf1 (leftPt p.1 p.2) (rightPt p.1 p.2)
      have h2 : (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(precExp k p.1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by have := precExp_le_two_mul k p.1; omega)
      have h3 : hi - lo ≤ 4 * (2 : ℝ) ^ (-(precExp k p.1 : ℤ)) := by linarith [hspread hlt]
      have hsq : (hi - lo) ^ 2 ≤ 16 * ((2 : ℝ) ^ (-(precExp k p.1 : ℤ))) ^ 2 := by
        calc (hi - lo) ^ 2
            ≤ (4 * (2 : ℝ) ^ (-(precExp k p.1 : ℤ))) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg hdiff0, abs_of_nonneg (by positivity)]; exact h3)
          _ = 16 * ((2 : ℝ) ^ (-(precExp k p.1 : ℤ))) ^ 2 := by ring
      calc (hi - lo) ^ 2 * (2 : ℝ) ^ (-(p.1 : ℤ))
          ≤ (16 * ((2 : ℝ) ^ (-(precExp k p.1 : ℤ))) ^ 2) * (2 : ℝ) ^ (-(p.1 : ℤ)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 16 * (2 : ℝ) ^ (-((2 * precExp k p.1 + p.1 : ℕ) : ℤ)) := by
            rw [sq, mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
            congr 2; push_cast; ring
    · have heq6k : p.1 = 6 * k := by omega
      simp only [w, heq6k, lt_self_iff_false, ↓reduceIte]
      have hle1 : hi - lo ≤ 1 := by
        have hlo0 : 0 ≤ lo := by positivity
        have hhi1 : hi ≤ 1 := min_le_left _ _
        linarith
      have hsq : (hi - lo) ^ 2 ≤ 1 := by nlinarith
      simpa using mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ)))
  have hleaves_sum : (t.toLeaves.map fun p ↦ w p.1).sum ≤
      276 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
    have hsum_eq := sum_toLeaves_depth_eq hv w
    simp only [Nat.sub_zero, Nat.zero_add] at hsum_eq; rw [hsum_eq]
    rw [Finset.sum_range_succ _ (6 * k)]
    have h6k_split : (∑ d ∈ Finset.range (6 * k), (t.leafCountAt d : ℝ) * w d) =
        (∑ d ∈ Finset.range (2 * k), (t.leafCountAt d : ℝ) * w d) +
          (∑ m ∈ Finset.range (4 * k), (t.leafCountAt (2 * k + m) : ℝ) * w (2 * k + m)) := by
      rw [show 6 * k = 2 * k + 4 * k by omega, Finset.sum_range_add]
    have hpart_lt2k : (∑ d ∈ Finset.range (2 * k), (t.leafCountAt d : ℝ) * w d) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_; rw [Finset.mem_range] at hd
      have hz := leafCountAt_buildTree_eq_zero_of_lt k f (r := 0) (j := 0) (Nat.zero_le d) hd
      simp only [Nat.sub_zero] at hz; simp [t, hz]
    have h4k_split :
        (∑ m ∈ Finset.range (4 * k), (t.leafCountAt (2 * k + m) : ℝ) * w (2 * k + m)) =
          (t.leafCountAt (2 * k) : ℝ) * w (2 * k) +
            (∑ s ∈ Finset.range (4 * k - 1),
              (t.leafCountAt (2 * k + (s + 1)) : ℝ) * w (2 * k + (s + 1))) := by
      rw [show 4 * k = (4 * k - 1) + 1 by omega, Finset.sum_range_succ']; simp [add_comm]
    have hterm_2k : (t.leafCountAt (2 * k) : ℝ) * w (2 * k) ≤
        16 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
      have h2k_succ : (2 * k - 1) + 1 = 2 * k := by omega
      have hleaf : (t.leafCountAt (2 * k) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
        rw [← h2k_succ]
        have h1 : (t.leafCountAt ((2 * k - 1) + 1) : ℝ) ≤ 2 * (t.splitCountAt (2 * k - 1) : ℝ) := by
          exact_mod_cast t.leafCountAt_succ_le (2 * k - 1)
        have h2 : (t.splitCountAt (2 * k - 1) : ℝ) ≤ (2 : ℝ) ^ (2 * k - 1) := by
          simpa using splitCountAt_buildTree_le_two_pow k f (r := 0) (j := 0) (d := 2 * k - 1)
            (Nat.zero_le _)
        calc (t.leafCountAt ((2 * k - 1) + 1) : ℝ)
            ≤ 2 * (2 : ℝ) ^ (2 * k - 1) := by linarith
          _ = (2 : ℝ) ^ ((2 * k - 1) + 1) := by rw [pow_succ']
      have hw2k : w (2 * k) = 16 * (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ)) := by
        simp only [w, show 2 * k < 6 * k by omega, ↓reduceIte, precExp_two_mul,
          show 2 * (2 * k) + 2 * k = 6 * k by omega]
      rw [hw2k]
      calc (t.leafCountAt (2 * k) : ℝ) * (16 * (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ)))
          ≤ (2 : ℝ) ^ (2 * k) * (16 * (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right hleaf (by positivity)
        _ = 16 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
            rw [← zpow_natCast, mul_left_comm, ← zpow_add₀ (by norm_num)]
            congr 2; push_cast; omega
    have hterm_mid :
        (∑ s ∈ Finset.range (4 * k - 1),
          (t.leafCountAt (2 * k + (s + 1)) : ℝ) * w (2 * k + (s + 1))) ≤
          256 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
      calc (∑ s ∈ Finset.range (4 * k - 1),
            (t.leafCountAt (2 * k + (s + 1)) : ℝ) * w (2 * k + (s + 1)))
          ≤ ∑ s ∈ Finset.range (4 * k - 1),
              64 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) *
                (2 : ℝ) ^ (-((((s + 1) / 2 : ℕ) : ℤ))) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_range] at hs
            set d := 2 * k + (s + 1)
            have hd_lt : d < 6 * k := by omega
            have hleaf : (t.leafCountAt d : ℝ) ≤ 4 * (2 : ℝ) ^ (precExp k d) := by
              have h1 : (t.leafCountAt d : ℝ) ≤ 2 * (t.splitCountAt (d - 1) : ℝ) := by
                have hd_succ : d = (d - 1) + 1 := by omega
                rw [hd_succ]; exact_mod_cast t.leafCountAt_succ_le (d - 1)
              have h2 : (t.splitCountAt (d - 1) : ℝ) ≤ (2 : ℝ) ^ (precExp k (d - 1)) :=
                splitCountAt_root_le_two_pow_precExp k hf_mono hf0 hf1 (by omega)
              have h3 : (2 : ℝ) ^ (precExp k (d - 1)) ≤ 2 * (2 : ℝ) ^ (precExp k d) := by
                calc (2 : ℝ) ^ (precExp k (d - 1))
                    ≤ (2 : ℝ) ^ (precExp k d + 1) :=
                      pow_le_pow_right₀ (by norm_num) (precExp_pred_le_succ k d)
                  _ = 2 * (2 : ℝ) ^ (precExp k d) := by rw [pow_succ']
              linarith
            simp only [w, hd_lt, ↓reduceIte]
            have hsum_ge : 4 * k + (s + 1) / 2 ≤ precExp k d + d :=
              precExp_add_depth_ge (by omega)
            have hpow_eq : (2 : ℝ) ^ (precExp k d) *
                (2 : ℝ) ^ (-((2 * precExp k d + d : ℕ) : ℤ)) =
                (2 : ℝ) ^ (-((precExp k d + d : ℕ) : ℤ)) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
              congr 1; push_cast; omega
            calc (t.leafCountAt d : ℝ) * (16 * (2 : ℝ) ^ (-((2 * precExp k d + d : ℕ) : ℤ)))
                ≤ (4 * (2 : ℝ) ^ (precExp k d)) *
                    (16 * (2 : ℝ) ^ (-((2 * precExp k d + d : ℕ) : ℤ))) :=
                  mul_le_mul_of_nonneg_right hleaf (by positivity)
              _ = 64 * ((2 : ℝ) ^ (precExp k d) *
                    (2 : ℝ) ^ (-((2 * precExp k d + d : ℕ) : ℤ))) := by ring
              _ = 64 * (2 : ℝ) ^ (-((precExp k d + d : ℕ) : ℤ)) := by rw [hpow_eq]
              _ ≤ 64 * (2 : ℝ) ^ (-((4 * k + (s + 1) / 2 : ℕ) : ℤ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  exact zpow_le_zpow_right₀ (by norm_num)
                    (by exact_mod_cast (Int.neg_le_neg (Nat.cast_le.mpr hsum_ge)))
              _ = 64 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) *
                    (2 : ℝ) ^ (-((((s + 1) / 2 : ℕ) : ℤ))) := by
                  push_cast; rw [neg_add, zpow_add₀ (by norm_num)]; ring
        _ = 64 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) *
              ∑ s ∈ Finset.range (4 * k - 1), (2 : ℝ) ^ (-((((s + 1) / 2 : ℕ) : ℤ))) := by
            rw [Finset.mul_sum]
        _ ≤ 64 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) *
              ∑ m ∈ Finset.range (4 * k), (2 : ℝ) ^ (-(((m / 2 : ℕ) : ℤ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h4k : 4 * k = (4 * k - 1) + 1 := by omega
            conv_rhs => rw [h4k, Finset.sum_range_succ']
            linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((((0 / 2 : ℕ) : ℤ)))) by positivity]
        _ ≤ 64 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) * 4 :=
            mul_le_mul_of_nonneg_left (sum_zpow_neg_half_le (4 * k)) (by positivity)
        _ = 256 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by ring
    have hterm_6k : (t.leafCountAt (6 * k) : ℝ) * w (6 * k) ≤
        4 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
      have hleaf : (t.leafCountAt (6 * k) : ℝ) ≤ 4 := by
        have h6k_succ : 6 * k = (6 * k - 1) + 1 := by omega
        rw [h6k_succ]
        have h1 : (t.leafCountAt ((6 * k - 1) + 1) : ℝ) ≤ 2 * (t.splitCountAt (6 * k - 1) : ℝ) := by
          exact_mod_cast t.leafCountAt_succ_le (6 * k - 1)
        have h2 : (t.splitCountAt (6 * k - 1) : ℝ) ≤ (2 : ℝ) ^ (precExp k (6 * k - 1)) :=
          splitCountAt_root_le_two_pow_precExp k hf_mono hf0 hf1 (by omega)
        rw [precExp_six_mul_sub_one hk, pow_one] at h2; linarith
      have hw6k : w (6 * k) = (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ)) := by simp [w]
      rw [hw6k]
      calc (t.leafCountAt (6 * k) : ℝ) * (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ))
          ≤ 4 * (2 : ℝ) ^ (-((6 * k : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hleaf (by positivity)
        _ ≤ 4 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [h6k_split, hpart_lt2k, zero_add, h4k_split]; linarith
  have hsq_bound : ∫ x, (upperList Ls x - lowerList Ls x) ^ 2 ∂unitIntervalUniform ≤
      (17 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) ^ 2 := by
    have h1 := integral_upper_sub_lower_sq_le Ls
      (fun x ↦ (hsand x).1.trans (hsand x).2) hcov
    have h2 : 276 * (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) ≤
        (17 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) ^ 2 := by
      have hpow : ((2 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) ^ 2 = (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) := by
        rw [sq, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      rw [mul_pow, hpow]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((4 * k : ℕ) : ℤ)) by positivity]
    exact h1.trans ((hLs_le_leaves.trans hleaves_sum).trans h2)
  rw [ProbabilityTheory.l2Norm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_bound⟩

/-- Encode a monotone map `f : DomainInterval 0 1 → ℝ` into `Finset (Fin N₁) × Finset (Fin N₂)`. -/
private def encodeMap (k : ℕ) (f : DomainInterval 0 1 → ℝ) :
    Finset (Fin (12 * 2 ^ (2 * k))) × Finset (Fin (9 * 2 ^ (2 * k) + 1)) :=
  let t := buildTree k f 0 0
  (boolListToFinset (12 * 2 ^ (2 * k)) (encodeTree t),
    natListToFinset (9 * 2 ^ (2 * k) + 1) (ysOfTree k f t))

/-- Decode a pair `(S₁, S₂)` back to a measurable bracket `(l, u)` via `Classical.epsilon`. -/
private def decodeBracket (k : ℕ)
    (c : Finset (Fin (12 * 2 ^ (2 * k))) × Finset (Fin (9 * 2 ^ (2 * k) + 1))) :
    (DomainInterval 0 1 → ℝ) × (DomainInterval 0 1 → ℝ) :=
  let f : DomainInterval 0 1 → ℝ :=
    Classical.epsilon fun g : DomainInterval 0 1 → ℝ ↦
      (∃ T ∈ optimalTransportMapSet 0 1 unitIntervalUniform, g = fun x ↦ (T x : ℝ)) ∧
        encodeMap k g = c
  let t := buildTree k f 0 0
  let Ls := intervalsOfCode k t.toLeaves (ysOfTree k f t)
  (lowerList Ls, upperList Ls)

private lemma decodeBracket_encodeMap {k : ℕ} (hk : 1 ≤ k)
    {T : DomainInterval 0 1 → DomainInterval 0 1}
    (hT : T ∈ optimalTransportMapSet 0 1 unitIntervalUniform) :
    let g : DomainInterval 0 1 → ℝ := fun x ↦ (T x : ℝ)
    let p := decodeBracket k (encodeMap k g)
    (Measurable p.1 ∧ Measurable p.2) ∧
    ProbabilityTheory.IsL2Bracket unitIntervalUniform
      (17 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ))) p.1 p.2 ∧
    g ∈ ProbabilityTheory.functionBracket p.1 p.2 := by
  intro g p
  have hex : ∃ g' : DomainInterval 0 1 → ℝ,
      (∃ T' ∈ optimalTransportMapSet 0 1 unitIntervalUniform, g' = fun x ↦ (T' x : ℝ)) ∧
        encodeMap k g' = encodeMap k g :=
    ⟨g, ⟨T, hT, rfl⟩, rfl⟩
  have hspec := Classical.epsilon_spec hex
  set g' : DomainInterval 0 1 → ℝ := Classical.epsilon fun g' : DomainInterval 0 1 → ℝ ↦
    (∃ T' ∈ optimalTransportMapSet 0 1 unitIntervalUniform, g' = fun x ↦ (T' x : ℝ)) ∧
      encodeMap k g' = encodeMap k g
  obtain ⟨⟨T', hT', hg'⟩, henc_eq⟩ := hspec
  have hT_mono : Monotone g := fun _ _ hxy ↦ Subtype.coe_le_coe.mpr (hT.1 hxy)
  have hT_0 : ∀ x, 0 ≤ g x := fun x ↦ (T x).2.1
  have hT_1 : ∀ x, g x ≤ 1 := fun x ↦ (T x).2.2
  have hT'_mono : Monotone g' := fun _ _ hxy ↦ hg' ▸ Subtype.coe_le_coe.mpr (hT'.1 hxy)
  have hT'_0 : ∀ x, 0 ≤ g' x := fun x ↦ hg' ▸ (T' x).2.1
  have hT'_1 : ∀ x, g' x ≤ 1 := fun x ↦ hg' ▸ (T' x).2.2
  set t := buildTree k g 0 0
  set t' := buildTree k g' 0 0
  have hv : ValidTree (6 * k) 0 0 t := validTree_buildTree k g (Nat.zero_le _)
  have hv' : ValidTree (6 * k) 0 0 t' := validTree_buildTree k g' (Nat.zero_le _)
  have hsp : t.splitCount ≤ 5 * 2 ^ (2 * k) := splitCount_buildTree_le k hT_mono hT_0 hT_1
  have hsp' : t'.splitCount ≤ 5 * 2 ^ (2 * k) := splitCount_buildTree_le k hT'_mono hT'_0 hT'_1
  have hpow : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hlen_enc : (encodeTree t).length < 12 * 2 ^ (2 * k) := by
    rw [length_encodeTree, t.nodeCount_eq_two_mul_splitCount_add_one]; omega
  have hlen_enc' : (encodeTree t').length < 12 * 2 ^ (2 * k) := by
    rw [length_encodeTree, t'.nodeCount_eq_two_mul_splitCount_add_one]; omega
  have ht_eq : t' = t := by
    have h1 := congrArg Prod.fst henc_eq
    simp only [encodeMap] at h1
    exact encodeTree_injective hv' hv (boolListToFinset_injective hlen_enc' hlen_enc h1)
  have hb_ys : ∀ y ∈ ysOfTree k g t, y + (ysOfTree k g t).length ≤ 9 * 2 ^ (2 * k) + 1 := by
    intro y hy; have hy_le := mem_ysOfTree_le k g t hy
    rw [length_ysOfTree, t.leafCount_eq_splitCount_add_one]; omega
  have hb_ys' : ∀ y ∈ ysOfTree k g' t', y + (ysOfTree k g' t').length ≤ 9 * 2 ^ (2 * k) + 1 := by
    intro y hy; have hy_le := mem_ysOfTree_le k g' t' hy
    rw [length_ysOfTree, t'.leafCount_eq_splitCount_add_one]; omega
  have hys_eq : ysOfTree k g' t' = ysOfTree k g t := by
    have h2 := congrArg Prod.snd henc_eq
    simp only [encodeMap] at h2
    exact natListToFinset_injective (pairwise_ysOfTree k hT'_mono hv')
      (pairwise_ysOfTree k hT_mono hv) hb_ys' hb_ys h2
  have hp_eq : p =
      (lowerList (intervalsOfCode k t.toLeaves (ysOfTree k g t)),
        upperList (intervalsOfCode k t.toLeaves (ysOfTree k g t))) := by
    change (lowerList (intervalsOfCode k t'.toLeaves (ysOfTree k g' t')),
      upperList (intervalsOfCode k t'.toLeaves (ysOfTree k g' t'))) = _
    have harg1 : t'.toLeaves = t.toLeaves := by rw [ht_eq]
    rw [harg1, hys_eq]
  rw [hp_eq]
  set Ls := intervalsOfCode k t.toLeaves (ysOfTree k g t)
  obtain ⟨hsand, _⟩ := intervalsOfCode_sandwich k hT_mono hT_0 hT_1
  refine ⟨⟨measurable_lowerList Ls, measurable_upperList Ls⟩, ?_, fun x ↦ hsand x⟩
  exact ⟨memLp_lowerList Ls, memLp_upperList Ls,
    fun x ↦ (hsand x).1.trans (hsand x).2,
    intervalsOfCode_l2Norm_le hk hT_mono hT_0 hT_1⟩

/-- **Monotone function $L^2(\mathrm{Unif}([0, 1]))$ bracketing entropy (van der Vaart & Wellner
1996, Theorem 2.7.5, lines 232–236)**: there exists a universal constant $K > 0$ such that for
every $\eta \in (0, 1]$, the class of monotone transport maps
$\mathcal{T} = \mathrm{optimalTransportMapSet}\;0\;1\;\mathrm{unitIntervalUniform}$ admits a finite
measurable $L^2(\mathrm{Unif}([0, 1]))$ $\eta$-bracketing cover $\mathcal{B}$ with
$\log |\mathcal{B}| \le K / \eta$. -/
theorem exists_monotone_l2BracketingCover :
    ∃ K : ℝ, 0 < K ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∃ ℬ : Finset ((DomainInterval 0 1 → ℝ) × (DomainInterval 0 1 → ℝ)),
        (∀ p ∈ ℬ, Measurable p.1 ∧ Measurable p.2) ∧
        ProbabilityTheory.IsL2BracketingCover unitIntervalUniform η
          {g : DomainInterval 0 1 → ℝ | ∃ T ∈ optimalTransportMapSet 0 1 unitIntervalUniform,
            g = fun x ↦ (T x : ℝ)} ℬ ∧
        Real.log ℬ.card ≤ K / η := by
  refine ⟨1496 * Real.log 2, mul_pos (by norm_num) (Real.log_pos (by norm_num)), ?_⟩
  intro η hη_pos hη_le
  have hex_k : ∃ k : ℕ, 17 ≤ η * (2 : ℝ) ^ (2 * k) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (17 / η) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, (div_le_iff₀' hη_pos).mp (hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))⟩
  classical
  let k : ℕ := Nat.find hex_k
  have hk_spec : 17 ≤ η * (2 : ℝ) ^ (2 * k) := Nat.find_spec hex_k
  have hk_pos : 1 ≤ k := by
    by_contra h0; have hk0 : k = 0 := by omega
    rw [hk0, mul_zero, pow_zero, mul_one] at hk_spec; linarith
  have hk_min : (2 : ℝ) ^ (2 * k) ≤ 68 / η := by
    have hk_pred : ¬ (17 ≤ η * (2 : ℝ) ^ (2 * (k - 1))) := Nat.find_min hex_k (by omega)
    push Not at hk_pred
    have h2k : (2 : ℝ) ^ (2 * k) = 4 * (2 : ℝ) ^ (2 * (k - 1)) := by
      rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add]; ring
    rw [h2k, le_div_iff₀ hη_pos]; linarith
  have hwidth_le : 17 * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) ≤ η := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact hk_spec
  let N₁ : ℕ := 12 * 2 ^ (2 * k)
  let N₂ : ℕ := 9 * 2 ^ (2 * k) + 1
  let codes : Finset (Finset (Fin N₁) × Finset (Fin N₂)) :=
    Finset.univ.filter fun c ↦
      ∃ T ∈ optimalTransportMapSet 0 1 unitIntervalUniform,
        encodeMap k (fun x ↦ (T x : ℝ)) = c
  let ℬ := codes.image (decodeBracket k)
  refine ⟨ℬ, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    simp only [codes, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨T, hT, rfl⟩; exact (decodeBracket_encodeMap hk_pos hT).1
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    simp only [codes, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨T, hT, rfl⟩; exact (decodeBracket_encodeMap hk_pos hT).2.1.mono_eps hwidth_le
  · rintro g ⟨T, hT, rfl⟩
    have hc : encodeMap k (fun x ↦ (T x : ℝ)) ∈ codes := by
      simp only [codes, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨T, hT, rfl⟩
    exact ⟨decodeBracket k (encodeMap k (fun x ↦ (T x : ℝ))),
      Finset.mem_image_of_mem _ hc, (decodeBracket_encodeMap hk_pos hT).2.2⟩
  · have hcard_le : ℬ.card ≤ 2 ^ (22 * 2 ^ (2 * k)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
          Fintype.card_finset, Fintype.card_fin, ← pow_add]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := Nat.one_le_two_pow (n := 2 * k); omega))
    have hlog_le : Real.log (ℬ.card : ℝ) ≤ Real.log ((2 : ℝ) ^ (22 * 2 ^ (2 * k))) := by
      rcases eq_or_ne ℬ.card 0 with h0 | hne
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
      · simpa using Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
          (show (ℬ.card : ℝ) ≤ ((2 ^ (22 * 2 ^ (2 * k)) : ℕ) : ℝ) by exact_mod_cast hcard_le)
    calc Real.log (ℬ.card : ℝ) ≤ Real.log ((2 : ℝ) ^ (22 * 2 ^ (2 * k))) := hlog_le
      _ = 22 * (2 : ℝ) ^ (2 * k) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 22 * (68 / η) * Real.log 2 := by gcongr
      _ = 1496 * Real.log 2 / η := by ring

end BracketConstruction

end Papers.arxiv_2206_01447
