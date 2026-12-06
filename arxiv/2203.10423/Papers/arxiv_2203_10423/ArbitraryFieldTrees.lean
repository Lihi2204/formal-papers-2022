module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Dung The Tran,
   "The Erdos-Falconer distance problem in the tree setting", arXiv:2203.10423 (v1),
   https://arxiv.org/abs/2203.10423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.EuclideanConfiguration.OuTaylorTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_10423.Defs
public import Papers.arxiv_2203_10423.PinnedLemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Threshold and Arbitrary-Field Pinned Planar Trees

This module formalizes the continuous Euclidean pinned-tree Hausdorff-dimension threshold of Ou and
Taylor (`theorem_1_1_ou_taylor`) together with the arbitrary-field isotropic-line threshold
(`isotropicThreshold`) and inductive pinned-tree realization theorems (`theorem_4_1_arbitrary_field`
and `theorem_1_3_pinned_trees_arbitrary`) from Pham–Senger–Tran (`arXiv:2203.10423v1`). All
inductive tree decompositions, disjoint set splittings, and threshold reductions are proved under
standard Lean axioms atop the registered Ou–Taylor Euclidean pillar
(`EuclideanGeometry.ou_taylor_pinned_tree_positive_measure`) and the arbitrary-field non-isotropic
isosceles triple pillar (`PlanarDistance.murphy_isoscelesTriples_arbitrary_field` via
`Papers.«arxiv-2203.10423».PinnedLemmas`).

## Main declarations

- `Papers.«arxiv-2203.10423».theorem_1_1_ou_taylor`: for any finite tree $T$ with $k \ge 1$ edges,
  vertex $v$, and compact planar set $A \subset \mathbb{R}^2$ with $\dim_{\mathcal{H}}(A) > 5 / 4$,
  there exists $x \in A$ whose Euclidean pinned tree edge-length set in $A$ has positive Lebesgue
  measure.
- `Papers.«arxiv-2203.10423».isotropicThreshold`,
  `Papers.«arxiv-2203.10423».isotropicThreshold_def`: the isotropic-line intersection threshold
  $M = \frac{1}{4} (16 K)^{-(k - 1)} \lfloor n / 8 \rfloor^{(2 / 3)^{k - 1}}$ with
  $K = \mathrm{murphyConst}$.
- `Papers.«arxiv-2203.10423».exists_arbitrary_subset_pinnedTreeEdgeLengthVectors`,
  `Papers.«arxiv-2203.10423».theorem_4_1_arbitrary_field`: balanced two-set arbitrary-field pinned
  tree theorem producing $H' \subseteq H$ of size at least $(16 K)^{-k} |H|^{(2 / 3)^k}$ such that
  every $x \in H'$ determines $\gg |E|^{2 k / 3}$ distinct pinned tree edge-length vectors with
  unpinned vertices in $E$.
- `Papers.«arxiv-2203.10423».theorem_1_3_pinned_trees_arbitrary`: single-set arbitrary-field pinned
  tree theorem under the characteristic cutoff $|E| \le (\mathrm{char}\, F)^{4 / 3}$ (when
  $\mathrm{char}\, F > 0$) and isotropic-line cap `isotropicThreshold k E.card`.

## Source correspondence

- `arXiv:2203.10423v1` (`main.tex`):
  - Theorem 1.1 (`\label{O-T}`, lines 109–111): `theorem_1_1_ou_taylor`.
  - Theorem 1.3 (`\label{tree1}`, lines 126–128): `isotropicThreshold`,
    `theorem_1_3_pinned_trees_arbitrary`.
  - Theorem 4.1 (`\label{techArbi}`, lines 320–509): `isotropicThreshold`,
    `exists_arbitrary_subset_pinnedTreeEdgeLengthVectors`, `theorem_4_1_arbitrary_field`.

## Formalization notes

- Theorem 4.1 (`\label{techArbi}`, `main.tex` lines 320–322) omits the lower cardinality hypothesis
  $|E| \gg_k 1$ that is stated in Theorem 1.3 (`\label{tree1}`, line 127) and used throughout the
  proof (`s = \lfloor |F| / |F_2'| \rfloor \ge 2` on line 373 and non-empty halving
  $\lfloor |E| / 2 \rfloor$); for $k = 1$, $E = F = \{x\} \subset \mathbb{R}^2$ has no isotropic
  lines, satisfies $M = 0$ vacuously, and admits zero injective pinned realizations of $K_2$ while
  $(16 K)^{-1} |F|^{2 / 3} > 0$. Imposing the explicit lower bound $2^{3 k + 3} \le |E|$ repairs
  Theorem 4.1 cleanly while preserving Theorem 1.3 verbatim with $N_0 = 2^{3 k + 3}$.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance FiniteFieldIncidence EuclideanGeometry

/-! ### 1. Continuous Euclidean Pinned Tree Threshold -/

section EuclideanThreshold

/-- For any finite tree $T$ with at least one edge, any vertex $v$ of $T$, and any compact subset
$A \subset \mathbb{R}^2$ of Hausdorff dimension strictly greater than $5 / 4$, there exists a pin
$x \in A$ such that the set of Euclidean edge-length vectors of injective realizations of $(T, v)$
in $A$ pinned at $x$ has positive Lebesgue measure. -/
theorem theorem_1_1_ou_taylor {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : IsCompact A)
    (hdim : ENNReal.ofReal (5 / 4 : ℝ) < dimH A) :
    ∃ x ∈ A, 0 < MeasureTheory.volume (pinnedTreeEdgeLengthSet T v x A) :=
  EuclideanGeometry.ou_taylor_pinned_tree_positive_measure T hT hk v A hA hdim

end EuclideanThreshold

/-! ### 2. Isotropic-Line Threshold and Exponent Inequalities -/

section IsotropicThreshold

/-- Isotropic-line intersection cap
$M = \frac{1}{4} (16 K)^{-(k - 1)} \lfloor n / 8 \rfloor^{(2 / 3)^{k - 1}}$
governing the arbitrary-field pinned-tree theorem for trees with $k$ edges on planar point sets of
cardinality $n$, where $K = \mathrm{murphyConst}$. -/
noncomputable def isotropicThreshold.{u} (k n : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ((16 * murphyConst.{u}) ^ (k - 1))⁻¹ *
    ((n / 8 : ℕ) : ℝ) ^ ((2 / 3 : ℝ) ^ (k - 1))

theorem isotropicThreshold_def.{u} (k n : ℕ) :
    isotropicThreshold.{u} k n =
      (1 / 4 : ℝ) * ((16 * murphyConst.{u}) ^ (k - 1))⁻¹ *
        ((n / 8 : ℕ) : ℝ) ^ ((2 / 3 : ℝ) ^ (k - 1)) := by
  rfl

private lemma rpow_two_thirds_pow_le_self {x : ℝ} (hx : 1 ≤ x) (j : ℕ) :
    x ^ ((2 / 3 : ℝ) ^ j) ≤ x := by
  simpa [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hx (pow_le_one₀ (by norm_num) (by norm_num))

/-- When $1 \le k$ and $64 \le n$, `isotropicThreshold k n` is strictly bounded above by
$\lfloor n / 2 \rfloor / 2^{3 k}$. -/
private lemma isotropicThreshold_lt_div_pow.{u} {k n : ℕ} (hk : 1 ≤ k) (hn : 64 ≤ n) :
    isotropicThreshold.{u} k n < ((n / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (3 * k) := by
  rw [isotropicThreshold_def]
  set m : ℕ := n / 2
  have hn8_ge1 : (1 : ℝ) ≤ ((n / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 8)
  have hrpow_le : ((n / 8 : ℕ) : ℝ) ^ ((2 / 3 : ℝ) ^ (k - 1)) ≤ (n : ℝ) / 8 := by
    have h1 := rpow_two_thirds_pow_le_self hn8_ge1 (k - 1)
    have h2 : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 8
    linarith
  have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
  have hpow6 : (2 : ℝ) ^ (6 * (k - 1)) ≤ (16 * murphyConst.{u}) ^ (k - 1) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) (k - 1)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_anti₀ (pow_pos (by norm_num) _) hpow6) hrpow_le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.mpr (pow_nonneg (by norm_num) _)))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hn_lt_4m : (n : ℝ) < 4 * (m : ℝ) := by exact_mod_cast (by omega : n < 4 * m)
  have h6eq : (2 : ℝ) ^ (6 * (k - 1)) * 8 = (2 : ℝ) ^ (6 * k - 3) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add,
      show 6 * (k - 1) + 3 = 6 * k - 3 by omega]
  have hlt : (n : ℝ) / (2 : ℝ) ^ (6 * k - 3) < (4 * (m : ℝ)) / (2 : ℝ) ^ (6 * k - 3) :=
    div_lt_div_of_pos_right hn_lt_4m (pow_pos (by norm_num) _)
  have hpow3 : (2 : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (6 * k - 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc (1 / 4 : ℝ) * ((16 * murphyConst.{u}) ^ (k - 1))⁻¹ *
        ((n / 8 : ℕ) : ℝ) ^ ((2 / 3 : ℝ) ^ (k - 1))
      ≤ (1 / 4 : ℝ) * (((2 : ℝ) ^ (6 * (k - 1)))⁻¹ * ((n : ℝ) / 8)) := by linarith
    _ = ((n : ℝ) / (2 : ℝ) ^ (6 * k - 3)) / 4 := by
        rw [← h6eq, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ < (4 * (m : ℝ) / (2 : ℝ) ^ (6 * k - 3)) / 4 := div_lt_div_of_pos_right hlt (by norm_num)
    _ = (m : ℝ) / (2 : ℝ) ^ (6 * k - 3) := by ring
    _ ≤ (m : ℝ) / (2 : ℝ) ^ (3 * k) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (pow_pos (by norm_num) _) hpow3

private lemma isotropic_step_lt {M : ℝ} {n a e₁ e₂ : ℕ}
    (hM : M < (n : ℝ) / (2 : ℝ) ^ e₁) (hlt : (n : ℝ) < 4 * (a : ℝ))
    (hge : e₂ + 2 ≤ e₁) (h2e : 2 ≤ e₁) : M < (a : ℝ) / (2 : ℝ) ^ e₂ := by
  have h1 : (n : ℝ) / (2 : ℝ) ^ e₁ < (4 * (a : ℝ)) / (2 : ℝ) ^ e₁ :=
    div_lt_div_of_pos_right hlt (pow_pos (by norm_num) _)
  have h2 : (4 * (a : ℝ)) / (2 : ℝ) ^ e₁ = (a : ℝ) / (2 : ℝ) ^ (e₁ - 2) := by
    rw [show e₁ = 2 + (e₁ - 2) by omega, pow_add]; norm_num; ring
  have h3 : (a : ℝ) / (2 : ℝ) ^ (e₁ - 2) ≤ (a : ℝ) / (2 : ℝ) ^ e₂ :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg a) (pow_pos (by norm_num) _)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

private lemma rpow_two_thirds_div_pow_le {n a : ℕ} {b : ℝ} (hn : 0 < (n : ℝ)) (hb : 1 ≤ b)
    (ha : (n : ℝ) / b ≤ (a : ℝ)) (j : ℕ) :
    (n : ℝ) ^ ((2 * j : ℝ) / 3) / b ^ j ≤ (a : ℝ) ^ ((2 * j : ℝ) / 3) := by
  have hb0 : 0 < b := by linarith
  have hexp : (2 * j : ℝ) / 3 ≤ (j : ℝ) := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hbpow : b ^ ((2 * j : ℝ) / 3) ≤ b ^ j := by
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hb hexp
  calc (n : ℝ) ^ ((2 * j : ℝ) / 3) / b ^ j
      ≤ (n : ℝ) ^ ((2 * j : ℝ) / 3) / b ^ ((2 * j : ℝ) / 3) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hn.le _) (Real.rpow_pos_of_pos hb0 _) hbpow
    _ = ((n : ℝ) / b) ^ ((2 * j : ℝ) / 3) := (Real.div_rpow hn.le hb0.le ((2 * j : ℝ) / 3)).symm
    _ ≤ (a : ℝ) ^ ((2 * j : ℝ) / 3) := Real.rpow_le_rpow (div_nonneg hn.le hb0.le) ha
        (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg j)) (by norm_num))

private lemma rpow_two_thirds_div_four_le {n m : ℕ} (hn : 0 < (n : ℝ))
    (hm : (n : ℝ) / 4 ≤ (m : ℝ)) (j : ℕ) :
    (n : ℝ) ^ ((2 * j : ℝ) / 3) / (2 : ℝ) ^ (2 * j) ≤ (m : ℝ) ^ ((2 * j : ℝ) / 3) := by
  have h4pow : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  exact h4pow ▸ rpow_two_thirds_div_pow_le hn (by norm_num) hm j

private lemma rpow_two_thirds_mul_add {x : ℝ} (hx : 0 < x) (a b : ℕ) :
    x ^ ((2 * a : ℝ) / 3) * x ^ ((2 * b : ℝ) / 3) = x ^ ((2 * (a + b : ℕ) : ℝ) / 3) := by
  rw [← Real.rpow_add hx]; congr 1; push_cast; ring

private lemma div_mul_le_of_rpow_le {A C X Y Z : ℝ} (hA : 0 ≤ A) (hXY : X / C ≤ Y)
    (hYZ : A * Y ≤ Z) : (A / C) * X ≤ Z := by
  calc (A / C) * X = A * (X / C) := by ring
    _ ≤ A * Y := mul_le_mul_of_nonneg_left hXY hA
    _ ≤ Z := hYZ

private lemma four_factor_mul_le {a₁ b₁ b₂ c₁ c₂ d₁ d₂ x : ℝ}
    (hc : a₁ ≤ b₁ * b₂) (hx : x = c₁ * c₂) (h1 : b₁ * c₁ ≤ d₁) (h2 : b₂ * c₂ ≤ d₂)
    (hb1 : 0 ≤ b₁) (hb2 : 0 ≤ b₂) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) :
    a₁ * x ≤ d₁ * d₂ := by
  have h12 : (b₁ * c₁) * (b₂ * c₂) ≤ d₁ * d₂ :=
    mul_le_mul h1 h2 (mul_nonneg hb2 hc2) (le_trans (mul_nonneg hb1 hc1) h1)
  calc a₁ * x ≤ (b₁ * b₂) * (c₁ * c₂) :=
        mul_le_mul_of_nonneg_right hc (hx ▸ mul_nonneg hc1 hc2) |>.trans_eq (by rw [hx])
    _ = (b₁ * c₁) * (b₂ * c₂) := by ring
    _ ≤ d₁ * d₂ := h12

end IsotropicThreshold

/-! ### 3. Disjoint-Set Inductive Pinned-Tree Bound over Arbitrary Fields -/

section DisjointTreeInduction

/-- Internal inductive constant $((16 (K + 1))^k \cdot 2^{3 k^2})^{-1}$ for the disjoint-set
arbitrary-field pinned-tree induction. -/
private noncomputable def treeStepConst.{u} (k : ℕ) : ℝ :=
  ((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k))⁻¹

private lemma treeStepConst_pos.{u} (k : ℕ) : 0 < treeStepConst.{u} k := by
  dsimp only [treeStepConst]
  have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
  exact inv_pos.mpr (mul_pos (pow_pos (by linarith) k) (pow_pos (by norm_num) _))

private lemma treeStepConst_le_of_mul_pow.{u} {k a b : ℕ} (ha : a = k) (hb : b ≤ 3 * k * k) :
    treeStepConst.{u} k ≤ ((16 * (murphyConst.{u} + 1)) ^ a * (2 : ℝ) ^ b)⁻¹ := by
  have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
  subst ha
  exact inv_anti₀ (mul_pos (pow_pos (by linarith) a) (pow_pos (by norm_num) _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hb) (pow_nonneg (by linarith) _))

private lemma card_s_mul_r_half {N r : ℕ} (hs : 2 ≤ N / r) (hr : 0 < r) :
    (N : ℝ) / 4 ≤ ((N / r : ℕ) : ℝ) * ((r : ℝ) / 2) := by
  have hsr : N ≤ 2 * (N / r * r) := by
    have := Nat.div_add_mod N r; have := Nat.mod_lt N hr; nlinarith
  have hsr_real : (N : ℝ) ≤ 2 * (((N / r : ℕ) : ℝ) * (r : ℝ)) := by exact_mod_cast hsr
  linarith

private lemma union_div_pow_le {α : Type*} [DecidableEq α] {H H₁ H₂ A₁ A₂ : Finset α}
    {d : ℝ} (hsum : H₁.card + H₂.card = H.card) (hdisj : Disjoint A₁ A₂)
    (h1 : (H₁.card : ℝ) / d ≤ (A₁.card : ℝ)) (h2 : (H₂.card : ℝ) / d ≤ (A₂.card : ℝ)) :
    (H.card : ℝ) / d ≤ ((A₁ ∪ A₂).card : ℝ) := by
  have hsum_real : (H₁.card : ℝ) + (H₂.card : ℝ) = (H.card : ℝ) := by exact_mod_cast hsum
  have hcard_u : ((A₁ ∪ A₂).card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  rw [hcard_u, ← hsum_real, add_div]
  exact add_le_add h1 h2

private lemma one_le_degree_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V) : 1 ≤ T.degree v := by
  classical
  have hcardV : 2 ≤ Fintype.card V := by have := hT.card_edgeFinset; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p, _⟩ := hT.connected.exists_isPath v w
  have hadj : T.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hw.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.snd, (SimpleGraph.mem_neighborFinset T v p.snd).mpr hadj⟩

private lemma hiso_subset {F : Type*} [CommRing F] [DecidableEq F] {A B : Finset (F × F)} {M : ℝ}
    (hAB : A ⊆ B)
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((B.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M) :
    ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((A.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M :=
  fun ℓ hℓ ↦ (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hAB))).trans
    (hiso ℓ hℓ)

private lemma hchar_subset {F : Type*} [CommRing F] {A B : Finset (F × F)} (hAB : A ⊆ B)
    (hchar : ringChar F ≠ 0 → (B.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) :
    ringChar F ≠ 0 → (A.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ) :=
  fun hc ↦ (Nat.cast_le.mpr (Finset.card_le_card hAB)).trans (hchar hc)

/-- Amplified disjoint-set pinned-tree induction over an arbitrary field $F$: when $E, H \subseteq
F \times F$ are disjoint of equal cardinality $|E| = |H| \ge 2^{3 k + 1}$ with
$(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le (\mathrm{char}\, F)^{4 / 3})$ and every isotropic
line meets $E$ in at most $M < |E| / 2^{3 k}$ points, at least $|H| / 2^k$ points $x \in H$
determine at least $\mathrm{treeStepConst}(k) \cdot |E|^{2 k / 3}$ distinct pinned tree edge-length
vectors with unpinned vertices in $E$. -/
private theorem exists_subset_disjoint_arbitrary.{u, v} :
    ∀ k : ℕ, 1 ≤ k →
      ∀ {V : Type v} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (w : V),
        ∀ {F : Type u} [Field F] [DecidableEq F]
          (E H : Finset (F × F)) {M : ℝ},
          Disjoint E H → E.card = H.card → 2 ^ (3 * k + 1) ≤ E.card →
          (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
          M < (E.card : ℝ) / (2 : ℝ) ^ (3 * k) →
          (∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M) →
          ∃ H' ⊆ H, (H.card : ℝ) / (2 : ℝ) ^ k ≤ (H'.card : ℝ) ∧
            ∀ x ∈ H', treeStepConst.{u} k * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk V _ _ T _ hT hk_edges w F _ _ E H M hdisj hEH hcard hchar hM hisoE
    set D : ℝ := 16 * (murphyConst.{u} + 1)
    have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hE4 : 4 ≤ E.card := by norm_num at hcard; omega
      have hM8 : M < (E.card : ℝ) / 8 := by norm_num at hM; exact hM
      obtain ⟨H', hH'_sub, hH'_card, hH'_dist⟩ :=
        lemma_2_5_amplified.{u} E H hEH hE4 hchar hM8 hisoE
      refine ⟨H', hH'_sub, by simpa using hH'_card, fun x hx ↦ ?_⟩
      have hconst : treeStepConst.{u} 1 ≤ D⁻¹ :=
        (treeStepConst_le_of_mul_pow.{u} (a := 1) (b := 0) rfl (by norm_num)).trans_eq
          (by dsimp only [D]; simp)
      have hstep : treeStepConst.{u} 1 * (E.card : ℝ) ^ ((2 * (1 : ℕ) : ℝ) / 3) ≤
          (E.card : ℝ) ^ (2 / 3 : ℝ) / D := by
        simpa [div_eq_inv_mul] using
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (hstep.trans (hH'_dist x hx)).trans (Nat.cast_le.mpr
        (card_pinnedNonzeroDistSet_le_card_pinnedTreeEdgeLengthVectors hT hk_edges w x E))
    · have hpow_succ : 2 * 2 ^ (3 * k) ≤ E.card := by rwa [pow_succ, mul_comm] at hcard
      have hpow64 : 64 ≤ 2 ^ (3 * k) :=
        (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have hn_pos : 0 < (E.card : ℝ) := by exact_mod_cast (by omega : 0 < E.card)
      have hdeg_pos : 1 ≤ T.degree w := one_le_degree_of_isTree hT (by omega) w
      rcases eq_or_lt_of_le hdeg_pos with hw1 | hw2
      · have hw : T.degree w = 1 := hw1.symm
        obtain ⟨u, hu_singleton⟩ := Finset.card_eq_one.mp
          ((SimpleGraph.card_neighborFinset_eq_degree T w).trans hw)
        have hwu : T.Adj w u := (SimpleGraph.mem_neighborFinset T w u).mp
          (hu_singleton ▸ Finset.mem_singleton_self u)
        let u₁ : {z : V | z ≠ w} := ⟨u, hwu.ne'⟩
        have hT₁ := isTree_induce_compl_of_degree_eq_one hT hw
        have hk₁ : (T.induce {z : V | z ≠ w}).edgeFinset.card = k - 1 := by
          have := card_edgeFinset_induce_compl_of_degree_eq_one hT hw; omega
        let m : ℕ := E.card / 2
        have hm_pow : 2 ^ (3 * k) ≤ m := by omega
        have hn_lt_4m : (E.card : ℝ) < 4 * (m : ℝ) := by exact_mod_cast (by omega : E.card < 4 * m)
        have hn_div4_le_m : (E.card : ℝ) / 4 ≤ (m : ℝ) := by linarith
        obtain ⟨E₁, E₂, hE₁_sub, hE₂_sub, hdisj_E, hE₁_card, hE₂_card⟩ :=
          exists_disjoint_subsets_card E m m (by omega)
        have hE₁_thresh : 2 ^ (3 * (k - 1) + 1) ≤ E₁.card := by
          rw [hE₁_card]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hm_pow
        have hM_E₁ : M < (E₁.card : ℝ) / (2 : ℝ) ^ (3 * (k - 1)) := by
          rw [hE₁_card]; exact isotropic_step_lt hM hn_lt_4m (by omega) (by omega)
        obtain ⟨E₂', hE₂'_sub, hE₂'_card, hE₂'_vec⟩ :=
          ih (k - 1) (by omega) (by omega) (T.induce {z : V | z ≠ w}) hT₁ hk₁ u₁ E₁ E₂
            hdisj_E (hE₁_card.trans hE₂_card.symm) hE₁_thresh (hchar_subset hE₁_sub hchar)
            hM_E₁ (hiso_subset hE₁_sub hisoE)
        rw [hE₂_card] at hE₂'_card; rw [hE₁_card] at hE₂'_vec
        set r : ℕ := E₂'.card
        have hr_pow : (2 : ℝ) ^ (2 * k + 1) ≤ (r : ℝ) := by
          have hm_real : (2 : ℝ) ^ (3 * k) ≤ (m : ℝ) := by exact_mod_cast hm_pow
          have hdiv : (2 : ℝ) ^ (2 * k + 1) ≤ (m : ℝ) / (2 : ℝ) ^ (k - 1) := by
            rw [le_div_iff₀ (pow_pos (by norm_num) _), ← pow_add,
              show (2 * k + 1) + (k - 1) = 3 * k by omega]
            exact hm_real
          exact hdiv.trans hE₂'_card
        have hr4 : 4 ≤ r := by
          have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) :=
            (show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
          exact_mod_cast (by linarith : (4 : ℝ) ≤ (r : ℝ))
        have hr_le_m : r ≤ m := (Finset.card_le_card hE₂'_sub).trans_eq hE₂_card
        let s : ℕ := H.card / r
        have hs_ge_two : 2 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hM_r : M < (r : ℝ) / 8 := by
          have h1 := isotropic_step_lt hM hn_lt_4m (e₂ := k + 2) (by omega) (by omega)
          have h2 : (m : ℝ) / (2 : ℝ) ^ (k + 2) = ((m : ℝ) / (2 : ℝ) ^ (k - 1)) / 8 := by
            rw [div_div, show k + 2 = (k - 1) + 3 by omega, pow_add]; norm_num
          linarith
        obtain ⟨G, hG_sub, hG_card, hG_disj⟩ :=
          exists_disjoint_family_card H s r (Nat.div_mul_le_self _ _)
        have hexG' : ∀ j : Fin s, ∃ G' ⊆ G j, (r : ℝ) / 2 ≤ (G'.card : ℝ) ∧
            ∀ x ∈ G', (r : ℝ) ^ (2 / 3 : ℝ) / D ≤ ((pinnedNonzeroDistSet x E₂').card : ℝ) := by
          intro j
          obtain ⟨G', hsub, hcard', hdist'⟩ :=
            lemma_2_5_amplified.{u} E₂' (G j) (hG_card j).symm hr4
              (hchar_subset (hE₂'_sub.trans hE₂_sub) hchar) hM_r
              (hiso_subset (hE₂'_sub.trans hE₂_sub) hisoE)
          rw [hG_card j] at hcard'; exact ⟨G', hsub, hcard', hdist'⟩
        let G' : Fin s → Finset (F × F) := fun j ↦ (hexG' j).choose
        have hG'_sub : ∀ j, G' j ⊆ G j := fun j ↦ (hexG' j).choose_spec.1
        let H' : Finset (F × F) := Finset.univ.biUnion G'
        refine ⟨H', Finset.biUnion_subset.mpr fun j _ ↦ (hG'_sub j).trans (hG_sub j), ?_, ?_⟩
        · have hdisj_G' : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint G' :=
            fun i _ j _ hij ↦ (hG_disj hij).mono (hG'_sub i) (hG'_sub j)
          have hsum_ge : (s : ℝ) * ((r : ℝ) / 2) ≤ (H'.card : ℝ) := by
            rw [Finset.card_biUnion hdisj_G']; push_cast
            simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
              fun j _ ↦ show (r : ℝ) / 2 ≤ ((G' j).card : ℝ) from (hexG' j).choose_spec.2.1
          have h4_le : (H.card : ℝ) / 4 ≤ (H'.card : ℝ) :=
            (card_s_mul_r_half hs_ge_two (by omega)).trans hsum_ge
          have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
            (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by omega)
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hpow4).trans h4_le
        · intro x hx
          obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
          have hx_not_E₁ : x ∉ E₁ := fun hx₁ ↦ Finset.disjoint_left.mp hdisj (hE₁_sub hx₁)
            (Finset.biUnion_subset.mpr (fun i _ ↦ (hG'_sub i).trans (hG_sub i)) hx)
          let m_vec : ℕ := ⌈treeStepConst.{u} (k - 1) * (m : ℝ) ^ ((2 * (k - 1 : ℕ) : ℝ) / 3)⌉₊
          have hglue_nat : (pinnedNonzeroDistSet x E₂').card * m_vec ≤
              (pinnedTreeEdgeLengthVectors T w x E).card :=
            (card_pinnedTreeEdgeLengthVectors_ge_of_degree_eq_one hwu hE₂'_sub
              hx_not_E₁ (fun y hy ↦ Nat.ceil_le.mpr (hE₂'_vec y hy))).trans
              (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T w x
                (Finset.union_subset hE₁_sub hE₂_sub)))
          have hglue_real : ((pinnedNonzeroDistSet x E₂').card : ℝ) * (m_vec : ℝ) ≤
              ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by exact_mod_cast hglue_nat
          have hm_rpow := rpow_two_thirds_div_four_le hn_pos hn_div4_le_m (k - 1)
          have hr_ge_n : (E.card : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (r : ℝ) := by
            have h1 : (E.card : ℝ) / (2 : ℝ) ^ (k + 1) =
                ((E.card : ℝ) / 4) / (2 : ℝ) ^ (k - 1) := by
              rw [div_div, show k + 1 = 2 + (k - 1) by omega, pow_add]; norm_num
            exact (h1 ▸ div_le_div_of_nonneg_right hn_div4_le_m
              (pow_nonneg (by norm_num) _)).trans hE₂'_card
          have hr_rpow :
              (E.card : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (r : ℝ) ^ (2 / 3 : ℝ) := by
            simpa using rpow_two_thirds_div_pow_le hn_pos (one_le_pow₀ (by norm_num)) hr_ge_n 1
          have hexp_sum : (E.card : ℝ) ^ ((2 * k : ℝ) / 3) =
              (E.card : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ ((2 * (k - 1 : ℕ) : ℝ) / 3) := by
            simpa [Nat.add_sub_cancel' (by omega : 1 ≤ k)] using
              (rpow_two_thirds_mul_add hn_pos 1 (k - 1)).symm
          have h1 : (D * (2 : ℝ) ^ (k + 1))⁻¹ * (E.card : ℝ) ^ (2 / 3 : ℝ) ≤
              ((pinnedNonzeroDistSet x E₂').card : ℝ) := by
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
              div_mul_le_of_rpow_le (inv_nonneg.mpr hD_pos.le) hr_rpow
                (by simpa [div_eq_inv_mul] using (hexG' j).choose_spec.2.2 x hxj)
          have h2 : (treeStepConst.{u} (k - 1) / (2 : ℝ) ^ (2 * (k - 1))) *
              (E.card : ℝ) ^ ((2 * (k - 1 : ℕ) : ℝ) / 3) ≤ (m_vec : ℝ) :=
            div_mul_le_of_rpow_le (treeStepConst_pos.{u} (k - 1)).le hm_rpow (Nat.le_ceil _)
          have hconst_one : treeStepConst.{u} k ≤
              (D * (2 : ℝ) ^ (k + 1))⁻¹ *
                (treeStepConst.{u} (k - 1) / (2 : ℝ) ^ (2 * (k - 1))) := by
            have hle := treeStepConst_le_of_mul_pow.{u} (k := k) (a := 1 + (k - 1))
              (b := (k + 1) + 3 * (k - 1) * (k - 1) + 2 * (k - 1)) (by omega)
              (by zify [show 1 ≤ k by omega]; nlinarith)
            refine hle.trans_eq ?_
            dsimp only [treeStepConst, D]
            simp only [pow_add, pow_one, div_eq_mul_inv, ← mul_inv]
            congr 1; ring
          refine (four_factor_mul_le hconst_one hexp_sum h1 h2 ?_ ?_ ?_ ?_).trans hglue_real
          · exact inv_nonneg.mpr (mul_nonneg hD_pos.le (pow_nonneg (by norm_num) _))
          · exact div_nonneg (treeStepConst_pos.{u} (k - 1)).le (pow_nonneg (by norm_num) _)
          · exact Real.rpow_nonneg hn_pos.le _
          · exact Real.rpow_nonneg hn_pos.le _
      · obtain ⟨S₁, S₂, hw₁, hw₂, huniv, hinter, hT₁, hT₂, hk₁_pos, hk₂_pos, hk_sum, -⟩ :=
          exists_tree_partition_of_two_le_degree hT hw2
        set k₁ := (T.induce (S₁ : Set V)).edgeFinset.card
        set k₂ := (T.induce (S₂ : Set V)).edgeFinset.card
        have hk_sum' : k₁ + k₂ = k := hk_sum.trans hk_edges
        have hhalf : ∀ (A : Finset (F × F)), A ⊆ H → H.card / 2 ≤ A.card →
            A.card ≤ H.card - H.card / 2 →
            ∃ A'' ⊆ A, (A.card : ℝ) / (2 : ℝ) ^ k ≤ (A''.card : ℝ) ∧
              ∀ x ∈ A'', treeStepConst.{u} k * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
                ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
          intro A hA_sub hA_lo hA_hi
          have hA_pow : 2 ^ (3 * k) ≤ A.card := by omega
          have hn_lt_4A : (E.card : ℝ) < 4 * (A.card : ℝ) := by
            exact_mod_cast (by omega : E.card < 4 * A.card)
          have hn_div4_le_A : (E.card : ℝ) / 4 ≤ (A.card : ℝ) := by linarith
          obtain ⟨E₁, hE₁_mem⟩ := Finset.powersetCard_nonempty.mpr (by omega : A.card ≤ E.card)
          obtain ⟨hE₁_sub, hE₁_card⟩ := Finset.mem_powersetCard.mp hE₁_mem
          let E₂ := E \ E₁
          have hE₂_sub : E₂ ⊆ E := Finset.sdiff_subset
          have hdisj_E₁₂ : Disjoint E₁ E₂ := disjoint_sdiff_self_right
          have hE₂_card_ge : H.card / 2 ≤ E₂.card := by
            rw [Finset.card_sdiff_of_subset hE₁_sub, hE₁_card]; omega
          have hE₁_thresh : 2 ^ (3 * k₁ + 1) ≤ E₁.card := by
            rw [hE₁_card]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hA_pow
          have hM_E₁ : M < (E₁.card : ℝ) / (2 : ℝ) ^ (3 * k₁) := by
            rw [hE₁_card]; exact isotropic_step_lt hM hn_lt_4A (by omega) (by omega)
          obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
            ih k₁ (by omega) hk₁_pos (T.induce (S₁ : Set V)) hT₁ rfl ⟨w, hw₁⟩ E₁ A
              (hdisj.mono hE₁_sub hA_sub) hE₁_card hE₁_thresh (hchar_subset hE₁_sub hchar)
              hM_E₁ (hiso_subset hE₁_sub hisoE)
          rw [hE₁_card] at hA'_vec
          let r : ℕ := min A'.card E₂.card
          have hr_ge : (A.card : ℝ) / (2 : ℝ) ^ k₁ ≤ (r : ℝ) := by
            rw [Nat.cast_min]; refine le_min hA'_card ?_
            have hA_le_2E₂ : (A.card : ℝ) ≤ 2 * (E₂.card : ℝ) := by
              exact_mod_cast (by omega : A.card ≤ 2 * E₂.card)
            have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ k₁ := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk₁_pos
            exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hpow2).trans
              (by linarith)
          obtain ⟨A_star, hA_star_mem⟩ :=
            Finset.powersetCard_nonempty.mpr (Nat.min_le_left A'.card E₂.card)
          obtain ⟨hA_star_sub, hA_star_card⟩ := Finset.mem_powersetCard.mp hA_star_mem
          obtain ⟨E₂', hE₂'_mem⟩ :=
            Finset.powersetCard_nonempty.mpr (Nat.min_le_right A'.card E₂.card)
          obtain ⟨hE₂'_sub, hE₂'_card⟩ := Finset.mem_powersetCard.mp hE₂'_mem
          have hr_thresh : 2 ^ (3 * k₂ + 1) ≤ r := by
            have hA_real : (2 : ℝ) ^ (3 * k) ≤ (A.card : ℝ) := by exact_mod_cast hA_pow
            have hdiv : (2 : ℝ) ^ (3 * k₂ + 1) ≤ (A.card : ℝ) / (2 : ℝ) ^ k₁ := by
              rw [le_div_iff₀ (pow_pos (by norm_num) _), ← pow_add]
              exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hA_real
            exact_mod_cast hdiv.trans hr_ge
          have hM_E₂' : M < (E₂'.card : ℝ) / (2 : ℝ) ^ (3 * k₂) := by
            rw [hE₂'_card]
            have h1 := isotropic_step_lt hM hn_lt_4A (e₂ := k₁ + 3 * k₂) (by omega) (by omega)
            have h2 : (A.card : ℝ) / (2 : ℝ) ^ (k₁ + 3 * k₂) ≤ (r : ℝ) / (2 : ℝ) ^ (3 * k₂) := by
              rw [pow_add, ← div_div]
              exact div_le_div_of_nonneg_right hr_ge (pow_nonneg (by norm_num) _)
            exact h1.trans_le h2
          obtain ⟨A'', hA''_sub, hA''_card, hA''_vec⟩ :=
            ih k₂ (by omega) hk₂_pos (T.induce (S₂ : Set V)) hT₂ rfl ⟨w, hw₂⟩ E₂' A_star
              (hdisj.mono (hE₂'_sub.trans hE₂_sub) (hA_star_sub.trans (hA'_sub.trans hA_sub)))
              (hE₂'_card.trans hA_star_card.symm) (by rwa [hE₂'_card])
              (hchar_subset (hE₂'_sub.trans hE₂_sub) hchar) hM_E₂'
              (hiso_subset (hE₂'_sub.trans hE₂_sub) hisoE)
          rw [hA_star_card] at hA''_card; rw [hE₂'_card] at hA''_vec
          refine ⟨A'', hA''_sub.trans (hA_star_sub.trans hA'_sub), ?_, fun x hx ↦ ?_⟩
          · calc (A.card : ℝ) / (2 : ℝ) ^ k
                = ((A.card : ℝ) / (2 : ℝ) ^ k₁) / (2 : ℝ) ^ k₂ := by
                  rw [div_div, ← pow_add, hk_sum']
              _ ≤ (r : ℝ) / (2 : ℝ) ^ k₂ :=
                  div_le_div_of_nonneg_right hr_ge (pow_nonneg (by norm_num) _)
              _ ≤ (A''.card : ℝ) := hA''_card
          · have hx₁ : x ∈ A' := hA_star_sub (hA''_sub hx)
            have hpart_real :
                ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨w, hw₁⟩ x E₁).card : ℝ) *
                  ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V))
                    ⟨w, hw₂⟩ x E₂').card : ℝ) ≤
                  ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
              exact_mod_cast (card_pinnedTreeEdgeLengthVectors_ge_of_partition hw₁ hw₂ huniv hinter
                (hdisj_E₁₂.mono_right hE₂'_sub) x).trans
                (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T w x
                  (Finset.union_subset hE₁_sub (hE₂'_sub.trans hE₂_sub))))
            have hA_rpow := rpow_two_thirds_div_four_le hn_pos hn_div4_le_A k₁
            have hr_ge_n : (E.card : ℝ) / (2 : ℝ) ^ (k₁ + 2) ≤ (r : ℝ) := by
              have h1 : (E.card : ℝ) / (2 : ℝ) ^ (k₁ + 2) = ((E.card : ℝ) / 4) / (2 : ℝ) ^ k₁ := by
                rw [div_div, show k₁ + 2 = 2 + k₁ by omega, pow_add]; norm_num
              exact (h1 ▸ div_le_div_of_nonneg_right hn_div4_le_A
                (pow_nonneg (by norm_num) _)).trans hr_ge
            have hr_rpow : (E.card : ℝ) ^ ((2 * k₂ : ℝ) / 3) / (2 : ℝ) ^ ((k₁ + 2) * k₂) ≤
                (r : ℝ) ^ ((2 * k₂ : ℝ) / 3) := by
              rw [← (pow_mul (2 : ℝ) (k₁ + 2) k₂).symm]
              exact rpow_two_thirds_div_pow_le hn_pos (one_le_pow₀ (by norm_num)) hr_ge_n k₂
            have hexp_sum : (E.card : ℝ) ^ ((2 * k : ℝ) / 3) =
                (E.card : ℝ) ^ ((2 * k₁ : ℝ) / 3) * (E.card : ℝ) ^ ((2 * k₂ : ℝ) / 3) := by
              simpa [hk_sum'] using (rpow_two_thirds_mul_add hn_pos k₁ k₂).symm
            have h1 : (treeStepConst.{u} k₁ / (2 : ℝ) ^ (2 * k₁)) *
                (E.card : ℝ) ^ ((2 * k₁ : ℝ) / 3) ≤
                ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨w, hw₁⟩ x E₁).card : ℝ) :=
              div_mul_le_of_rpow_le (treeStepConst_pos.{u} k₁).le hA_rpow (hA'_vec x hx₁)
            have h2 : (treeStepConst.{u} k₂ / (2 : ℝ) ^ ((k₁ + 2) * k₂)) *
                (E.card : ℝ) ^ ((2 * k₂ : ℝ) / 3) ≤
                ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V)) ⟨w, hw₂⟩ x E₂').card : ℝ) :=
              div_mul_le_of_rpow_le (treeStepConst_pos.{u} k₂).le hr_rpow (hA''_vec x hx)
            have hconst_two : treeStepConst.{u} k ≤
                (treeStepConst.{u} k₁ / (2 : ℝ) ^ (2 * k₁)) *
                  (treeStepConst.{u} k₂ / (2 : ℝ) ^ ((k₁ + 2) * k₂)) := by
              have hle := treeStepConst_le_of_mul_pow.{u} (a := k₁ + k₂)
                (b := 3 * k₁ * k₁ + 2 * k₁ + 3 * k₂ * k₂ + (k₁ + 2) * k₂) hk_sum' (by
                  rw [← hk_sum']
                  have := Nat.le_mul_of_pos_right k₁ hk₂_pos
                  have := Nat.le_mul_of_pos_left k₂ hk₁_pos; nlinarith)
              refine hle.trans_eq ?_
              dsimp only [treeStepConst]
              simp only [pow_add, div_eq_mul_inv, ← mul_inv]
              congr 1; ring
            refine (four_factor_mul_le hconst_two hexp_sum h1 h2 ?_ ?_ ?_ ?_).trans hpart_real
            · exact div_nonneg (treeStepConst_pos.{u} k₁).le (pow_nonneg (by norm_num) _)
            · exact div_nonneg (treeStepConst_pos.{u} k₂).le (pow_nonneg (by norm_num) _)
            · exact Real.rpow_nonneg hn_pos.le _
            · exact Real.rpow_nonneg hn_pos.le _
        obtain ⟨H₁, hH₁_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.div_le_self H.card 2)
        obtain ⟨hH₁_sub, hH₁_card⟩ := Finset.mem_powersetCard.mp hH₁_mem
        let H₂ := H \ H₁
        have hH₂_card : H₂.card = H.card - H.card / 2 := by
          rw [Finset.card_sdiff_of_subset hH₁_sub, hH₁_card]
        obtain ⟨H₁'', hH₁''_sub, hH₁''_card, hH₁''_vec⟩ :=
          hhalf H₁ hH₁_sub (by omega) (by omega)
        obtain ⟨H₂'', hH₂''_sub, hH₂''_card, hH₂''_vec⟩ :=
          hhalf H₂ Finset.sdiff_subset (by omega) (by omega)
        refine ⟨H₁'' ∪ H₂'', Finset.union_subset (hH₁''_sub.trans hH₁_sub)
          (hH₂''_sub.trans Finset.sdiff_subset),
          union_div_pow_le (by omega) (disjoint_sdiff_self_right.mono hH₁''_sub hH₂''_sub)
            hH₁''_card hH₂''_card, ?_⟩
        intro x hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact hH₁''_vec x hx₁
        · exact hH₂''_vec x hx₂

end DisjointTreeInduction

/-! ### 4. Public Arbitrary-Field Pinned Tree Theorems -/

section ArbitraryFieldPinnedTrees

/-- Explicit-constant arbitrary-field pinned-tree theorem: for any finite tree $T$ with $k \ge 1$
edges, vertex $w$, field $F$, and finite subsets $E, H \subseteq F \times F$ with
$2^{3 k + 3} \le |E| = |H|$, $(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le
(\mathrm{char}\, F)^{4 / 3})$, and every isotropic line meeting $E$ in at most
`isotropicThreshold k H.card` points, there exists $H' \subseteq H$ with
$(16 K)^{-k} |H|^{(2 / 3)^k} \le |H'|$ such that every $x \in H'$ determines at least
$((16 (K + 1))^k \cdot 2^{3 k^2 + 2 k})^{-1} |E|^{2 k / 3}$ distinct pinned tree edge-length
vectors with unpinned vertices in $E$. -/
theorem exists_arbitrary_subset_pinnedTreeEdgeLengthVectors.{u, v}
    {V : Type v} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hk_edges : T.edgeFinset.card = k) (w : V)
    {F : Type u} [Field F] [DecidableEq F] (E H : Finset (F × F))
    (hEH : E.card = H.card) (hcard : 2 ^ (3 * k + 3) ≤ E.card)
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ))
    (hisoE : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{u} k H.card) :
    ∃ H' ⊆ H,
      ((16 * murphyConst.{u}) ^ k)⁻¹ * (H.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (H'.card : ℝ) ∧
      ∀ x ∈ H',
        ((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k + 2 * k))⁻¹ *
          (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
          ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
  have hpow_split : 4 * 2 ^ (3 * k + 1) ≤ H.card := by
    have h4 : 2 ^ (3 * k + 3) = 4 * 2 ^ (3 * k + 1) := by
      rw [show 3 * k + 3 = 2 + (3 * k + 1) by omega, pow_add]; norm_num
    omega
  have h64 : 64 ≤ H.card := by
    have h16 : 16 ≤ 2 ^ (3 * k + 1) :=
      (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let m : ℕ := H.card / 2
  have hm_thresh : 2 ^ (3 * k + 1) ≤ m := by omega
  have hM_lt : isotropicThreshold.{u} k H.card < (m : ℝ) / (2 : ℝ) ^ (3 * k) :=
    isotropicThreshold_lt_div_pow.{u} hk h64
  have hn_pos : 0 < (E.card : ℝ) := by exact_mod_cast (by omega : 0 < E.card)
  have hn_div4_le_m : (E.card : ℝ) / 4 ≤ (m : ℝ) := by
    have hreal : (E.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : E.card ≤ 4 * m)
    linarith
  obtain ⟨H₁, H₂, hH₁_sub, hH₂_sub, hdisj_H, hH₁_card, hH₂_card⟩ :=
    exists_disjoint_subsets_card H m m (by omega)
  have hpiece : ∀ (A : Finset (F × F)), A.card = m →
      ∃ A' ⊆ A, (m : ℝ) / (2 : ℝ) ^ k ≤ (A'.card : ℝ) ∧
        ∀ x ∈ A',
          ((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k + 2 * k))⁻¹ *
            (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
            ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
    intro A hA_card
    have hsdiff_card : m ≤ (E \ A).card := by
      have := Finset.card_sdiff_add_card_inter E A
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := E) (s₂ := A)); omega
    obtain ⟨EA, hEA_mem⟩ := Finset.powersetCard_nonempty.mpr hsdiff_card
    obtain ⟨hEA_sub, hEA_card⟩ := Finset.mem_powersetCard.mp hEA_mem
    have hEA_E : EA ⊆ E := hEA_sub.trans Finset.sdiff_subset
    obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
      exists_subset_disjoint_arbitrary.{u, v} k hk T hT hk_edges w EA A
        (Disjoint.mono_left hEA_sub disjoint_sdiff_self_left)
        (hEA_card.trans hA_card.symm) (hEA_card ▸ hm_thresh)
        (hchar_subset hEA_E hchar) (by rwa [hEA_card]) (hiso_subset hEA_E hisoE)
    rw [hA_card] at hA'_card; rw [hEA_card] at hA'_vec
    refine ⟨A', hA'_sub, hA'_card, fun x hx ↦ ?_⟩
    have hm_rpow := rpow_two_thirds_div_four_le hn_pos hn_div4_le_m k
    have hconst_eq :
        ((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k + 2 * k))⁻¹ =
          treeStepConst.{u} k / (2 : ℝ) ^ (2 * k) := by
      dsimp only [treeStepConst]; rw [pow_add, ← mul_assoc, mul_inv, div_eq_mul_inv]
    have hmono : ((pinnedTreeEdgeLengthVectors T w x EA).card : ℝ) ≤
        ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T w x hEA_E))
    exact hconst_eq ▸ (div_mul_le_of_rpow_le (treeStepConst_pos.{u} k).le hm_rpow
      (hA'_vec x hx)).trans hmono
  obtain ⟨H₁', hH₁'_sub, hH₁'_card, hH₁'_vec⟩ := hpiece H₁ hH₁_card
  obtain ⟨H₂', hH₂'_sub, hH₂'_card, hH₂'_vec⟩ := hpiece H₂ hH₂_card
  refine ⟨H₁' ∪ H₂', Finset.union_subset (hH₁'_sub.trans hH₁_sub) (hH₂'_sub.trans hH₂_sub),
    ?_, ?_⟩
  · have h4m : (H.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : H.card ≤ 4 * m)
    have hH_ge1 : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ H.card)
    have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
    have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (16 * murphyConst.{u}) ^ k := by
      calc (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (6 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 6) ^ k := by rw [pow_mul]
        _ ≤ (16 * murphyConst.{u}) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) k
    have hmul_le := mul_le_mul (inv_anti₀ (pow_pos (by norm_num) _) hpow_le)
      (rpow_two_thirds_pow_le_self hH_ge1 k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
    have hu : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ ((H₁' ∪ H₂').card : ℝ) := by
      have hcard_u : ((H₁' ∪ H₂').card : ℝ) = (H₁'.card : ℝ) + (H₂'.card : ℝ) := by
        rw [Finset.card_union_of_disjoint (hdisj_H.mono hH₁'_sub hH₂'_sub)]; push_cast; rfl
      rw [hcard_u, Nat.cast_add, add_div]
      exact add_le_add hH₁'_card hH₂'_card
    calc ((16 * murphyConst.{u}) ^ k)⁻¹ * (H.card : ℝ) ^ ((2 / 3 : ℝ) ^ k)
        ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * (H.card : ℝ) := hmul_le
      _ = (H.card : ℝ) / (2 * (2 : ℝ) ^ k) := by rw [pow_succ', div_eq_inv_mul]
      _ ≤ (4 * (m : ℝ)) / (2 * (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_right h4m (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
      _ = ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ k := by push_cast; ring
      _ ≤ ((H₁' ∪ H₂').card : ℝ) := hu
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact hH₁'_vec x hx₁
    · exact hH₂'_vec x hx₂

/-- Balanced two-set arbitrary-field pinned-tree realization theorem: for every $k \ge 1$, there
exists $c > 0$ depending only on $k$ (and universe `u`) such that for any finite tree $T$ with $k$
edges, vertex $w$, field $F$, and finite subsets $E, H \subseteq F \times F$ with
$2^{3 k + 3} \le |E| = |H|$, $(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le
(\mathrm{char}\, F)^{4 / 3})$, and every isotropic line meeting $E$ in at most
`isotropicThreshold k H.card` points, there exists $H' \subseteq H$ with
$(16 K)^{-k} |H|^{(2 / 3)^k} \le |H'|$ such that every $x \in H'$ determines at least
$c |E|^{2 k / 3}$ distinct pinned tree edge-length vectors with unpinned vertices in $E$. -/
theorem theorem_4_1_arbitrary_field.{u, v} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type v} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (w : V),
        ∀ {F : Type u} [Field F] [DecidableEq F] (E H : Finset (F × F)),
          E.card = H.card →
          2 ^ (3 * k + 3) ≤ E.card →
          (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
          (∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
            ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{u} k H.card) →
          ∃ H' ⊆ H,
            ((16 * murphyConst.{u}) ^ k)⁻¹ * (H.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (H'.card : ℝ) ∧
            ∀ x ∈ H', c * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
  have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
  have hc_pos : 0 < ((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k + 2 * k))⁻¹ :=
    inv_pos.mpr (mul_pos (pow_pos (by linarith) _) (pow_pos (by norm_num) _))
  exact ⟨((16 * (murphyConst.{u} + 1)) ^ k * (2 : ℝ) ^ (3 * k * k + 2 * k))⁻¹, hc_pos,
    fun T _ hT hk_edges w _ _ _ E H hEH hcard hchar hisoE ↦
      exists_arbitrary_subset_pinnedTreeEdgeLengthVectors.{u, v}
        T hT hk hk_edges w E H hEH hcard hchar hisoE⟩

/-- Arbitrary-field pinned-tree realization theorem: for every $k \ge 1$, there exist $N_0 \in
\mathbb{N}$ and constants $c_1, c_2 > 0$ depending only on $k$ (and universe `u`) such that for any
finite tree $T$ with $k$ edges, vertex $w$, field $F$, and finite planar point set
$E \subseteq F \times F$ with $N_0 \le |E|$, $(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le
(\mathrm{char}\, F)^{4 / 3})$, and every isotropic line meeting $E$ in at most
`isotropicThreshold k E.card` points, there exists $E' \subseteq E$ with
$c_1 |E|^{(2 / 3)^k} \le |E'|$ such that every $x \in E'$ determines at least $c_2 |E|^{2 k / 3}$
distinct pinned tree edge-length vectors with unpinned vertices in $E$. -/
theorem theorem_1_3_pinned_trees_arbitrary.{u, v} {k : ℕ} (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {V : Type v} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (w : V),
        ∀ {F : Type u} [Field F] [DecidableEq F] (E : Finset (F × F)),
          N₀ ≤ E.card →
          (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
          (∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
            ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ isotropicThreshold.{u} k E.card) →
          ∃ E' ⊆ E, c₁ * (E.card : ℝ) ^ ((2 / 3 : ℝ) ^ k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c₂ * (E.card : ℝ) ^ ((2 * k : ℝ) / 3) ≤
              ((pinnedTreeEdgeLengthVectors T w x E).card : ℝ) := by
  obtain ⟨c₂, hc₂_pos, h41⟩ := theorem_4_1_arbitrary_field.{u, v} hk
  have hK4 : 4 ≤ murphyConst.{u} := four_le_murphyConst.{u}
  have hc₁_pos : 0 < ((16 * murphyConst.{u}) ^ k)⁻¹ :=
    inv_pos.mpr (pow_pos (by linarith) _)
  exact ⟨2 ^ (3 * k + 3), ((16 * murphyConst.{u}) ^ k)⁻¹, c₂, hc₁_pos, hc₂_pos,
    fun T _ hT hk_edges w _ _ _ E hcard hchar hiso ↦
      h41 T hT hk_edges w E E rfl hcard hchar hiso⟩

end ArbitraryFieldPinnedTrees

end Papers.arxiv_2203_10423

end
