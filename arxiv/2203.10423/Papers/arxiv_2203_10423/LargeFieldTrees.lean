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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_10423.Defs
import PaperLib.Combinatorics.PlanarDistance.BisectorEnergy
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinned Planar Distance Sets and Pinned Trees for Large Point Sets over Finite Fields

This module proves the large-set pinned nonzero distance bound and the inductive pinned-tree
edge-length vector theorems over finite fields of odd characteristic and prime fields from
Pham–Senger–Tran (`arXiv:2203.10423v1`), completely under standard Lean axioms via the
Hanson–Lund–Roche-Newton planar bisector energy estimate and weighted Vinh point–line incidence
inequality.

## Main declarations

- `Papers.«arxiv-2203.10423».lemma_2_3_large_size_finite_field`,
  `Papers.«arxiv-2203.10423».lemma_2_3_large_size`: for planar point sets $E, H \subseteq F^2$ over
  an odd-characteristic finite field $F$ (and unconditionally over $\mathbb{Z}/p\mathbb{Z}$) with
  $|E| \ge 4|F|$, $|H| \ge 8|F|$, and $|H||E|^2 \ge 64|F|^4$, at least $|H|/24$ points $x \in H$
  satisfy $|\Delta^*_x(E)| \ge |F|/24$.
- `Papers.«arxiv-2203.10423».exists_large_subset_pinnedTreeEdgeLengthVectors_finite_field`,
  `Papers.«arxiv-2203.10423».theorem_3_3_large_size_finite_field`: over any odd-characteristic
  finite field $F$, for any finite tree $T$ with $k \ge 1$ edges, any root $v$, and any
  $E, H \subseteq F^2$ with $|E| = |H| \ge 4 \cdot 2^{16k} |F|^{4/3}$, there exists $E' \subseteq E$
  of size $|E'| \ge |E|/2^{8k}$ such that every $x \in E'$ determines at least $(|F|/24)^k$
  distinct pinned tree edge-length vectors with unpinned vertices in $H$.
- `Papers.«arxiv-2203.10423».exists_large_subset_pinnedTreeEdgeLengthVectors_prime`,
  `Papers.«arxiv-2203.10423».theorem_3_2_large_size_prime`: specialization of the large-set pinned
  tree theorem to prime fields $\mathbb{Z}/p\mathbb{Z}$ (automatically deducing $p \neq 2$ from the
  cardinality lower bound).

## Source correspondence

- `arXiv:2203.10423v1` (`main.tex`):
  - Lemma 2.3 (`\label{bigsize}`, lines 178–222): `lemma_2_3_large_size_finite_field`,
    `lemma_2_3_large_size`.
  - Theorem 3.2 (`\label{techPP}`, lines 302–304):
    `exists_large_subset_pinnedTreeEdgeLengthVectors_prime`, `theorem_3_2_large_size_prime`.
  - Theorem 3.3 (`\label{techPPF_Q}`, lines 313–315):
    `exists_large_subset_pinnedTreeEdgeLengthVectors_finite_field`,
    `theorem_3_3_large_size_finite_field`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance FiniteFieldIncidence

/-! ### 1. Arithmetic and Exponent Helpers -/

section ArithmeticHelpers

private lemma one_le_rpow_four_thirds {q : ℝ} (hq : 1 ≤ q) : 1 ≤ q ^ (4 / 3 : ℝ) :=
  Real.one_le_rpow hq (by positivity)

private lemma self_le_rpow_four_thirds {q : ℝ} (hq : 1 ≤ q) : q ≤ q ^ (4 / 3 : ℝ) := by
  simpa [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (1 : ℝ) ≤ 4 / 3)

private lemma rpow_four_thirds_cube {q : ℝ} (hq : 0 ≤ q) : (q ^ (4 / 3 : ℝ)) ^ 3 = q ^ 4 := by
  rw [← Real.rpow_natCast (q ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul hq,
    show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

private lemma prime_ne_two_of_four_mul_le_card {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p × ZMod p)) (hE : 4 * (p : ℝ) ≤ (E.card : ℝ)) : p ≠ 2 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hcard_nat : 4 * p ≤ E.card := by exact_mod_cast hE
  have huniv : E.card ≤ p * p := by
    refine (Finset.card_le_univ E).trans_eq ?_
    rw [Fintype.card_prod, ZMod.card]
  have hle : 4 * p ≤ p * p := hcard_nat.trans huniv
  rintro rfl
  omega

private lemma ringChar_zmod_ne_two_of_four_mul_le_card {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p × ZMod p)) (hE : 4 * (p : ℝ) ≤ (E.card : ℝ)) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact prime_ne_two_of_four_mul_le_card E hE

end ArithmeticHelpers

/-! ### 2. Pinned Nonzero Distances for Large Point Sets -/

section LargeSizePinnedDistances

/-- Second-moment upper bound relating squared nonzero circle-fiber multiplicities between $H$
and $E$ to `isoscelesTriples H E` plus the diagonal contribution $|H| \cdot |E|$. -/
private lemma sum_pinnedNonzeroDistSet_card_filter_sq_le_isoscelesTriples
    {F : Type*} [Field F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (E H : Finset (F × F)) :
    (∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
        (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2) ≤
      isoscelesTriples H E + H.card * E.card := by
  have hsum :
      (∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2) =
        ((H ×ˢ (E ×ˢ E)).filter fun t ↦
          planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
            planarNormSq (t.1 - t.2.1) ≠ 0).card := by
    simp_rw [sum_pinnedNonzeroDistSet_card_filter_sq_eq]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum]
  let S := (H ×ˢ (E ×ˢ E)).filter fun t ↦
    planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
      planarNormSq (t.1 - t.2.1) ≠ 0
  have hsplit : S.card =
      (S.filter fun t ↦ t.2.1 ≠ t.2.2).card + (S.filter fun t ↦ ¬ t.2.1 ≠ t.2.2).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hsplit]
  refine Nat.add_le_add ?_ ?_
  · rw [isoscelesTriples_def]
    refine Finset.card_le_card fun t ht ↦ ?_
    rcases Finset.mem_filter.mp ht with ⟨htS, hne_yz⟩
    rcases Finset.mem_filter.mp htS with ⟨hmem, heq_dist, hnz⟩
    refine Finset.mem_filter.mpr ⟨hmem, heq_dist, ?_⟩
    rw [planarNormSq_sub_comm]
    exact planarNormSq_sub_ne_zero_of_common_circle hF hnz hne_yz rfl heq_dist.symm
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) ?_ ?_
    · intro t ht
      rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp ht)).1).1 with ⟨hx, hyz⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx, (Finset.mem_product.mp hyz).1⟩)
    · intro t₁ ht₁ t₂ ht₂ heq
      have h₁ : t₁.2.1 = t₁.2.2 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h₂ : t₂.2.1 = t₂.2.2 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      injection heq with hx hy
      exact Prod.ext hx (Prod.ext hy (h₁.symm.trans (hy.trans h₂)))

/-- Over any finite field $F$ of characteristic different from $2$, if $E, H \subseteq F \times F$
satisfy $|E| \ge 4|F|$, $|H| \ge 8|F|$, and $|H||E|^2 \ge 64|F|^4$, then there exists a subset
$H' \subseteq H$ with $|H'| \ge |H|/24$ such that every $x \in H'$ determines at least $|F|/24$
pinned nonzero distances to $E$. -/
theorem lemma_2_3_large_size_finite_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (E H : Finset (F × F))
    (hE : 4 * (Fintype.card F : ℝ) ≤ (E.card : ℝ))
    (hH : 8 * (Fintype.card F : ℝ) ≤ (H.card : ℝ))
    (hHE : 64 * (Fintype.card F : ℝ) ^ 4 ≤ (H.card : ℝ) * (E.card : ℝ) ^ 2) :
    ∃ H' ⊆ H, (H.card : ℝ) / 24 ≤ (H'.card : ℝ) ∧
      ∀ x ∈ H', (Fintype.card F : ℝ) / 24 ≤ ((pinnedNonzeroDistSet x E).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set a : ℝ := (E.card : ℝ)
  set b : ℝ := (H.card : ℝ)
  have hq_one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq_pos : 0 < q := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hiso_le : (isoscelesTriples H E : ℝ) ≤ 3 / 2 * (b * a ^ 2 / q) := by
    have hbis := isoscelesTriples_le_of_bisectorEnergy hF H E
    set rad : ℝ := a ^ 4 / q ^ 2 + 5 * q * a ^ 2
    have hrad_nonneg : 0 ≤ rad := by positivity
    have hrad_sq :
        (Real.sqrt q * Real.sqrt b * Real.sqrt rad) ^ 2 ≤ (b * a ^ 2 / (2 * q)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le, Real.sq_sqrt hb_pos.le,
        Real.sq_sqrt hrad_nonneg]
      have hnum : q * b * (q ^ 2 * rad) ≤ b ^ 2 * a ^ 4 / 4 := by
        have hq2_rad : q * b * (q ^ 2 * rad) = q * b * a ^ 4 + 5 * b * q ^ 4 * a ^ 2 := by
          dsimp only [rad]; field_simp [hq_pos.ne']
        rw [hq2_rad]
        have hterm1 : q * b * a ^ 4 ≤ b ^ 2 * a ^ 4 / 8 := by
          have ha4 : 0 ≤ b * a ^ 4 := by positivity
          nlinarith
        have hterm2 : 5 * b * q ^ 4 * a ^ 2 ≤ 5 / 64 * (b ^ 2 * a ^ 4) := by
          have hba2 : 0 ≤ b * a ^ 2 := by positivity
          nlinarith
        linarith [show (0 : ℝ) ≤ b ^ 2 * a ^ 4 by positivity]
      have hdiv : q * b * rad = q * b * (q ^ 2 * rad) / q ^ 2 := by field_simp [hq_pos.ne']
      have hrhs : (b * a ^ 2 / (2 * q)) ^ 2 = b ^ 2 * a ^ 4 / 4 / q ^ 2 := by ring
      rw [hdiv, hrhs]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg q)
    have herr : Real.sqrt q * Real.sqrt b * Real.sqrt rad ≤ b * a ^ 2 / (2 * q) :=
      le_of_sq_le_sq hrad_sq (by positivity)
    linarith [show b * a ^ 2 / q + b * a ^ 2 / (2 * q) = 3 / 2 * (b * a ^ 2 / q) by ring]
  let I : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2
  have hI_le : (I : ℝ) ≤ 2 * (b * a ^ 2 / q) := by
    have hnat_I := sum_pinnedNonzeroDistSet_card_filter_sq_le_isoscelesTriples hF E H
    have hnat : (I : ℝ) ≤ (isoscelesTriples H E : ℝ) + b * a := by
      dsimp only [I, a, b]; exact_mod_cast hnat_I
    have hdiag : b * a ≤ 1 / 4 * (b * a ^ 2 / q) := by
      rw [show 1 / 4 * (b * a ^ 2 / q) = b * a * a / (4 * q) by ring, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hb_pos.le ha_pos.le]
    linarith
  let S : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card
  have hS_ge : b * a / 2 ≤ (S : ℝ) := by
    have hinner : ∀ x ∈ H, a / 2 ≤
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      intro x _
      rw [sum_pinnedNonzeroDistSet_card_filter_eq]
      have hpart_nat := card_filter_planarNormSq_ne_zero_add_eq_zero x E
      have hpart : ((E.filter fun y ↦ planarNormSq (x - y) ≠ 0).card : ℝ) +
          ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) = a := by
        dsimp only [a]; exact_mod_cast hpart_nat
      have hzero_nat : (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤ 2 * Fintype.card F :=
        (card_zero_dist_le_two_mul_card_sub_one hF E x).trans (Nat.sub_le _ _)
      have hzero : ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤ 2 * q := by
        dsimp only [q]; exact_mod_cast hzero_nat
      linarith
    have hsum := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcast : (S : ℝ) = ∑ x ∈ H,
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      dsimp only [S]; push_cast; rfl
    dsimp only [b]
    linarith
  let D : ℕ := ∑ x ∈ H, (pinnedNonzeroDistSet x E).card
  have hCS : (S : ℝ) ^ 2 ≤ (D : ℝ) * (I : ℝ) := by
    let sigSet := H.sigma fun x ↦ pinnedNonzeroDistSet x E
    let g : (Σ _ : F × F, F) → ℝ := fun p ↦
      ((E.filter fun y ↦ planarNormSq (p.1 - y) = p.2).card : ℝ)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq sigSet (fun _ ↦ (1 : ℝ)) g
    have h1 : ∑ p ∈ sigSet, (1 : ℝ) * g p = (S : ℝ) := by
      simp only [one_mul, sigSet, g, Finset.sum_sigma, S]; push_cast; rfl
    have h2 : ∑ _p ∈ sigSet, (1 : ℝ) ^ 2 = (D : ℝ) := by
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sigSet, Finset.card_sigma, D]
    have h3 : ∑ p ∈ sigSet, g p ^ 2 = (I : ℝ) := by
      simp only [sigSet, g, Finset.sum_sigma, I]; push_cast; rfl
    rwa [h1, h2, h3] at hcs
  have hD_ge : b * q / 8 ≤ (D : ℝ) := by
    have hsq : (b * a / 2) ^ 2 ≤ (D : ℝ) * (2 * (b * a ^ 2 / q)) := by
      calc
        (b * a / 2) ^ 2 ≤ (S : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hS_ge 2
        _ ≤ (D : ℝ) * (I : ℝ) := hCS
        _ ≤ (D : ℝ) * (2 * (b * a ^ 2 / q)) :=
          mul_le_mul_of_nonneg_left hI_le (Nat.cast_nonneg _)
    have hmul : q * (b * a / 2) ^ 2 ≤ 2 * (D : ℝ) * (b * a ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hsq hq_pos.le
      calc
        q * (b * a / 2) ^ 2 ≤ q * ((D : ℝ) * (2 * (b * a ^ 2 / q))) := h
        _ = 2 * (D : ℝ) * (b * a ^ 2) := by field_simp [hq_pos.ne']
    have hba2_pos : 0 < b * a ^ 2 := by positivity
    nlinarith
  let H' := H.filter fun x ↦ q / 24 ≤ ((pinnedNonzeroDistSet x E).card : ℝ)
  refine ⟨H', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  by_contra hlt
  push Not at hlt
  let H₂ := H.filter fun x ↦ ¬ (q / 24 ≤ ((pinnedNonzeroDistSet x E).card : ℝ))
  have hD_split : (D : ℝ) =
      (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) +
        ∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ) := by
    have h := (Finset.sum_filter_add_sum_filter_not H
      (fun x ↦ q / 24 ≤ ((pinnedNonzeroDistSet x E).card : ℝ))
      (fun x ↦ ((pinnedNonzeroDistSet x E).card : ℝ))).symm
    have hcast : (D : ℝ) = ∑ x ∈ H, ((pinnedNonzeroDistSet x E).card : ℝ) := by
      dsimp only [D]; push_cast; rfl
    exact hcast.trans h
  have hsum1 : (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) < b / 24 * q := by
    have hle : (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ (H'.card : ℝ) * q := by
      calc
        (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ ∑ _x ∈ H', q :=
          Finset.sum_le_sum fun x _ ↦ by
            dsimp only [q]
            exact_mod_cast (card_pinnedNonzeroDistSet_lt_card_field x E).le
        _ = (H'.card : ℝ) * q := by simp
    nlinarith
  have hsum2 : (∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ b * (q / 24) := by
    have hH₂_le : (H₂.card : ℝ) ≤ b := by
      dsimp only [b]; exact_mod_cast Finset.card_filter_le _ _
    calc
      (∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ ∑ _x ∈ H₂, q / 24 :=
        Finset.sum_le_sum fun x hx ↦ le_of_not_ge (Finset.mem_filter.mp hx).2
      _ = (H₂.card : ℝ) * (q / 24) := by simp
      _ ≤ b * (q / 24) := mul_le_mul_of_nonneg_right hH₂_le (by positivity)
  linarith

/-- Prime-field specialization: for $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| \ge 4p$,
$|H| \ge 8p$, and $|H||E|^2 \ge 64p^4$, at least $|H|/24$ points $x \in H$ satisfy
$|\Delta^*_x(E)| \ge p/24$. The cardinality bound $|E| \ge 4p$ automatically forces $p \neq 2$. -/
theorem lemma_2_3_large_size {p : ℕ} [Fact p.Prime] (E H : Finset (ZMod p × ZMod p))
    (hE : 4 * (p : ℝ) ≤ (E.card : ℝ))
    (hH : 8 * (p : ℝ) ≤ (H.card : ℝ))
    (hHE : 64 * (p : ℝ) ^ 4 ≤ (H.card : ℝ) * (E.card : ℝ) ^ 2) :
    ∃ H' ⊆ H, (H.card : ℝ) / 24 ≤ (H'.card : ℝ) ∧
      ∀ x ∈ H', (p : ℝ) / 24 ≤ ((pinnedNonzeroDistSet x E).card : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two_of_four_mul_le_card E hE
  simpa [ZMod.card p] using lemma_2_3_large_size_finite_field hchar E H
    (by simpa [ZMod.card p] using hE)
    (by simpa [ZMod.card p] using hH)
    (by simpa [ZMod.card p] using hHE)

end LargeSizePinnedDistances

/-! ### 3. Inductive Pinned-Tree Realization Bounds for Large Point Sets -/

section LargeSizePinnedTrees

/-- In a finite tree with at least one edge, every vertex has positive degree. -/
private lemma one_le_degree_of_isTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 1 ≤ T.edgeFinset.card) (v : V) :
    1 ≤ T.degree v := by
  classical
  have hcardV : 2 ≤ Fintype.card V := by have := hT.card_edgeFinset; omega
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨p, _⟩ := hT.connected.exists_isPath v w
  have hadj : T.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hw.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.snd, (SimpleGraph.mem_neighborFinset T v p.snd).mpr hadj⟩

/-- Inductive disjoint-set pinned-tree theorem over an odd-characteristic finite field $F$: when
$E$ and $H$ are disjoint of equal cardinality at least $2^{16k} |F|^{4/3}$, at least $|E|/2^{7k}$
points of $E$ each determine at least $(|F|/24)^k$ distinct pinned tree edge-length vectors with
unpinned vertices in $H$. -/
private theorem exists_subset_disjoint_pinnedTreeEdgeLengthVectors.{u, v}
    {F : Type v} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      T.IsTree → T.edgeFinset.card = k → ∀ (v : V) (E H : Finset (F × F)),
        Disjoint E H → E.card = H.card →
        (2 : ℝ) ^ (16 * k) * (Fintype.card F : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) →
        ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E', ((Fintype.card F : ℝ) / 24) ^ k ≤
            ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro V _ _ T _ hT hk_edges v E H hdisj hEH hcard
    set q : ℝ := (Fintype.card F : ℝ)
    set q43 : ℝ := q ^ (4 / 3 : ℝ)
    have hq_one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
    have hq_pos : 0 < q := by linarith
    have hq43_one : 1 ≤ q43 := one_le_rpow_four_thirds hq_one
    have hq_le_q43 : q ≤ q43 := self_le_rpow_four_thirds hq_one
    have hq43_cube : q43 ^ 3 = q ^ 4 := rpow_four_thirds_cube hq_pos.le
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- Base case `k = 1`
      have hpow16 : (65536 : ℝ) ≤ (2 : ℝ) ^ (16 * 1) := by norm_num
      have hE_ge : 65536 * q43 ≤ (E.card : ℝ) := by nlinarith
      have hH_eq : (H.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEH.symm
      have hH_4q : 4 * q ≤ (H.card : ℝ) := by linarith
      have hE_8q : 8 * q ≤ (E.card : ℝ) := by linarith
      have hEH_64 : 64 * q ^ 4 ≤ (E.card : ℝ) * (H.card : ℝ) ^ 2 := by
        have hc : (65536 * q43) ^ 3 ≤ (E.card : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hE_ge 3
        have hc_exp : (65536 * q43) ^ 3 = 65536 ^ 3 * q43 ^ 3 := by ring
        calc
          64 * q ^ 4 = 64 * q43 ^ 3 := by rw [hq43_cube]
          _ ≤ 65536 ^ 3 * q43 ^ 3 := by
              nlinarith [pow_nonneg (by positivity : 0 ≤ q43) 3]
          _ ≤ (E.card : ℝ) ^ 3 := by linarith
          _ = (E.card : ℝ) * (H.card : ℝ) ^ 2 := by rw [hH_eq]; ring
      obtain ⟨E', hE'_sub, hE'_card, hE'_dist⟩ :=
        lemma_2_3_large_size_finite_field hF H E hH_4q hE_8q hEH_64
      refine ⟨E', hE'_sub, ?_, ?_⟩
      · have h24 : (E.card : ℝ) / (2 : ℝ) ^ (7 * 1) ≤ (E.card : ℝ) / 24 := by
          have : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
          linarith
        exact h24.trans hE'_card
      · intro x hx
        rw [pow_one]
        refine (hE'_dist x hx).trans ?_
        exact_mod_cast card_pinnedNonzeroDistSet_le_card_pinnedTreeEdgeLengthVectors
          hT hk_edges v x H
    · -- Inductive step `2 ≤ k`
      have hdeg_pos : 1 ≤ T.degree v :=
        one_le_degree_of_isTree hT (by omega) v
      rcases eq_or_lt_of_le hdeg_pos with hv1 | hv2
      · -- Case 1: `T.degree v = 1`
        have hv : T.degree v = 1 := hv1.symm
        have hncard : (T.neighborFinset v).card = 1 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        obtain ⟨u, hu_singleton⟩ := Finset.card_eq_one.mp hncard
        have hvu : T.Adj v u := (SimpleGraph.mem_neighborFinset T v u).mp
          (hu_singleton ▸ Finset.mem_singleton_self u)
        let u₁ : {w : V | w ≠ v} := ⟨u, hvu.ne'⟩
        have hT₁ : (T.induce {w : V | w ≠ v}).IsTree :=
          isTree_induce_compl_of_degree_eq_one hT hv
        have hk₁ : (T.induce {w : V | w ≠ v}).edgeFinset.card = k - 1 := by
          have h := card_edgeFinset_induce_compl_of_degree_eq_one hT hv
          omega
        let m : ℕ := H.card / 2
        obtain ⟨H₁, H₂, hH₁_sub, hH₂_sub, hdisj_H, hH₁_card, hH₂_card⟩ :=
          exists_disjoint_subsets_card H m m (by omega)
        have h2m : (E.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
          have : E.card ≤ 2 * m + 1 := by omega
          exact_mod_cast this
        have hpow_split : (2 : ℝ) ^ (16 * k) = 65536 * (2 : ℝ) ^ (16 * (k - 1)) := by
          rw [show 16 * k = 16 + 16 * (k - 1) by omega, pow_add]
          norm_num
        have hbase_one : 1 ≤ (2 : ℝ) ^ (16 * (k - 1)) * q43 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq43_one
        have hm_thresh : (2 : ℝ) ^ (16 * (k - 1)) * q43 ≤ (m : ℝ) := by
          rw [hpow_split] at hcard
          linarith
        obtain ⟨H₂', hH₂'_sub, hH₂'_card, hH₂'_vec⟩ :=
          ih (k - 1) (by omega) (by omega) (T.induce {w : V | w ≠ v}) hT₁ hk₁ u₁ H₂ H₁
            hdisj_H.symm (hH₂_card.trans hH₁_card.symm) (by rwa [hH₂_card])
        rw [hH₂_card] at hH₂'_card
        have hm_big : 16 * (2 : ℝ) ^ (7 * (k - 1)) * q43 ≤ (m : ℝ) := by
          have h9 : (2 : ℝ) ^ (7 * (k - 1)) ≤ (2 : ℝ) ^ (16 * (k - 1)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h7_one : 1 ≤ (2 : ℝ) ^ (7 * (k - 1)) * q43 :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq43_one
          rw [hpow_split] at hcard
          nlinarith
        have hr_big : 8 * q43 ≤ (H₂'.card : ℝ) := by
          have hdiv : 16 * q43 ≤ (m : ℝ) / (2 : ℝ) ^ (7 * (k - 1)) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
        have hr_pos : 1 ≤ H₂'.card := by
          have : (8 : ℝ) ≤ (H₂'.card : ℝ) := by linarith
          exact_mod_cast (by linarith : (1 : ℝ) ≤ (H₂'.card : ℝ))
        have hr_le_m : H₂'.card ≤ m := (Finset.card_le_card hH₂'_sub).trans_eq hH₂_card
        let s : ℕ := E.card / H₂'.card
        have hs_ge_two : 2 ≤ s :=
          (Nat.le_div_iff_mul_le hr_pos).mpr (by omega)
        obtain ⟨G, hG_sub, hG_card, hG_disj⟩ :=
          exists_disjoint_family_card E s H₂'.card (Nat.div_mul_le_self _ _)
        have hH₂'_4q : 4 * q ≤ (H₂'.card : ℝ) := by linarith
        have hH₂'_8q : 8 * q ≤ (H₂'.card : ℝ) := by linarith
        have hH₂'_64 : 64 * q ^ 4 ≤ (H₂'.card : ℝ) * (H₂'.card : ℝ) ^ 2 := by
          have hc : (8 * q43) ^ 3 ≤ (H₂'.card : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hr_big 3
          have hc_exp : (8 * q43) ^ 3 = 512 * q43 ^ 3 := by ring
          calc
            64 * q ^ 4 = 64 * q43 ^ 3 := by rw [hq43_cube]
            _ ≤ 512 * q43 ^ 3 := by nlinarith [pow_nonneg (by positivity : 0 ≤ q43) 3]
            _ ≤ (H₂'.card : ℝ) ^ 3 := by linarith
            _ = (H₂'.card : ℝ) * (H₂'.card : ℝ) ^ 2 := by ring
        have hexG' : ∀ j : Fin s, ∃ G' ⊆ G j,
            (H₂'.card : ℝ) / 24 ≤ (G'.card : ℝ) ∧
              ∀ x ∈ G', q / 24 ≤ ((pinnedNonzeroDistSet x H₂').card : ℝ) := by
          intro j
          have hGj_8q : 8 * q ≤ ((G j).card : ℝ) := by rw [hG_card j]; exact hH₂'_8q
          have hGj_64 : 64 * q ^ 4 ≤ ((G j).card : ℝ) * (H₂'.card : ℝ) ^ 2 := by
            rw [hG_card j]; exact hH₂'_64
          obtain ⟨G', hsub, hcard', hdist'⟩ :=
            lemma_2_3_large_size_finite_field hF H₂' (G j) hH₂'_4q hGj_8q hGj_64
          rw [hG_card j] at hcard'
          exact ⟨G', hsub, hcard', hdist'⟩
        let G' : Fin s → Finset (F × F) := fun j ↦ (hexG' j).choose
        have hG'_sub : ∀ j, G' j ⊆ G j := fun j ↦ (hexG' j).choose_spec.1
        have hG'_card : ∀ j, (H₂'.card : ℝ) / 24 ≤ ((G' j).card : ℝ) :=
          fun j ↦ (hexG' j).choose_spec.2.1
        have hG'_dist : ∀ j, ∀ x ∈ G' j, q / 24 ≤ ((pinnedNonzeroDistSet x H₂').card : ℝ) :=
          fun j ↦ (hexG' j).choose_spec.2.2
        let E' : Finset (F × F) := Finset.univ.biUnion G'
        have hE'_sub : E' ⊆ E :=
          Finset.biUnion_subset.mpr fun j _ ↦ (hG'_sub j).trans (hG_sub j)
        refine ⟨E', hE'_sub, ?_, ?_⟩
        · have hdisj_G' : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint G' :=
            fun i _ j _ hij ↦ (hG_disj hij).mono (hG'_sub i) (hG'_sub j)
          have hcard_biUnion : (E'.card : ℝ) = ∑ j : Fin s, ((G' j).card : ℝ) := by
            rw [Finset.card_biUnion hdisj_G']; push_cast; rfl
          have hsum_ge : (s : ℝ) * ((H₂'.card : ℝ) / 24) ≤ (E'.card : ℝ) := by
            rw [hcard_biUnion]
            simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s)))
              fun j _ ↦ hG'_card j
          have hsr_nat : 2 * E.card ≤ 3 * (s * H₂'.card) := by
            have hdiv_mod := Nat.div_add_mod E.card H₂'.card
            have hmod_lt := Nat.mod_lt E.card hr_pos
            have hlt : E.card < (s + 1) * H₂'.card := by
              change E.card < (E.card / H₂'.card + 1) * H₂'.card
              nlinarith
            have hs3 : 2 * (s + 1) ≤ 3 * s := by omega
            nlinarith
          have hsr_real : 2 * (E.card : ℝ) ≤ 3 * ((s : ℝ) * (H₂'.card : ℝ)) := by
            exact_mod_cast hsr_nat
          have h36 : (E.card : ℝ) / 36 ≤ (E'.card : ℝ) := by linarith
          have hpow7 : (36 : ℝ) ≤ (2 : ℝ) ^ (7 * k) := by
            have : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ (7 * k) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; linarith
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow7).trans h36
        · intro x hx
          obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
          have hxE : x ∈ E := hE'_sub hx
          have hx_not_H₁ : x ∉ H₁ :=
            fun hx₁ ↦ Finset.disjoint_left.mp hdisj hxE (hH₁_sub hx₁)
          let m_vec : ℕ := ⌈(q / 24) ^ (k - 1)⌉₊
          have hm_vec : ∀ y ∈ H₂',
              m_vec ≤ (pinnedTreeEdgeLengthVectors
                (T.induce {w : V | w ≠ v}) u₁ y H₁).card :=
            fun y hy ↦ Nat.ceil_le.mpr (hH₂'_vec y hy)
          have hglue_nat :
              (pinnedNonzeroDistSet x H₂').card * m_vec ≤
                (pinnedTreeEdgeLengthVectors T v x H).card :=
            (card_pinnedTreeEdgeLengthVectors_ge_of_degree_eq_one hvu hH₂'_sub
              hx_not_H₁ hm_vec).trans
              (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T v x
                (Finset.union_subset hH₁_sub hH₂_sub)))
          have hglue_real :
              ((pinnedNonzeroDistSet x H₂').card : ℝ) * (m_vec : ℝ) ≤
                ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
            exact_mod_cast hglue_nat
          have hprod :
              (q / 24) ^ k ≤ ((pinnedNonzeroDistSet x H₂').card : ℝ) * (m_vec : ℝ) := by
            rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
            exact mul_le_mul (hG'_dist j x hxj) (Nat.le_ceil _)
              (by positivity) (Nat.cast_nonneg _)
          exact hprod.trans hglue_real
      · -- Case 2: `2 ≤ T.degree v`
        obtain ⟨S₁, S₂, hv₁, hv₂, huniv, hinter, hT₁, hT₂, hk₁_pos, hk₂_pos, hk_sum, -⟩ :=
          exists_tree_partition_of_two_le_degree hT hv2
        set k₁ := (T.induce (S₁ : Set V)).edgeFinset.card
        set k₂ := (T.induce (S₂ : Set V)).edgeFinset.card
        have hk_sum' : k₁ + k₂ = k := hk_sum.trans hk_edges
        have hn_ge_two : 2 ≤ E.card := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (16 * k) * q43 := by
            have h16 : (2 : ℝ) ≤ (2 : ℝ) ^ (16 * k) := by
              have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 16 * k)
              linarith
            nlinarith
          exact_mod_cast this.trans hcard
        have hhalf : ∀ (A : Finset (F × F)), A ⊆ E → E.card / 2 ≤ A.card →
            A.card ≤ E.card - E.card / 2 →
            ∃ A'' ⊆ A, (A.card : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (A''.card : ℝ) ∧
              ∀ x ∈ A'', (q / 24) ^ k ≤
                ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
          intro A hA_sub hA_lo hA_hi
          have hA_le_H : A.card ≤ H.card := by omega
          obtain ⟨H₁, hH₁_mem⟩ := Finset.powersetCard_nonempty.mpr hA_le_H
          obtain ⟨hH₁_sub, hH₁_card⟩ := Finset.mem_powersetCard.mp hH₁_mem
          let H₂ := H \ H₁
          have hH₂_sub : H₂ ⊆ H := Finset.sdiff_subset
          have hdisj_H₁₂ : Disjoint H₁ H₂ := disjoint_sdiff_self_right
          have hH₂_card_ge : E.card / 2 ≤ H₂.card := by
            rw [Finset.card_sdiff_of_subset hH₁_sub, hH₁_card]
            omega
          have h2A : (E.card : ℝ) ≤ 2 * (A.card : ℝ) + 1 := by
            have : E.card ≤ 2 * A.card + 1 := by omega
            exact_mod_cast this
          have hA_thresh : (2 : ℝ) ^ (16 * k₁) * q43 ≤ (A.card : ℝ) := by
            have hpow : 65536 * (2 : ℝ) ^ (16 * k₁) ≤ (2 : ℝ) ^ (16 * k) := by
              rw [show (65536 : ℝ) = (2 : ℝ) ^ 16 by norm_num, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : 1 ≤ (2 : ℝ) ^ (16 * k₁) * q43 :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq43_one
            nlinarith
          obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
            ih k₁ (by omega) hk₁_pos (T.induce (S₁ : Set V)) hT₁ rfl ⟨v, hv₁⟩ A H₁
              (hdisj.mono hA_sub hH₁_sub) hH₁_card.symm hA_thresh
          let r : ℕ := min A'.card H₂.card
          have hr_ge : (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) ≤ (r : ℝ) := by
            rw [Nat.cast_min]
            refine le_min hA'_card ?_
            have hA_le_2H₂ : (A.card : ℝ) ≤ 2 * (H₂.card : ℝ) := by
              have : A.card ≤ 2 * H₂.card := by omega
              exact_mod_cast this
            have hpow7 : (2 : ℝ) ≤ (2 : ℝ) ^ (7 * k₁) := by
              have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 7 * k₁)
              linarith
            calc
              (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) ≤ (A.card : ℝ) / 2 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hpow7
              _ ≤ (H₂.card : ℝ) := by linarith
          have hr_thresh : (2 : ℝ) ^ (16 * k₂) * q43 ≤ (r : ℝ) := by
            have hpow : 512 * (2 : ℝ) ^ (7 * k₁) * (2 : ℝ) ^ (16 * k₂) ≤ (2 : ℝ) ^ (16 * k) := by
              rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, ← pow_add, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have h1 : 1 ≤ (2 : ℝ) ^ (7 * k₁) * ((2 : ℝ) ^ (16 * k₂) * q43) :=
              one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
                (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq43_one)
            have hdiv : (2 : ℝ) ^ (16 * k₂) * q43 ≤ (A.card : ℝ) / (2 : ℝ) ^ (7 * k₁) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            exact hdiv.trans hr_ge
          obtain ⟨A_star, hA_star_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.min_le_left _ _)
          obtain ⟨hA_star_sub, hA_star_card⟩ := Finset.mem_powersetCard.mp hA_star_mem
          obtain ⟨H₂', hH₂'_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.min_le_right _ _)
          obtain ⟨hH₂'_sub, hH₂'_card⟩ := Finset.mem_powersetCard.mp hH₂'_mem
          obtain ⟨A'', hA''_sub, hA''_card, hA''_vec⟩ :=
            ih k₂ (by omega) hk₂_pos (T.induce (S₂ : Set V)) hT₂ rfl ⟨v, hv₂⟩ A_star H₂'
              (hdisj.mono (hA_star_sub.trans (hA'_sub.trans hA_sub)) (hH₂'_sub.trans hH₂_sub))
              (hA_star_card.trans hH₂'_card.symm) (by rwa [hA_star_card])
          refine ⟨A'', hA''_sub.trans (hA_star_sub.trans hA'_sub), ?_, ?_⟩
          · rw [hA_star_card] at hA''_card
            calc
              (A.card : ℝ) / (2 : ℝ) ^ (7 * k)
                = ((A.card : ℝ) / (2 : ℝ) ^ (7 * k₁)) / (2 : ℝ) ^ (7 * k₂) := by
                  rw [div_div, ← pow_add, show 7 * k₁ + 7 * k₂ = 7 * k by omega]
              _ ≤ (r : ℝ) / (2 : ℝ) ^ (7 * k₂) :=
                  div_le_div_of_nonneg_right hr_ge (by positivity)
              _ ≤ (A''.card : ℝ) := hA''_card
          · intro x hx
            have hx₁ : x ∈ A' := hA_star_sub (hA''_sub hx)
            have hpart_nat :
                (pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card *
                  (pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V)) ⟨v, hv₂⟩ x H₂').card ≤
                  (pinnedTreeEdgeLengthVectors T v x H).card :=
              (card_pinnedTreeEdgeLengthVectors_ge_of_partition hv₁ hv₂ huniv hinter
                (hdisj_H₁₂.mono_right hH₂'_sub) x).trans
                (Finset.card_le_card (pinnedTreeEdgeLengthVectors_mono T v x
                  (Finset.union_subset hH₁_sub (hH₂'_sub.trans hH₂_sub))))
            have hpart_real :
                ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card : ℝ) *
                  ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V)) ⟨v, hv₂⟩ x H₂').card : ℝ) ≤
                  ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
              exact_mod_cast hpart_nat
            calc
              (q / 24) ^ k = (q / 24) ^ k₁ * (q / 24) ^ k₂ := by rw [← hk_sum', pow_add]
              _ ≤ ((pinnedTreeEdgeLengthVectors (T.induce (S₁ : Set V)) ⟨v, hv₁⟩ x H₁).card : ℝ) *
                    ((pinnedTreeEdgeLengthVectors (T.induce (S₂ : Set V))
                      ⟨v, hv₂⟩ x H₂').card : ℝ) :=
                  mul_le_mul (hA'_vec x hx₁) (hA''_vec x hx) (by positivity) (Nat.cast_nonneg _)
              _ ≤ ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := hpart_real
        obtain ⟨E₁, hE₁_mem⟩ := Finset.powersetCard_nonempty.mpr (Nat.div_le_self E.card 2)
        obtain ⟨hE₁_sub, hE₁_card⟩ := Finset.mem_powersetCard.mp hE₁_mem
        let E₂ := E \ E₁
        have hE₂_sub : E₂ ⊆ E := Finset.sdiff_subset
        have hE₂_card : E₂.card = E.card - E.card / 2 := by
          rw [Finset.card_sdiff_of_subset hE₁_sub, hE₁_card]
        obtain ⟨E₁'', hE₁''_sub, hE₁''_card, hE₁''_vec⟩ :=
          hhalf E₁ hE₁_sub (by omega) (by omega)
        obtain ⟨E₂'', hE₂''_sub, hE₂''_card, hE₂''_vec⟩ :=
          hhalf E₂ hE₂_sub (by omega) (by omega)
        refine ⟨E₁'' ∪ E₂'', Finset.union_subset (hE₁''_sub.trans hE₁_sub)
          (hE₂''_sub.trans hE₂_sub), ?_, ?_⟩
        · have hdisj'' : Disjoint E₁'' E₂'' :=
            disjoint_sdiff_self_right.mono hE₁''_sub hE₂''_sub
          have hcard_union : ((E₁'' ∪ E₂'').card : ℝ) = (E₁''.card : ℝ) + (E₂''.card : ℝ) := by
            rw [Finset.card_union_of_disjoint hdisj'']; push_cast; rfl
          have hsum_E : (E₁.card : ℝ) + (E₂.card : ℝ) = (E.card : ℝ) := by
            have : E₁.card + E₂.card = E.card := by omega
            exact_mod_cast this
          rw [hcard_union]
          calc
            (E.card : ℝ) / (2 : ℝ) ^ (7 * k)
              = (E₁.card : ℝ) / (2 : ℝ) ^ (7 * k) + (E₂.card : ℝ) / (2 : ℝ) ^ (7 * k) := by
                rw [← add_div, hsum_E]
            _ ≤ (E₁''.card : ℝ) + (E₂''.card : ℝ) := add_le_add hE₁''_card hE₂''_card
        · intro x hx
          rcases Finset.mem_union.mp hx with hx₁ | hx₂
          · exact hE₁''_vec x hx₁
          · exact hE₂''_vec x hx₂

/-- Explicit-constant large-set pinned-tree theorem over any odd-characteristic finite field $F$:
for any tree $T$ with $k \ge 1$ edges, root $v$, and $E, H \subseteq F \times F$ with
$|E| = |H| \ge 4 \cdot 2^{16k} |F|^{4/3}$, at least $|E|/2^{8k}$ points $x \in E$ each determine
at least $(1/24)^k |F|^k$ distinct pinned tree edge-length vectors with unpinned vertices in $H$. -/
theorem exists_large_subset_pinnedTreeEdgeLengthVectors_finite_field
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hk_edges : T.edgeFinset.card = k) (v : V)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (E H : Finset (F × F)) (hEH : E.card = H.card)
    (hcard : 4 * (2 : ℝ) ^ (16 * k) * (Fintype.card F : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
      ∀ x ∈ E', (1 / 24 : ℝ) ^ k * (Fintype.card F : ℝ) ^ k ≤
        ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set q43 : ℝ := q ^ (4 / 3 : ℝ)
  have hq_one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq43_one : 1 ≤ q43 := one_le_rpow_four_thirds hq_one
  have hbase_one : 1 ≤ (2 : ℝ) ^ (16 * k) * q43 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq43_one
  have hn_ge_two : 2 ≤ E.card := by
    have : (4 : ℝ) ≤ (E.card : ℝ) := by linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (E.card : ℝ))
  let m : ℕ := E.card / 2
  have hm_thresh : (2 : ℝ) ^ (16 * k) * q43 ≤ (m : ℝ) := by
    have h2m : (E.card : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have : E.card ≤ 2 * m + 1 := by omega
      exact_mod_cast this
    linarith
  obtain ⟨E₁, E₂, hE₁_sub, hE₂_sub, hdisj_E, hE₁_card, hE₂_card⟩ :=
    exists_disjoint_subsets_card E m m (by omega)
  have hpiece : ∀ (A : Finset (F × F)), A.card = m →
      ∃ A' ⊆ A, (m : ℝ) / (2 : ℝ) ^ (7 * k) ≤ (A'.card : ℝ) ∧
        ∀ x ∈ A', (1 / 24 : ℝ) ^ k * q ^ k ≤
          ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
    intro A hA_card
    have hsdiff_card : m ≤ (H \ A).card := by
      have hadd := Finset.card_sdiff_add_card_inter H A
      have hinter_le : (H ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨HA, hHA_mem⟩ := Finset.powersetCard_nonempty.mpr hsdiff_card
    obtain ⟨hHA_sub, hHA_card⟩ := Finset.mem_powersetCard.mp hHA_mem
    have hdisj_AHA : Disjoint A HA := Disjoint.mono_right hHA_sub disjoint_sdiff_self_right
    obtain ⟨A', hA'_sub, hA'_card, hA'_vec⟩ :=
      exists_subset_disjoint_pinnedTreeEdgeLengthVectors hF k hk T hT hk_edges v A HA
        hdisj_AHA (hA_card.trans hHA_card.symm) (by rwa [hA_card])
    rw [hA_card] at hA'_card
    refine ⟨A', hA'_sub, hA'_card, fun x hx ↦ ?_⟩
    rw [show (1 / 24 : ℝ) ^ k * q ^ k = (q / 24) ^ k by rw [← mul_pow]; ring]
    exact (hA'_vec x hx).trans (Nat.cast_le.mpr (Finset.card_le_card
      (pinnedTreeEdgeLengthVectors_mono T v x (hHA_sub.trans Finset.sdiff_subset))))
  obtain ⟨E₁', hE₁'_sub, hE₁'_card, hE₁'_vec⟩ := hpiece E₁ hE₁_card
  obtain ⟨E₂', hE₂'_sub, hE₂'_card, hE₂'_vec⟩ := hpiece E₂ hE₂_card
  refine ⟨E₁' ∪ E₂', Finset.union_subset (hE₁'_sub.trans hE₁_sub) (hE₂'_sub.trans hE₂_sub),
    ?_, ?_⟩
  · have hdisj' : Disjoint E₁' E₂' := hdisj_E.mono hE₁'_sub hE₂'_sub
    have hcard_union : ((E₁' ∪ E₂').card : ℝ) = (E₁'.card : ℝ) + (E₂'.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj']; push_cast; rfl
    have h4m : (E.card : ℝ) ≤ 4 * (m : ℝ) := by
      have : E.card ≤ 4 * m := by omega
      exact_mod_cast this
    have hpow_8_7 : 2 * (2 : ℝ) ^ (7 * k) ≤ (2 : ℝ) ^ (8 * k) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (7 * k) = (2 : ℝ) ^ (1 + 7 * k) by rw [pow_add, pow_one]]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hcard_union]
    calc
      (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E.card : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow_8_7
      _ ≤ 4 * (m : ℝ) / (2 * (2 : ℝ) ^ (7 * k)) :=
        div_le_div_of_nonneg_right h4m (by positivity)
      _ = (m : ℝ) / (2 : ℝ) ^ (7 * k) + (m : ℝ) / (2 : ℝ) ^ (7 * k) := by ring
      _ ≤ (E₁'.card : ℝ) + (E₂'.card : ℝ) := add_le_add hE₁'_card hE₂'_card
  · intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact hE₁'_vec x hx₁
    · exact hE₂'_vec x hx₂

/-- Pinned-tree realization theorem for large point sets over arbitrary odd-characteristic finite
fields: for every $k \ge 1$, there exists $c > 0$ depending only on $k$ such that for any finite
tree $T$ with $k$ edges, root $v$, odd-characteristic finite field $F$, and $E, H \subseteq F^2$
with $|E| = |H| \ge 4 \cdot 2^{16k} |F|^{4/3}$, at least $|E|/2^{8k}$ points $x \in E$ each
determine at least $c |F|^k$ distinct pinned tree edge-length vectors in $H$. -/
theorem theorem_3_3_large_size_finite_field.{u, v} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (v : V),
        ∀ {F : Type v} [Field F] [Fintype F] [DecidableEq F],
          ringChar F ≠ 2 →
          ∀ (E H : Finset (F × F)),
            E.card = H.card →
            4 * (2 : ℝ) ^ (16 * k) * (Fintype.card F : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) →
            ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
              ∀ x ∈ E', c * (Fintype.card F : ℝ) ^ k ≤
                ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) :=
  ⟨(1 / 24 : ℝ) ^ k, by positivity,
    fun T _ hT hk_edges v _ _ _ _ hF E H hEH hcard ↦
      exists_large_subset_pinnedTreeEdgeLengthVectors_finite_field
        T hT hk hk_edges v hF E H hEH hcard⟩

/-- Explicit-constant large-set pinned-tree theorem over prime fields $\mathbb{Z}/p\mathbb{Z}$:
for any tree $T$ with $k \ge 1$ edges, root $v$, prime $p$, and
$E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $|E| = |H| \ge 4 \cdot 2^{16k} p^{4/3}$, at least
$|E|/2^{8k}$ points $x \in E$ each determine at least $(1/24)^k p^k$ distinct pinned tree
edge-length vectors with unpinned vertices in $H$. -/
theorem exists_large_subset_pinnedTreeEdgeLengthVectors_prime
    {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hk_edges : T.edgeFinset.card = k) (v : V)
    (p : ℕ) [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)) (hEH : E.card = H.card)
    (hcard : 4 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ)) :
    ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
      ∀ x ∈ E', (1 / 24 : ℝ) ^ k * (p : ℝ) ^ k ≤
        ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) := by
  have hp_one : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (4 / 3 : ℝ) := self_le_rpow_four_thirds hp_one
  have hpow_one : 1 ≤ (2 : ℝ) ^ (16 * k) := one_le_pow₀ (by norm_num)
  have h4p : 4 * (p : ℝ) ≤ (E.card : ℝ) := by nlinarith
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two_of_four_mul_le_card E h4p
  simpa [ZMod.card p] using exists_large_subset_pinnedTreeEdgeLengthVectors_finite_field
    T hT hk hk_edges v hchar E H hEH (by simpa [ZMod.card p] using hcard)

/-- Pinned-tree realization theorem for large point sets over prime fields $\mathbb{Z}/p\mathbb{Z}$:
for every $k \ge 1$, there exists $c > 0$ depending only on $k$ such that for any finite tree $T$
with $k$ edges, root $v$, prime $p$, and $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with
$|E| = |H| \ge 4 \cdot 2^{16k} p^{4/3}$, at least $|E|/2^{8k}$ points $x \in E$ each determine at
least $c p^k$ distinct pinned tree edge-length vectors in $H$. -/
theorem theorem_3_2_large_size_prime.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
        T.IsTree → T.edgeFinset.card = k → ∀ (v : V),
        ∀ (p : ℕ) [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
          E.card = H.card →
          4 * (2 : ℝ) ^ (16 * k) * (p : ℝ) ^ (4 / 3 : ℝ) ≤ (E.card : ℝ) →
          ∃ E' ⊆ E, (E.card : ℝ) / (2 : ℝ) ^ (8 * k) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E', c * (p : ℝ) ^ k ≤
              ((pinnedTreeEdgeLengthVectors T v x H).card : ℝ) :=
  ⟨(1 / 24 : ℝ) ^ k, by positivity,
    fun T _ hT hk_edges v p _ E H hEH hcard ↦
      exists_large_subset_pinnedTreeEdgeLengthVectors_prime
        T hT hk hk_edges v p E H hEH hcard⟩

end LargeSizePinnedTrees

end Papers.arxiv_2203_10423

end
