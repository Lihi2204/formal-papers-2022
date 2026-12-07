module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Dung The Tran,
   "The Erdos-Falconer distance problem in the tree setting", arXiv:2203.10423 (v3),
   https://arxiv.org/abs/2203.10423. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarDistance.IsoscelesEnergy
public import Papers.arxiv_2203_10423.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinned Nonzero Distance Bounds over Prime and Arbitrary Fields

This module establishes the two-set pinned nonzero planar distance set lower bounds from Section 2
of Pham–Senger–Tran (`arXiv:2203.10423v3`) over prime fields $\mathbb{Z}/p\mathbb{Z}$ and over
arbitrary fields $F$, combining the Murphy–Petridis–Pham–Rudnev–Stevens non-isotropic isosceles
triple bounds (`PlanarDistance.murphy_isoscelesTriples_prime_le`,
`PlanarDistance.murphy_isoscelesTriples_prime_le_cube_div`, and
`PlanarDistance.murphy_isoscelesTriples_arbitrary_field`) with isotropic-line zero-distance
estimates and Cauchy–Schwarz second-moment arguments.

## Main declarations

- `Papers.«arxiv-2203.10423».theorem_2_1_murphy_prime`: asymptotic ($\exists\, C > 0$) non-isotropic
  isosceles triple upper bound over $\mathbb{Z}/p\mathbb{Z}$ across all finite
  $E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ from MPPRS (2022, Theorem 4), generalizing the paper's
  range $5 p^{5/4} \le |E| \le p^{4/3}$ without asserting the unverified $(1, 5, 5)$ constants in
  Theorem 2.1's Remark.
- `Papers.«arxiv-2203.10423».lemma_2_2_medium_size_strong`,
  `Papers.«arxiv-2203.10423».lemma_2_2_medium_size`: two-set pinned nonzero distance subset
  bounds over $\mathbb{Z}/p\mathbb{Z}$, proved unconditionally in cardinality above
  $5 p^{5/4} \le |E| = |H|$ ($|H'| \ge (|H| + 1) / 2^7$, resp. $(|H| + 1) / 2^8$, with
  $|\Delta^*_x(E)| \ge c p$ for an absolute constant $c > 0$).
- `Papers.«arxiv-2203.10423».murphyConst`,
  `Papers.«arxiv-2203.10423».four_le_murphyConst`,
  `Papers.«arxiv-2203.10423».theorem_2_4_murphy_arbitrary`,
  `Papers.«arxiv-2203.10423».isoscelesTriples_two_set_le_murphyConst`: canonical constant and
  single-set and balanced two-set $O(|E|^{7/3})$ non-isotropic isosceles triple bounds over
  arbitrary fields under the positive-characteristic cutoff $|E| \le (\mathrm{char}\, F)^{4/3}$.
- `Papers.«arxiv-2203.10423».lemma_2_5_arbitrary_field`,
  `Papers.«arxiv-2203.10423».lemma_2_5_amplified`: repaired arbitrary-field two-set pinned nonzero
  distance subset bound and its $|H'| \ge |H| / 2$ amplification under isotropic-line caps.

## Source correspondence

- `arXiv:2203.10423v3` (`main.tex`):
  - Theorem 2.1 (`\label{2.1}`, lines 140–146): `theorem_2_1_murphy_prime`.
  - Lemma 2.2 (`\label{54}`, lines 148–175): `lemma_2_2_medium_size_strong`,
    `lemma_2_2_medium_size`.
  - Theorem 2.4 (`\label{tree-lm1}`, lines 226–228): `murphyConst`, `four_le_murphyConst`,
    `theorem_2_4_murphy_arbitrary`, `isoscelesTriples_two_set_le_murphyConst`.
  - Lemma 2.5 (`\label{arbi}`, lines 232–255): `lemma_2_5_arbitrary_field`,
    `lemma_2_5_amplified`.

## Formalization notes

- Lemma 2.5 (`\label{arbi}`, `main.tex` lines 232–255) omits the positive-characteristic cutoff
  $(\mathrm{char}\, F > 0 \Rightarrow |E| \le (\mathrm{char}\, F)^{4/3})$ inherited from
  Theorem 2.4 (`\label{tree-lm1}`), applies Theorem 2.4 directly to $A = E \cup H$ where $|A|$
  can reach $2n$ exceeding $(\mathrm{char}\, F)^{4/3}$, and needs $n \ge 2$ when $-1$ is not a
  square in $F$ (so no isotropic lines exist, $M = 0 < n / 4$ holds for $n = 1$, and
  $E = H = \{x\}$ gives $\Delta^*_x(E) = \emptyset$). Applying a four-way partition reduction
  (`|H_a \cup E_b \cup E_c| \le n`) preserves the single-set cutoff
  $|E| \le (\mathrm{char}\, F)^{4/3}$ while absorbing the union factor into `murphyConst`, and
  adding $2 \le |E|$ rules out the degenerate singleton configuration.
-/

public section

namespace Papers.arxiv_2203_10423

open PlanarDistance
open FiniteFieldIncidence (AffineLine)

/-! ### 1. Second-Moment and Cauchy–Schwarz Helpers -/

section SecondMomentHelpers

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

/-- Cauchy–Schwarz inequality on nonzero circle fibers between $H$ and $E$. -/
private lemma sq_sum_pinnedNonzeroDistSet_card_filter_le
    {F : Type*} [CommRing F] [DecidableEq F] (E H : Finset (F × F)) :
    ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
        (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) ^ 2 ≤
      ((∑ x ∈ H, (pinnedNonzeroDistSet x E).card : ℕ) : ℝ) *
        ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 : ℕ) : ℝ) := by
  let sigSet := H.sigma fun x ↦ pinnedNonzeroDistSet x E
  let g : (Σ _ : F × F, F) → ℝ := fun p ↦
    ((E.filter fun y ↦ planarNormSq (p.1 - y) = p.2).card : ℝ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq sigSet (fun _ ↦ (1 : ℝ)) g
  have h1 : ∑ p ∈ sigSet, (1 : ℝ) * g p =
      ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
        (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
    simp only [one_mul, sigSet, g, Finset.sum_sigma]; push_cast; rfl
  have h2 : ∑ _p ∈ sigSet, (1 : ℝ) ^ 2 =
      ((∑ x ∈ H, (pinnedNonzeroDistSet x E).card : ℕ) : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sigSet, Finset.card_sigma]
  have h3 : ∑ p ∈ sigSet, g p ^ 2 =
      ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
        (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 : ℕ) : ℝ) := by
    simp only [sigSet, g, Finset.sum_sigma]; push_cast; rfl
  rwa [h1, h2, h3] at hcs

end SecondMomentHelpers

/-! ### 2. Prime-Field Medium-Regime Isosceles and Pinned Distance Bounds -/

section PrimeFieldMediumRegime

/-- Over $\mathbb{Z}/p\mathbb{Z}$, there exists an absolute constant $C > 0$ such that every finite
subset $E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ satisfies
$\mathcal{T}^*(E) \le C (|E|^3 / p + p^{2/3} |E|^{5/3} + p^{1/4} |E|^2)$, formalizing the
published asymptotic $(\ll)$ bound of Murphy–Petridis–Pham–Rudnev–Stevens (2022, Theorem 4)
across all subsets (generalizing the paper's $5 p^{5/4} \le |E| \le p^{4/3}$ range without
asserting the unverified $(1, 5, 5)$ constants in Theorem 2.1's Remark). -/
theorem theorem_2_1_murphy_prime :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p × ZMod p)),
        (isoscelesTriples E E : ℝ) ≤
          C * ((E.card : ℝ) ^ 3 / (p : ℝ) +
            (p : ℝ) ^ (2 / 3 : ℝ) * (E.card : ℝ) ^ (5 / 3 : ℝ) +
            (p : ℝ) ^ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2) := by
  obtain ⟨C, hC_pos, hbound⟩ := murphy_isoscelesTriples_prime_le
  exact ⟨C, hC_pos, fun {p} _ E ↦ hbound p E⟩

/-- Arithmetic consequences of $(9 / 2) p^{5/4} \le |E|$ for
$E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$: $5 \le p$, $23 \le |E|$, $(9 / 2) p \le |E|$, and
$\mathrm{char}(\mathbb{Z}/p\mathbb{Z}) \neq 2$. -/
private lemma prime_ge_five_of_nine_halves_lower_bound {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p × ZMod p))
    (hlo : (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ)) :
    5 ≤ p ∧ 23 ≤ E.card ∧ (9 / 2 : ℝ) * (p : ℝ) ≤ (E.card : ℝ) ∧ ringChar (ZMod p) ≠ 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
  have hp_le_54 : (p : ℝ) ≤ (p : ℝ) ^ (5 / 4 : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp_one (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have h92p : (9 / 2 : ℝ) * (p : ℝ) ≤ (E.card : ℝ) := by linarith
  have h9p_nat : 9 * p ≤ 2 * E.card := by
    exact_mod_cast (by linarith : (9 : ℝ) * (p : ℝ) ≤ 2 * (E.card : ℝ))
  have huniv : E.card ≤ p * p := by
    refine (Finset.card_le_univ E).trans_eq ?_
    rw [Fintype.card_prod, ZMod.card]
  have hp5 : 5 ≤ p := by
    have hmul : 9 * p ≤ 2 * (p * p) := h9p_nat.trans (Nat.mul_le_mul_left 2 huniv)
    nlinarith [hp_prime.pos]
  have h23 : 23 ≤ E.card := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  exact ⟨hp5, h23, h92p, hchar⟩

/-- Arithmetic consequences of $5 p^{5/4} \le |E|$ for $E \subseteq (\mathbb{Z}/p\mathbb{Z})^2$:
$5 \le p$, $25 \le |E|$, $5 p \le |E|$, and $\mathrm{char}(\mathbb{Z}/p\mathbb{Z}) \neq 2$. -/
private lemma prime_ge_five_of_medium_lower_bound {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p × ZMod p)) (hlo : 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ)) :
    5 ≤ p ∧ 25 ≤ E.card ∧ 5 * (p : ℝ) ≤ (E.card : ℝ) ∧ ringChar (ZMod p) ≠ 2 := by
  have hlo92 : (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) := by
    have : 0 ≤ (p : ℝ) ^ (5 / 4 : ℝ) := by positivity
    linarith
  obtain ⟨hp5, _, h92p, hchar⟩ := prime_ge_five_of_nine_halves_lower_bound E hlo92
  have h5p : 5 * (p : ℝ) ≤ (E.card : ℝ) := by
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hp_le_54 : (p : ℝ) ≤ (p : ℝ) ^ (5 / 4 : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hp_one (by norm_num : (1 : ℝ) ≤ 5 / 4)
    linarith
  have h5p_nat : 5 * p ≤ E.card := by exact_mod_cast h5p
  have h25 : 25 ≤ E.card := by omega
  exact ⟨hp5, h25, h5p, hchar⟩

/-- Second-moment upper bound $I \le K_{\mathrm{mom}} n^3 / p$ for balanced subsets
$E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $(9 / 2) p^{5/4} \le n = |E| = |H|$, proved
directly via `murphy_isoscelesTriples_prime_le_cube_div` on $E \cup H$. -/
private lemma exists_second_moment_le_cube_div_of_nine_halves :
    ∃ K_mom : ℝ, 0 < K_mom ∧
      ∀ {p : ℕ} [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
        E.card = H.card → (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
              (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 : ℕ) : ℝ) ≤
            K_mom * ((E.card : ℝ) ^ 3 / (p : ℝ)) := by
  obtain ⟨K_raw, hK_raw_pos, hK_raw⟩ :=
    murphy_isoscelesTriples_prime_le_cube_div (show (0 : ℝ) < 9 / 2 by norm_num)
  refine ⟨8 * K_raw + 1, by positivity, fun {p} _ E H hEH hlo ↦ ?_⟩
  obtain ⟨_, _, h92p, hchar⟩ := prime_ge_five_of_nine_halves_lower_bound E hlo
  let n : ℝ := (E.card : ℝ)
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : 0 < n := by linarith
  have hH_card : (H.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hEH.symm
  have hdiag_le : n ^ 2 ≤ n ^ 3 / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    have hpn : (p : ℝ) ≤ n := by linarith
    nlinarith [sq_nonneg n]
  let A := E ∪ H
  have hA_lo : (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (A.card : ℝ) :=
    hlo.trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left))
  have hA_le_2n : (A.card : ℝ) ≤ 2 * n := by
    have hnat : A.card ≤ E.card + H.card := Finset.card_union_le E H
    have hreal : (A.card : ℝ) ≤ n + (H.card : ℝ) := by dsimp only [n]; exact_mod_cast hnat
    linarith
  have hiso_bound : (isoscelesTriples H E : ℝ) ≤ 8 * K_raw * (n ^ 3 / (p : ℝ)) := by
    have hmono : (isoscelesTriples H E : ℝ) ≤ (isoscelesTriples A A : ℝ) := by
      exact_mod_cast isoscelesTriples_mono Finset.subset_union_right Finset.subset_union_left
    have hmurphy := hK_raw p A hA_lo
    have hA3 : (A.card : ℝ) ^ 3 / (p : ℝ) ≤ 8 * (n ^ 3 / (p : ℝ)) := by
      rw [show 8 * (n ^ 3 / (p : ℝ)) = 8 * n ^ 3 / (p : ℝ) by ring]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      calc (A.card : ℝ) ^ 3 ≤ (2 * n) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_2n 3
        _ = 8 * n ^ 3 := by ring
    calc (isoscelesTriples H E : ℝ) ≤ (isoscelesTriples A A : ℝ) := hmono
      _ ≤ K_raw * ((A.card : ℝ) ^ 3 / (p : ℝ)) := hmurphy
      _ ≤ K_raw * (8 * (n ^ 3 / (p : ℝ))) := mul_le_mul_of_nonneg_left hA3 hK_raw_pos.le
      _ = 8 * K_raw * (n ^ 3 / (p : ℝ)) := by ring
  have hnat_I := sum_pinnedNonzeroDistSet_card_filter_sq_le_isoscelesTriples hchar E H
  have hreal_I :
      ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 : ℕ) : ℝ) ≤
        (isoscelesTriples H E : ℝ) + n ^ 2 := by
    have hcast :
        ((∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
            (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2 : ℕ) : ℝ) ≤
          (isoscelesTriples H E : ℝ) + (H.card : ℝ) * n := by
      dsimp only [n]; exact_mod_cast hnat_I
    rw [hH_card] at hcast
    linarith [show n * n = n ^ 2 by ring]
  change _ ≤ (8 * K_raw + 1) * (n ^ 3 / (p : ℝ))
  linarith

/-- Average pinned nonzero distance lower bound $\sum_{x \in H} |\Delta^*_x(E)| \ge c_1 |H| p$
for balanced point sets $E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ satisfying
$(9 / 2) p^{5/4} \le |E| = |H|$. -/
private lemma exists_sum_card_pinnedNonzeroDistSet_ge_of_nine_halves :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {p : ℕ} [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
        E.card = H.card → (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          c₁ * (H.card : ℝ) * (p : ℝ) ≤
            ((∑ x ∈ H, (pinnedNonzeroDistSet x E).card : ℕ) : ℝ) := by
  obtain ⟨K_mom, hK_mom_pos, hI⟩ := exists_second_moment_le_cube_div_of_nine_halves
  refine ⟨1 / (4 * K_mom), by positivity, fun {p} _ E H hEH hlo ↦ ?_⟩
  obtain ⟨_, _, h92p, hchar⟩ := prime_ge_five_of_nine_halves_lower_bound E hlo
  let n : ℝ := (E.card : ℝ)
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : 0 < n := by linarith
  have hH_card : (H.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hEH.symm
  let S : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card
  let D : ℕ := ∑ x ∈ H, (pinnedNonzeroDistSet x E).card
  let I : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2
  have hS_ge : n ^ 2 / 2 ≤ (S : ℝ) := by
    have hinner : ∀ x ∈ H, n / 2 ≤
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      intro x _
      rw [sum_pinnedNonzeroDistSet_card_filter_eq]
      have hpart : ((E.filter fun y ↦ planarNormSq (x - y) ≠ 0).card : ℝ) +
          ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) = n := by
        dsimp only [n]; exact_mod_cast card_filter_planarNormSq_ne_zero_add_eq_zero x E
      have hzero_nat : (E.filter fun y ↦ planarNormSq (x - y) = 0).card ≤ 2 * p := by
        have h := card_zero_dist_le_two_mul_card_sub_one hchar E x
        rw [ZMod.card] at h
        omega
      have hzero : ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) ≤ 2 * (p : ℝ) := by
        exact_mod_cast hzero_nat
      linarith
    have hsum := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, nsmul_eq_mul, hH_card] at hsum
    have hcast : (S : ℝ) = ∑ x ∈ H,
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      dsimp only [S]; push_cast; rfl
    linarith [show n * (n / 2) = n ^ 2 / 2 by ring]
  have hCS : (S : ℝ) ^ 2 ≤ (D : ℝ) * (I : ℝ) :=
    sq_sum_pinnedNonzeroDistSet_card_filter_le E H
  have hI_le : (I : ℝ) ≤ K_mom * (n ^ 3 / (p : ℝ)) := hI E H hEH hlo
  have hsq : (n ^ 2 / 2) ^ 2 ≤ (D : ℝ) * (K_mom * (n ^ 3 / (p : ℝ))) := by
    calc (n ^ 2 / 2) ^ 2 ≤ (S : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (sq_nonneg n) (by norm_num)) hS_ge 2
      _ ≤ (D : ℝ) * (I : ℝ) := hCS
      _ ≤ (D : ℝ) * (K_mom * (n ^ 3 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hI_le (Nat.cast_nonneg _)
  have hmul : (p : ℝ) * (n ^ 2 / 2) ^ 2 ≤ K_mom * (D : ℝ) * n ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hsq hp_pos.le
    calc (p : ℝ) * (n ^ 2 / 2) ^ 2 ≤ (p : ℝ) * ((D : ℝ) * (K_mom * (n ^ 3 / (p : ℝ)))) := h
      _ = K_mom * (D : ℝ) * n ^ 3 := by field_simp [hp_pos.ne']
  rw [hH_card, one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hn3_pos : 0 < n ^ 3 := pow_pos hn_pos 3
  nlinarith

/-- Unbounded-upper-size two-set pinned nonzero distance bound over $\mathbb{Z}/p\mathbb{Z}$:
there exists an absolute constant $c > 0$ such that for any prime $p$ and balanced subsets
$E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ with $5 p^{5/4} \le |E| = |H|$, there exists
$H' \subseteq H$ with $(|H| + 1) / 2^7 \le |H'|$ such that every $x \in H'$ determines at least
$c p$ pinned nonzero distances to $E$. -/
theorem lemma_2_2_medium_size_strong :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
        E.card = H.card → 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ∃ H' ⊆ H, ((H.card : ℝ) + 1) / (2 : ℝ) ^ 7 ≤ (H'.card : ℝ) ∧
            ∀ x ∈ H', c * (p : ℝ) ≤ ((pinnedNonzeroDistSet x E).card : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_sum_card_pinnedNonzeroDistSet_ge_of_nine_halves
  refine ⟨c₁ / 2, by positivity, fun {p} _ E H hEH hlo ↦ ?_⟩
  obtain ⟨_, h25, _, _⟩ := prime_ge_five_of_medium_lower_bound E hlo
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let H' := H.filter fun x ↦ (c₁ / 2) * (p : ℝ) ≤ ((pinnedNonzeroDistSet x E).card : ℝ)
  refine ⟨H', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  by_contra hlt
  push Not at hlt
  let H_bad := H \ H'
  have hpart : H_bad.card + H'.card = H.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hH_25 : (25 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast (hEH ▸ h25)
  have hH'_lt : (H'.card : ℝ) < ((H.card : ℝ) + 1) / 128 := by
    change (H'.card : ℝ) < ((H.card : ℝ) + 1) / (2 : ℝ) ^ 7 at hlt
    norm_num at hlt
    exact hlt
  have hbad_real : (9 / 10 : ℝ) * (H.card : ℝ) ≤ (H_bad.card : ℝ) := by
    have hcast : (H_bad.card : ℝ) + (H'.card : ℝ) = (H.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hbad_le_E : H_bad.card ≤ E.card := by
    rw [hEH]; exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hbad_le_E
  have hE₀_lo : (9 / 2 : ℝ) * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E₀.card : ℝ) := by
    have hH_eq : (H.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEH.symm
    have hE₀_eq : (E₀.card : ℝ) = (H_bad.card : ℝ) := by exact_mod_cast hE₀_card
    linarith
  have hD_ge := hc₁ E₀ H_bad hE₀_card hE₀_lo
  have hD_mono : ((∑ x ∈ H_bad, (pinnedNonzeroDistSet x E₀).card : ℕ) : ℝ) ≤
      ∑ x ∈ H_bad, ((pinnedNonzeroDistSet x E).card : ℝ) := by
    push_cast
    exact Finset.sum_le_sum fun x _ ↦
      Nat.cast_le.mpr (Finset.card_le_card (pinnedNonzeroDistSet_mono hE₀_sub))
  have hD_lt : ∑ x ∈ H_bad, ((pinnedNonzeroDistSet x E).card : ℝ) ≤
      (H_bad.card : ℝ) * ((c₁ / 2) * (p : ℝ)) := by
    calc ∑ x ∈ H_bad, ((pinnedNonzeroDistSet x E).card : ℝ)
        ≤ ∑ _x ∈ H_bad, (c₁ / 2) * (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rcases Finset.mem_sdiff.mp hx with ⟨hxH, hx_not⟩
          exact (lt_of_not_ge fun hge ↦ hx_not (Finset.mem_filter.mpr ⟨hxH, hge⟩)).le
      _ = (H_bad.card : ℝ) * ((c₁ / 2) * (p : ℝ)) := by simp
  have hbad_pos : (0 : ℝ) < (H_bad.card : ℝ) := by linarith
  have hcontra : c₁ * (H_bad.card : ℝ) * (p : ℝ) ≤ (c₁ * (H_bad.card : ℝ) * (p : ℝ)) / 2 :=
    (hD_ge.trans (hD_mono.trans hD_lt)).trans_eq (by ring)
  have hpos : (0 : ℝ) < c₁ * (H_bad.card : ℝ) * (p : ℝ) := by positivity
  linarith

/-- Medium-regime two-set pinned nonzero distance bound over $\mathbb{Z}/p\mathbb{Z}$: there
exists an absolute constant $c > 0$ such that for any prime $p$ and subsets
$E, H \subseteq (\mathbb{Z}/p\mathbb{Z})^2$ satisfying $5 p^{5/4} \le |E| = |H|$ (in particular in
the paper's regime $5 p^{5/4} \le |E| = |H| \le p^{4/3}$), there exists $H' \subseteq H$ with
$(|H| + 1) / 2^8 \le |H'|$ such that every $x \in H'$ determines at least $c p$ pinned nonzero
distances to $E$. -/
theorem lemma_2_2_medium_size :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (E H : Finset (ZMod p × ZMod p)),
        E.card = H.card → 5 * (p : ℝ) ^ (5 / 4 : ℝ) ≤ (E.card : ℝ) →
          ∃ H' ⊆ H, ((H.card : ℝ) + 1) / (2 : ℝ) ^ 8 ≤ (H'.card : ℝ) ∧
            ∀ x ∈ H', c * (p : ℝ) ≤ ((pinnedNonzeroDistSet x E).card : ℝ) := by
  obtain ⟨c, hc_pos, hstrong⟩ := lemma_2_2_medium_size_strong
  refine ⟨c, hc_pos, fun {p} _ E H hEH hlo ↦ ?_⟩
  obtain ⟨H', hH'_sub, hH'_card, hH'_dist⟩ := hstrong E H hEH hlo
  have hdiv : ((H.card : ℝ) + 1) / (2 : ℝ) ^ 8 ≤ ((H.card : ℝ) + 1) / (2 : ℝ) ^ 7 := by
    have hnonneg : (0 : ℝ) ≤ (H.card : ℝ) + 1 := by positivity
    linarith
  exact ⟨H', hH'_sub, hdiv.trans hH'_card, hH'_dist⟩

end PrimeFieldMediumRegime

/-! ### 3. Arbitrary-Field Isosceles Triple Bounds and Four-Way Partition Reduction -/

section ArbitraryFieldIsosceles

/-- Canonical absolute constant $K \ge 4$ for the arbitrary-field non-isotropic isosceles triple
bound in universe `u`, incorporating the factor $64$ needed for balanced two-set reductions
without losing the positive-characteristic cutoff $|E| \le (\mathrm{char}\, F)^{4/3}$. -/
noncomputable def murphyConst.{u} : ℝ :=
  64 * (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose

theorem murphyConst_def.{u} :
    murphyConst.{u} =
      64 * (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose := by
  rfl

/-- Lower bound $4 \le \mathrm{murphyConst}$. -/
theorem four_le_murphyConst.{u} : 4 ≤ murphyConst.{u} := by
  rw [murphyConst_def]
  have h4 : 4 ≤ (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose :=
    (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose_spec.1
  linarith

/-- Over any field $F$, every finite planar point set $E \subseteq F \times F$ satisfying
$|E| \le (\mathrm{char}\, F)^{4/3}$ whenever $\mathrm{char}\, F \neq 0$ satisfies
$\mathcal{T}^*(E) \le K |E|^{7/3}$ with $K = \mathrm{murphyConst}$. -/
theorem theorem_2_4_murphy_arbitrary.{u} {F : Type u} [Field F] [DecidableEq F]
    (E : Finset (F × F))
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) :
    (isoscelesTriples E E : ℝ) ≤ murphyConst.{u} * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  rw [murphyConst_def]
  obtain ⟨hK4, hbound⟩ := (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose_spec
  let K₀ := (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose
  have h0 : 0 ≤ (E.card : ℝ) ^ (7 / 3 : ℝ) := by positivity
  have hsingle : (isoscelesTriples E E : ℝ) ≤ K₀ * (E.card : ℝ) ^ (7 / 3 : ℝ) :=
    hbound F E hchar
  change _ ≤ 64 * K₀ * _
  nlinarith

/-- Balanced four-way cover of any finite set $S$ by subsets $P_0, P_1, P_2, P_3 \subseteq S$,
each of cardinality at most $(|S| + 3) / 4$. -/
private lemma exists_four_cover_card_le {α : Type*} (S : Finset α) :
    ∃ P : Fin 4 → Finset α,
      (∀ i, P i ⊆ S) ∧ (∀ x ∈ S, ∃ i, x ∈ P i) ∧ ∀ i, (P i).card ≤ (S.card + 3) / 4 := by
  classical
  let m := (S.card + 3) / 4
  have h_le1 : min m S.card ≤ S.card := Nat.min_le_right _ _
  obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq h_le1
  let S₁ := S \ P₀
  obtain ⟨P₁, hP₁_sub, hP₁_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right m S₁.card)
  let S₂ := S₁ \ P₁
  obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right m S₂.card)
  let P₃ := S₂ \ P₂
  let P : Fin 4 → Finset α := ![P₀, P₁, P₂, P₃]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hP₀_sub
    · exact hP₁_sub.trans Finset.sdiff_subset
    · exact hP₂_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
    · exact Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
  · intro x hx
    by_cases hx₀ : x ∈ P₀
    · exact ⟨0, hx₀⟩
    · have hxS₁ : x ∈ S₁ := Finset.mem_sdiff.mpr ⟨hx, hx₀⟩
      by_cases hx₁ : x ∈ P₁
      · exact ⟨1, hx₁⟩
      · have hxS₂ : x ∈ S₂ := Finset.mem_sdiff.mpr ⟨hxS₁, hx₁⟩
        by_cases hx₂ : x ∈ P₂
        · exact ⟨2, hx₂⟩
        · exact ⟨3, Finset.mem_sdiff.mpr ⟨hxS₂, hx₂⟩⟩
  · intro i
    have hS₁_card : S₁.card = S.card - min m S.card := by
      rw [Finset.card_sdiff_of_subset hP₀_sub, hP₀_card]
    have hS₂_card : S₂.card = S₁.card - min m S₁.card := by
      rw [Finset.card_sdiff_of_subset hP₁_sub, hP₁_card]
    have hP₃_card : P₃.card = S₂.card - min m S₂.card := by
      rw [Finset.card_sdiff_of_subset hP₂_sub, hP₂_card]
    fin_cases i
    · change P₀.card ≤ m; rw [hP₀_card]; exact Nat.min_le_left _ _
    · change P₁.card ≤ m; rw [hP₁_card]; exact Nat.min_le_left _ _
    · change P₂.card ≤ m; rw [hP₂_card]; exact Nat.min_le_left _ _
    · change P₃.card ≤ m; rw [hP₃_card, hS₂_card, hS₁_card]; dsimp only [m]; omega

/-- Balanced two-set non-isotropic isosceles triple bound: for any finite subsets
$E, H \subseteq F \times F$ with $|E| = |H|$ satisfying $|E| \le (\mathrm{char}\, F)^{4/3}$
whenever $\mathrm{char}\, F \neq 0$,
$\mathcal{T}^*(H, E, E) \le \mathrm{murphyConst} \cdot |E|^{7/3}$. -/
theorem isoscelesTriples_two_set_le_murphyConst.{u} {F : Type u} [Field F] [DecidableEq F]
    (E H : Finset (F × F)) (hEH : E.card = H.card)
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) :
    (isoscelesTriples H E : ℝ) ≤ murphyConst.{u} * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  rw [murphyConst_def]
  obtain ⟨hK4, hbound⟩ := (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose_spec
  let K₀ := (PlanarDistance.murphy_isoscelesTriples_arbitrary_field.{u}).choose
  let n := E.card
  change (isoscelesTriples H E : ℝ) ≤ 64 * K₀ * (n : ℝ) ^ (7 / 3 : ℝ)
  by_cases hn8 : n ≤ 8
  · have htriv_nat : isoscelesTriples H E ≤ n ^ 3 := by
      rw [isoscelesTriples_def]
      calc ((H ×ˢ (E ×ˢ E)).filter _).card ≤ (H ×ˢ (E ×ˢ E)).card := Finset.card_filter_le _ _
        _ = H.card * (E.card * E.card) := by simp [Finset.card_product]
        _ = n ^ 3 := by rw [← hEH]; change n * (n * n) = n ^ 3; ring
    have htriv : (isoscelesTriples H E : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast htriv_nat
    have hn3_le : (n : ℝ) ^ 3 ≤ 4 * (n : ℝ) ^ (7 / 3 : ℝ) := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with hn0 | hn_pos
      · rw [← hn0, Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0),
          Real.zero_rpow (by norm_num : (7 / 3 : ℝ) ≠ 0), mul_zero]
      · refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
        have hrhs : (4 * (n : ℝ) ^ (7 / 3 : ℝ)) ^ 3 = 64 * (n : ℝ) ^ 7 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (7 / 3 : ℝ)) 3,
            ← Real.rpow_mul (Nat.cast_nonneg n),
            show (7 / 3 : ℝ) * (3 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast]
          ring
        rw [hrhs]
        have hn_real : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
        have hn2 : (n : ℝ) ^ 2 ≤ (64 : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hn7 : 0 ≤ (n : ℝ) ^ 7 := by positivity
        calc ((n : ℝ) ^ 3) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) ^ 7 := by ring
          _ ≤ 64 * (n : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hn2 hn7
    have h4_le : 4 * (n : ℝ) ^ (7 / 3 : ℝ) ≤ 64 * K₀ * (n : ℝ) ^ (7 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact htriv.trans (hn3_le.trans h4_le)
  · have hn9 : 9 ≤ n := by omega
    obtain ⟨PE, _, hPE_cov, hPE_card⟩ := exists_four_cover_card_le E
    obtain ⟨PH, _, hPH_cov, hPH_card⟩ := exists_four_cover_card_le H
    let U : Fin 4 × Fin 4 × Fin 4 → Finset (F × F) := fun idx ↦
      PH idx.1 ∪ PE idx.2.1 ∪ PE idx.2.2
    have hU_card : ∀ idx, (U idx).card ≤ n := by
      intro idx
      have h1 : (PH idx.1).card ≤ (n + 3) / 4 := by rw [← hEH] at hPH_card; exact hPH_card idx.1
      have h2 : (PE idx.2.1).card ≤ (n + 3) / 4 := hPE_card idx.2.1
      have h3 : (PE idx.2.2).card ≤ (n + 3) / 4 := hPE_card idx.2.2
      have hu : (U idx).card ≤ (PH idx.1).card + (PE idx.2.1).card + (PE idx.2.2).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      omega
    have hcover : isoscelesTriples H E ≤
        ∑ idx : Fin 4 × Fin 4 × Fin 4, isoscelesTriples (U idx) (U idx) := by
      rw [isoscelesTriples_def]
      have hsub :
          ((H ×ˢ (E ×ˢ E)).filter fun t ↦
              planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
                planarNormSq (t.2.1 - t.2.2) ≠ 0) ⊆
            Finset.univ.biUnion fun idx : Fin 4 × Fin 4 × Fin 4 ↦
              ((U idx ×ˢ (U idx ×ˢ U idx)).filter fun t ↦
                planarNormSq (t.1 - t.2.1) = planarNormSq (t.1 - t.2.2) ∧
                  planarNormSq (t.2.1 - t.2.2) ≠ 0) := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨hmem, hcond⟩
        rcases Finset.mem_product.mp hmem with ⟨hxH, hyzE⟩
        rcases Finset.mem_product.mp hyzE with ⟨hyE, hzE⟩
        obtain ⟨a, ha⟩ := hPH_cov t.1 hxH
        obtain ⟨b, hb⟩ := hPE_cov t.2.1 hyE
        obtain ⟨c, hc⟩ := hPE_cov t.2.2 hzE
        refine Finset.mem_biUnion.mpr
          ⟨(a, b, c), Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hcond⟩⟩
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
        · exact Finset.mem_union_right _ hc
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      rw [isoscelesTriples_def]
    have hterm : ∀ idx : Fin 4 × Fin 4 × Fin 4,
        (isoscelesTriples (U idx) (U idx) : ℝ) ≤ K₀ * (n : ℝ) ^ (7 / 3 : ℝ) := by
      intro idx
      have hle_n : ((U idx).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU_card idx
      have hU_char : ringChar F ≠ 0 → ((U idx).card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ) :=
        fun hc ↦ hle_n.trans (hchar hc)
      calc (isoscelesTriples (U idx) (U idx) : ℝ)
          ≤ K₀ * ((U idx).card : ℝ) ^ (7 / 3 : ℝ) := hbound F (U idx) hU_char
        _ ≤ K₀ * (n : ℝ) ^ (7 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hle_n (by positivity)) (by linarith)
    have hcover_real :
        (isoscelesTriples H E : ℝ) ≤
          ∑ idx : Fin 4 × Fin 4 × Fin 4, (isoscelesTriples (U idx) (U idx) : ℝ) := by
      exact_mod_cast hcover
    calc (isoscelesTriples H E : ℝ)
        ≤ ∑ idx : Fin 4 × Fin 4 × Fin 4, (isoscelesTriples (U idx) (U idx) : ℝ) := hcover_real
      _ ≤ ∑ _idx : Fin 4 × Fin 4 × Fin 4, K₀ * (n : ℝ) ^ (7 / 3 : ℝ) :=
          Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = 64 * K₀ * (n : ℝ) ^ (7 / 3 : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          ring

end ArbitraryFieldIsosceles

/-! ### 4. Arbitrary-Field Pinned Nonzero Distance Bounds -/

section ArbitraryFieldPinnedDistances

/-- When $2 \le |E|$, $(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le (\mathrm{char}\, F)^{4/3})$,
and every isotropic line meets $E$ in at most $M < |E| / 4$ points, $\mathrm{char}\, F \neq 2$
holds automatically: if $\mathrm{char}\, F = 2$, then $|E| \le 2^{4/3} < 3$ forces $|E| = 2$,
while $-1 = 1^2$ is a square so an isotropic line passes through any point of $E$, contradicting
$M < |E| / 4 = 1 / 2$. -/
private lemma ringChar_ne_two_of_lemma_2_5_hyps {F : Type*} [Field F] [DecidableEq F]
    {E : Finset (F × F)} (hn : 2 ≤ E.card)
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ))
    {M : ℝ} (hM_lt : M < (E.card : ℝ) / 4)
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ → ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M) :
    ringChar F ≠ 2 := by
  intro hc2
  have hle : (E.card : ℝ) ≤ (2 : ℝ) ^ (4 / 3 : ℝ) := by
    have h := hchar (by omega)
    rwa [hc2, Nat.cast_ofNat] at h
  have h2_lt3 : (2 : ℝ) ^ (4 / 3 : ℝ) < 3 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hcard_lt3 : E.card < 3 := by exact_mod_cast hle.trans_lt h2_lt3
  have hcard_eq2 : E.card = 2 := by omega
  have hne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxE⟩ := hne
  have h2_zero : (2 : F) = 0 := by
    have h := (ringChar.spec F 2).mpr (by rw [hc2])
    simpa using h
  let ℓ : AffineLine F := .nonVertical 1 (x.2 - x.1)
  have hℓ_iso : IsIsotropicLine ℓ := by
    rw [isIsotropicLine_iff_nonVertical_slope]
    exact ⟨1, x.2 - x.1, rfl, by linear_combination h2_zero⟩
  have hx_mem : x ∈ E.filter fun p ↦ ℓ.mem p := by
    rw [Finset.mem_filter]
    exact ⟨hxE, by simp [ℓ, AffineLine.mem_nonVertical]⟩
  have h1_le : (1 : ℝ) ≤ ((E.filter fun p ↦ ℓ.mem p).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, hx_mem⟩
  have hle_M := hiso ℓ hℓ_iso
  rw [hcard_eq2, Nat.cast_ofNat] at hM_lt
  linarith

/-- Arbitrary-field two-set pinned nonzero distance bound: for any field $F$ and balanced finite
subsets $E, H \subseteq F \times F$ with $2 \le |E| = |H|$ satisfying
$(\mathrm{char}\, F \neq 0 \Rightarrow |E| \le (\mathrm{char}\, F)^{4/3})$ and such that every
isotropic line meets $E$ in at most $M < |E| / 4$ points, there exists $H' \subseteq H$ with
$|E|^{2/3} / (8 (\mathrm{murphyConst} + 1)) \le |H'|$ such that every $x \in H'$ satisfies
$|E|^{2/3} / (8 (\mathrm{murphyConst} + 1)) \le |\Delta^*_x(E)|$. -/
theorem lemma_2_5_arbitrary_field.{u} {F : Type u} [Field F] [DecidableEq F]
    (E H : Finset (F × F)) (hEH : E.card = H.card) (hn : 2 ≤ E.card)
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ))
    {M : ℝ} (hM_lt : M < (E.card : ℝ) / 4)
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M) :
    ∃ H' ⊆ H,
      (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{u} + 1)) ≤ (H'.card : ℝ) ∧
      ∀ x ∈ H',
        (E.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (murphyConst.{u} + 1)) ≤
          ((pinnedNonzeroDistSet x E).card : ℝ) := by
  have hF2 : ringChar F ≠ 2 := ringChar_ne_two_of_lemma_2_5_hyps hn hchar hM_lt hiso
  let n : ℝ := (E.card : ℝ)
  let K : ℝ := murphyConst.{u}
  have hK4 : 4 ≤ K := four_le_murphyConst.{u}
  have hK1_pos : 0 < K + 1 := by linarith
  have h8K1_pos : 0 < 8 * (K + 1) := by linarith
  have h4K1_pos : 0 < 4 * (K + 1) := by linarith
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hH_card : (H.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hEH.symm
  have hM_lt_n : M < n / 4 := hM_lt
  let S : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card
  let D : ℕ := ∑ x ∈ H, (pinnedNonzeroDistSet x E).card
  let I : ℕ := ∑ x ∈ H, ∑ δ ∈ pinnedNonzeroDistSet x E,
    (E.filter fun y ↦ planarNormSq (x - y) = δ).card ^ 2
  have hS_ge : n ^ 2 / 2 ≤ (S : ℝ) := by
    have hinner : ∀ x ∈ H, n / 2 ≤
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      intro x _
      rw [sum_pinnedNonzeroDistSet_card_filter_eq]
      have hpart : ((E.filter fun y ↦ planarNormSq (x - y) ≠ 0).card : ℝ) +
          ((E.filter fun y ↦ planarNormSq (x - y) = 0).card : ℝ) = n := by
        dsimp only [n]; exact_mod_cast card_filter_planarNormSq_ne_zero_add_eq_zero x E
      have hzero := card_zero_dist_le_max_of_isotropic_bound hiso x
      have hmax : max (2 * M) 1 ≤ n / 2 := max_le (by linarith) (by linarith)
      linarith
    have hsum := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, nsmul_eq_mul, hH_card] at hsum
    have hcast : (S : ℝ) = ∑ x ∈ H,
        ((∑ δ ∈ pinnedNonzeroDistSet x E,
          (E.filter fun y ↦ planarNormSq (x - y) = δ).card : ℕ) : ℝ) := by
      dsimp only [S]; push_cast; rfl
    linarith [show n * (n / 2) = n ^ 2 / 2 by ring]
  have hI_le : (I : ℝ) ≤ (K + 1) * n ^ (7 / 3 : ℝ) := by
    have hnat_I := sum_pinnedNonzeroDistSet_card_filter_sq_le_isoscelesTriples hF2 E H
    have hcast : (I : ℝ) ≤ (isoscelesTriples H E : ℝ) + (H.card : ℝ) * n := by
      dsimp only [I, n]; exact_mod_cast hnat_I
    rw [hH_card] at hcast
    have hiso_le : (isoscelesTriples H E : ℝ) ≤ K * n ^ (7 / 3 : ℝ) :=
      isoscelesTriples_two_set_le_murphyConst E H hEH hchar
    have hn2_le : n * n ≤ n ^ (7 / 3 : ℝ) := by
      have h1 : (1 : ℝ) ≤ n := by linarith
      have hrpow := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2 : ℝ) ≤ 7 / 3)
      have h2_eq : n ^ (2 : ℝ) = n * n := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rwa [h2_eq] at hrpow
    linarith
  have hD_ge : n ^ (5 / 3 : ℝ) / (4 * (K + 1)) ≤ (D : ℝ) := by
    have hCS : (S : ℝ) ^ 2 ≤ (D : ℝ) * (I : ℝ) :=
      sq_sum_pinnedNonzeroDistSet_card_filter_le E H
    have hsq : (n ^ 2 / 2) ^ 2 ≤ (D : ℝ) * ((K + 1) * n ^ (7 / 3 : ℝ)) := by
      calc (n ^ 2 / 2) ^ 2 ≤ (S : ℝ) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (sq_nonneg n) (by norm_num)) hS_ge 2
        _ ≤ (D : ℝ) * (I : ℝ) := hCS
        _ ≤ (D : ℝ) * ((K + 1) * n ^ (7 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hI_le (Nat.cast_nonneg _)
    have hn4 : n ^ (5 / 3 : ℝ) * n ^ (7 / 3 : ℝ) = n ^ 4 := by
      rw [← Real.rpow_add hn_pos, show (5 / 3 : ℝ) + 7 / 3 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [div_le_iff₀ h4K1_pos]
    have hn73_pos : 0 < n ^ (7 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    nlinarith [show (n ^ 2 / 2) ^ 2 = n ^ 4 / 4 by ring]
  let B : ℝ := n ^ (2 / 3 : ℝ) / (8 * (K + 1))
  have hB_nonneg : 0 ≤ B := div_nonneg (Real.rpow_nonneg hn_pos.le _) h8K1_pos.le
  let H' := H.filter fun x ↦ B ≤ ((pinnedNonzeroDistSet x E).card : ℝ)
  refine ⟨H', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  change B ≤ (H'.card : ℝ)
  by_contra hlt
  push Not at hlt
  let H₂ := H.filter fun x ↦ ¬ (B ≤ ((pinnedNonzeroDistSet x E).card : ℝ))
  have hsplit : (D : ℝ) =
      (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) +
        ∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ) := by
    have h := (Finset.sum_filter_add_sum_filter_not H
      (fun x ↦ B ≤ ((pinnedNonzeroDistSet x E).card : ℝ))
      (fun x ↦ ((pinnedNonzeroDistSet x E).card : ℝ))).symm
    exact (by dsimp only [D]; push_cast; rfl : (D : ℝ) = _).trans h
  have hn53_eq : B * n = n ^ (5 / 3 : ℝ) / (8 * (K + 1)) := by
    dsimp only [B]
    rw [div_mul_eq_mul_div, ← Real.rpow_add_one hn_pos.ne',
      show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num]
  have hsum1 : (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) < B * n := by
    have hle : (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ (H'.card : ℝ) * n := by
      calc (∑ x ∈ H', ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ ∑ _x ∈ H', n :=
            Finset.sum_le_sum fun x _ ↦ by
              dsimp only [n]; exact_mod_cast card_pinnedNonzeroDistSet_le_card x E
        _ = (H'.card : ℝ) * n := by simp
    exact hle.trans_lt (mul_lt_mul_of_pos_right hlt hn_pos)
  have hsum2 : (∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ n * B := by
    have hH₂_le : (H₂.card : ℝ) ≤ n := by
      rw [← hH_card]; exact_mod_cast Finset.card_filter_le _ _
    calc (∑ x ∈ H₂, ((pinnedNonzeroDistSet x E).card : ℝ)) ≤ ∑ _x ∈ H₂, B :=
          Finset.sum_le_sum fun x hx ↦ le_of_not_ge (Finset.mem_filter.mp hx).2
      _ = (H₂.card : ℝ) * B := by simp
      _ ≤ n * B := mul_le_mul_of_nonneg_right hH₂_le hB_nonneg
  have htot_lt : (D : ℝ) < n ^ (5 / 3 : ℝ) / (4 * (K + 1)) := by
    have h2B : B * n + n * B = n ^ (5 / 3 : ℝ) / (4 * (K + 1)) := by
      rw [mul_comm n B, hn53_eq]
      field_simp [hK1_pos.ne']
      ring
    linarith
  linarith

/-- Amplified arbitrary-field two-set pinned nonzero distance bound: under $4 \le |E| = |H|$ and
isotropic-line cap $M < |E| / 8$, at least half of the points $x \in H$ (`|H| / 2 \le |H'|`)
determine at least $|E|^{2/3} / (16 (\mathrm{murphyConst} + 1))$ pinned nonzero distances to
$E$. -/
theorem lemma_2_5_amplified.{u} {F : Type u} [Field F] [DecidableEq F]
    (E H : Finset (F × F)) (hEH : E.card = H.card) (hn : 4 ≤ E.card)
    (hchar : ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ))
    {M : ℝ} (hM_lt : M < (E.card : ℝ) / 8)
    (hiso : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
      ((E.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M) :
    ∃ H' ⊆ H, (H.card : ℝ) / 2 ≤ (H'.card : ℝ) ∧
      ∀ x ∈ H',
        (E.card : ℝ) ^ (2 / 3 : ℝ) / (16 * (murphyConst.{u} + 1)) ≤
          ((pinnedNonzeroDistSet x E).card : ℝ) := by
  let n : ℝ := (E.card : ℝ)
  let K : ℝ := murphyConst.{u}
  have hK4 : 4 ≤ K := four_le_murphyConst.{u}
  have hK1_pos : 0 < K + 1 := by linarith
  have h8K1_pos : 0 < 8 * (K + 1) := by linarith
  have hn4 : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  let B : ℝ := n ^ (2 / 3 : ℝ) / (16 * (K + 1))
  let H' := H.filter fun x ↦ B ≤ ((pinnedNonzeroDistSet x E).card : ℝ)
  refine ⟨H', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  by_contra hlt
  push Not at hlt
  let H_bad := H \ H'
  have hpart_card : H_bad.card + H'.card = H.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hH_card : (H.card : ℝ) = n := by dsimp only [n]; exact_mod_cast hEH.symm
  have hm_gt : n / 2 < (H_bad.card : ℝ) := by
    have hcast : (H_bad.card : ℝ) + (H'.card : ℝ) = n := by
      rw [← hH_card]; exact_mod_cast hpart_card
    linarith
  have hm_ge2 : 2 ≤ H_bad.card := by
    have h2_lt : (2 : ℝ) < (H_bad.card : ℝ) := by linarith
    exact_mod_cast h2_lt.le
  have hm_le_E : H_bad.card ≤ E.card := by
    rw [hEH]; exact Finset.card_le_card Finset.sdiff_subset
  obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hm_le_E
  have hE₀_char : ringChar F ≠ 0 → (E₀.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ) := by
    intro hc
    have hle : (E₀.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hE₀_sub
    exact hle.trans (hchar hc)
  have hM_lt_E₀ : M < (E₀.card : ℝ) / 4 := by
    have hM_lt_n : M < n / 8 := hM_lt
    rw [hE₀_card]
    linarith
  have hiso_E₀ : ∀ ℓ : AffineLine F, IsIsotropicLine ℓ →
      ((E₀.filter fun p ↦ ℓ.mem p).card : ℝ) ≤ M := by
    intro ℓ hℓ
    have hsub : (E₀.filter fun p ↦ ℓ.mem p) ⊆ (E.filter fun p ↦ ℓ.mem p) :=
      Finset.filter_subset_filter _ hE₀_sub
    have hle : ((E₀.filter fun p ↦ ℓ.mem p).card : ℝ) ≤
        ((E.filter fun p ↦ ℓ.mem p).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hiso ℓ hℓ)
  obtain ⟨H'', hH''_sub, hH''_card, hH''_dist⟩ :=
    lemma_2_5_arbitrary_field.{u} E₀ H_bad hE₀_card (hE₀_card ▸ hm_ge2) hE₀_char hM_lt_E₀ hiso_E₀
  have hE₀_pos : 0 < (E₀.card : ℝ) := by
    rw [hE₀_card]; linarith
  have hlo_pos : 0 < (E₀.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (K + 1)) :=
    div_pos (Real.rpow_pos_of_pos hE₀_pos _) h8K1_pos
  have hH''_pos : 0 < (H''.card : ℝ) := lt_of_lt_of_le hlo_pos hH''_card
  have hH''_ne : H''.Nonempty := Finset.card_pos.mp (by exact_mod_cast hH''_pos)
  obtain ⟨x, hx''⟩ := hH''_ne
  have hx_bad : x ∈ H_bad := hH''_sub hx''
  have hxH : x ∈ H := (Finset.mem_sdiff.mp hx_bad).1
  have hx_not : x ∉ H' := (Finset.mem_sdiff.mp hx_bad).2
  have h23_le : (n / 2) ^ (2 / 3 : ℝ) ≤ (E₀.card : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hE₀_card]
    exact Real.rpow_le_rpow (div_nonneg hn_pos.le (by norm_num)) hm_gt.le (by norm_num)
  have hhalf_rpow : n ^ (2 / 3 : ℝ) / 2 ≤ (n / 2) ^ (2 / 3 : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hrhs_nonneg : 0 ≤ (n / 2) ^ (2 / 3 : ℝ) * 2 :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hn_pos.le (by norm_num)) _) (by norm_num)
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hrhs_nonneg ?_
    have hlhs : (n ^ (2 / 3 : ℝ)) ^ 3 = n ^ 2 := by
      rw [← Real.rpow_natCast (n ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hn_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hrhs : ((n / 2) ^ (2 / 3 : ℝ) * 2) ^ 3 = 2 * n ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((n / 2) ^ (2 / 3 : ℝ)) 3,
        ← Real.rpow_mul (div_nonneg hn_pos.le (by norm_num)),
        show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg n]
  have hB_le : B ≤ (E₀.card : ℝ) ^ (2 / 3 : ℝ) / (8 * (K + 1)) := by
    have h1 : n ^ (2 / 3 : ℝ) / 2 ≤ (E₀.card : ℝ) ^ (2 / 3 : ℝ) := hhalf_rpow.trans h23_le
    have hBeq : B = (n ^ (2 / 3 : ℝ) / 2) / (8 * (K + 1)) := by
      dsimp only [B]
      field_simp [hK1_pos.ne']
      ring
    rw [hBeq]
    exact div_le_div_of_nonneg_right h1 h8K1_pos.le
  have hmono_dist : ((pinnedNonzeroDistSet x E₀).card : ℝ) ≤
      ((pinnedNonzeroDistSet x E).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (pinnedNonzeroDistSet_mono hE₀_sub)
  have hx_good : B ≤ ((pinnedNonzeroDistSet x E).card : ℝ) :=
    hB_le.trans ((hH''_dist x hx'').trans hmono_dist)
  exact hx_not (Finset.mem_filter.mpr ⟨hxH, hx_good⟩)

end ArbitraryFieldPinnedDistances

end Papers.arxiv_2203_10423

end
