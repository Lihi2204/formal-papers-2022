module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Pittet, Bogdan Stankov, "Coulhon
   Saloff-Coste isoperimetric inequalities for finitely generated groups", arXiv:2211.03227,
   https://arxiv.org/abs/2211.03227. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03227.MassTransport
public import Mathlib.Data.ZMod.Basic

/-!
# Equivalence of Coulhon–Saloff-Coste Inequalities and Følner Growth Lower Bounds

This module formalizes Sections 3.2, 4.3, and 4.4 (Proposition `equal`) of
*Coulhon Saloff-Coste isoperimetric inequalities for finitely generated groups*
(`arXiv:2211.03227`): the equivalence between Coulhon–Saloff-Coste isoperimetric inequalities
and ball-growth lower bounds on the Følner function, an explicit counterexample to the literal
`|S|^⌈ρ + c⌉` statement of Part 2 of Proposition `CS equivalent to Folner` when `1 ∉ S`, its
unconditional sharp repair with `|B_S(1)|^⌈ρ + c⌉` (recovering the exact `|S|^⌈ρ + c⌉` factor
whenever `1 ∈ S`), and the equality $C(G, S) = F(G, S)$ of optimal constants.

## Main declarations

- `Papers.«arxiv-2211.03227».cs_implies_folner`
- `Papers.«arxiv-2211.03227».folner_implies_cs_counterexample`
- `Papers.«arxiv-2211.03227».folner_implies_cs_repaired`
- `Papers.«arxiv-2211.03227».folner_implies_cs_of_one_mem`
- `Papers.«arxiv-2211.03227».cscConstSet_eq_folnerGrowthConstSet`
- `Papers.«arxiv-2211.03227».equal`

## Source correspondence

- `main.tex` §3.2 (line 255), §4.3 (lines 500–565), §4.4
  (lines 570–595):
  - `\label{CS equivalent to Folner}` Part 1 (lines 503–508): `cs_implies_folner`.
  - `\label{CS equivalent to Folner}` Part 2 (lines 509–516): disproved as written when `1 ∉ S`
    in `folner_implies_cs_counterexample`; repaired unconditionally with `|B_S(1)|^⌈ρ + c⌉` in
    `folner_implies_cs_repaired`, and recovered literally when `1 ∈ S` in
    `folner_implies_cs_of_one_mem`.
  - `\label{equal}` (line 255, proved lines 581–595): `equal`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2211_03227

section FolnerEquivalence

variable {G : Type*} [Group G]

/-- Part 1 of the Coulhon–Saloff-Coste / Følner equivalence: a Coulhon–Saloff-Coste inequality
with constants `c > 0` and `α ≥ 0` implies the ball-growth lower bound
`folnerFn S n ≥ |B_S(c * n - ρ)| / (1 + α)` for every `ρ > 0` and `n : ℕ`. -/
theorem cs_implies_folner {S : Finset G} {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hcs : ∀ Ω : Finset G, Ω.Nonempty →
      ENNReal.ofReal c /
          ((growthInverse S ((1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
        ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞))
    (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
      ((folnerFn S n : ℕ∞) : ℝ≥0∞) := by
  have h1α_pos : 0 < 1 + α := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hneg : c * ((0 : ℕ) : ℝ) - ρ < 0 := by
      rw [Nat.cast_zero, mul_zero, zero_sub]
      exact neg_lt_zero.mpr hρ
    rw [wordBallReal_of_neg hneg, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact zero_le
  · by_cases htop : folnerFn S n = ⊤
    · rw [htop, ENat.toENNReal_top]
      exact le_top
    · have hfin : folnerFn S n < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨Ω, hΩ, hfol_ineq, hfol_eq⟩ := exists_witness_eq_folnerFn S hfin
      rw [hfol_eq, ENat.toENNReal_coe]
      have hcard_ball :
          ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ) ≤ (1 + α) * (Ω.card : ℝ) := by
        by_cases hneg : c * (n : ℝ) - ρ < 0
        · rw [wordBallReal_of_neg hneg, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg h1α_pos.le (Nat.cast_nonneg _)
        · have hx0 : 0 ≤ c * (n : ℝ) - ρ := not_lt.mp hneg
          by_cases hgi_top : growthInverse S ((1 + α) * (Ω.card : ℝ)) = ⊤
          · rw [card_wordBallReal_of_nonneg hx0]
            exact growthInverse_eq_top_iff.mp hgi_top _
          · have hgi_fin : growthInverse S ((1 + α) * (Ω.card : ℝ)) < ⊤ :=
              lt_top_iff_ne_top.mpr hgi_top
            obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hgi_top
            have hv1 : 1 ≤ (1 + α) * (Ω.card : ℝ) :=
              one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hΩ.card_pos)
            have hr_pos_enat : 0 < (r : ℕ∞) := by
              rw [hr_eq]
              exact growthInverse_pos_of_one_le S hv1
            have hr_pos : 0 < r := by exact_mod_cast hr_pos_enat
            have hcs_Ω := hcs Ω hΩ
            rw [← hr_eq, ENat.toENNReal_coe] at hcs_Ω
            have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
            have hΩ_real_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
            have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            have hrhs_netop : ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) ≠ ⊤ :=
              ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr hΩ.card_pos.ne')
            have htoReal := ENNReal.toReal_mono hrhs_netop hcs_Ω
            rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le,
              ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htoReal
            have hbd_le : ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) ≤ 1 / (n : ℝ) := by
              rw [div_le_div_iff₀ hΩ_real_pos hn_real_pos, one_mul, mul_comm]
              exact hfol_ineq
            have hdiv_le : c / (r : ℝ) ≤ 1 / (n : ℝ) := htoReal.trans hbd_le
            have hcn_le : c * (n : ℝ) ≤ (r : ℝ) := by
              rw [div_le_div_iff₀ hr_real_pos hn_real_pos, one_mul] at hdiv_le
              exact hdiv_le
            have hlt_r :
                c * (n : ℝ) - ρ < ((growthInverse S ((1 + α) * (Ω.card : ℝ))).toNat : ℝ) := by
              rw [← hr_eq, ENat.toNat_natCast]
              linarith
            exact card_wordBallReal_le_of_lt_growthInverse hgi_fin hx0 hlt_r
      have hcard_enn :
          ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) ≤
            ENNReal.ofReal (1 + α) * (Ω.card : ℝ≥0∞) := by
        calc
          ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞)
              = ENNReal.ofReal ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ) := by
                rw [ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((1 + α) * (Ω.card : ℝ)) := ENNReal.ofReal_le_ofReal hcard_ball
          _ = ENNReal.ofReal (1 + α) * ENNReal.ofReal (Ω.card : ℝ) :=
              ENNReal.ofReal_mul h1α_pos.le
          _ = ENNReal.ofReal (1 + α) * (Ω.card : ℝ≥0∞) := by
              rw [ENNReal.ofReal_natCast]
      exact ENNReal.div_le_of_le_mul' hcard_enn

/-- Counterexample refuting the literal `|S|^⌈ρ + c⌉` formulation of Part 2 of Proposition
`CS equivalent to Folner`: on `G = Multiplicative (ZMod 2)` with `S = {Multiplicative.ofAdd 1}`,
`c = 2`, `α = 0`, and `ρ = 2`, the Følner growth bound holds for all `n : ℕ`, while at
`Ω = {1}` we have `|S|^⌈ρ + c⌉ = 1`, `growthInverse S 1 = 1`, `LHS = 2`, and `RHS = 1`. -/
theorem folner_implies_cs_counterexample :
    let S : Finset (Multiplicative (ZMod 2)) := {Multiplicative.ofAdd 1}
    let c : ℝ := 2
    let α : ℝ := 0
    let ρ : ℝ := 2
    let Ω : Finset (Multiplicative (ZMod 2)) := {1}
    Group.IsSymmetricGeneratingSet (S : Set (Multiplicative (ZMod 2))) ∧
    S.Nonempty ∧
    0 < c ∧ 0 ≤ α ∧ 0 ≤ ρ ∧
    (∀ n : ℕ, ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
      ((folnerFn S n : ℕ∞) : ℝ≥0∞)) ∧
    Ω.Nonempty ∧
    ¬ (ENNReal.ofReal c /
        ((growthInverse S ((S.card : ℝ) ^ ⌈ρ + c⌉₊ * (1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
      ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞)) := by
  intro S c α ρ Ω
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have ha_ne : a ≠ 1 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)
    revert h1
    decide
  have ha_inv : a⁻¹ = a := by
    change (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2)
    rw [← ofAdd_neg]
    congr 1
  have hG_cases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = a := by
    intro x
    have hz : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
      have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      exact this (Multiplicative.toAdd x)
    rcases hz with h0 | h1
    · exact Or.inl (by rw [← ofAdd_toAdd x, h0, ofAdd_zero])
    · exact Or.inr (by rw [← ofAdd_toAdd x, h1])
  have hS_symm : Group.IsSymmetricGeneratingSet (S : Set (Multiplicative (ZMod 2))) := by
    refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · ext x
      simp only [Set.mem_inv, Finset.coe_singleton, Set.mem_singleton_iff, S]
      exact ⟨fun h ↦ by rw [← inv_inv x, h, ha_inv], fun h ↦ by rw [h, ha_inv]⟩
    · rcases hG_cases x with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp [S, a])
  have hS_ne : S.Nonempty := Finset.singleton_nonempty a
  have hfol_bound : ∀ n : ℕ,
      ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
        ((folnerFn S n : ℕ∞) : ℝ≥0∞) := by
    intro n
    have h1α : ENNReal.ofReal (1 + α) = 1 := by simp [α]
    rw [h1α, div_one]
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
      have hneg : c * ((0 : ℕ) : ℝ) - ρ < 0 := by norm_num [c, ρ]
      rw [wordBallReal_of_neg hneg, Finset.card_empty, Nat.cast_zero]
      exact zero_le
    · have hzero : c * ((1 : ℕ) : ℝ) - ρ = 0 := by norm_num [c, ρ]
      rw [hzero, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, card_wordBallReal_natCast,
        Group.wordGrowth_zero, Nat.cast_one, folnerFn_one]
      simp
    · have hcard_le : (wordBallReal S (c * (n : ℝ) - ρ)).card ≤ 2 := by
        have hsub : wordBallReal S (c * (n : ℝ) - ρ) ⊆ ({1, a} : Finset _) := by
          intro x _
          rcases hG_cases x with rfl | rfl <;> simp
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hfol_ge : (2 : ℕ∞) ≤ folnerFn S n := by
        rw [folnerFn_def]
        refine le_sInf ?_
        rintro _ ⟨Ω', ⟨hΩ'_ne, hΩ'_le⟩, rfl⟩
        dsimp only
        norm_cast
        by_contra! hlt
        have hΩ'_pos : 0 < Ω'.card := hΩ'_ne.card_pos
        have hcard1 : Ω'.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hxa : x * a ∉ ({x} : Finset (Multiplicative (ZMod 2))) := by
          simp only [Finset.mem_singleton, mul_eq_left]
          exact ha_ne
        have hx_bd : x ∈ innerBoundary S ({x} : Finset (Multiplicative (ZMod 2))) :=
          mem_innerBoundary_iff.mpr ⟨Finset.mem_singleton_self x, a, Finset.mem_singleton_self a,
            hxa⟩
        have hbd_ge1 : (1 : ℝ) ≤
            ((innerBoundary S ({x} : Finset (Multiplicative (ZMod 2)))).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨x, hx_bd⟩
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [Finset.card_singleton, Nat.cast_one] at hΩ'_le
        nlinarith
      calc
        ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) := by
          exact_mod_cast hcard_le
        _ = ((2 : ℕ∞) : ℝ≥0∞) := by simp
        _ ≤ ((folnerFn S n : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hfol_ge
  refine ⟨hS_symm, hS_ne, by norm_num [c], by norm_num [α], by norm_num [ρ], hfol_bound,
    Finset.singleton_nonempty 1, ?_⟩
  have hS_card : S.card = 1 := Finset.card_singleton a
  have hΩ_card : Ω.card = 1 := Finset.card_singleton 1
  have harg : (S.card : ℝ) ^ ⌈ρ + c⌉₊ * (1 + α) * (Ω.card : ℝ) = 1 := by
    simp [hS_card, hΩ_card, α]
  have hgi : growthInverse S 1 = (1 : ℕ∞) := by
    refine growthInverse_eq_coe_iff.mpr ⟨?_, fun k hk ↦ ?_⟩
    · have hsub : ({1, a} : Finset (Multiplicative (ZMod 2))) ⊆ Group.wordBall S 1 := by
        intro x hx
        rw [Group.wordBall_one, Group.mem_symmUnitFinset_iff]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inr (Or.inr rfl)
        · rw [Finset.mem_singleton] at hx'
          subst hx'
          exact Or.inl (Finset.mem_singleton_self a)
      have hcard2 : 2 ≤ Group.wordGrowth S 1 := by
        rw [← Group.card_wordBall]
        have hpair : ({1, a} : Finset (Multiplicative (ZMod 2))).card = 2 :=
          Finset.card_pair ha_ne.symm
        exact hpair.symm.le.trans (Finset.card_le_card hsub)
      exact_mod_cast (by omega : 1 < Group.wordGrowth S 1)
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      rw [Group.wordGrowth_zero, Nat.cast_one]
  have hbd_le : (innerBoundary S Ω).card ≤ 1 :=
    (Finset.card_le_card (innerBoundary_subset S Ω)).trans_eq hΩ_card
  rw [harg, hgi, ENat.toENNReal_one, div_one, hΩ_card, Nat.cast_one, div_one]
  intro hle
  have h2_le_1 : (2 : ℝ≥0∞) ≤ 1 := by
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal c := by norm_num [c]
      _ ≤ ((innerBoundary S Ω).card : ℝ≥0∞) := hle
      _ ≤ 1 := by exact_mod_cast hbd_le
  norm_num at h2_le_1

/-- Repaired Part 2 of the Coulhon–Saloff-Coste / Følner equivalence: a ball-growth lower bound
`folnerFn S n ≥ |B_S(c * n - ρ)| / (1 + α)` for `1 ≤ n` with `c > 0`, `α ≥ 0`, `ρ ≥ 0` implies
the Coulhon–Saloff-Coste inequality with multiplier `(Group.wordGrowth S 1) ^ ⌈ρ + c⌉₊`, valid
for every symmetric generating set `S` (including `1 ∉ S`, `S = ∅`, and finite `G`). -/
theorem folner_implies_cs_repaired {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {c α ρ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hfol : ∀ n : ℕ, 1 ≤ n →
      ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
        ((folnerFn S n : ℕ∞) : ℝ≥0∞)) :
    ∀ Ω : Finset G, Ω.Nonempty →
      ENNReal.ofReal c /
          ((growthInverse S
            ((Group.wordGrowth S 1 : ℝ) ^ ⌈ρ + c⌉₊ * (1 + α) * (Ω.card : ℝ)) : ℕ∞) :
            ℝ≥0∞) ≤
        ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) := by
  classical
  intro Ω hΩ
  let k : ℕ := ⌈ρ + c⌉₊
  let M : ℝ := (Group.wordGrowth S 1 : ℝ) ^ k * (1 + α) * (Ω.card : ℝ)
  have h1α_pos : 0 < 1 + α := by linarith
  have hw1_ge1 : (1 : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) := by
    exact_mod_cast Group.one_le_wordGrowth S 1
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hpow_ge1 : (1 : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) ^ k :=
    hw1_ge1.trans (le_self_pow₀ hw1_ge1 hk_pos.ne')
  by_cases hbd_empty : innerBoundary S Ω = ∅
  · have htop : growthInverse S M = ⊤ := by
      rw [growthInverse_eq_top_iff]
      intro r
      have hall : ∀ g : G, g ∈ Ω :=
        univ_subset_of_innerBoundary_eq_empty hS.closure_eq_top hS.inv_eq hΩ hbd_empty
      have hsub : Group.wordBall S r ⊆ Ω := fun g _ ↦ hall g
      have hcard_le : (Group.wordGrowth S r : ℝ) ≤ (Ω.card : ℝ) := by
        rw [← Group.card_wordBall]
        exact_mod_cast Finset.card_le_card hsub
      have hfac_ge1 : (1 : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) ^ k * (1 + α) :=
        one_le_mul_of_one_le_of_one_le hpow_ge1 (by linarith)
      calc
        (Group.wordGrowth S r : ℝ) ≤ (Ω.card : ℝ) := hcard_le
        _ = 1 * (Ω.card : ℝ) := (one_mul _).symm
        _ ≤ ((Group.wordGrowth S 1 : ℝ) ^ k * (1 + α)) * (Ω.card : ℝ) :=
            mul_le_mul_of_nonneg_right hfac_ge1 (Nat.cast_nonneg _)
        _ = M := rfl
    rw [htop, ENat.toENNReal_top, ENNReal.div_top]
    exact zero_le
  · have hbd : (innerBoundary S Ω).Nonempty := Finset.nonempty_iff_ne_empty.mpr hbd_empty
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hbd
      obtain ⟨_, s, hs, _⟩ := mem_innerBoundary_iff.mp hx
      exact ⟨s, hs⟩
    obtain ⟨n, hn1, _, hlt, hfol_le⟩ := exists_nat_folnerFn_le_card S hΩ hbd
    have hball_le_fol :
        ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ) ≤ (1 + α) * (Ω.card : ℝ) := by
      have h1 : ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
          (Ω.card : ℝ≥0∞) :=
        (hfol n hn1).trans (ENat.toENNReal_mono hfol_le)
      have h2 : ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) ≤
          (Ω.card : ℝ≥0∞) * ENNReal.ofReal (1 + α) :=
        (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr h1α_pos))
          (Or.inl ENNReal.ofReal_ne_top)).mp h1
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h2
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal h1α_pos.le, mul_comm (Ω.card : ℝ)] at htoReal
      exact htoReal
    by_cases hgi_top : growthInverse S M = ⊤
    · simp only [k, M] at hgi_top
      rw [hgi_top, ENat.toENNReal_top, ENNReal.div_top]
      exact zero_le
    · have hgi_fin : growthInverse S M < ⊤ := lt_top_iff_ne_top.mpr hgi_top
      have hc_next_le : c * ((n : ℝ) + 1) ≤ ((growthInverse S M).toNat : ℝ) := by
        by_cases hcase : 1 ≤ c * (n : ℝ) - ρ
        · have hk_bound : c * ((n : ℝ) + 1) ≤ (c * (n : ℝ) - ρ) + (k : ℝ) := by
            have hk_ge : ρ + c ≤ (k : ℝ) := Nat.le_ceil _
            linarith
          have hpow_mul := card_wordBallReal_le_pow_mul hS hSne hcase hk_bound
          have hS_le : S.card ≤ Group.wordGrowth S 1 := by
            rw [← Group.card_wordBall, Group.wordBall_one]
            exact Finset.card_le_card (Group.subset_symmUnitFinset S)
          have hpow_le : (S.card : ℝ) ^ k ≤ (Group.wordGrowth S 1 : ℝ) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hS_le) k
          have hball_next_le : ((wordBallReal S (c * ((n : ℝ) + 1))).card : ℝ) ≤ M := by
            calc
              ((wordBallReal S (c * ((n : ℝ) + 1))).card : ℝ)
                  ≤ (S.card : ℝ) ^ k * ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ) := by
                    exact_mod_cast hpow_mul
              _ ≤ (Group.wordGrowth S 1 : ℝ) ^ k * ((1 + α) * (Ω.card : ℝ)) :=
                  mul_le_mul hpow_le hball_le_fol (Nat.cast_nonneg _) (by positivity)
              _ = M := by simp only [M, mul_assoc]
          exact le_growthInverse_of_card_wordBallReal_le hgi_fin hball_next_le
        · have hlt1 : c * (n : ℝ) - ρ < 1 := not_le.mp hcase
          have hfac_ge1 : (1 : ℝ) ≤ (1 + α) * (Ω.card : ℝ) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hΩ.card_pos)
          have hball_k_le : (Group.wordGrowth S k : ℝ) ≤ M := by
            have hle_pow : (Group.wordGrowth S k : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) ^ k := by
              exact_mod_cast Group.wordGrowth_le_pow S k
            calc
              (Group.wordGrowth S k : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) ^ k := hle_pow
              _ = (Group.wordGrowth S 1 : ℝ) ^ k * 1 := (mul_one _).symm
              _ ≤ (Group.wordGrowth S 1 : ℝ) ^ k * ((1 + α) * (Ω.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)
              _ = M := by simp only [M, mul_assoc]
          obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hgi_top
          have hr_gt : M < (Group.wordGrowth S r : ℝ) := lt_wordGrowth_of_growthInverse_eq hr.symm
          have hk_lt_r : k < r := by
            by_contra! hrk
            have hle : (Group.wordGrowth S r : ℝ) ≤ (Group.wordGrowth S k : ℝ) := by
              exact_mod_cast Group.wordGrowth_mono hrk
            linarith
          have hk1_le : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hk_lt_r
          have hk_ge : ρ + c ≤ (k : ℝ) := Nat.le_ceil _
          rw [← hr, ENat.toNat_natCast]
          linarith
      have hc_next_pos : 0 < c * ((n : ℝ) + 1) := by positivity
      have hr_nat_pos : 0 < (growthInverse S M).toNat := by
        exact_mod_cast hc_next_pos.trans_le hc_next_le
      have hmul_real :
          c * (Ω.card : ℝ) ≤
            ((growthInverse S M).toNat : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
        have hlt' : (Ω.card : ℝ) < ((n : ℝ) + 1) * ((innerBoundary S Ω).card : ℝ) := by
          simpa using hlt
        have h1 : c * (Ω.card : ℝ) < (c * ((n : ℝ) + 1)) * ((innerBoundary S Ω).card : ℝ) := by
          calc
            c * (Ω.card : ℝ) < c * (((n : ℝ) + 1) * ((innerBoundary S Ω).card : ℝ)) :=
                mul_lt_mul_of_pos_left hlt' hc
            _ = (c * ((n : ℝ) + 1)) * ((innerBoundary S Ω).card : ℝ) := by ring
        have h2 : (c * ((n : ℝ) + 1)) * ((innerBoundary S Ω).card : ℝ) ≤
            ((growthInverse S M).toNat : ℝ) * ((innerBoundary S Ω).card : ℝ) :=
          mul_le_mul_of_nonneg_right hc_next_le (Nat.cast_nonneg _)
        exact (h1.trans_le h2).le
      have hmul_enn :
          ENNReal.ofReal c * (Ω.card : ℝ≥0∞) ≤
            ((growthInverse S M).toNat : ℝ≥0∞) * ((innerBoundary S Ω).card : ℝ≥0∞) := by
        calc
          ENNReal.ofReal c * (Ω.card : ℝ≥0∞)
              = ENNReal.ofReal (c * (Ω.card : ℝ)) := by
                rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (((growthInverse S M).toNat : ℝ) * ((innerBoundary S Ω).card : ℝ)) :=
              ENNReal.ofReal_le_ofReal hmul_real
          _ = ((growthInverse S M).toNat : ℝ≥0∞) * ((innerBoundary S Ω).card : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
                ENNReal.ofReal_natCast]
      have hr_eq : ((growthInverse S M : ℕ∞) : ℝ≥0∞) = ((growthInverse S M).toNat : ℝ≥0∞) := by
        conv_lhs => rw [← ENat.natCast_toNat hgi_top, ENat.toENNReal_coe]
      simp only [k, M] at hr_eq hmul_enn hr_nat_pos
      rw [hr_eq]
      have hr_ne0 : ((growthInverse S M).toNat : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr hr_nat_pos.ne'
      have hΩ_ne0 : (Ω.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
      rw [ENNReal.div_le_iff_le_mul (Or.inl hr_ne0) (Or.inl (ENNReal.natCast_ne_top _))]
      rw [mul_comm (((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞)) _]
      rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hΩ_ne0) (Or.inl (ENNReal.natCast_ne_top _))).mpr
        hmul_enn

/-- When `1 ∈ S` (so that $B_S(1) = S$), Part 2 of the Coulhon–Saloff-Coste / Følner equivalence
holds literally with the exact multiplier `|S|^⌈ρ + c⌉₊`. -/
theorem folner_implies_cs_of_one_mem {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (h1 : (1 : G) ∈ S) {c α ρ : ℝ}
    (hc : 0 < c) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hfol : ∀ n : ℕ, 1 ≤ n →
      ((wordBallReal S (c * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
        ((folnerFn S n : ℕ∞) : ℝ≥0∞)) :
    ∀ Ω : Finset G, Ω.Nonempty →
      ENNReal.ofReal c /
          ((growthInverse S ((S.card : ℝ) ^ ⌈ρ + c⌉₊ * (1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
        ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) := by
  classical
  have hw1 : Group.wordGrowth S 1 = S.card := by
    rw [← Group.card_wordBall, Group.wordBall_one]
    congr 1
    ext x
    rw [Group.mem_symmUnitFinset_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ Or.inl hx⟩
    rcases hx with h | h | rfl
    · exact h
    · exact Finset.mem_coe.mp (by simpa only [inv_inv] using hS.inv_mem (Finset.mem_coe.mpr h))
    · exact h1
  simpa only [hw1] using folner_implies_cs_repaired hS hc hα hρ hfol

/-- Equality of the admissible constant sets $\mathcal{C}(G, S)$ and $\mathcal{F}(G, S)$ for any
finite symmetric generating set `S` of `G`. -/
theorem cscConstSet_eq_folnerGrowthConstSet {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    cscConstSet S = folnerGrowthConstSet S := by
  classical
  ext c
  constructor
  · intro hc_mem
    rw [cscConstSet_def] at hc_mem
    obtain ⟨hc_top, α, hα, hcs⟩ := hc_mem
    by_cases hc0 : c = 0
    · subst hc0
      exact zero_mem_folnerGrowthConstSet S
    · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
      have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top
      have hcs' : ∀ Ω : Finset G, Ω.Nonempty →
          ENNReal.ofReal c.toReal /
              ((growthInverse S ((1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
            ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) := by
        intro Ω hΩ
        rw [hc_eq]
        convert hcs Ω hΩ
      have hfol := cs_implies_folner hc_pos hα hcs' 1 one_pos
      rw [folnerGrowthConstSet_def]
      exact ⟨hc_top, α, 1, hα, zero_le_one, fun n _ ↦ hfol n⟩
  · intro hc_mem
    rw [folnerGrowthConstSet_def] at hc_mem
    obtain ⟨hc_top, α, ρ, hα, hρ, hfol_ge1⟩ := hc_mem
    by_cases hc0 : c = 0
    · subst hc0
      exact zero_mem_cscConstSet S
    · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
      have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top
      have hcs := folner_implies_cs_repaired hS hc_pos hα hρ hfol_ge1
      let α' : ℝ := (Group.wordGrowth S 1 : ℝ) ^ ⌈ρ + c.toReal⌉₊ * (1 + α) - 1
      have hw1_ge1 : (1 : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) := by
        exact_mod_cast Group.one_le_wordGrowth S 1
      have hfac_ge1 : (1 : ℝ) ≤ (Group.wordGrowth S 1 : ℝ) ^ ⌈ρ + c.toReal⌉₊ * (1 + α) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw1_ge1) (by linarith)
      have hα' : 0 ≤ α' := sub_nonneg.mpr hfac_ge1
      have h1α' : 1 + α' = (Group.wordGrowth S 1 : ℝ) ^ ⌈ρ + c.toReal⌉₊ * (1 + α) := by
        simp [α']
      rw [cscConstSet_def]
      refine ⟨hc_top, α', hα', fun Ω hΩ ↦ ?_⟩
      have hΩ' := hcs Ω hΩ
      rw [hc_eq, ← h1α'] at hΩ'
      convert hΩ'

/-- Equality of optimal constants $C(G, S) = F(G, S)$ for every finitely generated group `G`
with a finite symmetric generating set `S`. -/
theorem equal {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    optimalCSCConst S = optimalFolnerGrowthConst S := by
  rw [optimalCSCConst_def, optimalFolnerGrowthConst_def,
    cscConstSet_eq_folnerGrowthConstSet hS]

end FolnerEquivalence

end Papers.arxiv_2211_03227
