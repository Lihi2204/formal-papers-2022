module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.Preliminaries

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2206_00618.ConvexSeparation

/-!
# Global Minima Characterization for General QCQP via Generalized S-Lemma

Characterization of global minimizers for general quadratically constrained quadratic programming
(QCQP) problems under convexity of the epigraph-like image set `Ω₀`:

1. **Image set `omegaSet`**: `omegaSet f = {y : ι → ℝ | ∃ x : n → ℝ, ∀ k, (f k).eval x < y k}`,
   equivalent to `Set.range (fun x k ↦ (f k).eval x) + {u | ∀ k, 0 < u k}` (i.e.
   `{(f₀(x), …, fₘ(x)) | x ∈ ℝⁿ} + int ℝ₊^{m+1}`), together with open-set and convexity API.
2. **Generalized S-Lemma under convexity of `Ω₀`** (Theorem 6): if `omegaSet f` is convex, then
   `GenSAlternative f`, i.e., exactly one of `∃ x, ∀ k, (f k).eval x < 0` or
   `∃ γ ≥ 0, γ ≠ 0 ∧ ∀ x, 0 ≤ ∑ k, γ k * (f k).eval x` holds
   (`generalized_sLemma_of_convex_omegaSet`).
3. **Fritz-John and KKT optimality conditions for general QCQP** (Theorem 7):
   - `QCQP.IsFritzJohn` and `QCQP.IsKKT` (matching standard KKT and the paper's proof,
     multipliers satisfy `γ ≥ 0` rather than requiring `γ ≠ 0`; see
     `Papers/arxiv_2206_00618/README.md` (`## Formalization Notes`) for a concrete counterexample
     showing why `γ ∈ ℝ₊^m \ {0}` fails at an unconstrained interior minimizer).
   - Necessary Fritz-John conditions under convexity of `omegaSet`
     (`QCQP.exists_isFritzJohn_of_isGlobalMin`).
   - Necessary KKT conditions under convexity of `omegaSet` and Slater strict feasibility
     (`QCQP.exists_isKKT_of_isGlobalMin`).
   - Sufficient KKT conditions for global optimality of a feasible point
     (`QCQP.isGlobalMin_of_isKKT`), and the full equivalence (`QCQP.isGlobalMin_iff_exists_isKKT`).
   - Counterexample demonstrating that `γ = 0` is unavoidable in the necessary KKT condition when
     an unconstrained global minimizer lies strictly inside the feasible set
     (`exists_qcqp_globalMin_unique_zero_kkt_multiplier`), and an unconditional non-degenerate
     active-KKT witness (`exists_qcqp_kkt_active_witness`).

## Main declarations

- `Papers.arxiv_2206_00618.posOrthantInt`, `Papers.arxiv_2206_00618.omegaSet`,
  `Papers.arxiv_2206_00618.omegaSet_eq_range_add_posOrthantInt`,
  `Papers.arxiv_2206_00618.isOpen_omegaSet`, `Papers.arxiv_2206_00618.omegaSet_nonempty`.
- `Papers.arxiv_2206_00618.generalized_sLemma_of_convex_omegaSet`.
- `Papers.arxiv_2206_00618.QCQP.augmentedFuncs`, `Papers.arxiv_2206_00618.QCQP.omegaZero`,
  `Papers.arxiv_2206_00618.QCQP.IsFritzJohn`, `Papers.arxiv_2206_00618.QCQP.IsKKT`,
  `Papers.arxiv_2206_00618.QCQP.exists_isFritzJohn_of_isGlobalMin`,
  `Papers.arxiv_2206_00618.QCQP.exists_isKKT_of_isGlobalMin`,
  `Papers.arxiv_2206_00618.QCQP.isGlobalMin_of_isKKT`,
  `Papers.arxiv_2206_00618.QCQP.isGlobalMin_iff_exists_isKKT`.
- `Papers.arxiv_2206_00618.exists_qcqp_globalMin_unique_zero_kkt_multiplier`,
  `Papers.arxiv_2206_00618.exists_qcqp_kkt_active_witness`.

## Source correspondence

`BednarczukBruccola.tex` (`arXiv:2206.00618v1`), Section 3:
- `\eqref{omega}`, `\label{omegaconv}` (Assumption 3): `omegaSet`, `QCQP.omegaZero`.
- `\label{opSlemma}` (Theorem 6): `generalized_sLemma_of_convex_omegaSet`.
- `\eqref{fritzjohn}`, `\eqref{kkt}`, `\label{globalminchar}` (Theorem 7): `QCQP.IsFritzJohn`,
  `QCQP.IsKKT`, `QCQP.exists_isFritzJohn_of_isGlobalMin`, `QCQP.exists_isKKT_of_isGlobalMin`,
  `QCQP.isGlobalMin_of_isKKT`, `QCQP.isGlobalMin_iff_exists_isKKT`.

## Formalization notes

In Theorem 7 (`\label{globalminchar}`, line 471), the necessary KKT statement requires
`γ ∈ ℝ₊^m \ {0}`, which fails when the global minimizer lies in the interior of the feasible set
(forcing `γ = 0` by complementary slackness); see `Papers/arxiv_2206_00618/README.md`
(`## Formalization Notes`) and `exists_qcqp_globalMin_unique_zero_kkt_multiplier`. In addition,
the stated sufficient direction requires `γ ≥ 0` without needing Slater's condition or `γ ≠ 0`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2206_00618

/-! ### The Image Set `Ω₀` and Generalized S-Lemma -/

section PosOrthant

/-- The open positive orthant `int ℝ₊^ι = {u : ι → ℝ | ∀ k, 0 < u k}`. -/
@[expose]
def posOrthantInt (ι : Type*) : Set (ι → ℝ) :=
  {u : ι → ℝ | ∀ k : ι, 0 < u k}

/-- Definitional unfolding of `posOrthantInt`. -/
lemma posOrthantInt_def (ι : Type*) :
    posOrthantInt ι = {u : ι → ℝ | ∀ k : ι, 0 < u k} :=
  rfl

/-- Membership characterization for `posOrthantInt`. -/
@[simp, grind =]
lemma mem_posOrthantInt_iff {ι : Type*} {u : ι → ℝ} :
    u ∈ posOrthantInt ι ↔ ∀ k : ι, 0 < u k :=
  Iff.rfl

/-- `posOrthantInt ι` is open in `ι → ℝ` when `ι` is finite. -/
lemma isOpen_posOrthantInt (ι : Type*) [Finite ι] : IsOpen (posOrthantInt ι) := by
  have h : posOrthantInt ι = ⋂ k : ι, {u : ι → ℝ | 0 < u k} := by ext u; simp
  rw [h]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k)

/-- `posOrthantInt ι` is convex. -/
lemma convex_posOrthantInt (ι : Type*) : Convex ℝ (posOrthantInt ι) := by
  intro u hu v hv a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_eq : b = 1 := by linarith
    rw [hb_eq, zero_mul, zero_add, one_mul]
    exact hv k
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hu k)) (mul_nonneg hb (le_of_lt (hv k)))

/-- `posOrthantInt ι` is nonempty (contains `fun _ ↦ 1`). -/
lemma posOrthantInt_nonempty (ι : Type*) : (posOrthantInt ι).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- `posOrthantInt ι` equals the topological interior of the closed nonnegative orthant
`{u : ι → ℝ | ∀ k, 0 ≤ u k}` when `ι` is finite. -/
lemma posOrthantInt_eq_interior_nonneg (ι : Type*) [Finite ι] :
    posOrthantInt ι = interior {u : ι → ℝ | ∀ k : ι, 0 ≤ u k} := by
  classical
  have := Fintype.ofFinite ι
  apply Subset.antisymm
  · exact interior_maximal (fun u hu k ↦ le_of_lt (hu k)) (isOpen_posOrthantInt ι)
  · intro u hu k
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    have hmem : Function.update u k (u k - r / 2) ∈ {v : ι → ℝ | ∀ j, 0 ≤ v j} := by
      refine interior_subset (hr ?_)
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
      intro j
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hr_pos)]
        linarith
      · rw [Function.update_of_ne hj, dist_self]
        exact hr_pos
    have hk := hmem k
    rw [Function.update_self] at hk
    linarith

end PosOrthant

section OmegaSet

variable {n ι : Type*} [Fintype n]

/-- The epigraph-like quadratic image set
`Ω₀(f) = {y : ι → ℝ | ∃ x : n → ℝ, ∀ k, (f k).eval x < y k}`,
equal to `{(f_k(x))_k | x ∈ ℝⁿ} + int ℝ₊^ι`. -/
@[expose]
def omegaSet (f : ι → QuadFunc n) : Set (ι → ℝ) :=
  {y : ι → ℝ | ∃ x : n → ℝ, ∀ k : ι, (f k).eval x < y k}

/-- Definitional unfolding of `omegaSet`. -/
lemma omegaSet_def (f : ι → QuadFunc n) :
    omegaSet f = {y : ι → ℝ | ∃ x : n → ℝ, ∀ k : ι, (f k).eval x < y k} :=
  rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
lemma mem_omegaSet_iff (f : ι → QuadFunc n) {y : ι → ℝ} :
    y ∈ omegaSet f ↔ ∃ x : n → ℝ, ∀ k : ι, (f k).eval x < y k :=
  Iff.rfl

/-- Equivalence with the Minkowski sum representation
`Set.range (fun x k ↦ (f k).eval x) + posOrthantInt ι` from `\eqref{omega}`. -/
theorem omegaSet_eq_range_add_posOrthantInt (f : ι → QuadFunc n) :
    omegaSet f = Set.range (fun x : n → ℝ ↦ fun k : ι ↦ (f k).eval x) + posOrthantInt ι := by
  ext y
  simp only [mem_omegaSet_iff, Set.mem_add, Set.mem_range, mem_posOrthantInt_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun k ↦ (f k).eval x, ⟨x, rfl⟩, fun k ↦ y k - (f k).eval x,
      fun k ↦ sub_pos.mpr (hx k), ?_⟩
    ext k
    simp only [Pi.add_apply]
    ring
  · rintro ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩
    exact ⟨x, fun k ↦ by simpa using lt_add_of_pos_right ((f k).eval x) (hu k)⟩

/-- `omegaSet f` is open in `ι → ℝ` when `ι` is finite. -/
lemma isOpen_omegaSet [Finite ι] (f : ι → QuadFunc n) : IsOpen (omegaSet f) := by
  rw [omegaSet_eq_range_add_posOrthantInt]
  exact (isOpen_posOrthantInt ι).add_left

/-- `omegaSet f` is nonempty. -/
lemma omegaSet_nonempty (f : ι → QuadFunc n) : (omegaSet f).Nonempty :=
  ⟨fun k ↦ (f k).eval 0 + 1, 0, fun _ ↦ lt_add_one _⟩

variable [Fintype ι]

/-- Helper: if `∀ k, 0 ≤ γ k`, `γ ≠ 0`, and `∀ k, h k < 0`, then `∑ k, γ k * h k < 0`. -/
private lemma sum_mul_neg_of_nonneg_ne_zero {γ h : ι → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_ne : γ ≠ 0)
    (hh : ∀ k, h k < 0) :
    ∑ k : ι, γ k * h k < 0 := by
  have hex : ∃ k₀ : ι, 0 < γ k₀ := by
    by_contra! hle
    apply hγ_ne
    ext k
    exact le_antisymm (hle k) (hγ_nn k)
  obtain ⟨k₀, hk₀⟩ := hex
  have hpos : 0 < ∑ k : ι, -(γ k * h k) :=
    Finset.sum_pos'
      (fun k _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (le_of_lt (hh k))))
      ⟨k₀, Finset.mem_univ _, neg_pos.mpr (mul_neg_of_pos_of_neg hk₀ (hh k₀))⟩
  rw [Finset.sum_neg_distrib] at hpos
  linarith

/-- **Generalized S-Lemma under convexity of `Ω₀`**:
if `omegaSet f` is convex, then `f` satisfies the generalized S-lemma alternative:
exactly one of `∃ x, ∀ k, (f k).eval x < 0` or
`∃ γ ≥ 0, γ ≠ 0 ∧ ∀ x, 0 ≤ ∑ k, γ k * (f k).eval x` holds. -/
theorem generalized_sLemma_of_convex_omegaSet (f : ι → QuadFunc n)
    (hconv : Convex ℝ (omegaSet f)) :
    GenSAlternative f := by
  classical
  by_cases h1 : ∃ x : n → ℝ, ∀ k : ι, (f k).eval x < 0
  · refine Or.inl ⟨h1, ?_⟩
    intro h2
    exact not_both_genSAlternative f ⟨h1, h2⟩
  · refine Or.inr ⟨?_, h1⟩
    -- Negated open positive orthant `N = -posOrthantInt ι` is disjoint from `omegaSet f`.
    let N : Set (ι → ℝ) := -posOrthantInt ι
    have hN_open : IsOpen N := (isOpen_posOrthantInt ι).neg
    have hN_conv : Convex ℝ N := (convex_posOrthantInt ι).neg
    have hN_ne : N.Nonempty := (posOrthantInt_nonempty ι).neg
    have hdisj : Disjoint (omegaSet f) N := by
      rw [Set.disjoint_left]
      rintro y ⟨x, hx⟩ hy
      have hy_neg : ∀ k : ι, y k < 0 := fun k ↦ by
        have hmem : -y ∈ posOrthantInt ι := Set.mem_neg.mp hy
        have hpos := hmem k
        change 0 < -y k at hpos
        linarith
      exact h1 ⟨x, fun k ↦ lt_trans (hx k) (hy_neg k)⟩
    have hint_disj : Disjoint (interior (omegaSet f)) (interior N) := by
      rw [(isOpen_omegaSet f).interior_eq, hN_open.interior_eq]
      exact hdisj
    have hsep := (exists_hyperplaneProperlySeparates_iff_disjoint_interior
      hconv hN_conv
      (by rw [(isOpen_omegaSet f).interior_eq]; exact omegaSet_nonempty f)
      (by rw [hN_open.interior_eq]; exact hN_ne)).mpr hint_disj
    obtain ⟨ℓ, α, ⟨hℓ_ne, hℓ_omega, hℓ_N⟩, _⟩ := hsep
    let γ : ι → ℝ := fun k ↦ -(ℓ (Pi.single k 1))
    have hℓ_eq : ∀ z : ι → ℝ, ℓ z = -(∑ k : ι, γ k * z k) := fun z ↦ by
      have hz : z = ∑ k : ι, z k • Pi.single k (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul, γ]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hγ_ne : γ ≠ 0 := by
      intro h0
      apply hℓ_ne
      ext z
      have hcomp := hℓ_eq (Pi.single z 1)
      rw [h0] at hcomp
      simpa using hcomp
    have hsum_ge_neg : ∀ y ∈ omegaSet f, ∀ u ∈ posOrthantInt ι,
        ∑ k : ι, γ k * (-u k) ≤ ∑ k : ι, γ k * y k := by
      intro y hy u hu
      have h1' : ℓ y ≤ α := hℓ_omega y hy
      have h2' : α ≤ ℓ (-u) := hℓ_N (-u) (by simpa [N] using hu)
      rw [hℓ_eq y] at h1'
      rw [hℓ_eq (-u)] at h2'
      simp only [Pi.neg_apply] at h2'
      linarith
    have hγ_nn : ∀ k : ι, 0 ≤ γ k := by
      intro k
      by_contra! hneg
      obtain ⟨y₀, hy₀⟩ := omegaSet_nonempty f
      let M : ℝ := |∑ j : ι, γ j * y₀ j| + ∑ j : ι, |γ j| + 1
      let t : ℝ := M / (-γ k) + 1
      have ht_pos : 0 < t := by
        have : 0 < -γ k := neg_pos.mpr hneg
        have : 0 < M := by positivity
        positivity
      let u : ι → ℝ := Function.update (fun _ : ι ↦ (1 : ℝ)) k t
      have hu : u ∈ posOrthantInt ι := by
        intro j
        by_cases hj : j = k
        · subst hj; simpa [u] using ht_pos
        · simp [u, hj]
      have hineq := hsum_ge_neg y₀ hy₀ u hu
      have hlhs : ∑ j : ι, γ j * (-u j) =
          -(γ k * t) - ∑ j ∈ Finset.univ.erase k, γ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h1' : γ k * (-u k) = -(γ k * t) := by simp [u]
        have h2' : ∑ j ∈ Finset.univ.erase k, γ j * (-u j) =
            -(∑ j ∈ Finset.univ.erase k, γ j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ k := Finset.ne_of_mem_erase hj
          simp [u, hne]
        linarith
      have hbound : ∑ j ∈ Finset.univ.erase k, γ j ≤ ∑ j : ι, |γ j| := by
        calc ∑ j ∈ Finset.univ.erase k, γ j
            ≤ ∑ j ∈ Finset.univ.erase k, |γ j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
          _ ≤ ∑ j : ι, |γ j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun j _ _ ↦ abs_nonneg _)
      have hgt : -(γ k * t) = M + (-γ k) := by
        dsimp [t]
        have hne : -γ k ≠ 0 := ne_of_gt (neg_pos.mpr hneg)
        calc -(γ k * (M / -γ k + 1)) = (-γ k) * (M / -γ k) + (-γ k) := by ring
          _ = M + (-γ k) := by rw [mul_div_cancel₀ _ hne]
      have hy₀_le : ∑ j : ι, γ j * y₀ j ≤ |∑ j : ι, γ j * y₀ j| := le_abs_self _
      dsimp [M] at hgt
      linarith
    have hsum_pos : 0 < ∑ k : ι, γ k := by
      have hex : ∃ k₀ : ι, 0 < γ k₀ := by
        by_contra! hle
        apply hγ_ne
        ext k
        exact le_antisymm (hle k) (hγ_nn k)
      obtain ⟨k₀, hk₀⟩ := hex
      exact Finset.sum_pos' (fun k _ ↦ hγ_nn k) ⟨k₀, Finset.mem_univ _, hk₀⟩
    have hsum_omega : ∀ y ∈ omegaSet f, 0 ≤ ∑ k : ι, γ k * y k := by
      intro y hy
      by_contra! hlt
      let S : ℝ := ∑ k : ι, γ k
      let ε : ℝ := (-(∑ k : ι, γ k * y k)) / (2 * S)
      have hε_pos : 0 < ε := by
        have hnum : 0 < -(∑ k : ι, γ k * y k) := neg_pos.mpr hlt
        have hden : 0 < 2 * S := by dsimp [S]; linarith [hsum_pos]
        exact div_pos hnum hden
      have hineq := hsum_ge_neg y hy (fun _ ↦ ε) (fun _ ↦ hε_pos)
      have hcalc : ∑ k : ι, γ k * (-ε) = -(ε * S) := by
        simp only [S, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul]
        ring
      rw [hcalc] at hineq
      have hεS : ε * S = -(∑ k : ι, γ k * y k) / 2 := by
        dsimp [ε, S]
        have hSne : (∑ k : ι, γ k) ≠ 0 := ne_of_gt hsum_pos
        field_simp [hSne]
      linarith
    refine ⟨γ, hγ_nn, hγ_ne, fun x ↦ ?_⟩
    by_contra! hlt
    let S : ℝ := ∑ k : ι, γ k
    let δ : ℝ := (-(∑ k : ι, γ k * (f k).eval x)) / (2 * S)
    have hδ_pos : 0 < δ := by
      have hnum : 0 < -(∑ k : ι, γ k * (f k).eval x) := neg_pos.mpr hlt
      have hden : 0 < 2 * S := by dsimp [S]; linarith [hsum_pos]
      exact div_pos hnum hden
    have hy : (fun k : ι ↦ (f k).eval x + δ) ∈ omegaSet f :=
      ⟨x, fun k ↦ lt_add_of_pos_right _ hδ_pos⟩
    have hge := hsum_omega _ hy
    have hexpand : ∑ k : ι, γ k * ((f k).eval x + δ) =
        (∑ k : ι, γ k * (f k).eval x) + δ * S := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, mul_comm (∑ k : ι, γ k) δ]
    have hδS : δ * S = -(∑ k : ι, γ k * (f k).eval x) / 2 := by
      dsimp [δ, S]
      have hSne : (∑ k : ι, γ k) ≠ 0 := ne_of_gt hsum_pos
      field_simp [hSne]
    linarith

end OmegaSet

/-! ### Fritz-John and KKT Global Optimality Conditions for General QCQP -/

section GlobalMinChar

variable {n m : Type*}

/-- The augmented family of `m + 1` quadratic functionals `(f₀, f₁, …, fₘ)` indexed by `Option m`,
where `f₀(x) = J(x) - J(xStar)` and `f_k(x) = (P.con k).eval x`. -/
@[expose]
def QCQP.augmentedFuncs [Fintype n] (P : QCQP n m) (xStar : n → ℝ) : Option m → QuadFunc n
  | none => P.obj.subConst (P.obj.eval xStar)
  | some k => P.con k

/-- Evaluation of `QCQP.augmentedFuncs` at `none`. -/
@[simp, grind =]
lemma QCQP.augmentedFuncs_none [Fintype n] (P : QCQP n m) (xStar : n → ℝ) :
    P.augmentedFuncs xStar none = P.obj.subConst (P.obj.eval xStar) :=
  rfl

/-- Evaluation of `QCQP.augmentedFuncs` at `some k`. -/
@[simp, grind =]
lemma QCQP.augmentedFuncs_some [Fintype n] (P : QCQP n m) (xStar : n → ℝ) (k : m) :
    P.augmentedFuncs xStar (some k) = P.con k :=
  rfl

/-- The set `Ω₀ = {(J(x) - J(xStar), f₁(x), …, fₘ(x)) | x ∈ ℝⁿ} + int ℝ₊^{m+1}`. -/
@[expose]
def QCQP.omegaZero [Fintype n] (P : QCQP n m) (xStar : n → ℝ) : Set (Option m → ℝ) :=
  omegaSet (P.augmentedFuncs xStar)

/-- Definitional unfolding of `QCQP.omegaZero`. -/
lemma QCQP.omegaZero_def [Fintype n] (P : QCQP n m) (xStar : n → ℝ) :
    P.omegaZero xStar = omegaSet (P.augmentedFuncs xStar) :=
  rfl

/-- **Fritz-John conditions** `\eqref{fritzjohn}` for `P : QCQP n m` at `xStar` with multipliers
`(γ₀, γ) ∈ ℝ₊ × ℝ₊^m \ {0}`:
(i) `∇(γ₀ J + ∑ k, γ_k f_k)(xStar) = 0`;
(ii) `γ_k f_k(xStar) = 0` for all `k`;
(iii) `γ₀ A_J + ∑ k, γ_k A_k ⪰ 0`. -/
@[expose]
def QCQP.IsFritzJohn [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ)
    (γ₀ : ℝ) (γ : m → ℝ) : Prop :=
  0 ≤ γ₀ ∧ (∀ k : m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
    (γ₀ • P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
    (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
    (γ₀ • P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef

/-- Definitional unfolding of `QCQP.IsFritzJohn`. -/
lemma QCQP.isFritzJohn_def [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ)
    (γ₀ : ℝ) (γ : m → ℝ) :
    P.IsFritzJohn xStar γ₀ γ =
      (0 ≤ γ₀ ∧ (∀ k : m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
        (γ₀ • P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
        (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
        (γ₀ • P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef) :=
  rfl

/-- Characterization of `QCQP.IsFritzJohn`. -/
@[simp, grind =]
lemma QCQP.isFritzJohn_iff [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ)
    (γ₀ : ℝ) (γ : m → ℝ) :
    P.IsFritzJohn xStar γ₀ γ ↔
      0 ≤ γ₀ ∧ (∀ k : m, 0 ≤ γ k) ∧ (γ₀ ≠ 0 ∨ γ ≠ 0) ∧
        (γ₀ • P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
        (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
        (γ₀ • P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef :=
  Iff.rfl

/-- **KKT conditions** `\eqref{kkt}` for `P : QCQP n m` at `xStar` with nonnegative multipliers
`γ ∈ ℝ₊^m`:
(i) `∇(J + ∑ k, γ_k f_k)(xStar) = 0`;
(ii) `γ_k f_k(xStar) = 0` for all `k`;
(iii) `A_J + ∑ k, γ_k A_k ⪰ 0`. -/
@[expose]
def QCQP.IsKKT [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ) (γ : m → ℝ) : Prop :=
  (∀ k : m, 0 ≤ γ k) ∧
    (P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
    (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
    (P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef

/-- Definitional unfolding of `QCQP.IsKKT`. -/
lemma QCQP.isKKT_def [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKT xStar γ =
      ((∀ k : m, 0 ≤ γ k) ∧
        (P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
        (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
        (P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef) :=
  rfl

/-- Characterization of `QCQP.IsKKT`. -/
@[simp, grind =]
lemma QCQP.isKKT_iff [Fintype n] [Fintype m] (P : QCQP n m) (xStar : n → ℝ) (γ : m → ℝ) :
    P.IsKKT xStar γ ↔
      (∀ k : m, 0 ≤ γ k) ∧
        (P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar = 0) ∧
        (∀ k : m, γ k * (P.con k).eval xStar = 0) ∧
        (P.obj.quad + ∑ k : m, γ k • (P.con k).quad).PosSemidef :=
  Iff.rfl

/-- The Lagrangian quadratic functional `L(x, γ) = J(x) + ∑ k, γ_k f_k(x)` of a QCQP problem. -/
@[expose]
def QCQP.lagrangian [Fintype m] (P : QCQP n m) (γ : m → ℝ) : QuadFunc n :=
  P.obj.add (QuadFunc.linearComb γ P.con)

/-- Definitional unfolding of `QCQP.lagrangian`. -/
lemma QCQP.lagrangian_def [Fintype m] (P : QCQP n m) (γ : m → ℝ) :
    P.lagrangian γ = P.obj.add (QuadFunc.linearComb γ P.con) :=
  rfl

@[simp, grind =]
lemma QCQP.lagrangian_quad [Fintype m] (P : QCQP n m) (γ : m → ℝ) :
    (P.lagrangian γ).quad = P.obj.quad + ∑ k, γ k • (P.con k).quad := rfl

@[simp, grind =]
lemma QCQP.lagrangian_lin [Fintype m] (P : QCQP n m) (γ : m → ℝ) :
    (P.lagrangian γ).lin = P.obj.lin + ∑ k, γ k • (P.con k).lin := rfl

@[simp, grind =]
lemma QCQP.lagrangian_const [Fintype m] (P : QCQP n m) (γ : m → ℝ) :
    (P.lagrangian γ).const = P.obj.const + ∑ k, γ k * (P.con k).const := rfl

section

variable [Fintype n] [Fintype m]

/-- Evaluation of `QCQP.lagrangian`. -/
@[grind =]
lemma QCQP.lagrangian_eval (P : QCQP n m) (γ : m → ℝ) (x : n → ℝ) :
    (P.lagrangian γ).eval x = P.obj.eval x + ∑ k : m, γ k * (P.con k).eval x := by
  rw [QCQP.lagrangian_def, QuadFunc.add_eval, QuadFunc.linearComb_eval]

/-- Gradient of `QCQP.lagrangian`. -/
private lemma QCQP.lagrangian_grad (P : QCQP n m) (γ : m → ℝ) (x : n → ℝ) :
    (P.lagrangian γ).grad x = P.obj.grad x + ∑ k : m, γ k • (P.con k).grad x := by
  ext i
  simp only [QuadFunc.grad_apply, QCQP.lagrangian_quad, QCQP.lagrangian_lin,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.add_mulVec, Matrix.sum_mulVec,
    Matrix.smul_mulVec, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hobj : (2 * (P.obj.quad *ᵥ x + P.obj.lin)) i =
      2 * (P.obj.quad *ᵥ x) i + 2 * P.obj.lin i := by
    simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
  have hsum : ∑ k : m, γ k * (2 * ((P.con k).quad *ᵥ x + (P.con k).lin)) i =
      2 * (∑ k : m, γ k * ((P.con k).quad *ᵥ x) i) + 2 * (∑ k : m, γ k * (P.con k).lin i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
  rw [hobj, hsum]; ring

/-- **Necessity of Fritz-John conditions**:
if `xStar` is a global minimizer of `P : QCQP n m` and `P.omegaZero xStar` is convex, then
there exist `(γ₀, γ) ∈ ℝ₊ × ℝ₊^m \ {0}` satisfying `P.IsFritzJohn xStar γ₀ γ`. -/
theorem QCQP.exists_isFritzJohn_of_isGlobalMin (P : QCQP n m) {xStar : n → ℝ}
    (hmin : P.IsGlobalMin xStar) (hconv : Convex ℝ (P.omegaZero xStar)) :
    ∃ (γ₀ : ℝ) (γ : m → ℝ), P.IsFritzJohn xStar γ₀ γ := by
  have halt := generalized_sLemma_of_convex_omegaSet (P.augmentedFuncs xStar) hconv
  have hno : ¬ ∃ x : n → ℝ, ∀ o : Option m, (P.augmentedFuncs xStar o).eval x < 0 := by
    rintro ⟨x, hx⟩
    have hfeas : P.IsFeasible x := fun k ↦ le_of_lt (hx (some k))
    have h0 : P.obj.eval x - P.obj.eval xStar < 0 := by
      have hnone := hx none
      rw [QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hnone
      exact hnone
    linarith [hmin.2 x hfeas]
  have h2 : ∃ μ : Option m → ℝ,
      (∀ o, 0 ≤ μ o) ∧ μ ≠ 0 ∧
        ∀ x : n → ℝ, 0 ≤ ∑ o : Option m, μ o * (P.augmentedFuncs xStar o).eval x := by
    rcases halt with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 hno
    · exact h2
  obtain ⟨μ, hμ_nn, hμ_ne, hμ_sum⟩ := h2
  let γ₀ : ℝ := μ none
  let γ : m → ℝ := fun k ↦ μ (some k)
  have hγ₀_nn : 0 ≤ γ₀ := hμ_nn none
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ hμ_nn (some k)
  have hnz : γ₀ ≠ 0 ∨ γ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hμ_ne
    ext o
    cases o with
    | none => exact hboth.1
    | some k => exact congr_fun hboth.2 k
  have hsum_split : ∀ x : n → ℝ,
      0 ≤ γ₀ * (P.obj.eval x - P.obj.eval xStar) + ∑ k : m, γ k * (P.con k).eval x := by
    intro x
    have hx := hμ_sum x
    rw [Fintype.sum_option, QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hx
    simpa [γ₀, γ] using hx
  -- Complementary slackness at `x = xStar`.
  have hcomp : ∀ k : m, γ k * (P.con k).eval xStar = 0 := by
    have hxStar := hsum_split xStar
    simp only [sub_self, mul_zero, zero_add] at hxStar
    have hnonpos : ∀ k : m, γ k * (P.con k).eval xStar ≤ 0 := fun k ↦
      mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hmin.1 k)
    intro k
    by_contra hne
    have hlt : γ k * (P.con k).eval xStar < 0 := lt_of_le_of_ne (hnonpos k) hne
    have hsum_neg : 0 < ∑ j : m, -(γ j * (P.con j).eval xStar) :=
      Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (hnonpos j))
        ⟨k, Finset.mem_univ _, neg_pos.mpr hlt⟩
    rw [Finset.sum_neg_distrib] at hsum_neg
    linarith
  let L : QuadFunc n := (P.obj.smul γ₀).add (QuadFunc.linearComb γ P.con)
  have hL_min : IsMinOn L.eval Set.univ xStar := by
    intro x _
    change L.eval xStar ≤ L.eval x
    have hx := hsum_split x
    have hsum_comp : ∑ k : m, γ k * (P.con k).eval xStar = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcomp k
    have hL_eval (y : n → ℝ) : L.eval y = γ₀ * P.obj.eval y + ∑ k : m, γ k * (P.con k).eval y := by
      dsimp [L]
      rw [QuadFunc.add_eval, QuadFunc.smul_eval, QuadFunc.linearComb_eval]
    rw [hL_eval x, hL_eval xStar, hsum_comp, add_zero]
    linarith
  obtain ⟨hgrad_L, hpsd_L⟩ := L.grad_eq_zero_and_posSemidef_of_isMinOn_univ hL_min
  have hgrad_eq : L.grad xStar = γ₀ • P.obj.grad xStar + ∑ k : m, γ k • (P.con k).grad xStar := by
    ext i
    simp only [L, QuadFunc.grad_apply, QuadFunc.add_quad, QuadFunc.add_lin,
      QuadFunc.smul_quad, QuadFunc.smul_lin, QuadFunc.linearComb_quad, QuadFunc.linearComb_lin,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Matrix.add_mulVec, Matrix.sum_mulVec,
      Matrix.smul_mulVec, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    have hobj : (2 * (P.obj.quad *ᵥ xStar + P.obj.lin)) i =
        2 * (P.obj.quad *ᵥ xStar) i + 2 * P.obj.lin i := by
      simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
    have hsum : ∑ k : m, γ k * (2 * ((P.con k).quad *ᵥ xStar + (P.con k).lin)) i =
        2 * (∑ k : m, γ k * ((P.con k).quad *ᵥ xStar) i) +
          2 * (∑ k : m, γ k * (P.con k).lin i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
    rw [hobj, hsum]; ring
  refine ⟨γ₀, γ, hγ₀_nn, hγ_nn, hnz, hgrad_eq ▸ hgrad_L, hcomp, hpsd_L⟩

/-- **Necessity of KKT conditions under Slater strict feasibility**:
if `xStar` is a global minimizer of `P : QCQP n m`, `P.omegaZero xStar` is convex, and
`P.HasSlater`, then there exists `γ ∈ ℝ₊^m` satisfying `P.IsKKT xStar γ`. -/
theorem QCQP.exists_isKKT_of_isGlobalMin (P : QCQP n m) {xStar : n → ℝ}
    (hmin : P.IsGlobalMin xStar) (hconv : Convex ℝ (P.omegaZero xStar)) (hSlater : P.HasSlater) :
    ∃ γ : m → ℝ, P.IsKKT xStar γ := by
  have halt := generalized_sLemma_of_convex_omegaSet (P.augmentedFuncs xStar) hconv
  have hno : ¬ ∃ x : n → ℝ, ∀ o : Option m, (P.augmentedFuncs xStar o).eval x < 0 := by
    rintro ⟨x, hx⟩
    have hfeas : P.IsFeasible x := fun k ↦ le_of_lt (hx (some k))
    have h0 : P.obj.eval x - P.obj.eval xStar < 0 := by
      have hnone := hx none
      rw [QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hnone
      exact hnone
    linarith [hmin.2 x hfeas]
  have h2 : ∃ μ : Option m → ℝ,
      (∀ o, 0 ≤ μ o) ∧ μ ≠ 0 ∧
        ∀ x : n → ℝ, 0 ≤ ∑ o : Option m, μ o * (P.augmentedFuncs xStar o).eval x := by
    rcases halt with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 hno
    · exact h2
  obtain ⟨μ, hμ_nn, hμ_ne, hμ_sum⟩ := h2
  have hμ0_pos : 0 < μ none := by
    rcases eq_or_lt_of_le (hμ_nn none) with h0 | hpos
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hSlater
      have hne_some : (fun k : m ↦ μ (some k)) ≠ 0 := by
        intro hzero
        apply hμ_ne
        ext o
        cases o with
        | none => exact h0.symm
        | some k => exact congr_fun hzero k
      have hlt : ∑ k : m, μ (some k) * (P.con k).eval x₀ < 0 :=
        sum_mul_neg_of_nonneg_ne_zero (fun k ↦ hμ_nn (some k)) hne_some hx₀
      have hx₀_sum := hμ_sum x₀
      rw [Fintype.sum_option, QCQP.augmentedFuncs_none, ← h0, zero_mul, zero_add] at hx₀_sum
      have hx₀_con : ∑ k : m, μ (some k) * (P.con k).eval x₀ =
          ∑ k : m, μ (some k) * (P.augmentedFuncs xStar (some k)).eval x₀ := rfl
      linarith
    · exact hpos
  let γ : m → ℝ := fun k ↦ μ (some k) / μ none
  have hγ_nn : ∀ k : m, 0 ≤ γ k := fun k ↦ div_nonneg (hμ_nn (some k)) (le_of_lt hμ0_pos)
  have hsum_norm : ∀ x : n → ℝ,
      0 ≤ (P.obj.eval x - P.obj.eval xStar) + ∑ k : m, γ k * (P.con k).eval x := by
    intro x
    have hx := hμ_sum x
    rw [Fintype.sum_option, QCQP.augmentedFuncs_none, QuadFunc.subConst_eval] at hx
    have hx' : 0 ≤ μ none * (P.obj.eval x - P.obj.eval xStar) +
        ∑ k : m, μ (some k) * (P.con k).eval x := hx
    have hdiv : 0 ≤ (μ none * (P.obj.eval x - P.obj.eval xStar) +
        ∑ k : m, μ (some k) * (P.con k).eval x) / μ none :=
      div_nonneg hx' (le_of_lt hμ0_pos)
    have heq : (μ none * (P.obj.eval x - P.obj.eval xStar) +
        ∑ k : m, μ (some k) * (P.con k).eval x) / μ none =
        (P.obj.eval x - P.obj.eval xStar) + ∑ k : m, γ k * (P.con k).eval x := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hμ0_pos), Finset.sum_div]
      refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [γ, mul_div_right_comm]
    linarith
  have hcomp : ∀ k : m, γ k * (P.con k).eval xStar = 0 := by
    have hxStar := hsum_norm xStar
    simp only [sub_self, zero_add] at hxStar
    have hnonpos : ∀ k : m, γ k * (P.con k).eval xStar ≤ 0 := fun k ↦
      mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hmin.1 k)
    intro k
    by_contra hne
    have hlt : γ k * (P.con k).eval xStar < 0 := lt_of_le_of_ne (hnonpos k) hne
    have hsum_neg : 0 < ∑ j : m, -(γ j * (P.con j).eval xStar) :=
      Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (hnonpos j))
        ⟨k, Finset.mem_univ _, neg_pos.mpr hlt⟩
    rw [Finset.sum_neg_distrib] at hsum_neg
    linarith
  have hL_min : IsMinOn (P.lagrangian γ).eval Set.univ xStar := by
    intro x _
    change (P.lagrangian γ).eval xStar ≤ (P.lagrangian γ).eval x
    have hx := hsum_norm x
    have hsum_comp : ∑ k : m, γ k * (P.con k).eval xStar = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcomp k
    rw [QCQP.lagrangian_eval, QCQP.lagrangian_eval, hsum_comp, add_zero]
    linarith
  obtain ⟨hgrad_L, hpsd_L⟩ := (P.lagrangian γ).grad_eq_zero_and_posSemidef_of_isMinOn_univ hL_min
  exact ⟨γ, hγ_nn, P.lagrangian_grad γ xStar ▸ hgrad_L, hcomp, hpsd_L⟩

/-- **Sufficiency of KKT conditions for global optimality**:
if `xStar` is feasible for `P : QCQP n m` and satisfies `P.IsKKT xStar γ`
for some `γ : m → ℝ`, then `xStar` is a global minimizer of `P`. -/
theorem QCQP.isGlobalMin_of_isKKT (P : QCQP n m) {xStar : n → ℝ} {γ : m → ℝ}
    (hfeas : P.IsFeasible xStar) (hkkt : P.IsKKT xStar γ) :
    P.IsGlobalMin xStar := by
  obtain ⟨hγ_nn, hgrad, hcomp, hpsd⟩ := hkkt
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  have hgrad_L : (P.lagrangian γ).grad xStar = 0 := by
    rw [P.lagrangian_grad, hgrad]
  have hmin_L : IsMinOn (P.lagrangian γ).eval Set.univ xStar :=
    ((P.lagrangian γ).isMinOn_univ_eval_iff hpsd xStar).mpr hgrad_L
  have hLx : (P.lagrangian γ).eval xStar ≤ (P.lagrangian γ).eval x := hmin_L (mem_univ x)
  have hsum_star : ∑ k : m, γ k * (P.con k).eval xStar = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hcomp k
  have hsum_x : ∑ k : m, γ k * (P.con k).eval x ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hγ_nn k) (hx k)
  rw [QCQP.lagrangian_eval, QCQP.lagrangian_eval, hsum_star, add_zero] at hLx
  linarith

/-- **Necessary and sufficient KKT characterization of global minima for general QCQP**:
for a feasible `xStar` of `P : QCQP n m` satisfying Slater's condition and convexity of
`P.omegaZero xStar`, `xStar` is a global minimizer if and only if there exists `γ ∈ ℝ₊^m`
satisfying `P.IsKKT xStar γ`. -/
theorem QCQP.isGlobalMin_iff_exists_isKKT (P : QCQP n m) {xStar : n → ℝ}
    (hfeas : P.IsFeasible xStar) (hSlater : P.HasSlater)
    (hconv : Convex ℝ (P.omegaZero xStar)) :
    P.IsGlobalMin xStar ↔ ∃ γ : m → ℝ, P.IsKKT xStar γ :=
  ⟨fun hmin ↦ P.exists_isKKT_of_isGlobalMin hmin hconv hSlater,
    fun ⟨_, hkkt⟩ ↦ P.isGlobalMin_of_isKKT hfeas hkkt⟩

/-- **Counterexample to requiring `γ ≠ 0` in the necessary KKT condition**:
for the scalar QCQP on `ℝ³` (`n = 3, m = 1`, so `m + 1 < n`) minimizing `J(x) = ‖x‖²` subject to
`f₁(x) = ‖x‖² - 1 ≤ 0`, Slater's condition holds at `x₀ = 0`,
`∃ γ ∈ ℝ₊ \ {0}, A_J + γ A₁ ⪰ 0`, `P.omegaZero xStar` is convex, `x* = 0` is the unique global
minimizer, `γ = 0` is the unique KKT multiplier, and no nonzero nonnegative KKT multiplier
exists. -/
theorem exists_qcqp_globalMin_unique_zero_kkt_multiplier :
    ∃ (P : QCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ),
      P.IsScalar ∧
      P.HasSlater ∧
      (∃ γ : Fin 1 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧
        (P.obj.quad + ∑ k, γ k • (P.con k).quad).PosSemidef) ∧
      Convex ℝ (P.omegaZero xStar) ∧
      P.IsGlobalMin xStar ∧
      P.IsKKT xStar 0 ∧
      (∀ γ : Fin 1 → ℝ, P.IsKKT xStar γ → γ = 0) ∧
      ¬ ∃ γ : Fin 1 → ℝ, (∀ k, 0 ≤ γ k) ∧ γ ≠ 0 ∧ P.IsKKT xStar γ := by
  let P : QCQP (Fin 3) (Fin 1) :=
    { obj := { quad := 1, isSymm := Matrix.isSymm_one, lin := 0, const := 0 }
      con := fun _ ↦ { quad := 1, isSymm := Matrix.isSymm_one, lin := 0, const := -1 } }
  have huniq : ∀ γ : Fin 1 → ℝ, P.IsKKT 0 γ → γ = 0 := by
    intro γ hkkt
    ext k
    have hc := hkkt.2.2.1 k
    have hval : (P.con k).eval 0 = -1 := by simp [P, QuadFunc.eval_apply]
    rw [hval] at hc
    change γ k = 0
    linarith
  refine ⟨P, 0, ⟨⟨1, by simp [P]⟩, fun _ ↦ ⟨1, by simp [P]⟩⟩,
    ⟨0, fun _ ↦ by simp [P, QuadFunc.eval_apply]⟩, ?_, ?_, ?_, ?_, huniq, ?_⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun h ↦ by simpa using congr_fun h 0, ?_⟩
    have hsum : P.obj.quad + ∑ k : Fin 1, (1 : ℝ) • (P.con k).quad =
        (2 : ℝ) • (1 : Matrix _ _ ℝ) := by
      simp [P, two_smul]
    rw [hsum, smul_one_posSemidef_iff]
    norm_num
  · have hmin_val : ∀ (x : Fin 3 → ℝ) (o : Option (Fin 1)),
        (P.augmentedFuncs 0 o).eval 0 ≤ (P.augmentedFuncs 0 o).eval x := fun x o ↦ by
      have hnn : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
      cases o with
      | none =>
        rw [QCQP.augmentedFuncs_none, QuadFunc.subConst_eval, QuadFunc.subConst_eval]
        simp only [QuadFunc.eval_apply, P, Matrix.one_mulVec, zero_dotProduct, mul_zero,
          add_zero, sub_self]
        linarith
      | some k =>
        rw [QCQP.augmentedFuncs_some]
        simp only [QuadFunc.eval_apply, P, Matrix.one_mulVec, zero_dotProduct, mul_zero, add_zero]
        linarith
    intro y hy z hz a b ha hb hab
    obtain ⟨xy, hxy⟩ := hy
    obtain ⟨xz, hxz⟩ := hz
    refine ⟨0, fun o ↦ ?_⟩
    have hyo : (P.augmentedFuncs 0 o).eval 0 < y o := lt_of_le_of_lt (hmin_val xy o) (hxy o)
    have hzo : (P.augmentedFuncs 0 o).eval 0 < z o := lt_of_le_of_lt (hmin_val xz o) (hxz o)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hzo
    · have h1 := mul_lt_mul_of_pos_left hyo ha_pos
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hzo) hb
      have hcomb : a * (P.augmentedFuncs 0 o).eval 0 + b * (P.augmentedFuncs 0 o).eval 0 =
          (P.augmentedFuncs 0 o).eval 0 := by rw [← add_mul, hab, one_mul]
      linarith
  · refine ⟨fun _ ↦ by simp [P, QuadFunc.eval_apply], fun x _ ↦ ?_⟩
    simpa [P, QuadFunc.eval_apply] using dotProduct_self_star_nonneg x
  · refine ⟨fun _ ↦ le_rfl, by simp [P], fun _ ↦ by simp, ?_⟩
    simpa [P] using (Matrix.PosSemidef.one (R := ℝ) (n := Fin 3))
  · rintro ⟨γ, _, hne, hkkt⟩
    exact hne (huniq γ hkkt)

/-- Helper: if every quadratic functional in a family is convex (`PosSemidef`), then its
epigraph-like image set `omegaSet` is convex. -/
private lemma convex_omegaSet_of_posSemidef {ι : Type*} (f : ι → QuadFunc n)
    (hpsd : ∀ k : ι, (f k).quad.PosSemidef) :
    Convex ℝ (omegaSet f) := by
  intro y hy z hz a b ha hb hab
  obtain ⟨xy, hxy⟩ := hy
  obtain ⟨xz, hxz⟩ := hz
  refine ⟨a • xy + b • xz, fun k ↦ ?_⟩
  have hconv : ConvexOn ℝ Set.univ (f k).eval := (f k).convexOn_eval_iff.mpr (hpsd k)
  have hle := hconv.2 (Set.mem_univ xy) (Set.mem_univ xz) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_smul, zero_add, one_smul, zero_mul, zero_add, one_mul]
    exact hxz k
  · have h1 : a * (f k).eval xy < a * y k := mul_lt_mul_of_pos_left (hxy k) ha_pos
    have h2 : b * (f k).eval xz ≤ b * z k := mul_le_mul_of_nonneg_left (le_of_lt (hxz k)) hb
    linarith

/-- **Unconditional non-degenerate active-KKT witness** on `Fin 3` with `m = 1`:
both `P.obj.quad` and `(P.con 0).quad` are genuinely non-scalar symmetric matrices,
`xStar ≠ 0`, `γ ≠ 0`, Slater's condition and convexity of `P.omegaZero xStar` hold,
`xStar` is a global minimizer, and `γ` is a nonzero KKT multiplier. -/
theorem exists_qcqp_kkt_active_witness :
    ∃ (P : QCQP (Fin 3) (Fin 1)) (xStar : Fin 3 → ℝ) (γ : Fin 1 → ℝ),
      (¬ ∃ a : ℝ, P.obj.quad = a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (¬ ∃ a : ℝ, (P.con 0).quad = a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      xStar ≠ 0 ∧
      γ ≠ 0 ∧
      (P.con 0).eval xStar = 0 ∧
      P.HasSlater ∧
      Convex ℝ (P.omegaZero xStar) ∧
      P.IsGlobalMin xStar ∧
      P.IsKKT xStar γ := by
  let Aobj : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let Acon : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]
  have hAobj_symm : Aobj.IsSymm := Matrix.isSymm_diagonal ![1, 2, 3]
  have hAcon_symm : Acon.IsSymm := Matrix.isSymm_diagonal ![2, 1, 1]
  let P : QCQP (Fin 3) (Fin 1) :=
    { obj := { quad := Aobj, isSymm := hAobj_symm, lin := ![-2, 0, 0], const := 0 }
      con := fun _ ↦ { quad := Acon, isSymm := hAcon_symm, lin := 0, const := -2 } }
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  let γ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hobj_nonscalar : ¬ ∃ a : ℝ, P.obj.quad = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rintro ⟨a, ha⟩
    have h00 := congrFun (congrFun ha 0) 0
    have h11 := congrFun (congrFun ha 1) 1
    simp [P, Aobj] at h00 h11
    linarith
  have hcon_nonscalar : ¬ ∃ a : ℝ, (P.con 0).quad = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rintro ⟨a, ha⟩
    have h00 := congrFun (congrFun ha 0) 0
    have h11 := congrFun (congrFun ha 1) 1
    simp [P, Acon] at h00 h11
    linarith
  have hx_ne : xStar ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [xStar] at h0
  have hγ_ne : γ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [γ] at h0
  have hactive : (P.con 0).eval xStar = 0 := by
    simp [P, xStar, Acon, QuadFunc.eval_apply, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_three]
  have hfeas : P.IsFeasible xStar := fun k ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact le_of_eq hactive
  have hslater : P.HasSlater := ⟨0, fun _ ↦ by
    simp [P, QuadFunc.eval_apply]⟩
  have hAobj_psd : Aobj.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hAobj_symm) fun x ↦ ?_
    simp only [star_trivial, Aobj, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hAcon_psd : Acon.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hAcon_symm) fun x ↦ ?_
    simp only [star_trivial, Acon, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    norm_num
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hconv : Convex ℝ (P.omegaZero xStar) := by
    rw [QCQP.omegaZero_def]
    refine convex_omegaSet_of_posSemidef (P.augmentedFuncs xStar) fun o ↦ ?_
    cases o with
    | none => simpa [P] using hAobj_psd
    | some _ => simpa [P] using hAcon_psd
  have hkkt : P.IsKKT xStar γ := by
    refine ⟨fun _ ↦ by norm_num [γ], ?_, ?_, ?_⟩
    · have hmul1 : Aobj *ᵥ xStar = ![1, 0, 0] := by
        ext j
        fin_cases j <;> simp [Aobj, xStar, Matrix.mulVec_diagonal]
      have hmul2 : Acon *ᵥ xStar = ![2, 0, 0] := by
        ext j
        fin_cases j <;> simp [Acon, xStar, Matrix.mulVec_diagonal]
      ext i
      simp only [P, γ, QuadFunc.grad_apply, hmul1, hmul2, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Pi.add_apply, Pi.smul_apply, Pi.ofNat_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      fin_cases i
      · simp
        norm_num
      · simp
      · simp
    · intro k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      rw [hactive, mul_zero]
    · have hsymm_comb : (P.obj.quad + ∑ k : Fin 1, γ k • (P.con k).quad).IsSymm := by
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        exact hAobj_symm.add (hAcon_symm.smul (γ 0))
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr hsymm_comb) fun x ↦ ?_
      simp only [star_trivial, P, Aobj, Acon, γ, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
      norm_num
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨P, xStar, γ, hobj_nonscalar, hcon_nonscalar, hx_ne, hγ_ne, hactive, hslater, hconv,
    P.isGlobalMin_of_isKKT hfeas hkkt, hkkt⟩

end

end GlobalMinChar

end Papers.arxiv_2206_00618
