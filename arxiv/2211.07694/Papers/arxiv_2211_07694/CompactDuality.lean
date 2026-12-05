module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.Defs
public import Papers.arxiv_2211_07694.Equivalence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import TauCeti.MeasureTheory.MeasurableSpace.Metric
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Finite.Duality

/-!
# Compact Multi-Marginal Kantorovich Duality and `s`-Conjugate Potentials

This module formalizes compact multi-marginal Kantorovich duality (eq. (7)) and support
complementary slackness (eq. (8)) with continuous $s$-conjugate potentials under standard Lean
axioms, providing the dual-potential engine consumed by Sections 5 and 7.

## Main declarations

* `Papers.«arxiv-2211.07694».exists_sConjugate_multiPotentials_of_isCompact`: for $m \ge 1$ metric
  Borel spaces `Y i`, compact subsets `K i ⊆ Y i` carrying probability measures `μ i` with
  `μ i (K i) = 1`, and a continuous surplus `s`, there exist continuous integrable potentials
  `u : ∀ i, Y i → ℝ` achieving strong duality `multiDualObj μ u = multiOTSupValue μ s`, saturating
  `∑ i, u i (x i) = s x` on `π.support` for every optimal plan `π`, and satisfying the global
  $s$-conjugate identities over `∏ i, K i`.
* `Papers.«arxiv-2211.07694».surplus_add_ge_update_swap_of_mem_support`: single-coordinate swap
  optimality inequality on `π.support` for optimal multi-marginal plans on compact domains.
* `Papers.«arxiv-2211.07694».exists_sConjugate_augPotentials_dim2`: specialization to the $d = 2$
  augmented 3-marginal problem `(augMarginals α ![μ₁, μ₂], effectiveSurplus b')`, yielding
  continuous potentials `(u₀, u₁, u₂)` with `u₀` globally convex on `ℝ`.

## Source correspondence

* Section 2, eqs. (7)–(8) (`\label{eqn:dualit-multi-ot}`, `\label{eqn: opt condition}`):
  `exists_sConjugate_multiPotentials_of_isCompact`,
  `surplus_add_ge_update_swap_of_mem_support`,
  `exists_sConjugate_augPotentials_dim2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

private lemma sum_erase_abs_le {m : ℕ} {j : Fin m} {f : Fin m → ℝ} {B : ℝ}
    (hf : ∀ i ∈ Finset.univ.erase j, |f i| ≤ B) (hB : 0 ≤ B) :
    |∑ i ∈ Finset.univ.erase j, f i| ≤ m * B := by
  calc |∑ i ∈ Finset.univ.erase j, f i|
      ≤ ∑ i ∈ Finset.univ.erase j, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase j, B := Finset.sum_le_sum hf
    _ = ((Finset.univ.erase j).card : ℝ) * B := by simp
    _ ≤ (m : ℝ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast (Finset.card_erase_le.trans_eq (Fintype.card_fin m))

private def sTransformCoord {m : ℕ} {Z : Fin m → Type*}
    (S : (∀ i, Z i) → ℝ) (j : Fin m) (v : ∀ i, Z i → ℝ) (y : Z j) : ℝ :=
  ⨆ x : ∀ i, Z i, (S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, v i (x i))

private lemma bddAbove_sTransformCoord_range {m : ℕ} {Z : Fin m → Type*}
    {S : (∀ i, Z i) → ℝ} {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    {v : ∀ i, Z i → ℝ} {B : ℝ} (hv : ∀ i z, |v i z| ≤ B) (j : Fin m) (y : Z j) :
    BddAbove (Set.range fun x : ∀ i, Z i ↦
      S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, v i (x i)) := by
  refine ⟨M + m * |B|, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : S (Function.update x j y) ≤ M := (le_abs_self _).trans (hS (Function.update x j y))
  have h2 : -(∑ i ∈ Finset.univ.erase j, v i (x i)) ≤ m * |B| :=
    (neg_le_abs _).trans (sum_erase_abs_le (j := j)
      (fun i _ ↦ (hv i (x i)).trans (le_abs_self B)) (abs_nonneg B))
  dsimp only
  linarith

private lemma le_add_sum_erase_sTransformCoord {m : ℕ} {Z : Fin m → Type*}
    {S : (∀ i, Z i) → ℝ} {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    {v : ∀ i, Z i → ℝ} {B : ℝ} (hv : ∀ i z, |v i z| ≤ B) (j : Fin m) (x : ∀ i, Z i) :
    S x ≤ sTransformCoord S j v (x j) + ∑ i ∈ Finset.univ.erase j, v i (x i) := by
  have hle := le_ciSup (bddAbove_sTransformCoord_range hS hv j (x j)) x
  rw [Function.update_eq_self] at hle
  dsimp only [sTransformCoord]
  linarith

private lemma sTransformCoord_le_of_feasible {m : ℕ} {Z : Fin m → Type*} [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} {v : ∀ i, Z i → ℝ} (hfeas : ∀ x, S x ≤ ∑ i, v i (x i))
    (j : Fin m) (y : Z j) : sTransformCoord S j v y ≤ v j y := by
  refine ciSup_le fun x ↦ ?_
  have h := hfeas (Function.update x j y)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self] at h
  have hsum : ∑ i ∈ Finset.univ.erase j, v i (Function.update x j y i) =
      ∑ i ∈ Finset.univ.erase j, v i (x i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  linarith

private lemma sTransformCoord_osc_le {m : ℕ} {Z : Fin m → Type*} [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    {v : ∀ i, Z i → ℝ} {B : ℝ} (hv : ∀ i z, |v i z| ≤ B) (j : Fin m) (y₁ y₂ : Z j) :
    |sTransformCoord S j v y₁ - sTransformCoord S j v y₂| ≤ 2 * M := by
  have hdir : ∀ a b : Z j, sTransformCoord S j v a - sTransformCoord S j v b ≤ 2 * M := by
    intro a b; rw [sub_le_iff_le_add']; refine ciSup_le fun x ↦ ?_
    have h1 := (le_abs_self _).trans (hS (Function.update x j a))
    have h2 := (neg_le_abs _).trans (hS (Function.update x j b))
    have hsup : S (Function.update x j b) - ∑ i ∈ Finset.univ.erase j, v i (x i) ≤
        sTransformCoord S j v b :=
      le_ciSup (bddAbove_sTransformCoord_range hS hv j b) x
    linarith
  exact abs_sub_le_iff.mpr ⟨hdir y₁ y₂, hdir y₂ y₁⟩

private lemma sTransformCoord_dist_le_of_modulus {m : ℕ} {Z : Fin m → Type*}
    [∀ i, PseudoMetricSpace (Z i)] [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    {v : ∀ i, Z i → ℝ} {B : ℝ} (hv : ∀ i z, |v i z| ≤ B)
    {ε δ : ℝ} (hδ : 0 < δ) (hmod : ∀ ⦃a b : ∀ i, Z i⦄, dist a b < δ → dist (S a) (S b) < ε)
    (j : Fin m) {y₁ y₂ : Z j} (hy : dist y₁ y₂ < δ) :
    dist (sTransformCoord S j v y₁) (sTransformCoord S j v y₂) ≤ ε := by
  have hdir : ∀ a b : Z j, dist a b < δ →
      sTransformCoord S j v a ≤ sTransformCoord S j v b + ε := by
    intro a b hab; refine ciSup_le fun x ↦ ?_
    have hd : dist (Function.update x j a) (Function.update x j b) < δ := by
      rw [dist_pi_lt_iff hδ]; intro i
      by_cases hij : i = j
      · subst hij; simpa using hab
      · simp [hij, hδ]
    have h1 : S (Function.update x j a) - S (Function.update x j b) ≤ ε :=
      (le_abs_self _).trans ((Real.dist_eq _ _) ▸ (hmod hd).le)
    have h2 : S (Function.update x j b) - ∑ i ∈ Finset.univ.erase j, v i (x i) ≤
        sTransformCoord S j v b :=
      le_ciSup (bddAbove_sTransformCoord_range hS hv j b) x
    linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [hdir y₁ y₂ hy], by linarith [hdir y₂ y₁ (dist_comm y₁ y₂ ▸ hy)]⟩

private lemma continuous_sTransformCoord {m : ℕ} {Z : Fin m → Type*}
    [∀ i, PseudoMetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} (hSc : Continuous S)
    {v : ∀ i, Z i → ℝ} {B : ℝ} (hv : ∀ i z, |v i z| ≤ B) (j : Fin m) :
    Continuous (sTransformCoord S j v) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
  have hS : ∀ x, |S x| ≤ M := fun x ↦ by simpa using hM x (Set.mem_univ x)
  have hSu : UniformContinuous S := CompactSpace.uniformContinuous_of_continuous hSc
  refine (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_).continuous
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hSu (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun y₁ y₂ hy ↦
    (sTransformCoord_dist_le_of_modulus hS hv hδ hmod j hy).trans_lt (half_lt_self hε)⟩

private def sTransformSteps {m : ℕ} {Z : Fin m → Type*}
    (S : (∀ i, Z i) → ℝ) : ℕ → (∀ i, Z i → ℝ) → (∀ i, Z i → ℝ)
  | 0, v => v
  | k + 1, v =>
      let w := sTransformSteps S k v
      if hk : k < m then Function.update w ⟨k, hk⟩ (sTransformCoord S ⟨k, hk⟩ w) else w

private lemma sTransformSteps_spec {m : ℕ} {Z : Fin m → Type*} [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    {v : ∀ i, Z i → ℝ} {B₀ : ℝ} (hv_bdd : ∀ i z, |v i z| ≤ B₀)
    (hfeas : ∀ x, S x ≤ ∑ i, v i (x i)) :
    ∀ k : ℕ,
      (∃ B, ∀ i z, |sTransformSteps S k v i z| ≤ B) ∧
      (∀ x, S x ≤ ∑ i, sTransformSteps S k v i (x i)) ∧
      (∀ i z, sTransformSteps S k v i z ≤ v i z) ∧
      (∀ j : Fin m, j.1 < k →
        sTransformSteps S k v j = sTransformCoord S j (sTransformSteps S k v)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨⟨B₀, hv_bdd⟩, hfeas, fun _ _ ↦ le_rfl, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩
  | succ k ih =>
    obtain ⟨⟨Bk, hBk⟩, hfeas_k, hle_k, hconj_k⟩ := ih
    dsimp only [sTransformSteps]
    split_ifs with hk
    · let jk : Fin m := ⟨k, hk⟩
      let wk := sTransformSteps S k v
      let wnext := Function.update wk jk (sTransformCoord S jk wk)
      have hwnext_le : ∀ i z, wnext i z ≤ wk i z := fun i z ↦ by
        by_cases hij : i = jk
        · subst hij; simpa [wnext] using sTransformCoord_le_of_feasible hfeas_k jk z
        · simp [wnext, hij]
      have hfeas_next : ∀ x, S x ≤ ∑ i, wnext i (x i) := fun x ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jk)]
        have h2 : ∑ i ∈ Finset.univ.erase jk, wnext i (x i) =
            ∑ i ∈ Finset.univ.erase jk, wk i (x i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [wnext, Finset.ne_of_mem_erase hi]
        simpa [wnext, h2] using le_add_sum_erase_sTransformCoord hS hBk jk x
      have hbdd_next : ∃ B', ∀ i z, |wnext i z| ≤ B' := by
        refine ⟨M + (m + 1) * |Bk|, fun i z ↦ abs_le.mpr ⟨?_, ?_⟩⟩
        · let x₀ : ∀ r, Z r := Function.update (fun r ↦ Classical.arbitrary (Z r)) i z
          have hfx := hfeas_next x₀
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hfx
          have hx₀i : x₀ i = z := Function.update_self i z _
          rw [hx₀i] at hfx
          have hrest : ∑ r ∈ Finset.univ.erase i, wnext r (x₀ r) ≤ m * |Bk| :=
            (Finset.sum_le_sum fun r _ ↦ hwnext_le r (x₀ r)).trans
              ((le_abs_self _).trans (sum_erase_abs_le (j := i)
                (fun r _ ↦ (hBk r (x₀ r)).trans (le_abs_self Bk)) (abs_nonneg Bk)))
          linarith [neg_le_of_abs_le (hS x₀), abs_nonneg Bk]
        · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hS fun r ↦ Classical.arbitrary (Z r))
          have h1 : (1 : ℝ) * |Bk| ≤ ((m : ℝ) + 1) * |Bk| := by
            gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]
          linarith [hwnext_le i z, (le_abs_self _).trans ((hBk i z).trans (le_abs_self Bk))]
      refine ⟨hbdd_next, hfeas_next, fun i z ↦ (hwnext_le i z).trans (hle_k i z), fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hjk_ne : j ≠ jk := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        ext y
        have h_unch : wnext j y = wk j y := by simp [wnext, hjk_ne]
        have h_le1 := sTransformCoord_le_of_feasible hfeas_next j y
        obtain ⟨B', hB'⟩ := hbdd_next
        have h_le2 : wk j y ≤ sTransformCoord S j wnext y := by
          have hwk_eq : wk j y = sTransformCoord S j wk y := congr_fun (hconj_k j hlt) y
          rw [hwk_eq]
          refine ciSup_le fun x ↦ ?_
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase j) ↦
            hwnext_le i (x i)
          have hsup_next : S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, wnext i (x i) ≤
              sTransformCoord S j wnext y :=
            le_ciSup (bddAbove_sTransformCoord_range hS hB' j y) x
          linarith
        linarith
      · have hjeq : j = jk := Fin.ext heq
        subst hjeq
        ext y
        have h2 : sTransformCoord S jk wnext y = sTransformCoord S jk wk y := by
          dsimp [sTransformCoord]; congr 1; ext x; congr 1
          exact Finset.sum_congr rfl fun i hi ↦ by simp [wnext, Finset.ne_of_mem_erase hi]
        change wnext jk y = sTransformCoord S jk wnext y
        rw [h2]
        simp [wnext]
    · exact ⟨⟨Bk, hBk⟩, hfeas_k, hle_k, fun j hj ↦
        hconj_k j (lt_of_lt_of_le j.2 (not_lt.mp hk))⟩

private lemma exists_regularized_sConjugate {m : ℕ} [NeZero m] {Z : Fin m → Type*}
    [∀ i, PseudoMetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    {S : (∀ i, Z i) → ℝ} (hSc : Continuous S) {M : ℝ} (hS : ∀ x, |S x| ≤ M)
    (z₀ : ∀ i, Z i) {v : ∀ i, Z i → ℝ} {B₀ : ℝ} (hv_bdd : ∀ i z, |v i z| ≤ B₀)
    (hfeas : ∀ x, S x ≤ ∑ i, v i (x i)) :
    ∃ u : ∀ i, Z i → ℝ,
      (∀ i, Continuous (u i)) ∧
      (∀ x : ∀ i, Z i, S x ≤ ∑ i, u i (x i)) ∧
      (∀ x : ∀ i, Z i, ∑ i, u i (x i) ≤ ∑ i, v i (x i)) ∧
      (∀ j : Fin m, u j = sTransformCoord S j u) ∧
      (∀ i z, |u i z| ≤ (2 * m + 1) * M) ∧
      (∀ (ε δ : ℝ), 0 < δ → (∀ ⦃a b : ∀ i, Z i⦄, dist a b < δ → dist (S a) (S b) < ε) →
        ∀ i y₁ y₂, dist y₁ y₂ < δ → dist (u i y₁) (u i y₂) ≤ ε) := by
  obtain ⟨⟨Bm, hBm⟩, hfeas_m, hle_m, hconj_m⟩ := sTransformSteps_spec hS hv_bdd hfeas m
  let w := sTransformSteps S m v
  let c : Fin m → ℝ := fun i ↦
    if i = 0 then ∑ r ∈ Finset.univ.erase 0, w r (z₀ r) else -w i (z₀ i)
  have hc_sum : ∑ i, c i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
    have hc0 : c 0 = ∑ r ∈ Finset.univ.erase 0, w r (z₀ r) := by simp [c]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin m), c i =
        -∑ i ∈ Finset.univ.erase (0 : Fin m), w i (z₀ i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [c, Finset.ne_of_mem_erase hi]
    rw [hc0, hrest, add_neg_cancel]
  let u : ∀ i, Z i → ℝ := fun i y ↦ w i y + c i
  have hu_sum : ∀ x : ∀ i, Z i, ∑ i, u i (x i) = ∑ i, w i (x i) := fun x ↦ by
    simp only [u, Finset.sum_add_distrib, hc_sum, add_zero]
  have hu_conj : ∀ j : Fin m, u j = sTransformCoord S j u := by
    intro j; ext y
    have hcj : -(∑ i ∈ Finset.univ.erase j, c i) = c j := by
      linarith [Finset.add_sum_erase Finset.univ c (Finset.mem_univ j), hc_sum]
    have hshift : ∀ x : ∀ i, Z i,
        S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, u i (x i) =
          (S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, w i (x i)) + c j := fun x ↦ by
      simp only [u, Finset.sum_add_distrib]; linarith [hcj]
    have hsup : sTransformCoord S j u y = sTransformCoord S j w y + c j := by
      dsimp [sTransformCoord]; simp_rw [hshift]
      have hbdd := bddAbove_sTransformCoord_range hS hBm j y
      have hbdd_shift : BddAbove (Set.range fun x : ∀ i, Z i ↦
          (S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, w i (x i)) + c j) := by
        obtain ⟨C₀, hC₀⟩ := hbdd
        refine ⟨C₀ + c j, ?_⟩
        rintro _ ⟨x', rfl⟩
        have hx' : S (Function.update x' j y) - ∑ i ∈ Finset.univ.erase j, w i (x' i) ≤ C₀ :=
          hC₀ ⟨x', rfl⟩
        dsimp only; linarith
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun x ↦ ?_
        have hx : S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, w i (x i) ≤
            ⨆ x', S (Function.update x' j y) - ∑ i ∈ Finset.univ.erase j, w i (x' i) :=
          le_ciSup hbdd x
        linarith
      · have hle_sub : (⨆ x, S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, w i (x i)) ≤
            (⨆ x, (S (Function.update x j y) - ∑ i ∈ Finset.univ.erase j, w i (x i)) + c j) -
              c j := by
          refine ciSup_le fun x ↦ ?_
          have hx := le_ciSup hbdd_shift x
          linarith
        linarith
    rw [hsup, ← hconj_m j j.2]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hS z₀)
  have hu_bdd_non0 : ∀ i : Fin m, i ≠ 0 → ∀ z, |u i z| ≤ 2 * M := fun i hi z ↦ by
    have h1 : u i z = w i z - w i (z₀ i) := by simp [u, c, hi]; ring
    have hwz : w i z = sTransformCoord S i w z := congr_fun (hconj_m i i.2) z
    have hwz0 : w i (z₀ i) = sTransformCoord S i w (z₀ i) := congr_fun (hconj_m i i.2) (z₀ i)
    rw [h1, hwz, hwz0]
    exact sTransformCoord_osc_le hS hBm i z (z₀ i)
  have hu_bdd : ∀ i z, |u i z| ≤ (2 * m + 1) * M := by
    intro i z
    by_cases hi : i = 0
    · subst hi; rw [hu_conj 0]
      have hbdd_erase : ∀ r ∈ Finset.univ.erase (0 : Fin m), ∀ y, |u r y| ≤ 2 * M :=
        fun r hr y ↦ hu_bdd_non0 r (Finset.ne_of_mem_erase hr) y
      refine abs_le.mpr ⟨?_, ciSup_le fun x ↦ ?_⟩
      · have hzero : ∑ r ∈ Finset.univ.erase (0 : Fin m), u r (z₀ r) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by simp [u, c, Finset.ne_of_mem_erase hr]
        have hbdd_u0 : BddAbove (Set.range fun x : ∀ i, Z i ↦
            S (Function.update x 0 z) - ∑ r ∈ Finset.univ.erase 0, u r (x r)) := by
          refine ⟨M + m * (2 * M), ?_⟩
          rintro _ ⟨x, rfl⟩
          have h1 := (le_abs_self _).trans (hS (Function.update x 0 z))
          have h2 := (neg_le_abs _).trans (sum_erase_abs_le (j := 0)
            (fun r hr ↦ hbdd_erase r hr (x r)) (by positivity))
          dsimp only; linarith
        have hle : S (Function.update z₀ 0 z) -
            ∑ r ∈ Finset.univ.erase (0 : Fin m), u r (z₀ r) ≤ sTransformCoord S 0 u z :=
          le_ciSup hbdd_u0 z₀
        linarith [neg_le_of_abs_le (hS (Function.update z₀ 0 z)),
          show (0 : ℝ) ≤ 2 * m * M by positivity]
      · have h1 := (le_abs_self _).trans (hS (Function.update x 0 z))
        have h2 := (neg_le_abs _).trans (sum_erase_abs_le (j := 0)
          (fun r hr ↦ hbdd_erase r hr (x r)) (by positivity))
        linarith
    · exact (hu_bdd_non0 i hi z).trans (by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
        nlinarith)
  refine ⟨u, fun i ↦ hu_conj i ▸ continuous_sTransformCoord hSc hu_bdd i,
    fun x ↦ hu_sum x ▸ hfeas_m x,
    fun x ↦ (hu_sum x).trans_le (Finset.sum_le_sum fun i _ ↦ hle_m i (x i)),
    hu_conj, hu_bdd, fun ε δ hδ hmod i y₁ y₂ hy ↦ ?_⟩
  rw [hu_conj i]
  exact sTransformCoord_dist_le_of_modulus hS hu_bdd hδ hmod i hy

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ρ := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ

private lemma integral_sum_potentials_eq_multiDualObj {m : ℕ} {Z : Fin m → Type*}
    [∀ i, MeasurableSpace (Z i)] {ν : ∀ i, Measure (Z i)} {w : ∀ i, Z i → ℝ}
    {π : Measure (∀ i, Z i)} (hπ : TauCeti.Measure.IsMultiCoupling π ν)
    (hw : ∀ i, Integrable (w i) (ν i)) :
    ∫ x, (∑ i, w i (x i)) ∂π = multiDualObj ν w := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ memLp_one_iff_integrable.mp
    (hπ.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hw i))), multiDualObj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hπ.integral_comp_eval i (hw i).aestronglyMeasurable

private lemma multiDualObj_le_of_sum_le {m : ℕ} {Z : Fin m → Type*}
    [∀ i, MeasurableSpace (Z i)] (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    {u v : ∀ i, Z i → ℝ} (hu : ∀ i, Integrable (u i) (ν i)) (hv : ∀ i, Integrable (v i) (ν i))
    (hle : ∀ x : ∀ i, Z i, ∑ i, u i (x i) ≤ ∑ i, v i (x i)) :
    multiDualObj ν u ≤ multiDualObj ν v := by
  have hπ₀ : TauCeti.Measure.IsMultiCoupling (Measure.pi ν) ν :=
    TauCeti.Measure.isMultiCoupling_pi ν
  rw [← integral_sum_potentials_eq_multiDualObj hπ₀ hu,
    ← integral_sum_potentials_eq_multiDualObj hπ₀ hv]
  exact integral_mono
    (integrable_finsetSum _ fun i _ ↦ memLp_one_iff_integrable.mp
      (hπ₀.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hu i))))
    (integrable_finsetSum _ fun i _ ↦ memLp_one_iff_integrable.mp
      (hπ₀.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hv i)))) hle

private lemma isMultiCoupling_glue_finite {m : ℕ} {Z : Fin m → Type*}
    [∀ i, MeasurableSpace (Z i)] {n : Fin m → ℕ} {q : ∀ i, Z i → Fin (n i)}
    (hq : ∀ i, Measurable (q i)) {ν : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (ν i)]
    {pν : ∀ i, PMF (Fin (n i))} (hpν : ∀ i a, pν i a = ν i ((q i) ⁻¹' {a}))
    (π_fin : TauCeti.FiniteMultiCoupling pν) :
    TauCeti.Measure.IsMultiCoupling
      (∑ idx : (∀ i, Fin (n i)),
        (π_fin.1 idx) • Measure.pi (fun i ↦ (ν i)[|(q i) ⁻¹' {idx i}])) ν := by
  have hfiber_ne : ∀ idx : (∀ i, Fin (n i)), π_fin.1 idx ≠ 0 →
      ∀ i, ν i ((q i) ⁻¹' {idx i}) ≠ 0 := by
    intro idx hne i hzero; apply hne
    have hle : π_fin.1 idx ≤ (π_fin.1.map (Function.eval i)) (idx i) := by
      rw [PMF.map_apply, tsum_fintype]
      have hmem := Finset.single_le_sum
        (f := fun a : ∀ k, Fin (n k) ↦ if idx i = a i then π_fin.1 a else 0)
        (fun _ _ ↦ by positivity) (Finset.mem_univ idx)
      simpa using hmem
    rw [π_fin.map_eval i, hpν i (idx i), hzero] at hle
    exact nonpos_iff_eq_zero.mp hle
  constructor; intro i₀
  rw [Measure.map_finset_sum' (measurable_pi_apply i₀).aemeasurable]
  have hterm : ∀ idx : (∀ i, Fin (n i)),
      Measure.map (Function.eval i₀)
        ((π_fin.1 idx) • Measure.pi (fun i ↦ (ν i)[|(q i) ⁻¹' {idx i}])) =
        (π_fin.1 idx) • (ν i₀)[|(q i₀) ⁻¹' {idx i₀}] := by
    intro idx
    rcases eq_or_ne (π_fin.1 idx) 0 with h0 | hne
    · simp [h0]
    · have _ : ∀ i, IsProbabilityMeasure ((ν i)[|(q i) ⁻¹' {idx i}]) :=
        fun i ↦ ProbabilityTheory.cond_isProbabilityMeasure (hfiber_ne idx hne i)
      rw [Measure.map_smul _ (measurable_pi_apply i₀).aemeasurable,
        (measurePreserving_eval _ i₀).map_eq]
  rw [Finset.sum_congr rfl fun idx _ ↦ hterm idx,
    ← Finset.sum_fiberwise_of_maps_to (g := fun idx : (∀ i, Fin (n i)) ↦ idx i₀)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hgroup : ∀ a : Fin (n i₀),
      ∑ idx ∈ Finset.univ.filter (fun idx : (∀ i, Fin (n i)) ↦ idx i₀ = a),
        (π_fin.1 idx) • (ν i₀)[|(q i₀) ⁻¹' {idx i₀}] =
        ν i₀ ((q i₀) ⁻¹' {a}) • (ν i₀)[|(q i₀) ⁻¹' {a}] := by
    intro a
    have hcongr : ∑ idx ∈ Finset.univ.filter (fun idx : (∀ i, Fin (n i)) ↦ idx i₀ = a),
        (π_fin.1 idx) • (ν i₀)[|(q i₀) ⁻¹' {idx i₀}] =
        ∑ idx ∈ Finset.univ.filter (fun idx : (∀ i, Fin (n i)) ↦ idx i₀ = a),
          (π_fin.1 idx) • (ν i₀)[|(q i₀) ⁻¹' {a}] :=
      Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
    rw [hcongr, ← Finset.sum_smul]; congr 1
    have hmap := congrArg (fun p : PMF (Fin (n i₀)) ↦ p a) (π_fin.map_eval i₀)
    rw [PMF.map_apply, tsum_fintype, hpν i₀ a] at hmap
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans hmap
    by_cases h : idx i₀ = a
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun a _ ↦ hgroup a]
  exact ProbabilityTheory.sum_meas_smul_cond_fiber (hq i₀) (ν i₀)

private lemma exists_sConjugate_compactSpace {m : ℕ} [NeZero m] {Z : Fin m → Type*}
    [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, Nonempty (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    {S : (∀ i, Z i) → ℝ} (hSc : Continuous S) :
    ∃ u : ∀ i, Z i → ℝ,
      (∀ i, Continuous (u i)) ∧
      IsMultiDualFeasible S u ∧
      multiDualObj ν u = multiOTSupValue ν S ∧
      ∀ j : Fin m, u j = sTransformCoord S j u := by
  obtain ⟨M, hM_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
  have hS : ∀ x, |S x| ≤ M := fun x ↦ by simpa using hM_raw x (Set.mem_univ x)
  let z₀ : ∀ i, Z i := fun i ↦ Classical.arbitrary (Z i)
  have hSu : UniformContinuous S := CompactSpace.uniformContinuous_of_continuous hSc
  have h_approx : ∀ k : ℕ, ∃ u : ∀ i, Z i → ℝ,
      (∀ i, Continuous (u i)) ∧
      (∀ x, S x ≤ ∑ i, u i (x i)) ∧
      multiDualObj ν u ≤ multiOTSupValue ν S + 1 / ((k : ℝ) + 1) ∧
      (∀ j : Fin m, u j = sTransformCoord S j u) ∧
      (∀ i z, |u i z| ≤ (2 * m + 1) * M) ∧
      (∀ (ε δ : ℝ), 0 < δ → (∀ ⦃a b⦄, dist a b < δ → dist (S a) (S b) < ε) →
        ∀ i y₁ y₂, dist y₁ y₂ < δ → dist (u i y₁) (u i y₂) ≤ ε) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hSu (ε / 2) (half_pos hε)
    choose n pts q hq hdist using fun i ↦
      TauCeti.exists_measurable_dist_lt (Z i) isCompact_univ.totallyBounded hδ
    let pν : ∀ i, PMF (Fin (n i)) := fun i ↦ ((ν i).map (q i)).toPMF
    have hpν : ∀ i a, pν i a = ν i ((q i) ⁻¹' {a}) := fun i a ↦
      (Measure.toPMF_apply _ a).trans (Measure.map_apply (hq i) (measurableSet_singleton a))
    let C : (∀ i, Fin (n i)) → ℝ := fun idx ↦ -S (fun i ↦ pts i (idx i))
    have _ : Nonempty (Fin m) := ⟨0⟩
    obtain ⟨π_fin, φ_fin, -, hφ_feas, hcost_eq⟩ :=
      TauCeti.exists_cost_eq_finiteMultiDualValue C pν
    let v_step : ∀ i, Z i → ℝ := fun i z ↦
      -φ_fin i (q i z) + if i = 0 then ε / 2 else 0
    have hosc : ∀ z : ∀ i, Z i, |S z - S (fun i ↦ pts i (q i (z i)))| < ε / 2 := by
      intro z
      rw [← Real.dist_eq]
      exact hmod ((dist_pi_lt_iff hδ).mpr fun i ↦ hdist i (z i))
    have hv_feas : ∀ z : ∀ i, Z i, S z ≤ ∑ i, v_step i (z i) := by
      intro z
      have h1 : ∑ i, v_step i (z i) = -(∑ i, φ_fin i (q i (z i))) + ε / 2 := by
        simp [v_step, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have h2 := hφ_feas.sum_le (fun i ↦ q i (z i))
      dsimp [C] at h2
      linarith [(le_abs_self _).trans (hosc z).le]
    let Bφ : ℝ := ∑ i, ∑ a : Fin (n i), |φ_fin i a|
    have hBφ : ∀ i z, |v_step i z| ≤ Bφ + ε := by
      intro i z
      have h1 : |φ_fin i (q i z)| ≤ Bφ := by
        refine (Finset.single_le_sum (f := fun a ↦ |φ_fin i a|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)).trans ?_
        exact Finset.single_le_sum (f := fun r ↦ ∑ a : Fin (n r), |φ_fin r a|)
          (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      dsimp [v_step]; split_ifs
      · calc |-φ_fin i (q i z) + ε / 2|
            ≤ |-φ_fin i (q i z)| + |ε / 2| := abs_add_le _ _
          _ = |φ_fin i (q i z)| + ε / 2 := by rw [abs_neg, abs_of_pos (half_pos hε)]
          _ ≤ Bφ + ε := by linarith
      · simpa using h1.trans (by linarith)
    have hv_dual : multiDualObj ν v_step = -π_fin.cost C + ε / 2 := by
      rw [multiDualObj_apply]
      have hint_step : ∀ i : Fin m,
          ∫ z, v_step i z ∂(ν i) =
            -(∑ a : Fin (n i), ((pν i) a).toReal * φ_fin i a) +
              if i = 0 then ε / 2 else 0 := by
        intro i
        have hm_q : Measurable (fun a : Fin (n i) ↦
            -φ_fin i a + if i = 0 then ε / 2 else 0) := Measurable.of_discrete
        have hpull := integral_map (hq i).aemeasurable hm_q.aestronglyMeasurable (μ := ν i)
        dsimp [v_step]
        rw [← hpull, integral_fintype Integrable.of_finite]
        simp only [measureReal_def, Measure.map_apply (hq i) (measurableSet_singleton _),
          ← hpν i _, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      rw [Finset.sum_congr rfl fun i _ ↦ hint_step i, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← TauCeti.finiteMultiDualValue_def, ← hcost_eq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_left_inj, neg_inj]
      congr!
    let π_glue : Measure (∀ i, Z i) :=
      ∑ idx : (∀ i, Fin (n i)),
        (π_fin.1 idx) • Measure.pi (fun i ↦ (ν i)[|(q i) ⁻¹' {idx i}])
    have hπ_coup : TauCeti.Measure.IsMultiCoupling π_glue ν :=
      isMultiCoupling_glue_finite hq hpν π_fin
    have _ : IsProbabilityMeasure π_glue := hπ_coup.isProbabilityMeasure 0
    have hπ_int : Integrable S π_glue := integrable_of_continuous_compact π_glue hSc
    have hglue_lb : -π_fin.cost C - ε / 2 ≤ ∫ z, S z ∂π_glue := by
      have hsum_int : ∫ z, S z ∂π_glue =
          ∑ idx : (∀ i, Fin (n i)),
            (π_fin.1 idx).toReal *
              ∫ z, S z ∂(Measure.pi (fun i ↦ (ν i)[|(q i) ⁻¹' {idx i}])) := by
        dsimp [π_glue]
        rw [integral_finsetSum_measure
          (fun idx _ ↦ (integrable_of_continuous_compact _ hSc).smul_measure
            (π_fin.1.apply_ne_top idx))]
        exact Finset.sum_congr rfl fun idx _ ↦ by rw [integral_smul_measure, smul_eq_mul]
      rw [hsum_int, TauCeti.FiniteMultiCoupling.cost_def]
      have h1 : -∑ idx : (∀ i, Fin (n i)), C idx * (π_fin.1 idx).toReal - ε / 2 =
          ∑ idx : (∀ i, Fin (n i)),
            (π_fin.1 idx).toReal * (S (fun i ↦ pts i (idx i)) - ε / 2) := by
        simp only [C, neg_mul, Finset.sum_neg_distrib, neg_neg, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        exact congrArg (· - ε / 2) (Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _)
      rw [h1]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      rcases eq_or_ne (π_fin.1 idx) 0 with h0 | hne
      · simp [h0]
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hfib_ne : ∀ i, ν i ((q i) ⁻¹' {idx i}) ≠ 0 := by
          intro i hzero; apply hne
          have hle : π_fin.1 idx ≤ (π_fin.1.map (Function.eval i)) (idx i) := by
            rw [PMF.map_apply, tsum_fintype]
            have hmem := Finset.single_le_sum
              (f := fun a : ∀ k, Fin (n k) ↦ if idx i = a i then π_fin.1 a else 0)
              (fun _ _ ↦ by positivity) (Finset.mem_univ idx)
            simpa using hmem
          rw [π_fin.map_eval i, hpν i (idx i), hzero] at hle
          exact nonpos_iff_eq_zero.mp hle
        let μ_fib : ∀ i, Measure (Z i) := fun i ↦ (ν i)[|(q i) ⁻¹' {idx i}]
        have _ : ∀ i, IsProbabilityMeasure (μ_fib i) :=
          fun i ↦ ProbabilityTheory.cond_isProbabilityMeasure (hfib_ne i)
        have hae_fib : ∀ᵐ z ∂Measure.pi μ_fib, ∀ i, q i (z i) = idx i := by
          rw [ae_all_iff]; intro i
          have hae_i : ∀ᵐ y ∂(μ_fib i), q i y = idx i := by
            rw [ae_iff]; change μ_fib i {y | q i y ≠ idx i} = 0
            dsimp [μ_fib]
            rw [ProbabilityTheory.cond_apply (hq i (measurableSet_singleton (idx i)))]
            have hempty : (q i) ⁻¹' {idx i} ∩ {y | q i y ≠ idx i} = ∅ := by ext y; simp
            rw [hempty, measure_empty, mul_zero]
          exact (measurePreserving_eval μ_fib i).quasiMeasurePreserving.ae hae_i
        have hconst_int : S (fun i ↦ pts i (idx i)) - ε / 2 =
            ∫ _z, (S (fun i ↦ pts i (idx i)) - ε / 2) ∂Measure.pi μ_fib := by simp
        rw [hconst_int]
        refine integral_mono_ae (integrable_const _) (integrable_of_continuous_compact _ hSc) ?_
        filter_upwards [hae_fib] with z hz
        have hpts : (fun i ↦ pts i (idx i)) = (fun i ↦ pts i (q i (z i))) :=
          funext fun i ↦ by rw [hz i]
        rw [hpts]; linarith [(neg_le_abs _).trans (hosc z).le]
    have hsup_ge : ∫ z, S z ∂π_glue ≤ multiOTSupValue ν S := by
      rw [multiOTSupValue_apply]
      refine le_csSup ⟨M, ?_⟩ ⟨π_glue, ⟨hπ_coup, hπ_int⟩, rfl⟩
      rintro _ ⟨π', ⟨hπ', hπ'_int⟩, rfl⟩
      have _ : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure 0
      exact (integral_mono hπ'_int (integrable_const M)
        fun x ↦ (le_abs_self _).trans (hS x)).trans_eq (by simp)
    obtain ⟨u, hu_c, hu_f, hu_le_v, hu_conj, hu_bdd, hu_mod⟩ :=
      exists_regularized_sConjugate hSc hS z₀ hBφ hv_feas
    have hv_int : ∀ i, Integrable (v_step i) (ν i) := fun i ↦
      (Integrable.of_finite (μ := (ν i).map (q i)) (f := fun a ↦
        -φ_fin i a + if i = 0 then ε / 2 else 0)).comp_measurable (hq i)
    have hu_le_dual := multiDualObj_le_of_sum_le ν
      (fun i ↦ integrable_of_continuous_compact (ν i) (hu_c i)) hv_int hu_le_v
    exact ⟨u, hu_c, hu_f, by dsimp [ε] at hv_dual hglue_lb; linarith, hu_conj, hu_bdd, hu_mod⟩
  choose u_seq hu_cont hu_feas hu_obj _ hu_bdd hu_mod using h_approx
  let B_lim : ℝ := (2 * m + 1) * M
  let F_seq : ℕ → ∀ i : Fin m, (Z i →ᵇ ℝ) := fun k i ↦
    BoundedContinuousFunction.mkOfCompact ⟨u_seq k i, hu_cont k i⟩
  have hK_pi : IsCompact (Set.univ.pi fun i : Fin m ↦
      closure (Set.range fun k : ℕ ↦ F_seq k i)) := by
    refine isCompact_univ_pi fun i ↦
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-B_lim) B_lim) isCompact_Icc
        (Set.range fun k : ℕ ↦ F_seq k i) (by rintro _ y ⟨k, rfl⟩; exact abs_le.mp (hu_bdd k i y))
        (fun y ↦ Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp hSu (ε / 2) (half_pos hε)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds y hδ) fun y' hy' ↦ ?_
    rintro ⟨_, k, rfl⟩
    change dist (u_seq k i y) (u_seq k i y') < ε
    exact (hu_mod k (ε / 2) δ hδ hmod i y y' (dist_comm y' y ▸ Metric.mem_ball.mp hy')).trans_lt
      (half_lt_self hε)
  obtain ⟨F_lim, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_pi.tendsto_subseq fun k i _ ↦ subset_closure ⟨k, rfl⟩
  let u_raw : ∀ i, Z i → ℝ := fun i y ↦ F_lim i y
  have hu_raw_pt : ∀ i y, Tendsto (fun k ↦ u_seq (φ k) i y) atTop (𝓝 (u_raw i y)) :=
    fun i y ↦ ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto (F_lim i)).comp
      ((tendsto_pi_nhds.mp hφ_tendsto) i)
  have htendsto_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ},
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) →
        Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
    classical
    intro ι s f g hfg
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hfg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
  have hu_raw_feas : ∀ x, S x ≤ ∑ i, u_raw i (x i) := fun x ↦
    ge_of_tendsto (htendsto_sum Finset.univ fun i _ ↦ hu_raw_pt i (x i))
      (Eventually.of_forall fun k ↦ hu_feas (φ k) x)
  have hu_raw_bdd : ∀ i y, |u_raw i y| ≤ B_lim := fun i y ↦
    le_of_tendsto (continuous_abs.tendsto _ |>.comp (hu_raw_pt i y))
      (Eventually.of_forall fun k ↦ hu_bdd (φ k) i y)
  have hu_raw_dual_le : multiDualObj ν u_raw ≤ multiOTSupValue ν S := by
    have hconv_sum : Tendsto (fun k ↦ multiDualObj ν (u_seq (φ k))) atTop
        (𝓝 (multiDualObj ν u_raw)) := by
      simp_rw [multiDualObj_apply]
      refine htendsto_sum Finset.univ fun i _ ↦
        tendsto_integral_of_dominated_convergence (fun _ ↦ B_lim)
          (fun k ↦ (hu_cont (φ k) i).aestronglyMeasurable) (integrable_const B_lim)
          (fun k ↦ Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hu_bdd (φ k) i y))
          (Eventually.of_forall fun y ↦ hu_raw_pt i y)
    have hrhs : Tendsto (fun k ↦ multiOTSupValue ν S + 1 / ((φ k : ℝ) + 1)) atTop
        (𝓝 (multiOTSupValue ν S)) := by
      have h0 := (tendsto_const_nhds (x := multiOTSupValue ν S)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      simpa only [Function.comp_def, add_zero] using h0
    exact le_of_tendsto_of_tendsto hconv_sum hrhs (Eventually.of_forall fun k ↦ hu_obj (φ k))
  obtain ⟨u, hu_c, hu_f, hu_le_raw, hu_conj_final, -, -⟩ :=
    exists_regularized_sConjugate hSc hS z₀ hu_raw_bdd hu_raw_feas
  refine ⟨u, hu_c, isMultiDualFeasible_iff.mpr hu_f, le_antisymm ?_ ?_, hu_conj_final⟩
  · exact (multiDualObj_le_of_sum_le ν (fun i ↦ integrable_of_continuous_compact (ν i) (hu_c i))
      (fun i ↦ integrable_of_continuous_compact (ν i) (F_lim i).continuous) hu_le_raw).trans
      hu_raw_dual_le
  · rw [multiOTSupValue_apply]
    have hπ₀ : TauCeti.Measure.IsMultiCoupling (Measure.pi ν) ν :=
      TauCeti.Measure.isMultiCoupling_pi ν
    exact csSup_le ⟨_, ⟨Measure.pi ν, ⟨hπ₀, integrable_of_continuous_compact _ hSc⟩, rfl⟩⟩ <| by
      rintro _ ⟨π', ⟨hπ', hs_π'⟩, rfl⟩
      exact integral_le_multiDualObj hπ' hs_π'
        (fun i ↦ integrable_of_continuous_compact (ν i) (hu_c i)) (isMultiDualFeasible_iff.mpr hu_f)

private lemma continuous_iSup_compact {X κ : Type*} [TopologicalSpace X] [TopologicalSpace κ]
    [CompactSpace κ] [Nonempty κ] {F : X × κ → ℝ} (hF : Continuous F) :
    Continuous (fun x : X ↦ ⨆ z : κ, F (x, z)) := by
  have hbdd : ∀ x : X, BddAbove (Set.range fun z : κ ↦ F (x, z)) := fun x ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨C, by rintro _ ⟨z, rfl⟩; exact (le_abs_self _).trans (by simpa using hC z (mem_univ z))⟩
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff']; intro ε hε
  have hcov : ∀ z : κ, ∃ (U : Set X) (V : Set κ), IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ z ∈ V ∧
      ∀ x ∈ U, ∀ w ∈ V, |F (x, w) - F (x₀, z)| < ε / 3 := by
    intro z
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ :=
      mem_nhds_iff.mp (hF.continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity)))
    obtain ⟨U, V, hU_open, hV_open, hxU, hzV, hUV⟩ := isOpen_prod_iff.mp hW_open x₀ z hW_mem
    exact ⟨U, V, hU_open, hV_open, hxU, hzV, fun x hx w hw ↦ by
      simpa [Real.dist_eq] using hW_sub (hUV (Set.mk_mem_prod hx hw))⟩
  choose U V hUo hVo hxU hzV hUV_bd using hcov
  obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzV z⟩)
  filter_upwards [(isOpen_biInter_finset fun z _ ↦ hUo z).mem_nhds
    (Set.mem_iInter₂.mpr fun z _ ↦ hxU z)] with x hx
  have hdiff : ∀ w : κ, |F (x, w) - F (x₀, w)| ≤ 2 * ε / 3 := by
    intro w
    obtain ⟨z, hzt, hwV⟩ := Set.mem_iUnion₂.mp (ht_cover (Set.mem_univ w))
    have := abs_sub_le (F (x, w)) (F (x₀, z)) (F (x₀, w))
    rw [abs_sub_comm (F (x₀, z)) (F (x₀, w))] at this
    linarith [hUV_bd z x (Set.mem_iInter₂.mp hx z hzt) w hwV, hUV_bd z x₀ (hxU z) w hwV]
  have hle1 : (⨆ w : κ, F (x, w)) ≤ (⨆ w : κ, F (x₀, w)) + 2 * ε / 3 :=
    ciSup_le fun w ↦ by linarith [(le_abs_self _).trans (hdiff w), le_ciSup (hbdd x₀) w]
  have hle2 : (⨆ w : κ, F (x₀, w)) ≤ (⨆ w : κ, F (x, w)) + 2 * ε / 3 :=
    ciSup_le fun w ↦ by linarith [(neg_le_abs _).trans (hdiff w), le_ciSup (hbdd x) w]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Compact multi-marginal Kantorovich duality with $s$-conjugate potentials**: for $m \ge 1$
Polish Borel spaces `Y i`, compact subsets `K i ⊆ Y i` carrying probability measures `μ i` with
`μ i (K i) = 1`, and a continuous surplus `s : (∀ i, Y i) → ℝ`, there exist globally continuous
potentials `u : ∀ i, Y i → ℝ` that are integrable, dual-feasible on `∏ i, K i`, achieve strong
duality `multiDualObj μ u = multiOTSupValue μ s`, saturate `∑ i, u i (x i) = s x` on the
topological support of every optimal plan, and satisfy the global $s$-conjugate identities over
`∏ i, K i`. -/
theorem exists_sConjugate_multiPotentials_of_isCompact {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {K : ∀ i, Set (Y i)} (hK : ∀ i, IsCompact (K i))
    (μ : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (μ i)] (hμK : ∀ i, μ i (K i) = 1)
    {s : (∀ i, Y i) → ℝ} (hs : Continuous s) :
    ∃ u : ∀ i, Y i → ℝ,
      (∀ i, Continuous (u i)) ∧
      (∀ i, Integrable (u i) (μ i)) ∧
      (∀ x ∈ Set.univ.pi K, s x ≤ ∑ i, u i (x i)) ∧
      multiDualObj μ u = multiOTSupValue μ s ∧
      (∀ π, IsOptimalMultiPlan μ s π → ∀ x ∈ π.support, x ∈ Set.univ.pi K ∧ ∑ i, u i (x i) = s x) ∧
      ∀ i : Fin m, ∀ y : Y i,
        u i y = ⨆ z : Set.univ.pi K,
          (s (Function.update z.1 i y) - ∑ k ∈ Finset.univ.erase i, u k (z.1 k)) := by
  classical
  have hneK : ∀ i, Nonempty (K i) := fun i ↦ by
    by_contra h
    have hempty : K i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨⟨x, hx⟩⟩
    exact zero_ne_one (hempty ▸ hμK i |>.symm.trans measure_empty |>.symm)
  have hcompK : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have hK_meas : ∀ i, MeasurableSet (K i) := fun i ↦ (hK i).isClosed.measurableSet
  have hμK_compl : ∀ i, μ i (K i)ᶜ = 0 := fun i ↦ (prob_compl_eq_zero_iff (hK_meas i)).mpr (hμK i)
  have hemb : ∀ i, MeasurableEmbedding (Subtype.val : K i → Y i) :=
    fun i ↦ MeasurableEmbedding.subtype_coe (hK_meas i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap Subtype.val
  have hν_map : ∀ i, (ν i).map Subtype.val = μ i := fun i ↦ by
    rw [(hemb i).map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]; exact hμK_compl i
  have hprobν : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ ⟨by
    rw [(hemb i).comap_apply, Set.image_univ, Subtype.range_coe]; exact hμK i⟩
  let ι_pi : (∀ i, K i) → ∀ i, Y i := fun z i ↦ (z i).1
  have hι_cont : Continuous ι_pi := continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_apply i)
  have hι_meas : Measurable ι_pi := Measurable.of_eval fun i ↦
    measurable_subtype_coe.comp (measurable_pi_apply i)
  let k₀ : ∀ i, K i := fun i ↦ @Classical.arbitrary (K i) (hneK i)
  let ret_i (i : Fin m) (y : Y i) : K i := if h : y ∈ K i then ⟨y, h⟩ else k₀ i
  have hret_i_meas (i : Fin m) : Measurable (ret_i i) := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hpre : ret_i i ⁻¹' (Subtype.val ⁻¹' B) =
        (K i ∩ B) ∪ (if (k₀ i).1 ∈ B then (K i)ᶜ else ∅) := by
      ext y; dsimp [ret_i]
      by_cases hy : y ∈ K i <;> by_cases hk : (k₀ i).1 ∈ B <;> simp [hy, hk]
    rw [hpre]
    refine ((hK_meas i).inter hB).union ?_
    split_ifs <;> [exact (hK_meas i).compl; exact MeasurableSet.empty]
  let ret_pi : (∀ i, Y i) → ∀ i, K i := fun x i ↦ ret_i i (x i)
  have hret_meas : Measurable ret_pi :=
    Measurable.of_eval fun i ↦ (hret_i_meas i).comp (measurable_pi_apply i)
  let S : (∀ i, K i) → ℝ := s ∘ ι_pi
  have hK_cm : ∀ i, TopologicalSpace.IsCompletelyMetrizableSpace (K i) :=
    fun i ↦ (hK i).isClosed.isCompletelyMetrizableSpace
  obtain ⟨u_K, huK_cont, huK_feas, huK_dual, huK_conj⟩ :=
    @exists_sConjugate_compactSpace m _ (fun i ↦ K i)
      (fun i ↦ @TopologicalSpace.completelyMetrizableMetric (K i) _ (hK_cm i))
      hcompK hneK _ _ ν hprobν S (hs.comp hι_cont)
  let u : ∀ i, Y i → ℝ := fun i y ↦
    ⨆ z : ∀ k, K k, (s (Function.update (ι_pi z) i y) - ∑ k ∈ Finset.univ.erase i, u_K k (z k))
  have hu_cont : ∀ i, Continuous (u i) := fun i ↦ by
    have hinner : Continuous (fun p : Y i × (∀ k, K k) ↦
        s (Function.update (ι_pi p.2) i p.1) - ∑ k ∈ Finset.univ.erase i, u_K k (p.2 k)) := by
      refine (hs.comp (continuous_pi fun r ↦ ?_)).sub
        (continuous_finsetSum _ fun k _ ↦
          (huK_cont k).comp ((continuous_apply k).comp continuous_snd))
      by_cases hri : r = i
      · subst hri; simpa using continuous_fst
      · have heq : (fun p : Y i × (∀ k, K k) ↦ Function.update (ι_pi p.2) i p.1 r) =
            fun p ↦ (p.2 r).1 := by ext p; simp [hri, ι_pi]
        exact heq ▸ continuous_subtype_val.comp ((continuous_apply r).comp continuous_snd)
    exact continuous_iSup_compact hinner
  have hu_eq_on_K : ∀ i (y : K i), u i y.1 = u_K i y := fun i y ↦ by
    rw [congr_fun (huK_conj i) y]; dsimp [u, sTransformCoord, S]
    congr 1; ext z; congr 2; ext r
    by_cases hri : r = i
    · subst hri; simp [ι_pi]
    · simp [hri, ι_pi]
  have hu_int : ∀ i, Integrable (u i) (μ i) := fun i ↦ by
    rw [← hν_map i, integrable_map_measure (hu_cont i).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable,
      show u i ∘ Subtype.val = u_K i from funext (hu_eq_on_K i)]
    exact integrable_of_continuous_compact (ν i) (huK_cont i)
  have hu_feas_K : ∀ x ∈ Set.univ.pi K, s x ≤ ∑ i, u i (x i) := fun x hx ↦ by
    let z : ∀ i, K i := fun i ↦ ⟨x i, hx i (Set.mem_univ i)⟩
    have h2 : ∑ i, u_K i (z i) = ∑ i, u i (x i) :=
      Finset.sum_congr rfl fun i _ ↦ (hu_eq_on_K i (z i)).symm
    simpa [S, ι_pi, z, h2] using isMultiDualFeasible_iff.mp huK_feas z
  have hπ_compl : ∀ {π : Measure (∀ i, Y i)}, TauCeti.Measure.IsMultiCoupling π μ →
      π (Set.univ.pi K)ᶜ = 0 := fun {π} hπ ↦ by
    have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub ((measure_iUnion_null_iff).mpr fun i ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply i) (hK_meas i).compl, hπ.marginal_eq i]
    exact hμK_compl i
  have hs_int_of_coup : ∀ {π : Measure (∀ i, Y i)}, TauCeti.Measure.IsMultiCoupling π μ →
      Integrable s π := fun {π} hπ ↦ by
    have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure 0
    have hae_K : ∀ᵐ x ∂π, x ∈ Set.univ.pi K := ae_iff.mpr (hπ_compl hπ)
    have hon : IntegrableOn s (Set.univ.pi K) π :=
      hs.continuousOn.integrableOn_compact (isCompact_univ_pi hK)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hae_K] at hon
  have hsup_eq : multiOTSupValue ν S = multiOTSupValue μ s := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hs.continuousOn
    have hbdd_K : BddAbove ((fun π ↦ ∫ z, S z ∂π) ''
        {π | TauCeti.Measure.IsMultiCoupling π ν ∧ Integrable S π}) := by
      refine ⟨M₀, ?_⟩
      rintro _ ⟨π_K, ⟨hπ_K, hs_K⟩, rfl⟩
      have _ : IsProbabilityMeasure π_K := hπ_K.isProbabilityMeasure 0
      have hle_M₀ : ∀ z : ∀ i, K i, S z ≤ M₀ := fun z ↦ by
        have h1 : |s (ι_pi z)| ≤ M₀ := by simpa using hM₀ (ι_pi z) (fun i _ ↦ (z i).2)
        exact (le_abs_self (s (ι_pi z))).trans h1
      exact (integral_mono hs_K (integrable_const M₀) hle_M₀).trans_eq (by simp)
    have hbdd_Y : BddAbove ((fun π ↦ ∫ x, s x ∂π) ''
        {π | TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π}) := by
      refine ⟨M₀, ?_⟩
      rintro _ ⟨π, ⟨hπ, hs_π⟩, rfl⟩
      have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure 0
      have hae_le_M₀ : ∀ᵐ x ∂π, s x ≤ M₀ :=
        (ae_iff.mpr (hπ_compl hπ)).mono fun x hx ↦ by
          have h1 : |s x| ≤ M₀ := by simpa using hM₀ x hx
          exact (le_abs_self (s x)).trans h1
      exact (integral_mono_ae hs_π (integrable_const M₀) hae_le_M₀).trans_eq (by simp)
    rw [multiOTSupValue_apply, multiOTSupValue_apply]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨Measure.pi ν, ⟨TauCeti.Measure.isMultiCoupling_pi ν,
          integrable_of_continuous_compact _ (hs.comp hι_cont)⟩, rfl⟩⟩ ?_
      rintro _ ⟨π_K, ⟨hπ_K, _⟩, rfl⟩
      let π : Measure (∀ i, Y i) := π_K.map ι_pi
      have hπ : TauCeti.Measure.IsMultiCoupling π μ := ⟨fun i ↦ by
        rw [Measure.map_map (measurable_pi_apply i) hι_meas]
        change Measure.map (Subtype.val ∘ Function.eval i) π_K = μ i
        rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
          hπ_K.marginal_eq i, hν_map i]⟩
      have hs_π : Integrable s π := hs_int_of_coup hπ
      have hint_eq : ∫ z, S z ∂π_K = ∫ x, s x ∂π :=
        (integral_map hι_meas.aemeasurable hs_π.aestronglyMeasurable).symm
      dsimp only
      rw [hint_eq]
      exact le_csSup hbdd_Y ⟨π, ⟨hπ, hs_π⟩, rfl⟩
    · refine csSup_le ⟨_, ⟨Measure.pi μ, ⟨TauCeti.Measure.isMultiCoupling_pi μ,
          hs_int_of_coup (TauCeti.Measure.isMultiCoupling_pi μ)⟩, rfl⟩⟩ ?_
      rintro _ ⟨π, ⟨hπ, hs_π⟩, rfl⟩
      have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure 0
      let π_K : Measure (∀ i, K i) := π.map ret_pi
      have hπK_map : π_K.map ι_pi = π := by
        rw [Measure.map_map hι_meas hret_meas]
        have hae_id : ι_pi ∘ ret_pi =ᵐ[π] id :=
          (ae_iff.mpr (hπ_compl hπ)).mono fun x hx ↦ funext fun i ↦ by
            dsimp [ι_pi, ret_pi, ret_i]
            have hxi : x i ∈ K i := hx i (Set.mem_univ i)
            simp [hxi]
        rw [Measure.map_congr hae_id, Measure.map_id]
      have hπK_coup : TauCeti.Measure.IsMultiCoupling π_K ν := ⟨fun i ↦ (hemb i).map_injective <| by
        rw [Measure.map_map measurable_subtype_coe (measurable_pi_apply i), hν_map i]
        change Measure.map (Function.eval i ∘ ι_pi) π_K = μ i
        rw [← Measure.map_map (measurable_pi_apply i) hι_meas, hπK_map]
        exact hπ.marginal_eq i⟩
      have _ : IsProbabilityMeasure π_K := hπK_coup.isProbabilityMeasure 0
      have hSK_int : Integrable S π_K := integrable_of_continuous_compact π_K (hs.comp hι_cont)
      have hint_eq : ∫ x, s x ∂π = ∫ z, S z ∂π_K := by
        conv_lhs => rw [← hπK_map]
        have haesm : AEStronglyMeasurable s (π_K.map ι_pi) :=
          hπK_map.symm ▸ hs_π.aestronglyMeasurable
        rw [integral_map hι_meas.aemeasurable haesm]; rfl
      dsimp only
      rw [hint_eq]
      exact le_csSup hbdd_K ⟨π_K, ⟨hπK_coup, hSK_int⟩, rfl⟩
  have hdual_eq : multiDualObj μ u = multiOTSupValue μ s := by
    rw [← hsup_eq, ← huK_dual, multiDualObj_apply, multiDualObj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hν_map i, integral_map measurable_subtype_coe.aemeasurable
      ((hν_map i).symm ▸ (hu_int i).aestronglyMeasurable)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ hu_eq_on_K i y)
  refine ⟨u, hu_cont, hu_int, hu_feas_K, hdual_eq, ?_, ?_⟩
  · intro π hopt x hx_supp
    obtain ⟨hπ, hs_π, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
    have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure 0
    have hint_sum : Integrable (fun w : ∀ i, Y i ↦ ∑ i, u i (w i)) π :=
      integrable_finsetSum Finset.univ fun i _ ↦ memLp_one_iff_integrable.mp
        (hπ.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hu_int i)))
    have hsum_int := integral_sum_potentials_eq_multiDualObj hπ hu_int
    have haeK : ∀ᵐ w ∂π, w ∈ Set.univ.pi K := ae_iff.mpr (hπ_compl hπ)
    have hval_eq : ∫ w, s w ∂π = multiDualObj μ u := by
      refine le_antisymm ?_ ?_
      · rw [← hsum_int]; exact integral_mono_ae hs_π hint_sum (haeK.mono hu_feas_K)
      · rw [hdual_eq, multiOTSupValue_apply]
        exact csSup_le ⟨_, ⟨π, ⟨hπ, hs_π⟩, rfl⟩⟩ <| by
          rintro _ ⟨π', ⟨hπ', hs_π'⟩, rfl⟩; exact hmax π' hπ' hs_π'
    have hae_eq : (fun w ↦ (∑ i, u i (w i)) - s w) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (haeK.mono fun w hw ↦ sub_nonneg.mpr (hu_feas_K w hw))
        (hint_sum.sub hs_π)).mp (by rw [integral_sub hint_sum hs_π, hsum_int, hval_eq, sub_self])
    let C_contact : Set (∀ i, Y i) := Set.univ.pi K ∩ {w | ∑ i, u i (w i) = s w}
    have hC_closed : IsClosed C_contact :=
      (isCompact_univ_pi hK).isClosed.inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (hu_cont i).comp (continuous_apply i)) hs)
    have hC_null : π C_contactᶜ = 0 := ae_iff.mp <| by
      filter_upwards [haeK, hae_eq] with w hw h0 using ⟨hw, sub_eq_zero.mp h0⟩
    by_contra hx_not
    have hpos := (Measure.mem_support_iff_forall x).mp hx_supp C_contactᶜ
      (hC_closed.isOpen_compl.mem_nhds hx_not)
    exact hpos.ne' hC_null
  · intro i y; dsimp [u]
    have hrange : (Set.range fun z : ∀ k, K k ↦
        s (Function.update (ι_pi z) i y) - ∑ k ∈ Finset.univ.erase i, u_K k (z k)) =
        (Set.range fun z : Set.univ.pi K ↦
          s (Function.update z.1 i y) - ∑ k ∈ Finset.univ.erase i, u k (z.1 k)) := by
      ext r; simp only [Set.mem_range]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨⟨ι_pi z, fun k _ ↦ (z k).2⟩, ?_⟩
        rw [Finset.sum_congr rfl fun k _ ↦ hu_eq_on_K k (z k)]
      · rintro ⟨x, rfl⟩
        refine ⟨fun k ↦ ⟨x.1 k, x.2 k (Set.mem_univ k)⟩, ?_⟩
        rw [Finset.sum_congr rfl fun k _ ↦ (hu_eq_on_K k ⟨x.1 k, x.2 k (Set.mem_univ k)⟩).symm]
    rw [iSup, iSup, hrange]

/-- Two-point coordinate-swap inequality on the topological support of any optimal multi-marginal
plan on compact Polish Borel domains: swapping a single coordinate `i` between two support points
`z, z' ∈ π.support` cannot strictly increase the total surplus. -/
theorem surplus_add_ge_update_swap_of_mem_support {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {K : ∀ i, Set (Y i)} (hK : ∀ i, IsCompact (K i))
    {μ : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (μ i)] (hμK : ∀ i, μ i (K i) = 1)
    {s : (∀ i, Y i) → ℝ} (hs : Continuous s)
    {π : Measure (∀ i, Y i)} (hopt : IsOptimalMultiPlan μ s π)
    {z z' : ∀ i, Y i} (hz : z ∈ π.support) (hz' : z' ∈ π.support) (i : Fin m) :
    s (Function.update z i (z' i)) + s (Function.update z' i (z i)) ≤ s z + s z' := by
  classical
  obtain ⟨u, -, -, hu_feas, -, hu_supp, -⟩ :=
    exists_sConjugate_multiPotentials_of_isCompact hK μ hμK hs
  obtain ⟨hzK, hz_eq⟩ := hu_supp π hopt z hz
  obtain ⟨hz'K, hz'_eq⟩ := hu_supp π hopt z' hz'
  have h1 := hu_feas (Function.update z i (z' i)) fun r _ ↦ by
    by_cases hri : r = i <;> [subst hri; skip] <;> simp [*, hzK _ (mem_univ _), hz'K _ (mem_univ _)]
  have h2 := hu_feas (Function.update z' i (z i)) fun r _ ↦ by
    by_cases hri : r = i <;> [subst hri; skip] <;> simp [*, hzK _ (mem_univ _), hz'K _ (mem_univ _)]
  have hsum_swap :
      (∑ r, u r (Function.update z i (z' i) r)) + (∑ r, u r (Function.update z' i (z i) r)) =
        (∑ r, u r (z r)) + ∑ r, u r (z' r) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hri : r = i <;> [subst hri; skip] <;> simp [*, add_comm]
  linarith

/-- Specialization of compact $s$-conjugate Kantorovich duality to the $d = 2$ augmented
3-marginal problem `(augMarginals α ![μ₁, μ₂], effectiveSurplus b')`: yields continuous potentials
`(u₀, u₁, u₂)` with `u₀` globally convex on `ℝ`, dual feasibility on `[α 0, α 1] × X₁ × X₂`,
complementary slackness on `π.support` for every optimal augmented plan `π`, and exact supremal
conjugacy formulas for `u₀` and `u₁`. -/
theorem exists_sConjugate_augPotentials_dim2 {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : Continuous b) :
    ∃ (u₀ : ℝ → ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous u₀ ∧ Continuous u₁ ∧ Continuous u₂ ∧
      ConvexOn ℝ Set.univ u₀ ∧
      (∀ a ∈ Set.Icc (α 0) (α 1), ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂,
        a * b (x₁, x₂) ≤ u₀ a + u₁ x₁ + u₂ x₂) ∧
      (∀ π, IsOptimalMultiPlan
          (augMarginals α ![μ₁, μ₂]) (effectiveSurplus (fun x ↦ b (x 0, x 1))) π →
        ∀ z ∈ π.support,
          z 0 ∈ Set.Icc (α 0) (α 1) ∧ z 1 ∈ X₁ ∧ z 2 ∈ X₂ ∧
            u₀ (z 0) + u₁ (z 1) + u₂ (z 2) = @HMul.hMul ℝ ℝ ℝ _ (z 0) (b (z 1, z 2))) ∧
      (∀ a : ℝ, u₀ a =
        sSup ((fun p : X₁ × X₂ ↦ a * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) '' Set.univ)) ∧
      (∀ x₁ : EuclideanSpace ℝ (Fin n), u₁ x₁ =
        sSup ((fun p : Set.Icc (α 0) (α 1) × X₂ ↦
          p.1.1 * b (x₁, p.2.1) - u₀ p.1.1 - u₂ p.2.1) '' Set.univ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin 3 → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E)
  let K : ∀ i : Fin 3, Set (Y i) :=
    Fin.cases (motive := fun i ↦ Set (Y i)) (Set.Icc (α 0) (α 1) : Set ℝ)
      (Fin.cases (motive := fun _ ↦ Set E) X₁ (fun _ ↦ X₂))
  have hK : ∀ i : Fin 3, IsCompact (K i) :=
    Fin.cases (motive := fun i ↦ IsCompact (K i))
      (isCompact_Icc : IsCompact (Set.Icc (α 0) (α 1)))
      (Fin.cases (motive := fun j ↦ IsCompact (K j.succ))
        (hX₁ : IsCompact X₁) (fun _ ↦ (hX₂ : IsCompact X₂)))
  let μ : ∀ i : Fin 3, Measure (Y i) := augMarginals α ![μ₁, μ₂]
  have _ : ∀ i : Fin 3, IsProbabilityMeasure (μ i) :=
    Fin.cases (motive := fun i ↦ IsProbabilityMeasure (μ i))
      ((augMarginals_zero α ![μ₁, μ₂]).symm.ndrec (motive := fun ν ↦ IsProbabilityMeasure ν)
        (isProbabilityMeasure_spectralMeasure hα))
      (Fin.cases (motive := fun j ↦ IsProbabilityMeasure (μ j.succ))
        ((augMarginals_succ α ![μ₁, μ₂] 0).symm.ndrec (motive := fun ν ↦ IsProbabilityMeasure ν)
          (‹IsProbabilityMeasure μ₁› : IsProbabilityMeasure (![μ₁, μ₂] 0)))
        (fun j ↦ by
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          exact (augMarginals_succ α ![μ₁, μ₂] 1).symm.ndrec
            (motive := fun ν ↦ IsProbabilityMeasure ν)
            (‹IsProbabilityMeasure μ₂› : IsProbabilityMeasure (![μ₁, μ₂] 1))))
  have hμ0K0 : spectralMeasure α (Set.Icc (α 0) (α 1)) = 1 := by
    rw [spectralMeasure_def,
      Measure.map_apply_of_aemeasurable hα.aemeasurable_restrict_Ioo measurableSet_Icc,
      Measure.restrict_apply' measurableSet_Ioo,
      Set.inter_eq_right.mpr fun m hm ↦ hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm),
      Real.volume_Ioo]
    norm_num
  have hμK : ∀ i : Fin 3, μ i (K i) = 1 :=
    Fin.cases (motive := fun i ↦ μ i (K i) = 1)
      ((augMarginals_zero α ![μ₁, μ₂]).symm.ndrec
        (motive := fun ν ↦ ν (K 0) = 1) hμ0K0)
      (Fin.cases (motive := fun j ↦ μ j.succ (K j.succ) = 1)
        ((augMarginals_succ α ![μ₁, μ₂] 0).symm.ndrec
          (motive := fun ν ↦ ν (K (Fin.succ 0)) = 1) hμ₁X₁)
        (fun j ↦ by
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          exact (augMarginals_succ α ![μ₁, μ₂] 1).symm.ndrec
            (motive := fun ν ↦ ν (K (Fin.succ 1)) = 1) hμ₂X₂))
  let s : (∀ i : Fin 3, Y i) → ℝ := effectiveSurplus (fun x : Fin 2 → E ↦ b (x 0, x 1))
  have hs_cont : Continuous s := by
    have hs_eq : s = fun z : ∀ i : Fin 3, Y i ↦
        @HMul.hMul ℝ ℝ ℝ _ (z 0) (b (z 1, z 2)) :=
      funext fun z ↦ effectiveSurplus_apply _ z
    rw [hs_eq]
    have hp0 : Continuous (fun z : ∀ i : Fin 3, Y i ↦ (z 0 : ℝ)) := continuous_apply (0 : Fin 3)
    have hp1 : Continuous (fun z : ∀ i : Fin 3, Y i ↦ (z 1 : E)) := continuous_apply (1 : Fin 3)
    have hp2 : Continuous (fun z : ∀ i : Fin 3, Y i ↦ (z 2 : E)) := continuous_apply (2 : Fin 3)
    exact Continuous.mul hp0 (hb.comp (hp1.prodMk hp2))
  have _ : Nonempty X₁ := by
    by_contra h
    have hempty : X₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨⟨x, hx⟩⟩
    exact zero_ne_one ((hempty ▸ hμ₁X₁).symm.trans measure_empty).symm
  have _ : Nonempty (Set.Icc (α 0) (α 1)) :=
    ⟨⟨α 0, left_mem_Icc.mpr ((isBoundedSpectralFunction_iff.mp hα).2
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one)⟩⟩
  obtain ⟨u, hu_cont, -, hu_feas, -, hu_supp, hu_conj⟩ :=
    exists_sConjugate_multiPotentials_of_isCompact (Y := Y) (K := K) hK μ hμK hs_cont
  let u₀ : ℝ → ℝ := u 0
  let u₁ : E → ℝ := u 1
  let u₂ : E → ℝ := u 2
  have hu₀_formula : ∀ a : ℝ, u₀ a =
      sSup ((fun p : X₁ × X₂ ↦ a * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) '' Set.univ) := by
    intro a; rw [Set.image_univ]; dsimp [u₀]; rw [hu_conj 0 a, iSup]
    congr 1; ext r; simp only [Set.mem_range]
    have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(⟨z.1 1, z.2 1 (mem_univ 1)⟩, ⟨z.1 2, z.2 2 (mem_univ 2)⟩), ?_⟩
      have hs_upd : s (Function.update z.1 0 (a : Y 0)) = a * b (z.1 1, z.1 2) := by
        dsimp [s]; rw [effectiveSurplus_apply]
        have h0 : Function.update z.1 0 (a : Y 0) 0 = a :=
          @Function.update_self (Fin 3) Y _ 0 (a : Y 0) z.1
        have h1 : Function.update z.1 0 (a : Y 0) 1 = z.1 1 :=
          @Function.update_of_ne (Fin 3) Y _ 1 0 (by decide) (a : Y 0) z.1
        have h2 : Function.update z.1 0 (a : Y 0) 2 = z.1 2 :=
          @Function.update_of_ne (Fin 3) Y _ 2 0 (by decide) (a : Y 0) z.1
        change @HMul.hMul ℝ ℝ ℝ _ (Function.update z.1 0 (a : Y 0) 0)
          (b (Function.update z.1 0 (a : Y 0) 1, Function.update z.1 0 (a : Y 0) 2)) = _
        rw [h0, h1, h2]
      rw [hs_upd, herase, Finset.sum_pair (by decide)]
      dsimp [u₁, u₂]; ring
    · rintro ⟨p, rfl⟩
      let a₀ := Classical.arbitrary (Set.Icc (α 0) (α 1))
      let z0 : ∀ i : Fin 3, Y i := Fin.cases a₀.1 (Fin.cases p.1.1 (fun _ ↦ p.2.1))
      have hz0_mem : z0 ∈ Set.univ.pi K :=
        Fin.cases (motive := fun i ↦ i ∈ Set.univ → z0 i ∈ K i)
          (fun _ ↦ a₀.2) (Fin.cases (fun _ ↦ p.1.2) (fun _ _ ↦ p.2.2))
      refine ⟨⟨z0, hz0_mem⟩, ?_⟩
      have hs_upd : s (Function.update z0 0 (a : Y 0)) = a * b (p.1.1, p.2.1) := by
        dsimp [s]; rw [effectiveSurplus_apply]
        have h0 : Function.update z0 0 (a : Y 0) 0 = a :=
          @Function.update_self (Fin 3) Y _ 0 (a : Y 0) z0
        have h1 : Function.update z0 0 (a : Y 0) 1 = p.1.1 :=
          @Function.update_of_ne (Fin 3) Y _ 1 0 (by decide) (a : Y 0) z0
        have h2 : Function.update z0 0 (a : Y 0) 2 = p.2.1 :=
          @Function.update_of_ne (Fin 3) Y _ 2 0 (by decide) (a : Y 0) z0
        change @HMul.hMul ℝ ℝ ℝ _ (Function.update z0 0 (a : Y 0) 0)
          (b (Function.update z0 0 (a : Y 0) 1, Function.update z0 0 (a : Y 0) 2)) = _
        rw [h0, h1, h2]
      dsimp only
      rw [hs_upd, herase, Finset.sum_pair (by decide)]
      have hz1 : z0 1 = p.1.1 := rfl
      have hz2 : z0 2 = p.2.1 := rfl
      rw [hz1, hz2]; dsimp [u₁, u₂]; ring
  have hu₁_formula : ∀ x₁ : E, u₁ x₁ =
      sSup ((fun p : Set.Icc (α 0) (α 1) × X₂ ↦
        p.1.1 * b (x₁, p.2.1) - u₀ p.1.1 - u₂ p.2.1) '' Set.univ) := by
    intro x₁; rw [Set.image_univ]; dsimp [u₁]; rw [hu_conj 1 x₁, iSup]
    congr 1; ext r; simp only [Set.mem_range]
    have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(⟨z.1 0, z.2 0 (mem_univ 0)⟩, ⟨z.1 2, z.2 2 (mem_univ 2)⟩), ?_⟩
      have hs_upd : s (Function.update z.1 1 (x₁ : Y 1)) =
          @HMul.hMul ℝ ℝ ℝ _ (z.1 0) (b (x₁, z.1 2)) := by
        dsimp [s]; rw [effectiveSurplus_apply]
        have h0 : Function.update z.1 1 (x₁ : Y 1) 0 = z.1 0 :=
          @Function.update_of_ne (Fin 3) Y _ 0 1 (by decide) (x₁ : Y 1) z.1
        have h1 : Function.update z.1 1 (x₁ : Y 1) 1 = x₁ :=
          @Function.update_self (Fin 3) Y _ 1 (x₁ : Y 1) z.1
        have h2 : Function.update z.1 1 (x₁ : Y 1) 2 = z.1 2 :=
          @Function.update_of_ne (Fin 3) Y _ 2 1 (by decide) (x₁ : Y 1) z.1
        change @HMul.hMul ℝ ℝ ℝ _ (Function.update z.1 1 (x₁ : Y 1) 0)
          (b (Function.update z.1 1 (x₁ : Y 1) 1, Function.update z.1 1 (x₁ : Y 1) 2)) = _
        rw [h0, h1, h2]
      rw [hs_upd, herase, Finset.sum_pair (by decide)]
      dsimp [u₀, u₂]
      change @HMul.hMul ℝ ℝ ℝ _ (z.1 0) (b (x₁, z.1 2)) - u 0 (z.1 0) - u 2 (z.1 2) =
        @HMul.hMul ℝ ℝ ℝ _ (z.1 0) (b (x₁, z.1 2)) - (u 0 (z.1 0) + u 2 (z.1 2))
      ring
    · rintro ⟨p, rfl⟩
      let q₁ := Classical.arbitrary X₁
      let z0 : ∀ i : Fin 3, Y i := Fin.cases p.1.1 (Fin.cases q₁.1 (fun _ ↦ p.2.1))
      have hz0_mem : z0 ∈ Set.univ.pi K :=
        Fin.cases (motive := fun i ↦ i ∈ Set.univ → z0 i ∈ K i)
          (fun _ ↦ p.1.2) (Fin.cases (fun _ ↦ q₁.2) (fun _ _ ↦ p.2.2))
      refine ⟨⟨z0, hz0_mem⟩, ?_⟩
      have hs_upd : s (Function.update z0 1 (x₁ : Y 1)) = p.1.1 * b (x₁, p.2.1) := by
        dsimp [s]; rw [effectiveSurplus_apply]
        have h0 : Function.update z0 1 (x₁ : Y 1) 0 = p.1.1 :=
          @Function.update_of_ne (Fin 3) Y _ 0 1 (by decide) (x₁ : Y 1) z0
        have h1 : Function.update z0 1 (x₁ : Y 1) 1 = x₁ :=
          @Function.update_self (Fin 3) Y _ 1 (x₁ : Y 1) z0
        have h2 : Function.update z0 1 (x₁ : Y 1) 2 = p.2.1 :=
          @Function.update_of_ne (Fin 3) Y _ 2 1 (by decide) (x₁ : Y 1) z0
        change @HMul.hMul ℝ ℝ ℝ _ (Function.update z0 1 (x₁ : Y 1) 0)
          (b (Function.update z0 1 (x₁ : Y 1) 1, Function.update z0 1 (x₁ : Y 1) 2)) = _
        rw [h0, h1, h2]
      dsimp only
      rw [hs_upd, herase, Finset.sum_pair (by decide)]
      have hz0 : z0 0 = p.1.1 := rfl
      have hz2 : z0 2 = p.2.1 := rfl
      rw [hz0, hz2]; dsimp [u₀, u₂]; ring
  have hu₀_conv : ConvexOn ℝ Set.univ u₀ := by
    have _ : CompactSpace X₁ := isCompact_iff_compactSpace.mp hX₁
    have _ : CompactSpace X₂ := isCompact_iff_compactSpace.mp hX₂
    have _ : Nonempty X₂ := by
      by_contra h
      have hempty : X₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨⟨x, hx⟩⟩
      exact zero_ne_one ((hempty ▸ hμ₂X₂).symm.trans measure_empty).symm
    have hu1c : Continuous u₁ := hu_cont 1
    have hu2c : Continuous u₂ := hu_cont 2
    have hbdd : ∀ a : ℝ, BddAbove
        (Set.range fun p : X₁ × X₂ ↦ a * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) := fun a ↦ by
      have hc : Continuous (fun p : X₁ × X₂ ↦ a * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) :=
        (continuous_const.mul (hb.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))).sub
          (hu1c.comp (continuous_subtype_val.comp continuous_fst)) |>.sub
          (hu2c.comp (continuous_subtype_val.comp continuous_snd))
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨C, by
        rintro _ ⟨p, rfl⟩
        exact (le_abs_self _).trans (by simpa using hC p (mem_univ p))⟩
    refine ⟨convex_univ, fun a₁ _ a₂ _ t₁ t₂ ht₁ ht₂ ht_sum ↦ ?_⟩
    rw [hu₀_formula (t₁ • a₁ + t₂ • a₂), hu₀_formula a₁, hu₀_formula a₂]
    simp_rw [Set.image_univ, sSup_range]
    refine ciSup_le fun p ↦ ?_
    simp only [smul_eq_mul]
    have halg : (t₁ * a₁ + t₂ * a₂) * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1 =
        t₁ * (a₁ * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) +
          t₂ * (a₂ * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1) := by
      calc (t₁ * a₁ + t₂ * a₂) * b (p.1.1, p.2.1) - u₁ p.1.1 - u₂ p.2.1
          = (t₁ * a₁ + t₂ * a₂) * b (p.1.1, p.2.1) - (t₁ + t₂) * (u₁ p.1.1 + u₂ p.2.1) := by
            rw [ht_sum]; ring
        _ = _ := by ring
    rw [halg]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbdd a₁) p) ht₁)
      (mul_le_mul_of_nonneg_left (le_ciSup (hbdd a₂) p) ht₂)
  refine ⟨u₀, u₁, u₂, hu_cont 0, hu_cont 1, hu_cont 2, hu₀_conv, ?_, ?_, hu₀_formula, hu₁_formula⟩
  · intro a ha x₁ hx₁ x₂ hx₂
    let z : ∀ i : Fin 3, Y i := Fin.cases a (Fin.cases x₁ (fun _ ↦ x₂))
    have hz_mem : z ∈ Set.univ.pi K :=
      Fin.cases (motive := fun i ↦ i ∈ Set.univ → z i ∈ K i)
        (fun _ ↦ ha) (Fin.cases (fun _ ↦ hx₁) (fun _ _ ↦ hx₂))
    have h := hu_feas z hz_mem
    rw [Fin.sum_univ_three] at h
    dsimp [s] at h
    rw [effectiveSurplus_apply] at h
    have hz0 : z 0 = a := rfl
    have hz1 : z 1 = x₁ := rfl
    have hz2 : z 2 = x₂ := rfl
    change @HMul.hMul ℝ ℝ ℝ _ (z 0) (b (z 1, z 2)) ≤ u₀ (z 0) + u₁ (z 1) + u₂ (z 2) at h
    simpa only [hz0, hz1, hz2] using h
  · intro π hopt z hz
    obtain ⟨hzK, hz_eq⟩ := hu_supp π hopt z hz
    rw [Fin.sum_univ_three] at hz_eq
    refine ⟨hzK 0 (mem_univ 0), hzK 1 (mem_univ 1), hzK 2 (mem_univ 2), ?_⟩
    dsimp [s] at hz_eq
    rw [effectiveSurplus_apply] at hz_eq
    simpa [u₀, u₁, u₂, add_assoc] using hz_eq

end Papers.arxiv_2211_07694
