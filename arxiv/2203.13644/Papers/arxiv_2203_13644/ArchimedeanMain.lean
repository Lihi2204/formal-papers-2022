module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2203_13644.ArchimedeanVitali
import Papers.arxiv_2203_13644.GirardNewton

/-!
# Archimedean Vinogradov Almost-Solution Rigidity (`\label{prop: arch main}`)

This module formalizes Appendix A.1 (`\label{prop: arch main}`) of Hickman–Wright
(`arXiv:2203.13644`):

1. `archimedean_main_proposition`: for any finite-dimensional normed `ℝ`-algebra field `K` and
   `n : ℕ`, there exists `C ≥ 1` (depending only on `K` and `n`) such that if `x, y : Fin n → K`
   lie in the unit ball and their first `n` power sums agree within `N ^ (-n)` (`N ≥ 1`), then
   `‖x j - y (σ j)‖ ≤ C * N⁻¹` for some permutation `σ : Equiv.Perm (Fin n)`.
2. `archimedean_main_real`, `archimedean_main_complex`: direct specializations to `ℝ` and `ℂ`.
3. `archimedean_main_witness_real`, `archimedean_main_witness_complex`: non-vacuity witnesses for
   `n = 2` forcing the non-identity permutation `Equiv.swap 0 1`.

## Source correspondence

- Appendix A.1 (`\label{prop: arch main}`): `archimedean_main_proposition`,
  `archimedean_main_real`, `archimedean_main_complex`.
-/

public section

namespace Papers.arxiv_2203_13644

noncomputable section

/-! ### 1. Archimedean superclusters and finite-graph pigeonhole -/

section ArchimedeanSuperclusters

private def archEvalSum {K : Type*} {n : ℕ} (x y : Fin n → K) : Fin n ⊕ Fin n → K
  | Sum.inl i => x i
  | Sum.inr j => y j

private def archSuperclusterRel {K : Type*} [NormedField K] {n : ℕ} (x y : Fin n → K)
    (δ : ℝ) (u v : Fin n ⊕ Fin n) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ‖archEvalSum x y a - archEvalSum x y b‖ ≤ δ) u v

private lemma archSuperclusterRel_equivalence {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) : Equivalence (archSuperclusterRel x y δ) where
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact (Relation.ReflTransGen.single (by simpa [norm_sub_rev] using hbc)).trans ih
  trans h1 h2 := Relation.ReflTransGen.trans h1 h2

private lemma archSuperclusterRel_mono {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {u v : Fin n ⊕ Fin n}
    (h : archSuperclusterRel x y δ₁ u v) :
    archSuperclusterRel x y δ₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ hstep ↦ le_trans hstep hδ) _ _ h

private def archSuperclusterSetoid {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) : Setoid (Fin n ⊕ Fin n) :=
  ⟨archSuperclusterRel x y δ, archSuperclusterRel_equivalence x y δ⟩

private abbrev ArchSupercluster {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) :=
  Quotient (archSuperclusterSetoid x y δ)

private def archSuperclusterU {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) (m : ArchSupercluster x y δ) : Finset (Fin n) :=
  @Finset.filter _ (fun i : Fin n ↦ Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl i) = m)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private def archSuperclusterV {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) (m : ArchSupercluster x y δ) : Finset (Fin n) :=
  @Finset.filter _ (fun j : Fin n ↦ Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr j) = m)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_archSuperclusterU {K : Type*} [NormedField K] {n : ℕ}
    {x y : Fin n → K} {δ : ℝ} {m : ArchSupercluster x y δ} {i : Fin n} :
    i ∈ archSuperclusterU x y δ m ↔
      Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl i) = m := by
  simp [archSuperclusterU]

private lemma mem_archSuperclusterV {K : Type*} [NormedField K] {n : ℕ}
    {x y : Fin n → K} {δ : ℝ} {m : ArchSupercluster x y δ} {j : Fin n} :
    j ∈ archSuperclusterV x y δ m ↔
      Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr j) = m := by
  simp [archSuperclusterV]

private lemma norm_sub_le_of_archSuperclusterRel {K : Type*} [NormedField K] {n : ℕ}
    {x y : Fin n → K} {δ : ℝ} (hδ : 0 ≤ δ) {u v : Fin n ⊕ Fin n}
    (h : archSuperclusterRel x y δ u v) :
    ‖archEvalSum x y u - archEvalSum x y v‖ ≤ (2 * n : ℝ) * δ := by
  classical
  let R : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop :=
    fun a b ↦ ‖archEvalSum x y a - archEvalSum x y b‖ ≤ δ
  let step : Finset (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) :=
    fun A ↦ A ∪ A.biUnion fun a ↦ Finset.univ.filter (R a)
  let S : ℕ → Finset (Fin n ⊕ Fin n) := fun m ↦ step^[m] {u}
  have hS_step : ∀ m, S (m + 1) = step (S m) := fun m ↦ Function.iterate_succ_apply' step m {u}
  have hS_succ : ∀ m z, z ∈ S (m + 1) ↔ z ∈ S m ∨ ∃ a ∈ S m, R a z := fun m z ↦ by
    rw [hS_step m]; simp [step]
  have hdist : ∀ m z, z ∈ S m → ‖archEvalSum x y u - archEvalSum x y z‖ ≤ (m : ℝ) * δ := by
    intro m
    induction m with
    | zero => intro z hz; have hzu : z = u := by simpa [S] using hz
              subst hzu; simp
    | succ m ih =>
      intro z hz
      rcases (hS_succ m z).mp hz with hz | ⟨a, ha, haz⟩
      · exact (ih z hz).trans (mul_le_mul_of_nonneg_right (by norm_cast; omega) hδ)
      · have htri : ‖archEvalSum x y u - archEvalSum x y z‖ ≤
            ‖archEvalSum x y u - archEvalSum x y a‖ + ‖archEvalSum x y a - archEvalSum x y z‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (archEvalSum x y u - archEvalSum x y a)
              (archEvalSum x y a - archEvalSum x y z)
        have := ih a ha
        have : ‖archEvalSum x y a - archEvalSum x y z‖ ≤ δ := haz
        push_cast; linarith
  have hex : ∃ m, v ∈ S m := by
    induction h with
    | refl => exact ⟨0, by simp [S]⟩
    | tail _ hbc ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, (hS_succ m _).mpr (Or.inr ⟨_, hm, hbc⟩)⟩
  have hS_fix : ∀ m, S m = S (m + 1) → ∀ t, S (m + t) = S m := by
    intro m heq t
    induction t with
    | zero => rfl
    | succ t ih => rw [← Nat.add_assoc, hS_step (m + t), ih, ← hS_step m, ← heq]
  let k := Nat.find hex
  have hS_strict : ∀ m, m < k → (S m).card < (S (m + 1)).card := fun m hm ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun z hz ↦ (hS_succ m z).mpr (Or.inl hz), fun heq ↦ ?_⟩)
    have hSk : S k = S m := by rw [show k = m + (k - m) by omega]; exact hS_fix m heq (k - m)
    exact Nat.find_min hex hm (hSk ▸ Nat.find_spec hex)
  have hcard_bound : ∀ m, m ≤ k → m + 1 ≤ (S m).card := by
    intro m hm
    induction m with
    | zero => simp [S]
    | succ m ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hS_strict m (by omega)))
  have hk_le : k ≤ 2 * n := by
    have h1 := (hcard_bound k le_rfl).trans (Finset.card_le_univ (S k))
    have h2 : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [Fintype.card_sum, two_mul]
    omega
  exact (hdist k v (Nat.find_spec hex)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hδ)

private noncomputable def archSuperclusterCard {K : Type*} [NormedField K] {n : ℕ}
    (x y : Fin n → K) (δ : ℝ) : ℕ := by
  classical
  exact Fintype.card (ArchSupercluster x y δ)

private lemma archSupercluster_pigeonhole {K : Type*} [NormedField K] {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → K) {ρ₀ A Ninv : ℝ} (hρ₀ : 0 ≤ ρ₀) (hA : 1 ≤ A) (hNinv : 0 ≤ Ninv) :
    ∃ k : ℕ, k < 2 * n ∧
      ∀ u v : Fin n ⊕ Fin n,
        archSuperclusterRel x y (ρ₀ * A ^ k * Ninv) u v ↔
          archSuperclusterRel x y (A * (ρ₀ * A ^ k * Ninv)) u v := by
  classical
  let δ : ℕ → ℝ := fun k ↦ ρ₀ * A ^ k * Ninv
  let c : ℕ → ℕ := fun k ↦ archSuperclusterCard x y (δ k)
  have hδ_mono : ∀ k : ℕ, δ k ≤ δ (k + 1) := fun k ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (Nat.le_succ k)) hρ₀) hNinv
  have hsurj : ∀ k : ℕ,
      ∃ π : ArchSupercluster x y (δ k) → ArchSupercluster x y (δ (k + 1)),
        Function.Surjective π ∧
        (∀ u, π (Quotient.mk (archSuperclusterSetoid x y (δ k)) u) =
          Quotient.mk (archSuperclusterSetoid x y (δ (k + 1))) u) := fun k ↦
    ⟨Quotient.lift (Quotient.mk (archSuperclusterSetoid x y (δ (k + 1))))
      (fun _ _ h ↦ Quotient.sound (archSuperclusterRel_mono x y (hδ_mono k) h)),
      fun q ↦ Quotient.inductionOn q fun a ↦ ⟨Quotient.mk _ a, rfl⟩, fun _ ↦ rfl⟩
  have hc_antitone : ∀ k : ℕ, c (k + 1) ≤ c k := fun k ↦ by
    obtain ⟨π, hπ_surj, _⟩ := hsurj k; exact Fintype.card_le_of_surjective π hπ_surj
  have hc_pos : ∀ k : ℕ, 1 ≤ c k := fun k ↦ by
    have : Nonempty (ArchSupercluster x y (δ k)) := ⟨Quotient.mk _ (Sum.inl ⟨0, hn⟩)⟩
    exact Fintype.card_pos
  have hc_le_2n : c 0 ≤ 2 * n :=
    (Fintype.card_le_of_surjective _ Quotient.mk_surjective).trans_eq
      (by simp [Fintype.card_sum, two_mul])
  have hex_k : ∃ k : ℕ, k < 2 * n ∧ c (k + 1) = c k := by
    by_contra hno; push Not at hno
    have hlt : ∀ k, k < 2 * n → c (k + 1) < c k :=
      fun k hk ↦ lt_of_le_of_ne (hc_antitone k) (hno k hk)
    have hdesc : ∀ k, k ≤ 2 * n → c k + k ≤ c 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => have := ih (by omega); have := hlt k (by omega); omega
    have := hdesc (2 * n) le_rfl; have := hc_pos (2 * n); omega
  obtain ⟨k, hk_lt, hk_eq⟩ := hex_k
  refine ⟨k, hk_lt, fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [show A * (ρ₀ * A ^ k * Ninv) = δ (k + 1) by dsimp [δ]; rw [pow_succ]; ring]
    exact archSuperclusterRel_mono x y (hδ_mono k) h
  · rw [show A * (ρ₀ * A ^ k * Ninv) = δ (k + 1) by dsimp [δ]; rw [pow_succ]; ring] at h
    obtain ⟨π, hπ_surj, hπ_mk⟩ := hsurj k
    have hπ_inj :=
      ((Fintype.bijective_iff_surjective_and_card π).mpr ⟨hπ_surj, hk_eq.symm⟩).injective
    exact Quotient.exact (hπ_inj (by rw [hπ_mk, hπ_mk]; exact Quotient.sound h))

private lemma exists_perm_of_archSupercluster_card_eq {K : Type*} [NormedField K] {n : ℕ}
    {x y : Fin n → K} {δ : ℝ} (hδ : 0 ≤ δ)
    (hcard : ∀ m : ArchSupercluster x y δ,
      (archSuperclusterU x y δ m).card = (archSuperclusterV x y δ m).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, ‖x i - y (σ i)‖ ≤ (2 * n : ℝ) * δ := by
  classical
  let πU : Fin n → ArchSupercluster x y δ := fun i ↦ Quotient.mk _ (Sum.inl i)
  let πV : Fin n → ArchSupercluster x y δ := fun j ↦ Quotient.mk _ (Sum.inr j)
  have hfib : ∀ m, Fintype.card {i // πU i = m} = Fintype.card {j // πV j = m} := fun m ↦ by
    simp only [Fintype.card_subtype]
    have hU : (Finset.univ.filter fun i ↦ πU i = m) = archSuperclusterU x y δ m := by
      ext i; simp [πU, mem_archSuperclusterU]
    have hV : (Finset.univ.filter fun j ↦ πV j = m) = archSuperclusterV x y δ m := by
      ext j; simp [πV, mem_archSuperclusterV]
    rw [hU, hV, hcard m]
  let e : ∀ m, {i // πU i = m} ≃ {j // πV j = m} := fun m ↦ Fintype.equivOfCardEq (hfib m)
  let σ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv πU).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv πV))
  refine ⟨σ, fun i ↦ ?_⟩
  have hrel : πV (σ i) = πU i := (e (πU i) ⟨i, rfl⟩).2
  exact norm_sub_le_of_archSuperclusterRel hδ (Quotient.exact hrel.symm)

end ArchimedeanSuperclusters

/-! ### 2. Kowalski–Wright mutual covering, cluster helpers, and Step 5 contradiction -/

section ArchimedeanStepHelpers

private lemma mutual_covering_pss {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → K}
    (hx : ∀ i : Fin n, ‖x i‖ ≤ 1) (hy : ∀ i : Fin n, ‖y i‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : (2 : ℝ) ^ (n ^ 2) * ε ≤ 1)
    (hpsum : ∀ j : Fin n,
      ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ ε) :
    (⋃ i : Fin n, Metric.closedBall (x i) (pssRadius x ε i)) ⊆
      ⋃ j : Fin n,
        Metric.closedBall (y j) ((2 : ℝ) ^ (n ^ 2) * pssTransferDilation n * pssRadius y ε j) := by
  let ε₁ : ℝ := (2 : ℝ) ^ (n ^ 2) * ε
  have h2n2_one : (1 : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := one_le_pow₀ (by norm_num)
  have hε₁_pos : 0 < ε₁ := mul_pos (by positivity) hε
  have hpsum₁ : ∀ j : Fin n,
      ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤ ε₁ :=
    fun j ↦ (hpsum j).trans (le_mul_of_one_le_left hε.le h2n2_one)
  have hpow_n : ((2 : ℝ) ^ (n ^ 2)) ^ ((n : ℝ)⁻¹) = (2 : ℝ) ^ n := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (2 : ℝ) ^ (n ^ 2) = ((2 : ℝ) ^ n) ^ n by rw [← pow_mul, sq], ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn0, Real.rpow_one]
  have hsub1 : (⋃ i : Fin n, Metric.closedBall (x i) (pssRadius x ε i)) ⊆
      ⋃ i : Fin n, Metric.closedBall (x i) (((2 : ℝ) ^ n)⁻¹ * pssRadius x ε₁ i) := by
    refine Set.iUnion_mono fun i ↦ Metric.closedBall_subset_closedBall ?_
    have hscale := rpow_inv_mul_pssRadius_le x hε.le h2n2_one i
    rw [hpow_n] at hscale
    calc
      pssRadius x ε i = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * pssRadius x ε i) := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * pssRadius x ε₁ i := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hsub2 := closedBall_pssRadius_subset_iUnion_of_psum_normAlgebra hn hx hy hε₁_pos.le hε₁
    hpsum₁
  have hsub3 : (⋃ j : Fin n,
        Metric.closedBall (y j) (pssTransferDilation n * (((2 : ℝ) ^ n)⁻¹ * pssRadius y ε₁ j))) ⊆
      ⋃ j : Fin n,
        Metric.closedBall (y j) ((2 : ℝ) ^ (n ^ 2) * pssTransferDilation n * pssRadius y ε j) := by
    refine Set.iUnion_mono fun j ↦ Metric.closedBall_subset_closedBall ?_
    have hscale := pssRadius_mul_le y hε.le h2n2_one j
    have hinv_le : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have htr_nonneg : 0 ≤ pssTransferDilation n := (one_le_pssTransferDilation n).trans' zero_le_one
    calc
      pssTransferDilation n * (((2 : ℝ) ^ n)⁻¹ * pssRadius y ε₁ j)
        ≤ pssTransferDilation n * (1 * ((2 : ℝ) ^ (n ^ 2) * pssRadius y ε j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hinv_le hscale (pssRadius_nonneg y hε₁_pos.le j)
            zero_le_one) htr_nonneg
      _ = (2 : ℝ) ^ (n ^ 2) * pssTransferDilation n * pssRadius y ε j := by ring
  exact hsub1.trans (hsub2.trans hsub3)

private lemma prod_erase_eq_offDiag {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (f : ι → ι → ℝ) :
    (∏ u ∈ U, ∏ u' ∈ U.erase u, f u u') = ∏ p ∈ U.offDiag, f p.1 p.2 := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_sigma, Finset.mem_erase] at hp
    exact Finset.mem_offDiag.mpr ⟨hp.1, hp.2.2, hp.2.1.symm⟩
  · cases p₁; cases p₂; cases h; rfl
  · rw [Finset.mem_offDiag] at hp
    exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩,
      rfl⟩

private lemma offDiag_swap_prod_eq {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (d : ι → ι → ℝ) (hd_symm : ∀ u ∈ U, ∀ u' ∈ U, d u u' = d u' u) (s t : ι → ℕ) :
    (∏ u ∈ U, ∏ u' ∈ U.erase u, d u u' ^ (s u' * t u)) =
      ∏ u ∈ U, ∏ u' ∈ U.erase u, d u u' ^ (t u' * s u) := by
  rw [prod_erase_eq_offDiag, prod_erase_eq_offDiag]
  refine Finset.prod_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · rw [Finset.mem_offDiag] at hp
    exact ⟨p.swap, Finset.mem_offDiag.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩, Prod.swap_swap p⟩
  · rw [Finset.mem_offDiag] at hp; simp [hd_symm p.1 hp.1 p.2 hp.2.1, mul_comm]

private lemma sum_card_filter_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (S : β → Finset α) (hmem : ∀ b a, a ∈ S b ↔ f a = b) :
    ∑ b : β, (S b).card = Fintype.card α := by
  classical
  have hpart : (Finset.univ : Finset α) = Finset.univ.biUnion S := by ext a; simp [hmem]
  have hdisj : ((Finset.univ : Finset β) : Set β).PairwiseDisjoint S := fun b₁ _ b₂ _ hne ↦ by
    change Disjoint (S b₁) (S b₂); rw [Finset.disjoint_left]; intro a ha₁ ha₂
    exact hne (((hmem b₁ a).mp ha₁).symm.trans ((hmem b₂ a).mp ha₂))
  rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ]

private lemma vitali_cluster_props {K : Type*} [NormedField K] {n L : ℕ}
    (z : Fin n → K) {ε R_v : ℝ} (hε : 0 ≤ ε) (hRv1 : 1 ≤ R_v) (f : Fin L → Fin n)
    (hdisj : (Set.univ : Set (Fin L)).PairwiseDisjoint
      (fun l ↦ Metric.closedBall (z (f l)) (2 * R_v * pssRadius z ε (f l))))
    (hcov : ∀ i : Fin n, ∃ l : Fin L,
      Metric.closedBall (z i) (pssRadius z ε i) ⊆
        Metric.closedBall (z (f l)) (R_v * pssRadius z ε (f l))) :
    (Set.univ : Set (Fin L)).PairwiseDisjoint (fun l ↦ pssSelfCluster z ε (2 * R_v) (f l)) ∧
      (∀ (l : Fin L) {i : Fin n}, i ∈ pssSelfCluster z ε (2 * R_v) (f l) →
        ‖z (f l) - z i‖ ≤ R_v * pssRadius z ε (f l)) ∧
      ((Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion fun l ↦ pssSelfCluster z ε (2 * R_v) (f l)) := by
  let C : Fin L → Finset (Fin n) := fun l ↦ pssSelfCluster z ε (2 * R_v) (f l)
  have hC_disj : (Set.univ : Set (Fin L)).PairwiseDisjoint C := fun l₁ _ l₂ _ hne ↦ by
    change Disjoint (C l₁) (C l₂); rw [Finset.disjoint_left]; intro i hi₁ hi₂
    have hb1 : z i ∈ Metric.closedBall (z (f l₁)) (2 * R_v * pssRadius z ε (f l₁)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using mem_pssSelfCluster.mp hi₁
    have hb2 : z i ∈ Metric.closedBall (z (f l₂)) (2 * R_v * pssRadius z ε (f l₂)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using mem_pssSelfCluster.mp hi₂
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ l₁) (Set.mem_univ l₂) hne) hb1 hb2
  refine ⟨hC_disj, fun l i hi ↦ ?_, ?_⟩
  · obtain ⟨l', hl'⟩ := hcov i
    have hzi : ‖z (f l') - z i‖ ≤ R_v * pssRadius z ε (f l') := by
      have hm := hl' (Metric.mem_closedBall_self (pssRadius_nonneg z hε i))
      rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hm
    have hi_l' : i ∈ C l' := mem_pssSelfCluster.mpr
      (hzi.trans (mul_le_mul_of_nonneg_right (by linarith) (pssRadius_nonneg z hε (f l'))))
    have heq : l' = l := by
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj (Set.mem_univ l') (Set.mem_univ l) hne) hi_l' hi
    exact heq ▸ hzi
  · ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    obtain ⟨l, hl⟩ := hcov i
    have hm := hl (Metric.mem_closedBall_self (pssRadius_nonneg z hε i))
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hm
    exact ⟨l, mem_pssSelfCluster.mpr
      (hm.trans (mul_le_mul_of_nonneg_right (by linarith) (pssRadius_nonneg z hε (f l))))⟩

private lemma cluster_sdiff_decomp {α β ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (C : ι → Finset α) (U_idx : Finset ι) (hC_disj : (Set.univ : Set ι).PairwiseDisjoint C)
    (G : β → Finset α) (q : α → β) (hG_mem : ∀ m a, a ∈ G m ↔ q a = m) (m₁ : β)
    (rest : Finset β) (hm₁_not : m₁ ∉ rest) (hrest : ∀ a, q a ≠ m₁ → q a ∈ rest)
    (hpart : G m₁ = U_idx.biUnion C) (l : ι) (hl : l ∈ U_idx) :
    Finset.univ \ C l = (U_idx.erase l).biUnion C ∪ rest.biUnion G ∧
      Disjoint ((U_idx.erase l).biUnion C) (rest.biUnion G) ∧
      (rest : Set β).PairwiseDisjoint G := by
  have hdisjG : (rest : Set β).PairwiseDisjoint G := fun m' _ m'' _ hne ↦ by
    change Disjoint (G m') (G m''); rw [Finset.disjoint_left]; intro a ha₁ ha₂
    exact hne (((hG_mem m' a).mp ha₁).symm.trans ((hG_mem m'' a).mp ha₂))
  have hU_in : G m₁ \ C l = (U_idx.erase l).biUnion C := by
    ext a; rw [Finset.mem_sdiff, hpart, Finset.mem_biUnion, Finset.mem_biUnion]
    refine ⟨fun ⟨⟨l', hl', hal'⟩, hnot⟩ ↦
      ⟨l', Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hal'), hl'⟩, hal'⟩,
      fun ⟨l', hl', hal'⟩ ↦ ?_⟩
    obtain ⟨hne, hl'U⟩ := Finset.mem_erase.mp hl'
    exact ⟨⟨l', hl'U, hal'⟩, fun hal ↦
      Finset.disjoint_left.mp (hC_disj (Set.mem_univ l') (Set.mem_univ l) hne) hal' hal⟩
  have hU_out : Finset.univ \ G m₁ = rest.biUnion G := by
    ext a; rw [Finset.mem_sdiff, Finset.mem_biUnion]
    refine ⟨fun ⟨_, ha⟩ ↦ ⟨q a, hrest a ((hG_mem m₁ a).not.mp ha), (hG_mem _ a).mpr rfl⟩,
      fun ⟨m, hm, ham⟩ ↦ ⟨Finset.mem_univ a, fun ha ↦ hm₁_not ?_⟩⟩
    exact (((hG_mem m₁ a).mp ha).symm.trans ((hG_mem m a).mp ham)) ▸ hm
  have hsplit : Finset.univ \ C l = (G m₁ \ C l) ∪ (Finset.univ \ G m₁) := by
    have hsub : C l ⊆ G m₁ := hpart ▸ Finset.subset_biUnion_of_mem C hl
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hdisj_split : Disjoint (G m₁ \ C l) (Finset.univ \ G m₁) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  exact ⟨by rw [hsplit, hU_in, hU_out], hU_in ▸ hU_out ▸ hdisj_split, hdisjG⟩

private lemma step5_contradiction {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {n : ℕ} (hn : 1 ≤ n) {N ε : ℝ} (hN : 1 ≤ N) (hε_eq : ε = N ^ (-(n : ℤ))) (x y : Fin n → K)
    {L : ℕ} {fX fY : Fin L → Fin n} {R_v R_max : ℝ} (hRv1 : 1 ≤ R_v) (hRv_max : R_v ≤ R_max)
    (hX_disj : (Set.univ : Set (Fin L)).PairwiseDisjoint
      (fun l ↦ Metric.closedBall (x (fX l)) (2 * R_v * pssRadius x ε (fX l))))
    (hY_disj : (Set.univ : Set (Fin L)).PairwiseDisjoint
      (fun l ↦ Metric.closedBall (y (fY l)) (2 * R_v * pssRadius y ε (fY l))))
    (hX_cov : ∀ i : Fin n, ∃ l : Fin L,
      Metric.closedBall (x i) (pssRadius x ε i) ⊆
        Metric.closedBall (x (fX l)) (R_v * pssRadius x ε (fX l)))
    (hY_cov : ∀ j : Fin n, ∃ l : Fin L,
      Metric.closedBall (y j) (pssRadius y ε j) ⊆
        Metric.closedBall (y (fY l)) (R_v * pssRadius y ε (fY l)))
    (hXY_comp : ∀ l : Fin L,
      Metric.closedBall (x (fX l)) (pssRadius x ε (fX l)) ⊆
        Metric.closedBall (y (fY l)) (R_v * pssRadius y ε (fY l)) ∧
      Metric.closedBall (y (fY l)) (pssRadius y ε (fY l)) ⊆
        Metric.closedBall (x (fX l)) (R_v * pssRadius x ε (fX l)))
    {ρ : ℝ} (hRmax_ρ : 2 * R_max ≤ ρ) (hC5_ρ : (36 * R_max ^ 2) ^ (n ^ 2) ≤ ρ)
    (hpig : ∀ u v : Fin n ⊕ Fin n,
      archSuperclusterRel x y (ρ * N⁻¹) u v ↔
        archSuperclusterRel x y (8 * (n : ℝ) * (ρ * N⁻¹)) u v)
    (hcov_UV : ∀ m : ArchSupercluster x y (ρ * N⁻¹),
      (archSuperclusterU x y (ρ * N⁻¹) m).Nonempty ↔
        (archSuperclusterV x y (ρ * N⁻¹) m).Nonempty)
    (hneq : ¬ ∀ m : ArchSupercluster x y (ρ * N⁻¹),
      (archSuperclusterU x y (ρ * N⁻¹) m).card =
        (archSuperclusterV x y (ρ * N⁻¹) m).card) :
    False := by
  classical
  let δ : ℝ := ρ * N⁻¹; let A : ℝ := 8 * (n : ℝ); let C_step5 : ℝ := (36 * R_max ^ 2) ^ (n ^ 2)
  have hN_pos : 0 < N := by linarith
  have hε_pos : 0 < ε := hε_eq ▸ zpow_pos hN_pos _
  have hRmax_one : 1 ≤ R_max := hRv1.trans hRv_max
  have hρ_one : 1 ≤ ρ := by linarith
  have hδ_pos : 0 < δ := mul_pos (by linarith) (inv_pos.mpr hN_pos)
  let rX : Fin n → ℝ := pssRadius x ε; let rY : Fin n → ℝ := pssRadius y ε
  have hrX_pos : ∀ i : Fin n, 0 < rX i := fun i ↦ pssRadius_pos x hε_pos i
  have hrY_pos : ∀ j : Fin n, 0 < rY j := fun j ↦ pssRadius_pos y hε_pos j
  have hε_rpow : ε ^ ((n : ℝ)⁻¹) = N⁻¹ := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hε_eq, ← Real.rpow_intCast, ← Real.rpow_mul hN_pos.le]; push_cast
    rw [neg_mul, mul_inv_cancel₀ hn0, Real.rpow_neg_one]
  have hrX_Ninv : ∀ i : Fin n, rX i ≤ N⁻¹ := fun i ↦ (pssRadius_le_rpow_inv x ε i).trans_eq hε_rpow
  have hrY_Ninv : ∀ j : Fin n, rY j ≤ N⁻¹ := fun j ↦ (pssRadius_le_rpow_inv y ε j).trans_eq hε_rpow
  have hε_eq_Ninv : ε = (N⁻¹) ^ n := by rw [hε_eq, zpow_neg, zpow_natCast, inv_pow]
  have hsum_U : ∑ m : ArchSupercluster x y δ, (archSuperclusterU x y δ m).card = n :=
    (sum_card_filter_eq _ _ fun _ _ ↦ mem_archSuperclusterU).trans (Fintype.card_fin n)
  have hsum_V : ∑ m : ArchSupercluster x y δ, (archSuperclusterV x y δ m).card = n :=
    (sum_card_filter_eq _ _ fun _ _ ↦ mem_archSuperclusterV).trans (Fintype.card_fin n)
  let α : ArchSupercluster x y δ → ℕ := fun m ↦ (archSuperclusterU x y δ m).card
  let β : ArchSupercluster x y δ → ℕ := fun m ↦ (archSuperclusterV x y δ m).card
  have hex_lt : ∃ m : ArchSupercluster x y δ, α m < β m := by
    by_contra hno; push Not at hno; apply hneq; intro m; refine le_antisymm ?_ (hno m)
    by_contra hgt; push Not at hgt
    have := Finset.sum_lt_sum (fun m' _ ↦ hno m') ⟨m, Finset.mem_univ m, hgt⟩
    dsimp [β, α] at this; omega
  let active : Finset (ArchSupercluster x y δ) := Finset.univ.filter fun m ↦ 0 < α m
  have hactive_U_of_V : ∀ m : ArchSupercluster x y δ, 0 < β m → m ∈ active := fun m hm ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ m, Finset.card_pos.mpr ((hcov_UV m).mpr (Finset.card_pos.mp hm))⟩
  obtain ⟨m₀, hm₀_lt⟩ := hex_lt
  have hm₀_act : m₀ ∈ active := hactive_U_of_V m₀ (by omega)
  let ratio : ArchSupercluster x y δ → ℚ := fun m ↦ (β m : ℚ) / (α m : ℚ)
  obtain ⟨m₁, hm₁_act, hm₁_max⟩ := Finset.exists_max_image active ratio ⟨m₀, hm₀_act⟩
  have hα₁_pos : 0 < α m₁ := (Finset.mem_filter.mp hm₁_act).2
  have hratio_ge : ∀ m ∈ active, β m * α m₁ ≤ β m₁ * α m := fun m hm ↦ by
    have hαm_q : (0 : ℚ) < α m := Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2
    have hα₁_q : (0 : ℚ) < α m₁ := Nat.cast_pos.mpr hα₁_pos
    have hle := hm₁_max m hm; dsimp [ratio] at hle
    rw [div_le_div_iff₀ hαm_q hα₁_q] at hle; exact_mod_cast hle
  have hlt₁ : α m₁ < β m₁ := by have h := hratio_ge m₀ hm₀_act; nlinarith
  have hsum_α_act : ∑ m ∈ active, α m = n := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_U
    rw [Finset.mem_filter, not_and, not_lt] at hm_not
    exact Nat.le_zero.mp (hm_not (Finset.mem_univ m))
  have hsum_β_act : ∑ m ∈ active, β m = n := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_V
    by_contra hβ0; exact hm_not (hactive_U_of_V m (Nat.pos_of_ne_zero hβ0))
  have hex_strict : ∃ m₂ ∈ active.erase m₁, β m₂ * α m₁ < β m₁ * α m₂ := by
    by_contra hno; push Not at hno
    have heq_all : ∀ m ∈ active, β m * α m₁ = β m₁ * α m := fun m hm ↦ by
      by_cases hm1 : m = m₁
      · subst hm1; ring
      · exact le_antisymm (hratio_ge m hm) (hno m (Finset.mem_erase.mpr ⟨hm1, hm⟩))
    have htot_eq : n * α m₁ = β m₁ * n := calc
      n * α m₁ = (∑ m ∈ active, β m) * α m₁ := by rw [hsum_β_act]
      _ = ∑ m ∈ active, β m * α m₁ := Finset.sum_mul _ _ _
      _ = ∑ m ∈ active, β m₁ * α m := Finset.sum_congr rfl heq_all
      _ = β m₁ * ∑ m ∈ active, α m := (Finset.mul_sum _ _ _).symm
      _ = β m₁ * n := by rw [hsum_α_act]
    nlinarith
  let CX : Fin L → Finset (Fin n) := fun l ↦ pssSelfCluster x ε (2 * R_v) (fX l)
  let CY : Fin L → Finset (Fin n) := fun l ↦ pssSelfCluster y ε (2 * R_v) (fY l)
  obtain ⟨hCX_disj, hCX_tight, hCX_univ⟩ := vitali_cluster_props x hε_pos.le hRv1 fX hX_disj hX_cov
  obtain ⟨hCY_disj, hCY_tight, hCY_univ⟩ := vitali_cluster_props y hε_pos.le hRv1 fY hY_disj hY_cov
  have hcomp_bound : ∀ l : Fin L,
      (rX (fX l) ≤ R_v * rY (fY l) ∧ ‖x (fX l) - y (fY l)‖ ≤ R_v * rY (fY l)) ∧
      (rY (fY l) ≤ R_v * rX (fX l) ∧ ‖x (fX l) - y (fY l)‖ ≤ R_v * rX (fX l)) := fun l ↦ by
    have h1 := le_and_dist_le_of_closedBall_subset_closedBall (hrX_pos (fX l)).le (hXY_comp l).1
    have h2 := le_and_dist_le_of_closedBall_subset_closedBall (hrY_pos (fY l)).le (hXY_comp l).2
    rw [dist_eq_norm] at h1; rw [dist_eq_norm, norm_sub_rev] at h2; exact ⟨h1, h2⟩
  have hsame_l : ∀ l : Fin L,
      Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl (fX l)) =
        Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr (fY l)) := fun l ↦
    Quotient.sound (Relation.ReflTransGen.single (show ‖x (fX l) - y (fY l)‖ ≤ δ from
      (hcomp_bound l).2.2.trans ((mul_le_mul hRv_max (hrX_Ninv (fX l)) (hrX_pos (fX l)).le
        (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN_pos.le)))))
  have hsame_CX : ∀ l i, i ∈ CX l →
      Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl i) =
        Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl (fX l)) := fun l i hi ↦
    Quotient.sound (Relation.ReflTransGen.single (show ‖x i - x (fX l)‖ ≤ δ from by
      rw [norm_sub_rev]
      exact (mem_pssSelfCluster.mp hi).trans ((mul_le_mul (by linarith) (hrX_Ninv (fX l))
        (hrX_pos (fX l)).le (by linarith)).trans
          (mul_le_mul_of_nonneg_right hRmax_ρ (inv_nonneg.mpr hN_pos.le)))))
  have hsame_CY : ∀ l j, j ∈ CY l →
      Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr j) =
        Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr (fY l)) := fun l j hj ↦
    Quotient.sound (Relation.ReflTransGen.single (show ‖y j - y (fY l)‖ ≤ δ from by
      rw [norm_sub_rev]
      exact (mem_pssSelfCluster.mp hj).trans ((mul_le_mul (by linarith) (hrY_Ninv (fY l))
        (hrY_pos (fY l)).le (by linarith)).trans
          (mul_le_mul_of_nonneg_right hRmax_ρ (inv_nonneg.mpr hN_pos.le)))))
  let U₁ : Finset (Fin n) := archSuperclusterU x y δ m₁
  let V₁ : Finset (Fin n) := archSuperclusterV x y δ m₁
  let U_idx : Finset (Fin L) :=
    Finset.univ.filter fun l ↦ Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl (fX l)) = m₁
  have hU₁_part : U₁ = U_idx.biUnion CX := by
    ext i
    simp only [U₁, U_idx, mem_archSuperclusterU, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ?_, fun ⟨l, hl, hil⟩ ↦ (hsame_CX l i hil).trans hl⟩
    obtain ⟨l, _, hil⟩ := Finset.mem_biUnion.mp (hCX_univ ▸ Finset.mem_univ i)
    exact ⟨l, (hsame_CX l i hil).symm.trans hi, hil⟩
  have hV₁_part : V₁ = U_idx.biUnion CY := by
    ext j
    simp only [V₁, U_idx, mem_archSuperclusterV, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun ⟨l, hl, hjl⟩ ↦ (hsame_CY l j hjl).trans ((hsame_l l).symm.trans hl)⟩
    obtain ⟨l, _, hjl⟩ := Finset.mem_biUnion.mp (hCY_univ ▸ Finset.mem_univ j)
    exact ⟨l, (hsame_l l).trans ((hsame_CY l j hjl).symm.trans hj), hjl⟩
  let s : Fin L → ℕ := fun l ↦ (CX l).card; let t : Fin L → ℕ := fun l ↦ (CY l).card
  have hsum_s : ∑ l ∈ U_idx, s l = α m₁ := by
    change ∑ l ∈ U_idx, (CX l).card = U₁.card
    rw [hU₁_part, Finset.card_biUnion (hCX_disj.subset (Set.subset_univ _))]
  have hsum_t : ∑ l ∈ U_idx, t l = β m₁ := by
    change ∑ l ∈ U_idx, (CY l).card = V₁.card
    rw [hV₁_part, Finset.card_biUnion (hCY_disj.subset (Set.subset_univ _))]
  let i_rep : ArchSupercluster x y δ → Fin n := fun m ↦
    if h : (archSuperclusterU x y δ m).Nonempty then h.choose else ⟨0, hn⟩
  have hi_rep_mem : ∀ m ∈ active, i_rep m ∈ archSuperclusterU x y δ m := fun m hm ↦ by
    have hne : (archSuperclusterU x y δ m).Nonempty :=
      Finset.card_pos.mp (Finset.mem_filter.mp hm).2
    simp only [i_rep, hne, ↓reduceDIte]; exact hne.choose_spec
  let D : ArchSupercluster x y δ → ℝ := fun m ↦ ‖x (i_rep m₁) - x (i_rep m)‖
  have hD_gt : ∀ m ∈ active.erase m₁, A * δ < D m := fun m hm ↦ by
    by_contra hle; push Not at hle
    have hrel := (hpig _ _).mpr (Relation.ReflTransGen.single
      (show ‖archEvalSum x y (Sum.inl (i_rep m₁)) - archEvalSum x y (Sum.inl (i_rep m))‖ ≤ A * δ
        from hle))
    have hq1 := mem_archSuperclusterU.mp (hi_rep_mem m₁ hm₁_act)
    have hq2 := mem_archSuperclusterU.mp (hi_rep_mem m (Finset.mem_of_mem_erase hm))
    exact (Finset.mem_erase.mp hm).1 (hq2.symm.trans ((Quotient.sound hrel).symm.trans hq1))
  have hD_pos : ∀ m ∈ active.erase m₁, 0 < D m := fun m hm ↦
    (mul_pos (by dsimp [A]; positivity) hδ_pos).trans (hD_gt m hm)
  have hSC_bd : ∀ {u v : Fin n ⊕ Fin n},
      Quotient.mk (archSuperclusterSetoid x y δ) u =
        Quotient.mk (archSuperclusterSetoid x y δ) v →
      ‖archEvalSum x y u - archEvalSum x y v‖ ≤ (1 / 4 : ℝ) * (A * δ) := fun hq ↦
    (norm_sub_le_of_archSuperclusterRel hδ_pos.le (Quotient.exact hq)).trans_eq (by dsimp [A]; ring)
  have hX_in_bd : ∀ l ∈ U_idx, ∀ l' ∈ U_idx.erase l, ∀ i ∈ CX l',
      ‖x (fX l) - x (fX l')‖ ≤ 2 * ‖x (fX l) - x i‖ := by
    intro l _ l' hl' i hi
    have hdisj := add_lt_dist_of_disjoint_closedBall
      (mul_nonneg (by linarith) (hrX_pos (fX l)).le)
      (mul_nonneg (by linarith) (hrX_pos (fX l')).le)
      (hX_disj (Set.mem_univ l) (Set.mem_univ l') (Finset.mem_erase.mp hl').1.symm)
    rw [dist_eq_norm] at hdisj
    have htight : ‖x (fX l') - x i‖ ≤ R_v * rX (fX l') := hCX_tight l' hi
    have htri : ‖x (fX l) - x (fX l')‖ ≤ ‖x (fX l) - x i‖ + ‖x (fX l') - x i‖ := by
      simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (x (fX l) - x i) (x i - x (fX l'))
    have h1x : 0 < R_v * rX (fX l) := mul_pos (by linarith) (hrX_pos (fX l))
    have h2x : 0 < R_v * rX (fX l') := mul_pos (by linarith) (hrX_pos (fX l'))
    linarith
  have hY_in_bd : ∀ l ∈ U_idx, ∀ l' ∈ U_idx.erase l, ∀ j ∈ CY l',
      ‖y (fY l) - y j‖ ≤ 3 * ‖x (fX l) - x (fX l')‖ := by
    intro l _ l' hl' j hj
    have hne := (Finset.mem_erase.mp hl').1.symm
    have hdisjX := add_lt_dist_of_disjoint_closedBall
      (mul_nonneg (by linarith) (hrX_pos (fX l)).le)
      (mul_nonneg (by linarith) (hrX_pos (fX l')).le)
      (hX_disj (Set.mem_univ l) (Set.mem_univ l') hne)
    rw [dist_eq_norm] at hdisjX
    have hxy_l := (hcomp_bound l).2.2; have hxy_l' := (hcomp_bound l').2.2
    have h1 := norm_add_le (y (fY l) - x (fX l)) (x (fX l) - x (fX l'))
    have h2 := norm_add_le (y (fY l) - x (fX l')) (x (fX l') - y (fY l'))
    rw [sub_add_sub_cancel] at h1 h2; rw [norm_sub_rev (y (fY l)) (x (fX l))] at h1
    have hdisjY := add_lt_dist_of_disjoint_closedBall
      (mul_nonneg (by linarith) (hrY_pos (fY l)).le)
      (mul_nonneg (by linarith) (hrY_pos (fY l')).le)
      (hY_disj (Set.mem_univ l) (Set.mem_univ l') hne)
    rw [dist_eq_norm] at hdisjY
    have htight : ‖y (fY l') - y j‖ ≤ R_v * rY (fY l') := hCY_tight l' hj
    have htri : ‖y (fY l) - y j‖ ≤ ‖y (fY l) - y (fY l')‖ + ‖y (fY l') - y j‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y (fY l) - y (fY l')) (y (fY l') - y j)
    have h1x : 0 < R_v * rX (fX l) := mul_pos (by linarith) (hrX_pos (fX l))
    have h2x : 0 < R_v * rX (fX l') := mul_pos (by linarith) (hrX_pos (fX l'))
    have h1y : 0 < R_v * rY (fY l) := mul_pos (by linarith) (hrY_pos (fY l))
    have h2y : 0 < R_v * rY (fY l') := mul_pos (by linarith) (hrY_pos (fY l'))
    linarith
  have hX_out_bd : ∀ l ∈ U_idx, ∀ m ∈ active.erase m₁, ∀ i ∈ archSuperclusterU x y δ m,
      D m ≤ 2 * ‖x (fX l) - x i‖ := fun l hl m hm i hi ↦ by
    have h1 := hSC_bd ((mem_archSuperclusterU.mp (hi_rep_mem m₁ hm₁_act)).trans
      (Finset.mem_filter.mp hl).2.symm)
    have h2 := hSC_bd ((mem_archSuperclusterU.mp hi).trans
      (mem_archSuperclusterU.mp (hi_rep_mem m (Finset.mem_of_mem_erase hm))).symm)
    have ha := norm_add_le (x (i_rep m₁) - x (fX l)) (x (fX l) - x i)
    have hb := norm_add_le (x (i_rep m₁) - x i) (x i - x (i_rep m))
    rw [sub_add_sub_cancel] at ha hb
    change ‖x (i_rep m₁) - x (fX l)‖ ≤ _ at h1; change ‖x i - x (i_rep m)‖ ≤ _ at h2
    have hAd := hD_gt m hm; dsimp [D] at hAd ⊢; linarith
  have hY_out_bd : ∀ l ∈ U_idx, ∀ m ∈ active.erase m₁, ∀ j ∈ archSuperclusterV x y δ m,
      ‖y (fY l) - y j‖ ≤ 3 * D m := fun l hl m hm j hj ↦ by
    have h1 := hSC_bd (((hsame_l l).symm.trans (Finset.mem_filter.mp hl).2).trans
      (mem_archSuperclusterU.mp (hi_rep_mem m₁ hm₁_act)).symm)
    have h2 := hSC_bd ((mem_archSuperclusterU.mp (hi_rep_mem m (Finset.mem_of_mem_erase hm))).trans
      (mem_archSuperclusterV.mp hj).symm)
    have ha := norm_add_le (y (fY l) - x (i_rep m₁)) (x (i_rep m₁) - x (i_rep m))
    have hb := norm_add_le (y (fY l) - x (i_rep m)) (x (i_rep m) - y j)
    rw [sub_add_sub_cancel] at ha hb
    change ‖y (fY l) - x (i_rep m₁)‖ ≤ _ at h1; change ‖x (i_rep m) - y j‖ ≤ _ at h2
    have hAδ_pos : 0 < A * δ := mul_pos (by dsimp [A]; positivity) hδ_pos
    have hAd := hD_gt m hm; dsimp [D] at hAd ⊢; linarith
  have hlocal : ∀ l ∈ U_idx,
      ε ^ s l * (∏ i ∈ Finset.univ \ CX l, ‖x (fX l) - x i‖) ^ t l ≤
        (2 * R_max ^ 2) ^ (s l * t l) * ε ^ t l *
          (∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖) ^ s l := by
    intro l _
    let PX := ∏ i ∈ Finset.univ \ CX l, ‖x (fX l) - x i‖
    let PY := ∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖
    have hPX_nn : 0 ≤ PX := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hPY_nn : 0 ≤ PY := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hX_self := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (hrX_pos (fX l)).le _) hPX_nn)
      (pssRadius_pow_mul_prod_selfCluster_le x hε_pos.le (by linarith) (fX l)) (t l)
    change (rX (fX l) ^ s l * PX) ^ t l ≤ ε ^ t l at hX_self
    rw [mul_pow, ← pow_mul] at hX_self
    have hY_self := pow_le_pow_left₀ hε_pos.le
      (le_mul_pssRadius_pow_mul_prod_selfCluster y (lam := 2 * R_v)
        hε_pos.le (by linarith) (fY l)) (s l)
    change ε ^ s l ≤ ((2 * R_v * rY (fY l)) ^ t l * PY) ^ s l at hY_self
    rw [mul_pow, ← pow_mul, mul_comm (t l) (s l)] at hY_self
    have h2R_le : 2 * R_v * rY (fY l) ≤ (2 * R_max ^ 2) * rX (fX l) := by
      have hrY_le : rY (fY l) ≤ R_max * rX (fX l) :=
        (hcomp_bound l).2.1.trans (mul_le_mul_of_nonneg_right hRv_max (hrX_pos (fX l)).le)
      calc
        2 * R_v * rY (fY l) ≤ 2 * R_max * (R_max * rX (fX l)) :=
          mul_le_mul (by linarith) hrY_le (hrY_pos (fY l)).le (by linarith)
        _ = (2 * R_max ^ 2) * rX (fX l) := by ring
    have hY_bd :
        ε ^ s l ≤ (2 * R_max ^ 2) ^ (s l * t l) * rX (fX l) ^ (s l * t l) * PY ^ s l := by
      have hp := pow_le_pow_left₀ (mul_nonneg (by linarith) (hrY_pos (fY l)).le) h2R_le (s l * t l)
      exact hY_self.trans (mul_le_mul_of_nonneg_right (hp.trans_eq (mul_pow _ _ _)) (by positivity))
    have hprod := mul_le_mul hX_self hY_bd (pow_nonneg hε_pos.le _) (by positivity)
    refine le_of_mul_le_mul_left ?_ (pow_pos (hrX_pos (fX l)) (s l * t l))
    calc
      rX (fX l) ^ (s l * t l) * (ε ^ s l * PX ^ t l)
        = (rX (fX l) ^ (s l * t l) * PX ^ t l) * ε ^ s l := by ring
      _ ≤ ε ^ t l * ((2 * R_max ^ 2) ^ (s l * t l) * rX (fX l) ^ (s l * t l) * PY ^ s l) := hprod
      _ = _ := by ring
  have hα_le : α m₁ ≤ n := hsum_α_act ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₁_act
  have hβ_le : β m₁ ≤ n := hsum_β_act ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₁_act
  have h_er_α : ∑ m ∈ active.erase m₁, α m = n - α m₁ := by
    have := Finset.add_sum_erase active α hm₁_act; rw [hsum_α_act] at this; omega
  have h_er_β : ∑ m ∈ active.erase m₁, β m = n - β m₁ := by
    have := Finset.add_sum_erase active β hm₁_act; rw [hsum_β_act] at this; omega
  have hPX_lb : ∀ l ∈ U_idx,
      (∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ s l') *
        (∏ m ∈ active.erase m₁, D m ^ α m) ≤
      (2 : ℝ) ^ n * ∏ i ∈ Finset.univ \ CX l, ‖x (fX l) - x i‖ := by
    intro l hl
    obtain ⟨hpart_s, hdisj_s, hdisj_G⟩ := cluster_sdiff_decomp CX U_idx hCX_disj
      (archSuperclusterU x y δ) (fun i ↦ Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inl i))
      (fun _ _ ↦ mem_archSuperclusterU) m₁ (active.erase m₁) (Finset.notMem_erase _ _)
      (fun i hi ↦ Finset.mem_erase.mpr ⟨hi, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨i, mem_archSuperclusterU.mpr rfl⟩⟩⟩)
      hU₁_part l hl
    have hstep : (∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ s l') *
          (∏ m ∈ active.erase m₁, D m ^ α m) ≤
        ∏ i ∈ Finset.univ \ CX l, (2 * ‖x (fX l) - x i‖) := by
      rw [hpart_s, Finset.prod_union hdisj_s,
        Finset.prod_biUnion (hCX_disj.subset (Set.subset_univ _)), Finset.prod_biUnion hdisj_G]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l' hl' ↦ ?_)
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      · rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun i hi ↦ hX_in_bd l hl l' hl' i hi
      · rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ (hD_pos m hm).le)
          fun i hi ↦ hX_out_bd l hl m hm i hi
    refine hstep.trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hPY_ub : ∀ l ∈ U_idx,
      (∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖) ≤
        (3 : ℝ) ^ n * ((∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ t l') *
          (∏ m ∈ active.erase m₁, D m ^ β m)) := by
    intro l hl
    obtain ⟨hpart_s, hdisj_s, hdisj_G⟩ := cluster_sdiff_decomp CY U_idx hCY_disj
      (archSuperclusterV x y δ) (fun j ↦ Quotient.mk (archSuperclusterSetoid x y δ) (Sum.inr j))
      (fun _ _ ↦ mem_archSuperclusterV) m₁ (active.erase m₁) (Finset.notMem_erase _ _)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨hj, hactive_U_of_V _
        (Finset.card_pos.mpr ⟨j, mem_archSuperclusterV.mpr rfl⟩)⟩) hV₁_part l hl
    have hstep : (∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖) ≤
        (∏ l' ∈ U_idx.erase l, (3 * ‖x (fX l) - x (fX l')‖) ^ t l') *
          (∏ m ∈ active.erase m₁, (3 * D m) ^ β m) := by
      rw [hpart_s, Finset.prod_union hdisj_s,
        Finset.prod_biUnion (hCY_disj.subset (Set.subset_univ _)), Finset.prod_biUnion hdisj_G]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l' hl' ↦ ?_)
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      · rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j hj ↦ hY_in_bd l hl l' hl' j hj
      · rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j hj ↦ hY_out_bd l hl m hm j hj
    refine hstep.trans ?_
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    have hexp : (∑ l' ∈ U_idx.erase l, t l') + ∑ m ∈ active.erase m₁, β m ≤ n := by
      have h1 : ∑ l' ∈ U_idx.erase l, t l' ≤ β m₁ :=
        (Finset.sum_le_sum_of_subset (Finset.erase_subset l U_idx)).trans_eq hsum_t
      rw [h_er_β]; omega
    have h3 : (3 : ℝ) ^ (∑ l' ∈ U_idx.erase l, t l') * (3 : ℝ) ^ (∑ m ∈ active.erase m₁, β m) ≤
        (3 : ℝ) ^ n := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp
    have hmul_eq :
        ((3 : ℝ) ^ (∑ l' ∈ U_idx.erase l, t l') *
            ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ t l') *
          ((3 : ℝ) ^ (∑ m ∈ active.erase m₁, β m) * ∏ m ∈ active.erase m₁, D m ^ β m) =
        ((3 : ℝ) ^ (∑ l' ∈ U_idx.erase l, t l') * (3 : ℝ) ^ (∑ m ∈ active.erase m₁, β m)) *
          ((∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ t l') *
            ∏ m ∈ active.erase m₁, D m ^ β m) := by ring
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hD_pos _ ‹_›).le _))
  have hcombined_l : ∀ l ∈ U_idx,
      ε ^ s l * (∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
          (∏ m ∈ active.erase m₁, D m ^ (α m * t l)) ≤
        (2 * R_max ^ 2) ^ (s l * t l) * (2 : ℝ) ^ (n * t l) * (3 : ℝ) ^ (n * s l) *
          ε ^ t l * (∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (t l' * s l)) *
          (∏ m ∈ active.erase m₁, D m ^ (β m * s l)) := by
    intro l hl
    have hPX_pow := pow_le_pow_left₀ (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hD_pos _ ‹_›).le _)) (hPX_lb l hl) (t l)
    have hPY_pow := pow_le_pow_left₀
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hPY_ub l hl) (s l)
    rw [mul_pow, mul_pow, ← pow_mul] at hPX_pow
    conv_lhs at hPX_pow => simp only [← Finset.prod_pow, ← pow_mul]
    rw [mul_pow, mul_pow, ← pow_mul] at hPY_pow
    conv_rhs at hPY_pow => simp only [← Finset.prod_pow, ← pow_mul]
    have h1 := mul_le_mul_of_nonneg_left hPX_pow (pow_nonneg hε_pos.le (s l))
    have h2 := mul_le_mul_of_nonneg_left (hlocal l hl)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n * t l))
    have h3 := mul_le_mul_of_nonneg_left hPY_pow (show (0 : ℝ) ≤
      (2 : ℝ) ^ (n * t l) * ((2 * R_max ^ 2) ^ (s l * t l) * ε ^ t l) by positivity)
    calc
      ε ^ s l * (∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
          (∏ m ∈ active.erase m₁, D m ^ (α m * t l))
        = ε ^ s l * ((∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
            ∏ m ∈ active.erase m₁, D m ^ (α m * t l)) := by ring
      _ ≤ ε ^ s l * ((2 : ℝ) ^ (n * t l) *
            (∏ i ∈ Finset.univ \ CX l, ‖x (fX l) - x i‖) ^ t l) := h1
      _ = (2 : ℝ) ^ (n * t l) *
            (ε ^ s l * (∏ i ∈ Finset.univ \ CX l, ‖x (fX l) - x i‖) ^ t l) := by ring
      _ ≤ (2 : ℝ) ^ (n * t l) * ((2 * R_max ^ 2) ^ (s l * t l) * ε ^ t l *
            (∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖) ^ s l) := h2
      _ = (2 : ℝ) ^ (n * t l) * ((2 * R_max ^ 2) ^ (s l * t l) * ε ^ t l) *
            (∏ j ∈ Finset.univ \ CY l, ‖y (fY l) - y j‖) ^ s l := by ring
      _ ≤ (2 : ℝ) ^ (n * t l) * ((2 * R_max ^ 2) ^ (s l * t l) * ε ^ t l) *
            (3 ^ (n * s l) *
              ((∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (t l' * s l)) *
                ∏ m ∈ active.erase m₁, D m ^ (β m * s l))) := h3
      _ = _ := by ring
  have hprod_all := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hcombined_l
  simp only [Finset.prod_mul_distrib] at hprod_all
  have hd_X_prod_pos :
      0 < ∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l) := by
    refine Finset.prod_pos fun l _ ↦ Finset.prod_pos fun l' hl' ↦ pow_pos ?_ _
    have hdisj := add_lt_dist_of_disjoint_closedBall (mul_nonneg (by linarith) (hrX_pos (fX l)).le)
      (mul_nonneg (by linarith) (hrX_pos (fX l')).le)
      (hX_disj (Set.mem_univ l) (Set.mem_univ l') (Finset.mem_erase.mp hl').1.symm)
    rw [dist_eq_norm] at hdisj
    have h1 : 0 < R_v * rX (fX l) := mul_pos (by linarith) (hrX_pos (fX l))
    have h2 : 0 < R_v * rX (fX l') := mul_pos (by linarith) (hrX_pos (fX l'))
    linarith
  have hd_X_swap :
      (∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) =
        ∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (t l' * s l) :=
    offDiag_swap_prod_eq U_idx (fun l l' ↦ ‖x (fX l) - x (fX l')‖)
      (fun _ _ _ _ ↦ norm_sub_rev _ _) s t
  have hε_L : (∏ l ∈ U_idx, ε ^ s l) = ε ^ α m₁ := by rw [Finset.prod_pow_eq_pow_sum, hsum_s]
  have hε_R : (∏ l ∈ U_idx, ε ^ t l) = ε ^ β m₁ := by rw [Finset.prod_pow_eq_pow_sum, hsum_t]
  have hD_L :
      (∏ l ∈ U_idx, ∏ m ∈ active.erase m₁, D m ^ (α m * t l)) =
        ∏ m ∈ active.erase m₁, D m ^ (α m * β m₁) := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_t]
  have hD_R :
      (∏ l ∈ U_idx, ∏ m ∈ active.erase m₁, D m ^ (β m * s l)) =
        ∏ m ∈ active.erase m₁, D m ^ (β m * α m₁) := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_s]
  have hD_split :
      (∏ m ∈ active.erase m₁, D m ^ (α m * β m₁)) =
        (∏ m ∈ active.erase m₁, D m ^ (β m * α m₁)) *
          ∏ m ∈ active.erase m₁, D m ^ (α m * β m₁ - β m * α m₁) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hle : β m * α m₁ ≤ α m * β m₁ := by
      have := hratio_ge m (Finset.mem_of_mem_erase hm); nlinarith
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hconst_bd :
      (∏ l ∈ U_idx, (2 * R_max ^ 2) ^ (s l * t l)) * (∏ l ∈ U_idx, (2 : ℝ) ^ (n * t l)) *
        (∏ l ∈ U_idx, (3 : ℝ) ^ (n * s l)) ≤ C_step5 := by
    simp only [Finset.prod_pow_eq_pow_sum]
    have hc1 : (2 * R_max ^ 2) ^ (∑ l ∈ U_idx, s l * t l) ≤ (2 * R_max ^ 2) ^ (n ^ 2) := by
      refine pow_le_pow_right₀ (by nlinarith) ?_
      calc
        ∑ l ∈ U_idx, s l * t l ≤ ∑ l ∈ U_idx, s l * β m₁ := Finset.sum_le_sum fun l hl ↦
          Nat.mul_le_mul_left (s l) (hsum_t ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl)
        _ = α m₁ * β m₁ := by rw [← Finset.sum_mul, hsum_s]
        _ ≤ n ^ 2 := (Nat.mul_le_mul hα_le hβ_le).trans_eq (sq n).symm
    have hc2 : (2 : ℝ) ^ (∑ l ∈ U_idx, n * t l) ≤ (2 : ℝ) ^ (n ^ 2) := pow_le_pow_right₀
      (by norm_num) (by rw [← Finset.mul_sum, hsum_t, sq]; exact Nat.mul_le_mul_left n hβ_le)
    have hc3 : (3 : ℝ) ^ (∑ l ∈ U_idx, n * s l) ≤ (3 : ℝ) ^ (n ^ 2) := pow_le_pow_right₀
      (by norm_num) (by rw [← Finset.mul_sum, hsum_s, sq]; exact Nat.mul_le_mul_left n hα_le)
    calc
      (2 * R_max ^ 2) ^ (∑ l ∈ U_idx, s l * t l) * (2 : ℝ) ^ (∑ l ∈ U_idx, n * t l) *
          (3 : ℝ) ^ (∑ l ∈ U_idx, n * s l)
        ≤ (2 * R_max ^ 2) ^ (n ^ 2) * (2 : ℝ) ^ (n ^ 2) * (3 : ℝ) ^ (n ^ 2) :=
          mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by positivity))
            hc3 (by positivity) (by positivity)
      _ = (12 * R_max ^ 2) ^ (n ^ 2) := by
          rw [← mul_pow, ← mul_pow, show (2 * R_max ^ 2) * 2 * 3 = 12 * R_max ^ 2 by ring]
      _ ≤ C_step5 := pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg R_max]) _
  have hε_split : ε ^ β m₁ = ε ^ α m₁ * ε ^ (β m₁ - α m₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt₁.le]
  have hD_R_pos : 0 < ∏ m ∈ active.erase m₁, D m ^ (β m * α m₁) :=
    Finset.prod_pos fun m hm ↦ pow_pos (hD_pos m hm) _
  have hD_upper :
      (∏ m ∈ active.erase m₁, D m ^ (α m * β m₁ - β m * α m₁)) ≤ C_step5 * ε ^ (β m₁ - α m₁) := by
    refine le_of_mul_le_mul_left ?_
      (mul_pos (pow_pos hε_pos (α m₁)) (mul_pos hd_X_prod_pos hD_R_pos))
    calc
      (ε ^ α m₁ * ((∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
          (∏ m ∈ active.erase m₁, D m ^ (β m * α m₁)))) *
          (∏ m ∈ active.erase m₁, D m ^ (α m * β m₁ - β m * α m₁))
        = (∏ l ∈ U_idx, ε ^ s l) *
            (∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
            (∏ l ∈ U_idx, ∏ m ∈ active.erase m₁, D m ^ (α m * t l)) := by
          rw [hε_L, hD_L, hD_split]; ring
      _ ≤ (∏ l ∈ U_idx, (2 * R_max ^ 2) ^ (s l * t l)) * (∏ l ∈ U_idx, (2 : ℝ) ^ (n * t l)) *
            (∏ l ∈ U_idx, (3 : ℝ) ^ (n * s l)) * (∏ l ∈ U_idx, ε ^ t l) *
            (∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (t l' * s l)) *
            (∏ l ∈ U_idx, ∏ m ∈ active.erase m₁, D m ^ (β m * s l)) := hprod_all
      _ ≤ C_step5 * ε ^ (β m₁ - α m₁) *
            (ε ^ α m₁ *
              ((∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
              (∏ m ∈ active.erase m₁, D m ^ (β m * α m₁)))) := by
          rw [hε_R, hD_R, ← hd_X_swap, hε_split]
          have heq :
              (∏ l ∈ U_idx, (2 * R_max ^ 2) ^ (s l * t l)) * (∏ l ∈ U_idx, (2 : ℝ) ^ (n * t l)) *
              (∏ l ∈ U_idx, (3 : ℝ) ^ (n * s l)) * (ε ^ α m₁ * ε ^ (β m₁ - α m₁)) *
              (∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
              (∏ m ∈ active.erase m₁, D m ^ (β m * α m₁)) =
              ((∏ l ∈ U_idx, (2 * R_max ^ 2) ^ (s l * t l)) * (∏ l ∈ U_idx, (2 : ℝ) ^ (n * t l)) *
                (∏ l ∈ U_idx, (3 : ℝ) ^ (n * s l))) * ε ^ (β m₁ - α m₁) *
              (ε ^ α m₁ *
                ((∏ l ∈ U_idx, ∏ l' ∈ U_idx.erase l, ‖x (fX l) - x (fX l')‖ ^ (s l' * t l)) *
                (∏ m ∈ active.erase m₁, D m ^ (β m * α m₁)))) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_bd (by positivity))
            (by positivity)
      _ = _ := by rw [mul_comm]
  obtain ⟨m₂, hm₂_er, hm₂_lt⟩ := hex_strict
  let e : ArchSupercluster x y δ → ℕ := fun m ↦ α m * β m₁ - β m * α m₁
  have he_sum : ∑ m ∈ active.erase m₁, e m = n * (β m₁ - α m₁) := by
    have hsum_z : ((∑ m ∈ active.erase m₁, e m : ℕ) : ℤ) =
        ∑ m ∈ active.erase m₁, ((α m : ℤ) * β m₁ - (β m : ℤ) * α m₁) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : β m * α m₁ ≤ α m * β m₁ :=
        (hratio_ge m (Finset.mem_of_mem_erase hm)).trans_eq (by rw [mul_comm (β m₁)])
      change ((α m * β m₁ - β m * α m₁ : ℕ) : ℤ) = (α m : ℤ) * β m₁ - (β m : ℤ) * α m₁
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul]
    have h1 : ∑ m ∈ active.erase m₁, (α m : ℤ) = (n : ℤ) - α m₁ := by
      have hz := congrArg (fun k : ℕ ↦ (k : ℤ)) h_er_α
      rw [Nat.cast_sum, Nat.cast_sub hα_le] at hz; exact hz
    have h2 : ∑ m ∈ active.erase m₁, (β m : ℤ) = (n : ℤ) - β m₁ := by
      have hz := congrArg (fun k : ℕ ↦ (k : ℤ)) h_er_β
      rw [Nat.cast_sum, Nat.cast_sub hβ_le] at hz; exact hz
    apply Int.ofNat.inj
    calc
      ((∑ m ∈ active.erase m₁, e m : ℕ) : ℤ)
        = ∑ m ∈ active.erase m₁, ((α m : ℤ) * β m₁ - (β m : ℤ) * α m₁) := hsum_z
      _ = (∑ m ∈ active.erase m₁, (α m : ℤ)) * β m₁ -
            (∑ m ∈ active.erase m₁, (β m : ℤ)) * α m₁ := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ((n : ℤ) - α m₁) * β m₁ - ((n : ℤ) - β m₁) * α m₁ := by rw [h1, h2]
      _ = (n : ℤ) * ((β m₁ : ℤ) - α m₁) := by ring
      _ = ((n * (β m₁ - α m₁) : ℕ) : ℤ) := by rw [Nat.cast_mul, Nat.cast_sub hlt₁.le]
  have hA_ge : 8 ≤ A := by dsimp [A]; exact_mod_cast (by omega : 8 ≤ 8 * n)
  have hAρ_one : 1 ≤ A * ρ := one_le_mul_of_one_le_of_one_le (by linarith) hρ_one
  have hNinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have he_m₂ : 1 ≤ e m₂ := by
    have hlt_m₂ : β m₂ * α m₁ < α m₂ * β m₁ := by rw [mul_comm (α m₂)]; exact hm₂_lt
    dsimp [e]; omega
  have hDm₂_pow : (A * ρ) * (N⁻¹) ^ e m₂ < D m₂ ^ e m₂ := by
    have hlt1 : (A * ρ) * N⁻¹ < D m₂ := by simpa [δ, mul_assoc] using hD_gt m₂ hm₂_er
    have hpow_ge : (A * ρ) * (N⁻¹) ^ e m₂ ≤ ((A * ρ) * N⁻¹) ^ e m₂ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAρ_one (by omega)) (by positivity)
    exact hpow_ge.trans_lt (pow_lt_pow_left₀ hlt1 (by positivity) (by omega))
  have hD_lower : (A * ρ) * ε ^ (β m₁ - α m₁) < ∏ m ∈ active.erase m₁, D m ^ e m := by
    have hNinv_prod : (∏ m ∈ active.erase m₁, (N⁻¹) ^ e m) = ε ^ (β m₁ - α m₁) := by
      rw [Finset.prod_pow_eq_pow_sum, he_sum, pow_mul, hε_eq_Ninv]
    have hrest_le : (∏ m ∈ (active.erase m₁).erase m₂, (N⁻¹) ^ e m) ≤
        ∏ m ∈ (active.erase m₁).erase m₂, D m ^ e m :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ pow_le_pow_left₀ hNinv_pos.le
        ((le_mul_of_one_le_left hNinv_pos.le hAρ_one).trans
          (by simpa [δ, mul_assoc] using (hD_gt m (Finset.mem_of_mem_erase hm)).le)) _
    have hrest_pos : 0 < ∏ m ∈ (active.erase m₁).erase m₂, (N⁻¹) ^ e m :=
      Finset.prod_pos fun _ _ ↦ pow_pos hNinv_pos _
    rw [← hNinv_prod, ← Finset.mul_prod_erase (active.erase m₁) (fun m ↦ (N⁻¹) ^ e m) hm₂_er,
      ← Finset.mul_prod_erase (active.erase m₁) (fun m ↦ D m ^ e m) hm₂_er, ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hDm₂_pow hrest_pos)
      (mul_le_mul_of_nonneg_left hrest_le (pow_pos (hD_pos m₂ hm₂_er) _).le)
  have hlt_const : A * ρ < C_step5 :=
    lt_of_mul_lt_mul_right (hD_lower.trans_le hD_upper) (pow_pos hε_pos _).le
  have hC5_one : 1 ≤ C_step5 := one_le_pow₀ (by nlinarith only [hRmax_one])
  have h8 : C_step5 < 8 * C_step5 := by linarith only [hC5_one]
  have h8_le : 8 * C_step5 ≤ A * ρ :=
    mul_le_mul hA_ge hC5_ρ (zero_le_one.trans hC5_one) (by linarith only [hA_ge])
  exact absurd (hlt_const.trans (h8.trans_le h8_le)) (lt_irrefl _)

end ArchimedeanStepHelpers

/-! ### 3. Main propositions and non-vacuity witnesses -/

section MainResults

/-- **Appendix A.1 (`\label{prop: arch main}`)**: let `(K, ‖·‖)` be a finite-dimensional
normed `ℝ`-algebra field and `n : ℕ`. There exists a constant `C ≥ 1` (depending only on
`Module.finrank ℝ K` and `n`) such that for any `N ≥ 1` and `x, y : Fin n → K` in the closed
unit ball whose first `n` power sums agree within `N ^ (-n)`, there is a permutation
`σ : Equiv.Perm (Fin n)` with `‖x j - y (σ j)‖ ≤ C * N⁻¹` for all `j : Fin n`. -/
theorem archimedean_main_proposition {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    [FiniteDimensional ℝ K] (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℝ}, 1 ≤ N → ∀ {x y : Fin n → K},
        (∀ i : Fin n, ‖x i‖ ≤ 1) → (∀ i : Fin n, ‖y i‖ ≤ 1) →
        (∀ j : Fin n,
          ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤
            N ^ (-(n : ℤ))) →
        ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, ‖x j - y (σ j)‖ ≤ C * N⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, le_rfl, fun {_} _ {_ _} _ _ _ ↦ ⟨Equiv.refl _, fun j ↦ j.elim0⟩⟩
  let d : ℕ := Module.finrank ℝ K
  let Λ : ℝ := (2 : ℝ) ^ (n ^ 2) * pssTransferDilation n
  let R_max : ℝ := vitaliVariantBound d n Λ; let A : ℝ := 8 * (n : ℝ)
  let C_step5 : ℝ := (36 * R_max ^ 2) ^ (n ^ 2); let ρ₀ : ℝ := max Λ (max (2 * R_max) C_step5)
  let C : ℝ := max (2 * (2 : ℝ) ^ n) (2 * (n : ℝ) * ρ₀ * A ^ (2 * n))
  have hΛ_one : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pssTransferDilation n)
  have hRmax_one : 1 ≤ R_max := one_le_vitaliVariantBound d n hΛ_one
  have hρ₀_one : 1 ≤ ρ₀ := hΛ_one.trans (le_max_left _ _)
  have hA_one : 1 ≤ A := by dsimp [A]; exact_mod_cast (by omega : 1 ≤ 8 * n)
  have hC_one : 1 ≤ C :=
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))).trans
      (le_max_left _ _)
  refine ⟨C, hC_one, fun {N} hN {x y} hx hy hpsum ↦ ?_⟩
  have hN_pos : 0 < N := by linarith
  by_cases hN_small : N < (2 : ℝ) ^ n
  · refine ⟨Equiv.refl _, fun j ↦ ?_⟩
    have htri : ‖x j - y j‖ ≤ 2 :=
      (norm_sub_le (x j) (y j)).trans ((add_le_add (hx j) (hy j)).trans_eq (by norm_num))
    have h1 : 2 ≤ (2 * (2 : ℝ) ^ n) * N⁻¹ := by
      have hle : 1 ≤ (2 : ℝ) ^ n * N⁻¹ := (le_div_iff₀ hN_pos).mpr (by simpa using hN_small.le)
      linarith
    exact htri.trans (h1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hN_pos.le)))
  push Not at hN_small
  let ε : ℝ := N ^ (-(n : ℤ))
  have hε_pos : 0 < ε := zpow_pos hN_pos _
  have hε₁_le : (2 : ℝ) ^ (n ^ 2) * ε ≤ 1 := by
    have h1 : (2 : ℝ) ^ (n ^ 2) ≤ N ^ n := by
      rw [show (2 : ℝ) ^ (n ^ 2) = ((2 : ℝ) ^ n) ^ n by rw [← pow_mul, sq]]
      exact pow_le_pow_left₀ (by positivity) hN_small n
    have hε_eq : ε = (N ^ n)⁻¹ := by dsimp [ε]; rw [zpow_neg, zpow_natCast]
    rw [hε_eq]; exact (div_le_one (pow_pos hN_pos n)).mpr h1
  have hpsum_yx : ∀ j : Fin n,
      ‖(∑ i : Fin n, y i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, x i ^ ((j : ℕ) + 1))‖ ≤ ε :=
    fun j ↦ by rw [norm_sub_rev]; exact hpsum j
  have hcovXY := mutual_covering_pss hn hx hy hε_pos hε₁_le hpsum
  have hcovYX := mutual_covering_pss hn hy hx hε_pos hε₁_le hpsum_yx
  obtain ⟨L, fX, fY, R_v, _, _, _, _, _, hRv_one, hRv_max, hX_disj, hY_disj, hX_cov, hY_cov,
      hXY_comp⟩ :=
    vitali_variant (n := n) (Finset.univ : Finset (Fin n)) x (pssRadius x ε)
      (fun i _ ↦ (pssRadius_pos x hε_pos i).le) (Finset.univ : Finset (Fin n)) y (pssRadius y ε)
      (fun j _ ↦ (pssRadius_pos y hε_pos j).le) (Finset.card_fin n).le (Finset.card_fin n).le
      hΛ_one (by simpa using hcovXY) (by simpa using hcovYX)
  obtain ⟨k, hk_lt, hpig⟩ := archSupercluster_pigeonhole hn x y (zero_le_one.trans hρ₀_one) hA_one
    (inv_nonneg.mpr hN_pos.le)
  let ρ : ℝ := ρ₀ * A ^ k; let δ : ℝ := ρ * N⁻¹
  have hρ_lo : ρ₀ ≤ ρ := le_mul_of_one_le_right (zero_le_one.trans hρ₀_one) (one_le_pow₀ hA_one)
  have hρ_hi : ρ ≤ ρ₀ * A ^ (2 * n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA_one hk_lt.le) (zero_le_one.trans hρ₀_one)
  have hδ_nonneg : 0 ≤ δ :=
    mul_nonneg (zero_le_one.trans (hρ₀_one.trans hρ_lo)) (inv_nonneg.mpr hN_pos.le)
  have hε_rpow : ε ^ ((n : ℝ)⁻¹) = N⁻¹ := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [ε]; rw [← Real.rpow_intCast, ← Real.rpow_mul hN_pos.le]
    push_cast; rw [neg_mul, mul_inv_cancel₀ hn0, Real.rpow_neg_one]
  have hcov_xy : ∀ i : Fin n, ∃ j : Fin n, ‖x i - y j‖ ≤ δ := fun i ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcovXY (Set.mem_iUnion.mpr
      ⟨i, Metric.mem_closedBall_self (pssRadius_pos x hε_pos i).le⟩))
    rw [Metric.mem_closedBall, dist_eq_norm] at hj
    exact ⟨j, hj.trans (mul_le_mul ((le_max_left _ _).trans hρ_lo)
      ((pssRadius_le_rpow_inv y ε j).trans_eq hε_rpow) (pssRadius_pos y hε_pos j).le
        (zero_le_one.trans (hρ₀_one.trans hρ_lo)))⟩
  have hcov_yx : ∀ j : Fin n, ∃ i : Fin n, ‖x i - y j‖ ≤ δ := fun j ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcovYX (Set.mem_iUnion.mpr
      ⟨j, Metric.mem_closedBall_self (pssRadius_pos y hε_pos j).le⟩))
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hi
    exact ⟨i, hi.trans (mul_le_mul ((le_max_left _ _).trans hρ_lo)
      ((pssRadius_le_rpow_inv x ε i).trans_eq hε_rpow) (pssRadius_pos x hε_pos i).le
        (zero_le_one.trans (hρ₀_one.trans hρ_lo)))⟩
  have hcov_UV : ∀ m : ArchSupercluster x y δ,
      (archSuperclusterU x y δ m).Nonempty ↔ (archSuperclusterV x y δ m).Nonempty := fun m ↦
    ⟨fun ⟨i, hi⟩ ↦ by
      obtain ⟨j, hj_le⟩ := hcov_xy i
      refine ⟨j, mem_archSuperclusterV.mpr
        ((Quotient.sound ?_).trans (mem_archSuperclusterU.mp hi))⟩
      exact Relation.ReflTransGen.single
        (show ‖archEvalSum x y (Sum.inr j) - archEvalSum x y (Sum.inl i)‖ ≤ δ by
          simpa [archEvalSum, norm_sub_rev] using hj_le),
     fun ⟨j, hj⟩ ↦ by
      obtain ⟨i, hi_le⟩ := hcov_yx j
      refine ⟨i, mem_archSuperclusterU.mpr
        ((Quotient.sound ?_).trans (mem_archSuperclusterV.mp hj))⟩
      exact Relation.ReflTransGen.single
        (show ‖archEvalSum x y (Sum.inl i) - archEvalSum x y (Sum.inr j)‖ ≤ δ from hi_le)⟩
  by_cases hcard_all : ∀ m : ArchSupercluster x y δ,
      (archSuperclusterU x y δ m).card = (archSuperclusterV x y δ m).card
  · obtain ⟨σ, hσ⟩ := exists_perm_of_archSupercluster_card_eq hδ_nonneg hcard_all
    refine ⟨σ, fun j ↦ (hσ j).trans ?_⟩
    calc
      (2 * n : ℝ) * δ = (2 * (n : ℝ) * ρ) * N⁻¹ := by dsimp [δ]; ring
      _ ≤ (2 * (n : ℝ) * ρ₀ * A ^ (2 * n)) * N⁻¹ := by
          rw [mul_assoc (2 * (n : ℝ)) ρ₀ (A ^ (2 * n))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ_hi (by positivity)) (inv_nonneg.mpr hN_pos.le)
      _ ≤ C * N⁻¹ := mul_le_mul_of_nonneg_right
          (le_max_right (2 * (2 : ℝ) ^ n) (2 * (n : ℝ) * ρ₀ * A ^ (2 * n)))
          (inv_nonneg.mpr hN_pos.le)
  · exfalso
    exact step5_contradiction hn hN (rfl : ε = N ^ (-(n : ℤ))) x y hRv_one hRv_max
      (by simpa using hX_disj) (by simpa using hY_disj)
      (fun i ↦ hX_cov i (Finset.mem_univ i)) (fun j ↦ hY_cov j (Finset.mem_univ j)) hXY_comp
      ((le_max_left _ _).trans ((le_max_right _ _).trans hρ_lo))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hρ_lo))
      hpig hcov_UV hcard_all

/-- Real specialization of `archimedean_main_proposition` (`K = ℝ`). -/
theorem archimedean_main_real (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℝ}, 1 ≤ N → ∀ {x y : Fin n → ℝ},
        (∀ i : Fin n, ‖x i‖ ≤ 1) → (∀ i : Fin n, ‖y i‖ ≤ 1) →
        (∀ j : Fin n,
          ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤
            N ^ (-(n : ℤ))) →
        ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, ‖x j - y (σ j)‖ ≤ C * N⁻¹ :=
  archimedean_main_proposition (K := ℝ) n

/-- Complex specialization of `archimedean_main_proposition` (`K = ℂ`). -/
theorem archimedean_main_complex (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℝ}, 1 ≤ N → ∀ {x y : Fin n → ℂ},
        (∀ i : Fin n, ‖x i‖ ≤ 1) → (∀ i : Fin n, ‖y i‖ ≤ 1) →
        (∀ j : Fin n,
          ‖(∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))‖ ≤
            N ^ (-(n : ℤ))) →
        ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, ‖x j - y (σ j)‖ ≤ C * N⁻¹ :=
  archimedean_main_proposition (K := ℂ) n

private lemma witness_N_bound (C : ℝ) :
    1 ≤ max 1 (10 * C) ∧ C * (max 1 (10 * C))⁻¹ ≤ 1 / 10 := by
  refine ⟨le_max_left _ _, ?_⟩
  have hN_pos : 0 < max 1 (10 * C) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← div_eq_mul_inv, div_le_iff₀ hN_pos]
  linarith [le_max_right (1 : ℝ) (10 * C)]

/-- Non-vacuity witness over `ℝ` (`n = 2`): `x = ![-1/2, 1/2]` and `y = ![1/2, -1/2]` have
identical power sums and satisfy the hypotheses of `archimedean_main_real 2` for
`N = max 1 (10 * C)`, forcing the non-identity permutation `Equiv.swap 0 1`. -/
theorem archimedean_main_witness_real :
    ∃ (C N : ℝ) (σ : Equiv.Perm (Fin 2)),
      1 ≤ C ∧ 1 ≤ N ∧ C * N⁻¹ ≤ 1 / 10 ∧ σ = Equiv.swap 0 1 ∧
      (∀ i : Fin 2, ‖(![-(1 / 2 : ℝ), 1 / 2] i)‖ ≤ 1) ∧
      (∀ i : Fin 2, ‖(![(1 / 2 : ℝ), -(1 / 2)] i)‖ ≤ 1) ∧
      (∀ j : Fin 2,
        ‖(∑ i : Fin 2, (![-(1 / 2 : ℝ), 1 / 2] i) ^ ((j : ℕ) + 1)) -
          (∑ i : Fin 2, (![(1 / 2 : ℝ), -(1 / 2)] i) ^ ((j : ℕ) + 1))‖ ≤ N ^ (-(2 : ℤ))) ∧
      (∀ j : Fin 2,
        ‖(![-(1 / 2 : ℝ), 1 / 2] j) - (![(1 / 2 : ℝ), -(1 / 2)] (σ j))‖ ≤ C * N⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := archimedean_main_real 2
  let N : ℝ := max 1 (10 * C); obtain ⟨hN1, hCN⟩ := witness_N_bound C
  let x : Fin 2 → ℝ := ![-(1 / 2 : ℝ), 1 / 2]; let y : Fin 2 → ℝ := ![(1 / 2 : ℝ), -(1 / 2)]
  have hx : ∀ i : Fin 2, ‖x i‖ ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : ∀ i : Fin 2, ‖y i‖ ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hpsum : ∀ j : Fin 2,
      ‖(∑ i : Fin 2, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin 2, y i ^ ((j : ℕ) + 1))‖ ≤
        N ^ (-(2 : ℤ)) := fun j ↦ by
    have hzero : (∑ i : Fin 2, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin 2, y i ^ ((j : ℕ) + 1)) = 0 := by
      fin_cases j <;> simp [x, y, Fin.sum_univ_two]
    rw [hzero, norm_zero]; positivity
  obtain ⟨σ, hσ⟩ := hC hN1 hx hy hpsum
  have h0 : σ 0 = 1 := by
    by_contra hne; have hσ0 : σ 0 = 0 := by omega
    have hd := hσ 0; rw [hσ0] at hd; have h1 : ‖x 0 - y 0‖ = 1 := by norm_num [x, y]
    linarith
  have h1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1); omega
  refine ⟨C, N, σ, hC1, hN1, hCN, ?_, hx, hy, hpsum, hσ⟩
  ext i; fin_cases i <;> simp [h0, h1]

/-- Non-vacuity witness over `ℂ` (`n = 2`): `x = ![1/2, I/2]` and `y = ![I/2, 1/2]` have identical
power sums and satisfy the hypotheses of `archimedean_main_complex 2` for `N = max 1 (10 * C)`,
forcing the non-identity permutation `Equiv.swap 0 1`. -/
theorem archimedean_main_witness_complex :
    ∃ (C N : ℝ) (σ : Equiv.Perm (Fin 2)),
      1 ≤ C ∧ 1 ≤ N ∧ C * N⁻¹ ≤ 1 / 10 ∧ σ = Equiv.swap 0 1 ∧
      (∀ i : Fin 2, ‖(![(1 / 2 : ℂ), Complex.I / 2] i)‖ ≤ 1) ∧
      (∀ i : Fin 2, ‖(![Complex.I / 2, (1 / 2 : ℂ)] i)‖ ≤ 1) ∧
      (∀ j : Fin 2,
        ‖(∑ i : Fin 2, (![(1 / 2 : ℂ), Complex.I / 2] i) ^ ((j : ℕ) + 1)) -
          (∑ i : Fin 2, (![Complex.I / 2, (1 / 2 : ℂ)] i) ^ ((j : ℕ) + 1))‖ ≤ N ^ (-(2 : ℤ))) ∧
      (∀ j : Fin 2,
        ‖(![(1 / 2 : ℂ), Complex.I / 2] j) - (![Complex.I / 2, (1 / 2 : ℂ)] (σ j))‖ ≤
          C * N⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := archimedean_main_complex 2
  let N : ℝ := max 1 (10 * C); obtain ⟨hN1, hCN⟩ := witness_N_bound C
  let x : Fin 2 → ℂ := ![(1 / 2 : ℂ), Complex.I / 2]
  let y : Fin 2 → ℂ := ![Complex.I / 2, (1 / 2 : ℂ)]
  have hx : ∀ i : Fin 2, ‖x i‖ ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy : ∀ i : Fin 2, ‖y i‖ ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hpsum : ∀ j : Fin 2,
      ‖(∑ i : Fin 2, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin 2, y i ^ ((j : ℕ) + 1))‖ ≤
        N ^ (-(2 : ℤ)) := fun j ↦ by
    have hzero : (∑ i : Fin 2, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin 2, y i ^ ((j : ℕ) + 1)) = 0 := by
      fin_cases j
      · simp [x, y, Fin.sum_univ_two]; ring
      · simp [x, y, Fin.sum_univ_two]; ring
    rw [hzero, norm_zero]; positivity
  obtain ⟨σ, hσ⟩ := hC hN1 hx hy hpsum
  have h0 : σ 0 = 1 := by
    by_contra hne; have hσ0 : σ 0 = 0 := by omega
    have hd := hσ 0; rw [hσ0] at hd
    have hre : (1 / 2 : ℝ) ≤ ‖x 0 - y 0‖ := by
      have h1 := Complex.abs_re_le_norm (x 0 - y 0)
      have h2 : (x 0 - y 0).re = 1 / 2 := by simp [x, y]
      simpa [h2] using h1
    linarith
  have h1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (0 : Fin 2) ≠ 1); omega
  refine ⟨C, N, σ, hC1, hN1, hCN, ?_, hx, hy, hpsum, hσ⟩
  ext i; fin_cases i <;> simp [h0, h1]

end MainResults

end

end Papers.arxiv_2203_13644
