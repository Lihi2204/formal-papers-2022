module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v1),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Distributions.Uniform.Permutation

/-!
# Balanced Client Partitions, Permutation Sampling Averages, and Local SGD

Balanced `M`-way client partitions of `Fin (M * K)` induced by permutations, round-robin client
rotations (`alg3`), finite-sum permutation sampling bridges to without-replacement `powersetCard`
expectations/variances, local SGD trajectories (`eqn17`), and Jensen consequences of Assumption 3.

## Main declarations

* `Papers.arxiv_2207_04330.modelBlock`, `Papers.arxiv_2207_04330.subsetOfPerm`,
  `Papers.arxiv_2207_04330.mfaRRSubset`:
  balanced `M`-way partitions and round-robin assignments (`alg2`, `alg3`).
* `Papers.arxiv_2207_04330.existsUnique_round_mem_mfaRRSubset`,
  `Papers.arxiv_2207_04330.sum_mfaRRSubset_rounds`:
  unique per-frame client-model coverage under MFA-RR.
* `Papers.arxiv_2207_04330.perm_subsetOfPerm_avg_eq`,
  `Papers.arxiv_2207_04330.perm_subsetOfPerm_miniBatchAvg_eq`,
  `Papers.arxiv_2207_04330.perm_subsetOfPerm_var_le`:
  permutation-average bridge to uniform without-replacement `powersetCard` sums.
* `Papers.arxiv_2207_04330.localSDGIter`,
  `Papers.arxiv_2207_04330.localBatchAt`,
  `Papers.arxiv_2207_04330.norm_clientGrad_sq_le_of_hasBoundedStochGradAt`,
  `Papers.arxiv_2207_04330.norm_globalGrad_le_of_hasBoundedStochGradAt`:
  local SGD trajectory and Assumption 3 bounds (`assump3`, `eqn17`, `eqn94`).

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v1`), Sections 2–3 (`alg1`–`alg3`, Remark line 328) and
  Appendix (`eqn17`, `eqn94`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_04330

/-! ### Balanced client partitions and round-robin matching -/

section ClientPartitions

/-- Canonical deterministic `K`-element block `modelBlock M K m ⊆ Fin (M * K)`. -/
def modelBlock (M K : ℕ) (m : Fin M) : Finset (Fin (M * K)) :=
  Finset.univ.map ⟨fun j : Fin K ↦ finProdFinEquiv (m, j),
    fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩

/-- Definitional expansion of `modelBlock`. -/
theorem modelBlock_def (M K : ℕ) (m : Fin M) :
    modelBlock M K m = Finset.univ.map ⟨fun j : Fin K ↦ finProdFinEquiv (m, j),
      fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩ := by
  rfl

/-- Each deterministic block has cardinality `K`. -/
@[simp]
theorem card_modelBlock (M K : ℕ) (m : Fin M) : (modelBlock M K m).card = K := by
  rw [modelBlock_def, Finset.card_map, Finset.card_fin]

/-- Membership characterization for `modelBlock`. -/
@[simp]
theorem mem_modelBlock_iff {M K : ℕ} {m : Fin M} {x : Fin (M * K)} :
    x ∈ modelBlock M K m ↔ (finProdFinEquiv.symm x).1 = m := by
  rw [modelBlock_def, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (m, j))).1 = m
    rw [finProdFinEquiv.symm_apply_apply]
  · intro hm
    refine ⟨(finProdFinEquiv.symm x).2, Finset.mem_univ _, ?_⟩
    change finProdFinEquiv (m, (finProdFinEquiv.symm x).2) = x
    rw [← hm, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Distinct model blocks are disjoint. -/
theorem disjoint_modelBlock {M K : ℕ} {m₁ m₂ : Fin M} (h : m₁ ≠ m₂) :
    Disjoint (modelBlock M K m₁) (modelBlock M K m₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_modelBlock_iff] at hx₁ hx₂
  exact h (hx₁.symm.trans hx₂)

/-- Client subset `S_m` induced by a client permutation `σ : Equiv.Perm (Fin (M * K))`. -/
def subsetOfPerm {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (m : Fin M) :
    Finset (Fin (M * K)) :=
  (modelBlock M K m).map σ.toEmbedding

/-- Definitional expansion of `subsetOfPerm`. -/
theorem subsetOfPerm_def {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (m : Fin M) :
    subsetOfPerm σ m = (modelBlock M K m).map σ.toEmbedding := by
  rfl

/-- Every subset in the balanced partition has cardinality `K`. -/
@[simp]
theorem card_subsetOfPerm {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (m : Fin M) :
    (subsetOfPerm σ m).card = K := by
  rw [subsetOfPerm_def, Finset.card_map, card_modelBlock]

/-- Distinct subsets in the partition are disjoint. -/
theorem disjoint_subsetOfPerm {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) {m₁ m₂ : Fin M}
    (h : m₁ ≠ m₂) : Disjoint (subsetOfPerm σ m₁) (subsetOfPerm σ m₂) := by
  rw [subsetOfPerm_def, subsetOfPerm_def, Finset.disjoint_left]
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have h1 : a = b := σ.injective hab.symm
  subst h1
  exact Finset.disjoint_left.mp (disjoint_modelBlock h) ha hb

/-- Model block index assigned to client `k` under permutation `σ`. -/
def permModelOfClient {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (k : Fin (M * K)) : Fin M :=
  (finProdFinEquiv.symm (σ.symm k)).1

/-- Membership in `subsetOfPerm σ m` is equivalent to `permModelOfClient σ k = m`. -/
@[simp]
theorem mem_subsetOfPerm_iff {M K : ℕ} {σ : Equiv.Perm (Fin (M * K))} {m : Fin M}
    {k : Fin (M * K)} : k ∈ subsetOfPerm σ m ↔ permModelOfClient σ k = m := by
  rw [subsetOfPerm_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Equiv.toEmbedding_apply] at *
    simpa [permModelOfClient] using mem_modelBlock_iff.mp hx
  · intro hk
    refine ⟨σ.symm k, mem_modelBlock_iff.mpr hk, ?_⟩
    simp

/-- MFA-RR subset assigned to model `m` in round `u` of a frame (`alg3`, line 275): subset
`j = m - u` is mapped to model `j + u = m`. -/
def mfaRRSubset {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (u m : Fin M) :
    Finset (Fin (M * K)) :=
  subsetOfPerm σ (m - u)

/-- Definitional expansion of `mfaRRSubset`. -/
theorem mfaRRSubset_def {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (u m : Fin M) :
    mfaRRSubset σ u m = subsetOfPerm σ (m - u) := by
  rfl

/-- Every MFA-RR subset has cardinality `K`. -/
@[simp]
theorem card_mfaRRSubset {M K : ℕ} (σ : Equiv.Perm (Fin (M * K))) (u m : Fin M) :
    (mfaRRSubset σ u m).card = K := by
  rw [mfaRRSubset_def, card_subsetOfPerm]

/-- In one frame of `M` rounds, each client-model pair `(k, m)` is trained in a unique round
`u` (`alg3`, Remark line 328). -/
theorem existsUnique_round_mem_mfaRRSubset {M K : ℕ} (σ : Equiv.Perm (Fin (M * K)))
    (m : Fin M) (k : Fin (M * K)) : ∃! u : Fin M, k ∈ mfaRRSubset σ u m := by
  have : NeZero M := ⟨m.pos.ne'⟩
  refine ⟨m - permModelOfClient σ k, ?_, fun u hu ↦ ?_⟩
  · simp only [mfaRRSubset_def, mem_subsetOfPerm_iff]
    abel
  · simp only [mfaRRSubset_def, mem_subsetOfPerm_iff] at hu
    rw [hu]
    abel

/-- Summing a client function over the `M` MFA-RR rounds in one frame covers all `M * K`
clients once. -/
theorem sum_mfaRRSubset_rounds {E : Type*} [AddCommMonoid E] {M K : ℕ}
    (σ : Equiv.Perm (Fin (M * K))) (m : Fin M) (f : Fin (M * K) → E) :
    ∑ u : Fin M, ∑ k ∈ mfaRRSubset σ u m, f k = ∑ k : Fin (M * K), f k := by
  have : NeZero M := ⟨m.pos.ne'⟩
  have hdisj : ∀ u₁ ∈ Finset.univ, ∀ u₂ ∈ Finset.univ, u₁ ≠ u₂ →
      Disjoint (mfaRRSubset σ u₁ m) (mfaRRSubset σ u₂ m) := by
    intro u₁ _ u₂ _ h
    rw [mfaRRSubset_def, mfaRRSubset_def]
    exact disjoint_subsetOfPerm σ (fun hsub ↦ h (by
      have h1 := congrArg (fun x ↦ m - x) hsub
      calc
        u₁ = m - (m - u₁) := by abel
        _ = m - (m - u₂) := h1
        _ = u₂ := by abel))
  rw [← Finset.sum_biUnion hdisj]
  have hcov : Finset.univ.biUnion (fun u : Fin M ↦ mfaRRSubset σ u m) = Finset.univ := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, hu, _⟩ := existsUnique_round_mem_mfaRRSubset σ m k
    exact ⟨u, hu⟩
  rw [hcov]

end ClientPartitions

/-! ### Permutation-average bridge to without-replacement `powersetCard` -/

section PermBridge

/-- Averaging any function `f` of `subsetOfPerm σ j` over all permutations `σ` equals its
uniform average over `K`-element subsets `(Finset.univ : Finset (Fin (M * K))).powersetCard K`. -/
theorem perm_subsetOfPerm_avg_eq {E' : Type*} [AddCommMonoid E'] [Module ℝ E']
    {M K : ℕ} (hM : 1 ≤ M) (j : Fin M)
    (f : Finset (Fin (M * K)) → E') :
    (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (M * K)), f (subsetOfPerm σ j) =
      (Nat.choose (M * K) K : ℝ)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset (Fin (M * K))).powersetCard K, f S := by
  have hK_le : K ≤ M * K := Nat.le_mul_of_pos_left K hM
  let mP : MeasurableSpace (Equiv.Perm (Fin (M * K))) := ⊤
  let sP : MeasurableSingletonClass (Equiv.Perm (Fin (M * K))) := ⟨fun _ ↦ trivial⟩
  let mF : MeasurableSpace (Finset (Fin (M * K))) := ⊤
  let sF : MeasurableSingletonClass (Finset (Fin (M * K))) := ⟨fun _ ↦ trivial⟩
  have hmap : (uniformOn (Set.univ : Set (Equiv.Perm (Fin (M * K))))).map
      (fun σ ↦ subsetOfPerm σ j) =
      uniformOn ((Finset.univ : Finset (Fin (M * K))).powersetCard K :
        Set (Finset (Fin (M * K)))) := by
    have h1 := (modelBlock M K j).map_uniformOn_perm
    rw [card_modelBlock] at h1
    have hpow : Set.powersetCard (Fin (M * K)) K =
        ((Finset.univ : Finset (Fin (M * K))).powersetCard K :
          Set (Finset (Fin (M * K)))) := by
      ext S
      simp [Set.powersetCard, Finset.mem_powersetCard]
    simpa only [subsetOfPerm_def, hpow] using h1
  let P := (Finset.univ : Finset (Fin (M * K))).powersetCard K
  have hmem : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (M * K)))),
      subsetOfPerm σ j ∈ P := by
    intro σ _
    simp [P, Finset.mem_powersetCard]
  have hfiber_card : ∀ S ∈ P,
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦
        subsetOfPerm σ j = S)).card : ℝ) * (Nat.choose (M * K) K : ℝ) =
      Fintype.card (Equiv.Perm (Fin (M * K))) := by
    intro S hS
    have hlhs_m :
        (((uniformOn (Set.univ : Set (Equiv.Perm (Fin (M * K))))).map
          (fun σ ↦ subsetOfPerm σ j)).real {S}) =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦
            subsetOfPerm σ j = S)).card : ℝ) / Fintype.card (Equiv.Perm (Fin (M * K))) := by
      rw [Measure.real_def, Measure.map_apply (measurable_of_countable _)
        (MeasurableSet.singleton S)]
      have hpre : (fun σ ↦ subsetOfPerm σ j) ⁻¹' {S} =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦
            subsetOfPerm σ j = S) : Finset _) : Set _) := by
        ext σ
        simp
      rw [hpre, ← Measure.real_def, Finset.uniformOn_univ_real_finset]
    have hrhs_m : (uniformOn (P : Set (Finset (Fin (M * K))))).real {S} =
        (Nat.choose (M * K) K : ℝ)⁻¹ := by
      rw [Measure.real_def, Finset.uniformOn_coe_finset_apply_singleton]
      simp [hS, P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have heq := congrArg (fun μ : Measure (Finset (Fin (M * K))) ↦ μ.real {S}) hmap
    rw [hlhs_m, hrhs_m] at heq
    have hchpos : (0 : ℝ) < Nat.choose (M * K) K :=
      Nat.cast_pos.mpr (Nat.choose_pos hK_le)
    have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (M * K))) :=
      Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hchpos.ne', hperm_pos.ne'] at heq ⊢
    linarith
  have hfib : ∑ σ : Equiv.Perm (Fin (M * K)), f (subsetOfPerm σ j) =
      ∑ S ∈ P, (Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦
        subsetOfPerm σ j = S)).card • f S := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem (fun σ ↦ f (subsetOfPerm σ j))]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    calc
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦ subsetOfPerm σ j = S),
          f (subsetOfPerm σ j)
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦ subsetOfPerm σ j = S),
            f S := Finset.sum_congr rfl fun σ hσ ↦ by
              rw [(Finset.mem_filter.mp hσ).2]
      _ = (Finset.univ.filter (fun σ : Equiv.Perm (Fin (M * K)) ↦
            subsetOfPerm σ j = S)).card • f S := by rw [Finset.sum_const]
  rw [hfib, Finset.smul_sum]
  have hch_ne : (Nat.choose (M * K) K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hK_le).ne'
  have hperm_ne : (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hc := hfiber_card S hS
  field_simp [hch_ne, hperm_ne]
  linarith

/-- Uniform expectation of `miniBatchAvg v (subsetOfPerm σ j)` over all client permutations `σ`
equals the full-population average `miniBatchAvg v Finset.univ`. -/
theorem perm_subsetOfPerm_miniBatchAvg_eq {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (j : Fin M) (v : Fin (M * K) → E') :
    (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (M * K)), ProbabilityTheory.miniBatchAvg v (subsetOfPerm σ j) =
      ProbabilityTheory.miniBatchAvg v Finset.univ := by
  rw [perm_subsetOfPerm_avg_eq hM j (fun S ↦ ProbabilityTheory.miniBatchAvg v S)]
  have hK_le : K ≤ #(Finset.univ : Finset (Fin (M * K))) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left K hM
  simpa [Finset.card_univ, Fintype.card_fin] using
    ProbabilityTheory.miniBatchAvg_powersetCard_eq hK hK_le v

/-- Uniform without-replacement variance bound over all client permutations `σ` for `subsetOfPerm`:
gives the exact factor `(M - 1) / (M * K - 1)` in `C` (`thm1`, `eqn14`). -/
theorem perm_subsetOfPerm_var_le {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (j : Fin M) (v : Fin (M * K) → E') :
    (Fintype.card (Equiv.Perm (Fin (M * K))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (M * K)),
          ‖ProbabilityTheory.miniBatchAvg v (subsetOfPerm σ j) -
            ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^ 2 ≤
      ((M : ℝ) - 1) / ((M * K : ℝ) - 1) *
        ((M * K : ℝ)⁻¹ * ∑ k : Fin (M * K), ‖v k‖ ^ 2) := by
  rw [← smul_eq_mul, perm_subsetOfPerm_avg_eq hM j
    (fun S ↦ ‖ProbabilityTheory.miniBatchAvg v S - ProbabilityTheory.miniBatchAvg v Finset.univ‖ ^
      2), smul_eq_mul]
  rcases hM.eq_or_lt with rfl | hM2
  · have hpow : (Finset.univ : Finset (Fin (1 * K))).powersetCard K = {Finset.univ} := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.powersetCard_self (Finset.univ : Finset (Fin (1 * K)))
    simp [hpow]
  · have hN2 : 2 ≤ #(Finset.univ : Finset (Fin (M * K))) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul hM2 hK
    have hK_le : K ≤ #(Finset.univ : Finset (Fin (M * K))) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.le_mul_of_pos_left K hM
    have heq := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
      hK hK_le hN2 v
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul] at heq ⊢
    rw [heq]
    have hcoeff : ((M * K : ℝ) - K) / (((M * K : ℝ) - 1) * K) =
        ((M : ℝ) - 1) / ((M * K : ℝ) - 1) := by
      have hKpos : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
      field_simp
    rw [hcoeff]
    have hnonneg : 0 ≤ ((M : ℝ) - 1) / ((M * K : ℝ) - 1) := by
      have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have hNgt : (1 : ℝ) < (M : ℝ) * K := by
        have : (2 : ℝ) ≤ (M : ℝ) * K := by
          exact_mod_cast (by simpa [Finset.card_univ, Fintype.card_fin] using hN2)
        linarith
      exact div_nonneg (sub_nonneg.mpr hMpos) (sub_pos.mpr hNgt).le
    refine mul_le_mul_of_nonneg_left ?_ hnonneg
    exact mul_le_mul_of_nonneg_left
      (ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le _ v) (by positivity)

end PermBridge

/-! ### Local SGD trajectory and Assumption 3 gradient bounds -/

section LocalSGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `p`-th iterate of local SGD on client `k` for model `m` with constant round learning rate
`η`, mini-batch stream `ξ : ℕ → Finset (Fin calN)`, and initial iterate `w₀` (`eqn17`). -/
def localSDGIter {M N calN : ℕ} (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (η : ℝ) (ξ : ℕ → Finset (Fin calN)) (w₀ : H) : ℕ → H
  | 0 => w₀
  | p + 1 =>
      let u := localSDGIter gradSample m k η ξ w₀ p
      u - η • miniBatchGrad gradSample m k (ξ p) u

/-- Initial value of `localSDGIter` at `p = 0`. -/
@[simp]
theorem localSDGIter_zero {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (η : ℝ) (ξ : ℕ → Finset (Fin calN)) (w₀ : H) :
    localSDGIter gradSample m k η ξ w₀ 0 = w₀ := by
  rfl

/-- One local SGD step `p → p + 1` of `localSDGIter`. -/
@[simp]
theorem localSDGIter_succ {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (η : ℝ) (ξ : ℕ → Finset (Fin calN)) (w₀ : H) (p : ℕ) :
    localSDGIter gradSample m k η ξ w₀ (p + 1) =
      localSDGIter gradSample m k η ξ w₀ p -
        η • miniBatchGrad gradSample m k (ξ p) (localSDGIter gradSample m k η ξ w₀ p) := by
  rfl

/-- `localSDGIter` depends only on batches strictly prior to `p`. -/
theorem localSDGIter_congr_lt {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (η : ℝ) (ξ₁ ξ₂ : ℕ → Finset (Fin calN)) (w₀ : H) :
    ∀ p : ℕ, (∀ q < p, ξ₁ q = ξ₂ q) →
      localSDGIter gradSample m k η ξ₁ w₀ p = localSDGIter gradSample m k η ξ₂ w₀ p
  | 0, _ => rfl
  | p + 1, h => by
      have hp : localSDGIter gradSample m k η ξ₁ w₀ p =
          localSDGIter gradSample m k η ξ₂ w₀ p :=
        localSDGIter_congr_lt gradSample m k η ξ₁ ξ₂ w₀ p fun q hq ↦
          h q (Nat.lt_succ_of_lt hq)
      simp only [localSDGIter_succ, hp, h p (Nat.lt_succ_self p)]

/-- Total client displacement over `p` local SGD steps equals `-η • ∑ q < p, g_q`. -/
theorem localSDGIter_sub_init {M N calN : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) (k : Fin N) (η : ℝ) (ξ : ℕ → Finset (Fin calN)) (w₀ : H) :
    ∀ p : ℕ, localSDGIter gradSample m k η ξ w₀ p - w₀ =
      -(η • ∑ q ∈ Finset.range p,
        miniBatchGrad gradSample m k (ξ q) (localSDGIter gradSample m k η ξ w₀ q))
  | 0 => by simp
  | p + 1 => by
      have ih := localSDGIter_sub_init gradSample m k η ξ w₀ p
      rw [localSDGIter_succ, Finset.sum_range_succ, smul_add, neg_add, ← sub_eq_add_neg]
      calc
        localSDGIter gradSample m k η ξ w₀ p -
            η • miniBatchGrad gradSample m k (ξ p)
              (localSDGIter gradSample m k η ξ w₀ p) - w₀
          = (localSDGIter gradSample m k η ξ w₀ p - w₀) -
              η • miniBatchGrad gradSample m k (ξ p)
                (localSDGIter gradSample m k η ξ w₀ p) := by abel
        _ = -(η • ∑ q ∈ Finset.range p,
              miniBatchGrad gradSample m k (ξ q)
                (localSDGIter gradSample m k η ξ w₀ q)) -
              η • miniBatchGrad gradSample m k (ξ p)
                (localSDGIter gradSample m k η ξ w₀ p) := by rw [ih]

/-- Extension of a finite `Fin E` batch sequence to `ℕ → Finset (Fin calN)`. -/
def localBatchAt {calN E : ℕ} (ξ : Fin E → Finset (Fin calN)) (p : ℕ) : Finset (Fin calN) :=
  if hp : p < E then ξ ⟨p, hp⟩ else Finset.univ

/-- Definitional expansion of `localBatchAt`. -/
theorem localBatchAt_def {calN E : ℕ} (ξ : Fin E → Finset (Fin calN)) (p : ℕ) :
    localBatchAt ξ p = if hp : p < E then ξ ⟨p, hp⟩ else Finset.univ := by
  rfl

/-- Evaluation of `localBatchAt` within `p < E`. -/
@[simp]
theorem localBatchAt_of_lt {calN E : ℕ} (ξ : Fin E → Finset (Fin calN)) {p : ℕ}
    (hp : p < E) : localBatchAt ξ p = ξ ⟨p, hp⟩ := by
  simp [localBatchAt, hp]

/-- Evaluation of `localBatchAt` for `¬ p < E`. -/
@[simp]
theorem localBatchAt_of_not_lt {calN E : ℕ} (ξ : Fin E → Finset (Fin calN)) {p : ℕ}
    (hp : ¬ p < E) : localBatchAt ξ p = Finset.univ := by
  simp [localBatchAt, hp]

/-- Jensen consequence of Assumption 3 (`assump3`): bounded stochastic gradient implies
`‖∇F_k^(m)(w)‖ ^ 2 ≤ G ^ 2`. -/
theorem norm_clientGrad_sq_le_of_hasBoundedStochGradAt {M N calN : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H} {m : Fin M} {k : Fin N}
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ calN) {G : ℝ} {w : H}
    (hG : HasBoundedStochGradAt gradSample m k s G w) :
    ‖clientGrad gradSample m k w‖ ^ 2 ≤ G ^ 2 := by
  rw [hasBoundedStochGradAt_iff] at hG
  have havg : (Nat.choose calN s : ℝ)⁻¹ •
      ∑ ξ ∈ (Finset.univ : Finset (Fin calN)).powersetCard s,
        miniBatchGrad gradSample m k ξ w = clientGrad gradSample m k w := by
    have h1 := ProbabilityTheory.miniBatchAvg_powersetCard_eq
      (S := (Finset.univ : Finset (Fin calN))) (b := s) hs1
      (by simpa [Finset.card_univ, Fintype.card_fin] using hsN)
      (fun y ↦ gradSample m k y w)
    have hfun : (fun ξ ↦ miniBatchGrad gradSample m k ξ w) =
        (fun ξ ↦ ProbabilityTheory.miniBatchAvg (fun y ↦ gradSample m k y w) ξ) := by
      ext ξ
      rw [miniBatchGrad_def]
    rw [hfun]
    simpa [Finset.card_univ, Fintype.card_fin, ← miniBatchGrad_def, miniBatchGrad_univ] using h1
  set P := (Finset.univ : Finset (Fin calN)).powersetCard s
  have hPpos : (0 : ℝ) < (#P : ℝ) := by
    have hne : P.Nonempty := Finset.powersetCard_nonempty.mpr
      (by simpa [Finset.card_univ, Fintype.card_fin] using hsN)
    exact Nat.cast_pos.mpr hne.card_pos
  have hPcard : (#P : ℝ) = (Nat.choose calN s : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    ‖clientGrad gradSample m k w‖ ^ 2
      = ‖(#P : ℝ)⁻¹ • ∑ ξ ∈ P, miniBatchGrad gradSample m k ξ w‖ ^ 2 := by
          rw [← havg, hPcard]
    _ = (#P : ℝ)⁻¹ ^ 2 * ‖∑ ξ ∈ P, miniBatchGrad gradSample m k ξ w‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    _ ≤ (#P : ℝ)⁻¹ ^ 2 * ((∑ _ξ ∈ P, (1 : ℝ) ^ 2) *
          ∑ ξ ∈ P, ‖miniBatchGrad gradSample m k ξ w‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htri := norm_sum_le P (fun ξ ↦ miniBatchGrad gradSample m k ξ w)
          have hsq := (sq_le_sq₀ (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 htri
          refine hsq.trans ?_
          simpa using Finset.sum_mul_sq_le_sq_mul_sq P
            (fun _ ↦ (1 : ℝ)) (fun ξ ↦ ‖miniBatchGrad gradSample m k ξ w‖)
    _ = (#P : ℝ)⁻¹ * ∑ ξ ∈ P, ‖miniBatchGrad gradSample m k ξ w‖ ^ 2 := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hne : (#P : ℝ) ≠ 0 := hPpos.ne'
          field_simp
    _ ≤ G ^ 2 := by
          rw [hPcard]
          exact hG.2

/-- Norm bound `‖∇F_k^(m)(w)‖ ≤ G` under Assumption 3. -/
theorem norm_clientGrad_le_of_hasBoundedStochGradAt {M N calN : ℕ}
    {gradSample : Fin M → Fin N → Fin calN → H → H} {m : Fin M} {k : Fin N}
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ calN) {G : ℝ} {w : H}
    (hG : HasBoundedStochGradAt gradSample m k s G w) :
    ‖clientGrad gradSample m k w‖ ≤ G := by
  have hG0 : 0 ≤ G := (hasBoundedStochGradAt_iff.mp hG).1
  exact (sq_le_sq₀ (norm_nonneg _) hG0).1
    (norm_clientGrad_sq_le_of_hasBoundedStochGradAt hs1 hsN hG)

/-- Global gradient bound `‖∇F^(m)(w)‖ ≤ G` under Assumption 3 across clients (`eqn94`). -/
theorem norm_globalGrad_le_of_hasBoundedStochGradAt {M N calN : ℕ} (hN : 1 ≤ N)
    {gradSample : Fin M → Fin N → Fin calN → H → H} {m : Fin M}
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ calN) {G : ℝ} {w : H}
    (hG : ∀ k : Fin N, HasBoundedStochGradAt gradSample m k s G w) :
    ‖globalGrad gradSample m w‖ ≤ G := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [globalGrad_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (N : ℝ)⁻¹ * ‖∑ k : Fin N, clientGrad gradSample m k w‖
      ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖clientGrad gradSample m k w‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, G :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ ↦
              norm_clientGrad_le_of_hasBoundedStochGradAt hs1 hsN (hG k))
            (by positivity)
    _ = G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

end LocalSGD

end Papers.arxiv_2207_04330
