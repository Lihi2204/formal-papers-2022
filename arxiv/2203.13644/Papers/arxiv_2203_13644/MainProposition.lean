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

public import Papers.arxiv_2203_13644.GirardNewton
public import Papers.arxiv_2203_13644.Superclusters
public import Papers.arxiv_2203_13644.TotallyRamifiedExtension

import PaperLib.MeasureTheory.Covering.UltrametricVitali
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Vinogradov Almost-Solution Rigidity Over Nonarchimedean Local Fields

This module formalizes Proposition 1.3 (`\label{prop: main}`) and Corollary 1.4
(`\label{cor: main ref}`) of Hickman–Wright (`arXiv:2203.13644`):

1. **Proposition 1.3 (`main_proposition`)**: if `K` is a nonarchimedean local field with
   `char k_K > n ≥ 2` and `x, y ∈ (𝒪[K])^n` satisfy `|∑ x_i^j - ∑ y_i^j|_K ≤ q_K ^ (-n a)` for
   `1 ≤ j ≤ n`, then there exists a permutation `σ : Equiv.Perm (Fin n)` such that
   `|x_j - y_{σ(j)}|_K ≤ q_K ^ (-a)` for all `1 ≤ j ≤ n`.
2. **Corollary 1.4 (`main_corollary_padic`)**: specialization to `ℤ` modulo prime powers `p ^ (n a)`
   for `p > n ≥ 2`.

## Main declarations

- `Papers.«arxiv-2203.13644».main_proposition`: Proposition 1.3 (`\label{prop: main}`).
- `Papers.«arxiv-2203.13644».main_corollary_padic`: Corollary 1.4 (`\label{cor: main ref}`).

## Source correspondence

- Section 1.1, Proposition 1.3 (`\label{prop: main}`): `main_proposition`.
- Section 3, Step 4 (`\eqref{eq: main prop 4 1}`, `\eqref{eq: main prop 4 2}`): `main_proposition`.
- Section 3, Step 5 (`\eqref{eq: main prop 5 1}`–`\eqref{eq: main prop 5 5}`): `main_proposition`.
- Section 1.3, Corollary 1.4 (`\label{cor: main ref}`): `main_corollary_padic`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped IntermediateField NNRat NNReal

section MainResults

private lemma prod_offDiag_inv_pow_eq_one {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (d : ι → ι → ℝ) (hd_pos : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → 0 < d u u')
    (hd_symm : ∀ u ∈ U, ∀ u' ∈ U, d u u' = d u' u)
    (s t : ι → ℕ) :
    (∏ u ∈ U, ∏ u' ∈ U.erase u,
      d u u' ^ (-((s u' : ℤ) * (t u : ℤ) - (s u : ℤ) * (t u' : ℤ)))) = 1 := by
  have hpair :
      (∏ u ∈ U, ∏ u' ∈ U.erase u,
        d u u' ^ (-((s u' : ℤ) * (t u : ℤ) - (s u : ℤ) * (t u' : ℤ)))) =
      ∏ p ∈ U.offDiag,
        d p.1 p.2 ^ (-((s p.2 : ℤ) * (t p.1 : ℤ) - (s p.1 : ℤ) * (t p.2 : ℤ))) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_erase] at hp
      rw [Finset.mem_offDiag]
      exact ⟨hp.1, hp.2.2, hp.2.1.symm⟩
    · cases p₁; cases p₂; cases h; rfl
    · rw [Finset.mem_offDiag] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩,
        rfl⟩
  rw [hpair]
  have hsq :
      (∏ p ∈ U.offDiag,
          d p.1 p.2 ^ (-((s p.2 : ℤ) * (t p.1 : ℤ) - (s p.1 : ℤ) * (t p.2 : ℤ)))) ^ 2 = 1 := by
    rw [sq]
    have hswap :
        (∏ p ∈ U.offDiag,
          d p.1 p.2 ^ (-((s p.2 : ℤ) * (t p.1 : ℤ) - (s p.1 : ℤ) * (t p.2 : ℤ)))) =
        ∏ p ∈ U.offDiag,
          d p.2 p.1 ^ (-((s p.1 : ℤ) * (t p.2 : ℤ) - (s p.2 : ℤ) * (t p.1 : ℤ))) := by
      refine Finset.prod_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_offDiag] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      · exact Prod.swap_injective h
      · rw [Finset.mem_offDiag] at hp
        exact ⟨p.swap, Finset.mem_offDiag.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩, Prod.swap_swap p⟩
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    rw [hd_symm p.1 hp.1 p.2 hp.2.1,
      ← zpow_add₀ (hd_pos p.2 hp.2.1 p.1 hp.1 hp.2.2.symm).ne']
    have hexp :
        (-((s p.2 : ℤ) * (t p.1 : ℤ) - (s p.1 : ℤ) * (t p.2 : ℤ))) +
          (-((s p.1 : ℤ) * (t p.2 : ℤ) - (s p.2 : ℤ) * (t p.1 : ℤ))) = 0 := by ring
    rw [hexp, zpow_zero]
  have hnonneg : 0 ≤
      ∏ p ∈ U.offDiag,
        d p.1 p.2 ^ (-((s p.2 : ℤ) * (t p.1 : ℤ) - (s p.1 : ℤ) * (t p.2 : ℤ))) := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    exact zpow_nonneg (hd_pos p.1 hp.1 p.2 hp.2.1 hp.2.2).le _
  nlinarith

private lemma localPssRadius_lift_mem_valueGroup {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (htot : IsTotallyRamified K L) {n a d : ℕ} (hd : d = Module.finrank K L)
    (hd_div : ∀ k : ℕ, 1 ≤ k → k ≤ n → k ∣ d) (ξ₀ : Fin n → K) (i : Fin n) :
    ∃ ν : ℤ,
      localPssRadius (fun k ↦ algebraMap K L (ξ₀ k))
        ((Nat.card 𝓀[L] : ℝ) ^ (-((n * a * d : ℕ) : ℤ))) i =
          (Nat.card 𝓀[L] : ℝ) ^ (-ν) := by
  let _ := normalizedNormedField L
  let εL : ℝ := (Nat.card 𝓀[L] : ℝ) ^ (-((n * a * d : ℕ) : ℤ))
  obtain ⟨C, hC, hEq⟩ :=
    exists_mem_pssValidClusters_eq_pssRadius (K := L) (fun k ↦ algebraMap K L (ξ₀ k)) εL i
  have hc_pos : 0 < C.card := card_pos_of_mem_pssValidClusters hC
  have hc_le_n : C.card ≤ n :=
    (Finset.card_le_card (Finset.subset_univ C)).trans_eq (Fintype.card_fin n)
  obtain ⟨q_fac, hq_fac⟩ := hd_div C.card hc_pos hc_le_n
  have hqL_pos : (0 : ℝ) < Nat.card 𝓀[L] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L]).trans_le' (by omega)
  have hqK_eq : Nat.card 𝓀[L] = Nat.card 𝓀[K] := by
    rw [natCard_residueField K L, htot.inertiaDegree_eq_one, pow_one]
  have hterm : ∀ i' ∈ Finset.univ \ C, ∃ μ₀ : ℤ,
      (normalizedAbsoluteValue K (ξ₀ i - ξ₀ i') : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-μ₀) := by
    intro i' hi'
    rw [Finset.mem_sdiff] at hi'
    have hneL : algebraMap K L (ξ₀ i) - algebraMap K L (ξ₀ i') ≠ 0 :=
      sub_ne_zero.mpr ((mem_pssValidClusters.mp hC).2 i' hi'.2).symm
    have hneK : ξ₀ i - ξ₀ i' ≠ 0 := fun h ↦ hneL (by rw [← map_sub, h, map_zero])
    exact exists_normalizedAbsoluteValue_eq_zpow (K := K) hneK
  choose μ₀ hμ₀ using hterm
  let M₀ : ℤ := ∑ i' ∈ (Finset.univ \ C).attach, μ₀ i'.1 i'.2
  have hprod_eq :
      (∏ i' ∈ Finset.univ \ C,
          (normalizedAbsoluteValue L (algebraMap K L (ξ₀ i) - algebraMap K L (ξ₀ i')) : ℝ)) =
        (Nat.card 𝓀[L] : ℝ) ^ (-((d : ℤ) * M₀)) := by
    have hprod_att :
        (∏ i' ∈ Finset.univ \ C,
            (normalizedAbsoluteValue L (algebraMap K L (ξ₀ i) - algebraMap K L (ξ₀ i')) : ℝ)) =
          ∏ p ∈ (Finset.univ \ C).attach, (Nat.card 𝓀[L] : ℝ) ^ (-((d : ℤ) * μ₀ p.1 p.2)) := by
      rw [← Finset.prod_attach (Finset.univ \ C)
        (fun i' ↦ (normalizedAbsoluteValue L
          (algebraMap K L (ξ₀ i) - algebraMap K L (ξ₀ i')) : ℝ))]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← map_sub, normalizedAbsoluteValue_algebraMap_of_isTotallyRamified htot, ← hd]
      push_cast
      rw [hμ₀ p.1 p.2, hqK_eq, ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    rw [hprod_att, Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.mpr hqL_pos.ne') _]
    congr 1
    simp only [M₀, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpow_z :
      (Nat.card 𝓀[L] : ℝ) ^ (-((n * a * d : ℕ) : ℤ) - (-((d : ℤ) * M₀))) =
        ((Nat.card 𝓀[L] : ℝ) ^ (-(((n * a : ℤ) - M₀) * (q_fac : ℤ)))) ^ C.card := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    have hd_z : (d : ℤ) = (C.card : ℤ) * (q_fac : ℤ) := by exact_mod_cast hq_fac
    push_cast
    rw [hd_z]
    ring
  refine ⟨((n * a : ℤ) - M₀) * (q_fac : ℤ), ?_⟩
  rw [localPssRadius_def, hEq]
  simp only [normalizedNormedField_norm_def]
  rw [hprod_eq, show εL = (Nat.card 𝓀[L] : ℝ) ^ (-((n * a * d : ℕ) : ℤ)) from rfl,
    ← zpow_sub₀ hqL_pos.ne', hpow_z, Real.pow_rpow_inv_natCast (by positivity) hc_pos.ne']


/-- **Proposition 1.3 (`\label{prop: main}`)**: let `(K, |·|_K)` be a nonarchimedean local field
with `residueChar K > n ≥ 2`, and let `a : ℕ`. If `x, y : Fin n → K` have coordinates in `𝒪[K]`
and satisfy
`|x_1^j + ⋯ + x_n^j - y_1^j - ⋯ - y_n^j|_K ≤ q_K ^ (-n * a)` for all `1 ≤ j ≤ n`,
then there exists a permutation `σ : Equiv.Perm (Fin n)` such that
`|x_j - y_{σ(j)}|_K ≤ q_K ^ (-a)` for all `1 ≤ j ≤ n`. -/
theorem main_proposition {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {n : ℕ} (hn2 : 2 ≤ n) (hn_char : n < residueChar K)
    (a : ℕ) {x y : Fin n → K} (hx : ∀ i : Fin n, x i ∈ 𝒪[K]) (hy : ∀ i : Fin n, y i ∈ 𝒪[K])
    (hpsum : ∀ j : Fin n,
      (normalizedAbsoluteValue K
        ((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))) : ℝ) ≤
          (Nat.card 𝓀[K] : ℝ) ^ (-(n * a : ℤ))) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ j : Fin n,
        (normalizedAbsoluteValue K (x j - y (σ j)) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(a : ℤ)) := by
  classical
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_isUltrametricDist K
  have hn1 : 1 ≤ n := by omega
  have hq_gt : (1 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := by linarith
  let δ : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-(a : ℤ))
  have hδ_pos : 0 < δ := zpow_pos hq_pos _
  let ε : ℝ := (Nat.card 𝓀[K] : ℝ) ^ (-(n * a : ℤ))
  have hε_pos : 0 < ε := zpow_pos hq_pos _
  have hε_le_one : ε ≤ 1 := by
    dsimp [ε]
    exact zpow_le_one_of_nonpos₀ hq_gt.le (neg_nonpos.mpr (by positivity))
  have hε_rpow : ε ^ ((n : ℝ)⁻¹) = δ := by
    dsimp [ε, δ]
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le]
    congr 1
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  -- Step 1 & Step 2 over `K`: sublevel sets at level `ε` coincide, hence coarse `δ`-covering holds.
  have hsub_K := splitMonicPoly_integerSublevel_eq_of_psum hn_char hx hy hε_pos.le hpsum
  have hdec_x := splitMonicPoly_integerSublevel_eq_iUnion hn1 hx hε_pos.le hε_le_one
  have hdec_y := splitMonicPoly_integerSublevel_eq_iUnion hn1 hy hε_pos.le hε_le_one
  have hxy_cov : ∀ i : Fin n, ∃ j : Fin n, ‖x i - y j‖ ≤ δ := by
    intro i
    have hxi_mem : x i ∈ {z : K | z ∈ 𝒪[K] ∧
        (normalizedAbsoluteValue K ((splitMonicPoly x).eval z) : ℝ) ≤ ε} := by
      refine ⟨hx i, ?_⟩
      rw [eval_splitMonicPoly, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero,
        NNRat.cast_zero]
      exact hε_pos.le
    rw [hsub_K, hdec_y, Set.mem_iUnion] at hxi_mem
    obtain ⟨j, hj⟩ := hxi_mem
    refine ⟨j, ?_⟩
    rw [normalizedNormedField_norm_def]
    exact hj.trans ((localPssRadius_le_rpow_inv y ε j).trans_eq hε_rpow)
  have hyx_cov : ∀ j : Fin n, ∃ i : Fin n, ‖x i - y j‖ ≤ δ := by
    intro j
    have hyj_mem : y j ∈ {z : K | z ∈ 𝒪[K] ∧
        (normalizedAbsoluteValue K ((splitMonicPoly y).eval z) : ℝ) ≤ ε} := by
      refine ⟨hy j, ?_⟩
      rw [eval_splitMonicPoly, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), map_zero,
        NNRat.cast_zero]
      exact hε_pos.le
    rw [← hsub_K, hdec_x, Set.mem_iUnion] at hyj_mem
    obtain ⟨i, hi⟩ := hyj_mem
    refine ⟨i, ?_⟩
    rw [norm_sub_rev, normalizedNormedField_norm_def]
    exact hi.trans ((localPssRadius_le_rpow_inv x ε i).trans_eq hε_rpow)
  -- Step 3: construct the supercluster partition and reduce to `|U_m| = |V_m|` for all `m`.
  let _ : Fintype (Supercluster x y hδ_pos.le) :=
    Quotient.fintype (superclusterSetoid x y hδ_pos.le)
  by_cases hcard_all : ∀ m : Supercluster x y hδ_pos.le,
      (superclusterU x y hδ_pos.le m).card = (superclusterV x y hδ_pos.le m).card
  · obtain ⟨σ, hσ⟩ := exists_perm_of_supercluster_card_eq hcard_all
    refine ⟨σ, fun j ↦ ?_⟩
    simpa [normalizedNormedField_norm_def, δ] using hσ j
  -- Step 4 & Step 5: suppose some supercluster has `|U_m| ≠ |V_m|`, and derive a contradiction
  -- in a totally ramified extension `K_∘ / K` of degree `d = n!`.
  exfalso
  have hsum_U : ∑ m : Supercluster x y hδ_pos.le, (superclusterU x y hδ_pos.le m).card = n := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion (superclusterU x y hδ_pos.le) := by
      ext i; simp
    have hdisj : ((Finset.univ : Finset (Supercluster x y hδ_pos.le)) : Set _).PairwiseDisjoint
        (superclusterU x y hδ_pos.le) := by
      intro m₁ _ m₂ _ hne
      change Disjoint (superclusterU x y hδ_pos.le m₁) (superclusterU x y hδ_pos.le m₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((mem_superclusterU.mp hi₁).symm.trans (mem_superclusterU.mp hi₂))
    calc
      ∑ m : Supercluster x y hδ_pos.le, (superclusterU x y hδ_pos.le m).card
        = (Finset.univ.biUnion (superclusterU x y hδ_pos.le)).card :=
          (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [← hpart]
      _ = n := Fintype.card_fin n
  have hsum_V : ∑ m : Supercluster x y hδ_pos.le, (superclusterV x y hδ_pos.le m).card = n := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion (superclusterV x y hδ_pos.le) := by
      ext j; simp
    have hdisj : ((Finset.univ : Finset (Supercluster x y hδ_pos.le)) : Set _).PairwiseDisjoint
        (superclusterV x y hδ_pos.le) := by
      intro m₁ _ m₂ _ hne
      change Disjoint (superclusterV x y hδ_pos.le m₁) (superclusterV x y hδ_pos.le m₂)
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((mem_superclusterV.mp hj₁).symm.trans (mem_superclusterV.mp hj₂))
    calc
      ∑ m : Supercluster x y hδ_pos.le, (superclusterV x y hδ_pos.le m).card
        = (Finset.univ.biUnion (superclusterV x y hδ_pos.le)).card :=
          (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [← hpart]
      _ = n := Fintype.card_fin n
  have hex_lt : ∃ m : Supercluster x y hδ_pos.le,
      (superclusterU x y hδ_pos.le m).card < (superclusterV x y hδ_pos.le m).card := by
    by_contra hno
    push Not at hno
    apply hcard_all
    intro m
    refine le_antisymm ?_ (hno m)
    by_contra hgt
    push Not at hgt
    have hlt_sum :
        ∑ m' : Supercluster x y hδ_pos.le, (superclusterV x y hδ_pos.le m').card <
          ∑ m' : Supercluster x y hδ_pos.le, (superclusterU x y hδ_pos.le m').card :=
      Finset.sum_lt_sum (fun m' _ ↦ hno m') ⟨m, Finset.mem_univ m, hgt⟩
    omega
  let active : Finset (Supercluster x y hδ_pos.le) :=
    Finset.univ.filter fun m ↦ 0 < (superclusterU x y hδ_pos.le m).card
  have hactive_V : ∀ m ∈ active, 0 < (superclusterV x y hδ_pos.le m).card := by
    intro m hm
    rw [Finset.mem_filter] at hm
    exact Finset.card_pos.mpr
      ((superclusterU_nonempty_iff_superclusterV_nonempty hxy_cov hyx_cov m).mp
        (Finset.card_pos.mp hm.2))
  have hactive_U_of_V : ∀ m : Supercluster x y hδ_pos.le,
      0 < (superclusterV x y hδ_pos.le m).card → m ∈ active := by
    intro m hm
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ m, Finset.card_pos.mpr
      ((superclusterU_nonempty_iff_superclusterV_nonempty hxy_cov hyx_cov m).mpr
        (Finset.card_pos.mp hm))⟩
  obtain ⟨m₀, hm₀_lt⟩ := hex_lt
  have hm₀_act : m₀ ∈ active := hactive_U_of_V m₀ (by omega)
  have hact_ne : active.Nonempty := ⟨m₀, hm₀_act⟩
  let ratio : Supercluster x y hδ_pos.le → ℚ := fun m ↦
    ((superclusterV x y hδ_pos.le m).card : ℚ) / ((superclusterU x y hδ_pos.le m).card : ℚ)
  obtain ⟨m₁, hm₁_act, hm₁_max⟩ := Finset.exists_max_image active ratio hact_ne
  let α : Supercluster x y hδ_pos.le → ℕ := fun m ↦ (superclusterU x y hδ_pos.le m).card
  let β : Supercluster x y hδ_pos.le → ℕ := fun m ↦ (superclusterV x y hδ_pos.le m).card
  have hα₁_pos : 0 < α m₁ := (Finset.mem_filter.mp hm₁_act).2
  have hratio_ge : ∀ m ∈ active, β m * α m₁ ≤ β m₁ * α m := by
    intro m hm
    have hαm_pos : (0 : ℚ) < α m := Nat.cast_pos.mpr (Finset.mem_filter.mp hm).2
    have hα₁_q : (0 : ℚ) < α m₁ := Nat.cast_pos.mpr hα₁_pos
    have hle := hm₁_max m hm
    dsimp [ratio, α, β] at hle
    rw [div_le_div_iff₀ hαm_pos hα₁_q] at hle
    exact_mod_cast hle
  have hlt₁ : α m₁ < β m₁ := by
    have h := hratio_ge m₀ hm₀_act
    nlinarith
  have hex_strict : ∃ m₂ ∈ active, β m₂ * α m₁ < β m₁ * α m₂ := by
    by_contra hno
    push Not at hno
    have heq_all : ∀ m ∈ active, β m * α m₁ = β m₁ * α m :=
      fun m hm ↦ le_antisymm (hratio_ge m hm) (hno m hm)
    have hsum_α_act : ∑ m ∈ active, α m = n := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_U
      rw [Finset.mem_filter, not_and, not_lt] at hm_not
      exact Nat.le_zero.mp (hm_not (Finset.mem_univ m))
    have hsum_β_act : ∑ m ∈ active, β m = n := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_V
      by_contra hβ0
      exact hm_not (hactive_U_of_V m (Nat.pos_of_ne_zero hβ0))
    have htot_eq : n * α m₁ = β m₁ * n := by
      calc
        n * α m₁ = (∑ m ∈ active, β m) * α m₁ := by rw [hsum_β_act]
        _ = ∑ m ∈ active, β m * α m₁ := Finset.sum_mul _ _ _
        _ = ∑ m ∈ active, β m₁ * α m := Finset.sum_congr rfl heq_all
        _ = β m₁ * ∑ m ∈ active, α m := (Finset.mul_sum _ _ _).symm
        _ = β m₁ * n := by rw [hsum_α_act]
    nlinarith
  -- Construct the totally ramified extension `K_∘ / K` of degree `d = n!`.
  let d : ℕ := n.factorial
  have hd_pos : 1 ≤ d := Nat.factorial_pos n
  obtain ⟨L, hL_fin, hL_rank, hL_local, hL_ext⟩ :=
    exists_totallyRamified_intermediateField K hd_pos
  let _ : ValuativeRel L := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ : TopologicalSpace L := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have : IsNonarchimedeanLocalField L := hL_local
  have : ValuativeExtension K L := hL_ext.1
  have htot : IsTotallyRamified K L := hL_ext.2
  let _ := normalizedNormedField L
  have _ := normalizedNormedField_isUltrametricDist L
  have hqL_eq : Nat.card 𝓀[L] = Nat.card 𝓀[K] := by
    rw [natCard_residueField K L, htot.inertiaDegree_eq_one, pow_one]
  have hcharL : residueChar L = residueChar K := by
    have h1 := natCard_residueField_eq_pow_absoluteInertiaDegree L
    have h2 := natCard_residueField_eq_pow_absoluteInertiaDegree K
    rw [hqL_eq] at h1
    have hdvd : (residueChar L) ∣ (residueChar K) ^ absoluteInertiaDegree K := by
      rw [← h2, h1]
      exact dvd_pow_self _ (absoluteInertiaDegree_pos L).ne'
    exact ((prime_residueChar K).eq_one_or_self_of_dvd _
      ((prime_residueChar L).dvd_of_dvd_pow hdvd)).resolve_left
      (prime_residueChar L).ne_one
  let ι : K →+* L := algebraMap K L
  let x' : Fin n → L := fun i ↦ ι (x i)
  let y' : Fin n → L := fun j ↦ ι (y j)
  have hx' : ∀ i : Fin n, x' i ∈ 𝒪[L] := fun i ↦ by
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
    dsimp only [x', ι]
    rw [normalizedAbsoluteValue_algebraMap_of_isTotallyRamified htot (x i)]
    exact pow_le_one₀ zero_le
      ((mem_integer_iff_normalizedAbsoluteValue_le_one (x i)).mp (hx i))
  have hy' : ∀ j : Fin n, y' j ∈ 𝒪[L] := fun j ↦ by
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
    dsimp only [y', ι]
    rw [normalizedAbsoluteValue_algebraMap_of_isTotallyRamified htot (y j)]
    exact pow_le_one₀ zero_le
      ((mem_integer_iff_normalizedAbsoluteValue_le_one (y j)).mp (hy j))
  have hnorm_lift : ∀ u v : K, ‖ι u - ι v‖ = ‖u - v‖ ^ d := fun u v ↦ by
    rw [← map_sub, normalizedNormedField_norm_def, normalizedNormedField_norm_def,
      normalizedAbsoluteValue_algebraMap_of_isTotallyRamified htot, hL_rank]
    push_cast
    rfl
  let εL : ℝ := (Nat.card 𝓀[L] : ℝ) ^ (-((n * a * d : ℕ) : ℤ))
  have hεL_eq : εL = ε ^ d := by
    dsimp [εL, ε]
    rw [hqL_eq, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hεL_pos : 0 < εL := hεL_eq ▸ pow_pos hε_pos d
  have hεL_le_one : εL ≤ 1 := hεL_eq ▸ pow_le_one₀ hε_pos.le hε_le_one
  have hpsumL : ∀ j : Fin n,
      (normalizedAbsoluteValue L
        ((∑ i : Fin n, x' i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y' i ^ ((j : ℕ) + 1))) : ℝ) ≤ εL := by
    intro j
    have hmap :
        (∑ i : Fin n, x' i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y' i ^ ((j : ℕ) + 1)) =
          ι ((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1))) := by
      simp [x', y', map_sum, map_pow, map_sub]
    rw [hmap]
    dsimp only [ι]
    rw [normalizedAbsoluteValue_algebraMap_of_isTotallyRamified htot, hL_rank, hεL_eq]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (hpsum j) d
  -- Sublevel sets in `L` coincide at level `εL`.
  have hsub_L := splitMonicPoly_integerSublevel_eq_of_psum (hcharL.symm ▸ hn_char) hx' hy'
    hεL_pos.le hpsumL
  have hdec_xL := splitMonicPoly_integerSublevel_eq_iUnion hn1 hx' hεL_pos.le hεL_le_one
  have hdec_yL := splitMonicPoly_integerSublevel_eq_iUnion hn1 hy' hεL_pos.le hεL_le_one
  let rX : Fin n → ℝ := fun i ↦ localPssRadius x' εL i
  let rY : Fin n → ℝ := fun j ↦ localPssRadius y' εL j
  have hrX_pos : ∀ i : Fin n, 0 < rX i := fun i ↦ localPssRadius_pos x' hεL_pos i
  have hrY_pos : ∀ j : Fin n, 0 < rY j := fun j ↦ localPssRadius_pos y' hεL_pos j
  have hεL_rpow : εL ^ ((n : ℝ)⁻¹) = δ ^ d := by
    rw [hεL_eq, ← hε_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le, mul_comm (d : ℝ),
      Real.rpow_mul hε_pos.le, Real.rpow_natCast]
  have hrX_le_δ : ∀ i : Fin n, rX i ≤ δ ^ d := fun i ↦
    (localPssRadius_le_rpow_inv x' εL i).trans_eq hεL_rpow
  have hrY_le_δ : ∀ j : Fin n, rY j ≤ δ ^ d := fun j ↦
    (localPssRadius_le_rpow_inv y' εL j).trans_eq hεL_rpow
  have hunion_all :
      (⋃ i : Fin n, Metric.closedBall (x' i) (rX i)) =
        ⋃ j : Fin n, Metric.closedBall (y' j) (rY j) := by
    have h1 : (⋃ i : Fin n, {z : L | (normalizedAbsoluteValue L (z - x' i) : ℝ) ≤ rX i}) =
        ⋃ j : Fin n, {z : L | (normalizedAbsoluteValue L (z - y' j) : ℝ) ≤ rY j} := by
      rw [← hdec_xL, hsub_L, hdec_yL]
    simpa [Metric.closedBall, dist_eq_norm, normalizedNormedField_norm_def] using h1
  -- Restrict the ball union equality to supercluster `m₁`: `(U_{m₁}, V_{m₁})`.
  let U₁ : Finset (Fin n) := superclusterU x y hδ_pos.le m₁
  let V₁ : Finset (Fin n) := superclusterV x y hδ_pos.le m₁
  have hdisj_other : ∀ (i j : Fin n),
      Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inl i) ≠
        Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inr j) →
      Disjoint (Metric.closedBall (x' i) (rX i)) (Metric.closedBall (y' j) (rY j)) := by
    intro i j hne
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_closedBall, dist_eq_norm] at hzi hzj
    have hgt : δ < ‖x i - y j‖ := lt_norm_sub_of_ne_supercluster hne
    have hgtL : δ ^ d < ‖x' i - y' j‖ := by
      dsimp only [x', y']
      rw [hnorm_lift]
      exact pow_lt_pow_left₀ hgt hδ_pos.le (by omega : d ≠ 0)
    have htri : ‖x' i - y' j‖ ≤ max ‖x' i - z‖ ‖z - y' j‖ := by
      simpa [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max (x' i - z) (z - y' j)
    rw [norm_sub_rev] at hzi
    exact not_lt_of_ge (htri.trans (max_le (hzi.trans (hrX_le_δ i)) (hzj.trans (hrY_le_δ j)))) hgtL
  have hunion_m₁ :
      (⋃ i ∈ U₁, Metric.closedBall (x' i) (rX i)) =
        ⋃ j ∈ V₁, Metric.closedBall (y' j) (rY j) := by
    apply le_antisymm
    · intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨i, hi, hzi⟩ := hz
      have hz_all : z ∈ ⋃ j : Fin n, Metric.closedBall (y' j) (rY j) :=
        hunion_all ▸ Set.mem_iUnion.mpr ⟨i, hzi⟩
      obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hz_all
      refine Set.mem_iUnion₂.mpr ⟨j, mem_superclusterV.mpr ?_, hzj⟩
      by_contra hne
      exact Set.disjoint_left.mp
        (hdisj_other i j ((mem_superclusterU.mp hi).symm ▸ Ne.symm hne)) hzi hzj
    · intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨j, hj, hzj⟩ := hz
      have hz_all : z ∈ ⋃ i : Fin n, Metric.closedBall (x' i) (rX i) :=
        hunion_all.symm ▸ Set.mem_iUnion.mpr ⟨j, hzj⟩
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz_all
      refine Set.mem_iUnion₂.mpr ⟨i, mem_superclusterU.mpr ?_, hzi⟩
      by_contra hne
      exact Set.disjoint_left.mp
        (hdisj_other i j ((mem_superclusterV.mp hj).symm ▸ hne)) hzi hzj
  -- Apply ultrametric Vitali covering to `U₁` and `V₁`.
  obtain ⟨U, hU_sub, hU_disj, hU_union⟩ :=
    IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_closedBall_eq U₁ x' rX
  obtain ⟨V, hV_sub, hV_disj, hV_union⟩ :=
    IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_closedBall_eq V₁ y' rY
  have hUV_union :
      (⋃ u ∈ U, Metric.closedBall (x' u) (rX u)) =
        ⋃ v ∈ V, Metric.closedBall (y' v) (rY v) := by
    rw [hU_union, hunion_m₁, ← hV_union]
  -- Residue-field cardinality bound `n < Nat.card 𝓀[L]` gives a bijection between `U` and `V`
  -- with identical balls `Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' v) (rY v)`.
  have hn_lt_qL : n < Nat.card 𝓀[L] := by
    have h1 := natCard_residueField_eq_pow_absoluteInertiaDegree L
    have hp_le : residueChar L ≤ (residueChar L) ^ absoluteInertiaDegree L :=
      Nat.le_self_pow (absoluteInertiaDegree_pos L).ne' _
    omega
  have hU_card_lt : U.card < Nat.card 𝓀[L] := by
    have hcard_le : U.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (hU_sub.trans (Finset.subset_univ _))
    exact hcard_le.trans_lt hn_lt_qL
  have hV_card_lt : V.card < Nat.card 𝓀[L] := by
    have hcard_le : V.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (hV_sub.trans (Finset.subset_univ _))
    exact hcard_le.trans_lt hn_lt_qL
  have hmatch_ball : ∀ u ∈ U, ∃! v ∈ V,
      Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' v) (rY v) := by
    intro u hu
    have hu_mem : x' u ∈ ⋃ v ∈ V, Metric.closedBall (y' v) (rY v) :=
      hUV_union ▸ Set.mem_iUnion₂.mpr ⟨u, hu, Metric.mem_closedBall_self (hrX_pos u).le⟩
    simp only [Set.mem_iUnion, exists_prop] at hu_mem
    obtain ⟨v₀, hv₀, huv₀⟩ := hu_mem
    have hball_eq : Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' v₀) (rY v₀) := by
      by_cases hball : Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' v₀) (rY v₀)
      · exact hball
      rcases lt_trichotomy (rX u) (rY v₀) with hlt | heq | hgt
      · exfalso
        have hsub_u : Metric.closedBall (x' u) (rX u) ⊆ Metric.closedBall (y' v₀) (rY v₀) :=
          closedBall_subset_of_nonempty_inter_of_le hlt.le
            ⟨x' u, Metric.mem_closedBall_self (hrX_pos u).le, huv₀⟩
        have hcov_v₀ : Metric.closedBall (y' v₀) (rY v₀) ⊆
            ⋃ u' ∈ U.filter (fun u' ↦ (Metric.closedBall (x' u') (rX u') ∩
              Metric.closedBall (y' v₀) (rY v₀)).Nonempty),
              Metric.closedBall (x' u') (rX u') := by
          intro z hz
          have hzU : z ∈ ⋃ u' ∈ U, Metric.closedBall (x' u') (rX u') :=
            hUV_union.symm ▸ Set.mem_iUnion₂.mpr ⟨v₀, hv₀, hz⟩
          simp only [Set.mem_iUnion, exists_prop] at hzU ⊢
          obtain ⟨u', hu', hzu'⟩ := hzU
          exact ⟨u', Finset.mem_filter.mpr ⟨hu', ⟨z, hzu', hz⟩⟩, hzu'⟩
        refine not_closedBall_subset_biUnion_ssubset
          (U.filter fun u' ↦ (Metric.closedBall (x' u') (rX u') ∩
            Metric.closedBall (y' v₀) (rY v₀)).Nonempty)
          ((Finset.card_filter_le _ _).trans_lt hU_card_lt) (hrY_pos v₀) x' rX
          (fun u' hu' ↦ ?_) hcov_v₀
        rw [Finset.mem_filter] at hu'
        rcases eq_or_ne u' u with rfl | hne_u
        · exact ⟨hsub_u, fun hback ↦ hball (Set.Subset.antisymm hsub_u hback)⟩
        · have hne_swap : (Metric.closedBall (y' v₀) (rY v₀) ∩
              Metric.closedBall (x' u') (rX u')).Nonempty :=
            ⟨hu'.2.choose, hu'.2.choose_spec.2, hu'.2.choose_spec.1⟩
          have hr_lt : rX u' < rY v₀ := by
            by_contra hge
            push Not at hge
            have hsub_v₀ :
                Metric.closedBall (y' v₀) (rY v₀) ⊆ Metric.closedBall (x' u') (rX u') :=
              closedBall_subset_of_nonempty_inter_of_le hge hne_swap
            exact Set.disjoint_left.mp (hU_disj hu'.1 hu hne_u)
              (hsub_v₀ (hsub_u (Metric.mem_closedBall_self (hrX_pos u).le)))
              (Metric.mem_closedBall_self (hrX_pos u).le)
          refine ⟨closedBall_subset_of_nonempty_inter_of_le hr_lt.le hu'.2, fun hback ↦ ?_⟩
          exact Set.disjoint_left.mp (hU_disj hu'.1 hu hne_u)
            (hback (hsub_u (Metric.mem_closedBall_self (hrX_pos u).le)))
            (Metric.mem_closedBall_self (hrX_pos u).le)
      · exact Set.Subset.antisymm
          (closedBall_subset_of_nonempty_inter_of_le heq.le
            ⟨x' u, Metric.mem_closedBall_self (hrX_pos u).le, huv₀⟩)
          (closedBall_subset_of_nonempty_inter_of_le heq.ge
            ⟨x' u, huv₀, Metric.mem_closedBall_self (hrX_pos u).le⟩)
      · exfalso
        have hsub_v : Metric.closedBall (y' v₀) (rY v₀) ⊆ Metric.closedBall (x' u) (rX u) :=
          closedBall_subset_of_nonempty_inter_of_le hgt.le
            ⟨x' u, huv₀, Metric.mem_closedBall_self (hrX_pos u).le⟩
        have hcov_u : Metric.closedBall (x' u) (rX u) ⊆
            ⋃ v' ∈ V.filter (fun v' ↦ (Metric.closedBall (y' v') (rY v') ∩
              Metric.closedBall (x' u) (rX u)).Nonempty),
              Metric.closedBall (y' v') (rY v') := by
          intro z hz
          have hzV : z ∈ ⋃ v' ∈ V, Metric.closedBall (y' v') (rY v') :=
            hUV_union ▸ Set.mem_iUnion₂.mpr ⟨u, hu, hz⟩
          simp only [Set.mem_iUnion, exists_prop] at hzV ⊢
          obtain ⟨v', hv', hzv'⟩ := hzV
          exact ⟨v', Finset.mem_filter.mpr ⟨hv', ⟨z, hzv', hz⟩⟩, hzv'⟩
        refine not_closedBall_subset_biUnion_ssubset
          (V.filter fun v' ↦ (Metric.closedBall (y' v') (rY v') ∩
            Metric.closedBall (x' u) (rX u)).Nonempty)
          ((Finset.card_filter_le _ _).trans_lt hV_card_lt) (hrX_pos u) y' rY
          (fun v' hv' ↦ ?_) hcov_u
        rw [Finset.mem_filter] at hv'
        rcases eq_or_ne v' v₀ with rfl | hne_v
        · exact ⟨hsub_v, fun hback ↦ hball (Set.Subset.antisymm hback hsub_v)⟩
        · have hne_swap : (Metric.closedBall (x' u) (rX u) ∩
              Metric.closedBall (y' v') (rY v')).Nonempty :=
            ⟨hv'.2.choose, hv'.2.choose_spec.2, hv'.2.choose_spec.1⟩
          have hr_lt : rY v' < rX u := by
            by_contra hge
            push Not at hge
            have hsub_u :
                Metric.closedBall (x' u) (rX u) ⊆ Metric.closedBall (y' v') (rY v') :=
              closedBall_subset_of_nonempty_inter_of_le hge hne_swap
            exact Set.disjoint_left.mp (hV_disj hv'.1 hv₀ hne_v)
              (hsub_u (hsub_v (Metric.mem_closedBall_self (hrY_pos v₀).le)))
              (Metric.mem_closedBall_self (hrY_pos v₀).le)
          refine ⟨closedBall_subset_of_nonempty_inter_of_le hr_lt.le hv'.2, fun hback ↦ ?_⟩
          exact Set.disjoint_left.mp (hV_disj hv'.1 hv₀ hne_v)
            (hback (hsub_v (Metric.mem_closedBall_self (hrY_pos v₀).le)))
            (Metric.mem_closedBall_self (hrY_pos v₀).le)
    refine ⟨v₀, ⟨hv₀, hball_eq⟩, fun v ⟨hv, hball_v⟩ ↦ ?_⟩
    by_contra hne_v
    have hmem_v : x' u ∈ Metric.closedBall (y' v) (rY v) :=
      hball_v ▸ Metric.mem_closedBall_self (hrX_pos u).le
    exact Set.disjoint_left.mp (hV_disj hv hv₀ hne_v) hmem_v huv₀
  choose φ hφ_spec hφ_uniq using hmatch_ball
  -- Radii `rX u` and `rY (φ u h)` lie in `{q_L ^ (-ν) : ν ∈ ℤ}` since `[L : K] = n!`,
  -- so `Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' (φ u h)) (rY (φ u h))`
  -- implies `rX u = rY (φ u h)`.
  have hr_match : ∀ (u : Fin n) (hu : u ∈ U), rX u = rY (φ u hu) := fun u hu ↦
    eq_of_closedBall_eq_of_mem_valueGroup
      (localPssRadius_lift_mem_valueGroup htot hL_rank.symm
        (fun _ hk1 hkn ↦ Nat.dvd_factorial hk1 hkn) x u)
      (localPssRadius_lift_mem_valueGroup htot hL_rank.symm
        (fun _ hk1 hkn ↦ Nat.dvd_factorial hk1 hkn) y (φ u hu))
      (hφ_spec u hu).2
  -- Step 5: self-referential radii and product over `u ∈ U` giving `εL ^ (β₁ - α₁)` contradiction.
  let CX : Fin n → Finset (Fin n) := fun u ↦ localPssCluster x' εL u
  let CY : Fin n → Finset (Fin n) := fun v ↦ localPssCluster y' εL v
  have hCX_part : U₁ = U.biUnion CX := by
    ext i
    simp only [Finset.mem_biUnion, CX, mem_localPssCluster, ← normalizedNormedField_norm_def]
    refine ⟨fun hi ↦ ?_, fun ⟨u, hu, hiu⟩ ↦ ?_⟩
    · have hi_mem : x' i ∈ ⋃ u ∈ U, Metric.closedBall (x' u) (rX u) :=
        hU_union.symm ▸ Set.mem_iUnion₂.mpr ⟨i, hi, Metric.mem_closedBall_self (hrX_pos i).le⟩
      simp only [Set.mem_iUnion, exists_prop] at hi_mem
      obtain ⟨u, hu, hiu⟩ := hi_mem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hiu
      exact ⟨u, hu, hiu⟩
    · have hle_δ : ‖x u - x i‖ ≤ δ := by
        have h1 : ‖x' u - x' i‖ ≤ δ ^ d := hiu.trans (hrX_le_δ u)
        dsimp only [x'] at h1
        rw [hnorm_lift] at h1
        exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hδ_pos.le h1
      exact mem_superclusterU.mpr
        ((Quotient.sound (show superclusterRel x y δ (Sum.inl i) (Sum.inl u) from by
          simpa [superclusterRel_def, norm_sub_rev] using hle_δ)).trans
          (mem_superclusterU.mp (hU_sub hu)))
  have hCX_disj : (U : Set (Fin n)).PairwiseDisjoint CX := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (CX u₁) (CX u₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hball1 : x' i ∈ Metric.closedBall (x' u₁) (rX u₁) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, normalizedNormedField_norm_def]
      exact mem_localPssCluster.mp hi₁
    have hball2 : x' i ∈ Metric.closedBall (x' u₂) (rX u₂) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, normalizedNormedField_norm_def]
      exact mem_localPssCluster.mp hi₂
    exact Set.disjoint_left.mp (hU_disj hu₁ hu₂ hne) hball1 hball2
  have hsum_s : ∑ u ∈ U, (CX u).card = α m₁ := by
    calc
      ∑ u ∈ U, (CX u).card = (U.biUnion CX).card := (Finset.card_biUnion hCX_disj).symm
      _ = U₁.card := by rw [← hCX_part]
      _ = α m₁ := rfl
  -- Similarly `CY (φ u hu)` (`u ∈ U`) partitions `V₁`.
  have hφ_surj : ∀ v ∈ V, ∃ (u : Fin n) (hu : u ∈ U), φ u hu = v := by
    intro v hv
    have hv_mem : y' v ∈ ⋃ u ∈ U, Metric.closedBall (x' u) (rX u) :=
      hUV_union.symm ▸ Set.mem_iUnion₂.mpr ⟨v, hv, Metric.mem_closedBall_self (hrY_pos v).le⟩
    simp only [Set.mem_iUnion, exists_prop] at hv_mem
    obtain ⟨u, hu, hvu⟩ := hv_mem
    have hball_eq : Metric.closedBall (x' u) (rX u) = Metric.closedBall (y' v) (rY v) := by
      have h1 := (hφ_spec u hu).2
      have hdisj_or_eq : Disjoint (Metric.closedBall (y' (φ u hu)) (rY (φ u hu)))
          (Metric.closedBall (y' v) (rY v)) ∨ φ u hu = v := by
        by_cases h : φ u hu = v
        · exact Or.inr h
        · exact Or.inl (hV_disj (hφ_spec u hu).1 hv h)
      rcases hdisj_or_eq with hdisj | heq
      · exfalso
        have hmem1 : y' v ∈ Metric.closedBall (y' (φ u hu)) (rY (φ u hu)) := by
          rw [← h1]
          exact hvu
        exact Set.disjoint_left.mp hdisj hmem1 (Metric.mem_closedBall_self (hrY_pos v).le)
      · rwa [heq] at h1
    exact ⟨u, hu, (hφ_uniq u hu v ⟨hv, hball_eq⟩).symm⟩
  have hCY_part : V₁ = U.attach.biUnion fun u ↦ CY (φ u.1 u.2) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, CY,
      mem_localPssCluster, ← normalizedNormedField_norm_def]
    refine ⟨fun hj ↦ ?_, fun ⟨u, hu, hju⟩ ↦ ?_⟩
    · have hj_mem : y' j ∈ ⋃ v ∈ V, Metric.closedBall (y' v) (rY v) :=
        hV_union.symm ▸ Set.mem_iUnion₂.mpr ⟨j, hj, Metric.mem_closedBall_self (hrY_pos j).le⟩
      simp only [Set.mem_iUnion, exists_prop] at hj_mem
      obtain ⟨v, hv, hjv⟩ := hj_mem
      obtain ⟨u, hu, rfl⟩ := hφ_surj v hv
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hjv
      exact ⟨u, hu, hjv⟩
    · have hle_δ : ‖y (φ u hu) - y j‖ ≤ δ := by
        have h1 : ‖y' (φ u hu) - y' j‖ ≤ δ ^ d := hju.trans (hrY_le_δ (φ u hu))
        dsimp only [y'] at h1
        rw [hnorm_lift] at h1
        exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hδ_pos.le h1
      exact mem_superclusterV.mpr
        ((Quotient.sound (show superclusterRel x y δ (Sum.inr j) (Sum.inr (φ u hu)) from by
          simpa [superclusterRel_def, norm_sub_rev] using hle_δ)).trans
          (mem_superclusterV.mp (hV_sub (hφ_spec u hu).1)))
  have hCY_disj : (U.attach : Set {u // u ∈ U}).PairwiseDisjoint fun u ↦ CY (φ u.1 u.2) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (CY (φ u₁.1 u₁.2)) (CY (φ u₂.1 u₂.2))
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hball1 : y' j ∈ Metric.closedBall (y' (φ u₁.1 u₁.2)) (rY (φ u₁.1 u₁.2)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, normalizedNormedField_norm_def]
      exact mem_localPssCluster.mp hj₁
    have hball2 : y' j ∈ Metric.closedBall (y' (φ u₂.1 u₂.2)) (rY (φ u₂.1 u₂.2)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, normalizedNormedField_norm_def]
      exact mem_localPssCluster.mp hj₂
    have hφ_ne : φ u₁.1 u₁.2 ≠ φ u₂.1 u₂.2 := by
      intro hEq
      apply hne
      apply Subtype.ext
      by_contra hu_ne
      have hdisj := hU_disj u₁.2 u₂.2 hu_ne
      have hball1' := (hφ_spec u₁.1 u₁.2).2
      have hball2' := (hφ_spec u₂.1 u₂.2).2
      have hmem : x' u₁.1 ∈ Metric.closedBall (x' u₂.1) (rX u₂.1) := by
        rw [hball2', ← hEq, ← hball1']
        exact Metric.mem_closedBall_self (hrX_pos u₁.1).le
      exact Set.disjoint_left.mp hdisj (Metric.mem_closedBall_self (hrX_pos u₁.1).le) hmem
    exact Set.disjoint_left.mp (hV_disj (hφ_spec u₁.1 u₁.2).1 (hφ_spec u₂.1 u₂.2).1 hφ_ne)
      hball1 hball2
  have hsum_t : ∑ u ∈ U.attach, (CY (φ u.1 u.2)).card = β m₁ := by
    calc
      ∑ u ∈ U.attach, (CY (φ u.1 u.2)).card
        = (U.attach.biUnion fun u ↦ CY (φ u.1 u.2)).card := (Finset.card_biUnion hCY_disj).symm
      _ = V₁.card := by rw [← hCY_part]
      _ = β m₁ := rfl
  -- Step 5: express the self-referential product for each `u ∈ U` using inter-cluster distances
  -- `D_m` (`m ≠ m₁`) and intra-cluster distances `‖x' u - x' u'‖` (`u' ∈ U.erase u`).
  have hD_ex : ∀ m ∈ active.erase m₁,
      ∃ (u₀ : Fin n) (w₀ : Fin n), u₀ ∈ U₁ ∧ w₀ ∈ superclusterU x y hδ_pos.le m := by
    intro m hm
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hα₁_pos
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
    exact ⟨u₀, w₀, hu₀, hw₀⟩
  choose u₀_rep w₀_rep hu₀_mem hw₀_mem using hD_ex
  let D : Supercluster x y hδ_pos.le → ℝ := fun m ↦
    if hm : m ∈ active.erase m₁ then
      ‖x' (u₀_rep m hm) - x' (w₀_rep m hm)‖
    else
      δ ^ d + 1
  have hD_gt : ∀ m ∈ active.erase m₁, δ ^ d < D m := by
    intro m hm
    dsimp [D]
    simp only [hm, ↓reduceDIte]
    have hne : Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inl (u₀_rep m hm)) ≠
        Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inl (w₀_rep m hm)) := by
      rw [mem_superclusterU.mp (hu₀_mem m hm), mem_superclusterU.mp (hw₀_mem m hm)]
      exact (Finset.ne_of_mem_erase hm).symm
    dsimp only [x']
    rw [hnorm_lift]
    exact pow_lt_pow_left₀ (lt_norm_sub_of_ne_supercluster hne) hδ_pos.le (by omega : d ≠ 0)
  have hD_pos : ∀ m ∈ active.erase m₁, 0 < D m := fun m hm ↦
    lt_trans (pow_pos hδ_pos d) (hD_gt m hm)
  have hprod_out_X : ∀ u ∈ U,
      (∏ i ∈ Finset.univ \ U₁, (normalizedAbsoluteValue L (x' u - x' i) : ℝ)) =
        ∏ m ∈ active.erase m₁, D m ^ α m := by
    intro u hu
    have hpart_out : Finset.univ \ U₁ =
        (active.erase m₁).biUnion (superclusterU x y hδ_pos.le) := by
      ext i
      dsimp [U₁, active]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_superclusterU,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun hi ↦ ⟨Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inl i),
        ⟨hi, Finset.card_pos.mpr ⟨i, mem_superclusterU.mpr rfl⟩⟩, rfl⟩, ?_⟩
      rintro ⟨m, ⟨hne, _⟩, rfl⟩
      exact hne
    have hdisj_out : ((active.erase m₁ : Finset _) : Set _).PairwiseDisjoint
        (superclusterU x y hδ_pos.le) := by
      intro m₁' _ m₂' _ hne
      change Disjoint (superclusterU x y hδ_pos.le m₁') (superclusterU x y hδ_pos.le m₂')
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hne ((mem_superclusterU.mp hi₁).symm.trans (mem_superclusterU.mp hi₂))
    rw [hpart_out, Finset.prod_biUnion hdisj_out]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hconst : ∀ i ∈ superclusterU x y hδ_pos.le m,
        (normalizedAbsoluteValue L (x' u - x' i) : ℝ) = D m := by
      intro i hi
      dsimp [D]
      simp only [hm, ↓reduceDIte, ← normalizedNormedField_norm_def]
      dsimp only [x']
      rw [hnorm_lift, hnorm_lift]
      congr 1
      exact norm_sub_eq_of_same_superclusters
        ((mem_superclusterU.mp (hU_sub hu)).trans (mem_superclusterU.mp (hu₀_mem m hm)).symm)
        ((mem_superclusterU.mp hi).trans (mem_superclusterU.mp (hw₀_mem m hm)).symm)
        (by rw [mem_superclusterU.mp (hU_sub hu), mem_superclusterU.mp hi];
            exact (Finset.ne_of_mem_erase hm).symm)
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hprod_out_Y : ∀ (u : Fin n) (hu : u ∈ U),
      (∏ j ∈ Finset.univ \ V₁, (normalizedAbsoluteValue L (y' (φ u hu) - y' j) : ℝ)) =
        ∏ m ∈ active.erase m₁, D m ^ β m := by
    intro u hu
    have hpart_out : Finset.univ \ V₁ =
        (active.erase m₁).biUnion (superclusterV x y hδ_pos.le) := by
      ext j
      dsimp [V₁]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_superclusterV,
        Finset.mem_biUnion, Finset.mem_erase]
      refine ⟨fun hj ↦ ⟨Quotient.mk (superclusterSetoid x y hδ_pos.le) (Sum.inr j),
        ⟨hj, hactive_U_of_V _ (Finset.card_pos.mpr ⟨j, mem_superclusterV.mpr rfl⟩)⟩, rfl⟩, ?_⟩
      rintro ⟨m, ⟨hne, _⟩, rfl⟩
      exact hne
    have hdisj_out : ((active.erase m₁ : Finset _) : Set _).PairwiseDisjoint
        (superclusterV x y hδ_pos.le) := by
      intro m₁' _ m₂' _ hne
      change Disjoint (superclusterV x y hδ_pos.le m₁') (superclusterV x y hδ_pos.le m₂')
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((mem_superclusterV.mp hj₁).symm.trans (mem_superclusterV.mp hj₂))
    rw [hpart_out, Finset.prod_biUnion hdisj_out]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hconst : ∀ j ∈ superclusterV x y hδ_pos.le m,
        (normalizedAbsoluteValue L (y' (φ u hu) - y' j) : ℝ) = D m := by
      intro j hj
      dsimp [D]
      simp only [hm, ↓reduceDIte, ← normalizedNormedField_norm_def]
      dsimp only [y', x']
      rw [hnorm_lift, hnorm_lift]
      congr 1
      exact norm_sub_eq_of_same_superclusters
        ((mem_superclusterV.mp (hV_sub (hφ_spec u hu).1)).trans
          (mem_superclusterU.mp (hu₀_mem m hm)).symm)
        ((mem_superclusterV.mp hj).trans (mem_superclusterU.mp (hw₀_mem m hm)).symm)
        (by rw [mem_superclusterV.mp (hV_sub (hφ_spec u hu).1), mem_superclusterV.mp hj];
            exact (Finset.ne_of_mem_erase hm).symm)
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  -- Intra-cluster products inside `U₁` and `V₁`.
  have hprod_in_X : ∀ u ∈ U,
      (∏ i ∈ U₁ \ CX u, (normalizedAbsoluteValue L (x' u - x' i) : ℝ)) =
        ∏ u' ∈ U.erase u, ‖x' u - x' u'‖ ^ (CX u').card := by
    intro u hu
    have hsdiff : U₁ \ CX u = (U.erase u).biUnion CX := by
      ext i
      rw [Finset.mem_sdiff, hCX_part, Finset.mem_biUnion, Finset.mem_biUnion]
      refine ⟨fun ⟨⟨u', hu', hiu'⟩, hnot⟩ ↦ ?_, fun ⟨u', hu', hiu'⟩ ↦ ?_⟩
      · refine ⟨u', Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hiu'), hu'⟩, hiu'⟩
      · obtain ⟨hne, hu'U⟩ := Finset.mem_erase.mp hu'
        refine ⟨⟨u', hu'U, hiu'⟩, fun hiu ↦ ?_⟩
        exact Finset.disjoint_left.mp (hCX_disj hu'U hu hne) hiu' hiu
    have hdisj_er : ((U.erase u : Finset _) : Set _).PairwiseDisjoint CX :=
      hCX_disj.subset (Finset.erase_subset _ _)
    rw [hsdiff, Finset.prod_biUnion hdisj_er]
    refine Finset.prod_congr rfl fun u' hu' ↦ ?_
    have hconst : ∀ i ∈ CX u', (normalizedAbsoluteValue L (x' u - x' i) : ℝ) = ‖x' u - x' u'‖ := by
      intro i hi
      dsimp [CX] at hi
      rw [mem_localPssCluster] at hi
      rw [← normalizedNormedField_norm_def] at hi ⊢
      have hne_u : u ≠ u' := (Finset.mem_erase.mp hu').1.symm
      have hgt : rX u' < ‖x' u - x' u'‖ := by
        by_contra hle
        push Not at hle
        exact Set.disjoint_left.mp (hU_disj hu (Finset.mem_of_mem_erase hu') hne_u)
          (Metric.mem_closedBall_self (hrX_pos u).le)
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle))
      have htri1 : ‖x' u - x' i‖ ≤ max ‖x' u - x' u'‖ ‖x' u' - x' i‖ := by
        simpa [sub_add_sub_cancel] using
          IsUltrametricDist.norm_add_le_max (x' u - x' u') (x' u' - x' i)
      have htri2 : ‖x' u - x' u'‖ ≤ max ‖x' u - x' i‖ ‖x' u' - x' i‖ := by
        have h1 := IsUltrametricDist.norm_add_le_max (x' u - x' i) (x' i - x' u')
        simpa [sub_add_sub_cancel, norm_sub_rev] using h1
      exact le_antisymm (htri1.trans (max_le le_rfl (hi.trans hgt.le)))
        (by
          rcases le_max_iff.mp htri2 with h | h
          · exact h
          · exfalso; exact not_lt_of_ge (h.trans hi) hgt)
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hprod_in_Y : ∀ (u : Fin n) (hu : u ∈ U),
      (∏ j ∈ V₁ \ CY (φ u hu), (normalizedAbsoluteValue L (y' (φ u hu) - y' j) : ℝ)) =
        ∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u),
          ‖x' u - x' u'.1‖ ^ (CY (φ u'.1 u'.2)).card := by
    intro u hu
    have hsdiff : V₁ \ CY (φ u hu) =
        (U.attach.filter fun u' ↦ u'.1 ≠ u).biUnion fun u' ↦ CY (φ u'.1 u'.2) := by
      ext j
      rw [Finset.mem_sdiff, hCY_part, Finset.mem_biUnion, Finset.mem_biUnion]
      refine ⟨fun ⟨⟨u', _, hju'⟩, hnot⟩ ↦ ?_, fun ⟨u', hu', hju'⟩ ↦ ?_⟩
      · refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun heq ↦ ?_⟩, hju'⟩
        have hsub_eq : u' = ⟨u, hu⟩ := Subtype.ext heq
        rw [hsub_eq] at hju'
        exact hnot hju'
      · obtain ⟨_, hne⟩ := Finset.mem_filter.mp hu'
        refine ⟨⟨u', Finset.mem_attach _ _, hju'⟩, fun hju ↦ ?_⟩
        exact Finset.disjoint_left.mp
          (hCY_disj (Finset.mem_attach _ u') (Finset.mem_attach _ ⟨u, hu⟩)
            (fun h ↦ hne (congrArg Subtype.val h))) hju' hju
    have hdisj_er :
        ((U.attach.filter fun u' ↦ u'.1 ≠ u : Finset {w // w ∈ U}) :
            Set {w // w ∈ U}).PairwiseDisjoint
          fun u' ↦ CY (φ u'.1 u'.2) :=
      hCY_disj.subset (Finset.filter_subset _ _)
    rw [hsdiff, Finset.prod_biUnion hdisj_er]
    refine Finset.prod_congr rfl fun u' hu' ↦ ?_
    have hne : u'.1 ≠ u := (Finset.mem_filter.mp hu').2
    have hconst : ∀ j ∈ CY (φ u'.1 u'.2),
        (normalizedAbsoluteValue L (y' (φ u hu) - y' j) : ℝ) = ‖x' u - x' u'.1‖ := by
      intro j hj
      dsimp [CY] at hj
      rw [mem_localPssCluster] at hj
      rw [← normalizedNormedField_norm_def] at hj ⊢
      -- `y' (φ u hu)` and `x' u` lie in the same ball of radius `rX u = rY (φ u hu)`,
      -- and `y' j` and `x' u'.1` lie in the same ball of radius `rX u'.1 = rY (φ u'.1 u'.2)`.
      have hyx_u : ‖y' (φ u hu) - x' u‖ ≤ rX u := by
        have hmem : y' (φ u hu) ∈ Metric.closedBall (x' u) (rX u) := by
          rw [(hφ_spec u hu).2]
          exact Metric.mem_closedBall_self (hrY_pos (φ u hu)).le
        rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hyx_u' : ‖y' (φ u'.1 u'.2) - x' u'.1‖ ≤ rX u'.1 := by
        have hmem : y' (φ u'.1 u'.2) ∈ Metric.closedBall (x' u'.1) (rX u'.1) := by
          rw [(hφ_spec u'.1 u'.2).2]
          exact Metric.mem_closedBall_self (hrY_pos (φ u'.1 u'.2)).le
        rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
      have hgt_u : rX u < ‖x' u - x' u'.1‖ := by
        by_contra hle
        push Not at hle
        exact Set.disjoint_left.mp (hU_disj u'.2 hu hne)
          (Metric.mem_closedBall_self (hrX_pos u'.1).le)
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hle))
      have hgt_u' : rX u'.1 < ‖x' u - x' u'.1‖ := by
        by_contra hle
        push Not at hle
        exact Set.disjoint_left.mp (hU_disj hu u'.2 hne.symm)
          (Metric.mem_closedBall_self (hrX_pos u).le)
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle))
      have hj_u' : ‖x' u'.1 - y' j‖ ≤ rX u'.1 := by
        have h1 := IsUltrametricDist.norm_add_le_max (x' u'.1 - y' (φ u'.1 u'.2))
          (y' (φ u'.1 u'.2) - y' j)
        rw [sub_add_sub_cancel] at h1
        exact h1.trans (max_le (by simpa [norm_sub_rev] using hyx_u')
          (hj.trans (hr_match u'.1 u'.2).ge))
      have htri1 : ‖y' (φ u hu) - y' j‖ ≤
          max (max ‖y' (φ u hu) - x' u‖ ‖x' u - x' u'.1‖) ‖x' u'.1 - y' j‖ := by
        have h1 := IsUltrametricDist.norm_add_le_max (y' (φ u hu) - x' u'.1) (x' u'.1 - y' j)
        have h2 := IsUltrametricDist.norm_add_le_max (y' (φ u hu) - x' u) (x' u - x' u'.1)
        rw [sub_add_sub_cancel] at h1 h2
        exact h1.trans (max_le_max_right _ h2)
      have htri2 : ‖x' u - x' u'.1‖ ≤
          max (max ‖x' u - y' (φ u hu)‖ ‖y' (φ u hu) - y' j‖) ‖y' j - x' u'.1‖ := by
        have h1 := IsUltrametricDist.norm_add_le_max (x' u - y' j) (y' j - x' u'.1)
        have h2 := IsUltrametricDist.norm_add_le_max (x' u - y' (φ u hu)) (y' (φ u hu) - y' j)
        rw [sub_add_sub_cancel] at h1 h2
        exact h1.trans (max_le_max_right _ h2)
      refine le_antisymm
        (htri1.trans (max_le (max_le (hyx_u.trans hgt_u.le) le_rfl) (hj_u'.trans hgt_u'.le)))
        ?_
      rcases le_max_iff.mp htri2 with h | h
      · rcases le_max_iff.mp h with h1 | h1
        · exact False.elim (not_lt_of_ge (h1.trans (by simpa [norm_sub_rev] using hyx_u)) hgt_u)
        · exact h1
      · exact False.elim (not_lt_of_ge (h.trans (by simpa [norm_sub_rev] using hj_u')) hgt_u')
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  -- Combine self-referential formulas for `u ∈ U` and `φ u hu` (`\eqref{eq: main prop 5 4}`–`5 5`).
  have hstep5_u : ∀ (u : {u // u ∈ U}),
      εL ^ (((CY (φ u.1 u.2)).card : ℤ) - ((CX u.1).card : ℤ)) *
        (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
          ‖x' u.1 - x' u'.1‖ ^
            (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
              ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) =
      ∏ m ∈ active.erase m₁,
        D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ) -
          ((CX u.1).card : ℤ) * (β m : ℤ)) := by
    intro u
    have hselfX := localPssRadius_pow_mul_prod_eq x' hεL_pos.le u.1
    have hselfY := localPssRadius_pow_mul_prod_eq y' hεL_pos.le (φ u.1 u.2)
    have hsplitX :
        (∏ i ∈ Finset.univ \ CX u.1, (normalizedAbsoluteValue L (x' u.1 - x' i) : ℝ)) =
          (∏ i ∈ U₁ \ CX u.1, (normalizedAbsoluteValue L (x' u.1 - x' i) : ℝ)) *
            (∏ i ∈ Finset.univ \ U₁, (normalizedAbsoluteValue L (x' u.1 - x' i) : ℝ)) := by
      have hsub_CX : CX u.1 ⊆ U₁ := by
        rw [hCX_part]
        exact Finset.subset_biUnion_of_mem CX u.2
      have hdisj_X : Disjoint (U₁ \ CX u.1) (Finset.univ \ U₁) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.prod_union hdisj_X]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_cases hiU : i ∈ U₁
        · exact Or.inl ⟨hiU, hi⟩
        · exact Or.inr hiU
      · rintro (⟨_, hi⟩ | hiU)
        · exact hi
        · exact fun hiC ↦ hiU (hsub_CX hiC)
    have hsplitY :
        (∏ j ∈ Finset.univ \ CY (φ u.1 u.2),
            (normalizedAbsoluteValue L (y' (φ u.1 u.2) - y' j) : ℝ)) =
          (∏ j ∈ V₁ \ CY (φ u.1 u.2),
              (normalizedAbsoluteValue L (y' (φ u.1 u.2) - y' j) : ℝ)) *
            (∏ j ∈ Finset.univ \ V₁,
              (normalizedAbsoluteValue L (y' (φ u.1 u.2) - y' j) : ℝ)) := by
      have hsub_CY : CY (φ u.1 u.2) ⊆ V₁ := by
        rw [hCY_part]
        exact Finset.subset_biUnion_of_mem (fun w : {w // w ∈ U} ↦ CY (φ w.1 w.2))
          (Finset.mem_attach U u)
      have hdisj_Y : Disjoint (V₁ \ CY (φ u.1 u.2)) (Finset.univ \ V₁) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.prod_union hdisj_Y]
      congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hj
        by_cases hjV : j ∈ V₁
        · exact Or.inl ⟨hjV, hj⟩
        · exact Or.inr hjV
      · rintro (⟨_, hj⟩ | hjV)
        · exact hj
        · exact fun hjC ↦ hjV (hsub_CY hjC)
    rw [hsplitX, hprod_in_X u.1 u.2, hprod_out_X u.1 u.2] at hselfX
    rw [hsplitY, hprod_in_Y u.1 u.2, hprod_out_Y u.1 u.2] at hselfY
    let s : ℕ := (CX u.1).card
    let t : ℕ := (CY (φ u.1 u.2)).card
    have h_att_eq :
        (∏ u' ∈ U.erase u.1, ‖x' u.1 - x' u'‖ ^ (CX u').card) =
          ∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1), ‖x' u.1 - x' u'.1‖ ^ (CX u'.1).card := by
      refine Finset.prod_bij (fun u' hu' ↦ ⟨u', Finset.mem_of_mem_erase hu'⟩)
        (fun u' hu' ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp hu').1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u' hu' ↦ ⟨u'.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu').2, u'.2⟩,
          Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    -- Cancel positive factors cleanly by moving all powers to `ℤ` exponents.
    have hx_ne : ∀ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1), ‖x' u.1 - x' u'.1‖ ≠ 0 := by
      intro u' hu'
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro heq
      have hne := (Finset.mem_filter.mp hu').2
      apply hne
      by_contra hune
      have hdisj := hU_disj u'.2 u.2 hune
      exact Set.disjoint_left.mp hdisj (Metric.mem_closedBall_self (hrX_pos u'.1).le)
        (heq ▸ Metric.mem_closedBall_self (hrX_pos u.1).le)
    have hD_ne : ∀ m ∈ active.erase m₁, D m ≠ 0 := fun m hm ↦ (hD_pos m hm).ne'
    have hmain_zpow :
        εL ^ (t : ℤ) *
          ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
            ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))) =
        εL ^ (s : ℤ) *
          ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ))) *
            ∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ))) := by
      have h1 : (εL ^ t : ℝ) = εL ^ (t : ℤ) := (zpow_natCast εL t).symm
      have h2 : (εL ^ s : ℝ) = εL ^ (s : ℤ) := (zpow_natCast εL s).symm
      rw [← h1, ← h2]
      have hLHS :
          εL ^ t =
            rX u.1 ^ (s * t) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ ((CX u'.1).card * t)) *
                ∏ m ∈ active.erase m₁, D m ^ (α m * t)) := by
        rw [← hselfX, h_att_eq, mul_pow, mul_pow, ← pow_mul, ← Finset.prod_pow,
          ← Finset.prod_pow]
        congr 1; congr 1
        · exact Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
        · exact Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
      have hRHS :
          εL ^ s =
            rX u.1 ^ (s * t) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ ((CY (φ u'.1 u'.2)).card * s)) *
                ∏ m ∈ active.erase m₁, D m ^ (β m * s)) := by
        rw [← hselfY, hr_match u.1 u.2, mul_pow, mul_pow, ← pow_mul, mul_comm t s,
          ← Finset.prod_pow, ← Finset.prod_pow]
        congr 1; congr 1
        · exact Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
        · exact Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm
      rw [hLHS, hRHS]
      simp only [← zpow_natCast, Nat.cast_mul]
      have hP1 :
          (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * (t : ℤ))) *
            (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) =
          (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CY (φ u'.1 u'.2)).card : ℤ) * (s : ℤ))) *
            (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u' hu' ↦ ?_
        rw [← zpow_add₀ (hx_ne u' hu'), ← zpow_add₀ (hx_ne u' hu')]
        congr 1
        dsimp [s, t]
        ring
      have hP2 :
          (∏ m ∈ active.erase m₁, D m ^ ((α m : ℤ) * (t : ℤ))) *
            (∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))) =
          (∏ m ∈ active.erase m₁, D m ^ ((β m : ℤ) * (s : ℤ))) *
            (∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        rw [← zpow_add₀ (hD_ne m hm), ← zpow_add₀ (hD_ne m hm)]
        congr 1
        dsimp [s, t]
        ring
      calc
        rX u.1 ^ ((s : ℤ) * (t : ℤ)) *
            ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * (t : ℤ))) *
              ∏ m ∈ active.erase m₁, D m ^ ((α m : ℤ) * (t : ℤ))) *
            ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
              ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ)))
          = rX u.1 ^ ((s : ℤ) * (t : ℤ)) *
              (((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * (t : ℤ))) *
                (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) *
               ((∏ m ∈ active.erase m₁, D m ^ ((α m : ℤ) * (t : ℤ))) *
                (∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))))) := by ring
        _ = rX u.1 ^ ((s : ℤ) * (t : ℤ)) *
              (((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CY (φ u'.1 u'.2)).card : ℤ) * (s : ℤ))) *
                (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ)))) *
               ((∏ m ∈ active.erase m₁, D m ^ ((β m : ℤ) * (s : ℤ))) *
                (∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ))))) := by
            rw [hP1, hP2]
        _ = rX u.1 ^ ((s : ℤ) * (t : ℤ)) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CY (φ u'.1 u'.2)).card : ℤ) * (s : ℤ))) *
                ∏ m ∈ active.erase m₁, D m ^ ((β m : ℤ) * (s : ℤ))) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ))) *
                ∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ))) := by ring
    -- Divide both sides of `hmain_zpow` by the nonzero products to obtain `hstep5_u`.
    have h_u_prod_ne :
        (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
            ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u' hu' ↦ zpow_ne_zero _ (hx_ne u' hu')
    have h_m_prod_ne :
        (∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ zpow_ne_zero _ (hD_ne m hm)
    apply mul_right_cancel₀ (mul_ne_zero h_u_prod_ne h_m_prod_ne)
    calc
      εL ^ (((CY (φ u.1 u.2)).card : ℤ) - ((CX u.1).card : ℤ)) *
          (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
            ‖x' u.1 - x' u'.1‖ ^
              (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
                ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) *
          ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
            ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ)))
        = (εL ^ (t : ℤ) * (εL ^ (s : ℤ))⁻¹) *
            (((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^
                  (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
                    ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) *
              (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) *
              ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))) := by
            rw [zpow_sub₀ hεL_pos.ne']
            dsimp [s, t]
            ring
      _ = (εL ^ (s : ℤ))⁻¹ *
            (εL ^ (t : ℤ) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
                ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ)))) *
            (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^
                (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
                  ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) := by ring
      _ = (εL ^ (s : ℤ))⁻¹ *
            (εL ^ (s : ℤ) *
              ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                  ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ))) *
                ∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ)))) *
            (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^
                (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
                  ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) := by
            rw [hmain_zpow]
      _ = ((εL ^ (s : ℤ))⁻¹ * εL ^ (s : ℤ)) *
            (((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^ (((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ))) *
              (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^
                  (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
                    ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))))) *
              ∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ))) := by ring
      _ = (∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
              ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
            ∏ m ∈ active.erase m₁, D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ)) := by
            rw [inv_mul_cancel₀ (zpow_ne_zero _ hεL_pos.ne'), one_mul, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun u' hu' ↦ ?_
            rw [← zpow_add₀ (hx_ne u' hu')]
            congr 1
            ring
      _ = (∏ m ∈ active.erase m₁,
              D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ) -
                ((CX u.1).card : ℤ) * (β m : ℤ))) *
            ((∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
                ‖x' u.1 - x' u'.1‖ ^ (((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ))) *
              ∏ m ∈ active.erase m₁, D m ^ (((CX u.1).card : ℤ) * (β m : ℤ))) := by
            rw [mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun m hm ↦ ?_
            rw [← zpow_add₀ (hD_ne m hm)]
            congr 1
            ring
  -- Take the product of `hstep5_u` over all `u : {u // u ∈ U}`!
  have hprod_all := Finset.prod_congr (s₁ := U.attach) (s₂ := U.attach) rfl
    (fun u _ ↦ hstep5_u u)
  rw [Finset.prod_mul_distrib] at hprod_all
  -- Cancel the symmetric off-diagonal product over `u, u' ∈ U` with `u ≠ u'`.
  let t_ext : Fin n → ℕ := fun u ↦ if hu : u ∈ U then (CY (φ u hu)).card else 0
  have ht_ext_spec : ∀ (u : {u // u ∈ U}), t_ext u.1 = (CY (φ u.1 u.2)).card := fun u ↦ by
    dsimp [t_ext]
    simp only [u.2, ↓reduceDIte]
  have hsymm_cancel :
      (∏ u ∈ U.attach, ∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
        ‖x' u.1 - x' u'.1‖ ^
          (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
            ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) = 1 := by
    have hrew :
        (∏ u ∈ U.attach, ∏ u' ∈ U.attach.filter (fun u' ↦ u'.1 ≠ u.1),
          ‖x' u.1 - x' u'.1‖ ^
            (-(((CX u'.1).card : ℤ) * ((CY (φ u.1 u.2)).card : ℤ) -
              ((CX u.1).card : ℤ) * ((CY (φ u'.1 u'.2)).card : ℤ)))) =
        ∏ u ∈ U, ∏ u' ∈ U.erase u,
          ‖x' u - x' u'‖ ^
            (-(((CX u').card : ℤ) * (t_ext u : ℤ) -
              ((CX u).card : ℤ) * (t_ext u' : ℤ))) := by
      rw [← Finset.prod_attach U (fun u ↦ ∏ u' ∈ U.erase u,
        ‖x' u - x' u'‖ ^
          (-(((CX u').card : ℤ) * (t_ext u : ℤ) -
            ((CX u).card : ℤ) * (t_ext u' : ℤ))))]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      refine Finset.prod_bij (fun u' _ ↦ u'.1)
        (fun u' hu' ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu').2, u'.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u' hu' ↦ ⟨⟨u', Finset.mem_of_mem_erase hu'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_erase.mp hu').1⟩, rfl⟩)
        (fun u' _ ↦ by rw [ht_ext_spec u, ht_ext_spec u'])
    rw [hrew]
    refine prod_offDiag_inv_pow_eq_one U (fun u u' ↦ ‖x' u - x' u'‖)
      (fun u hu u' hu' hne ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
        Set.disjoint_left.mp (hU_disj hu hu' hne)
          (Metric.mem_closedBall_self (hrX_pos u).le)
          (heq ▸ Metric.mem_closedBall_self (hrX_pos u').le)))
      (fun _ _ _ _ ↦ norm_sub_rev _ _) (fun u ↦ (CX u).card) t_ext
  rw [hsymm_cancel, mul_one] at hprod_all
  -- Evaluate LHS and RHS products over `u ∈ U.attach`.
  have hLHS_fin :
      (∏ u ∈ U.attach, εL ^ (((CY (φ u.1 u.2)).card : ℤ) - ((CX u.1).card : ℤ))) =
        (δ ^ d) ^ ((n : ℤ) * ((β m₁ : ℤ) - (α m₁ : ℤ))) := by
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.mpr hεL_pos.ne') _,
      Finset.sum_sub_distrib]
    have hs1 : (∑ u ∈ U.attach, ((CY (φ u.1 u.2)).card : ℤ)) = (β m₁ : ℤ) := by
      exact_mod_cast hsum_t
    have hs2 : (∑ u ∈ U.attach, ((CX u.1).card : ℤ)) = (α m₁ : ℤ) := by
      have h1 : ∑ u ∈ U.attach, (CX u.1).card = α m₁ := by
        rw [Finset.sum_attach U (fun u ↦ (CX u).card), hsum_s]
      exact_mod_cast h1
    have hε_eq_δ : ε = δ ^ (n : ℤ) := by
      dsimp [ε, δ]
      rw [← zpow_mul]
      congr 1
      ring
    rw [hs1, hs2, hεL_eq, hε_eq_δ, ← zpow_natCast (δ ^ (n : ℤ)) d, ← zpow_natCast δ d,
      ← zpow_mul (δ ^ (n : ℤ)), ← zpow_mul δ, ← zpow_mul δ]
    congr 1
    ring
  have hRHS_fin :
      (∏ u ∈ U.attach, ∏ m ∈ active.erase m₁,
          D m ^ (((CY (φ u.1 u.2)).card : ℤ) * (α m : ℤ) -
            ((CX u.1).card : ℤ) * (β m : ℤ))) =
        ∏ m ∈ active.erase m₁,
          D m ^ ((β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ)) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.mpr (hD_pos m hm).ne') _]
    congr 1
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hs1 : (∑ u ∈ U.attach, ((CY (φ u.1 u.2)).card : ℤ)) = (β m₁ : ℤ) := by
      exact_mod_cast hsum_t
    have hs2 : (∑ u ∈ U.attach, ((CX u.1).card : ℤ)) = (α m₁ : ℤ) := by
      have h1 : ∑ u ∈ U.attach, (CX u).card = α m₁ := by
        rw [Finset.sum_attach U (fun u ↦ (CX u).card), hsum_s]
      exact_mod_cast h1
    rw [hs1, hs2]
  -- Compare `∏_{m ∈ active.erase m₁} D m ^ (β₁ α_m - α₁ β_m)` with `(δ ^ d) ^ (n (β₁ - α₁))`.
  have hsum_exp :
      (∑ m ∈ active.erase m₁, ((β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ))) =
        (n : ℤ) * ((β m₁ : ℤ) - (α m₁ : ℤ)) := by
    have hsum_α_act : ∑ m ∈ active, α m = n := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_U
      rw [Finset.mem_filter, not_and, not_lt] at hm_not
      exact Nat.le_zero.mp (hm_not (Finset.mem_univ m))
    have hsum_β_act : ∑ m ∈ active, β m = n := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm_not ↦ ?_).trans hsum_V
      by_contra hβ0
      exact hm_not (hactive_U_of_V m (Nat.pos_of_ne_zero hβ0))
    have h_er_α : (∑ m ∈ active.erase m₁, (α m : ℤ)) = (n : ℤ) - (α m₁ : ℤ) := by
      have h1 : ∑ m ∈ active.erase m₁, α m = n - α m₁ := by
        have h2 := Finset.add_sum_erase active α hm₁_act
        rw [hsum_α_act] at h2
        omega
      have hle : α m₁ ≤ n := hsum_α_act ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₁_act
      have hcast : ((∑ m ∈ active.erase m₁, α m : ℕ) : ℤ) = ((n - α m₁ : ℕ) : ℤ) :=
        congrArg Nat.cast h1
      rw [Nat.cast_sum, Nat.cast_sub hle] at hcast
      exact hcast
    have h_er_β : (∑ m ∈ active.erase m₁, (β m : ℤ)) = (n : ℤ) - (β m₁ : ℤ) := by
      have h1 : ∑ m ∈ active.erase m₁, β m = n - β m₁ := by
        have h2 := Finset.add_sum_erase active β hm₁_act
        rw [hsum_β_act] at h2
        omega
      have hle : β m₁ ≤ n := hsum_β_act ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm₁_act
      have hcast : ((∑ m ∈ active.erase m₁, β m : ℕ) : ℤ) = ((n - β m₁ : ℕ) : ℤ) :=
        congrArg Nat.cast h1
      rw [Nat.cast_sum, Nat.cast_sub hle] at hcast
      exact hcast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_er_α, h_er_β]
    ring
  have hδd_pos : 0 < δ ^ d := pow_pos hδ_pos d
  have hzpow_sum :
      (δ ^ d) ^ ∑ m ∈ active.erase m₁,
          ((β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ)) =
        ∏ m ∈ active.erase m₁,
          (δ ^ d) ^ ((β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ)) := by
    induction (active.erase m₁) using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.prod_insert hm, zpow_add₀ hδd_pos.ne', ih]
  have h_gt_prod :
      (δ ^ d) ^ ((n : ℤ) * ((β m₁ : ℤ) - (α m₁ : ℤ))) <
        ∏ m ∈ active.erase m₁,
          D m ^ ((β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ)) := by
    rw [← hsum_exp, hzpow_sum]
    obtain ⟨m₂, hm₂_act, hm₂_lt⟩ := hex_strict
    have hm₂_ne : m₂ ≠ m₁ := by
      rintro rfl
      omega
    refine Finset.prod_lt_prod₀
      (fun m _ ↦ zpow_pos hδd_pos _)
      (fun m hm ↦ ?_) ?_
    · have hexp_nonneg : 0 ≤ (β m₁ : ℤ) * (α m : ℤ) - (α m₁ : ℤ) * (β m : ℤ) := by
        have h : (β m : ℤ) * (α m₁ : ℤ) ≤ (β m₁ : ℤ) * (α m : ℤ) := by
          exact_mod_cast hratio_ge m (Finset.mem_of_mem_erase hm)
        linarith
      exact zpow_le_zpow_left₀ hexp_nonneg hδd_pos.le (hD_gt m hm).le
    · refine ⟨m₂, Finset.mem_erase.mpr ⟨hm₂_ne, hm₂_act⟩, ?_⟩
      have hexp_pos : 0 < (β m₁ : ℤ) * (α m₂ : ℤ) - (α m₁ : ℤ) * (β m₂ : ℤ) := by
        have h : (β m₂ : ℤ) * (α m₁ : ℤ) < (β m₁ : ℤ) * (α m₂ : ℤ) := by exact_mod_cast hm₂_lt
        linarith
      exact zpow_lt_zpow_left₀ hexp_pos hδd_pos.le
        (hD_gt m₂ (Finset.mem_erase.mpr ⟨hm₂_ne, hm₂_act⟩))
  rw [hLHS_fin, hRHS_fin] at hprod_all
  linarith

/-- **Corollary 1.4 (`\label{cor: main ref}`)**: let `p` be a rational prime with `p > n ≥ 2` and
let `a : ℕ`. Suppose `x, y : Fin n → ℤ` satisfy
`x_1^j + ⋯ + x_n^j ≡ y_1^j + ⋯ + y_n^j  (mod p ^ (n * a))` for all `1 ≤ j ≤ n`.
Then there exists a permutation `σ : Equiv.Perm (Fin n)` such that
`x_j ≡ y_{σ(j)}  (mod p ^ a)` for all `1 ≤ j ≤ n`. -/
theorem main_corollary_padic {p : ℕ} [Fact p.Prime] {n : ℕ} (hn2 : 2 ≤ n) (hnp : n < p)
    (a : ℕ) {x y : Fin n → ℤ}
    (hcong : ∀ j : Fin n,
      ((p : ℤ) ^ (n * a)) ∣
        ((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, y i ^ ((j : ℕ) + 1)))) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ j : Fin n, ((p : ℤ) ^ a) ∣ (x j - y (σ j)) := by
  have hp_res : residueChar ℚ_[p] = p := by
    have h1 := natCard_residueField_eq_pow_absoluteInertiaDegree ℚ_[p]
    rw [_root_.Padic.natCard_residueField p] at h1
    have hdvd : (residueChar ℚ_[p]) ∣ p := by
      conv_rhs => rw [h1]
      exact dvd_pow_self _ (absoluteInertiaDegree_pos ℚ_[p]).ne'
    exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left
      (prime_residueChar ℚ_[p]).ne_one
  have hq_padic : Nat.card 𝓀[ℚ_[p]] = p := _root_.Padic.natCard_residueField p
  let xQ : Fin n → ℚ_[p] := fun i ↦ (x i : ℚ_[p])
  let yQ : Fin n → ℚ_[p] := fun i ↦ (y i : ℚ_[p])
  have hxQ : ∀ i : Fin n, xQ i ∈ 𝒪[ℚ_[p]] := fun i ↦ by
    rw [_root_.Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
    exact _root_.Padic.norm_int_le_one (x i)
  have hyQ : ∀ i : Fin n, yQ i ∈ 𝒪[ℚ_[p]] := fun i ↦ by
    rw [_root_.Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
    exact _root_.Padic.norm_int_le_one (y i)
  have hdvd_iff : ∀ (k : ℕ) (z : ℤ),
      ((p : ℤ) ^ k) ∣ z ↔
        (normalizedAbsoluteValue ℚ_[p] (z : ℚ_[p]) : ℝ) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    intro k z
    have hnorm : (normalizedAbsoluteValue ℚ_[p] (z : ℚ_[p]) : ℝ) = ‖(z : ℚ_[p])‖ := by
      have h0 : (normalizedAbsoluteValue ℚ_[p] (z : ℚ_[p]) : ℝ) =
          ((normalizedAbsoluteValue ℚ_[p] (z : ℚ_[p]) : ℝ≥0) : ℝ) := by norm_cast
      rw [h0, _root_.Padic.normalizedAbsoluteValue_eq_nnnorm p (z : ℚ_[p]), coe_nnNorm]
    rw [hnorm, ← _root_.Padic.norm_int_le_pow_iff_dvd]
  have hpsumQ : ∀ j : Fin n,
      (normalizedAbsoluteValue ℚ_[p]
        ((∑ i : Fin n, xQ i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, yQ i ^ ((j : ℕ) + 1))) : ℝ) ≤
          (Nat.card 𝓀[ℚ_[p]] : ℝ) ^ (-(n * a : ℤ)) := by
    intro j
    rw [hq_padic]
    have hcast :
        (∑ i : Fin n, xQ i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, yQ i ^ ((j : ℕ) + 1)) =
          (((∑ i : Fin n, x i ^ ((j : ℕ) + 1)) -
            (∑ i : Fin n, y i ^ ((j : ℕ) + 1)) : ℤ) : ℚ_[p]) := by
      simp [xQ, yQ]
    rw [hcast]
    exact (hdvd_iff (n * a) _).mp (hcong j)
  obtain ⟨σ, hσ⟩ := main_proposition hn2 (hp_res.symm ▸ hnp) a hxQ hyQ hpsumQ
  refine ⟨σ, fun j ↦ (hdvd_iff a (x j - y (σ j))).mpr ?_⟩
  have h1 := hσ j
  rw [hq_padic] at h1
  simpa [xQ, yQ] using h1

/-- Non-vacuity check on `ℚ_[3]` (`n = 2`, `a = 1`): exhibits distinct integer tuples `![1, 2]` and
`![11, 10]` whose first two power sums are congruent modulo `3 ^ 2`, together with the non-identity
matching permutation `Equiv.swap 0 1` produced by `main_corollary_padic`. -/
theorem main_corollary_padic_witness_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ σ : Equiv.Perm (Fin 2),
      σ = Equiv.swap 0 1 ∧
      ∀ j : Fin 2, ((3 : ℤ) ^ 1) ∣ ((![(1 : ℤ), 2] j) - (![(11 : ℤ), 10] (σ j))) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcong : ∀ j : Fin 2,
      ((3 : ℤ) ^ (2 * 1)) ∣
        ((∑ i : Fin 2, (![(1 : ℤ), 2] i) ^ ((j : ℕ) + 1)) -
          (∑ i : Fin 2, (![(11 : ℤ), 10] i) ^ ((j : ℕ) + 1))) := by
    intro j
    fin_cases j <;> decide
  obtain ⟨σ, hσ⟩ := main_corollary_padic (p := 3) (n := 2) (by decide) (by decide) 1 hcong
  have h0 : σ 0 = 1 := by
    by_contra hne
    have hσ0 : σ 0 = 0 := by omega
    have hd := hσ 0
    rw [hσ0] at hd
    norm_num at hd
  have h1 : σ 1 = 0 := by
    by_contra hne
    have hσ1 : σ 1 = 1 := by omega
    have hneq : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    omega
  refine ⟨σ, ?_, hσ⟩
  ext i
  fin_cases i <;> simp [h0, h1]

end MainResults

end

end Papers.arxiv_2203_13644
