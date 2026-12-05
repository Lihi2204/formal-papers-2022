module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2208_08633.ProjectionSeries
import Papers.arxiv_2208_08633.ProjectionSeriesTypeB
import TauCeti.Analysis.Normed.Module.Bases.Basic
import TauCeti.Analysis.Normed.Module.Bases.Reflexive

/-!
# Subspace Criteria for Well-Bounded Operators Not of Type (B)

This module formalizes the two classical Banach-space subspace criteria for the existence of a
well-bounded operator that is not of type (B), under standard Lean axioms:

1. **`exists_wellBounded_not_typeB_of_c0_subspace`**: Any Banach space containing a subspace
   isomorphic to $c_0$ admits a well-bounded operator that is not of type (B) (constructed
   directly via Hahn–Banach functional extensions without requiring Sobczyk's theorem or
   separability).
2. **`exists_wellBounded_not_typeB_of_complemented_schauderBasis`**: Any Banach space containing a
   complemented non-reflexive subspace with a Schauder basis admits a well-bounded operator that
   is not of type (B) (via James's shrinking and boundedly-complete basis characterization and
   lifting an SOT-divergent increasing projection sequence across the complement).

## Main declarations

- `exists_wellBounded_not_typeB_of_c0_subspace`: $c_0$-subspace criterion.
- `exists_wellBounded_not_typeB_of_complemented_schauderBasis`: complemented non-reflexive
  Schauder-basis subspace criterion.

## Source correspondence

- `main.tex` (`arXiv:2208.08633v1`), Section 2.1:
  - : `exists_wellBounded_not_typeB_of_c0_subspace`.
  - : `exists_wellBounded_not_typeB_of_complemented_schauderBasis`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace Papers.arxiv_2208_08633

section ProjectionCriteria

private lemma not_exists_tendsto_of_norm_sub_succ_ge {X : Type*} [SeminormedAddCommGroup X]
    {u : ℕ → X} {ε : ℝ} (hε : 0 < ε) (hgap : ∀ n : ℕ, ε ≤ ‖u (n + 1) - u n‖) :
    ¬ ∃ y : X, Tendsto u atTop (𝓝 y) := by
  rintro ⟨y, hy⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h0 := hN N le_rfl
  have htri : dist (u (N + 1)) (u N) ≤ dist (u (N + 1)) y + dist y (u N) :=
    dist_triangle (u (N + 1)) y (u N)
  rw [dist_comm y (u N), dist_eq_norm] at htri
  linarith [hgap N]

private lemma isIncreasingProjSeq_of_comp_eq_min {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {P : ℕ → X →L[𝕜] X}
    (hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l))
    (hlt : ∀ {k l : ℕ}, k < l → P k ≠ P l) :
    ContinuousLinearMap.IsIncreasingProjSeq P := by
  rw [ContinuousLinearMap.isIncreasingProjSeq_iff]
  refine ⟨fun k ↦ ?_, hcomp, fun k l heq ↦ ?_⟩
  · change (P k).comp (P k) = P k
    rw [hcomp, min_self]
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact absurd heq (hlt hkl)
    · rfl
    · exact absurd heq.symm (hlt hlk)

private lemma exists_wellBounded_not_typeB_of_increasingProjSeq_not_tendsto
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {P : ℕ → X →L[𝕜] X} (hP : ContinuousLinearMap.IsIncreasingProjSeq P)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P n‖))
    (hnot : ∃ x : X, ¬ ∃ y : X, Tendsto (fun n ↦ P n x) atTop (𝓝 y)) :
    ∃ T : X →L[𝕜] X, T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  let lam : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) ^ k
  have hstrict : StrictMono lam := fun i j hij ↦ by
    dsimp only [lam]
    have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ i :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij
    linarith
  have hlim : Tendsto lam atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [lam] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine ⟨projSeriesOp lam P, isWellBounded_projSeriesOp hstrict.monotone hlim hP hbdd, ?_⟩
  rw [isWellBoundedTypeB_projSeriesOp_iff_forall_exists_tendsto hstrict hlim hP hbdd]
  intro hall
  obtain ⟨x, hx⟩ := hnot
  exact hx (hall x)

private lemma exists_wellBounded_not_typeB_of_complemented_projSeq
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {S : Submodule 𝕜 X} (hS_closed : IsClosed (S : Set X))
    (π : X →L[𝕜] S) (hπ : ∀ y : S, π (y : X) = y)
    {P_S : ℕ → S →L[𝕜] S} (hP_S : ContinuousLinearMap.IsIncreasingProjSeq P_S)
    (hbdd : BddAbove (Set.range fun n ↦ ‖P_S n‖))
    (hnot : ∃ y : S, ¬ ∃ w : S, Tendsto (fun n ↦ P_S n y) atTop (𝓝 w)) :
    ∃ T : X →L[𝕜] X, T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  let P_X : ℕ → X →L[𝕜] X := fun n ↦ S.subtypeL.comp ((P_S n).comp π)
  have hPX_sub : ∀ (n : ℕ) (y : S), P_X n (y : X) = (P_S n y : X) := fun n y ↦ by
    simp [P_X, hπ y]
  have hPX_comp : ∀ k l : ℕ, (P_X k).comp (P_X l) = P_X (min k l) := fun k l ↦ by
    ext x
    change S.subtypeL (P_S k (π (S.subtypeL (P_S l (π x))))) =
      S.subtypeL (P_S (min k l) (π x))
    rw [show (S.subtypeL (P_S l (π x)) : X) = ((P_S l (π x) : S) : X) from rfl, hπ]
    have hcomp := DFunLike.congr_fun (hP_S.comp_eq_min k l) (π x)
    exact congrArg (fun y : S ↦ (y : X)) hcomp
  have hPX_lt : ∀ {k l : ℕ}, k < l → P_X k ≠ P_X l := fun {k l} hkl heq ↦ by
    apply hP_S.ne_of_ne hkl.ne
    ext y
    have h := DFunLike.congr_fun heq (y : X)
    rw [hPX_sub k y, hPX_sub l y] at h
    exact h
  have hPX_seq : ContinuousLinearMap.IsIncreasingProjSeq P_X :=
    isIncreasingProjSeq_of_comp_eq_min hPX_comp hPX_lt
  obtain ⟨M₀, hM₀⟩ := hbdd
  have hPX_bdd : BddAbove (Set.range fun n ↦ ‖P_X n‖) := by
    refine ⟨‖S.subtypeL‖ * (max M₀ 0 * ‖π‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : ‖P_S n‖ ≤ max M₀ 0 := (hM₀ (Set.mem_range_self n)).trans (le_max_left _ _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hn (norm_nonneg π)))
      (norm_nonneg S.subtypeL)
  obtain ⟨y₀, hy₀⟩ := hnot
  have hPX_not : ∃ x : X, ¬ ∃ w : X, Tendsto (fun n ↦ P_X n x) atTop (𝓝 w) := by
    refine ⟨(y₀ : X), ?_⟩
    rintro ⟨w_X, hw_X⟩
    have hmem : ∀ n : ℕ, P_X n (y₀ : X) ∈ S := fun n ↦ by
      rw [hPX_sub n y₀]
      exact (P_S n y₀).property
    have hw_mem : w_X ∈ S := hS_closed.mem_of_tendsto hw_X (Eventually.of_forall hmem)
    refine hy₀ ⟨⟨w_X, hw_mem⟩, ?_⟩
    rw [tendsto_subtype_rng]
    simpa only [Function.comp_def, hPX_sub] using hw_X
  exact exists_wellBounded_not_typeB_of_increasingProjSeq_not_tendsto hPX_seq hPX_bdd hPX_not

end ProjectionCriteria

section C0Subspace

/-- If a Banach space `X` contains a closed subspace topologically isomorphic to `c₀`, then
there exists a well-bounded operator on `X` that is not of type (B). -/
theorem exists_wellBounded_not_typeB_of_c0_subspace
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : Submodule 𝕜 X) (e : S ≃L[𝕜] C₀(ℕ, 𝕜)) :
    ∃ T : X →L[𝕜] X, T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  let uS : ℕ → S := fun k ↦ e.symm (ZeroAtInftyContinuousMap.single k (1 : 𝕜))
  let u : ℕ → X := fun k ↦ (uS k : X)
  let ψ : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) := fun k ↦
    ZeroAtInftyContinuousMap.evalCLM 𝕜 (k + 1) + ZeroAtInftyContinuousMap.evalCLM 𝕜 0
  have hψ_norm : ∀ k : ℕ, ‖ψ k‖ ≤ 2 := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun α ↦ ?_
    simp only [ψ, add_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
    have h1 := ZeroAtInftyContinuousMap.norm_coe_le_norm α (k + 1)
    have h0 := ZeroAtInftyContinuousMap.norm_coe_le_norm α 0
    exact (norm_add_le _ _).trans (by linarith)
  have hψ_succ : ∀ i j : ℕ,
      ψ i (ZeroAtInftyContinuousMap.single (j + 1) (1 : 𝕜)) = if i = j then 1 else 0 := by
    intro i j
    simp only [ψ, add_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
    have h0 : ZeroAtInftyContinuousMap.single (j + 1) (1 : 𝕜) 0 = 0 :=
      ZeroAtInftyContinuousMap.single_eq_of_ne (by omega) _
    rw [h0, add_zero, ZeroAtInftyContinuousMap.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Nat.succ.inj heq) hij),
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq hij)]
  have hψ_zero : ∀ i : ℕ, ψ i (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)) = 1 := fun i ↦ by
    simp only [ψ, add_apply, ZeroAtInftyContinuousMap.evalCLM_apply]
    rw [ZeroAtInftyContinuousMap.single_eq_of_ne (by omega),
      ZeroAtInftyContinuousMap.single_eq_same, zero_add]
  let φ : ℕ → StrongDual 𝕜 S := fun k ↦ (ψ k).comp (e : S →L[𝕜] C₀(ℕ, 𝕜))
  have hg_exists : ∀ k : ℕ, ∃ g : StrongDual 𝕜 X,
      (∀ s : S, g (s : X) = φ k s) ∧ ‖g‖ = ‖φ k‖ :=
    fun k ↦ exists_extension_norm_eq S (φ k)
  let g : ℕ → StrongDual 𝕜 X := fun k ↦ (hg_exists k).choose
  have hg_ext : ∀ (k : ℕ) (s : S), g k (s : X) = φ k s := fun k ↦ (hg_exists k).choose_spec.1
  have hg_norm : ∀ k : ℕ, ‖g k‖ ≤ 2 * ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖ := fun k ↦ by
    rw [(hg_exists k).choose_spec.2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hψ_norm k) (norm_nonneg _)
  have hg_succ : ∀ i j : ℕ, g i (u (j + 1)) = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [u]
    rw [hg_ext i (uS (j + 1))]
    change ψ i (e (e.symm (ZeroAtInftyContinuousMap.single (j + 1) (1 : 𝕜)))) = _
    rw [e.apply_symm_apply]
    exact hψ_succ i j
  have hg_zero : ∀ i : ℕ, g i (u 0) = 1 := fun i ↦ by
    dsimp only [u]
    rw [hg_ext i (uS 0)]
    change ψ i (e (e.symm (ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)))) = 1
    rw [e.apply_symm_apply]
    exact hψ_zero i
  let P : ℕ → X →L[𝕜] X := fun n ↦ ∑ k ∈ Finset.range (n + 1), (g k).smulRight (u (k + 1))
  have hP_apply : ∀ (n : ℕ) (x : X),
      P n x = ∑ k ∈ Finset.range (n + 1), g k x • u (k + 1) := fun n x ↦ by
    simp [P]
  have hP_basis : ∀ m j : ℕ, P m (u (j + 1)) = if j < m + 1 then u (j + 1) else 0 := by
    intro m j
    rw [hP_apply]
    have hterm : ∀ k : ℕ, g k (u (j + 1)) • u (k + 1) = if k = j then u (j + 1) else 0 := by
      intro k
      rw [hg_succ k j]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range]
  have hP_comp : ∀ m n : ℕ, (P m).comp (P n) = P (min m n) := by
    intro m n
    ext x
    rw [ContinuousLinearMap.comp_apply, hP_apply n x, map_sum]
    simp_rw [map_smul, hP_basis m, smul_ite, smul_zero]
    have hfilt : ∑ k ∈ Finset.range (n + 1), (if k < m + 1 then g k x • u (k + 1) else 0) =
        ∑ k ∈ (Finset.range (n + 1)).filter (· < m + 1), g k x • u (k + 1) := by
      rw [Finset.sum_filter]
    rw [hfilt, hP_apply (min m n) x]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hu_ne_zero : ∀ k : ℕ, u k ≠ 0 := by
    intro k hk
    have hS0 : uS k = 0 := Subtype.ext hk
    have h1 : ZeroAtInftyContinuousMap.single k (1 : 𝕜) = 0 := by
      calc ZeroAtInftyContinuousMap.single k (1 : 𝕜)
          = e (uS k) := (e.apply_symm_apply _).symm
        _ = e 0 := by rw [hS0]
        _ = 0 := map_zero e
    rw [ZeroAtInftyContinuousMap.single_eq_zero_iff] at h1
    exact one_ne_zero h1
  have hP_lt : ∀ {m n : ℕ}, m < n → P m ≠ P n := by
    intro m n hmn heq
    have h := DFunLike.congr_fun heq (u (n + 1))
    simp only [hP_basis, show ¬ n < m + 1 by omega, ↓reduceIte, Nat.lt_succ_self] at h
    exact hu_ne_zero (n + 1) h.symm
  have hP_seq : ContinuousLinearMap.IsIncreasingProjSeq P :=
    isIncreasingProjSeq_of_comp_eq_min hP_comp hP_lt
  let C_e : ℝ := 2 * ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖
  have hC_e : 0 ≤ C_e := by positivity
  have hP_bdd : BddAbove (Set.range fun n ↦ ‖P n‖) := by
    refine ⟨‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] S)‖ * C_e, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let α : C₀(ℕ, 𝕜) := ∑ k ∈ Finset.range (n + 1),
      ZeroAtInftyContinuousMap.single (k + 1) (g k x)
    have hPx_eq : P n x = (e.symm α : X) := by
      rw [hP_apply]
      have hsum : ∑ k ∈ Finset.range (n + 1), g k x • uS (k + 1) = e.symm α := by
        dsimp only [α, uS]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← map_smul, ZeroAtInftyContinuousMap.smul_single_one]
      have hcoe := congrArg S.subtype hsum
      simpa only [map_sum, map_smul, Submodule.coe_subtype, u] using hcoe
    have hα_norm : ‖α‖ ≤ C_e * ‖x‖ := by
      rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
      intro j
      dsimp only [α]
      rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      cases j with
      | zero =>
        have h0 : ∑ k ∈ Finset.range (n + 1),
            ZeroAtInftyContinuousMap.single (k + 1) (g k x) 0 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ ZeroAtInftyContinuousMap.single_eq_of_ne (by omega) _
        rw [h0, norm_zero]
        positivity
      | succ m =>
        have hm : ∀ k : ℕ, ZeroAtInftyContinuousMap.single (k + 1) (g k x) (m + 1) =
            if k = m then g k x else 0 := fun k ↦ by
          rw [ZeroAtInftyContinuousMap.single_apply]
          by_cases hkm : k = m
          · subst hkm; simp
          · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Nat.succ.inj heq).symm hkm),
              ite_eq_right_iff.mpr (fun heq ↦ absurd heq hkm)]
        simp_rw [hm]
        simp only [Finset.sum_ite_eq', Finset.mem_range]
        split_ifs
        · exact (g m).le_opNorm x |>.trans
            (mul_le_mul_of_nonneg_right (hg_norm m) (norm_nonneg x))
        · rw [norm_zero]; positivity
    rw [hPx_eq]
    calc ‖(e.symm α : X)‖ = ‖e.symm α‖ := rfl
      _ ≤ ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] S)‖ * ‖α‖ :=
          (e.symm : C₀(ℕ, 𝕜) →L[𝕜] S).le_opNorm α
      _ ≤ ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] S)‖ * (C_e * ‖x‖) :=
          mul_le_mul_of_nonneg_left hα_norm (norm_nonneg _)
      _ = ‖(e.symm : C₀(ℕ, 𝕜) →L[𝕜] S)‖ * C_e * ‖x‖ := by ring
  have hP_u0 : ∀ n : ℕ, P n (u 0) = ∑ k ∈ Finset.range (n + 1), u (k + 1) := fun n ↦ by
    rw [hP_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hg_zero k, one_smul]
  have he_pos : 0 < ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖ := by
    by_contra hle
    have h0 : ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have h1 : ‖(e : S →L[𝕜] C₀(ℕ, 𝕜)) (uS 0)‖ ≤ 0 * ‖uS 0‖ := by
      simpa only [h0] using (e : S →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm (uS 0)
    have h2 : (e : S →L[𝕜] C₀(ℕ, 𝕜)) (uS 0) = ZeroAtInftyContinuousMap.single 0 (1 : 𝕜) :=
      e.apply_symm_apply _
    rw [h2, ZeroAtInftyContinuousMap.norm_single, norm_one, zero_mul] at h1
    linarith
  have hP_gap : ∀ n : ℕ, ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖⁻¹ ≤ ‖P (n + 1) (u 0) - P n (u 0)‖ := by
    intro n
    rw [hP_u0 (n + 1), hP_u0 n, Finset.sum_range_succ, add_sub_cancel_left]
    have h1 : (1 : ℝ) ≤ ‖(e : S →L[𝕜] C₀(ℕ, 𝕜))‖ * ‖u (n + 2)‖ := by
      have hle := (e : S →L[𝕜] C₀(ℕ, 𝕜)).le_opNorm (uS (n + 2))
      have h2 : (e : S →L[𝕜] C₀(ℕ, 𝕜)) (uS (n + 2)) =
          ZeroAtInftyContinuousMap.single (n + 2) (1 : 𝕜) :=
        e.apply_symm_apply _
      rw [h2, ZeroAtInftyContinuousMap.norm_single, norm_one] at hle
      exact hle
    simpa only [mul_one] using (inv_mul_le_iff₀ he_pos).mpr h1
  have hP_not : ∃ x : X, ¬ ∃ y : X, Tendsto (fun n ↦ P n x) atTop (𝓝 y) :=
    ⟨u 0, not_exists_tendsto_of_norm_sub_succ_ge (inv_pos.mpr he_pos) hP_gap⟩
  exact exists_wellBounded_not_typeB_of_increasingProjSeq_not_tendsto hP_seq hP_bdd hP_not

end C0Subspace

section SchauderBasisCriteria

private lemma exists_sotDivergentProjSeq_of_not_isBoundedlyComplete
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : SchauderBasis 𝕜 Y) (hnb : ¬ b.IsBoundedlyComplete) :
    ∃ P : ℕ → Y →L[𝕜] Y, ContinuousLinearMap.IsIncreasingProjSeq P ∧
      BddAbove (Set.range fun n ↦ ‖P n‖) ∧
      ∃ y : Y, ¬ ∃ w : Y, Tendsto (fun n ↦ P n y) atTop (𝓝 w) := by
  rw [b.isBoundedlyComplete_iff] at hnb
  push Not at hnb
  obtain ⟨a, ⟨M₀, hM₀⟩, hno⟩ := hnb
  let M : ℝ := max M₀ 0
  let u : ℕ → Y := fun m ↦ ∑ i ∈ Finset.range m, a i • b i
  have hu_bdd : ∀ m : ℕ, ‖u m‖ ≤ M := fun m ↦
    (hM₀ (Set.mem_range_self m)).trans (le_max_left _ _)
  have hnot_cauchy : ¬ CauchySeq u := by
    intro hcauchy
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    obtain ⟨i, hi⟩ := hno y
    apply hi
    have h1 : Tendsto (fun m ↦ b.coord i (u m)) atTop (𝓝 (b.coord i y)) :=
      (b.coord i).continuous.continuousAt.tendsto.comp hy
    have h2 : Tendsto (fun m ↦ b.coord i (u m)) atTop (𝓝 (a i)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i + 1, fun m hm ↦
        (b.coord_sum a (Finset.mem_range.mpr (by omega))).symm⟩)
    exact tendsto_nhds_unique h1 h2
  rw [Metric.cauchySeq_iff] at hnot_cauchy
  push Not at hnot_cauchy
  obtain ⟨ε, hε, hnot_c⟩ := hnot_cauchy
  have hstep : ∀ N : ℕ, ∃ r : ℕ, N < r ∧ ε / 2 ≤ ‖u r - u N‖ := by
    intro N
    obtain ⟨p, hp, q, hq, hpq⟩ := hnot_c N
    have htri : ε ≤ dist (u p) (u N) + dist (u q) (u N) := by
      have := dist_triangle (u p) (u N) (u q)
      rw [dist_comm (u N) (u q)] at this
      exact hpq.trans this
    rcases le_or_gt (ε / 2) (dist (u p) (u N)) with hdp | hdp
    · refine ⟨p, lt_of_le_of_ne hp (fun hpeq ↦ ?_), by rwa [dist_eq_norm] at hdp⟩
      rw [← hpeq, dist_self] at hdp
      linarith
    · have hdq : ε / 2 ≤ dist (u q) (u N) := by linarith
      refine ⟨q, lt_of_le_of_ne hq (fun hqeq ↦ ?_), by rwa [dist_eq_norm] at hdq⟩
      rw [← hqeq, dist_self] at hdq
      linarith
  let m : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (hstep prev).choose)
  have hm0 : m 0 = 0 := rfl
  have hm_lt_succ : ∀ k : ℕ, m k < m (k + 1) := fun k ↦ (hstep (m k)).choose_spec.1
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ hm_lt_succ
  have hm_mono : Monotone m := fun _ _ h ↦ hm_strict.le_iff_le.mpr h
  let z : ℕ → Y := fun k ↦ u (m (k + 1)) - u (m k)
  have hz_gap : ∀ k : ℕ, ε / 2 ≤ ‖z k‖ := fun k ↦ (hstep (m k)).choose_spec.2
  have hz0_eq : z 0 = u (m 1) := by simp [z, u, hm0]
  have hz0_norm : ‖u (m 1)‖ ≠ 0 := by
    have h1 : ε / 2 ≤ ‖u (m 1)‖ := by simpa only [hz0_eq] using hz_gap 0
    linarith
  obtain ⟨f', _, hf'val⟩ := exists_dual_vector 𝕜 (u (m 1)) hz0_norm
  have hcast_ne : (‖u (m 1)‖ : 𝕜) ≠ 0 := by
    simpa [RCLike.ofReal_eq_zero] using hz0_norm
  let f₀ : StrongDual 𝕜 Y := (‖u (m 1)‖ : 𝕜)⁻¹ • f'
  have hf₀_val : f₀ (u (m 1)) = 1 := by
    simp only [f₀, smul_apply, smul_eq_mul, hf'val]
    exact inv_mul_cancel₀ hcast_ne
  have hproj_u : ∀ p q : ℕ, b.proj p (u q) = u (min p q) := by
    intro p q
    dsimp only [u]
    rw [map_sum]
    simp_rw [map_smul, b.proj_apply_basis_mem, smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  let S_proj : ℕ → Y →L[𝕜] Y := fun j ↦ b.proj (m j)
  have hS_comp : ∀ j r : ℕ, (S_proj j).comp (S_proj r) = S_proj (min j r) := fun j r ↦ by
    ext y
    dsimp only [S_proj]
    rw [ContinuousLinearMap.comp_apply, b.proj_comp]
    rcases le_or_gt j r with hjr | hrj
    · rw [min_eq_left hjr, min_eq_left (hm_mono hjr)]
    · rw [min_eq_right hrj.le, min_eq_right (hm_mono hrj.le)]
  have hS_u : ∀ j r : ℕ, S_proj j (u (m r)) = u (m (min j r)) := fun j r ↦ by
    dsimp only [S_proj]
    rw [hproj_u, hm_mono.map_min]
  let R : ℕ → Y →L[𝕜] Y := fun n ↦ S_proj (n + 2) - S_proj 1
  let W : ℕ → Y := fun n ↦ u (m (n + 2)) - u (m 1)
  let g₀ : StrongDual 𝕜 Y := f₀.comp (S_proj 1)
  let P : ℕ → Y →L[𝕜] Y := fun n ↦ R n + g₀.smulRight (W n)
  have hR_comp : ∀ k l : ℕ, (R k).comp (R l) = R (min k l) := fun k l ↦ by
    dsimp only [R]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hS_comp]
    have h1 : min (k + 2) (l + 2) = min k l + 2 := by omega
    have h2 : min (k + 2) 1 = 1 := by omega
    have h3 : min 1 (l + 2) = 1 := by omega
    rw [h1, h2, h3, min_self]
    abel
  have hR_W : ∀ k l : ℕ, R k (W l) = W (min k l) := fun k l ↦ by
    dsimp only [R, W]
    simp only [sub_apply, map_sub, hS_u]
    have h1 : min (k + 2) (l + 2) = min k l + 2 := by omega
    have h2 : min (k + 2) 1 = 1 := by omega
    have h3 : min 1 (l + 2) = 1 := by omega
    rw [h1, h2, h3, min_self]
    abel
  have hg₀_R : ∀ l : ℕ, g₀.comp (R l) = 0 := fun l ↦ by
    ext y
    dsimp only [g₀, R]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sub_apply, zero_apply]
    have h1 : S_proj 1 (S_proj (l + 2) y) = S_proj 1 y := by
      have := DFunLike.congr_fun (hS_comp 1 (l + 2)) y
      rw [show min 1 (l + 2) = 1 by omega] at this
      exact this
    have h2 : S_proj 1 (S_proj 1 y) = S_proj 1 y := by
      have := DFunLike.congr_fun (hS_comp 1 1) y
      rw [min_self] at this
      exact this
    rw [map_sub, h1, h2, sub_self, map_zero]
  have hg₀_W : ∀ l : ℕ, g₀ (W l) = 0 := fun l ↦ by
    dsimp only [g₀, W]
    rw [ContinuousLinearMap.comp_apply, map_sub, hS_u 1 (l + 2), hS_u 1 1]
    have hm1 : min 1 (l + 2) = 1 := by omega
    rw [hm1, min_self, sub_self, map_zero]
  have hP_comp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l) := fun k l ↦ by
    ext y
    dsimp only [P]
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    have hR : R k (R l y) = R (min k l) y := DFunLike.congr_fun (hR_comp k l) y
    have hgR : g₀ (R l y) = 0 := DFunLike.congr_fun (hg₀_R l) y
    rw [hR, hR_W k l, hgR, hg₀_W l, zero_smul, add_zero, add_zero]
  have hP_u1 : ∀ n : ℕ, P n (u (m 1)) = W n := fun n ↦ by
    dsimp only [P, R, g₀]
    rw [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hS_u (n + 2) 1, hS_u 1 1]
    have hm1 : min (n + 2) 1 = 1 := by omega
    rw [hm1, min_self, sub_self, zero_add, hf₀_val, one_smul]
  have hP_lt : ∀ {k l : ℕ}, k < l → P k ≠ P l := fun {k l} hkl heq ↦ by
    have hdiff := congrArg (fun A : Y →L[𝕜] Y ↦ (S_proj (k + 3) - S_proj (k + 2)) (A (u (m 1))))
      heq
    rw [hP_u1 k, hP_u1 l] at hdiff
    have hLHS : (S_proj (k + 3) - S_proj (k + 2)) (W k) = 0 := by
      dsimp only [W]
      simp only [sub_apply, map_sub, hS_u]
      have h1 : min (k + 3) (k + 2) = k + 2 := by omega
      have h2 : min (k + 3) 1 = 1 := by omega
      have h3 : min (k + 2) 1 = 1 := by omega
      rw [h1, h2, h3, min_self]
      abel
    have hRHS : (S_proj (k + 3) - S_proj (k + 2)) (W l) = z (k + 2) := by
      dsimp only [W, z]
      simp only [sub_apply, map_sub, hS_u]
      have h1 : min (k + 3) (l + 2) = k + 3 := by omega
      have h2 : min (k + 3) 1 = 1 := by omega
      have h3 : min (k + 2) (l + 2) = k + 2 := by omega
      have h4 : min (k + 2) 1 = 1 := by omega
      rw [h1, h2, h3, h4]
      abel
    rw [hLHS, hRHS] at hdiff
    have hge := hz_gap (k + 2)
    rw [← hdiff, norm_zero] at hge
    linarith
  have hP_seq : ContinuousLinearMap.IsIncreasingProjSeq P :=
    isIncreasingProjSeq_of_comp_eq_min hP_comp hP_lt
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  have hK0 : 0 ≤ K := (norm_nonneg (b.proj 0)).trans (hK 0)
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hP_bdd : BddAbove (Set.range fun n ↦ ‖P n‖) := by
    refine ⟨2 * K + ‖g₀‖ * (2 * M), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hRn : ‖R n‖ ≤ 2 * K := by
      refine (norm_sub_le (S_proj (n + 2)) (S_proj 1)).trans ?_
      linarith [hK (m (n + 2)), hK (m 1)]
    have hWn : ‖W n‖ ≤ 2 * M := by
      refine (norm_sub_le (u (m (n + 2))) (u (m 1))).trans ?_
      linarith [hu_bdd (m (n + 2)), hu_bdd (m 1)]
    refine (norm_add_le (R n) (g₀.smulRight (W n))).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact add_le_add hRn (mul_le_mul_of_nonneg_left hWn (norm_nonneg g₀))
  have hP_gap : ∀ n : ℕ, ε / 2 ≤ ‖P (n + 1) (u (m 1)) - P n (u (m 1))‖ := fun n ↦ by
    rw [hP_u1 (n + 1), hP_u1 n]
    have hsub : W (n + 1) - W n = z (n + 2) := by
      dsimp only [W, z]
      abel
    rw [hsub]
    exact hz_gap (n + 2)
  exact ⟨P, hP_seq, hP_bdd, u (m 1),
    not_exists_tendsto_of_norm_sub_succ_ge (half_pos hε) hP_gap⟩

private lemma exists_sotDivergentProjSeq_of_not_isShrinking
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : SchauderBasis 𝕜 Y) (hns : ¬ b.IsShrinking) :
    ∃ P : ℕ → Y →L[𝕜] Y, ContinuousLinearMap.IsIncreasingProjSeq P ∧
      BddAbove (Set.range fun n ↦ ‖P n‖) ∧
      ∃ y : Y, ¬ ∃ w : Y, Tendsto (fun n ↦ P n y) atTop (𝓝 w) := by
  let V : Submodule 𝕜 (StrongDual 𝕜 Y) :=
    (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure
  have hV_ne : V ≠ ⊤ := by
    intro htop
    exact hns (b.isShrinking_iff.mpr htop)
  have hf_exists : ∃ f : StrongDual 𝕜 Y, f ∉ V := by
    by_contra hall
    push Not at hall
    exact hV_ne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨f, hf⟩ := hf_exists
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (Submodule.isClosed_topologicalClosure _).isOpen_compl f hf
  have hdist_V : ∀ g ∈ V, δ ≤ ‖f - g‖ := fun g hg ↦ by
    by_contra hlt
    have hmem : g ∈ Metric.ball f δ := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact not_le.mp hlt
    exact hball hmem hg
  have hcomp_mem : ∀ m : ℕ, f.comp (b.proj m) ∈ V := fun m ↦ by
    rw [b.comp_proj_eq_sum f m]
    exact Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
  have hnorm_ge : ∀ m : ℕ, δ ≤ ‖f - f.comp (b.proj m)‖ :=
    fun m ↦ hdist_V _ (hcomp_mem m)
  obtain ⟨K, hK⟩ := b.exists_norm_proj_le
  have hK0 : 0 ≤ K := (norm_nonneg (b.proj 0)).trans (hK 0)
  have hstep : ∀ m₀ : ℕ, ∃ m₁ : ℕ, ∃ z : Y,
      m₀ < m₁ ∧ b.proj m₁ z = z ∧ b.proj m₀ z = 0 ∧ f z = 1 ∧ ‖z‖ ≤ 4 * K / δ := by
    intro m₀
    have hy_exists : ∃ y : Y, ‖y‖ ≤ 1 ∧ δ / 2 < ‖(f - f.comp (b.proj m₀)) y‖ := by
      by_contra hnone
      push Not at hnone
      have hle : ‖f - f.comp (b.proj m₀)‖ ≤ δ / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        by_cases hy0 : y = 0
        · subst hy0; simp
        · have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
          let y₁ : Y := (‖y‖ : 𝕜)⁻¹ • y
          have hy₁ : ‖y₁‖ ≤ 1 := by
            dsimp only [y₁]
            rw [norm_smul, norm_inv, norm_algebraMap', norm_norm, inv_mul_cancel₀ hy_norm]
          have h1 := hnone y₁ hy₁
          dsimp only [y₁] at h1
          rw [map_smul, norm_smul, norm_inv, norm_algebraMap', norm_norm] at h1
          have h2 : ‖(f - f.comp (b.proj m₀)) y‖ ≤ ‖y‖ * (δ / 2) :=
            (inv_mul_le_iff₀ (norm_pos_iff.mpr hy0)).mp h1
          linarith
      linarith [hnorm_ge m₀]
    obtain ⟨y, hy_norm, hy_big⟩ := hy_exists
    have htend : Tendsto (fun m ↦ ‖f (b.proj m y - b.proj m₀ y)‖) atTop
        (𝓝 ‖f (y - b.proj m₀ y)‖) :=
      ((f.continuous.continuousAt.tendsto.comp
        ((SchauderBasis.tendsto_proj b y).sub tendsto_const_nhds)).norm)
    have hlim_eq : ‖f (y - b.proj m₀ y)‖ = ‖(f - f.comp (b.proj m₀)) y‖ := by
      simp [map_sub]
    rw [hlim_eq] at htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (lt_mem_nhds hy_big))
    let m₁ : ℕ := max N (m₀ + 1)
    have hm_lt : m₀ < m₁ := by omega
    have hm_ge : N ≤ m₁ := le_max_left N (m₀ + 1)
    let x : Y := b.proj m₁ y - b.proj m₀ y
    have hx_big : δ / 2 < ‖f x‖ := hN m₁ hm_ge
    have hfx_ne : f x ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hx_big
      linarith
    let z : Y := (f x)⁻¹ • x
    refine ⟨m₁, z, hm_lt, ?_, ?_, ?_, ?_⟩
    · simp only [z, x, map_smul, map_sub, b.proj_comp, min_self, min_eq_right hm_lt.le]
    · simp only [z, x, map_smul, map_sub, b.proj_comp, min_eq_left hm_lt.le, min_self,
        sub_self, smul_zero]
    · dsimp only [z]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hfx_ne]
    · dsimp only [z, x]
      rw [norm_smul, norm_inv]
      have hinv : ‖f x‖⁻¹ ≤ 2 / δ := by
        have := inv_anti₀ (half_pos hδ) hx_big.le
        simpa [one_div, inv_div] using this
      have hx_le : ‖b.proj m₁ y - b.proj m₀ y‖ ≤ 2 * K := by
        calc ‖b.proj m₁ y - b.proj m₀ y‖
            ≤ ‖b.proj m₁ y‖ + ‖b.proj m₀ y‖ := norm_sub_le _ _
          _ ≤ ‖b.proj m₁‖ * ‖y‖ + ‖b.proj m₀‖ * ‖y‖ :=
              add_le_add ((b.proj m₁).le_opNorm y) ((b.proj m₀).le_opNorm y)
          _ ≤ K * 1 + K * 1 :=
              add_le_add (mul_le_mul (hK m₁) hy_norm (norm_nonneg y) hK0)
                (mul_le_mul (hK m₀) hy_norm (norm_nonneg y) hK0)
          _ = 2 * K := by ring
      calc ‖f x‖⁻¹ * ‖b.proj m₁ y - b.proj m₀ y‖
          ≤ (2 / δ) * (2 * K) := mul_le_mul hinv hx_le (norm_nonneg _) (by positivity)
        _ = 4 * K / δ := by ring
  let step_data (m₀ : ℕ) :
      Σ m₁ : ℕ, { z : Y // m₀ < m₁ ∧ b.proj m₁ z = z ∧ b.proj m₀ z = 0 ∧
        f z = 1 ∧ ‖z‖ ≤ 4 * K / δ } :=
    ⟨(hstep m₀).choose, (hstep m₀).choose_spec.choose, (hstep m₀).choose_spec.choose_spec⟩
  let r : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (step_data prev).1)
  let z : ℕ → Y := fun k ↦ (step_data (r k)).2.1
  have hr0 : r 0 = 0 := rfl
  have hr_succ : ∀ k : ℕ, r k < r (k + 1) := fun k ↦ (step_data (r k)).2.2.1
  have hr_strict : StrictMono r := strictMono_nat_of_lt_succ hr_succ
  have hr_mono : Monotone r := fun _ _ h ↦ hr_strict.le_iff_le.mpr h
  have hk_le_r : ∀ k : ℕ, k ≤ r k := fun k ↦ by
    induction k with
    | zero => simp [hr0]
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hr_succ k))
  have hz_hi : ∀ k : ℕ, b.proj (r (k + 1)) (z k) = z k := fun k ↦ (step_data (r k)).2.2.2.1
  have hz_lo : ∀ k : ℕ, b.proj (r k) (z k) = 0 := fun k ↦ (step_data (r k)).2.2.2.2.1
  have hfz : ∀ k : ℕ, f (z k) = 1 := fun k ↦ (step_data (r k)).2.2.2.2.2.1
  have hz_norm : ∀ k : ℕ, ‖z k‖ ≤ 4 * K / δ := fun k ↦ (step_data (r k)).2.2.2.2.2.2
  have hproj_z_le : ∀ {j k : ℕ}, j ≤ k → b.proj (r j) (z k) = 0 := fun {j k} hjk ↦ by
    have hrjk : r j ≤ r k := hr_mono hjk
    have h1 := b.proj_comp (r j) (r k) (z k)
    rw [min_eq_left hrjk, hz_lo k, map_zero] at h1
    exact h1.symm
  have hproj_z_gt : ∀ {j k : ℕ}, k < j → b.proj (r j) (z k) = z k := fun {j k} hkj ↦ by
    have hrkj : r (k + 1) ≤ r j := hr_mono hkj
    have h1 := b.proj_comp (r j) (r (k + 1)) (z k)
    rw [min_eq_right hrkj, hz_hi k] at h1
    exact h1
  let S_proj : ℕ → Y →L[𝕜] Y := fun n ↦ b.proj (r (n + 1))
  let Q : ℕ → Y →L[𝕜] Y := fun n ↦
    S_proj n - (f.comp (S_proj n)).smulRight (z (n + 1))
  have hS_comp : ∀ k l : ℕ, (S_proj k).comp (S_proj l) = S_proj (min k l) := fun k l ↦ by
    ext y
    dsimp only [S_proj]
    rw [ContinuousLinearMap.comp_apply, b.proj_comp]
    rcases le_or_gt k l with hkl | hlk
    · rw [min_eq_left hkl, min_eq_left (hr_mono (Nat.succ_le_succ hkl))]
    · rw [min_eq_right hlk.le, min_eq_right (hr_mono (Nat.succ_le_succ hlk.le))]
  have hQ_comp : ∀ k l : ℕ, (Q k).comp (Q l) = Q (min k l) := fun k l ↦ by
    ext y
    rcases le_or_gt k l with hkl | hlk
    · have hmin : min k l = k := min_eq_left hkl
      have hSkSl : S_proj k (S_proj l y) = S_proj k y := by
        simpa [hmin] using DFunLike.congr_fun (hS_comp k l) y
      have hSkz : S_proj k (z (l + 1)) = 0 :=
        hproj_z_le (Nat.succ_le_succ hkl)
      dsimp only [Q]
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul]
      rw [hmin, hSkSl, hSkz, map_zero, zero_smul, sub_self, smul_zero, sub_zero]
    · have hmin : min k l = l := min_eq_right hlk.le
      have hSkSl : S_proj k (S_proj l y) = S_proj l y := by
        simpa [hmin] using DFunLike.congr_fun (hS_comp k l) y
      have hSkz : S_proj k (z (l + 1)) = z (l + 1) :=
        hproj_z_gt (Nat.succ_lt_succ hlk)
      have hSQ : S_proj k (Q l y) = Q l y := by
        dsimp only [Q]
        rw [sub_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul, hSkSl, hSkz]
      have hfQ : f (Q l y) = 0 := by
        dsimp only [Q]
        rw [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          map_sub, map_smul, hfz (l + 1), smul_eq_mul, mul_one, sub_self]
      rw [ContinuousLinearMap.comp_apply, hmin]
      calc Q k (Q l y)
          = S_proj k (Q l y) - f (S_proj k (Q l y)) • z (k + 1) := by
              change (S_proj k - (f.comp (S_proj k)).smulRight (z (k + 1))) (Q l y) = _
              rw [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
        _ = Q l y - f (Q l y) • z (k + 1) := by rw [hSQ]
        _ = Q l y := by rw [hfQ, zero_smul, sub_zero]
  have hQ_z0 : ∀ n : ℕ, Q n (z 0) = z 0 - z (n + 1) := fun n ↦ by
    dsimp only [Q, S_proj]
    rw [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      hproj_z_gt (Nat.zero_lt_succ n), hfz 0, one_smul]
  have hQ_lt : ∀ {k l : ℕ}, k < l → Q k ≠ Q l := fun {k l} hkl heq ↦ by
    have hdiff := congrArg (fun A : Y →L[𝕜] Y ↦ b.proj (r (k + 2)) (A (z 0))) heq
    rw [hQ_z0 k, hQ_z0 l, map_sub, map_sub, hproj_z_gt (Nat.lt_succ_self (k + 1)),
      hproj_z_le (Nat.succ_le_succ hkl), sub_zero] at hdiff
    have hzk : z (k + 1) = 0 := by
      have := congrArg (fun u : Y ↦ b.proj (r (k + 2)) (z 0) - u) hdiff
      have h1 : b.proj (r (k + 2)) (z 0) = z 0 := hproj_z_gt (Nat.zero_lt_succ (k + 1))
      rw [h1] at this
      have hz_eq : z (k + 1) = 0 := by
        have hsub : z 0 - (z 0 - z (k + 1)) = z 0 - z 0 := this
        abel_nf at hsub
        exact hsub
      exact hz_eq
    have hf1 := hfz (k + 1)
    rw [hzk, map_zero] at hf1
    exact zero_ne_one hf1
  have hQ_seq : ContinuousLinearMap.IsIncreasingProjSeq Q :=
    isIncreasingProjSeq_of_comp_eq_min hQ_comp hQ_lt
  have hQ_bdd : BddAbove (Set.range fun n ↦ ‖Q n‖) := by
    refine ⟨K + ‖f‖ * K * (4 * K / δ), ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (norm_sub_le (S_proj n) ((f.comp (S_proj n)).smulRight (z (n + 1)))).trans ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have h1 : ‖S_proj n‖ ≤ K := hK (r (n + 1))
    have h2 : ‖f.comp (S_proj n)‖ * ‖z (n + 1)‖ ≤ ‖f‖ * K * (4 * K / δ) :=
      mul_le_mul
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg f)))
        (hz_norm (n + 1)) (norm_nonneg _) (by positivity)
    exact add_le_add h1 h2
  have hQ_not : ¬ ∃ w : Y, Tendsto (fun n ↦ Q n (z 0)) atTop (𝓝 w) := by
    rintro ⟨w, hw⟩
    let v : Y := z 0 - w
    have hv_tend : Tendsto (fun n ↦ z (n + 1)) atTop (𝓝 v) := by
      have hsub : (fun n ↦ z (n + 1)) = fun n ↦ z 0 - Q n (z 0) := by
        ext n
        rw [hQ_z0 n]
        abel
      rw [hsub]
      exact tendsto_const_nhds.sub hw
    have hfv : f v = 1 := by
      have hf_tend : Tendsto (fun n ↦ f (z (n + 1))) atTop (𝓝 (f v)) :=
        f.continuous.continuousAt.tendsto.comp hv_tend
      have hconst : Tendsto (fun n ↦ f (z (n + 1))) atTop (𝓝 (1 : 𝕜)) :=
        tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hfz (n + 1)).symm)
      exact tendsto_nhds_unique hf_tend hconst
    have hv_coord : ∀ i : ℕ, b.coord i v = 0 := fun i ↦ by
      have hc_tend : Tendsto (fun n ↦ b.coord i (z (n + 1))) atTop (𝓝 (b.coord i v)) :=
        (b.coord i).continuous.continuousAt.tendsto.comp hv_tend
      have hc_zero : Tendsto (fun n ↦ b.coord i (z (n + 1))) atTop (𝓝 (0 : 𝕜)) := by
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i, fun n hn ↦ ?_⟩)
        have hi_lt : i < r (n + 1) := lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
          (hk_le_r (n + 1)))
        have hsum : b.coord i (b.proj (r (n + 1)) (z (n + 1))) = b.coord i (z (n + 1)) := by
          rw [b.proj_apply]
          exact b.coord_sum (fun j ↦ b.coord j (z (n + 1))) (Finset.mem_range.mpr hi_lt)
        have hzero : b.coord i (z (n + 1)) = 0 := by
          calc b.coord i (z (n + 1))
              = b.coord i (b.proj (r (n + 1)) (z (n + 1))) := hsum.symm
            _ = b.coord i 0 := by rw [hz_lo (n + 1)]
            _ = 0 := map_zero _
        exact hzero.symm
      exact tendsto_nhds_unique hc_tend hc_zero
    have hv0 : v = 0 := by
      have hproj0 : ∀ m : ℕ, b.proj m v = 0 := fun m ↦ by
        simp [b.proj_apply, hv_coord]
      have ht := SchauderBasis.tendsto_proj b v
      simp_rw [hproj0] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    rw [hv0, map_zero] at hfv
    exact zero_ne_one hfv
  exact ⟨Q, hQ_seq, hQ_bdd, z 0, hQ_not⟩

/-- If a Banach space `X` contains a complemented non-reflexive closed subspace `S` with a
Schauder basis, then there exists a well-bounded operator on `X` that is not of type (B). -/
theorem exists_wellBounded_not_typeB_of_complemented_schauderBasis
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (S : Submodule 𝕜 X) (hcomp : S.ClosedComplemented)
    (hnrefl : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 S))
    (b : SchauderBasis 𝕜 S) :
    ∃ T : X →L[𝕜] X, T.IsWellBounded ∧ ¬ T.IsWellBoundedTypeB := by
  obtain ⟨π, hπ⟩ := hcomp
  have hS_closed : IsClosed (S : Set X) := by
    have heq : (S : Set X) = {x : X | S.subtypeL (π x) = x} := by
      ext x
      constructor
      · intro hx
        exact congrArg (fun y : S ↦ (y : X)) (hπ ⟨x, hx⟩)
      · intro hx
        rw [← hx]
        exact (π x).property
    rw [heq]
    exact isClosed_eq (S.subtypeL.continuous.comp π.continuous) continuous_id
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hnot_both : ¬ (b.IsShrinking ∧ b.IsBoundedlyComplete) := by
    rwa [← b.surjective_inclusionInDoubleDual_iff]
  rcases not_and_or.mp hnot_both with hns | hnb
  · obtain ⟨P_S, hP_S, hbdd, hnot⟩ := exists_sotDivergentProjSeq_of_not_isShrinking b hns
    exact exists_wellBounded_not_typeB_of_complemented_projSeq hS_closed π hπ hP_S hbdd hnot
  · obtain ⟨P_S, hP_S, hbdd, hnot⟩ :=
      exists_sotDivergentProjSeq_of_not_isBoundedlyComplete b hnb
    exact exists_wellBounded_not_typeB_of_complemented_projSeq hS_closed π hπ hP_S hbdd hnot

end SchauderBasisCriteria

end Papers.arxiv_2208_08633
