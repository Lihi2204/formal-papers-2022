module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07057.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Papers.arxiv_2202_07057.ClassicalDirection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Normalized Counterexample to Theorem 2.3 `(3) ==> (2)` and `(3) ==> (1)`

This module constructs the normalized 1-unconditional Schauder basis on the `ℓ¹`-sum of
finite-dimensional Euclidean spaces `X = (∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}`, demonstrating that
Theorem 2.3 `(3) ==> (2)` and `(3) ==> (1)` of P. G. Casazza,
*Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$* (`arXiv:2202.07057v1`,
`main.tex:195-205`) fail if the subsymmetry hypothesis on `b` is omitted, even for normalized
unconditional bases:
1. **Triangular enumeration (`tri`, `triEquiv`)**: partitions `ℕ` into contiguous intervals
   `I_k = [tri k, tri (k + 1))` of length `k + 1`.
2. **The space and basis (`ell2SumSpace`, `ell2SumBasis`)**: the natural normalized 1-unconditional
   Schauder basis of `X = (∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}`, proved normalized
   (`ell2SumBasis_isNormalized`).
3. **Dual uniform block complementation (`ell2SumBasis_hasDualUniformFinBlockComplemented`)**:
   both `ell2SumBasis 𝕜` and `(ell2SumBasis 𝕜).dualBasis` satisfy uniform `3`-complementation of
   all finitely supported unit-vector block bases, using orthogonal projections inside interior
   blocks and the at-most-2 straddling interval bound at block boundaries.
4. **Failure of uniform block equivalence and classical equivalence**:
   `ell2SumBasis_not_hasUniformFinBlockEquiv`, `ell2SumBasis_not_hasDualUniformFinBlockEquiv`, and
   `ell2SumBasis_not_isEquivalentToClassicalUnitBasis`.

## Main declarations

- `Papers.arxiv_2202_07057.tri`, `Papers.arxiv_2202_07057.triEquiv`
- `Papers.arxiv_2202_07057.ell2SumSpace`, `Papers.arxiv_2202_07057.ell2SumBasis`
- `Papers.arxiv_2202_07057.ell2SumBasis_isNormalized`
- `Papers.arxiv_2202_07057.ell2SumBasis_hasUniformFinBlockComplemented`
- `Papers.arxiv_2202_07057.ell2SumBasis_dualBasis_hasUniformFinBlockComplemented`
- `Papers.arxiv_2202_07057.ell2SumBasis_hasDualUniformFinBlockComplemented`
- `Papers.arxiv_2202_07057.ell2SumBasis_not_hasUniformFinBlockEquiv`
- `Papers.arxiv_2202_07057.ell2SumBasis_not_hasDualUniformFinBlockEquiv`
- `Papers.arxiv_2202_07057.ell2SumBasis_not_isEquivalentToClassicalUnitBasis`
-/

namespace Papers.arxiv_2202_07057

universe u

open Filter Topology
open scoped ZeroAtInfty lp ENNReal InnerProductSpace

public section

section TriangularEnumeration

/-- The `k`-th triangular number `k * (k + 1) / 2`. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

theorem tri_def (k : ℕ) : tri k = k * (k + 1) / 2 := by rfl

theorem tri_zero : tri 0 = 0 := by dsimp [tri]

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  dsimp only [tri]
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ zero_lt_two]

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [tri_succ]; omega

theorem lt_tri_succ (n : ℕ) : n < tri (n + 1) := by
  dsimp only [tri]
  have h : (n + 1) * 2 ≤ (n + 1) * (n + 1 + 1) := by nlinarith
  exact lt_of_lt_of_le (by omega) ((Nat.le_div_iff_mul_le zero_lt_two).mpr h)

private lemma exists_lt_tri_succ (n : ℕ) : ∃ k : ℕ, n < tri (k + 1) :=
  ⟨n, lt_tri_succ n⟩

private def triBlock (n : ℕ) : ℕ := Nat.find (exists_lt_tri_succ n)

private lemma tri_triBlock_le (n : ℕ) : tri (triBlock n) ≤ n := by
  dsimp only [triBlock]
  generalize hk : Nat.find (exists_lt_tri_succ n) = k
  cases k with
  | zero => simp [tri_zero]
  | succ k =>
    have hmin := Nat.find_min (exists_lt_tri_succ n) (m := k) (by rw [hk]; exact Nat.lt_succ_self k)
    exact not_lt.mp hmin

private lemma lt_tri_triBlock_succ (n : ℕ) : n < tri (triBlock n + 1) :=
  Nat.find_spec (exists_lt_tri_succ n)

private lemma triBlock_eq_iff {n k : ℕ} : triBlock n = k ↔ tri k ≤ n ∧ n < tri (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨tri_triBlock_le n, lt_tri_triBlock_succ n⟩
  · rintro ⟨hle, hlt⟩
    rcases lt_trichotomy (triBlock n) k with h1 | h1 | h1
    · have := tri_strictMono.monotone (Nat.succ_le_of_lt h1)
      linarith [lt_tri_triBlock_succ n]
    · exact h1
    · have := tri_strictMono.monotone (Nat.succ_le_of_lt h1)
      linarith [tri_triBlock_le n]

/-- Bijection `(Σ k : ℕ, Fin (k + 1)) ≃ ℕ` sending `⟨k, r⟩` to `k * (k + 1) / 2 + r`,
partitioning `ℕ` into contiguous intervals `[tri k, tri (k + 1))` of length `k + 1`. -/
def triEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ where
  toFun p := tri p.1 + p.2.1
  invFun n :=
    ⟨triBlock n, ⟨n - tri (triBlock n), by
      have h1 := tri_triBlock_le n
      have h2 := lt_tri_triBlock_succ n
      rw [tri_succ] at h2
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, r⟩
    have hk : triBlock (tri k + r.1) = k :=
      triBlock_eq_iff.mpr ⟨Nat.le_add_right _ _, by rw [tri_succ]; omega⟩
    dsimp only
    refine Sigma.ext hk ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr (by simp [hk])
  right_inv n := by
    simp only
    have := tri_triBlock_le n
    omega

@[simp]
theorem triEquiv_apply (k : ℕ) (r : Fin (k + 1)) :
    triEquiv ⟨k, r⟩ = tri k + r.1 := by
  dsimp [triEquiv]

theorem triEquiv_symm_fst_eq_iff {n k : ℕ} :
    (triEquiv.symm n).1 = k ↔ tri k ≤ n ∧ n < tri (k + 1) := by
  dsimp [triEquiv]
  exact triBlock_eq_iff

theorem tri_le_of_symm_fst_eq {n k : ℕ} (h : (triEquiv.symm n).1 = k) : tri k ≤ n :=
  (triEquiv_symm_fst_eq_iff.mp h).1

theorem lt_tri_succ_of_symm_fst_eq {n k : ℕ} (h : (triEquiv.symm n).1 = k) : n < tri (k + 1) :=
  (triEquiv_symm_fst_eq_iff.mp h).2

end TriangularEnumeration

section BasisConstruction

/-- The `ℓ¹`-sum of finite-dimensional Euclidean spaces `(∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}`. -/
abbrev ell2SumSpace (𝕜 : Type u) [RCLike 𝕜] : Type u :=
  ↥(lp (fun k : ℕ ↦ EuclideanSpace 𝕜 (Fin (k + 1))) 1)

private noncomputable def singleVec {𝕜 : Type u} [RCLike 𝕜] (k : ℕ) :
    EuclideanSpace 𝕜 (Fin (k + 1)) →L[𝕜] ell2SumSpace 𝕜 :=
  lp.singleContinuousLinearMap 𝕜 (fun j : ℕ ↦ EuclideanSpace 𝕜 (Fin (j + 1))) 1 k

private lemma singleVec_apply {𝕜 : Type u} [RCLike 𝕜] (k : ℕ)
    (y : EuclideanSpace 𝕜 (Fin (k + 1))) :
    singleVec k y = lp.single (E := fun j : ℕ ↦ EuclideanSpace 𝕜 (Fin (j + 1))) 1 k y :=
  rfl

private lemma norm_singleVec {𝕜 : Type u} [RCLike 𝕜] (k : ℕ)
    (y : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖singleVec k y‖ = ‖y‖ :=
  lp.norm_single (E := fun j : ℕ ↦ EuclideanSpace 𝕜 (Fin (j + 1))) (by norm_num) k y

private lemma sum_single_fin_eq {𝕜 : Type u} [RCLike 𝕜] {k : ℕ}
    (y : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ∑ r : Fin (k + 1), y r • EuclideanSpace.single r (1 : 𝕜) = y := by
  ext r'
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  rw [Finset.sum_eq_single r']
  · simp
  · intro r _ hrr'; simp [hrr'.symm]
  · intro hr'; exact absurd (Finset.mem_univ r') hr'

private lemma norm_sum_single_fin_le {𝕜 : Type u} [RCLike 𝕜] {k : ℕ}
    (y : EuclideanSpace 𝕜 (Fin (k + 1))) (S : Finset (Fin (k + 1))) :
    ‖∑ r ∈ S, y r • EuclideanSpace.single r (1 : 𝕜)‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun r' _ ↦ ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hr' : r' ∈ S
  · rw [Finset.sum_eq_single r']
    · simp
    · intro r _ hrr'; simp [hrr'.symm]
    · intro h; exact absurd hr' h
  · rw [Finset.sum_eq_zero fun r hr ↦ by
      have : r' ≠ r := fun h ↦ hr' (h ▸ hr)
      simp [this]]
    simp

/-- The natural normalized 1-unconditional Schauder basis on `ell2SumSpace 𝕜`. -/
noncomputable def ell2SumBasis (𝕜 : Type u) [RCLike 𝕜] :
    UnconditionalSchauderBasis ℕ 𝕜 (ell2SumSpace 𝕜) where
  basis n :=
    singleVec (triEquiv.symm n).1 (EuclideanSpace.single (triEquiv.symm n).2 (1 : 𝕜))
  coord n :=
    (EuclideanSpace.proj (triEquiv.symm n).2).comp
      (lp.evalCLM 𝕜 (fun k : ℕ ↦ EuclideanSpace 𝕜 (Fin (k + 1))) 1 (triEquiv.symm n).1)
  ortho i j := by
    simp only [singleVec_apply, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
      EuclideanSpace.coe_proj, lp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, PiLp.single_apply, ↓reduceIte]
    · have hne : triEquiv.symm i ≠ triEquiv.symm j := fun h ↦ hij (triEquiv.symm.injective h)
      rcases hpi : triEquiv.symm i with ⟨k₁, r₁⟩
      rcases hpj : triEquiv.symm j with ⟨k₂, r₂⟩
      rw [hpi, hpj] at hne
      by_cases h1 : k₂ = k₁
      · subst h1
        have h2 : r₁ ≠ r₂ := fun h2 ↦ hne (by subst h2; rfl)
        simp [h2.symm, hij]
      · simp [h1, hij]
  expansion x := by
    classical
    rw [← triEquiv.hasSum_iff]
    rw [HasSum]
    change Tendsto _ atTop (𝓝 x)
    have hfun : ((fun i ↦ ((EuclideanSpace.proj (triEquiv.symm i).2).comp
        (lp.evalCLM 𝕜 (fun k : ℕ ↦ EuclideanSpace 𝕜 (Fin (k + 1))) 1 (triEquiv.symm i).1)) x •
        singleVec (triEquiv.symm i).1 (EuclideanSpace.single (triEquiv.symm i).2 (1 : 𝕜))) ∘
        triEquiv) =
        fun p : Σ k : ℕ, Fin (k + 1) ↦
          (x p.1) p.2 • singleVec p.1 (EuclideanSpace.single p.2 (1 : 𝕜)) := by
      funext p
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    rw [hfun, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hx_single := (lp.hasSum_single (p := 1) ENNReal.one_ne_top x).tendsto_sum_nat
    have hx_norm := (lp.hasSum_norm_one x).tendsto_sum_nat
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_single (ε / 2) hε2
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hx_norm (ε / 2) hε2
    set N := max N₁ N₂
    let f : (Σ k : ℕ, Fin (k + 1)) → ell2SumSpace 𝕜 :=
      fun p ↦ (x p.1) p.2 • singleVec p.1 (EuclideanSpace.single p.2 (1 : 𝕜))
    let A₀ : Finset (Σ k : ℕ, Fin (k + 1)) :=
      (Finset.range N).sigma fun k ↦ Finset.univ
    refine ⟨A₀, fun A hA ↦ ?_⟩
    change dist (∑ p ∈ A, f p) x < ε
    rw [← Finset.sum_sdiff hA, add_comm (∑ p ∈ A \ A₀, f p)]
    have hA₀ : ∑ p ∈ A₀, f p = ∑ k ∈ Finset.range N, singleVec k (x k) := by
      dsimp only [A₀, f]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only
      simp_rw [← map_smul]
      rw [← map_sum (singleVec k), sum_single_fin_eq]
    have h1 : ‖∑ p ∈ A₀, f p - x‖ < ε / 2 := by
      rw [hA₀, ← dist_eq_norm]
      exact hN₁ N (le_max_left _ _)
    have h2 : ‖∑ p ∈ A \ A₀, f p‖ < ε / 2 := by
      let K : Finset ℕ := (A \ A₀).image Sigma.fst
      have hK_disj : Disjoint K (Finset.range N) := by
        rw [Finset.disjoint_left]
        intro k hk hkr
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sigma.mpr ⟨hkr, Finset.mem_univ _⟩)
      rw [← Finset.sum_fiberwise_of_maps_to (s := A \ A₀) (t := K) (g := Sigma.fst) (f := f)
        fun p hp ↦ Finset.mem_image_of_mem _ hp]
      have hterm : ∀ k ∈ K, ‖∑ p ∈ (A \ A₀).filter (fun p ↦ p.1 = k), f p‖ ≤ ‖x k‖ := by
        intro k _
        let S_k : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun r ↦ (⟨k, r⟩ : Σ j, Fin (j + 1)) ∈ A \ A₀
        have hsum_k : (∑ p ∈ (A \ A₀).filter (fun p ↦ p.1 = k), f p) =
            singleVec k (∑ r ∈ S_k, (x k) r • EuclideanSpace.single r (1 : 𝕜)) := by
          have hs : (∑ p ∈ (A \ A₀).filter (fun p ↦ p.1 = k), f p) =
              ∑ r ∈ S_k, f ⟨k, r⟩ := by
            refine Finset.sum_bij (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ p.2) ?_ ?_ ?_ ?_
            · intro p hp
              rcases p with ⟨k', r⟩
              have hk' : k' = k := (Finset.mem_filter.mp hp).2
              subst hk'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).1⟩
            · intro p₁ hp₁ p₂ hp₂ h
              rcases p₁ with ⟨k₁, r₁⟩; rcases p₂ with ⟨k₂, r₂⟩
              have hk₁ : k₁ = k := (Finset.mem_filter.mp hp₁).2
              have hk₂ : k₂ = k := (Finset.mem_filter.mp hp₂).2
              subst hk₁ hk₂; simp only at h; subst h; rfl
            · intro r hr
              exact ⟨⟨k, r⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩
            · intro p hp
              rcases p with ⟨k', r⟩
              have hk' : k' = k := (Finset.mem_filter.mp hp).2
              subst hk'; rfl
          rw [hs]
          dsimp only [f]
          simp_rw [← map_smul]
          rw [← map_sum (singleVec k)]
        rw [hsum_k, norm_singleVec]
        exact norm_sum_single_fin_le (x k) S_k
      have hK_sum : ∑ k ∈ K, ‖x k‖ < ε / 2 := by
        have hsum_all : ∑ k ∈ K ∪ Finset.range N, ‖x k‖ ≤ ‖x‖ := by
          rw [← (lp.hasSum_norm_one x).tsum_eq]
          exact (lp.hasSum_norm_one x).summable.sum_le_tsum (K ∪ Finset.range N)
            (fun _ _ ↦ norm_nonneg _)
        rw [Finset.sum_union hK_disj] at hsum_all
        have hN_lt := hN₂ N (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at hN_lt
        linarith
      exact (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt hK_sum)
    calc dist (∑ p ∈ A₀, f p + ∑ p ∈ A \ A₀, f p) x
        = ‖(∑ p ∈ A₀, f p - x) + ∑ p ∈ A \ A₀, f p‖ := by
          rw [dist_eq_norm, add_sub_right_comm]
      _ ≤ ‖∑ p ∈ A₀, f p - x‖ + ‖∑ p ∈ A \ A₀, f p‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

@[simp]
theorem ell2SumBasis_apply {𝕜 : Type u} [RCLike 𝕜] (n : ℕ) :
    ell2SumBasis 𝕜 n =
      lp.single 1 (triEquiv.symm n).1 (EuclideanSpace.single (triEquiv.symm n).2 (1 : 𝕜)) := by
  dsimp [ell2SumBasis, singleVec_apply, singleVec]

@[simp]
theorem ell2SumBasis_coord_apply {𝕜 : Type u} [RCLike 𝕜] (n : ℕ) (x : ell2SumSpace 𝕜) :
    (ell2SumBasis 𝕜).coord n x = x (triEquiv.symm n).1 (triEquiv.symm n).2 := by
  simp [ell2SumBasis]

/-- The basis `ell2SumBasis 𝕜` is normalized: every basis vector has norm `1`. -/
theorem ell2SumBasis_isNormalized (𝕜 : Type u) [RCLike 𝕜] :
    (ell2SumBasis 𝕜).IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff]
  intro n
  rw [ell2SumBasis_apply, lp.norm_single (E := fun j : ℕ ↦ EuclideanSpace 𝕜 (Fin (j + 1)))
    (by norm_num)]
  exact (EuclideanSpace.orthonormal_single
    (𝕜 := 𝕜) (ι := Fin ((triEquiv.symm n).1 + 1))).norm_eq_one _

end BasisConstruction

section BlockGeometryAndSeries

private def blkIco (m i : ℕ) : Finset ℕ := Finset.Ico (i * m) ((i + 1) * m)

private lemma mem_blkIco_iff_div {m i n : ℕ} (hm : 1 ≤ m) : n ∈ blkIco m i ↔ n / m = i := by
  simp only [blkIco, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hm0 : 0 < m := by omega
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm0).mpr h2))
      ((Nat.le_div_iff_mul_le hm0).mpr h1)
  · rintro rfl
    have hm0 : 0 < m := by omega
    exact ⟨Nat.div_mul_le_self n m,
      by rw [Nat.add_one_mul]; linarith [Nat.lt_div_mul_add hm0 (a := n)]⟩

private lemma mul_mem_blkIco {m i : ℕ} (hm : 1 ≤ m) : i * m ∈ blkIco m i := by
  simp only [blkIco, Finset.mem_Ico]
  exact ⟨le_rfl, by nlinarith⟩

private def blkIndices (m i : ℕ) : Finset ℕ :=
  (blkIco m i).image fun n ↦ (triEquiv.symm n).1

private lemma blkIndices_nonempty {m i : ℕ} (hm : 1 ≤ m) : (blkIndices m i).Nonempty :=
  ⟨(triEquiv.symm (i * m)).1, Finset.mem_image_of_mem _ (mul_mem_blkIco hm)⟩

private def isIntBlock (m i : ℕ) : Prop :=
  ∀ n ∈ blkIco m i, (triEquiv.symm n).1 = (triEquiv.symm (i * m)).1

private def intBlockIdx (m i : ℕ) : ℕ := (triEquiv.symm (i * m)).1

private lemma blkIndices_of_isIntBlock {m i : ℕ} (hm : 1 ≤ m) (hi : isIntBlock m i) :
    blkIndices m i = {intBlockIdx m i} := by
  ext k
  simp only [blkIndices, Finset.mem_image, Finset.mem_singleton, intBlockIdx]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hi n hn
  · rintro rfl
    exact ⟨i * m, mul_mem_blkIco hm, rfl⟩

private lemma intBlockIdx_lt_tri_succ {m i : ℕ} (hm : 1 ≤ m) :
    i < tri (intBlockIdx m i + 1) := by
  have h1 : i ≤ i * m := Nat.le_mul_of_pos_right i hm
  have h2 : i * m < tri (intBlockIdx m i + 1) := lt_tri_succ_of_symm_fst_eq (n := i * m) rfl
  exact lt_of_le_of_lt h1 h2

private lemma straddling_mem_blkIndices {m i k : ℕ} (hm : 1 ≤ m) (hstr : ¬ isIntBlock m i)
    (hk : k ∈ blkIndices m i) : i = tri k / m ∨ i = tri (k + 1) / m := by
  obtain ⟨n, hn, hnk⟩ := Finset.mem_image.mp hk
  have hn_lo : tri k ≤ n := tri_le_of_symm_fst_eq hnk
  have hn_hi : n < tri (k + 1) := lt_tri_succ_of_symm_fst_eq hnk
  dsimp only [isIntBlock] at hstr
  push Not at hstr
  obtain ⟨t, ht, htk⟩ := hstr
  have hex : ∃ u ∈ blkIco m i, (triEquiv.symm u).1 ≠ k := by
    by_cases him : (triEquiv.symm (i * m)).1 = k
    · exact ⟨t, ht, him ▸ htk⟩
    · exact ⟨i * m, mul_mem_blkIco hm, him⟩
  obtain ⟨u, hu, huk⟩ := hex
  have hu_out : u < tri k ∨ tri (k + 1) ≤ u := by
    by_contra hnot
    push Not at hnot
    exact huk (triEquiv_symm_fst_eq_iff.mpr hnot)
  have hn_ico := Finset.mem_Ico.mp hn
  have hu_ico := Finset.mem_Ico.mp hu
  rcases hu_out with hu_lo | hu_hi
  · left
    have hmem : tri k ∈ blkIco m i := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact ((mem_blkIco_iff_div hm).mp hmem).symm
  · right
    have hmem : tri (k + 1) ∈ blkIco m i := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact ((mem_blkIco_iff_div hm).mp hmem).symm

private lemma inner_eq_zero_of_disjoint_supp {𝕜 : Type u} [RCLike 𝕜] {k : ℕ}
    {u v : EuclideanSpace 𝕜 (Fin (k + 1))} (h : ∀ r, u r = 0 ∨ v r = 0) :
    ⟪u, v⟫_𝕜 = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases h r with hu | hv
  · simp [hu]
  · simp [hv]

private lemma norm_sum_ortho_proj_le {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} {k : ℕ}
    (S : Finset ι) (e : ι → EuclideanSpace 𝕜 (Fin (k + 1)))
    (he_norm : ∀ i ∈ S, e i = 0 ∨ ‖e i‖ = 1)
    (he_ortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪e i, e j⟫_𝕜 = 0)
    (y : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖∑ i ∈ S, ⟪e i, y⟫_𝕜 • e i‖ ≤ ‖y‖ := by
  let P : EuclideanSpace 𝕜 (Fin (k + 1)) := ∑ i ∈ S, ⟪e i, y⟫_𝕜 • e i
  change ‖P‖ ≤ ‖y‖
  by_cases hP : P = 0
  · rw [hP, norm_zero]; exact norm_nonneg _
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hPy : ⟪P, y⟫_𝕜 = ∑ i ∈ S, (‖⟪e i, y⟫_𝕜‖ : 𝕜) ^ 2 := by
    simp only [P, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
  have hPP : ⟪P, P⟫_𝕜 = ∑ i ∈ S, (‖⟪e i, y⟫_𝕜‖ : 𝕜) ^ 2 := by
    calc ⟪P, P⟫_𝕜
        = ∑ i ∈ S, star ⟪e i, y⟫_𝕜 * ∑ j ∈ S, ⟪e j, y⟫_𝕜 * ⟪e i, e j⟫_𝕜 := by
          dsimp only [P]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right]
      _ = ∑ i ∈ S, star ⟪e i, y⟫_𝕜 * (⟪e i, y⟫_𝕜 * (‖e i‖ : 𝕜) ^ 2) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · rw [inner_self_eq_norm_sq_to_K]
          · intro j hj hij
            rw [he_ortho i hi j hj hij.symm, mul_zero]
          · intro hi'; exact absurd hi hi'
      _ = ∑ i ∈ S, (‖⟪e i, y⟫_𝕜‖ : 𝕜) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases he_norm i hi with h0 | h1
          · simp [h0]
          · rw [h1, RCLike.ofReal_one, one_pow, mul_one, RCLike.star_def, RCLike.conj_mul]
  have hnorm_sq : (‖P‖ ^ 2 : ℝ) = ‖⟪P, y⟫_𝕜‖ := by
    have h1 : (‖P‖ : 𝕜) ^ 2 = ⟪P, y⟫_𝕜 := by
      rw [← hPy] at hPP
      simpa [inner_self_eq_norm_sq_to_K] using hPP
    have h2 := congrArg norm h1
    simpa [norm_pow, RCLike.norm_ofReal] using h2
  have hle : ‖P‖ ^ 2 ≤ ‖P‖ * ‖y‖ := hnorm_sq.symm ▸ norm_inner_le_norm P y
  nlinarith

private lemma blockSeries_summable_and_norm_le {𝕜 : Type u} [RCLike 𝕜] {m : ℕ} (hm : 1 ≤ m)
    (x : ell2SumSpace 𝕜) (h : ℕ → ell2SumSpace 𝕜)
    (h_int : ∀ i k, isIntBlock m i → intBlockIdx m i = k →
      ∃ e : EuclideanSpace 𝕜 (Fin (k + 1)),
        (e = 0 ∨ ‖e‖ = 1) ∧
        (∀ r, triEquiv ⟨k, r⟩ ∉ blkIco m i → e r = 0) ∧
        h i = singleVec k (⟪e, x k⟫_𝕜 • e))
    (h_str : ∀ i, ¬ isIntBlock m i → ‖h i‖ ≤ ∑ k ∈ blkIndices m i, ‖x k‖) :
    Summable h ∧ ‖∑' i, h i‖ ≤ 3 * ‖x‖ := by
  classical
  let hInt : ℕ → ell2SumSpace 𝕜 := fun i ↦ if isIntBlock m i then h i else 0
  let hStr : ℕ → ell2SumSpace 𝕜 := fun i ↦ if isIntBlock m i then 0 else h i
  have hh_eq : h = fun i ↦ hInt i + hStr i := by
    funext i
    dsimp only [hInt, hStr]
    split_ifs <;> simp
  let eOf (k i : ℕ) : EuclideanSpace 𝕜 (Fin (k + 1)) :=
    if hcond : isIntBlock m i ∧ intBlockIdx m i = k then
      Classical.choose (h_int i k hcond.1 hcond.2)
    else 0
  have heOf_norm : ∀ k i, eOf k i = 0 ∨ ‖eOf k i‖ = 1 := fun k i ↦ by
    dsimp only [eOf]
    split_ifs with hcond
    · exact (Classical.choose_spec (h_int i k hcond.1 hcond.2)).1
    · exact Or.inl rfl
  have heOf_supp : ∀ k i, isIntBlock m i → intBlockIdx m i = k →
      ∀ r, triEquiv ⟨k, r⟩ ∉ blkIco m i → eOf k i r = 0 := fun k i hi hik r hr ↦ by
    dsimp only [eOf]
    simp only [hi, hik, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (h_int i k hi hik)).2.1 r hr
  have hhInt_eq : ∀ k i, isIntBlock m i → intBlockIdx m i = k →
      hInt i = singleVec k (⟪eOf k i, x k⟫_𝕜 • eOf k i) := by
    intro k i hi hik
    dsimp only [hInt, eOf]
    simp only [hi, hik, and_self, ↓reduceIte, ↓reduceDIte]
    exact (Classical.choose_spec (h_int i k hi hik)).2.2
  let intAt (k : ℕ) : Finset ℕ :=
    (Finset.range (tri (k + 1))).filter fun i ↦ isIntBlock m i ∧ intBlockIdx m i = k
  let yFun : ∀ k : ℕ, EuclideanSpace 𝕜 (Fin (k + 1)) := fun k ↦
    ∑ i ∈ intAt k, ⟪eOf k i, x k⟫_𝕜 • eOf k i
  have hyFun_norm : ∀ k : ℕ, ‖yFun k‖ ≤ ‖x k‖ := fun k ↦ by
    refine norm_sum_ortho_proj_le (intAt k) (eOf k) (fun i _ ↦ heOf_norm k i) ?_ (x k)
    intro i hi j hj hij
    have hi_int : isIntBlock m i := (Finset.mem_filter.mp hi).2.1
    have hki : intBlockIdx m i = k := (Finset.mem_filter.mp hi).2.2
    have hj_int : isIntBlock m j := (Finset.mem_filter.mp hj).2.1
    have hkj : intBlockIdx m j = k := (Finset.mem_filter.mp hj).2.2
    refine inner_eq_zero_of_disjoint_supp fun r ↦ ?_
    by_cases hr : triEquiv ⟨k, r⟩ ∈ blkIco m i
    · right
      have hnot : triEquiv ⟨k, r⟩ ∉ blkIco m j := fun hrj ↦
        hij (((mem_blkIco_iff_div hm).mp hr).symm.trans ((mem_blkIco_iff_div hm).mp hrj))
      exact heOf_supp k j hj_int hkj r hnot
    · left
      exact heOf_supp k i hi_int hki r hr
  have hy_mem : Memℓp yFun 1 := (lp.memℓp x).mono' hyFun_norm
  let Y : ell2SumSpace 𝕜 := ⟨yFun, hy_mem⟩
  have hY_norm : ‖Y‖ ≤ ‖x‖ := by
    rw [← (lp.hasSum_norm_one Y).tsum_eq, ← (lp.hasSum_norm_one x).tsum_eq]
    exact Summable.tsum_le_tsum hyFun_norm
      (lp.hasSum_norm_one Y).summable (lp.hasSum_norm_one x).summable
  have hInt_hasSum : HasSum hInt Y := by
    rw [HasSum]
    change Tendsto _ atTop (𝓝 Y)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hY_single := (lp.hasSum_single (p := 1) ENNReal.one_ne_top Y).tendsto_sum_nat
    have hx_norm := (lp.hasSum_norm_one x).tendsto_sum_nat
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hY_single (ε / 2) hε2
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hx_norm (ε / 2) hε2
    set K₀ := max K₁ K₂
    let A₀ : Finset ℕ :=
      (Finset.range (tri K₀)).filter fun i ↦ isIntBlock m i ∧ intBlockIdx m i < K₀
    refine ⟨A₀, fun A hA ↦ ?_⟩
    rw [← Finset.sum_sdiff hA, add_comm (∑ i ∈ A \ A₀, hInt i)]
    have hA₀_eq : ∑ i ∈ A₀, hInt i = ∑ k ∈ Finset.range K₀, singleVec k (yFun k) := by
      have hmap : ∀ i ∈ A₀, intBlockIdx m i ∈ Finset.range K₀ := fun i hi ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
      rw [← Finset.sum_fiberwise_of_maps_to (s := A₀) (t := Finset.range K₀)
        (g := intBlockIdx m) (f := hInt) hmap]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < K₀ := Finset.mem_range.mp hk
      have hfilt : A₀.filter (fun i ↦ intBlockIdx m i = k) = intAt k := by
        ext i
        simp only [Finset.mem_filter, A₀, intAt, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hi, _⟩, hik⟩
          refine ⟨?_, hi, hik⟩
          rw [← hik]
          exact intBlockIdx_lt_tri_succ hm
        · rintro ⟨_, hi, hik⟩
          have htri : tri (k + 1) ≤ tri K₀ := tri_strictMono.monotone hk_lt
          exact ⟨⟨lt_of_lt_of_le (hik ▸ intBlockIdx_lt_tri_succ hm) htri, hi, hik ▸ hk_lt⟩, hik⟩
      rw [hfilt]
      dsimp only [yFun]
      rw [map_sum (singleVec k)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact hhInt_eq k i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    have h1 : ‖∑ i ∈ A₀, hInt i - Y‖ < ε / 2 := by
      rw [hA₀_eq, ← dist_eq_norm]
      exact hK₁ K₀ (le_max_left _ _)
    have h2 : ‖∑ i ∈ A \ A₀, hInt i‖ < ε / 2 := by
      let B_int : Finset ℕ := (A \ A₀).filter (fun i ↦ isIntBlock m i)
      have hsub_eq : ∑ i ∈ A \ A₀, hInt i = ∑ i ∈ B_int, hInt i := by
        rw [← Finset.sum_filter_add_sum_filter_not (A \ A₀) (isIntBlock m)]
        have hzero : ∑ i ∈ (A \ A₀).filter (fun i ↦ ¬ isIntBlock m i), hInt i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [hInt, (Finset.mem_filter.mp hi).2]
        rw [hzero, add_zero]
      rw [hsub_eq]
      let K : Finset ℕ := B_int.image (intBlockIdx m)
      have hK_disj : Disjoint K (Finset.range K₀) := by
        rw [Finset.disjoint_left]
        intro k hk hkr
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        have hi_sdiff := (Finset.mem_filter.mp hi).1
        have hi_int := (Finset.mem_filter.mp hi).2
        have hk_lt := Finset.mem_range.mp hkr
        have htri : tri (intBlockIdx m i + 1) ≤ tri K₀ := tri_strictMono.monotone hk_lt
        have hiA₀ : i ∈ A₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_of_lt_of_le (intBlockIdx_lt_tri_succ hm) htri), hi_int, hk_lt⟩
        exact (Finset.mem_sdiff.mp hi_sdiff).2 hiA₀
      rw [← Finset.sum_fiberwise_of_maps_to (s := B_int) (t := K) (g := intBlockIdx m) (f := hInt)
        fun i hi ↦ Finset.mem_image_of_mem _ hi]
      have hterm : ∀ k ∈ K, ‖∑ i ∈ B_int.filter (fun i ↦ intBlockIdx m i = k), hInt i‖ ≤ ‖x k‖ := by
        intro k _
        let S := B_int.filter (fun i ↦ intBlockIdx m i = k)
        have hsum_k : ∑ i ∈ S, hInt i = singleVec k (∑ i ∈ S, ⟪eOf k i, x k⟫_𝕜 • eOf k i) := by
          rw [map_sum (singleVec k)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_int : isIntBlock m i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hik : intBlockIdx m i = k := (Finset.mem_filter.mp hi).2
          exact hhInt_eq k i hi_int hik
        rw [hsum_k, norm_singleVec]
        refine norm_sum_ortho_proj_le S (eOf k) (fun i _ ↦ heOf_norm k i) ?_ (x k)
        intro i hi j hj hij
        have hi_int : isIntBlock m i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hj_int : isIntBlock m j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hki : intBlockIdx m i = k := (Finset.mem_filter.mp hi).2
        have hkj : intBlockIdx m j = k := (Finset.mem_filter.mp hj).2
        refine inner_eq_zero_of_disjoint_supp fun r ↦ ?_
        by_cases hr : triEquiv ⟨k, r⟩ ∈ blkIco m i
        · right
          have hnot : triEquiv ⟨k, r⟩ ∉ blkIco m j := fun hrj ↦
            hij (((mem_blkIco_iff_div hm).mp hr).symm.trans ((mem_blkIco_iff_div hm).mp hrj))
          exact heOf_supp k j hj_int hkj r hnot
        · left
          exact heOf_supp k i hi_int hki r hr
      have hK_sum : ∑ k ∈ K, ‖x k‖ < ε / 2 := by
        have hsum_all : ∑ k ∈ K ∪ Finset.range K₀, ‖x k‖ ≤ ‖x‖ := by
          rw [← (lp.hasSum_norm_one x).tsum_eq]
          exact (lp.hasSum_norm_one x).summable.sum_le_tsum (K ∪ Finset.range K₀)
            (fun _ _ ↦ norm_nonneg _)
        rw [Finset.sum_union hK_disj] at hsum_all
        have hK₀_lt := hK₂ K₀ (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at hK₀_lt
        linarith
      exact (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hterm).trans_lt hK_sum)
    calc dist (∑ i ∈ A₀, hInt i + ∑ i ∈ A \ A₀, hInt i) Y
        = ‖(∑ i ∈ A₀, hInt i - Y) + ∑ i ∈ A \ A₀, hInt i‖ := by
          rw [dist_eq_norm, add_sub_right_comm]
      _ ≤ ‖∑ i ∈ A₀, hInt i - Y‖ + ‖∑ i ∈ A \ A₀, hInt i‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hStr_sum_le : ∀ S : Finset ℕ, ∑ i ∈ S, ‖hStr i‖ ≤ 2 * ‖x‖ := by
    intro S
    let S' : Finset ℕ := S.filter (fun i ↦ ¬ isIntBlock m i)
    have hS_eq : ∑ i ∈ S, ‖hStr i‖ = ∑ i ∈ S', ‖h i‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i ↦ ¬ isIntBlock m i)]
      have hzero : ∑ i ∈ S.filter (fun i ↦ ¬ ¬ isIntBlock m i), ‖hStr i‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : isIntBlock m i := not_not.mp (Finset.mem_filter.mp hi).2
          simp [hStr, hi']
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hStr, (Finset.mem_filter.mp hi).2]
    rw [hS_eq]
    let K : Finset ℕ := S'.biUnion (blkIndices m)
    calc ∑ i ∈ S', ‖h i‖
        ≤ ∑ i ∈ S', ∑ k ∈ blkIndices m i, ‖x k‖ :=
          Finset.sum_le_sum fun i hi ↦ h_str i (Finset.mem_filter.mp hi).2
      _ = ∑ i ∈ S', ∑ k ∈ K, if k ∈ blkIndices m i then ‖x k‖ else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext k
          simp only [Finset.mem_filter]
          exact ⟨fun hk ↦ ⟨Finset.mem_biUnion.mpr ⟨i, hi, hk⟩, hk⟩, fun hk ↦ hk.2⟩
      _ = ∑ k ∈ K, ∑ i ∈ S', if k ∈ blkIndices m i then ‖x k‖ else 0 := Finset.sum_comm
      _ ≤ ∑ k ∈ K, 2 * ‖x k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hcard : (S'.filter (fun i ↦ k ∈ blkIndices m i)).card ≤
              ({tri k / m, tri (k + 1) / m} : Finset ℕ).card := by
            refine Finset.card_le_card fun i hi ↦ ?_
            have hi' := Finset.mem_filter.mp hi
            have hi_str : ¬ isIntBlock m i := (Finset.mem_filter.mp hi'.1).2
            have hk_mem : k ∈ blkIndices m i := hi'.2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact straddling_mem_blkIndices hm hi_str hk_mem
          have h2 : ({tri k / m, tri (k + 1) / m} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          exact_mod_cast hcard.trans h2
      _ = 2 * ∑ k ∈ K, ‖x k‖ := by rw [← Finset.mul_sum]
      _ ≤ 2 * ‖x‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← (lp.hasSum_norm_one x).tsum_eq]
          exact (lp.hasSum_norm_one x).summable.sum_le_tsum K (fun _ _ ↦ norm_nonneg _)
  have hStr_norm_summable : Summable (fun i ↦ ‖hStr i‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hStr_sum_le
  have hStr_summable : Summable hStr := hStr_norm_summable.of_norm
  have hInt_summable : Summable hInt := hInt_hasSum.summable
  have hh_summable : Summable h := by
    rw [hh_eq]
    exact hInt_summable.add hStr_summable
  refine ⟨hh_summable, ?_⟩
  have hsum_eq : ∑' i, h i = Y + ∑' i, hStr i := by
    rw [hh_eq, Summable.tsum_add hInt_summable hStr_summable, hInt_hasSum.tsum_eq]
  rw [hsum_eq]
  have hStr_norm : ‖∑' i, hStr i‖ ≤ 2 * ‖x‖ :=
    (norm_tsum_le_tsum_norm hStr_norm_summable).trans
      (hStr_norm_summable.tsum_le_of_sum_le hStr_sum_le)
  calc ‖Y + ∑' i, hStr i‖ ≤ ‖Y‖ + ‖∑' i, hStr i‖ := norm_add_le _ _
    _ ≤ ‖x‖ + 2 * ‖x‖ := add_le_add hY_norm hStr_norm
    _ = 3 * ‖x‖ := by ring

end BlockGeometryAndSeries

section Complementation

private lemma finBlockBasis_ell2Sum_coord_eq_zero_of_not_mem {𝕜 : Type u} [RCLike 𝕜]
    {m : ℕ} (_hm : 1 ≤ m) (coeff : ℕ → 𝕜) (i k : ℕ) (r : Fin (k + 1))
    (hr : triEquiv ⟨k, r⟩ ∉ blkIco m i) :
    (finBlockBasis (ell2SumBasis 𝕜) m coeff i k) r = 0 := by
  have hcoord : (finBlockBasis (ell2SumBasis 𝕜) m coeff i k) r =
      (ell2SumBasis 𝕜).coord (triEquiv ⟨k, r⟩) (finBlockBasis (ell2SumBasis 𝕜) m coeff i) := by
    rw [ell2SumBasis_coord_apply, Equiv.symm_apply_apply]
  rw [hcoord, finBlockBasis_apply, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [map_smul, (ell2SumBasis 𝕜).ortho]
  have hs_lt := Finset.mem_range.mp hs
  have hmem : i * m + s ∈ blkIco m i := by
    simp only [blkIco, Finset.mem_Ico]
    exact ⟨Nat.le_add_right _ _, by rw [Nat.add_one_mul]; omega⟩
  have hne : i * m + s ≠ triEquiv ⟨k, r⟩ := fun h ↦ hr (h ▸ hmem)
  simp only [Pi.single_apply]
  split_ifs with h
  · exact absurd h.symm hne
  · exact smul_zero _

private lemma finBlockBasis_ell2Sum_block_eq_zero_of_not_mem {𝕜 : Type u} [RCLike 𝕜]
    {m : ℕ} (_hm : 1 ≤ m) (coeff : ℕ → 𝕜) (i k : ℕ) (hk : k ∉ blkIndices m i) :
    finBlockBasis (ell2SumBasis 𝕜) m coeff i k = 0 := by
  ext r
  have hr : triEquiv ⟨k, r⟩ ∉ blkIco m i := fun hmem ↦
    hk (Finset.mem_image.mpr ⟨triEquiv ⟨k, r⟩, hmem, by rw [Equiv.symm_apply_apply]⟩)
  simpa using finBlockBasis_ell2Sum_coord_eq_zero_of_not_mem _hm coeff i k r hr

private lemma finBlockBasis_ell2Sum_ne_zero {𝕜 : Type u} [RCLike 𝕜] {m : ℕ} (_hm : 1 ≤ m)
    {coeff : ℕ → 𝕜} (hunit : ‖finBlockBasis (ell2SumBasis 𝕜) m coeff 0‖ = 1) (i : ℕ) :
    finBlockBasis (ell2SumBasis 𝕜) m coeff i ≠ 0 := by
  have h0_ne : finBlockBasis (ell2SumBasis 𝕜) m coeff 0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hunit; norm_num at hunit
  have hex : ∃ r₀ ∈ Finset.range m, coeff r₀ ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply h0_ne
    rw [finBlockBasis_zero_eq]
    exact Finset.sum_eq_zero fun r hr ↦ by simp [hnot r hr]
  obtain ⟨r₀, hr₀, hcr₀⟩ := hex
  intro hi0
  have hval : (ell2SumBasis 𝕜).coord (i * m + r₀) (finBlockBasis (ell2SumBasis 𝕜) m coeff i) =
      coeff r₀ := by
    rw [finBlockBasis_apply, map_sum, Finset.sum_eq_single r₀]
    · rw [map_smul, (ell2SumBasis 𝕜).ortho]
      simp only [Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    · intro s _ hsr
      have hne : i * m + s ≠ i * m + r₀ := by omega
      rw [map_smul, (ell2SumBasis 𝕜).ortho]
      simp only [Pi.single_apply]
      split_ifs with h
      · exact absurd h.symm hne
      · exact smul_zero _
    · intro hr₀'; exact absurd hr₀ hr₀'
  rw [hi0, map_zero] at hval
  exact hcr₀ hval.symm

private lemma norm_finBlockBasis_ell2Sum_eq_sum {𝕜 : Type u} [RCLike 𝕜] {m : ℕ} (hm : 1 ≤ m)
    (coeff : ℕ → 𝕜) (i : ℕ) :
    ‖finBlockBasis (ell2SumBasis 𝕜) m coeff i‖ =
      ∑ k ∈ blkIndices m i, ‖finBlockBasis (ell2SumBasis 𝕜) m coeff i k‖ := by
  rw [← (lp.hasSum_norm_one (finBlockBasis (ell2SumBasis 𝕜) m coeff i)).tsum_eq]
  exact tsum_eq_sum fun k hk ↦ by
    rw [finBlockBasis_ell2Sum_block_eq_zero_of_not_mem hm coeff i k hk, norm_zero]

/-- Every finitely supported unit-vector block basis of `ell2SumBasis 𝕜` is `3`-complemented
in `ell2SumSpace 𝕜`. -/
theorem ell2SumBasis_hasUniformFinBlockComplemented (𝕜 : Type u) [RCLike 𝕜] :
    HasUniformFinBlockComplemented (ell2SumBasis 𝕜) := by
  classical
  rw [hasUniformFinBlockComplemented_def]
  refine ⟨3, by norm_num, fun m coeff hm hunit ↦ ?_⟩
  rw [Submodule.isKComplemented_def]
  let b := ell2SumBasis 𝕜
  let U : ℕ → ell2SumSpace 𝕜 := finBlockBasis b m coeff
  have hU_ne : ∀ i, U i ≠ 0 := finBlockBasis_ell2Sum_ne_zero hm hunit
  have hU_pos : ∀ i, 0 < ‖U i‖ := fun i ↦ norm_pos_iff.mpr (hU_ne i)
  let evalK (k : ℕ) : ell2SumSpace 𝕜 →L[𝕜] EuclideanSpace 𝕜 (Fin (k + 1)) :=
    lp.evalCLM 𝕜 (fun j : ℕ ↦ EuclideanSpace 𝕜 (Fin (j + 1))) 1 k
  let fBlock (i k : ℕ) : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin (k + 1))) :=
    if U i k = 0 then 0
    else (RCLike.ofReal (K := 𝕜) (‖U i k‖⁻¹)) • innerSL 𝕜 (U i k)
  have hfBlock_norm : ∀ i k, ‖fBlock i k‖ ≤ 1 := fun i k ↦ by
    dsimp only [fBlock]
    split_ifs with h0
    · simp
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        innerSL_apply_norm]
      exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)).le
  have hfBlock_self : ∀ i k, fBlock i k (U i k) = RCLike.ofReal ‖U i k‖ := fun i k ↦ by
    dsimp only [fBlock]
    split_ifs with h0
    · simp [h0]
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0), one_mul]
  have hfBlock_other : ∀ i j k, j ≠ i → fBlock i k (U j k) = 0 := fun i j k hji ↦ by
    dsimp only [fBlock]
    split_ifs with h0
    · simp
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hinner : ⟪U i k, U j k⟫_𝕜 = 0 := by
        refine inner_eq_zero_of_disjoint_supp fun r ↦ ?_
        by_cases hr : triEquiv ⟨k, r⟩ ∈ blkIco m i
        · right
          have hrj : triEquiv ⟨k, r⟩ ∉ blkIco m j := fun hmem ↦
            hji (((mem_blkIco_iff_div hm).mp hmem).symm.trans ((mem_blkIco_iff_div hm).mp hr))
          exact finBlockBasis_ell2Sum_coord_eq_zero_of_not_mem hm coeff j k r hrj
        · left
          exact finBlockBasis_ell2Sum_coord_eq_zero_of_not_mem hm coeff i k r hr
      rw [hinner, mul_zero]
  let f (i : ℕ) : StrongDual 𝕜 (ell2SumSpace 𝕜) :=
    ∑ k ∈ blkIndices m i, (fBlock i k).comp (evalK k)
  let g (i : ℕ) : StrongDual 𝕜 (ell2SumSpace 𝕜) :=
    (RCLike.ofReal (K := 𝕜) (‖U i‖⁻¹)) • f i
  have hg_self : ∀ i, g i (U i) = 1 := fun i ↦ by
    have hf_eq : f i (U i) = RCLike.ofReal ‖U i‖ := by
      have hf_sum : f i (U i) = ∑ k ∈ blkIndices m i, fBlock i k (U i k) := by
        simp only [f, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
        rfl
      rw [hf_sum]
      simp_rw [hfBlock_self]
      change ∑ k ∈ blkIndices m i, algebraMap ℝ 𝕜 ‖U i k‖ = algebraMap ℝ 𝕜 ‖U i‖
      rw [← map_sum (algebraMap ℝ 𝕜)]
      congr 1
      exact (norm_finBlockBasis_ell2Sum_eq_sum hm coeff i).symm
    simp only [g, smul_apply, hf_eq, smul_eq_mul, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (hU_pos i).ne', RCLike.ofReal_one]
  have hg_other : ∀ i j, j ≠ i → g i (U j) = 0 := fun i j hji ↦ by
    simp only [g, f, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, evalK, lp.evalCLM_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun k _ ↦ hfBlock_other i j k hji, mul_zero]
  have hser : ∀ x : ell2SumSpace 𝕜,
      Summable (fun i ↦ g i x • U i) ∧ ‖∑' i, g i x • U i‖ ≤ 3 * ‖x‖ := by
    intro x
    refine blockSeries_summable_and_norm_le hm x (fun i ↦ g i x • U i) ?_ ?_
    · intro i k hi hik
      have hblk : blkIndices m i = {k} := hik ▸ blkIndices_of_isIntBlock hm hi
      have hU_eq : U i = singleVec k (U i k) := by
        refine lp.ext (funext fun k' ↦ ?_)
        by_cases hk' : k' = k
        · subst hk'; simp [singleVec_apply]
        · have hk'_not : k' ∉ blkIndices m i := by rw [hblk]; simp [hk']
          rw [finBlockBasis_ell2Sum_block_eq_zero_of_not_mem hm coeff i k' hk'_not]
          simp [singleVec_apply, Pi.single_eq_of_ne hk']
      have hU_norm : ‖U i‖ = ‖U i k‖ := by
        conv_lhs => rw [hU_eq, norm_singleVec]
      have hU_k_ne : U i k ≠ 0 := fun h0 ↦ hU_ne i (by rw [hU_eq, h0, map_zero])
      let e : EuclideanSpace 𝕜 (Fin (k + 1)) := (RCLike.ofReal (K := 𝕜) (‖U i k‖⁻¹)) • U i k
      refine ⟨e, Or.inr ?_, fun r hr ↦ ?_, ?_⟩
      · simp only [e, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU_k_ne)]
      · dsimp only [e]
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          finBlockBasis_ell2Sum_coord_eq_zero_of_not_mem hm coeff i k r hr, mul_zero]
      · have he_inner :
            ⟪e, x k⟫_𝕜 = (RCLike.ofReal (K := 𝕜) (‖U i k‖⁻¹)) * ⟪U i k, x k⟫_𝕜 := by
          dsimp only [e]
          rw [inner_smul_left, RCLike.conj_ofReal]
        have hg_eq : g i x = (RCLike.ofReal (K := 𝕜) (‖U i k‖⁻¹)) * ⟪e, x k⟫_𝕜 := by
          have hfi : f i x = fBlock i k (x k) := by simp [f, hblk, evalK]
          have hfblk :
              fBlock i k (x k) = (RCLike.ofReal (K := 𝕜) (‖U i k‖⁻¹)) * ⟪U i k, x k⟫_𝕜 := by
            simp [fBlock, hU_k_ne]
          simp only [g, smul_apply, hfi, hfblk, smul_eq_mul, hU_norm, he_inner]
        rw [hg_eq]
        nth_rw 2 [hU_eq]
        rw [← map_smul]
        congr 1
        conv_rhs => dsimp only [e]; rw [smul_smul, mul_comm]
    · intro i _
      calc ‖g i x • U i‖
          = ‖g i x‖ * ‖U i‖ := norm_smul _ _
        _ = ‖U i‖⁻¹ * ‖f i x‖ * ‖U i‖ := by
            simp only [g, smul_apply, norm_mul, smul_eq_mul,
              RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        _ = ‖f i x‖ := by
            rw [mul_right_comm, inv_mul_cancel₀ (hU_pos i).ne', one_mul]
        _ ≤ ∑ k ∈ blkIndices m i, ‖fBlock i k (x k)‖ := by
            simp only [f, FunLike.coe_sum, Finset.sum_apply,
              ContinuousLinearMap.comp_apply, evalK, lp.evalCLM_apply]
            exact norm_sum_le _ _
        _ ≤ ∑ k ∈ blkIndices m i, ‖x k‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact ((fBlock i k).le_opNorm (x k)).trans
              (mul_le_of_le_one_left (norm_nonneg _) (hfBlock_norm i k))
  let P_lin : ell2SumSpace 𝕜 →ₗ[𝕜] ell2SumSpace 𝕜 :=
    { toFun := fun x ↦ ∑' i, g i x • U i
      map_add' := fun x y ↦ by
        simp_rw [map_add, add_smul]
        exact (hser x).1.tsum_add (hser y).1
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_eq_mul, mul_smul]
        exact (hser x).1.tsum_const_smul c }
  let P : ell2SumSpace 𝕜 →L[𝕜] ell2SumSpace 𝕜 :=
    P_lin.mkContinuous 3 fun x ↦ (hser x).2
  have hP_norm : ‖P‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound P (by norm_num) fun x ↦ (hser x).2
  let M : Submodule 𝕜 (ell2SumSpace 𝕜) := (Submodule.span 𝕜 (Set.range U)).topologicalClosure
  have hP_mem : ∀ x, P x ∈ M := fun x ↦ by
    have hhas : HasSum (fun i ↦ g i x • U i) (P x) := (hser x).1.hasSum
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hhas ?_
    refine Filter.Eventually.of_forall fun S ↦ ?_
    exact Submodule.sum_mem M fun i _ ↦
      Submodule.smul_mem M _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span (Set.mem_range_self i)))
  have hP_U : ∀ j, P (U j) = U j := fun j ↦ by
    change ∑' i, g i (U j) • U i = U j
    rw [tsum_eq_single j]
    · simp [hg_self j]
    · intro i hij
      rw [hg_other i j hij.symm, zero_smul]
  have hP_fix : ∀ y ∈ M, P y = y := fun y hy ↦ by
    let E : Submodule 𝕜 (ell2SumSpace 𝕜) :=
      LinearMap.eqLocus P.toLinearMap (ContinuousLinearMap.id 𝕜 (ell2SumSpace 𝕜)).toLinearMap
    have hE : IsClosed (E : Set (ell2SumSpace 𝕜)) :=
      isClosed_eq P.continuous continuous_id
    have hle : M ≤ E := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hP_U j)) hE
    exact hle hy
  refine ⟨P, ?_, ContinuousLinearMap.ext (fun x ↦ hP_fix (P x) (hP_mem x)), hP_norm⟩
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hP_mem x, fun hy ↦ ⟨y, hP_fix y hy⟩⟩

/-- Every finitely supported unit-vector block basis of `(ell2SumBasis 𝕜).dualBasis` is
`3`-complemented in the dual basic sequence space. -/
theorem ell2SumBasis_dualBasis_hasUniformFinBlockComplemented (𝕜 : Type u) [RCLike 𝕜] :
    HasUniformFinBlockComplemented (ell2SumBasis 𝕜).dualBasis := by
  classical
  rw [hasUniformFinBlockComplemented_def]
  refine ⟨3, by norm_num, fun m coeff hm hunit ↦ ?_⟩
  rw [Submodule.isKComplemented_def]
  let b := ell2SumBasis 𝕜
  let D := (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure
  let U : ℕ → D := finBlockBasis b.dualBasis m coeff
  let U_dual : ℕ → StrongDual 𝕜 (ell2SumSpace 𝕜) := fun i ↦ (U i : StrongDual 𝕜 (ell2SumSpace 𝕜))
  have hU_dual_eq : ∀ i, U_dual i = ∑ s ∈ Finset.range m, coeff s • b.coord (i * m + s) := by
    intro i
    dsimp only [U_dual, U]
    rw [finBlockBasis_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Submodule.coe_smul, UnconditionalSchauderBasis.coe_dualBasis_apply]
  have hU_ne : ∀ i, U i ≠ 0 := by
    have h0_ne : U 0 ≠ 0 := by
      intro h0
      change ‖U 0‖ = 1 at hunit
      rw [h0, norm_zero] at hunit
      norm_num at hunit
    have hex : ∃ r₀ ∈ Finset.range m, coeff r₀ ≠ 0 := by
      by_contra hnot; push Not at hnot; apply h0_ne
      ext1; rw [Submodule.coe_zero]
      change U_dual 0 = 0
      rw [hU_dual_eq 0]
      exact Finset.sum_eq_zero fun r hr ↦ by simp [hnot r hr]
    obtain ⟨r₀, hr₀, hcr₀⟩ := hex
    intro i hi0
    have hval : U_dual i (b (i * m + r₀)) = coeff r₀ := by
      rw [hU_dual_eq i]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r₀]
      · simp [b.ortho]
      · intro s _ hsr
        have hne : i * m + s ≠ i * m + r₀ := by omega
        rw [b.ortho]
        simp only [Pi.single_apply]
        split_ifs with h
        · exact absurd h hne
        · exact mul_zero _
      · intro hr₀'; exact absurd hr₀ hr₀'
    have hi_dual : U_dual i = 0 := by simp [U_dual, hi0]
    rw [hi_dual, zero_apply] at hval
    exact hcr₀ hval.symm
  have hU_pos : ∀ i, 0 < ‖U_dual i‖ := fun i ↦ by
    have hne : U_dual i ≠ 0 := fun h ↦ hU_ne i (Subtype.ext h)
    exact norm_pos_iff.mpr hne
  let v (i k : ℕ) : EuclideanSpace 𝕜 (Fin (k + 1)) :=
    WithLp.toLp 2 fun r ↦ star (U_dual i (singleVec k (EuclideanSpace.single r (1 : 𝕜))))
  have hv_supp : ∀ i k r, triEquiv ⟨k, r⟩ ∉ blkIco m i → v i k r = 0 := by
    intro i k r hr
    dsimp only [v]
    have hsingle : singleVec k (EuclideanSpace.single r (1 : 𝕜)) = b (triEquiv ⟨k, r⟩) := by
      dsimp only [b]
      rw [ell2SumBasis_apply, singleVec_apply, Equiv.symm_apply_apply]
    rw [hsingle, hU_dual_eq i]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hsum0 : ∑ s ∈ Finset.range m, coeff s * b.coord (i * m + s) (b (triEquiv ⟨k, r⟩)) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs_lt := Finset.mem_range.mp hs
      have hmem : i * m + s ∈ blkIco m i := by
        simp only [blkIco, Finset.mem_Ico]
        exact ⟨Nat.le_add_right _ _, by rw [Nat.add_one_mul]; omega⟩
      have hne : i * m + s ≠ triEquiv ⟨k, r⟩ := fun h ↦ hr (h ▸ hmem)
      rw [b.ortho]
      simp only [Pi.single_apply]
      split_ifs with h
      · exact absurd h hne
      · exact mul_zero _
    rw [hsum0, star_zero]
  have hv_zero : ∀ i k, k ∉ blkIndices m i → v i k = 0 := fun i k hk ↦ by
    ext r
    have hr : triEquiv ⟨k, r⟩ ∉ blkIco m i := fun hmem ↦
      hk (Finset.mem_image.mpr ⟨triEquiv ⟨k, r⟩, hmem, by rw [Equiv.symm_apply_apply]⟩)
    simpa using hv_supp i k r hr
  have hU_single : ∀ i k (y : EuclideanSpace 𝕜 (Fin (k + 1))),
      U_dual i (singleVec k y) = ⟪v i k, y⟫_𝕜 := by
    intro i k y
    conv_lhs => rw [← sum_single_fin_eq y]
    rw [map_sum (singleVec k), map_sum (U_dual i)]
    simp only [map_smul, smul_eq_mul]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [v, inner]
  have hU_eval : ∀ i (x : ell2SumSpace 𝕜),
      U_dual i x = ∑ k ∈ blkIndices m i, ⟪v i k, x k⟫_𝕜 := by
    intro i x
    have hx : HasSum (fun k ↦ singleVec k (x k)) x :=
      lp.hasSum_single (E := fun j ↦ EuclideanSpace 𝕜 (Fin (j + 1))) (p := 1) ENNReal.one_ne_top x
    have hU_hasSum : HasSum (fun k ↦ U_dual i (singleVec k (x k))) (U_dual i x) :=
      hx.map (U_dual i) (U_dual i).continuous
    rw [← hU_hasSum.tsum_eq, tsum_eq_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ hU_single i k (x k)
    · intro k hk
      rw [hU_single, hv_zero i k hk, inner_zero_left]
  have hv_norm_le : ∀ i k, ‖v i k‖ ≤ ‖U_dual i‖ := fun i k ↦ by
    by_cases h0 : v i k = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    have hpos : 0 < ‖v i k‖ := norm_pos_iff.mpr h0
    have hsq : ‖v i k‖ ^ 2 ≤ ‖U_dual i‖ * ‖v i k‖ := by
      calc ‖v i k‖ ^ 2
          = ‖(‖v i k‖ : 𝕜) ^ 2‖ := by simp [norm_pow]
        _ = ‖⟪v i k, v i k⟫_𝕜‖ := by rw [← inner_self_eq_norm_sq_to_K]
        _ = ‖U_dual i (singleVec k (v i k))‖ := by rw [hU_single]
        _ ≤ ‖U_dual i‖ * ‖singleVec k (v i k)‖ := (U_dual i).le_opNorm _
        _ = ‖U_dual i‖ * ‖v i k‖ := by rw [norm_singleVec]
    nlinarith
  have hU_norm_le_sup : ∀ i,
      ‖U_dual i‖ ≤ (blkIndices m i).sup' (blkIndices_nonempty hm) (fun k ↦ ‖v i k‖) := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound (U_dual i)
      (le_trans (norm_nonneg _)
        (Finset.le_sup' (fun k ↦ ‖v i k‖) (blkIndices_nonempty hm).choose_spec)) fun x ↦ ?_
    rw [hU_eval i x]
    calc ‖∑ k ∈ blkIndices m i, ⟪v i k, x k⟫_𝕜‖
        ≤ ∑ k ∈ blkIndices m i, ‖⟪v i k, x k⟫_𝕜‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ blkIndices m i, ‖v i k‖ * ‖x k‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm _ _
      _ ≤ ∑ k ∈ blkIndices m i,
            ((blkIndices m i).sup' (blkIndices_nonempty hm) (fun k' ↦ ‖v i k'‖)) * ‖x k‖ :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k' ↦ ‖v i k'‖) hk) (norm_nonneg _)
      _ = ((blkIndices m i).sup' (blkIndices_nonempty hm) (fun k' ↦ ‖v i k'‖)) *
            ∑ k ∈ blkIndices m i, ‖x k‖ := by rw [← Finset.mul_sum]
      _ ≤ ((blkIndices m i).sup' (blkIndices_nonempty hm) (fun k' ↦ ‖v i k'‖)) * ‖x‖ := by
          refine mul_le_mul_of_nonneg_left ?_
            (le_trans (norm_nonneg _)
              (Finset.le_sup' (fun k ↦ ‖v i k‖) (blkIndices_nonempty hm).choose_spec))
          rw [← (lp.hasSum_norm_one x).tsum_eq]
          exact (lp.hasSum_norm_one x).summable.sum_le_tsum (blkIndices m i)
            (fun _ _ ↦ norm_nonneg _)
  have hk_attains : ∀ i, ∃ k ∈ blkIndices m i, ‖v i k‖ = ‖U_dual i‖ := fun i ↦ by
    obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (blkIndices_nonempty hm) (fun k ↦ ‖v i k‖)
    refine ⟨k, hk, le_antisymm (hv_norm_le i k) ?_⟩
    rw [← hmax]
    exact hU_norm_le_sup i
  let kOf : ℕ → ℕ := fun i ↦ Classical.choose (hk_attains i)
  have hkOf_mem : ∀ i, kOf i ∈ blkIndices m i := fun i ↦ (Classical.choose_spec (hk_attains i)).1
  have hkOf_norm : ∀ i, ‖v i (kOf i)‖ = ‖U_dual i‖ := fun i ↦
    (Classical.choose_spec (hk_attains i)).2
  let eOf : ∀ i, EuclideanSpace 𝕜 (Fin (kOf i + 1)) :=
    fun i ↦ (RCLike.ofReal (K := 𝕜) (‖U_dual i‖⁻¹)) • v i (kOf i)
  have heOf_norm : ∀ i, ‖eOf i‖ = 1 := fun i ↦ by
    simp only [eOf, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      hkOf_norm i, inv_mul_cancel₀ (hU_pos i).ne']
  let g (i : ℕ) : ell2SumSpace 𝕜 :=
    (RCLike.ofReal (K := 𝕜) (‖U_dual i‖⁻¹)) • singleVec (kOf i) (eOf i)
  have hg_self : ∀ i, U_dual i (g i) = 1 := fun i ↦ by
    dsimp only [g, eOf]
    rw [map_smul, hU_single, inner_smul_right, smul_eq_mul, inner_self_eq_norm_sq_to_K, hkOf_norm i,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, sq]
    have hmul : ‖U_dual i‖⁻¹ * (‖U_dual i‖⁻¹ * (‖U_dual i‖ * ‖U_dual i‖)) = 1 := by
      field_simp [(hU_pos i).ne']
    rw [hmul, RCLike.ofReal_one]
  have hb_coord_g : ∀ n i, i ≠ n / m → b.coord n (g i) = 0 := by
    intro n i hne
    dsimp only [g]
    rw [map_smul, smul_eq_mul, mul_eq_zero]
    right
    rcases hpn : triEquiv.symm n with ⟨k, r⟩
    have hn_eq : triEquiv ⟨k, r⟩ = n := by rw [← hpn, Equiv.apply_symm_apply]
    simp only [b, ell2SumBasis_coord_apply]
    rw [hpn]
    simp only [singleVec_apply, lp.single_apply]
    by_cases hk : k = kOf i
    · subst hk
      have hr : triEquiv ⟨kOf i, r⟩ ∉ blkIco m i := by
        rw [hn_eq, mem_blkIco_iff_div hm]
        exact hne.symm
      simp only [Pi.single_eq_same, eOf, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hv_supp i (kOf i) r hr, mul_zero]
    · simp [Pi.single_eq_of_ne hk]
  have hg_other : ∀ i j, j ≠ i → U_dual j (g i) = 0 := fun i j hji ↦ by
    rw [hU_dual_eq j]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_lt := Finset.mem_range.mp hs
    have hdiv : (j * m + s) / m = j := by
      rw [Nat.mul_comm j m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hs_lt, add_zero]
    rw [hb_coord_g (j * m + s) i (by rw [hdiv]; exact hji.symm), mul_zero]
  have hser : ∀ x : ell2SumSpace 𝕜,
      Summable (fun i ↦ U_dual i x • g i) ∧ ‖∑' i, U_dual i x • g i‖ ≤ 3 * ‖x‖ := by
    intro x
    refine blockSeries_summable_and_norm_le hm x (fun i ↦ U_dual i x • g i) ?_ ?_
    · intro i k hi hik
      have hblk : blkIndices m i = {k} := hik ▸ blkIndices_of_isIntBlock hm hi
      have hki : kOf i = k := by simpa [hblk] using hkOf_mem i
      refine ⟨hki ▸ eOf i, Or.inr (by subst hki; exact heOf_norm i), fun r hr ↦ ?_, ?_⟩
      · subst hki
        dsimp only [eOf]
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv_supp i (kOf i) r hr, mul_zero]
      · have hUx : U_dual i x = (RCLike.ofReal (K := 𝕜) ‖U_dual i‖) * ⟪hki ▸ eOf i, x k⟫_𝕜 := by
          rw [hU_eval i x, hblk, Finset.sum_singleton]
          subst hki
          simp only [eOf, inner_smul_left, RCLike.conj_ofReal]
          rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hU_pos i).ne',
            RCLike.ofReal_one, one_mul]
        subst hki
        rw [hUx]
        dsimp only [g]
        rw [smul_smul, ← map_smul]
        congr 1
        rw [mul_right_comm, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hU_pos i).ne',
          RCLike.ofReal_one, one_mul]
    · intro i _
      calc ‖U_dual i x • g i‖
          = ‖U_dual i x‖ * ‖g i‖ := norm_smul _ _
        _ = ‖U_dual i x‖ * ‖U_dual i‖⁻¹ := by
            simp only [g, norm_smul, norm_singleVec, heOf_norm i, mul_one,
              RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        _ ≤ (∑ k ∈ blkIndices m i, ‖v i k‖ * ‖x k‖) * ‖U_dual i‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
            rw [hU_eval i x]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_inner_le_norm _ _)
        _ ≤ (∑ k ∈ blkIndices m i, ‖U_dual i‖ * ‖x k‖) * ‖U_dual i‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
            exact Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right (hv_norm_le i k) (norm_nonneg _)
        _ = ∑ k ∈ blkIndices m i, ‖x k‖ := by
            rw [← Finset.mul_sum, mul_right_comm, mul_inv_cancel₀ (hU_pos i).ne', one_mul]
  let T_lin : ell2SumSpace 𝕜 →ₗ[𝕜] ell2SumSpace 𝕜 :=
    { toFun := fun x ↦ ∑' i, U_dual i x • g i
      map_add' := fun x y ↦ by
        simp_rw [map_add, add_smul]
        exact (hser x).1.tsum_add (hser y).1
      map_smul' := fun c x ↦ by
        simp_rw [map_smul, smul_eq_mul, mul_smul]
        exact (hser x).1.tsum_const_smul c }
  let T : ell2SumSpace 𝕜 →L[𝕜] ell2SumSpace 𝕜 :=
    T_lin.mkContinuous 3 fun x ↦ (hser x).2
  have hT_norm : ‖T‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun x ↦ (hser x).2
  let M_D : Submodule 𝕜 D := (Submodule.span 𝕜 (Set.range U)).topologicalClosure
  let N : Submodule 𝕜 (StrongDual 𝕜 (ell2SumSpace 𝕜)) := M_D.map (Submodule.subtype D)
  have hD_closed : IsClosed (D : Set (StrongDual 𝕜 (ell2SumSpace 𝕜))) :=
    Submodule.isClosed_topologicalClosure _
  have hN_closed : IsClosed (N : Set (StrongDual 𝕜 (ell2SumSpace 𝕜))) :=
    hD_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
  have hcoord_T : ∀ n : ℕ, (b.coord n).comp T ∈ N := fun n ↦ by
    have heq : (b.coord n).comp T = (b.coord n (g (n / m))) • U_dual (n / m) := by
      ext x
      change b.coord n (∑' i, U_dual i x • g i) = b.coord n (g (n / m)) * U_dual (n / m) x
      rw [(b.coord n).map_tsum (hser x).1, tsum_eq_single (n / m)]
      · rw [map_smul, smul_eq_mul, mul_comm]
      · intro i hi
        rw [map_smul, hb_coord_g n i hi, smul_zero]
    rw [heq]
    exact N.smul_mem _ ⟨U (n / m), Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self _)), rfl⟩
  have hD_T : ∀ f : D, (f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T ∈ N := by
    let compT_lin : StrongDual 𝕜 (ell2SumSpace 𝕜) →ₗ[𝕜] StrongDual 𝕜 (ell2SumSpace 𝕜) :=
      { toFun := fun f ↦ f.comp T
        map_add' := fun f₁ f₂ ↦ by ext x; simp
        map_smul' := fun c f ↦ by ext x; simp }
    let compT : StrongDual 𝕜 (ell2SumSpace 𝕜) →L[𝕜] StrongDual 𝕜 (ell2SumSpace 𝕜) :=
      compT_lin.mkContinuous ‖T‖ fun f ↦
        (ContinuousLinearMap.opNorm_comp_le f T).trans (le_of_eq (mul_comm _ _))
    let E : Submodule 𝕜 (StrongDual 𝕜 (ell2SumSpace 𝕜)) := N.comap compT.toLinearMap
    have hE_closed : IsClosed (E : Set (StrongDual 𝕜 (ell2SumSpace 𝕜))) :=
      hN_closed.preimage compT.continuous
    have hD_le_E : D ≤ E := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact hcoord_T n)) hE_closed
    exact fun f ↦ hD_le_E f.property
  have hN_le_D : N ≤ D := fun f ⟨y, _, hy⟩ ↦ hy ▸ y.property
  let Q_lin : D →ₗ[𝕜] D :=
    { toFun := fun f ↦ ⟨(f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T, hN_le_D (hD_T f)⟩
      map_add' := fun f₁ f₂ ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
  let Q : D →L[𝕜] D := Q_lin.mkContinuous 3 fun f ↦ by
    change ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T‖ ≤ 3 * ‖f‖
    calc ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T‖
        ≤ ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜))‖ * ‖T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖f‖ * 3 := mul_le_mul_of_nonneg_left hT_norm (norm_nonneg _)
      _ = 3 * ‖f‖ := mul_comm _ _
  have hQ_norm : ‖Q‖ ≤ 3 := ContinuousLinearMap.opNorm_le_bound Q (by norm_num) fun f ↦ by
    change ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T‖ ≤ 3 * ‖f‖
    calc ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜)).comp T‖
        ≤ ‖(f : StrongDual 𝕜 (ell2SumSpace 𝕜))‖ * ‖T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖f‖ * 3 := mul_le_mul_of_nonneg_left hT_norm (norm_nonneg _)
      _ = 3 * ‖f‖ := mul_comm _ _
  have hQ_mem : ∀ f : D, Q f ∈ M_D := fun f ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hD_T f
    have hEq : y = Q f := Subtype.ext hy_eq
    exact hEq ▸ hy
  have hQ_U : ∀ j : ℕ, Q (U j) = U j := fun j ↦ by
    ext x
    change U_dual j (∑' i, U_dual i x • g i) = U_dual j x
    rw [(U_dual j).map_tsum (hser x).1, tsum_eq_single j]
    · rw [map_smul, hg_self j, smul_eq_mul, mul_one]
    · intro i hij
      rw [map_smul, hg_other i j hij.symm, smul_zero]
  have hQ_fix : ∀ y ∈ M_D, Q y = y := fun y hy ↦ by
    let E : Submodule 𝕜 D :=
      LinearMap.eqLocus Q.toLinearMap (ContinuousLinearMap.id 𝕜 D).toLinearMap
    have hE_closed : IsClosed (E : Set D) := isClosed_eq Q.continuous continuous_id
    have hle : M_D ≤ E := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hQ_U j)) hE_closed
    exact hle hy
  have hQ_range : LinearMap.range Q.toLinearMap = M_D := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨f, rfl⟩
      exact hQ_mem f
    · intro hy
      exact ⟨y, hQ_fix y hy⟩
  exact ⟨Q, hQ_range, ContinuousLinearMap.ext (fun f ↦ hQ_fix (Q f) (hQ_mem f)), hQ_norm⟩

/-- Both `ell2SumBasis 𝕜` and `(ell2SumBasis 𝕜).dualBasis` satisfy uniform `3`-complementation
for all finitely supported unit-vector block bases. -/
theorem ell2SumBasis_hasDualUniformFinBlockComplemented (𝕜 : Type u) [RCLike 𝕜] :
    HasDualUniformFinBlockComplemented (ell2SumBasis 𝕜) := by
  rw [hasDualUniformFinBlockComplemented_def]
  exact ⟨ell2SumBasis_hasUniformFinBlockComplemented 𝕜,
    ell2SumBasis_dualBasis_hasUniformFinBlockComplemented 𝕜⟩

end Complementation

section FailureOfEquivalence

/-- `ell2SumBasis 𝕜` fails uniform `K`-equivalence of finitely supported unit-vector block
bases: averaging `L` basis vectors from distinct `ℓ_2^{k+1}` summands has norm `1`, while its
shift into a single sufficiently large `ℓ_2^{M+1}` summand has norm `1 / √L`. -/
theorem ell2SumBasis_not_hasUniformFinBlockEquiv (𝕜 : Type u) [RCLike 𝕜] :
    ¬ HasUniformFinBlockEquiv (ell2SumBasis 𝕜) := by
  classical
  rw [hasUniformFinBlockEquiv_def]
  rintro ⟨K, hK1, hbd⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2)
  let L : ℕ := N + 1
  have hL_pos : 0 < L := Nat.succ_pos N
  have hL_real : (0 : ℝ) < L := by positivity
  have hK_lt_sqrt : K < Real.sqrt (L : ℝ) := by
    have hK_sq_lt : K ^ 2 < (L : ℝ) := by
      have : (N : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith
    have hK0 : 0 ≤ K := le_trans zero_le_one hK1
    calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK0).symm
      _ < Real.sqrt (L : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg K) hK_sq_lt
  let m : ℕ := tri L
  have hm : 1 ≤ m := by
    change 1 ≤ tri (N + 1)
    rw [tri_succ]
    omega
  let S : Finset ℕ := (Finset.range L).image tri
  have hS_sub : S ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    exact tri_strictMono hk
  let coeff : ℕ → 𝕜 := fun r ↦ if r ∈ S then ((L : ℝ)⁻¹ : 𝕜) else 0
  let U := finBlockBasis (ell2SumBasis 𝕜) m coeff
  have hU0_eq : U 0 =
      ∑ k ∈ Finset.range L,
        singleVec k (((L : ℝ)⁻¹ : 𝕜) • EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜)) := by
    rw [show U 0 = ∑ r ∈ Finset.range m, coeff r • ell2SumBasis 𝕜 r from
      finBlockBasis_zero_eq _ _ _]
    have hsplit : ∑ r ∈ Finset.range m, coeff r • ell2SumBasis 𝕜 r =
        ∑ r ∈ S, ((L : ℝ)⁻¹ : 𝕜) • ell2SumBasis 𝕜 r := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (· ∈ S)]
      have h0 : ∑ r ∈ (Finset.range m).filter (· ∉ S), coeff r • ell2SumBasis 𝕜 r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' : r ∉ S := (Finset.mem_filter.mp hr).2
          simp [coeff, hr']
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [coeff, hr]
    rw [hsplit]
    dsimp [S]
    rw [Finset.sum_image (fun x _ y _ h ↦ tri_strictMono.injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsymm : triEquiv.symm (tri k) = ⟨k, (0 : Fin (k + 1))⟩ := by
      rw [Equiv.symm_apply_eq]
      simp
    rw [ell2SumBasis_apply, hsymm]
    change ((L : ℝ)⁻¹ : 𝕜) • singleVec k (EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜)) = _
    rw [map_smul]
  have hU0_coord : ∀ j : ℕ,
      ‖U 0 j‖ = if j ∈ Finset.range L then (L : ℝ)⁻¹ else 0 := by
    intro j
    rw [hU0_eq]
    rw [lp.coeFn_sum, Finset.sum_apply]
    have hterm : ∀ k ∈ Finset.range L,
        (singleVec k (((L : ℝ)⁻¹ : 𝕜) •
          EuclideanSpace.single (0 : Fin (k + 1)) (1 : 𝕜))) j =
          if k = j then
            ((L : ℝ)⁻¹ : 𝕜) • EuclideanSpace.single (0 : Fin (j + 1)) (1 : 𝕜)
          else 0 := by
      intro k _
      rw [singleVec_apply, lp.single_apply]
      split_ifs with hk
      · subst hk; simp
      · simp [hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hL_real.le,
        (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin (j + 1))).norm_eq_one 0, mul_one]
    · simp
  have hunit : ‖U 0‖ = 1 := by
    rw [← (lp.hasSum_norm_one (U 0)).tsum_eq]
    simp_rw [hU0_coord]
    rw [tsum_eq_sum (s := Finset.range L) (fun j hj ↦ by simp [hj])]
    have hsum : ∑ j ∈ Finset.range L, (if j ∈ Finset.range L then (L : ℝ)⁻¹ else 0) =
        ∑ _ ∈ Finset.range L, (L : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hL_real.ne']
  let M : ℕ := 2 * m
  let i : ℕ := tri M / m + 1
  have hm_pos : 0 < m := by omega
  have hlo_M : tri M < i * m := by
    have h := Nat.lt_div_mul_add hm_pos (a := tri M)
    dsimp [i]
    nlinarith
  have hi_hi : i * m ≤ tri M + m := by
    have h := Nat.div_mul_le_self (tri M) m
    dsimp [i]
    nlinarith
  have hhi_M : (i + 1) * m < tri (M + 1) := by
    rw [tri_succ]
    have hM : M = 2 * m := rfl
    have him : (i + 1) * m = i * m + m := by ring
    omega
  have hin_Ico : ∀ r ∈ Finset.range m, tri M ≤ i * m + r ∧ i * m + r < tri (M + 1) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have him : (i + 1) * m = i * m + m := by ring
    omega
  let idx : ℕ → Fin (M + 1) := fun r ↦
    if hr : r < m then
      ⟨i * m + r - tri M, by
        have h1 := (hin_Ico r (Finset.mem_range.mpr hr)).2
        rw [tri_succ] at h1
        omega⟩
    else ⟨0, Nat.zero_lt_succ M⟩
  have hsymm_r : ∀ r ∈ Finset.range m,
      triEquiv.symm (i * m + r) = ⟨M, idx r⟩ := by
    intro r hr
    rw [Equiv.symm_apply_eq]
    have hr' : r < m := Finset.mem_range.mp hr
    simp only [triEquiv_apply, idx, hr', ↓reduceDIte]
    have h1 := (hin_Ico r hr).1
    omega
  have hidx_inj : Set.InjOn idx S := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁' := Finset.mem_range.mp (hS_sub hr₁)
    have hr₂' := Finset.mem_range.mp (hS_sub hr₂)
    have h1 := (hin_Ico r₁ (Finset.mem_range.mpr hr₁')).1
    have h2 := (hin_Ico r₂ (Finset.mem_range.mpr hr₂')).1
    have hval : (idx r₁).1 = (idx r₂).1 := congrArg Fin.val h
    simp only [idx, hr₁', hr₂', ↓reduceDIte] at hval
    omega
  let y : EuclideanSpace 𝕜 (Fin (M + 1)) :=
    ∑ r ∈ S, ((L : ℝ)⁻¹ : 𝕜) • EuclideanSpace.single (idx r) (1 : 𝕜)
  have hUi_eq : U i = singleVec M y := by
    rw [show U i = ∑ r ∈ Finset.range m, coeff r • ell2SumBasis 𝕜 (i * m + r) from
      finBlockBasis_apply _ _ _ _]
    have hsplit : ∑ r ∈ Finset.range m, coeff r • ell2SumBasis 𝕜 (i * m + r) =
        ∑ r ∈ S, ((L : ℝ)⁻¹ : 𝕜) • ell2SumBasis 𝕜 (i * m + r) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (· ∈ S)]
      have h0 : ∑ r ∈ (Finset.range m).filter (· ∉ S), coeff r • ell2SumBasis 𝕜 (i * m + r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr' : r ∉ S := (Finset.mem_filter.mp hr).2
          simp [coeff, hr']
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [coeff, hr]
    rw [hsplit]
    dsimp [y]
    rw [map_sum (singleVec M)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [ell2SumBasis_apply, hsymm_r r (hS_sub hr), map_smul]
    rfl
  have hy_norm : ‖y‖ = (Real.sqrt (L : ℝ))⁻¹ := by
    have hsq : ‖y‖ ^ 2 = (L : ℝ)⁻¹ := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin (M + 1),
          ‖y j‖ ^ 2 = if j ∈ S.image idx then ((L : ℝ)⁻¹) ^ 2 else 0 := by
        intro j
        dsimp [y]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hj : j ∈ S.image idx
        · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hj
          rw [Finset.sum_eq_single r₀]
          · simp [hj, norm_inv]
          · intro r hr hrr₀
            have hne : idx r ≠ idx r₀ := fun h ↦ hrr₀ (hidx_inj hr hr₀ h)
            simp [hne.symm]
          · intro h; exact absurd hr₀ h
        · rw [Finset.sum_eq_zero fun r hr ↦ by
            have hne : idx r ≠ j := fun h ↦ hj (Finset.mem_image.mpr ⟨r, hr, h⟩)
            simp [hne.symm]]
          simp [hj]
      simp_rw [hcoord, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (S.image idx).card = L := by
        rw [Finset.card_image_of_injOn hidx_inj]
        dsimp [S]
        rw [Finset.card_image_of_injective _ tri_strictMono.injective, Finset.card_range]
      rw [hcard]
      field_simp
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ = Real.sqrt ((L : ℝ)⁻¹) := by rw [hsq]
      _ = (Real.sqrt (L : ℝ))⁻¹ := Real.sqrt_inv _
  have hUi_norm : ‖U i‖ = (Real.sqrt (L : ℝ))⁻¹ := by
    rw [hUi_eq, norm_singleVec, hy_norm]
  have hkeq := hbd m coeff hm hunit
  rw [(ell2SumBasis 𝕜).isKEquivalentToSeq_def] at hkeq
  have hK_le := (hkeq.2 {i} (fun _ ↦ 1)).2
  simp only [Finset.sum_singleton, one_smul] at hK_le
  have hbi_norm : ‖ell2SumBasis 𝕜 i‖ = 1 :=
    (GeneralSchauderBasis.isNormalized_iff.mp (ell2SumBasis_isNormalized 𝕜)) i
  rw [hbi_norm, hUi_norm] at hK_le
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_real
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ K := by
    simpa using (le_mul_inv_iff₀ hsqrt_pos).mp hK_le
  linarith

/-- `(ell2SumBasis 𝕜)` fails dual uniform `K`-equivalence of finitely supported unit-vector block
bases. -/
theorem ell2SumBasis_not_hasDualUniformFinBlockEquiv (𝕜 : Type u) [RCLike 𝕜] :
    ¬ HasDualUniformFinBlockEquiv (ell2SumBasis 𝕜) :=
  fun h ↦ ell2SumBasis_not_hasUniformFinBlockEquiv 𝕜 ((hasDualUniformFinBlockEquiv_def _).1 h).1

/-- `ell2SumBasis 𝕜` is not equivalent to the canonical unit vector basis of `C₀(ℕ, 𝕜)` or
`ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem ell2SumBasis_not_isEquivalentToClassicalUnitBasis (𝕜 : Type u) [RCLike 𝕜] :
    ¬ IsEquivalentToClassicalUnitBasis (ell2SumBasis 𝕜) :=
  fun h ↦ ell2SumBasis_not_hasDualUniformFinBlockEquiv 𝕜 (thm_2_3_one_imp_two_and_three h).1

end FailureOfEquivalence

end

end Papers.arxiv_2202_07057

