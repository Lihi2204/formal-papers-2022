module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SkewShift
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Minimality of the Toeplitz Skew-Shift System

This module formalizes §3 Part 3 of Jianjie Zhao, *Minimal subsystems of given mean dimension in
Bernstein spaces* (`arXiv:2204.03902`, `main.tex`, lines 748–778):

1. **Topological conjugacy transfer of minimality**: `isMinimalSubset_univ_of_conjugacy`,
   `isMinimalSubset_of_conjugacy`, and `isMinimalSubset_range_of_injective_equivariant`,
   lifting minimality of `(Y × ZMod p, S)` to any topologically conjugate closed invariant
   subsystem `(X, σ)`.
2. **Dense forward orbits in `Y = toeplitzSubshift q r`**: constructive nonnegative shift
   witnesses `exists_nat_shiftWeightedDist_iterate_lt` using two-block covering of `[-L, L]`,
   suffix rigidity of `B_k`, and `(1 / k)`-palette approximation in `B_{k+1}`.
3. **Minimality of `(Y × ZMod p, S)`**: `denseRange_skewShiftHomeomorph_iterate` and
   `isMinimalSubset_toeplitzSkewShift`, proving that `Set.univ` is a minimal closed invariant
   subset of `skewShiftHomeomorph p (toeplitzSubshift q r) ...` for every `q : ℕ`, `p : ℕ` with
   `[NeZero p]`, and `0 < r < 1`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology

/-! ### 1. Topological Conjugacy Transfer of Minimality -/

/-- Topological conjugacy on ambient spaces preserves minimality of `Set.univ`. -/
theorem isMinimalSubset_univ_of_conjugacy
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {h : X₁ ≃ₜ X₂} (hh : h.IsTopologicalConjugacy f₁ f₂)
    (hmin : Dynamics.IsMinimalSubset f₁ Set.univ) :
    Dynamics.IsMinimalSubset f₂ Set.univ := by
  obtain ⟨hX₁, hdense₁⟩ := (Dynamics.isMinimalSubset_univ_iff hf₁).mp hmin
  rw [Dynamics.isMinimalSubset_univ_iff hf₂]
  refine ⟨⟨h hX₁.some⟩, fun y ↦ ?_⟩
  have horb : (Set.range fun n : ℕ ↦ f₂^[n] y) =
      h '' (Set.range fun n : ℕ ↦ f₁^[n] (h.symm y)) := by
    ext z
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine exists_congr fun n ↦ ?_
    rw [(hh.iterate n).eq (h.symm y), h.apply_symm_apply y]
  rw [horb]
  exact h.surjective.denseRange.dense_image h.continuous (hdense₁ (h.symm y))

/-- Topological conjugacy onto a closed forward-invariant subset `S ⊆ X₂` transfers minimality
from `(X₁, f₁)` on `Set.univ` to `(X₂, f₂)` on `S`. -/
theorem isMinimalSubset_of_conjugacy
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {S : Set X₂} (hS : Dynamics.IsClosedInvariant f₂ S)
    {h : X₁ ≃ₜ S} (hh : h.IsTopologicalConjugacy f₁ hS.restrict)
    (hmin : Dynamics.IsMinimalSubset f₁ Set.univ) :
    Dynamics.IsMinimalSubset f₂ S := by
  have hminS : Dynamics.IsMinimalSubset hS.restrict Set.univ :=
    isMinimalSubset_univ_of_conjugacy hf₁ (hS.continuous_restrict hf₂) hh hmin
  obtain ⟨hSne, hdenseS⟩ :=
    (Dynamics.isMinimalSubset_univ_iff (hS.continuous_restrict hf₂)).mp hminS
  rw [Dynamics.isMinimalSubset_iff_forall_closure_orbit_eq hf₂]
  refine ⟨nonempty_subtype.mp hSne, hS.isClosed, hS.mapsTo, fun s hs ↦ ?_⟩
  refine Set.Subset.antisymm (closure_minimal ?_ hS.isClosed) fun y hy ↦ ?_
  · rintro _ ⟨n, rfl⟩
    exact hS.mapsTo.iterate n hs
  · rw [mem_closure_iff]
    intro U hU hyU
    have hU_sub : IsOpen ((Subtype.val : S → X₂) ⁻¹' U) := hU.preimage continuous_subtype_val
    obtain ⟨z, hzU, n, hzn⟩ :=
      dense_iff_inter_open.mp (hdenseS ⟨s, hs⟩) ((Subtype.val : S → X₂) ⁻¹' U) hU_sub
        ⟨⟨y, hy⟩, hyU⟩
    refine ⟨f₂^[n] s, ?_, n, rfl⟩
    have hcoe : (z : X₂) = f₂^[n] s := by
      rw [← hzn]
      exact hS.coe_restrict_iterate_apply n ⟨s, hs⟩
    rwa [← hcoe]

/-- A continuous injective equivariant map from a compact space `X₁` into a Hausdorff space `X₂`
transfers minimality of `(X₁, f₁)` on `Set.univ` to `Set.range φ` under `f₂`. -/
theorem isMinimalSubset_range_of_injective_equivariant
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [CompactSpace X₁]
    [TopologicalSpace X₂] [T2Space X₂]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {φ : X₁ → X₂} (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsemi : Function.Semiconj φ f₁ f₂)
    (hmin : Dynamics.IsMinimalSubset f₁ Set.univ) :
    Dynamics.IsMinimalSubset f₂ (Set.range φ) :=
  isMinimalSubset_of_conjugacy hf₁ hf₂
    (Dynamics.isClosedInvariant_range_of_equivariant hφ hsemi)
    (Dynamics.isTopologicalConjugacy_range_of_injective_equivariant hφ hinj hsemi) hmin

/-! ### 2. Forward Shift Approximation on the Toeplitz Subshift `Y` -/

private theorem exists_nat_shiftWeightedDist_iterate_lt
    (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (x y : toeplitzSubshift q r) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, Dynamics.shiftWeightedDist
      (((Dynamics.twoSidedShift (CubeAlphabet q))^[M]) x.1) y.1 < ε := by
  obtain ⟨L, hL⟩ := exists_cutoff_shiftWeightedDist_lt_of_dist_le q hε
  let k : ℕ := max 2 (max (Nat.ceil (6 / ε)) (2 * L + 3))
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hk1 : 1 ≤ k := by omega
  have hkm1_ge1 : 1 ≤ k - 1 := by omega
  have hk_ceil : Nat.ceil (6 / ε) ≤ k := (le_max_left _ _).trans (le_max_right 2 _)
  have hk_L : 2 * L + 3 ≤ k := (le_max_right _ _).trans (le_max_right 2 _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1k_le : 1 / (k : ℝ) ≤ ε / 6 := by
    have hceil : 6 / ε ≤ (k : ℝ) := (Nat.le_ceil (6 / ε)).trans (by exact_mod_cast hk_ceil)
    have h6 : 6 ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  let Nk : ℕ := stepLen q r k
  let Nkm1 : ℕ := stepLen q r (k - 1)
  let Nk1 : ℕ := stepLen q r (k + 1)
  have hNk_pos : 0 < Nk := by
    have hgt := stepStar_ratio_gt q hr0 hr1 hk1
    by_contra! hle
    have h0 : Nk = 0 := by omega
    simp only [Nk, h0, CharP.cast_eq_zero, div_zero] at hgt
    linarith
  have hNk_int : (0 : ℤ) < (Nk : ℤ) := Nat.cast_pos.mpr hNk_pos
  have hNkm1_ge : 2 * L + 2 ≤ Nkm1 := by
    have hle : k - 1 ≤ Nkm1 := le_stepLen q r (k - 1)
    omega
  have hNk_succ : Nk = stepMult q r k * Nkm1 := by
    have h := stepLen_succ q r hkm1_ge1
    have hkm1_add : k - 1 + 1 = k := by omega
    rwa [hkm1_add] at h
  have hNkm1_le_Nk : Nkm1 ≤ Nk := by
    rw [hNk_succ]
    have hm : 1 ≤ stepMult q r k := le_trans (by omega) (stepMult_ge_two q r hk2)
    exact Nat.le_mul_of_pos_left Nkm1 hm
  have hNk1_succ : Nk1 = stepMult q r (k + 1) * Nk := stepLen_succ q r hk1
  have hy_k : y.1 ∈ stepSubshift q r k := mem_toeplitzSubshift_iff.mp y.2 k hk1
  rw [stepSubshift_def] at hy_k
  obtain ⟨n₁, hn₁⟩ := mem_periodicSubshift_iff.mp hy_k
  have hx_k1 : x.1 ∈ stepSubshift q r (k + 1) :=
    mem_toeplitzSubshift_iff.mp x.2 (k + 1) (by omega)
  rw [stepSubshift_def] at hx_k1
  obtain ⟨n₂, hn₂⟩ := mem_periodicSubshift_iff.mp hx_k1
  let j₀ : ℤ := ((L : ℤ) - (n₁ : ℤ)) / (Nk : ℤ)
  let r_mod : ℤ := ((L : ℤ) - (n₁ : ℤ)) % (Nk : ℤ)
  have hdiv_mod : (Nk : ℤ) * j₀ + r_mod = (L : ℤ) - (n₁ : ℤ) :=
    Int.mul_ediv_add_emod ((L : ℤ) - (n₁ : ℤ)) (Nk : ℤ)
  have hmod_nn : 0 ≤ r_mod := Int.emod_nonneg ((L : ℤ) - (n₁ : ℤ)) hNk_int.ne'
  have hmod_lt : r_mod < (Nk : ℤ) := Int.emod_lt_of_pos ((L : ℤ) - (n₁ : ℤ)) hNk_int
  let B_bd : ℤ := (n₁ : ℤ) + j₀ * (Nk : ℤ)
  have hB_le : B_bd ≤ (L : ℤ) := by dsimp [B_bd]; linarith
  have hL_lt : (L : ℤ) < B_bd + (Nk : ℤ) := by dsimp [B_bd]; linarith
  let b₀ : Fin Nk → CubeAlphabet q :=
    fun i ↦ y.1 ((n₁ : ℤ) + (i : ℤ) + j₀ * (Nk : ℤ))
  have hb₀ : b₀ ∈ stepBlock q r k := hn₁ j₀
  obtain ⟨j, hj_ge1, hj_approx⟩ := exists_stepBlock_approx q r hk1 hb₀
  let J : ℤ := (n₁ : ℤ) + (j₀.natAbs : ℤ) + 1
  have hmult_ge1 : (1 : ℤ) ≤ (stepMult q r (k + 1) : ℤ) := by
    exact_mod_cast le_trans (by omega : 1 ≤ 2) (stepMult_ge_two q r (by omega : 2 ≤ k + 1))
  have hJ_nn : 0 ≤ J := by dsimp [J]; positivity
  have hj₀_le : j₀ ≤ (j₀.natAbs : ℤ) := Int.le_natAbs
  have hJ_mul : (n₁ : ℤ) + j₀ + 1 ≤ J * (stepMult q r (k + 1) : ℤ) := by
    have h1 : J * 1 ≤ J * (stepMult q r (k + 1) : ℤ) :=
      mul_le_mul_of_nonneg_left hmult_ge1 hJ_nn
    dsimp [J] at h1 ⊢
    linarith
  let M_int : ℤ :=
    (n₂ : ℤ) - (n₁ : ℤ) + ((j.1 : ℤ) + J * (stepMult q r (k + 1) : ℤ) - j₀) * (Nk : ℤ)
  have hM_nn : 0 ≤ M_int := by
    have hcoeff : (n₁ : ℤ) + 1 ≤ (j.1 : ℤ) + J * (stepMult q r (k + 1) : ℤ) - j₀ := by
      have hj_nn : (0 : ℤ) ≤ (j.1 : ℤ) := Nat.cast_nonneg j.1
      linarith
    have hNk_ge1 : (1 : ℤ) ≤ (Nk : ℤ) := by exact_mod_cast hNk_pos
    have hn₁_nn : (0 : ℤ) ≤ (n₁ : ℤ) := Nat.cast_nonneg n₁.1
    have hn₂_nn : (0 : ℤ) ≤ (n₂ : ℤ) := Nat.cast_nonneg n₂.1
    have hprod : (n₁ : ℤ) + 1 ≤
        ((j.1 : ℤ) + J * (stepMult q r (k + 1) : ℤ) - j₀) * (Nk : ℤ) := by
      nlinarith
    dsimp [M_int]
    linarith
  let M : ℕ := M_int.toNat
  have hM_coe : (M : ℤ) = M_int := Int.toNat_of_nonneg hM_nn
  refine ⟨M, hL _ _ fun n hn ↦ ?_⟩
  rw [Dynamics.twoSidedShift_iterate_apply, hM_coe]
  have hn_lower : -(L : ℤ) ≤ n := by omega
  have hn_upper : n ≤ (L : ℤ) := by omega
  by_cases hn_ge : B_bd ≤ n
  · have hdiff_nn : 0 ≤ n - B_bd := sub_nonneg.mpr hn_ge
    have hdiff_lt : n - B_bd < (Nk : ℤ) := by linarith
    let i_nat : ℕ := (n - B_bd).toNat
    have hi_coe : (i_nat : ℤ) = n - B_bd := Int.toNat_of_nonneg hdiff_nn
    have hi_lt : i_nat < Nk := by omega
    let i : Fin Nk := ⟨i_nat, hi_lt⟩
    have hy_eq : y.1 n = b₀ i := by
      refine congrArg y.1 ?_
      dsimp [i]
      rw [hi_coe]
      dsimp [B_bd]
      ring
    let idx : Fin Nk1 := ⟨j.1 * Nk + i.1, by
      rw [hNk1_succ]
      have h1 : (j.1 + 1) * Nk ≤ stepMult q r (k + 1) * Nk := Nat.mul_le_mul_right Nk j.2
      linarith [i.2]⟩
    have hx_eq : x.1 (n + M_int) =
        x.1 ((n₂ : ℤ) + (idx : ℤ) + J * (Nk1 : ℤ)) := by
      refine congrArg x.1 ?_
      have hNk1_int : (Nk1 : ℤ) = (stepMult q r (k + 1) : ℤ) * (Nk : ℤ) := by
        rw [hNk1_succ]; push_cast; rfl
      dsimp [idx, i, M_int]
      rw [hi_coe, hNk1_int]
      dsimp [B_bd]
      ring
    rw [hy_eq, hx_eq]
    exact (hj_approx _ (hn₂ J) i).trans h1k_le
  · have hn_lt : n < B_bd := lt_of_not_ge hn_ge
    let d : ℤ := n - ((n₁ : ℤ) + (j₀ - 1) * (Nk : ℤ))
    have hd_eq : d = (Nk : ℤ) - (B_bd - n) := by dsimp [d, B_bd]; ring
    have hB_sub_pos : 0 < B_bd - n := sub_pos.mpr hn_lt
    have hB_sub_le : B_bd - n ≤ 2 * (L : ℤ) := by linarith
    have hNkm1_int : (2 : ℤ) * (L : ℤ) + 2 ≤ (Nkm1 : ℤ) := by exact_mod_cast hNkm1_ge
    have hNkm1_le_Nk_int : (Nkm1 : ℤ) ≤ (Nk : ℤ) := Nat.cast_le.mpr hNkm1_le_Nk
    have hd_nn : 0 ≤ d := by linarith
    have hd_lt : d < (Nk : ℤ) := by linarith
    have hd_ge_suf : (Nk : ℤ) - (Nkm1 : ℤ) ≤ d := by linarith
    let i_nat : ℕ := d.toNat
    have hi_coe : (i_nat : ℤ) = d := Int.toNat_of_nonneg hd_nn
    have hi_lt : i_nat < Nk := by omega
    have hi_suf : Nk - Nkm1 ≤ i_nat := by omega
    let i : Fin Nk := ⟨i_nat, hi_lt⟩
    let b_prev : Fin Nk → CubeAlphabet q :=
      fun u ↦ y.1 ((n₁ : ℤ) + (u : ℤ) + (j₀ - 1) * (Nk : ℤ))
    have hb_prev : b_prev ∈ stepBlock q r k := hn₁ (j₀ - 1)
    have hy_eq : y.1 n = b_prev i := by
      refine congrArg y.1 ?_
      dsimp [i]
      rw [hi_coe]
      dsimp [d]
      ring
    have hj_sub_lt : j.1 - 1 < stepMult q r (k + 1) := by omega
    let a_prev : Fin Nk → CubeAlphabet q :=
      fun u ↦
        x.1 ((n₂ : ℤ) + (((j.1 - 1) * Nk + u.1 : ℕ) : ℤ) + J * (Nk1 : ℤ))
    have ha_prev : a_prev ∈ stepBlock q r k :=
      stepBlock_subblock_mem q r hk1 (hn₂ J) hj_sub_lt
    have hx_eq : x.1 (n + M_int) = a_prev i := by
      refine congrArg x.1 ?_
      have hNk1_int : (Nk1 : ℤ) = (stepMult q r (k + 1) : ℤ) * (Nk : ℤ) := by
        rw [hNk1_succ]; push_cast; rfl
      have hj_sub_cast : ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 := Nat.cast_sub hj_ge1
      dsimp [i]
      rw [hj_sub_cast, hi_coe, hNk1_int]
      dsimp [d, M_int]
      ring
    have hagree : a_prev i = b_prev i :=
      stepBlock_suffix_eq q r hk2 ha_prev hb_prev i hi_suf
    rw [hy_eq, hx_eq, hagree, dist_self]
    positivity

/-! ### 3. Minimality of `(Y × ZMod p, S)` -/

/-- Every point of `toeplitzSubshift q r × ZMod p` has a dense forward `ℕ`-orbit under
`skewShiftHomeomorph`. -/
theorem denseRange_skewShiftHomeomorph_iterate
    (q p : ℕ) [NeZero p] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (u : toeplitzSubshift q r × ZMod p) :
    DenseRange (fun n : ℕ ↦
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2)^[n] u) := by
  let Y := toeplitzSubshift q r
  let hY := mapsTo_twoSidedShift_toeplitzSubshift q r
  let σY := subshiftHomeomorph Y hY.1 hY.2
  let S := skewShiftHomeomorph p Y hY.1 hY.2
  change Dense (Set.range fun n : ℕ ↦ S^[n] u)
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨y, i₂⟩, hyU⟩
  have hU' : @IsOpen (Y × ZMod p)
      (skewShiftMetricSpace Y p).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U := by
    rwa [skewShiftMetricSpace_toTopologicalSpace Y p]
  obtain ⟨ε, hε, hball⟩ :=
    (@Metric.isOpen_iff (Y × ZMod p) (skewShiftMetricSpace Y p).toPseudoMetricSpace U).mp
      hU' (y, i₂) hyU
  rcases u with ⟨x, i₁⟩
  let M₁ : ℕ := (i₂ - i₁).val
  have hS_M₁ : S^[M₁] (x, i₁) = (σY^[(M₁ + i₁.val) / p] x, i₂) := by
    rw [skewShiftHomeomorph_iterate_div_mod]
    refine Prod.ext rfl ?_
    dsimp [M₁]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
  let x' : Y := σY^[(M₁ + i₁.val) / p] x
  obtain ⟨M₂, hM₂⟩ := exists_nat_shiftWeightedDist_iterate_lt q hr0 hr1 x' y hε
  refine ⟨S^[M₂ * p + M₁] (x, i₁), hball ?_, M₂ * p + M₁, rfl⟩
  rw [@Metric.mem_ball (Y × ZMod p) (skewShiftMetricSpace Y p).toPseudoMetricSpace,
    skewShiftMetricSpace_dist, Function.iterate_add_apply, hS_M₁]
  change skewShiftDist (S^[M₂ * p] (x', i₂)) (y, i₂) < ε
  rw [skewShiftHomeomorph_iterate_mul_p, skewShiftDist_same, subshiftHomeomorph_iterate_coe]
  exact hM₂

/-- Minimality of `(Y × ZMod p, S)`: for any `q : ℕ`, `p : ℕ` with `[NeZero p]`, and `0 < r < 1`,
`Set.univ` is a minimal closed forward-invariant subset under `skewShiftHomeomorph`. -/
theorem isMinimalSubset_toeplitzSkewShift
    (q p : ℕ) [NeZero p] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Dynamics.IsMinimalSubset
      (skewShiftHomeomorph p (toeplitzSubshift q r)
        (mapsTo_twoSidedShift_toeplitzSubshift q r).1
        (mapsTo_twoSidedShift_toeplitzSubshift q r).2)
      Set.univ := by
  let Y := toeplitzSubshift q r
  let hY := mapsTo_twoSidedShift_toeplitzSubshift q r
  let S := skewShiftHomeomorph p Y hY.1 hY.2
  change Dynamics.IsMinimalSubset S Set.univ
  rw [Dynamics.isMinimalSubset_univ_iff S.continuous]
  obtain ⟨y₀, hy₀⟩ := nonempty_toeplitzSubshift q r
  exact ⟨⟨(⟨y₀, hy₀⟩, 0)⟩, denseRange_skewShiftHomeomorph_iterate q p hr0 hr1⟩

end Papers.arxiv_2204_03902
