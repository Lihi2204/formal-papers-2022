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

public import Papers.arxiv_2211_03227.Isoperimetric
public import Papers.arxiv_2211_03227.ExponentialGrowth
public import Papers.arxiv_2211_03227.Lamplighter

import PaperLib.GroupTheory.Growth.QuasiIsometry

/-!
# Framing the Universal Optimal Coulhon–Saloff-Coste Constant

This module formalizes Section 3.3 (Theorem `thmc0`) of *Coulhon Saloff-Coste isoperimetric
inequalities for finitely generated groups* (`arXiv:2211.03227`): combining the exponential growth
lower bound and Følner box upper bound for the lamplighter group `L = (ℤ/2ℤ) ≀ ℤ` with the
switch-walk-switch generating set `swsGenSet` via the quotient formula `quotient` yields
$C(L, S_{\mathrm{sws}}) \le 2$ under standard Lean axioms; together with the universal lower bound
$1 \le C(G, S)$ (`one_le_optimalCSCConst`) and isomorphism invariance of $C(G, S)$, this frames
the universal infimum over all finitely generated groups and finite symmetric generating sets:
$$1 \le \inf_{(G, S)} C(G, S) \le 2.$$

## Main declarations

- `Papers.«arxiv-2211.03227».two_le_growthRate_swsGenSet`
- `Papers.«arxiv-2211.03227».liminf_folnerLogDiv_swsGenSet_le`
- `Papers.«arxiv-2211.03227».optimalCSCConst_swsGenSet_le_two`
- `Papers.«arxiv-2211.03227».optimalCSCConst_swsGenSet_bounds`
- `Papers.«arxiv-2211.03227».optimalCSCConst_map_mulEquiv`
- `Papers.«arxiv-2211.03227».allOptimalCSCConsts`
- `Papers.«arxiv-2211.03227».universalCSCConst`
- `Papers.«arxiv-2211.03227».one_le_universalCSCConst`
- `Papers.«arxiv-2211.03227».universalCSCConst_le_two`
- `Papers.«arxiv-2211.03227».thmc0`

## Source correspondence

- `main.tex` §3.3 (lines 291–300):
  - Lamplighter upper bound $C(L, S_{\mathrm{sws}}) \le 2$ (line 293, cited from Stankov and
    proved directly here via `quotient`): `optimalCSCConst_swsGenSet_le_two`.
  - `\label{thmc0}` (lines 295–300): `universalCSCConst`, `thmc0`.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2211_03227

section LamplighterUpperBound

/-- Exponential growth rate lower bound `2 ≤ Group.growthRate swsGenSet` for the lamplighter group
with the switch-walk-switch generating set. -/
theorem two_le_growthRate_swsGenSet : (2 : ℝ) ≤ Group.growthRate swsGenSet := by
  refine ge_of_tendsto (Group.tendsto_wordGrowth_rpow_inv swsGenSet) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpow : ((2 : ℝ) ^ n) ≤ (Group.wordGrowth swsGenSet n : ℝ) := by
    exact_mod_cast two_pow_le_wordGrowth_swsGenSet n
  calc
    (2 : ℝ) = ((2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) (by omega)).symm
    _ ≤ (Group.wordGrowth swsGenSet n : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

/-- Logarithmic growth rate lower bound `Real.log 2 ≤ Real.log (Group.growthRate swsGenSet)`. -/
lemma log_two_le_log_growthRate_swsGenSet :
    Real.log 2 ≤ Real.log (Group.growthRate swsGenSet) :=
  Real.log_le_log (by norm_num) two_le_growthRate_swsGenSet

/-- The lamplighter group with `swsGenSet` has strictly positive logarithmic growth rate. -/
lemma zero_lt_log_growthRate_swsGenSet : 0 < Real.log (Group.growthRate swsGenSet) :=
  (Real.log_pos one_lt_two).trans_le log_two_le_log_growthRate_swsGenSet

/-- `Lamplighter` is an infinite group. -/
lemma infinite_lamplighter : Infinite Lamplighter := by
  refine Infinite.of_injective (SemidirectProduct.inr ∘ Multiplicative.ofAdd) ?_
  exact SemidirectProduct.inr_injective.comp Multiplicative.ofAdd.injective

/-- Asymptotic upper bound
`Filter.liminf (folnerLogDiv swsGenSet) Filter.atTop ≤ ENNReal.ofReal (2 * Real.log 2)`. -/
theorem liminf_folnerLogDiv_swsGenSet_le :
    Filter.liminf (folnerLogDiv swsGenSet) Filter.atTop ≤ ENNReal.ofReal (2 * Real.log 2) := by
  let u : ℕ → ℝ := fun n ↦ Real.log (2 * (n : ℝ)) / (n : ℝ) + 2 * Real.log 2
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 (2 * Real.log 2)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hinv
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
      have hraw := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hraw
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ (Real.log 2 * (n : ℝ)⁻¹ + Real.log (n : ℝ) / (n : ℝ)) + 2 * Real.log 2)
        Filter.atTop (𝓝 (2 * Real.log 2)) := by
      simpa only [add_zero, zero_add] using (h1.add h2).add tendsto_const_nhds
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [u]
    rw [Real.log_mul (by norm_num) hn_pos.ne', add_div, div_eq_mul_inv (Real.log 2)]
  have hu_enn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop
      (𝓝 (ENNReal.ofReal (2 * Real.log 2))) :=
    ENNReal.tendsto_ofReal hu_tend
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop, folnerLogDiv swsGenSet n ≤ ENNReal.ofReal (u n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hfol : folnerFn swsGenSet n ≤ ((2 * n * 2 ^ (2 * n) : ℕ) : ℕ∞) :=
      folnerFn_swsGenSet_le hn
    have hfin : folnerFn swsGenSet n ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hfol
    rw [folnerLogDiv_of_ne_top hn hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have htoNat_pos : 0 < (folnerFn swsGenSet n).toNat := by
      have h1 : (1 : ℕ∞) ≤ folnerFn swsGenSet n := one_le_folnerFn swsGenSet n
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hk, ENat.toNat_natCast]
      rw [← hk] at h1
      exact_mod_cast h1
    have htoNat_le : (folnerFn swsGenSet n).toNat ≤ 2 * n * 2 ^ (2 * n) := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hk, ENat.toNat_natCast]
      rw [← hk] at hfol
      exact_mod_cast hfol
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hreal_pos : (0 : ℝ) < ((folnerFn swsGenSet n).toNat : ℝ) := by exact_mod_cast htoNat_pos
    have hreal_le : ((folnerFn swsGenSet n).toNat : ℝ) ≤ (2 * (n : ℝ)) * (2 : ℝ) ^ (2 * n) := by
      exact_mod_cast htoNat_le
    have hlog_le : Real.log ((folnerFn swsGenSet n).toNat : ℝ) ≤
        Real.log (2 * (n : ℝ)) + (2 * (n : ℝ)) * Real.log 2 := by
      calc
        Real.log ((folnerFn swsGenSet n).toNat : ℝ)
            ≤ Real.log ((2 * (n : ℝ)) * (2 : ℝ) ^ (2 * n)) := Real.log_le_log hreal_pos hreal_le
        _ = Real.log (2 * (n : ℝ)) + Real.log ((2 : ℝ) ^ (2 * n)) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (2 * (n : ℝ)) + (2 * (n : ℝ)) * Real.log 2 := by
            rw [Real.log_pow]; push_cast; ring
    have hdiv_le : Real.log ((folnerFn swsGenSet n).toNat : ℝ) / (n : ℝ) ≤
        (Real.log (2 * (n : ℝ)) + (2 * (n : ℝ)) * Real.log 2) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hn_pos.le
    refine hdiv_le.trans_eq ?_
    dsimp only [u]
    rw [add_div, mul_assoc 2 (n : ℝ) (Real.log 2), mul_comm (n : ℝ) (Real.log 2),
      ← mul_assoc 2 (Real.log 2) (n : ℝ), mul_div_cancel_right₀ _ hn_pos.ne']
  calc
    Filter.liminf (folnerLogDiv swsGenSet) Filter.atTop
        ≤ Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop :=
          Filter.liminf_le_liminf hle_ev
    _ = ENNReal.ofReal (2 * Real.log 2) := hu_enn.liminf_eq

/-- Upper bound $C(L, S_{\mathrm{sws}}) \le 2$ for the lamplighter group `L = (ℤ/2ℤ) ≀ ℤ`
with the switch-walk-switch generating set `swsGenSet`. -/
theorem optimalCSCConst_swsGenSet_le_two : optimalCSCConst swsGenSet ≤ 2 := by
  rw [quotient isSymmetricGeneratingSet_swsGenSet zero_lt_log_growthRate_swsGenSet]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc
    Filter.liminf (folnerLogDiv swsGenSet) Filter.atTop /
        ENNReal.ofReal (Real.log (Group.growthRate swsGenSet))
        ≤ ENNReal.ofReal (2 * Real.log 2) / ENNReal.ofReal (Real.log 2) :=
          ENNReal.div_le_div liminf_folnerLogDiv_swsGenSet_le
            (ENNReal.ofReal_le_ofReal log_two_le_log_growthRate_swsGenSet)
    _ = ENNReal.ofReal ((2 * Real.log 2) / Real.log 2) :=
        (ENNReal.ofReal_div_of_pos hlog2_pos).symm
    _ = 2 := by
        rw [mul_div_cancel_right₀ _ hlog2_pos.ne', ENNReal.ofReal_ofNat]

/-- Two-sided framing $1 \le C(L, S_{\mathrm{sws}}) \le 2$ for the lamplighter group
with the switch-walk-switch generating set. -/
theorem optimalCSCConst_swsGenSet_bounds :
    1 ≤ optimalCSCConst swsGenSet ∧ optimalCSCConst swsGenSet ≤ 2 :=
  ⟨one_le_optimalCSCConst isSymmetricGeneratingSet_swsGenSet, optimalCSCConst_swsGenSet_le_two⟩

end LamplighterUpperBound

section IsomorphismInvariance

variable {G H : Type*} [Group G] [Group H]

private lemma growthInverse_map_mulEquiv (e : G ≃* H) (S : Finset G) (v : ℝ) :
    growthInverse (S.map (e : G ≃ H).toEmbedding) v = growthInverse S v := by
  simp only [growthInverse_def, Group.wordGrowth_map_mulEquiv]

private lemma innerBoundary_map_mulEquiv (e : G ≃* H) (S Ω : Finset G) :
    innerBoundary (S.map (e : G ≃ H).toEmbedding) (Ω.map (e : G ≃ H).toEmbedding) =
      (innerBoundary S Ω).map (e : G ≃ H).toEmbedding := by
  ext y
  simp only [mem_innerBoundary_iff, Finset.mem_map, Equiv.toEmbedding_apply,
    MulEquiv.coe_toEquiv]
  constructor
  · rintro ⟨⟨x, hxΩ, rfl⟩, t, ⟨s, hsS, rfl⟩, hnot⟩
    refine ⟨x, ⟨hxΩ, s, hsS, fun hxs ↦ hnot ⟨x * s, hxs, map_mul e x s⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxΩ, s, hsS, hxs⟩, rfl⟩
    refine ⟨⟨x, hxΩ, rfl⟩, e s, ⟨s, hsS, rfl⟩, ?_⟩
    rintro ⟨z, hzΩ, hzeq⟩
    have hz : z = x * s := e.injective (hzeq.trans (map_mul e x s).symm)
    exact hxs (hz ▸ hzΩ)

/-- Admissible Coulhon–Saloff-Coste constant sets are invariant under group isomorphism. -/
lemma cscConstSet_map_mulEquiv (e : G ≃* H) (S : Finset G) :
    cscConstSet (S.map (e : G ≃ H).toEmbedding) = cscConstSet S := by
  classical
  ext c
  simp only [cscConstSet_def, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hH Ω hΩ
    have hΩ' : (Ω.map (e : G ≃ H).toEmbedding).Nonempty := hΩ.map
    have h := hH (Ω.map (e : G ≃ H).toEmbedding) hΩ'
    have hbd := innerBoundary_map_mulEquiv e S Ω
    have hcard_Ω : (Ω.map (e : G ≃ H).toEmbedding).card = Ω.card := Finset.card_map _
    have hcard_bd :
        (innerBoundary (S.map (e : G ≃ H).toEmbedding)
          (Ω.map (e : G ≃ H).toEmbedding)).card = (innerBoundary S Ω).card := by
      rw [hbd, Finset.card_map]
    have hgi : growthInverse (S.map (e : G ≃ H).toEmbedding)
        ((1 + α) * ((Ω.map (e : G ≃ H).toEmbedding).card : ℝ)) =
        growthInverse S ((1 + α) * (Ω.card : ℝ)) := by
      rw [hcard_Ω, growthInverse_map_mulEquiv]
    convert h using 1
    · rw [hgi]
    · convert (show ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) =
        ((innerBoundary (S.map (e : G ≃ H).toEmbedding)
          (Ω.map (e : G ≃ H).toEmbedding)).card : ℝ≥0∞) /
          ((Ω.map (e : G ≃ H).toEmbedding).card : ℝ≥0∞) by rw [hcard_bd, hcard_Ω])
  · intro hG Ω' hΩ'
    let Ω : Finset G := Ω'.map (e.symm : H ≃ G).toEmbedding
    have hΩ : Ω.Nonempty := hΩ'.map
    have hΩ_eq : Ω.map (e : G ≃ H).toEmbedding = Ω' := by
      ext y
      simp only [Ω, Finset.mem_map, Equiv.toEmbedding_apply, MulEquiv.coe_toEquiv]
      exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by
          have : y = z := by rw [← hxy, ← hzx, e.apply_symm_apply]
          exact this ▸ hz,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have h := hG Ω hΩ
    have hbd := innerBoundary_map_mulEquiv e S Ω
    have hcard_Ω : Ω'.card = Ω.card := by rw [← hΩ_eq, Finset.card_map]
    have hcard_bd : (innerBoundary (S.map (e : G ≃ H).toEmbedding) Ω').card =
        (innerBoundary S Ω).card := by
      rw [← hΩ_eq, hbd, Finset.card_map]
    have hgi : growthInverse (S.map (e : G ≃ H).toEmbedding) ((1 + α) * (Ω'.card : ℝ)) =
        growthInverse S ((1 + α) * (Ω.card : ℝ)) := by
      rw [hcard_Ω, growthInverse_map_mulEquiv]
    convert h using 1
    · rw [hgi]
    · convert (show ((innerBoundary (S.map (e : G ≃ H).toEmbedding) Ω').card : ℝ≥0∞) /
          (Ω'.card : ℝ≥0∞) = ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞) by
        rw [hcard_bd, hcard_Ω])

/-- The optimal Coulhon–Saloff-Coste constant $C(G, S)$ is invariant under group isomorphism. -/
theorem optimalCSCConst_map_mulEquiv (e : G ≃* H) (S : Finset G) :
    optimalCSCConst (S.map (e : G ≃ H).toEmbedding) = optimalCSCConst S := by
  rw [optimalCSCConst_def, optimalCSCConst_def, cscConstSet_map_mulEquiv]

end IsomorphismInvariance

section UniversalConstant

universe u

/-- The set of optimal Coulhon–Saloff-Coste constants $C(G, S)$ over all finitely generated groups
`G : Type u` equipped with a finite symmetric generating set `S : Finset G`. -/
def allOptimalCSCConsts : Set ℝ≥0∞ :=
  {x : ℝ≥0∞ | ∃ (G : Type u) (_ : Group G) (S : Finset G),
    Group.IsSymmetricGeneratingSet (S : Set G) ∧ optimalCSCConst S = x}

/-- Definitional unfolding of `allOptimalCSCConsts`. -/
lemma allOptimalCSCConsts_def :
    allOptimalCSCConsts.{u} =
      {x : ℝ≥0∞ | ∃ (G : Type u) (_ : Group G) (S : Finset G),
        Group.IsSymmetricGeneratingSet (S : Set G) ∧ optimalCSCConst S = x} := rfl

/-- The universal optimal multiplicative outer constant $\inf_{(G, S)} C(G, S)$ over all finitely
generated groups `G : Type u` and finite symmetric generating sets `S`. -/
noncomputable def universalCSCConst : ℝ≥0∞ :=
  sInf allOptimalCSCConsts.{u}

/-- Definitional unfolding of `universalCSCConst`. -/
lemma universalCSCConst_def :
    universalCSCConst.{u} = sInf allOptimalCSCConsts.{u} := rfl

/-- Universal lower bound $1 \le \inf_{(G, S)} C(G, S)$. -/
theorem one_le_universalCSCConst : 1 ≤ universalCSCConst.{u} := by
  rw [universalCSCConst_def]
  refine le_sInf ?_
  rintro x ⟨G, _, S, hS, rfl⟩
  exact one_le_optimalCSCConst hS

/-- Universal upper bound $\inf_{(G, S)} C(G, S) \le 2$, witnessed by the lamplighter group with
the switch-walk-switch generating set lifted to universe `u`. -/
theorem universalCSCConst_le_two : universalCSCConst.{u} ≤ 2 := by
  let e : Lamplighter ≃* ULift.{u} Lamplighter := MulEquiv.ulift.symm
  let S' : Finset (ULift.{u} Lamplighter) :=
    swsGenSet.map (e : Lamplighter ≃ ULift.{u} Lamplighter).toEmbedding
  have hS'_coe : (S' : Set (ULift.{u} Lamplighter)) = e '' (swsGenSet : Set Lamplighter) := by
    simp [S', Finset.coe_map]
  have hS' : Group.IsSymmetricGeneratingSet (S' : Set (ULift.{u} Lamplighter)) := by
    rw [hS'_coe]
    exact isSymmetricGeneratingSet_swsGenSet.image_mulEquiv e
  have hmem : optimalCSCConst S' ∈ allOptimalCSCConsts.{u} :=
    ⟨ULift.{u} Lamplighter, inferInstance, S', hS', rfl⟩
  rw [universalCSCConst_def]
  calc
    sInf allOptimalCSCConsts.{u} ≤ optimalCSCConst S' := sInf_le hmem
    _ = optimalCSCConst swsGenSet := optimalCSCConst_map_mulEquiv e swsGenSet
    _ ≤ 2 := optimalCSCConst_swsGenSet_le_two

/-- **Framing the optimal universal multiplicative outer constant in the Coulhon–Saloff-Coste
inequality**: over all couples `(G, S)` of a finitely generated group `G : Type u` and a finite
symmetric generating set `S`,
$$1 \le \inf_{(G, S)} C(G, S) \le 2.$$ -/
theorem thmc0 : 1 ≤ universalCSCConst.{u} ∧ universalCSCConst.{u} ≤ 2 :=
  ⟨one_le_universalCSCConst.{u}, universalCSCConst_le_two.{u}⟩

end UniversalConstant

end Papers.arxiv_2211_03227
