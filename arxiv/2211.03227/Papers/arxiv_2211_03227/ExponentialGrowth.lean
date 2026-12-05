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

public import Papers.arxiv_2211_03227.FolnerEquivalence
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Exponential Growth Formula for Optimal Coulhon–Saloff-Coste Constants

This module formalizes the Remark following Theorem `quotient` and Theorem `quotient` of
*Coulhon Saloff-Coste isoperimetric inequalities for finitely generated groups*
(`arXiv:2211.03227`): the Fekete log-growth limit $\lim_{n \to \infty} \ln |B_S(n)| / n =
\inf_{n \ge 1} \ln |B_S(n)| / n = \ln \omega(S)$, its strict positivity characterization of
exponential growth, the normalized log-Følner sequence `folnerLogDiv` taking values in
$\mathbb{R}_{\ge 0}^\infty$ together with its characterization of non-amenability via infinite
values, and the asymptotic quotient formula
$$C(G, S) = \frac{\liminf_{n \to \infty} \ln(\mathrm{F\o l}_S(n)) / n}
{\lim_{n \to \infty} \ln |B_S(n)| / n}$$
for groups of exponential growth. (The cited external example of Erschler–Zheng motivating the use
of $\liminf$ over $[0, \infty]$ is noted as background only.)

## Main declarations

- `Papers.«arxiv-2211.03227».subadditive_log_wordGrowth`
- `Papers.«arxiv-2211.03227».tendsto_log_wordGrowth_div`
- `Papers.«arxiv-2211.03227».log_growthRate_eq_subadditive_lim`
- `Papers.«arxiv-2211.03227».log_growthRate_eq_sInf`
- `Papers.«arxiv-2211.03227».zero_lt_log_growthRate_iff_hasExponentialGrowth`
- `Papers.«arxiv-2211.03227».folnerLogDiv`
- `Papers.«arxiv-2211.03227».exists_folnerFn_eq_top_iff_not_hasFoelnerSets`
- `Papers.«arxiv-2211.03227».exists_folnerLogDiv_eq_top_iff_not_hasFoelnerSets`
- `Papers.«arxiv-2211.03227».exists_folnerFn_eq_top_iff_not_amenable`
- `Papers.«arxiv-2211.03227».exists_folnerLogDiv_eq_top_iff_not_amenable`
- `Papers.«arxiv-2211.03227».optimalFolnerGrowthConst_eq_liminf_div`
- `Papers.«arxiv-2211.03227».quotient`
- `Papers.«arxiv-2211.03227».quotient_of_hasExponentialGrowth`

## Source correspondence

- `main.tex` §3.2 (lines 258–290) and §4.4 (lines 596–643):
  - `\label{quotient}` (line 260, proved lines 596–643):
    `optimalFolnerGrowthConst_eq_liminf_div`, `quotient`, `quotient_of_hasExponentialGrowth`.
  - Remark following `\label{quotient}` (lines 268–289):
    `subadditive_log_wordGrowth`, `tendsto_log_wordGrowth_div`, `log_growthRate_eq_subadditive_lim`,
    `log_growthRate_eq_sInf`, `zero_le_log_growthRate`,
    `zero_lt_log_growthRate_iff_hasExponentialGrowth`, `folnerLogDiv`,
    `exists_folnerFn_eq_top_iff_not_hasFoelnerSets`,
    `exists_folnerLogDiv_eq_top_iff_not_hasFoelnerSets`,
    `exists_folnerFn_eq_top_iff_not_amenable`, `exists_folnerLogDiv_eq_top_iff_not_amenable`,
    `liminf_folnerLogDiv_eq_top_of_not_hasFoelnerSets`.
-/

@[expose] public section

open scoped ENNReal Topology symmDiff Pointwise

namespace Papers.arxiv_2211_03227

section LogGrowthLimit

variable {G : Type*} [Group G]

/-- The logarithmic word-growth sequence `n ↦ Real.log (Group.wordGrowth S n : ℝ)` is
subadditive. -/
lemma subadditive_log_wordGrowth (S : Finset G) :
    Subadditive (fun n : ℕ ↦ Real.log (Group.wordGrowth S n : ℝ)) := by
  intro m n
  have hm : (0 : ℝ) < (Group.wordGrowth S m : ℝ) := by exact_mod_cast Group.wordGrowth_pos S m
  have hn : (0 : ℝ) < (Group.wordGrowth S n : ℝ) := by exact_mod_cast Group.wordGrowth_pos S n
  have hmn : (0 : ℝ) < (Group.wordGrowth S (m + n) : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S (m + n)
  have hle : (Group.wordGrowth S (m + n) : ℝ) ≤
      (Group.wordGrowth S m : ℝ) * (Group.wordGrowth S n : ℝ) := by
    exact_mod_cast Group.wordGrowth_add_le S m n
  calc
    Real.log (Group.wordGrowth S (m + n) : ℝ)
        ≤ Real.log ((Group.wordGrowth S m : ℝ) * (Group.wordGrowth S n : ℝ)) :=
          Real.log_le_log hmn hle
    _ = Real.log (Group.wordGrowth S m : ℝ) + Real.log (Group.wordGrowth S n : ℝ) :=
          Real.log_mul hm.ne' hn.ne'

/-- Lower boundedness of `n ↦ Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ)`. -/
lemma bddBelow_log_wordGrowth_div (S : Finset G) :
    BddBelow (Set.range fun n : ℕ ↦ Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : (1 : ℝ) ≤ (Group.wordGrowth S n : ℝ) := by
    exact_mod_cast Group.one_le_wordGrowth S n
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)

/-- Fekete limit for logarithmic word growth:
`Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ)` converges to `Real.log (Group.growthRate S)`. -/
theorem tendsto_log_wordGrowth_div (S : Finset G) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (Real.log (Group.growthRate S))) := by
  have hrate_pos : 0 < Group.growthRate S := zero_lt_one.trans_le (Group.one_le_growthRate S)
  have hcont : Filter.Tendsto (fun n : ℕ ↦ Real.log ((Group.wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹))
      Filter.atTop (𝓝 (Real.log (Group.growthRate S))) :=
    (Real.continuousAt_log hrate_pos.ne').tendsto.comp (Group.tendsto_wordGrowth_rpow_inv S)
  refine hcont.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (Group.wordGrowth S n : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S n
  rw [Real.log_rpow hpos, div_eq_inv_mul]

/-- `Real.log (Group.growthRate S)` coincides with `Subadditive.lim` applied to
`subadditive_log_wordGrowth S`. -/
lemma log_growthRate_eq_subadditive_lim (S : Finset G) :
    Real.log (Group.growthRate S) = (subadditive_log_wordGrowth S).lim :=
  tendsto_nhds_unique (tendsto_log_wordGrowth_div S)
    ((subadditive_log_wordGrowth S).tendsto_lim (bddBelow_log_wordGrowth_div S))

/-- For `1 ≤ n`, `Real.log (Group.growthRate S) ≤ Real.log (Group.wordGrowth S n : ℝ) / n`. -/
lemma log_growthRate_le_div (S : Finset G) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Group.growthRate S) ≤ Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ) := by
  have hrate_pos : 0 < Group.growthRate S := zero_lt_one.trans_le (Group.one_le_growthRate S)
  have hrpow := Group.growthRate_le_rpow S (n := n) (Nat.one_le_iff_ne_zero.mp hn)
  have hpos : (0 : ℝ) < (Group.wordGrowth S n : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S n
  have hlog := Real.log_le_log hrate_pos hrpow
  rwa [Real.log_rpow hpos, inv_mul_eq_div] at hlog

/-- Fekete infimum identity:
`Real.log (Group.growthRate S) = sInf ((fun n ↦ Real.log |B_S(n)| / n) '' Set.Ici 1)`. -/
theorem log_growthRate_eq_sInf (S : Finset G) :
    Real.log (Group.growthRate S) =
      sInf ((fun n : ℕ ↦ Real.log (Group.wordGrowth S n : ℝ) / (n : ℝ)) '' Set.Ici 1) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨Real.log (Group.wordGrowth S 1 : ℝ) / ((1 : ℕ) : ℝ), 1,
        Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact log_growthRate_le_div S hn
  · refine ge_of_tendsto (tendsto_log_wordGrowth_div S) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine csInf_le ((bddBelow_log_wordGrowth_div S).mono (Set.image_subset_range _ _)) ?_
    exact ⟨n, hn, rfl⟩

/-- `0 ≤ Real.log (Group.growthRate S)` for every finite subset `S : Finset G`. -/
lemma zero_le_log_growthRate (S : Finset G) : 0 ≤ Real.log (Group.growthRate S) :=
  Real.log_nonneg (Group.one_le_growthRate S)

/-- `0 < Real.log (Group.growthRate S)` if and only if `1 < Group.growthRate S`. -/
lemma zero_lt_log_growthRate_iff_one_lt_growthRate (S : Finset G) :
    0 < Real.log (Group.growthRate S) ↔ 1 < Group.growthRate S :=
  Real.log_pos_iff (zero_lt_one.trans_le (Group.one_le_growthRate S)).le

/-- For a finite generating set `S` of `G`, `0 < Real.log (Group.growthRate S)` if and only if
`G` has exponential growth. -/
theorem zero_lt_log_growthRate_iff_hasExponentialGrowth {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    0 < Real.log (Group.growthRate S) ↔ Group.HasExponentialGrowth G := by
  rw [zero_lt_log_growthRate_iff_one_lt_growthRate]
  exact ⟨fun hlt ↦ Group.hasExponentialGrowth_iff_exists.mpr ⟨S, hgen, hlt⟩,
    fun hexp ↦ hexp.one_lt_growthRate hgen⟩

end LogGrowthLimit

section FolnerLogDiv

variable {G : Type*} [Group G]

/-- Normalized logarithmic Følner sequence $\frac{\ln(\mathrm{F\o l}_S(n))}{n} \in [0, \infty]$
for `n : ℕ`. -/
noncomputable def folnerLogDiv (S : Finset G) (n : ℕ) : ℝ≥0∞ :=
  ((ENNReal.log ((folnerFn S n : ℕ∞) : ℝ≥0∞)).toENNReal) / (n : ℝ≥0∞)

/-- Definitional unfolding of `folnerLogDiv`. -/
lemma folnerLogDiv_def (S : Finset G) (n : ℕ) :
    folnerLogDiv S n = ((ENNReal.log ((folnerFn S n : ℕ∞) : ℝ≥0∞)).toENNReal) / (n : ℝ≥0∞) := rfl

/-- At `n = 0`, `folnerLogDiv S 0 = 0`. -/
@[simp] lemma folnerLogDiv_zero (S : Finset G) : folnerLogDiv S 0 = 0 := by
  classical
  have hle : folnerFn S 0 ≤ 1 := by
    simpa using folnerFn_le_of_witness (S := S) (Ω := ({1} : Finset G)) (n := 0)
      (Finset.singleton_nonempty 1) (by simp)
  have h0 : folnerFn S 0 = 1 := le_antisymm hle (one_le_folnerFn S 0)
  simp [folnerLogDiv_def, h0]

/-- At `n = 1`, `folnerLogDiv S 1 = 0`. -/
@[simp] lemma folnerLogDiv_one (S : Finset G) : folnerLogDiv S 1 = 0 := by
  simp [folnerLogDiv_def]

/-- When `folnerFn S n = ⊤`, `folnerLogDiv S n = ⊤`. -/
lemma folnerLogDiv_of_eq_top {S : Finset G} {n : ℕ} (htop : folnerFn S n = ⊤) :
    folnerLogDiv S n = ⊤ := by
  rw [folnerLogDiv_def, htop, ENat.toENNReal_top, ENNReal.log_top, EReal.toENNReal_top]
  exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)

private lemma exists_pos_nat_folnerFn_eq {S : Finset G} {n : ℕ} (hfin : folnerFn S n ≠ ⊤) :
    ∃ k : ℕ, 0 < k ∧ (k : ℕ∞) = folnerFn S n ∧ (folnerFn S n).toNat = k := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  have hk_pos : 0 < k := by
    have h1 : (1 : ℕ∞) ≤ (k : ℕ∞) := hk ▸ one_le_folnerFn S n
    exact_mod_cast h1
  exact ⟨k, hk_pos, hk, by rw [← hk, ENat.toNat_natCast]⟩

/-- When `1 ≤ n` and `folnerFn S n ≠ ⊤`, `folnerLogDiv S n` equals
`ENNReal.ofReal (Real.log ((folnerFn S n).toNat : ℝ) / (n : ℝ))`. -/
lemma folnerLogDiv_of_ne_top {S : Finset G} {n : ℕ} (hn : 1 ≤ n) (hfin : folnerFn S n ≠ ⊤) :
    folnerLogDiv S n = ENNReal.ofReal (Real.log ((folnerFn S n).toNat : ℝ) / (n : ℝ)) := by
  obtain ⟨k, hk_pos, hk, hk_eq⟩ := exists_pos_nat_folnerFn_eq hfin
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [folnerLogDiv_def, hk_eq, ← hk, ENat.toENNReal_coe]
  have hcast_k : ((k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
  have hcast_n : ((n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
  rw [hcast_k, ENNReal.log_ofReal_of_pos hk_real_pos, EReal.real_coe_toENNReal, hcast_n,
    ← ENNReal.ofReal_div_of_pos hn_real_pos]

/-- For `1 ≤ n`, `folnerLogDiv S n = ⊤` if and only if `folnerFn S n = ⊤`. -/
lemma folnerLogDiv_eq_top_iff {S : Finset G} {n : ℕ} (hn : 1 ≤ n) :
    folnerLogDiv S n = ⊤ ↔ folnerFn S n = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun h ↦ folnerLogDiv_of_eq_top h⟩
  by_contra hfin
  rw [folnerLogDiv_of_ne_top hn hfin] at htop
  exact ENNReal.ofReal_ne_top htop

/-- The Følner function `folnerFn S n` takes the value `⊤` for some `1 ≤ n` if and only if `G`
does not admit counting-measure Følner sets (`¬ TauCeti.HasFoelnerSets G`). -/
theorem exists_folnerFn_eq_top_iff_not_hasFoelnerSets {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    (∃ n : ℕ, 1 ≤ n ∧ folnerFn S n = ⊤) ↔ ¬ TauCeti.HasFoelnerSets G := by
  classical
  constructor
  · rintro ⟨n, hn, htop⟩ hF
    rw [TauCeti.hasFoelnerSets_iff] at hF
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hε : 0 < 1 / (((S.card : ℝ) + 1) * (n : ℝ)) := by positivity
    obtain ⟨F, hF_ne, hFK⟩ := hF S (1 / (((S.card : ℝ) + 1) * (n : ℝ))) hε
    let Ω : Finset G := F.image Inv.inv
    have hΩ_ne : Ω.Nonempty := hF_ne.image Inv.inv
    have hΩ_card : Ω.card = F.card := Finset.card_image_of_injective F inv_injective
    have hmem_Ω : ∀ y : G, y ∈ Ω ↔ y⁻¹ ∈ F := fun y ↦ by
      simp only [Ω, Finset.mem_image]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, inv_inv]; exact hz,
        fun hy ↦ ⟨y⁻¹, hy, inv_inv y⟩⟩
    have hsub : (innerBoundary S Ω).image Inv.inv ⊆ S.biUnion fun s ↦ F \ (s • F) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxΩ, s, hs, hxsΩ⟩ := mem_innerBoundary_iff.mp hx
      refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_sdiff.mpr ⟨(hmem_Ω x).mp hxΩ, ?_⟩⟩
      intro hsmem
      obtain ⟨z, hzF, hsz⟩ := Finset.mem_smul_finset.mp hsmem
      have hmul : s⁻¹ * x⁻¹ = z := by
        rw [smul_eq_mul] at hsz
        rw [← hsz, inv_mul_cancel_left]
      apply hxsΩ
      rw [hmem_Ω, mul_inv_rev, hmul]
      exact hzF
    have hbd_le : (innerBoundary S Ω).card ≤ ∑ s ∈ S, ((s • F) ∆ F).card := by
      calc
        (innerBoundary S Ω).card
            = ((innerBoundary S Ω).image Inv.inv).card :=
              (Finset.card_image_of_injective _ inv_injective).symm
        _ ≤ (S.biUnion fun s ↦ F \ (s • F)).card := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ S, (F \ (s • F)).card := Finset.card_biUnion_le
        _ ≤ ∑ s ∈ S, ((s • F) ∆ F).card := by
              refine Finset.sum_le_sum fun s _ ↦ Finset.card_le_card ?_
              intro y hy
              exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hy))
    have hsum_real : ((innerBoundary S Ω).card : ℝ) ≤
        ((S.card : ℝ) / ((S.card : ℝ) + 1)) * ((Ω.card : ℝ) / (n : ℝ)) := by
      have hbd_real : ((innerBoundary S Ω).card : ℝ) ≤ ∑ s ∈ S, (((s • F) ∆ F).card : ℝ) := by
        exact_mod_cast hbd_le
      calc
        ((innerBoundary S Ω).card : ℝ)
            ≤ ∑ s ∈ S, (((s • F) ∆ F).card : ℝ) := hbd_real
        _ ≤ ∑ _s ∈ S, (1 / (((S.card : ℝ) + 1) * (n : ℝ))) * (F.card : ℝ) :=
              Finset.sum_le_sum fun s hs ↦ (hFK s hs).le
        _ = (S.card : ℝ) * ((1 / (((S.card : ℝ) + 1) * (n : ℝ))) * (F.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * ((Ω.card : ℝ) / (n : ℝ)) := by
              rw [hΩ_card]; field_simp
    have hfrac_le : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hle_div : ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ) / (n : ℝ) :=
      hsum_real.trans (by
        calc
          ((S.card : ℝ) / ((S.card : ℝ) + 1)) * ((Ω.card : ℝ) / (n : ℝ))
              ≤ 1 * ((Ω.card : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hfrac_le (by positivity)
          _ = (Ω.card : ℝ) / (n : ℝ) := one_mul _)
    have hle : (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ) := by
      rwa [le_div_iff₀ hn_pos, mul_comm] at hle_div
    have hfol_le : folnerFn S n ≤ (Ω.card : ℕ∞) := folnerFn_le_of_witness hΩ_ne hle
    rw [htop] at hfol_le
    exact ENat.natCast_ne_top Ω.card (top_le_iff.mp hfol_le)
  · intro hnot
    by_contra hF
    apply hnot
    rw [TauCeti.hasFoelnerSets_iff]
    intro K ε hε
    let M : ℕ := max (K.sup (Group.wordLength (S : Set G))) 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε)
    let n : ℕ := max m 1
    have hn : 1 ≤ n := le_max_right m 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt_n : (2 * (M : ℝ)) / ε < (n : ℝ) := hm.trans_le (by exact_mod_cast le_max_left m 1)
    have hfin : folnerFn S n < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hF ⟨n, hn, htop⟩
    obtain ⟨Ω, hΩ_ne, hΩ_le, _⟩ := exists_witness_eq_folnerFn S hfin
    let F : Finset G := Ω.image Inv.inv
    have hF_ne : F.Nonempty := hΩ_ne.image Inv.inv
    have hF_card : F.card = Ω.card := Finset.card_image_of_injective Ω inv_injective
    have hmem_F : ∀ y : G, y ∈ F ↔ y⁻¹ ∈ Ω := fun y ↦ by
      simp only [F, Finset.mem_image]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, inv_inv]; exact hz,
        fun hy ↦ ⟨y⁻¹, hy, inv_inv y⟩⟩
    refine ⟨F, hF_ne, fun g hg ↦ ?_⟩
    have hcard_sdiff : (g • F \ F).card = (F \ (g • F)).card := by
      have h1 : (g • F \ F).card + (g • F ∩ F).card = (g • F).card :=
        Finset.card_sdiff_add_card_inter _ _
      have h2 : (F \ (g • F)).card + (F ∩ (g • F)).card = F.card :=
        Finset.card_sdiff_add_card_inter _ _
      rw [Finset.card_smul_finset] at h1
      rw [Finset.inter_comm] at h1
      omega
    have hmap_sub : (F \ (g • F)).image Inv.inv ⊆ massTransportSet Ω g := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyF, hy_not⟩ := Finset.mem_sdiff.mp hy
      refine mem_massTransportSet_iff.mpr ⟨(hmem_F y).mp hyF, fun hxg ↦ hy_not ?_⟩
      refine Finset.mem_smul_finset.mpr ⟨g⁻¹ * y, ?_, by simp [smul_eq_mul]⟩
      rw [hmem_F, mul_inv_rev, inv_inv]
      exact hxg
    have hmt_le : (F \ (g • F)).card ≤ (massTransportSet Ω g).card := by
      calc
        (F \ (g • F)).card
            = ((F \ (g • F)).image Inv.inv).card :=
              (Finset.card_image_of_injective _ inv_injective).symm
        _ ≤ (massTransportSet Ω g).card := Finset.card_le_card hmap_sub
    have hlen_le : Group.wordLength (S : Set G) g ≤ M :=
      (Finset.le_sup (f := Group.wordLength (S : Set G)) hg).trans (le_max_left _ _)
    have hsd_le : (((g • F) ∆ F).card : ℝ) ≤ 2 * (M : ℝ) * ((innerBoundary S Ω).card : ℝ) := by
      have hsd_union : ((g • F) ∆ F).card ≤ 2 * (F \ (g • F)).card := by
        rw [Finset.symmDiff_def]
        exact (Finset.card_union_le _ _).trans_eq (by rw [hcard_sdiff, two_mul])
      have hnat : ((g • F) ∆ F).card ≤ 2 * (M * (innerBoundary S Ω).card) := by
        exact hsd_union.trans (Nat.mul_le_mul_left 2
          (hmt_le.trans ((lemmatransport hS Ω g).trans (Nat.mul_le_mul_right _ hlen_le))))
      have hreal : (((g • F) ∆ F).card : ℝ) ≤ (2 * (M * (innerBoundary S Ω).card) : ℕ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    have hbd_div : ((innerBoundary S Ω).card : ℝ) ≤ (F.card : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos, mul_comm, hF_card]
      exact hΩ_le
    have h2M_lt : (2 * (M : ℝ)) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ hε] at hlt_n
      linarith
    have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF_ne.card_pos
    calc
      (((g • F) ∆ F).card : ℝ)
          ≤ 2 * (M : ℝ) * ((innerBoundary S Ω).card : ℝ) := hsd_le
      _ ≤ 2 * (M : ℝ) * ((F.card : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd_div (by positivity)
      _ = ((2 * (M : ℝ)) / (n : ℝ)) * (F.card : ℝ) := by ring
      _ < ε * (F.card : ℝ) := mul_lt_mul_of_pos_right h2M_lt hF_pos

/-- The normalized log-Følner sequence `folnerLogDiv S n` takes the value `⊤` for some `1 ≤ n`
if and only if `G` does not admit Følner sets (`¬ TauCeti.HasFoelnerSets G`). -/
theorem exists_folnerLogDiv_eq_top_iff_not_hasFoelnerSets {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    (∃ n : ℕ, 1 ≤ n ∧ folnerLogDiv S n = ⊤) ↔ ¬ TauCeti.HasFoelnerSets G := by
  refine (exists_congr fun n ↦ and_congr_right fun hn ↦ folnerLogDiv_eq_top_iff hn).trans ?_
  exact exists_folnerFn_eq_top_iff_not_hasFoelnerSets hS

/-- For a discrete group `G`, `folnerFn S n = ⊤` for some `1 ≤ n` if and only if `G` is
non-amenable. -/
theorem exists_folnerFn_eq_top_iff_not_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    (∃ n : ℕ, 1 ≤ n ∧ folnerFn S n = ⊤) ↔ ¬ TauCeti.Amenable G := by
  rw [TauCeti.amenable_iff_hasFoelnerSets]
  exact exists_folnerFn_eq_top_iff_not_hasFoelnerSets hS

/-- For a discrete group `G`, `folnerLogDiv S n = ⊤` for some `1 ≤ n` if and only if `G` is
non-amenable. -/
theorem exists_folnerLogDiv_eq_top_iff_not_amenable [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G)) :
    (∃ n : ℕ, 1 ≤ n ∧ folnerLogDiv S n = ⊤) ↔ ¬ TauCeti.Amenable G := by
  rw [TauCeti.amenable_iff_hasFoelnerSets]
  exact exists_folnerLogDiv_eq_top_iff_not_hasFoelnerSets hS

/-- If `G` does not admit Følner sets, then `Filter.liminf (folnerLogDiv S) Filter.atTop = ⊤`. -/
lemma liminf_folnerLogDiv_eq_top_of_not_hasFoelnerSets {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hnot : ¬ TauCeti.HasFoelnerSets G) :
    Filter.liminf (folnerLogDiv S) Filter.atTop = ⊤ := by
  obtain ⟨N, _, hNtop⟩ := (exists_folnerFn_eq_top_iff_not_hasFoelnerSets hS).mpr hnot
  refine top_le_iff.mp (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have htop_n : folnerFn S n = ⊤ := top_le_iff.mp (hNtop ▸ folnerFn_mono S hn)
  exact (folnerLogDiv_of_eq_top htop_n).ge

end FolnerLogDiv

section QuotientTheorem

variable {G : Type*} [Group G]

private lemma tendsto_log_card_wordBallReal_sub_div (S : Finset G) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (ρ : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((wordBallReal S (c₀ * (n : ℝ) - ρ)).card : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (c₀ * Real.log (Group.growthRate S))) := by
  have hlin : Filter.Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) - ρ) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b + ρ) / c₀)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : (b + ρ) / c₀ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have hmul : b + ρ < c₀ * (n : ℝ) := by
      rwa [div_lt_iff₀ hc₀, mul_comm] at hlt
    linarith
  have hm_atTop : Filter.Tendsto (fun n : ℕ ↦ ⌊c₀ * (n : ℝ) - ρ⌋₊) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (hlin.eventually (Filter.eventually_ge_atTop (b : ℝ))).exists_forall_of_atTop
    exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩
  have hm_ratio : Filter.Tendsto (fun n : ℕ ↦ (⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 c₀) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlow : Filter.Tendsto (fun n : ℕ ↦ c₀ - (ρ + 1) * (n : ℝ)⁻¹) Filter.atTop (𝓝 c₀) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    have hhigh : Filter.Tendsto (fun n : ℕ ↦ c₀ - ρ * (n : ℝ)⁻¹) Filter.atTop (𝓝 c₀) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1, hlin.eventually_ge_atTop 0] with n hn _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfloor_lt : c₀ * (n : ℝ) - ρ - 1 < (⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (c₀ * (n : ℝ) - ρ)]
      rw [le_div_iff₀ hn_pos, sub_mul, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1, hlin.eventually_ge_atTop 0] with n hn hr
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hfloor_le : (⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) ≤ c₀ * (n : ℝ) - ρ := Nat.floor_le hr
      rw [div_le_iff₀ hn_pos, sub_mul, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      linarith
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (Group.wordGrowth S ⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) /
        (⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ)) * ((⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 (Real.log (Group.growthRate S) * c₀)) :=
    ((tendsto_log_wordGrowth_div S).comp hm_atTop).mul hm_ratio
  rw [mul_comm (Real.log (Group.growthRate S)) c₀] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hm_atTop.eventually (Filter.eventually_ge_atTop 1), hlin.eventually_ge_atTop 0]
    with n _ hm1 hr0
  have hm_pos : (0 : ℝ) < (⌊c₀ * (n : ℝ) - ρ⌋₊ : ℝ) := by exact_mod_cast hm1
  rw [card_wordBallReal_of_nonneg hr0, div_mul_div_cancel₀ hm_pos.ne']

/-- Upper bound for `quotient`: every constant `c ∈ folnerGrowthConstSet S` satisfies
`c ≤ Filter.liminf (folnerLogDiv S) Filter.atTop / ENNReal.ofReal (Real.log (Group.growthRate S))`
when `0 < Real.log (Group.growthRate S)`. -/
lemma le_liminf_div_of_mem_folnerGrowthConstSet {S : Finset G}
    (hexp : 0 < Real.log (Group.growthRate S)) {c : ℝ≥0∞} (hc : c ∈ folnerGrowthConstSet S) :
    c ≤ Filter.liminf (folnerLogDiv S) Filter.atTop /
      ENNReal.ofReal (Real.log (Group.growthRate S)) := by
  by_cases hc0 : c = 0
  · subst hc0; exact zero_le
  rw [folnerGrowthConstSet_def] at hc
  obtain ⟨hc_top, α, ρ, _, _, hbound⟩ := hc
  let γ : ℝ := Real.log (Group.growthRate S)
  let Γ : ℝ≥0∞ := ENNReal.ofReal γ
  have hΓ_pos : 0 < Γ := ENNReal.ofReal_pos.mpr hexp
  have hΓ_ne0 : Γ ≠ 0 := hΓ_pos.ne'
  have hΓ_ne_top : Γ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hΓ_ne0) (Or.inl hΓ_ne_top)]
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top
  let u : ℕ → ℝ := fun n ↦
    (Real.log ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ) - Real.log (1 + α)) / (n : ℝ)
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 (c.toReal * γ)) := by
    have h1 := tendsto_log_card_wordBallReal_sub_div S hc_pos ρ
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + α) * (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hinv
    have hsub : Filter.Tendsto (fun n : ℕ ↦
        Real.log ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ) / (n : ℝ) -
          Real.log (1 + α) * (n : ℝ)⁻¹) Filter.atTop (𝓝 (c.toReal * γ)) := by
      simpa only [sub_zero] using h1.sub h2
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    simp only [u]
    ring
  have hu_enn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop
      (𝓝 (ENNReal.ofReal (c.toReal * γ))) :=
    ENNReal.tendsto_ofReal hu_tend
  have hu_liminf : Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop =
      ENNReal.ofReal (c.toReal * γ) := hu_enn.liminf_eq
  have hle_ev : ∀ᶠ n in Filter.atTop, ENNReal.ofReal (u n) ≤ folnerLogDiv S n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    by_cases htop : folnerFn S n = ⊤
    · rw [folnerLogDiv_of_eq_top htop]
      exact le_top
    · rw [folnerLogDiv_of_ne_top hn htop]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1α_pos : 0 < 1 + α := by linarith
      obtain ⟨k, hk_pos, hk, hk_eq⟩ := exists_pos_nat_folnerFn_eq htop
      have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      rw [hk_eq]
      by_cases hr_neg : c.toReal * (n : ℝ) - ρ < 0
      · have hu_nonpos : u n ≤ 0 := by
          simp only [u, wordBallReal_of_neg hr_neg, Finset.card_empty, Nat.cast_zero,
            Real.log_zero, zero_sub]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg (by linarith)))
            hn_pos.le
        exact hu_nonpos.trans (div_nonneg (Real.log_nonneg hk_ge1) hn_pos.le)
      · have hr_nonneg : 0 ≤ c.toReal * (n : ℝ) - ρ := not_lt.mp hr_neg
        have hcard_pos : (0 : ℝ) < ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ) := by
          exact_mod_cast one_le_card_wordBallReal hr_nonneg
        have hb := hbound n hn
        rw [← hk, ENat.toENNReal_coe] at hb
        have hb_mul : ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ≥0∞) ≤
            (k : ℝ≥0∞) * ENNReal.ofReal (1 + α) :=
          (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr h1α_pos))
            (Or.inl ENNReal.ofReal_ne_top)).mp hb
        rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hk_real_pos.le] at hb_mul
        have hb_real : ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ) ≤
            (k : ℝ) * (1 + α) :=
          (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hk_real_pos.le h1α_pos.le) hb_mul).trans_eq'
            (ENNReal.toReal_natCast _)
        have hlog_le : Real.log ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ) ≤
            Real.log (k : ℝ) + Real.log (1 + α) := by
          calc
            Real.log ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ)
                ≤ Real.log ((k : ℝ) * (1 + α)) := Real.log_le_log hcard_pos hb_real
            _ = Real.log (k : ℝ) + Real.log (1 + α) := Real.log_mul hk_real_pos.ne' h1α_pos.ne'
        simp only [u]
        exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hlog_le) hn_pos.le
  calc
    c * Γ = ENNReal.ofReal c.toReal * ENNReal.ofReal γ := by rw [hc_eq]
    _ = ENNReal.ofReal (c.toReal * γ) := (ENNReal.ofReal_mul hc_pos.le).symm
    _ = Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop := hu_liminf.symm
    _ ≤ Filter.liminf (folnerLogDiv S) Filter.atTop := Filter.liminf_le_liminf hle_ev

/-- Lower-bound witness for `quotient`: every `c` strictly below
`Filter.liminf (folnerLogDiv S) Filter.atTop / ENNReal.ofReal (Real.log (Group.growthRate S))`
belongs to `folnerGrowthConstSet S`. -/
lemma mem_folnerGrowthConstSet_of_lt_liminf_div {S : Finset G} {c : ℝ≥0∞}
    (hc : c < Filter.liminf (folnerLogDiv S) Filter.atTop /
      ENNReal.ofReal (Real.log (Group.growthRate S))) :
    c ∈ folnerGrowthConstSet S := by
  by_cases hc0 : c = 0
  · subst hc0; exact zero_mem_folnerGrowthConstSet S
  have hc_top : c ≠ ⊤ := hc.ne_top
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_top
  have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top
  let γ : ℝ := Real.log (Group.growthRate S)
  let L : ℝ≥0∞ := Filter.liminf (folnerLogDiv S) Filter.atTop
  have hcΓ_lt : ENNReal.ofReal (c.toReal * γ) < L := by
    rw [ENNReal.ofReal_mul hc_pos.le, hc_eq]
    exact ENNReal.mul_lt_of_lt_div hc
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hcΓ_lt
  let b : ℝ := y.toReal
  have hy_eq : ENNReal.ofReal b = y := ENNReal.ofReal_toReal hy_lt.ne_top
  have hcγ_lt_b : c.toReal * γ < b := by
    rw [← hy_eq] at hy_gt
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hy_gt).1
  have hb_lt_L : ENNReal.ofReal b < L := hy_eq.symm ▸ hy_lt
  have hev_fol : ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal b < folnerLogDiv S n :=
    Filter.eventually_lt_of_lt_liminf hb_lt_L
  have hev_ball : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) / (n : ℝ) < b := by
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ Real.log ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 (c.toReal * γ)) := by
      simpa only [sub_zero] using tendsto_log_card_wordBallReal_sub_div S hc_pos 0
    exact htend.eventually (gt_mem_nhds hcγ_lt_b)
  obtain ⟨N, hN⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hev_fol.and hev_ball)).exists_forall_of_atTop
  let α : ℝ := ((wordBallReal S (c.toReal * (N : ℝ))).card : ℝ)
  have hα_nonneg : 0 ≤ α := Nat.cast_nonneg _
  rw [folnerGrowthConstSet_def]
  refine ⟨hc_top, α, 0, hα_nonneg, le_rfl, fun n hn ↦ ?_⟩
  rw [sub_zero]
  by_cases hnN : N ≤ n
  · obtain ⟨_, hb_fol, hball_lt⟩ := hN n hnN
    by_cases htop : folnerFn S n = ⊤
    · rw [htop, ENat.toENNReal_top]
      exact le_top
    · obtain ⟨k, hk_pos, hk, hk_eq⟩ := exists_pos_nat_folnerFn_eq htop
      have hk_real_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [folnerLogDiv_of_ne_top hn htop, hk_eq] at hb_fol
      have hb_lt_log : b < Real.log (k : ℝ) / (n : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff'.mp hb_fol).1
      have hdiv_lt : Real.log ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) / (n : ℝ) <
          Real.log (k : ℝ) / (n : ℝ) := hball_lt.trans hb_lt_log
      have hlog_lt : Real.log ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) <
          Real.log (k : ℝ) :=
        (div_lt_div_iff_of_pos_right hn_pos).mp hdiv_lt
      have hball_pos : (0 : ℝ) < ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) := by
        exact_mod_cast one_le_card_wordBallReal (mul_nonneg hc_pos.le (Nat.cast_nonneg n))
      have hcard_lt : ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) < (k : ℝ) :=
        (Real.log_lt_log_iff hball_pos hk_real_pos).mp hlog_lt
      have hcard_enn : ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
        exact_mod_cast hcard_lt.le
      have h1α : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + α) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hdiv_le : ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
          ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ≥0∞) :=
        ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1α)
      rw [← hk, ENat.toENNReal_coe]
      exact hdiv_le.trans hcard_enn
  · have hn_lt_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (not_le.mp hnN).le
    have hmono : ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) ≤ 1 + α := by
      have hle := card_wordBallReal_mono S (mul_le_mul_of_nonneg_left hn_lt_N hc_pos.le)
      have hle_real : ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ) ≤ α := by
        dsimp only [α]
        exact_mod_cast hle
      linarith
    have hdiv_le_one :
        ((wordBallReal S (c.toReal * (n : ℝ))).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤ 1 := by
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hmono
    have hfol_ge1 : (1 : ℝ≥0∞) ≤ ((folnerFn S n : ℕ∞) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono (one_le_folnerFn S n)
    exact hdiv_le_one.trans hfol_ge1

/-- Formula for `optimalFolnerGrowthConst S` in terms of `Filter.liminf (folnerLogDiv S)`
and `Real.log (Group.growthRate S)` whenever `0 < Real.log (Group.growthRate S)`. -/
theorem optimalFolnerGrowthConst_eq_liminf_div {S : Finset G}
    (hexp : 0 < Real.log (Group.growthRate S)) :
    optimalFolnerGrowthConst S =
      Filter.liminf (folnerLogDiv S) Filter.atTop /
        ENNReal.ofReal (Real.log (Group.growthRate S)) := by
  rw [optimalFolnerGrowthConst_def]
  refine le_antisymm ?_ ?_
  · exact sSup_le fun c hc ↦ le_liminf_div_of_mem_folnerGrowthConstSet hexp hc
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    exact le_sSup (mem_folnerGrowthConstSet_of_lt_liminf_div hc)

/-- **Optimal Coulhon–Saloff-Coste constant for groups of exponential growth**:
for any group `G` and finite symmetric generating set `S` with exponential growth
`0 < Real.log (Group.growthRate S)`,
$$C(G, S) = \frac{\liminf_{n \to \infty} \ln(\mathrm{F\o l}_S(n)) / n}
{\lim_{n \to \infty} \ln |B_S(n)| / n}.$$ -/
theorem quotient {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    (hexp : 0 < Real.log (Group.growthRate S)) :
    optimalCSCConst S =
      Filter.liminf (folnerLogDiv S) Filter.atTop /
        ENNReal.ofReal (Real.log (Group.growthRate S)) :=
  (equal hS).trans (optimalFolnerGrowthConst_eq_liminf_div hexp)

/-- Specialization of `quotient` under `[Group.HasExponentialGrowth G]`. -/
theorem quotient_of_hasExponentialGrowth {S : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) [hexp : Group.HasExponentialGrowth G] :
    optimalCSCConst S =
      Filter.liminf (folnerLogDiv S) Filter.atTop /
        ENNReal.ofReal (Real.log (Group.growthRate S)) :=
  quotient hS ((zero_lt_log_growthRate_iff_hasExponentialGrowth hS.closure_eq_top).mpr hexp)

end QuotientTheorem

end Papers.arxiv_2211_03227
