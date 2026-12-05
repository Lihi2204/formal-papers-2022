module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2201_12034.CliqueStar
public import Papers.arxiv_2201_12034.WindmillAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Chebyshev Centrality Supremum, Erratum Witness, and Asymptotic Conjecture

Proves that the squared clique-shadow centrality at the hub of `cliqueStar m (m ^ (2 * k - 1)) k`
converges to `1 / 2` as `m → ∞` (`tendsto_cliqueStar_hub_shadowPrincipalVec_sq`), establishes the
tight constant supremum `chebyshevSup k = 1 / 2` for every `k ≥ 3` (`chebyshevSup_eq_half`),
provides the compiling counterexample `erratum_chebyshevMax_not_attained` showing that the maximum
over finite connected `k`-graphs is never attained, and proves `ChebyshevGapAsymptoticConjecture`
unconditionally (`chebyshevGapAsymptoticConjecture_holds`) for `arXiv:2201.12034v1`, under standard
Lean axioms.

## Main declarations

- `tendsto_cliqueStar_hub_shadowPrincipalVec_sq`: convergence of the hub's squared shadow
  centrality in `cliqueStar m (m ^ (2 * k - 1)) k` to `1 / 2` as `m → ∞` for every `k ≥ 3`.
- `chebyshevSup_eq_half`: tight supremum theorem `chebyshevSup k = 1 / 2` for all `k ≥ 3`.
- `erratum_chebyshevMax_not_attained`: witness that `chebyshevDistSet k` has no maximum element
  for any `k ≥ 3` because every finite connected `k`-graph has `chebyshevCentralityDist k < 1 / 2`.
- `ChebyshevGapAsymptoticConjecture`, `chebyshevGapAsymptoticConjecture_def`,
  `chebyshevGapAsymptoticConjecture_holds`: statement and unconditional proof of
  `Δ_k = 1 / 2 + o(1)`.

## Source correspondence

Corresponds to Theorem  and the concluding Conjecture in Section
of `main.tex` (`arXiv:2201.12034v1`).

## Formalization Notes

In Section  (`main.tex` line 631), `Δ_k` is defined using
`\max_{H \in \mathcal{H}(k)} D(\hat{y}, \hat{x})`, whereas `D(\hat{y}, \hat{x}) < 1 / 2` strictly
for every finite connected `k`-uniform hypergraph (`Hypergraph.chebyshevCentralityDist_lt_half`)
while `sup_{H ∈ H(k)} D(ŷ, x̂) = 1 / 2` for every `k ≥ 3` (`chebyshevSup_eq_half`). Thus the maximum
is never attained (`erratum_chebyshevMax_not_attained`), and replacing `max` by `sSup`
(`chebyshevSup`) repairs Theorem .
-/

@[expose] public section

open scoped Finset Matrix Topology Asymptotics
open Filter Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 6.5: Tight Chebyshev supremum `Δ_k = 1 / 2`, erratum, and conjecture -/

section TightChebyshevSupremum

private lemma eventually_cliqueStar_ratio_le_half {k : ℕ} (hk : 3 ≤ k) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ((m ^ (2 * k - 1) : ℕ) : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k ≤ 1 / 2 := by
  have hdesc : ∀ r ≤ k - 1, ∀ m, 2 * k ≤ m →
      ((m : ℝ) / 2) ^ r ≤ (((m - 1).descFactorial r : ℕ) : ℝ) := by
    intro r hr m hm; induction r with
    | zero => simp
    | succ r ih =>
      have hm_sub : (m : ℝ) / 2 ≤ ((m - 1 - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have hm' : (2 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hr' : (r : ℝ) + 1 ≤ (k : ℝ) - 1 := by
          rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega)]; exact_mod_cast hr
        linarith
      calc ((m : ℝ) / 2) ^ (r + 1) = ((m : ℝ) / 2) ^ r * ((m : ℝ) / 2) := pow_succ _ r
        _ ≤ (((m - 1).descFactorial r : ℕ) : ℝ) * ((m - 1 - r : ℕ) : ℝ) :=
            mul_le_mul (ih (by omega)) hm_sub (by positivity) (by positivity)
        _ = (((m - 1).descFactorial (r + 1) : ℕ) : ℝ) := by
            rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
  let C : ℝ := (1 / 2 : ℝ) ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hC_pos : 0 < C := by positivity
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (1 / C ^ k) / (m : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := 1 / C ^ k)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 * k),
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hm_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁_lb : C * (m : ℝ) ^ (k - 1) ≤ (((m - 1).choose (k - 1) : ℕ) : ℝ) := by
    have hfac_r : (((m - 1).descFactorial (k - 1) : ℕ) : ℝ) =
        ((k - 1).factorial : ℝ) * (((m - 1).choose (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m - 1) (k - 1)
    calc C * (m : ℝ) ^ (k - 1)
        = ((m : ℝ) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ) := by dsimp [C]; ring
      _ ≤ (((m - 1).descFactorial (k - 1) : ℕ) : ℝ) / ((k - 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (hdesc (k - 1) le_rfl m hm) (by positivity)
      _ = (((m - 1).choose (k - 1) : ℕ) : ℝ) := by
          rw [hfac_r, mul_div_cancel_left₀ _ (by positivity)]
  have hpow_lb : C ^ k * (m : ℝ) ^ (k * (k - 1)) ≤
      (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k := by
    have h := pow_le_pow_left₀ (by positivity) hc₁_lb k
    rwa [mul_pow, ← pow_mul, mul_comm (k - 1) k] at h
  have hexp : 2 * k ≤ k * (k - 1) := by
    have hk1 : 2 ≤ k - 1 := by omega
    calc 2 * k = k * 2 := mul_comm 2 k
      _ ≤ k * (k - 1) := Nat.mul_le_mul_left k hk1
  have hm_pow : (m : ℝ) ^ (2 * k - 1) * (m : ℝ) ≤ (m : ℝ) ^ (k * (k - 1)) := by
    rw [← pow_succ, show (2 * k - 1) + 1 = 2 * k by omega]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) hexp
  have hnum_le : ((m ^ (2 * k - 1) : ℕ) : ℝ) * (m : ℝ) ≤
      (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k / C ^ k := by
    calc ((m ^ (2 * k - 1) : ℕ) : ℝ) * (m : ℝ)
        = (C ^ k)⁻¹ * (C ^ k * ((m : ℝ) ^ (2 * k - 1) * (m : ℝ))) := by
            rw [Nat.cast_pow]; field_simp [hC_pos.ne']
      _ ≤ (C ^ k)⁻¹ * (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left hm_pow (by positivity)).trans hpow_lb) (by positivity)
      _ = (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k / C ^ k := by ring
  have hc_pos : 0 < (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) k
  have hdiv : ((m ^ (2 * k - 1) : ℕ) : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k ≤
      (1 / C ^ k) / (m : ℝ) := by
    calc ((m ^ (2 * k - 1) : ℕ) : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k
        = (((m ^ (2 * k - 1) : ℕ) : ℝ) * (m : ℝ)) /
            ((((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k * (m : ℝ)) :=
          (mul_div_mul_right _ _ hm_pos.ne').symm
      _ ≤ ((((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k / C ^ k) /
            ((((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k * (m : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (1 / C ^ k) / (m : ℝ) := by field_simp [hc_pos.ne', hm_pos.ne']
  exact hdiv.trans hm_lt.le

private lemma cliqueStar_cooccurrence_clique {m η k : ℕ} (hk : 3 ≤ k) (hm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) :
    (cliqueStar m η k).cooccurrenceMatrix (.clique a) (.clique b) =
      (((m - 2).choose (k - 2) : ℕ) : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  let _ : NeZero m := ⟨by omega⟩
  have hne : (CliqueStarVert.clique a : CliqueStarVert m η k) ≠ .clique b :=
    fun h ↦ hab (by cases h; rfl)
  rw [(cliqueStar m η k).cooccurrenceMatrix_apply_of_ne_card hne]
  congr 1
  let T : Finset (Finset (Fin m)) := ((Finset.univ.erase a).erase b).powersetCard (k - 2)
  have hbnot_of : ∀ t ∈ T, b ∉ t := fun t ht h ↦
    (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 h)).1 rfl
  have hanot_of : ∀ t ∈ T, a ∉ insert b t := fun t ht h ↦ by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hab rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp
        ((Finset.mem_powersetCard.mp ht).1 h)).2).1 rfl
  have hbij : ((cliqueStar m η k).edgeFinset.filter fun e ↦
      CliqueStarVert.clique a ∈ e ∧ CliqueStarVert.clique b ∈ e).card = T.card := by
    refine (Finset.card_bij (fun t _ ↦ (insert a (insert b t)).image CliqueStarVert.clique)
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · have hmem_e : (insert a (insert b t)).image CliqueStarVert.clique ∈
          (cliqueStar m η k).edgeFinset := by
        rw [mem_cliqueStar_edgeFinset_iff]
        refine Or.inl (Finset.mem_powersetCard.mpr
          ⟨Finset.image_subset_iff.mpr fun x _ ↦ (mem_cliqueBlock_iff _ _ _ _).mpr ⟨x, rfl⟩, by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              Finset.card_insert_of_notMem (hanot_of t ht),
              Finset.card_insert_of_notMem (hbnot_of t ht), (Finset.mem_powersetCard.mp ht).2]
            omega⟩)
      exact Finset.mem_filter.mpr ⟨hmem_e,
        Finset.mem_image_of_mem _ (Finset.mem_insert_self a _),
        Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))⟩
    · have hs := Finset.image_injective (fun _ _ h ↦ by cases h; rfl) heq
      have hs1 := congrArg (·.erase a) hs
      rw [Finset.erase_insert (hanot_of t₁ ht₁), Finset.erase_insert (hanot_of t₂ ht₂)] at hs1
      have hs2 := congrArg (·.erase b) hs1
      rwa [Finset.erase_insert (hbnot_of t₁ ht₁), Finset.erase_insert (hbnot_of t₂ ht₂)] at hs2
    · rcases Finset.mem_filter.mp he with ⟨he_mem, ha_mem, hb_mem⟩
      rcases (mem_cliqueStar_edgeFinset_iff m η k e).mp he_mem with hs | ⟨j, rfl⟩
      · rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        let s : Finset (Fin m) := e.preimage .clique (fun _ _ _ _ h ↦ by cases h; rfl)
        have himg_s : s.image CliqueStarVert.clique = e := by
          ext v; simp only [Finset.mem_image]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact Finset.mem_preimage.mp hi
          · intro hv; obtain ⟨i, rfl⟩ := (mem_cliqueBlock_iff _ _ _ _).mp
                (hsub hv)
            exact ⟨i, Finset.mem_preimage.mpr hv, rfl⟩
        have has : a ∈ s := Finset.mem_preimage.mpr ha_mem
        have hbs' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_preimage.mpr hb_mem⟩
        refine ⟨(s.erase a).erase b, Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
        · rw [Finset.mem_erase, Finset.mem_erase] at hi
          exact Finset.mem_erase.mpr ⟨hi.1, Finset.mem_erase.mpr ⟨hi.2.1, Finset.mem_univ _⟩⟩
        · rw [Finset.card_erase_of_mem hbs', Finset.card_erase_of_mem has,
            ← Finset.card_image_of_injective s (fun _ _ h ↦ CliqueStarVert.clique.inj h),
            himg_s, hcard]; omega
        · rw [Finset.insert_erase hbs', Finset.insert_erase has, himg_s]
      · rcases (mem_cliqueStarPetal_iff hm1 j _).mp ha_mem with ha0 | ⟨_, h1⟩ <;> [skip; cases h1]
        rcases (mem_cliqueStarPetal_iff hm1 j _).mp hb_mem with hb0 | ⟨_, h2⟩ <;> [skip; cases h2]
        exact absurd (CliqueStarVert.clique.inj (ha0.trans hb0.symm)) hab
  have hcard_erase : ((Finset.univ.erase a).erase b).card = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  rw [hbij, Finset.card_powersetCard, hcard_erase]

private lemma cliqueStar_cooccurrence_clique_leaf {m η k : ℕ} (hm : 1 ≤ m) (a : Fin m)
    (j : Fin η) (r : Fin (k - 1)) :
    (cliqueStar m η k).cooccurrenceMatrix (.clique a) (.leaf j r) =
      if a.val = 0 then 1 else 0 := by
  let _ : NeZero m := ⟨by omega⟩
  have hne : (CliqueStarVert.clique a : CliqueStarVert m η k) ≠ .leaf j r := fun h ↦ by cases h
  rw [(cliqueStar m η k).cooccurrenceMatrix_apply_of_ne_card hne]
  split_ifs with ha0
  · obtain rfl : a = ⟨0, hm⟩ := Fin.ext ha0
    have hfilt : ((cliqueStar m η k).edgeFinset.filter fun e ↦
        CliqueStarVert.clique ⟨0, hm⟩ ∈ e ∧ CliqueStarVert.leaf j r ∈ e) =
        {cliqueStarPetal m η k j} := by
      ext e; rw [Finset.mem_filter, mem_cliqueStar_edgeFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hs | ⟨j', rfl⟩, _, hleaf⟩
        · obtain ⟨_, hi⟩ :=
            (mem_cliqueBlock_iff _ _ _ _).mp ((Finset.mem_powersetCard.mp hs).1 hleaf)
          cases hi
        · rcases (mem_cliqueStarPetal_iff hm j' _).mp hleaf with h0 | ⟨_, h1⟩ <;>
            [cases h0; (cases h1; rfl)]
      · rintro rfl
        exact ⟨Or.inr ⟨j, rfl⟩, (mem_cliqueStarPetal_iff hm j _).mpr (Or.inl rfl),
          (mem_cliqueStarPetal_iff hm j _).mpr (Or.inr ⟨r, rfl⟩)⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : ((cliqueStar m η k).edgeFinset.filter fun e ↦
        CliqueStarVert.clique a ∈ e ∧ CliqueStarVert.leaf j r ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, mem_cliqueStar_edgeFinset_iff, Finset.notMem_empty,
        iff_false, not_and]
      rintro (hs | ⟨j', rfl⟩) ha_mem hleaf
      · obtain ⟨_, hi⟩ :=
          (mem_cliqueBlock_iff _ _ _ _).mp ((Finset.mem_powersetCard.mp hs).1 hleaf)
        cases hi
      · rcases (mem_cliqueStarPetal_iff hm j' _).mp ha_mem with h0 | ⟨_, h1⟩ <;>
          [(cases h0; exact ha0 rfl); cases h1]
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

private lemma cliqueStar_cooccurrence_leaf_leaf {m η k : ℕ} (hm : 1 ≤ m)
    {j₁ j₂ : Fin η} {r₁ r₂ : Fin (k - 1)} (hne : (j₁, r₁) ≠ (j₂, r₂)) :
    (cliqueStar m η k).cooccurrenceMatrix (.leaf j₁ r₁) (.leaf j₂ r₂) =
      if j₁ = j₂ then 1 else 0 := by
  let _ : NeZero m := ⟨by omega⟩
  have hne_v : (CliqueStarVert.leaf j₁ r₁ : CliqueStarVert m η k) ≠ .leaf j₂ r₂ :=
    fun h ↦ hne (by cases h; rfl)
  rw [(cliqueStar m η k).cooccurrenceMatrix_apply_of_ne_card hne_v]
  split_ifs with hj
  · subst hj
    have hfilt : ((cliqueStar m η k).edgeFinset.filter fun e ↦
        CliqueStarVert.leaf j₁ r₁ ∈ e ∧ CliqueStarVert.leaf j₁ r₂ ∈ e) =
        {cliqueStarPetal m η k j₁} := by
      ext e; rw [Finset.mem_filter, mem_cliqueStar_edgeFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hs | ⟨j, rfl⟩, h1, _⟩
        · obtain ⟨_, hi⟩ :=
            (mem_cliqueBlock_iff _ _ _ _).mp ((Finset.mem_powersetCard.mp hs).1 h1)
          cases hi
        · rcases (mem_cliqueStarPetal_iff hm j _).mp h1 with h0 | ⟨_, h2⟩ <;>
            [cases h0; (cases h2; rfl)]
      · rintro rfl
        exact ⟨Or.inr ⟨j₁, rfl⟩, (mem_cliqueStarPetal_iff hm j₁ _).mpr (Or.inr ⟨r₁, rfl⟩),
          (mem_cliqueStarPetal_iff hm j₁ _).mpr (Or.inr ⟨r₂, rfl⟩)⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : ((cliqueStar m η k).edgeFinset.filter fun e ↦
        CliqueStarVert.leaf j₁ r₁ ∈ e ∧ CliqueStarVert.leaf j₂ r₂ ∈ e) = ∅ := by
      ext e; simp only [Finset.mem_filter, mem_cliqueStar_edgeFinset_iff, Finset.notMem_empty,
        iff_false, not_and]
      rintro (hs | ⟨j, rfl⟩) h1 h2
      · obtain ⟨_, hi⟩ :=
          (mem_cliqueBlock_iff _ _ _ _).mp ((Finset.mem_powersetCard.mp hs).1 h1)
        cases hi
      · rcases (mem_cliqueStarPetal_iff hm j _).mp h1 with h0 | ⟨_, h1'⟩
        · cases h0
        · rcases (mem_cliqueStarPetal_iff hm j _).mp h2 with h0 | ⟨_, h2'⟩
          · cases h0
          · cases h1'; cases h2'; exact hj rfl
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

private lemma tendsto_cliqueStar_leaf_ratio {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1) /
        (Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2)
      Filter.atTop (nhds 1) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hsqrt_atTop : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1)))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0) + 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hm_ge : max B 0 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max B 0) ≤ m))
    have hpow : (m : ℝ) ^ 2 ≤ ((m ^ (2 * k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)
    have hle : (m : ℝ) ^ 2 ≤ ((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1) := by
      calc (m : ℝ) ^ 2 ≤ ((m ^ (2 * k - 1) : ℕ) : ℝ) := hpow
        _ = ((m ^ (2 * k - 1) : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : (m : ℝ) ≤ Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1)) := by
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ))] using Real.sqrt_le_sqrt hle
    exact (le_max_left B 0).trans (hm_ge.trans hsq)
  have hdiv0 := (tendsto_const_nhds (x := (k : ℝ) - 2)).div_atTop hsqrt_atTop
  have hsq_tend : Filter.Tendsto
      (fun m : ℕ ↦ (1 - ((k : ℝ) - 2) /
        Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1))) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0).pow 2
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ 1 / (1 - ((k : ℝ) - 2) /
        Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1))) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa [one_div] using hsq_tend.inv₀ one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hs_pos : 0 < Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1)) := by positivity
  have hsq : (Real.sqrt (((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1))) ^ 2 =
      ((m ^ (2 * k - 1) : ℕ) : ℝ) * ((k : ℝ) - 1) := Real.sq_sqrt (by positivity)
  field_simp [hs_pos.ne']; rw [hsq]

private lemma tendsto_cliqueStar_clique_ratio {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun m : ℕ ↦
        let η : ℕ := m ^ (2 * k - 1)
        let c₂ : ℝ := (((m - 2).choose (k - 2) : ℕ) : ℝ)
        ((m : ℝ) - 1) * c₂ ^ 2 /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2)
      Filter.atTop (nhds 0) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdom : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact div_nonneg (mul_nonneg hm_nn (sq_nonneg _)) (sq_nonneg _)
  filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let η : ℕ := m ^ (2 * k - 1)
  let c₂ : ℝ := (((m - 2).choose (k - 2) : ℕ) : ℝ)
  have hc₂_le : c₂ ≤ (m : ℝ) ^ (k - 2) := by
    have h12 : (m - 2).choose (k - 2) ≤ m ^ (k - 2) :=
      (Nat.choose_le_pow (m - 2) (k - 2)).trans (Nat.pow_le_pow_left (by omega) (k - 2))
    dsimp [c₂]; rw [← Nat.cast_pow]; exact_mod_cast h12
  have hmc₂_le : ((m : ℝ) - 2) * c₂ ≤ (m : ℝ) ^ (k - 1) := by
    calc ((m : ℝ) - 2) * c₂ ≤ (m : ℝ) * (m : ℝ) ^ (k - 2) :=
          mul_le_mul (by linarith) hc₂_le (by positivity) (by positivity)
      _ = (m : ℝ) ^ (k - 1) := by
          rw [mul_comm, ← pow_succ, show (k - 2) + 1 = k - 1 by omega]
  have hk1_ge : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hη_ge : 2 * (m : ℝ) ^ (2 * k - 1) ≤ (η : ℝ) * ((k : ℝ) - 1) := by
    have hη_nn : (0 : ℝ) ≤ (m : ℝ) ^ (2 * k - 1) := pow_nonneg hm_pos.le (2 * k - 1)
    calc 2 * (m : ℝ) ^ (2 * k - 1) = (m : ℝ) ^ (2 * k - 1) * 2 := (mul_comm _ 2).symm
      _ ≤ (m : ℝ) ^ (2 * k - 1) * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left hk1_ge hη_nn
      _ = (η : ℝ) * ((k : ℝ) - 1) := by rw [Nat.cast_pow]
  have hpow_split : (m : ℝ) ^ (2 * k - 1) = (m : ℝ) * ((m : ℝ) ^ (k - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']; congr 1; omega
  have hsqrt_lb : 2 * (m : ℝ) ^ (k - 1) ≤ Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) := by
    have hsq : (2 * (m : ℝ) ^ (k - 1)) ^ 2 ≤ (η : ℝ) * ((k : ℝ) - 1) := by
      calc (2 * (m : ℝ) ^ (k - 1)) ^ 2 = 2 * (2 * ((m : ℝ) ^ (k - 1)) ^ 2) := by ring
        _ ≤ 2 * ((m : ℝ) * ((m : ℝ) ^ (k - 1)) ^ 2) := by
            gcongr; exact_mod_cast (by omega : 2 ≤ m)
        _ = 2 * (m : ℝ) ^ (2 * k - 1) := by rw [← hpow_split]
        _ ≤ (η : ℝ) * ((k : ℝ) - 1) := hη_ge
    simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (k - 1))] using
      Real.sqrt_le_sqrt hsq
  have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hm1)
  have hden_pos : 0 < Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂ := by linarith
  have hden_sq : ((m : ℝ) ^ (k - 1)) ^ 2 ≤
      (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hnum_ub : ((m : ℝ) - 1) * c₂ ^ 2 ≤ (m : ℝ) * ((m : ℝ) ^ (k - 2)) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hc₂_le 2)
      (by positivity) (by positivity)
  have hden_lb_pos : (0 : ℝ) < ((m : ℝ) ^ (k - 1)) ^ 2 := by positivity
  calc ((m : ℝ) - 1) * c₂ ^ 2 /
        (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2
      ≤ ((m : ℝ) * ((m : ℝ) ^ (k - 2)) ^ 2) / ((m : ℝ) ^ (k - 1)) ^ 2 :=
        div_le_div₀ (by positivity) hnum_ub hden_lb_pos hden_sq
    _ = 1 / (m : ℝ) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', show (k - 2) * 2 + 1 = 2 * k - 3 by omega,
          show (k - 1) * 2 = (2 * k - 3) + 1 by omega, pow_succ]
        field_simp [hm_pos.ne']

/-- For fixed `k ≥ 3`, the squared shadow centrality at the hub of `cliqueStar m (m^(2k-1)) k`
converges to `1 / 2` as `m → ∞`. -/
theorem tendsto_cliqueStar_hub_shadowPrincipalVec_sq {k : ℕ} (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun m : ℕ ↦ if hm : 2 * k ≤ m then
        let _ : NeZero m := ⟨by omega⟩
        (cliqueStar m (m ^ (2 * k - 1)) k).shadowPrincipalVec
          (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ 2
      else 0)
      Filter.atTop (nhds (1 / 2)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlow_tendsto : Filter.Tendsto
      (fun m : ℕ ↦
        let η : ℕ := m ^ (2 * k - 1)
        let c₂ : ℝ := (((m - 2).choose (k - 2) : ℕ) : ℝ)
        1 / (1 + ((η : ℝ) * ((k : ℝ) - 1)) /
            (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2 +
          ((m : ℝ) - 1) * c₂ ^ 2 /
            (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2))
      Filter.atTop (nhds (1 / 2)) := by
    have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_cliqueStar_leaf_ratio hk)).add (tendsto_cliqueStar_clique_ratio hk)
    rw [add_zero, one_add_one_eq_two] at hden
    exact (tendsto_const_nhds (x := (1 : ℝ))).div hden two_ne_zero
  have hle_half : ∀ᶠ m : ℕ in Filter.atTop,
      (if hm : 2 * k ≤ m then
        let _ : NeZero m := ⟨by omega⟩
        (cliqueStar m (m ^ (2 * k - 1)) k).shadowPrincipalVec
          (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ 2
      else 0) ≤ 1 / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
    rw [dite_eq_left hm]; let _ : NeZero m := ⟨by omega⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    let _ := cliqueStarVert_nontrivial (η := m ^ (2 * k - 1)) (k := k) (by omega : 2 ≤ m)
    let H := cliqueStar m (m ^ (2 * k - 1)) k
    let v₀ : CliqueStarVert m (m ^ (2 * k - 1)) k := .clique ⟨0, hm1⟩
    rw [H.shadowPrincipalVec_def]
    simpa [v₀] using Matrix.sum_sq_perronVec_le_half H.cooccurrenceMatrix_isSymm
      H.cooccurrenceMatrix_nonneg (H.isIrreducible_cooccurrenceMatrix (cliqueStar_vertexSet _ _ _)
        (cliqueStar_isConnected (by omega) (by omega))) (S := {v₀})
      (fun i hi j hj ↦ by
        simp only [Finset.mem_singleton] at hi hj; subst hi hj
        exact H.cooccurrenceMatrix_apply_self v₀)
  have hge_low : ∀ᶠ m : ℕ in Filter.atTop,
      (let η : ℕ := m ^ (2 * k - 1)
       let c₂ : ℝ := (((m - 2).choose (k - 2) : ℕ) : ℝ)
       1 / (1 + ((η : ℝ) * ((k : ℝ) - 1)) /
           (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2 +
         ((m : ℝ) - 1) * c₂ ^ 2 /
           (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2)) ≤
      (if hm : 2 * k ≤ m then
        let _ : NeZero m := ⟨by omega⟩
        (cliqueStar m (m ^ (2 * k - 1)) k).shadowPrincipalVec
          (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ 2
      else 0) := by
    filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
    rw [dite_eq_left hm]; let _ : NeZero m := ⟨by omega⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    let η : ℕ := m ^ (2 * k - 1)
    have hη : 1 ≤ η := Nat.one_le_pow _ _ hm1
    let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
    let H := cliqueStar m η k
    have hConn := cliqueStar_isConnected (η := η) (by omega : 2 ≤ k) (by omega : k ≤ m)
    let v₀ : CliqueStarVert m η k := .clique ⟨0, hm1⟩
    let u₀ : CliqueStarVert m η k := .clique ⟨1, by omega⟩
    let j₀ : Fin η := ⟨0, hη⟩; let r₀ : Fin (k - 1) := ⟨0, by omega⟩
    let ℓ₀ : CliqueStarVert m η k := .leaf j₀ r₀
    set x := H.shadowPrincipalVec
    set lam := H.shadowSpectralRadius
    let c₂ : ℝ := (((m - 2).choose (k - 2) : ℕ) : ℝ)
    have hx_pos : ∀ v, 0 < x v := H.shadowPrincipalVec_pos (cliqueStar_vertexSet m η k) hConn
    have heig_leaf : lam * x ℓ₀ = x v₀ + ((k : ℝ) - 2) * x ℓ₀ := by
      have heig := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec
        (cliqueStar_vertexSet m η k) hConn) ℓ₀
      change (∑ v, H.cooccurrenceMatrix ℓ₀ v * x v) = lam * x ℓ₀ at heig
      rw [sum_cliqueStarVert] at heig
      have hcl : (∑ i : Fin m, H.cooccurrenceMatrix ℓ₀ (.clique i) * x (.clique i)) = x v₀ := by
        rw [Finset.sum_eq_single ⟨0, hm1⟩]
        · rw [H.cooccurrenceMatrix_isSymm.apply (.clique ⟨0, hm1⟩) ℓ₀,
            cliqueStar_cooccurrence_clique_leaf hm1 ⟨0, hm1⟩ j₀ r₀,
            ite_eq_left rfl, one_mul]
        · intro i _ hi0
          rw [H.cooccurrenceMatrix_isSymm.apply (.clique i) ℓ₀,
            cliqueStar_cooccurrence_clique_leaf hm1 i j₀ r₀,
            ite_eq_right (Fin.val_ne_of_ne hi0), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hlf :
          (∑ j : Fin η, ∑ r : Fin (k - 1), H.cooccurrenceMatrix ℓ₀ (.leaf j r) * x (.leaf j r)) =
            ((k : ℝ) - 2) * x ℓ₀ := by
        rw [Finset.sum_eq_single j₀]
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
            Hypergraph.cooccurrenceMatrix_apply_self, zero_mul, zero_add]
          have hcon : ∀ r ∈ Finset.univ.erase r₀,
              H.cooccurrenceMatrix ℓ₀ (.leaf j₀ r) * x (.leaf j₀ r) = x ℓ₀ := fun r hr ↦ by
            have hne : (j₀, r₀) ≠ (j₀, r) := fun h ↦
              (Finset.mem_erase.mp hr).1 (congrArg Prod.snd h).symm
            have hvec : x (.leaf j₀ r) = x ℓ₀ :=
              (cliqueStar_leaf_vecs_eq (m := m) hη hk (by omega) j₀ r).2
            rw [cliqueStar_cooccurrence_leaf_leaf hm1 hne, ite_eq_left rfl, one_mul, hvec]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
            one_add_one_eq_two]
        · intro j _ hj0; refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [cliqueStar_cooccurrence_leaf_leaf hm1 (fun h ↦ hj0 (congrArg Prod.fst h).symm),
            ite_eq_right hj0.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      linarith
    have heig_clique : lam * x u₀ = c₂ * x v₀ + ((m : ℝ) - 2) * c₂ * x u₀ := by
      have heig := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec
        (cliqueStar_vertexSet m η k) hConn) u₀
      change (∑ v, H.cooccurrenceMatrix u₀ v * x v) = lam * x u₀ at heig
      rw [sum_cliqueStarVert] at heig
      have hlf : (∑ j : Fin η, ∑ r : Fin (k - 1),
          H.cooccurrenceMatrix u₀ (.leaf j r) * x (.leaf j r)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ by
          rw [cliqueStar_cooccurrence_clique_leaf hm1 ⟨1, by omega⟩ j r,
            ite_eq_right (by simp), zero_mul]
      have hcl : (∑ i : Fin m, H.cooccurrenceMatrix u₀ (.clique i) * x (.clique i)) =
          c₂ * x v₀ + ((m : ℝ) - 2) * c₂ * x u₀ := by
        let i₁ : Fin m := ⟨1, by omega⟩
        let i₀ : Fin m := ⟨0, hm1⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          Hypergraph.cooccurrenceMatrix_apply_self, zero_mul, zero_add,
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _
            (Finset.mem_erase.mpr ⟨by simp [i₁, i₀], Finset.mem_univ i₀⟩)]
        have hv0_term : H.cooccurrenceMatrix u₀ (.clique i₀) * x (.clique i₀) = c₂ * x v₀ := by
          change H.cooccurrenceMatrix u₀ v₀ * x v₀ = c₂ * x v₀
          rw [cliqueStar_cooccurrence_clique hk (by omega) (by simp)]
        have hcon : ∀ i ∈ (Finset.univ.erase i₁).erase i₀,
            H.cooccurrenceMatrix u₀ (.clique i) * x (.clique i) = c₂ * x u₀ := fun i hi ↦ by
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have hvec : x (.clique i) = x u₀ :=
            (cliqueStar_clique_vecs_eq (η := η) hk (by omega)
              (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)) (by simp)).2
          rw [cliqueStar_cooccurrence_clique hk (by omega) hi1.symm, hvec]
        rw [hv0_term, Finset.sum_congr rfl hcon, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by simp [i₁, i₀], Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
          one_add_one_eq_two]
        ring
      linarith
    have hlam_ge : Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) ≤ lam := by
      have heig := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec
        (cliqueStar_vertexSet m η k) hConn) v₀
      change (∑ v, H.cooccurrenceMatrix v₀ v * x v) = lam * x v₀ at heig
      rw [sum_cliqueStarVert] at heig
      have hcl_nn : 0 ≤ ∑ i : Fin m, H.cooccurrenceMatrix v₀ (.clique i) * x (.clique i) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (H.cooccurrenceMatrix_nonneg v₀ (.clique i))
          (hx_pos (.clique i)).le
      have hlf_eq : (∑ j : Fin η, ∑ r : Fin (k - 1),
          H.cooccurrenceMatrix v₀ (.leaf j r) * x (.leaf j r)) =
          ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ := by
        have hcon : ∀ (j : Fin η) (r : Fin (k - 1)),
            H.cooccurrenceMatrix v₀ (.leaf j r) * x (.leaf j r) = x ℓ₀ := fun j r ↦ by
          have hvec : x (.leaf j r) = x ℓ₀ :=
            (cliqueStar_leaf_vecs_eq (m := m) hη hk (by omega) j r).2
          rw [cliqueStar_cooccurrence_clique_leaf hm1 ⟨0, hm1⟩ j r, ite_eq_left rfl, one_mul, hvec]
        simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
      have hηk_le_hub : ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ≤ lam * x v₀ := by linarith
      have hxv₀_le : x v₀ ≤ lam * x ℓ₀ := by
        have hk2_nn : 0 ≤ ((k : ℝ) - 2) * x ℓ₀ := mul_nonneg (by linarith) (hx_pos ℓ₀).le
        linarith
      have hlam_nn : 0 ≤ lam := le_of_not_gt fun hlt ↦ by
        have : lam * x ℓ₀ < 0 := mul_neg_of_neg_of_pos hlt (hx_pos ℓ₀)
        linarith [hx_pos v₀, hxv₀_le]
      have hsq_le : ((η : ℝ) * ((k : ℝ) - 1)) * (x ℓ₀ * x v₀) ≤ lam ^ 2 * (x ℓ₀ * x v₀) := by
        calc ((η : ℝ) * ((k : ℝ) - 1)) * (x ℓ₀ * x v₀)
            = (((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀) * x v₀ := by ring
          _ ≤ (lam * x v₀) * (lam * x ℓ₀) :=
              mul_le_mul hηk_le_hub hxv₀_le (hx_pos v₀).le (mul_nonneg hlam_nn (hx_pos v₀).le)
          _ = lam ^ 2 * (x ℓ₀ * x v₀) := by ring
      exact (Real.sqrt_le_iff).mpr
        ⟨hlam_nn, le_of_mul_le_mul_right hsq_le (mul_pos (hx_pos ℓ₀) (hx_pos v₀))⟩
    have hc₂_le : c₂ ≤ (m : ℝ) ^ (k - 2) := by
      have h12 : (m - 2).choose (k - 2) ≤ m ^ (k - 2) :=
        (Nat.choose_le_pow (m - 2) (k - 2)).trans (Nat.pow_le_pow_left (by omega) (k - 2))
      dsimp [c₂]; rw [← Nat.cast_pow]; exact_mod_cast h12
    have hk1_ge : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hη_ge : 2 * (m : ℝ) ^ (2 * k - 1) ≤ (η : ℝ) * ((k : ℝ) - 1) := by
      have hη_nn : (0 : ℝ) ≤ (m : ℝ) ^ (2 * k - 1) := pow_nonneg hm_pos.le (2 * k - 1)
      calc 2 * (m : ℝ) ^ (2 * k - 1) = (m : ℝ) ^ (2 * k - 1) * 2 := (mul_comm _ 2).symm
        _ ≤ (m : ℝ) ^ (2 * k - 1) * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left hk1_ge hη_nn
        _ = (η : ℝ) * ((k : ℝ) - 1) := by rw [Nat.cast_pow]
    have hpow_split : (m : ℝ) ^ (2 * k - 1) = (m : ℝ) * ((m : ℝ) ^ (k - 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have hsqrt_lb : 2 * (m : ℝ) ^ (k - 1) ≤ Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) := by
      have hsq : (2 * (m : ℝ) ^ (k - 1)) ^ 2 ≤ (η : ℝ) * ((k : ℝ) - 1) := by
        calc (2 * (m : ℝ) ^ (k - 1)) ^ 2 = 2 * (2 * ((m : ℝ) ^ (k - 1)) ^ 2) := by ring
          _ ≤ 2 * ((m : ℝ) * ((m : ℝ) ^ (k - 1)) ^ 2) := by
              gcongr; exact_mod_cast (by omega : 2 ≤ m)
          _ = 2 * (m : ℝ) ^ (2 * k - 1) := by rw [← hpow_split]
          _ ≤ (η : ℝ) * ((k : ℝ) - 1) := hη_ge
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (k - 1))] using
        Real.sqrt_le_sqrt hsq
    have hmc₂_le : ((m : ℝ) - 2) * c₂ ≤ (m : ℝ) ^ (k - 1) := by
      calc ((m : ℝ) - 2) * c₂ ≤ (m : ℝ) * (m : ℝ) ^ (k - 2) :=
            mul_le_mul (by linarith) hc₂_le (by positivity) (by positivity)
        _ = (m : ℝ) ^ (k - 1) := by
            rw [mul_comm, ← pow_succ, show (k - 2) + 1 = k - 1 by omega]
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hm1)
    have hden2_pos : 0 < Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂ := by linarith
    have hk_le_m : (k : ℝ) - 2 ≤ (m : ℝ) ^ (k - 1) := by
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
      exact (by linarith : (k : ℝ) - 2 ≤ (m : ℝ)).trans
        (le_self_pow₀ (by exact_mod_cast hm1) (by omega))
    have hden1_pos : 0 < Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2) := by linarith
    have hxℓ_le : x ℓ₀ ≤ x v₀ / (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) := by
      have hsub : Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2) ≤ lam - ((k : ℝ) - 2) := by
        linarith
      rw [le_div_iff₀ hden1_pos, mul_comm (x ℓ₀),
        ← show (lam - ((k : ℝ) - 2)) * x ℓ₀ = x v₀ by linarith]
      exact mul_le_mul_of_nonneg_right hsub (hx_pos ℓ₀).le
    have hxu_le : x u₀ ≤ c₂ * x v₀ /
        (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) := by
      have hsub : Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂ ≤
          lam - ((m : ℝ) - 2) * c₂ := by linarith
      rw [le_div_iff₀ hden2_pos, mul_comm (x u₀),
        ← show (lam - ((m : ℝ) - 2) * c₂) * x u₀ = c₂ * x v₀ by linarith]
      exact mul_le_mul_of_nonneg_right hsub (hx_pos u₀).le
    have hnorm := H.shadowPrincipalVec_dotProduct_self (cliqueStar_vertexSet m η k) hConn
    change (∑ v, x v * x v) = 1 at hnorm
    rw [sum_cliqueStarVert,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hm1⟩)] at hnorm
    have hcl_sum : (∑ i ∈ Finset.univ.erase ⟨0, hm1⟩, x (.clique i) * x (.clique i)) =
        ((m : ℝ) - 1) * x u₀ ^ 2 := by
      have hcon : ∀ i ∈ Finset.univ.erase ⟨0, hm1⟩, x (.clique i) * x (.clique i) = x u₀ ^ 2 :=
        fun i hi ↦ by
          have hvec : x (.clique i) = x u₀ :=
            (cliqueStar_clique_vecs_eq (η := η) hk (by omega)
              (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1)) (by simp)).2
          rw [hvec, sq]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one]
    have hlf_sum : (∑ j : Fin η, ∑ r : Fin (k - 1), x (.leaf j r) * x (.leaf j r)) =
        ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ^ 2 := by
      have hcon : ∀ (j : Fin η) (r : Fin (k - 1)), x (.leaf j r) * x (.leaf j r) = x ℓ₀ ^ 2 :=
        fun j r ↦ by
          have hvec : x (.leaf j r) = x ℓ₀ :=
            (cliqueStar_leaf_vecs_eq (m := m) hη hk (by omega) j r).2
          rw [hvec, sq]
      simp_rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    rw [hcl_sum, hlf_sum, ← sq] at hnorm
    change x v₀ ^ 2 + ((m : ℝ) - 1) * x u₀ ^ 2 + ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ^ 2 = 1 at hnorm
    have hk1_nn : (0 : ℝ) ≤ (η : ℝ) * ((k : ℝ) - 1) := by positivity
    have hxℓ_sq : ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ^ 2 ≤
        x v₀ ^ 2 * (((η : ℝ) * ((k : ℝ) - 1)) /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2) := by
      have h := pow_le_pow_left₀ (hx_pos ℓ₀).le hxℓ_le 2; rw [div_pow] at h
      have := mul_le_mul_of_nonneg_left h hk1_nn
      linarith [show ((η : ℝ) * ((k : ℝ) - 1)) *
        (x v₀ ^ 2 / (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2) =
        x v₀ ^ 2 * (((η : ℝ) * ((k : ℝ) - 1)) /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2) by ring]
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      linarith
    have hxu_sq : ((m : ℝ) - 1) * x u₀ ^ 2 ≤
        x v₀ ^ 2 * (((m : ℝ) - 1) * c₂ ^ 2 /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) := by
      have h := pow_le_pow_left₀ (hx_pos u₀).le hxu_le 2; rw [div_pow, mul_pow] at h
      have := mul_le_mul_of_nonneg_left h hm1_nn
      linarith [show ((m : ℝ) - 1) *
        (c₂ ^ 2 * x v₀ ^ 2 / (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) =
        x v₀ ^ 2 * (((m : ℝ) - 1) * c₂ ^ 2 /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) by ring]
    have hone_le : 1 ≤ x v₀ ^ 2 * (1 + ((η : ℝ) * ((k : ℝ) - 1)) /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2 +
        ((m : ℝ) - 1) * c₂ ^ 2 /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) := by
      have hnorm' :
          1 = x v₀ ^ 2 + ((m : ℝ) - 1) * x u₀ ^ 2 + ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ^ 2 :=
        hnorm.symm
      calc 1 = x v₀ ^ 2 + ((m : ℝ) - 1) * x u₀ ^ 2 + ((η : ℝ) * ((k : ℝ) - 1)) * x ℓ₀ ^ 2 :=
            hnorm'
        _ ≤ x v₀ ^ 2 + x v₀ ^ 2 * (((m : ℝ) - 1) * c₂ ^ 2 /
              (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) +
            x v₀ ^ 2 * (((η : ℝ) * ((k : ℝ) - 1)) /
              (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2) := by
            linarith [hxℓ_sq, hxu_sq]
        _ = x v₀ ^ 2 * (1 + ((η : ℝ) * ((k : ℝ) - 1)) /
              (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2 +
            ((m : ℝ) - 1) * c₂ ^ 2 /
              (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2) := by ring
    have hden_pos : 0 < 1 + ((η : ℝ) * ((k : ℝ) - 1)) /
        (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((k : ℝ) - 2)) ^ 2 +
        ((m : ℝ) - 1) * c₂ ^ 2 /
          (Real.sqrt ((η : ℝ) * ((k : ℝ) - 1)) - ((m : ℝ) - 2) * c₂) ^ 2 := by positivity
    exact (div_le_iff₀ hden_pos).mpr hone_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds hge_low hle_half

/-- Tight supremum theorem: for every `k ≥ 3`, `chebyshevSup k = 1 / 2`. -/
theorem chebyshevSup_eq_half {k : ℕ} (hk : 3 ≤ k) : chebyshevSup k = 1 / 2 := by
  refine le_antisymm (chebyshevSup_le_half (by omega)) ?_
  let f : ℕ → ℝ := fun m ↦ if hm : 2 * k ≤ m then
    let _ : NeZero m := ⟨by omega⟩
    |(cliqueStar m (m ^ (2 * k - 1)) k).principalEigenvec k
        (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ k -
      (cliqueStar m (m ^ (2 * k - 1)) k).shadowPrincipalVec
        (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ 2|
  else 0
  have hy_tend : Filter.Tendsto
      (fun m : ℕ ↦ if hm : 2 * k ≤ m then
        let _ : NeZero m := ⟨by omega⟩
        (cliqueStar m (m ^ (2 * k - 1)) k).principalEigenvec k
          (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ k
      else 0)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) - 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    have hdom : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ k / ((m : ℝ) - 1)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (2 : ℝ) ^ k)).div_atTop hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
      rw [dite_eq_left hm]; let _ : NeZero m := ⟨by omega⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
      let _ := cliqueStarVert_nontrivial (η := m ^ (2 * k - 1)) (k := k) (by omega : 2 ≤ m)
      exact pow_nonneg ((cliqueStar m (m ^ (2 * k - 1)) k).principalEigenvec_pos (by omega)
        (cliqueStar_vertexSet _ _ _) (cliqueStar_isUniform m (m ^ (2 * k - 1)) k hm1 (by omega))
        (cliqueStar_isConnected (by omega) (by omega)) _).le k
    · filter_upwards [Filter.eventually_ge_atTop (2 * k),
        eventually_cliqueStar_ratio_le_half hk] with m hm hsmall
      rw [dite_eq_left hm]; let _ : NeZero m := ⟨by omega⟩
      exact cliqueStar_hub_principalEigenvec_pow_le (Nat.one_le_pow _ _ (by omega)) hk hm hsmall
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds (1 / 2)) := by
    have habs := continuous_abs.continuousAt.tendsto.comp
      (hy_tend.sub (tendsto_cliqueStar_hub_shadowPrincipalVec_sq hk))
    rw [zero_sub, abs_neg, abs_of_pos (by norm_num)] at habs
    refine habs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
    simp [f, hm]
  have hle : ∀ᶠ m : ℕ in Filter.atTop, f m ≤ chebyshevSup k := by
    filter_upwards [Filter.eventually_ge_atTop (2 * k)] with m hm
    dsimp [f]; rw [dite_eq_left hm]; let _ : NeZero m := ⟨by omega⟩
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    let _ := cliqueStarVert_nontrivial (η := m ^ (2 * k - 1)) (k := k) (by omega : 2 ≤ m)
    let H := cliqueStar m (m ^ (2 * k - 1)) k
    have hmem : H.chebyshevCentralityDist k ∈ chebyshevDistSet k :=
      mem_chebyshevDistSet_of_isConnected (by omega) (cliqueStar_vertexSet _ _ _)
        (cliqueStar_isUniform m (m ^ (2 * k - 1)) k hm1 (by omega))
        (cliqueStar_isConnected (by omega) (by omega))
    have hpt : |H.principalEigenvec k (.clique ⟨0, hm1⟩) ^ k -
        H.shadowPrincipalVec (.clique ⟨0, hm1⟩) ^ 2| ≤ H.chebyshevCentralityDist k := by
      rw [Hypergraph.chebyshevCentralityDist_def]
      exact Finset.le_sup' (fun v : CliqueStarVert m (m ^ (2 * k - 1)) k ↦
        |H.principalEigenvec k v ^ k - H.shadowPrincipalVec v ^ 2|) (Finset.mem_univ _)
    exact hpt.trans (le_csSup (chebyshevDistSet_bddAbove (by omega)) hmem)
  exact le_of_tendsto hf_tend hle

/-- Source erratum witness: for every `k ≥ 3`, `chebyshevDistSet k` has no maximum element
(even though its supremum is `1 / 2`), because every finite connected `k`-uniform hypergraph has
`chebyshevCentralityDist k < 1 / 2`. -/
theorem erratum_chebyshevMax_not_attained {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ m ∈ chebyshevDistSet k, IsGreatest (chebyshevDistSet k) m := by
  rintro ⟨m, ⟨n, hn, H, hV, hU, hConn, rfl⟩, hm_great⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hlt : H.chebyshevCentralityDist k < 1 / 2 :=
    H.chebyshevCentralityDist_lt_half (by omega) hV hU hConn
  have heq : H.chebyshevCentralityDist k = chebyshevSup k := hm_great.csSup_eq.symm
  rw [chebyshevSup_eq_half hk] at heq
  linarith

/-- Conjecture on the asymptotic behavior of the gap `Δ_k - 1 / 2`: `Δ_k = 1 / 2 + o(1)` as
`k → ∞`. -/
def ChebyshevGapAsymptoticConjecture : Prop :=
  (fun k : ℕ ↦ chebyshevSup k - 1 / 2) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))

lemma chebyshevGapAsymptoticConjecture_def :
    ChebyshevGapAsymptoticConjecture =
      ((fun k : ℕ ↦ chebyshevSup k - 1 / 2) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) := rfl

/-- Unconditional proof of `ChebyshevGapAsymptoticConjecture` (in fact `chebyshevSup k - 1 / 2 = 0`
for all `k ≥ 3`). -/
theorem chebyshevGapAsymptoticConjecture_holds : ChebyshevGapAsymptoticConjecture := by
  rw [chebyshevGapAsymptoticConjecture_def]
  refine (Asymptotics.isLittleO_zero (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop).congr' ?_
    (Filter.EventuallyEq.refl _ _)
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  simp [chebyshevSup_eq_half hk]

end TightChebyshevSupremum

end Papers.arxiv_2201_12034
