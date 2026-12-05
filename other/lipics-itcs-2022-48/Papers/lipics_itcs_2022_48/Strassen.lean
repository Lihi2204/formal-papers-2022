module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   and Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations",
   lipics-itcs-2022-48, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.lipics_itcs_2022_48.Corner
public import Papers.lipics_itcs_2022_48.StrassenTypes

import Cslib.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Strassen's Theorem on Tight Sets and Maximality for Corner Hypergraphs

This module formalizes Section 3.2–3.3 and Theorem 8 of *Larger Corner-Free Sets from Combinatorial
Degenerations* (LIPIcs ITCS 2022, 48).

## Main results

- `strassen_asympInducedMatchingNum_tight` (**Theorem 35**): For any nonempty tight subset
  `Φ ⊆ ∏ i : Fin 3, I i`, `Q̃_IM(Φ) = sup_{P ∈ P(Φ)} min_{i ∈ Fin 3} 2^{H(P_i)}`.
- `cornerHypergraph_support_isTight` (**Theorem 36**): For every finite abelian group `G`, the
  support `Φ_{H_{cor, G}}` of `cornerHypergraph G` is tight.
- `corollary37_corner_asympInducedMatchingNum` (**Corollary 37**): `Q̃_IM(H_{cor, G}) = |G|^2`.
- `theorem8_corner_inducedMatching_rate` (**Theorem 8**): For every `ε > 0`, `H_{cor, G}^{⊠ n}`
  eventually contains an induced matching of size at least `|G|^{(2 - ε) n}`.
-/

namespace Papers.lipics_itcs_2022_48

open Filter Topology Cslib.Probability.PMF
open scoped ENNReal

section StrassenLower

private lemma strassen_asymp_root_tendsto (Acard Ccard Bu : ℕ) (hA : 1 ≤ Acard) (H' : ℝ) :
    Tendsto (fun m : ℕ =>
        (((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) *
          Real.exp (-4 * Real.sqrt (Real.log ((16 * Acard ^ (m + 1) + 4 * Bu + 6 : ℕ) : ℝ))) *
          ((5 / 16 : ℝ) / max (16 : ℝ) (4 * Bu + 6))) ^ ((m + 1 : ℝ)⁻¹))
      atTop (𝓝 ((2 : ℝ) ^ H')) := by
  let Mup : ℕ → ℕ := fun m => 16 * Acard ^ (m + 1) + 4 * Bu + 6
  let c₀ : ℝ := (5 / 16 : ℝ) / max (16 : ℝ) (4 * Bu + 6)
  have hc₀_pos : 0 < c₀ := by positivity
  let L_seq : ℕ → ℝ := fun m =>
    ((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) *
      Real.exp (-4 * Real.sqrt (Real.log (Mup m))) * c₀
  change Tendsto (fun m : ℕ => (L_seq m) ^ ((m + 1 : ℝ)⁻¹)) atTop (𝓝 ((2 : ℝ) ^ H'))
  have h1 : ∀ m : ℕ, (L_seq m) ^ ((m + 1 : ℝ)⁻¹) =
      (2 : ℝ) ^ H' *
        Real.exp (-(Ccard : ℝ) * (Real.log (m + 2 : ℝ) / (m + 1 : ℝ))) *
        Real.exp (-4 * Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ)) *
        c₀ ^ ((m + 1 : ℝ)⁻¹) := by
    intro m
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    dsimp [L_seq]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity)]
    have hpow2 : ((2 : ℝ) ^ ((m + 1 : ℝ) * H')) ^ ((m + 1 : ℝ)⁻¹) = (2 : ℝ) ^ H' := by
      have hexp : ((m + 1 : ℝ) * H') * (m + 1 : ℝ)⁻¹ = H' := by field_simp [hm1.ne']
      rw [← Real.rpow_mul (by norm_num), hexp]
    have hpowM : ((m + 2 : ℝ) ^ Ccard) ^ ((m + 1 : ℝ)⁻¹) =
        (Real.exp (-(Ccard : ℝ) * (Real.log (m + 2 : ℝ) / (m + 1 : ℝ))))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm2.le, Real.rpow_def_of_pos hm2, ← Real.exp_neg]
      congr 1
      ring
    have hpowExp : (Real.exp (-4 * Real.sqrt (Real.log (Mup m)))) ^ ((m + 1 : ℝ)⁻¹) =
        Real.exp (-4 * Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ)) := by
      rw [← Real.exp_mul, div_eq_mul_inv]
    rw [hpow2, hpowM, div_inv_eq_mul, hpowExp]
  simp_rw [h1]
  have hlim_deg : Tendsto (fun m : ℕ =>
      Real.exp (-(Ccard : ℝ) * (Real.log (m + 2 : ℝ) / (m + 1 : ℝ)))) atTop (𝓝 1) := by
    have hlogx : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hx2 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlog2 : Tendsto (fun m : ℕ => Real.log (m + 2 : ℝ) / (m + 2 : ℝ)) atTop (𝓝 0) :=
      hlogx.comp hx2
    have hrat : Tendsto (fun m : ℕ => ((m : ℝ) + 2) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : ∀ m : ℕ, ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := fun m => by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring
      simp_rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hmul : Tendsto (fun m : ℕ => Real.log (m + 2 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) := by
      have hcongr : ∀ m : ℕ, Real.log (m + 2 : ℝ) / (m + 1 : ℝ) =
          (Real.log (m + 2 : ℝ) / (m + 2 : ℝ)) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := fun m => by
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm2]
      simp_rw [hcongr]
      simpa using hlog2.mul hrat
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := -(Ccard : ℝ))).mul hmul)
  have hlim_exp : Tendsto (fun m : ℕ =>
      Real.exp (-4 * Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ))) atTop (𝓝 1) := by
    let C₀ : ℝ := (16 + 4 * (Bu : ℝ) + 6) * (Acard : ℝ)
    have hC₀_ge : 1 ≤ C₀ := by
      have hAR : (1 : ℝ) ≤ Acard := by exact_mod_cast hA
      dsimp [C₀]
      nlinarith
    have hsqrt_tend : Tendsto (fun m : ℕ =>
        Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun m : ℕ => Real.sqrt (Real.log C₀ / (m + 1 : ℝ)))
        (fun m => by positivity) (fun m => ?_) ?_
      · have hMup_le : (Mup m : ℝ) ≤ C₀ ^ (m + 1) := by
          have hAR : (1 : ℝ) ≤ Acard := by exact_mod_cast hA
          have hA_pow : (1 : ℝ) ≤ (Acard : ℝ) ^ (m + 1) := one_le_pow₀ hAR
          have hB : (1 : ℝ) ≤ 16 + 4 * (Bu : ℝ) + 6 := by linarith
          have hB_pow : (16 + 4 * (Bu : ℝ) + 6) ≤ (16 + 4 * (Bu : ℝ) + 6) ^ (m + 1) :=
            le_self_pow₀ hB (Nat.add_one_ne_zero m)
          dsimp [Mup, C₀]
          push_cast
          calc 16 * (Acard : ℝ) ^ (m + 1) + 4 * (Bu : ℝ) + 6
              ≤ 16 * (Acard : ℝ) ^ (m + 1) + (4 * (Bu : ℝ) + 6) * (Acard : ℝ) ^ (m + 1) := by
                nlinarith
            _ = (16 + 4 * (Bu : ℝ) + 6) * (Acard : ℝ) ^ (m + 1) := by ring
            _ ≤ (16 + 4 * (Bu : ℝ) + 6) ^ (m + 1) * (Acard : ℝ) ^ (m + 1) := by gcongr
            _ = ((16 + 4 * (Bu : ℝ) + 6) * (Acard : ℝ)) ^ (m + 1) := (mul_pow _ _ _).symm
        have hlog_le : Real.log (Mup m) ≤ ((m : ℝ) + 1) * Real.log C₀ := by
          have hMup_pos : (0 : ℝ) < Mup m := by dsimp [Mup]; positivity
          have h1 := Real.log_le_log hMup_pos hMup_le
          rw [Real.log_pow] at h1
          simpa only [Nat.cast_add, Nat.cast_one] using h1
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        calc Real.sqrt (Real.log (Mup m)) / ((m : ℝ) + 1)
            ≤ Real.sqrt (((m : ℝ) + 1) * Real.log C₀) / ((m : ℝ) + 1) := by gcongr
          _ = Real.sqrt (Real.log C₀ / ((m : ℝ) + 1)) := by
              have hC₀_log : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀_ge
              symm
              refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
              rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
              field_simp [hm1.ne']
      · have hdiv0 : Tendsto (fun m : ℕ => Real.log C₀ / (m + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hdiv0.sqrt
    have harg : Tendsto (fun m : ℕ => -4 * Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ))
        atTop (𝓝 0) := by
      have hcongr : ∀ m : ℕ, -4 * Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ) =
          (-4) * (Real.sqrt (Real.log (Mup m)) / (m + 1 : ℝ)) := fun m => by ring
      simp_rw [hcongr]
      simpa using (tendsto_const_nhds (x := (-4 : ℝ))).mul hsqrt_tend
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp harg
  have hlim_c₀ : Tendsto (fun m : ℕ => c₀ ^ ((m + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcont : ContinuousAt (fun x : ℝ => c₀ ^ x) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hc₀_pos.ne')
    have hcomp : Tendsto ((fun x : ℝ => c₀ ^ x) ∘ (fun m : ℕ => ((m + 1 : ℝ)⁻¹)))
        atTop (𝓝 (c₀ ^ (0 : ℝ))) := hcont.tendsto.comp h0
    simpa only [Function.comp_def, Real.rpow_zero] using hcomp
  simpa using (((tendsto_const_nhds.mul hlim_deg).mul hlim_exp).mul hlim_c₀)

private lemma strassen_lower_step {I : Fin 3 → Type*} [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (I i)] {Φ : Set (∀ i : Fin 3, I i)}
    (P : PMF (∀ i : Fin 3, I i)) (hPsupp : P.support ⊆ Φ)
    (u : ∀ i : Fin 3, I i → ℤ) (huinj : ∀ i : Fin 3, Function.Injective (u i))
    (hu0 : ∀ a ∈ Φ, ∑ i : Fin 3, u i (a i) = 0) (Bu : ℕ)
    (hu_diff_lt : ∀ (i : Fin 3) (a b : I i), (u i a - u i b).natAbs < 2 * Bu)
    (a₀ : ∀ i : Fin 3, I i) (ha₀ : a₀ ∈ P.support) (H' : ℝ) (m : ℕ)
    (hEnt : ∀ i : Fin 3, H' ≤ entropy ((empiricalPMF (m + 1) (Nat.succ_pos m)
        (roundCounts P a₀ (m + 1)) (sum_roundCounts P a₀ (m + 1))).map (· i))) :
    ∃ D : Finset (∀ i : Fin 3, Fin (m + 1) → I i),
      IsInducedMatching (suppPow Φ (m + 1)) D ∧
      (((2 : ℝ) ^ ((m + 1 : ℝ) * H') /
          ((m + 2 : ℝ) ^ max (Fintype.card (I 0))
            (max (Fintype.card (I 1)) (Fintype.card (I 2))))) *
        Real.exp (-4 * Real.sqrt (Real.log
          ((16 * (max 1 (Fintype.card (∀ i : Fin 3, I i))) ^ (m + 1) + 4 * Bu + 6 : ℕ) : ℝ))) /
        (max (16 : ℝ) (4 * Bu + 6)) * (5 / 16) ≤ D.card) := by
    classical
    let Ccard : ℕ := max (Fintype.card (I 0)) (max (Fintype.card (I 1)) (Fintype.card (I 2)))
    let Acard : ℕ := max 1 (Fintype.card (∀ i : Fin 3, I i))
    let Mup : ℕ → ℕ := fun m => 16 * Acard ^ (m + 1) + 4 * Bu + 6
    let n := m + 1
    let c := roundCounts P a₀ n
    have hc_sum : ∑ a, c a = n := sum_roundCounts P a₀ n
    let q := empiricalPMF n (Nat.succ_pos m) c hc_sum
    let cmarg : ∀ i : Fin 3, I i → ℕ := fun i b =>
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j : Fin 3, I j => a i = b), c a
    have hcmarg_sum : ∀ i : Fin 3, ∑ b : I i, cmarg i b = n := by
      intro i
      have hfw : (∑ b : I i,
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j : Fin 3, I j => a i = b), c a) =
          ∑ a : ∀ j : Fin 3, I j, c a :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) c
      exact hfw.trans hc_sum
    have hq_marg_eq : ∀ i : Fin 3, q.map (· i) =
        empiricalPMF n (Nat.succ_pos m) (cmarg i) (hcmarg_sum i) := by
      intro i
      ext b
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
      have hsum_flt : q.map (· i) b =
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j : Fin 3, I j => a i = b), q a := by
        rw [PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun a ha => (ha (Finset.mem_univ a)).elim)]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hab : a i = b
        · simp [hab]
        · simp [hab, Ne.symm hab]
      rw [hsum_flt, ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top q a), empiricalPMF_toReal]
      have hcongr : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, I j => a i = b), (q a).toReal =
          ∑ a ∈ Finset.univ.filter (fun a : ∀ j, I j => a i = b), (c a : ℝ) / n :=
        Finset.sum_congr rfl fun a _ => empiricalPMF_toReal n (Nat.succ_pos m) c hc_sum a
      rw [hcongr, ← Finset.sum_div, ← Nat.cast_sum]
    let T' : Finset (∀ i : Fin 3, Fin n → I i) :=
      Finset.univ.filter fun x => (∀ t : Fin n, (fun i => x i t) ∈ Φ) ∧
        ∀ i : Fin 3, x i ∈ histFinset n (cmarg i)
    have hTne : T'.Nonempty := by
      have hpos_mul : 0 < (histFinset n c).card * ∏ a, Nat.factorial (c a) := by
        rw [histFinset_card_mul_prod_factorial n c hc_sum]
        exact Nat.factorial_pos n
      have hc_pos : 0 < (histFinset n c).card := Nat.pos_of_mul_pos_right hpos_mul
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hc_pos
      let x : ∀ i : Fin 3, Fin n → I i := fun i t => x₀ t i
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro t
        refine hPsupp (roundCounts_support P ha₀ n ?_)
        intro hc0
        change c (x₀ t) = 0 at hc0
        rw [mem_histFinset_iff] at hx₀
        have hfl := hx₀ (x₀ t)
        rw [hc0] at hfl
        have hpos : 0 < (Finset.univ.filter fun s : Fin n => x₀ s = x₀ t).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        omega
      · intro i
        rw [mem_histFinset_iff] at hx₀ ⊢
        intro b
        have hfib : (Finset.univ.filter fun t : Fin n => x₀ t i = b) =
            (Finset.univ.filter fun a : ∀ j, I j => a i = b).biUnion
              (fun a => Finset.univ.filter fun t : Fin n => x₀ t = a) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun ht => ⟨x₀ t, ht, rfl⟩, fun ⟨a, ha, hta⟩ => hta ▸ ha⟩
        rw [hfib, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun a _ => hx₀ a
        · intro a₁ _ a₂ _ hne
          exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
            hne (((Finset.mem_filter.mp hs₁).2).symm.trans (Finset.mem_filter.mp hs₂).2)
    have hfib_const : ∀ (i : Fin 3) {y₁ y₂ : Fin n → I i},
        y₁ ∈ histFinset n (cmarg i) → y₂ ∈ histFinset n (cmarg i) →
        (T'.filter fun x => x i = y₁).card = (T'.filter fun x => x i = y₂).card := by
      intro i y₁ y₂ hy₁ hy₂
      have hy_hist : ∀ b, (Finset.univ.filter fun t => y₁ t = b).card =
          (Finset.univ.filter fun t => y₂ t = b).card := by
        intro b
        rw [mem_histFinset_iff] at hy₁ hy₂
        exact (hy₁ b).trans (hy₂ b).symm
      obtain ⟨σ, hσ⟩ := exists_permutation_of_same_hist hy_hist
      refine Finset.card_bij (fun x _ j t => x j (σ t)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T'] at hx ⊢
        refine ⟨⟨fun t => hx.1.1 (σ t), fun j => perm_histFinset_mem (hx.1.2 j) σ⟩, ?_⟩
        ext t
        rw [hx.2, hσ t]
      · intro x₁ _ x₂ _ hpeq
        ext j t
        have := congrFun (congrFun hpeq j) (σ.symm t)
        simpa using this
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T'] at hz
        have hz' : (fun j t => z j (σ.symm t)) ∈ T' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => hz.1.1 (σ.symm t),
            fun j => perm_histFinset_mem (hz.1.2 j) σ.symm⟩
        refine ⟨fun j t => z j (σ.symm t), Finset.mem_filter.mpr ⟨hz', ?_⟩, ?_⟩
        · ext t
          dsimp only
          rw [congrFun hz.2 (σ.symm t), ← hσ (σ.symm t), σ.apply_symm_apply]
        · ext j t
          simp
    have hy0_ex : ∀ i : Fin 3, ∃ y₀ : Fin n → I i, y₀ ∈ histFinset n (cmarg i) := by
      intro i
      have hpos_mul : 0 < (histFinset n (cmarg i)).card * ∏ b, Nat.factorial (cmarg i b) := by
        rw [histFinset_card_mul_prod_factorial n (cmarg i) (hcmarg_sum i)]
        exact Nat.factorial_pos n
      exact Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos_mul)
    have hhist_pos : ∀ i : Fin 3, 1 ≤ (histFinset n (cmarg i)).card := fun i =>
      Finset.card_pos.mpr ⟨(hy0_ex i).choose, (hy0_ex i).choose_spec⟩
    let deg : Fin 3 → ℕ := fun i => (T'.filter fun x => x i = (hy0_ex i).choose).card
    have hT_eq_deg : ∀ i : Fin 3, T'.card = deg i * (histFinset n (cmarg i)).card := by
      intro i
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : ∀ j, Fin n → I j => x i)
        (s := T') (t := histFinset n (cmarg i)) (fun x hx => (Finset.mem_filter.mp hx).2.2 i)
      rw [hpart]
      have hconst : ∀ y ∈ histFinset n (cmarg i),
          (T'.filter fun x => x i = y).card = deg i := fun y hy =>
        hfib_const i hy (hy0_ex i).choose_spec
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdeg_pos : ∀ i : Fin 3, 1 ≤ deg i := by
      intro i
      have hprod_pos : 0 < deg i * (histFinset n (cmarg i)).card := by
        rw [← hT_eq_deg i]
        exact hTne.card_pos
      exact Nat.pos_of_mul_pos_right hprod_pos
    have hT_ge_marg : ∀ i : Fin 3, (histFinset n (cmarg i)).card ≤ T'.card := by
      intro i
      rw [hT_eq_deg i]
      exact Nat.le_mul_of_pos_left _ (hdeg_pos i)
    have hdeg_le_T : ∀ i : Fin 3, deg i ≤ T'.card := by
      intro i
      rw [hT_eq_deg i]
      exact Nat.le_mul_of_pos_right _ (hhist_pos i)
    have hT_le_pow : T'.card ≤ Acard ^ n := by
      have h1 : T'.card ≤ Fintype.card (∀ i : Fin 3, Fin n → I i) := Finset.card_le_univ _
      have h2 : Fintype.card (∀ i : Fin 3, Fin n → I i) =
          (Fintype.card (∀ i : Fin 3, I i)) ^ n := by
        rw [Fintype.card_congr (Equiv.piComm fun _ _ => _), Fintype.card_fun, Fintype.card_fin]
      rw [h2] at h1
      exact h1.trans (Nat.pow_le_pow_left (le_max_right _ _) n)
    let degMax : ℕ := max (deg 0) (max (deg 1) (deg 2))
    have hdegMax_le : degMax ≤ Acard ^ n := by
      refine max_le ((hdeg_le_T 0).trans hT_le_pow)
        (max_le ((hdeg_le_T 1).trans hT_le_pow) ((hdeg_le_T 2).trans hT_le_pow))
    have hdegMax_att : ∃ i₀ : Fin 3, deg i₀ = degMax := by
      rcases le_total (deg 0) (max (deg 1) (deg 2)) with h0 | h0
      · rcases le_total (deg 1) (deg 2) with h1 | h1
        · exact ⟨2, by simp [degMax, max_eq_right h0, max_eq_right h1]⟩
        · exact ⟨1, by simp [degMax, max_eq_right h0, max_eq_left h1]⟩
      · exact ⟨0, by simp [degMax, max_eq_left h0]⟩
    have hdegMax_pos : 0 < degMax := lt_of_lt_of_le (hdeg_pos 0) (le_max_left _ _)
    let L : ℕ := max (8 * degMax) (max (2 * Bu) 3)
    have hL_ge : L ≠ 0 := by dsimp [L]; omega
    obtain ⟨M, hMp, hML, hM2L⟩ := Nat.exists_prime_lt_and_le_two_mul L hL_ge
    have : Fact M.Prime := ⟨hMp⟩
    have hM3 : 3 < M := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hML
    have hM_bu : 2 * Bu < M := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hML
    have hM_deg : 8 * degMax < M := lt_of_le_of_lt (le_max_left _ _) hML
    have hM_le_Mup : M ≤ Mup m := by
      dsimp [n] at hdegMax_le
      dsimp [Mup, L] at *
      omega
    have h2inv : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
      have hgcd : Nat.gcd (2 : ZMod M).val M = 1 := by
        have h2lt : 2 < M := by omega
        have hval : (2 : ZMod M).val = 2 := by simpa using ZMod.val_natCast_of_lt h2lt
        rw [hval, Nat.gcd_comm]
        exact hMp.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd
          omega
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (2 : ZMod M)
    let N : ℕ := (M + 1) / 2
    obtain ⟨B, hBsub, hBcard, hB3ap⟩ := rothNumberNat_spec N
    let Param := (Fin n → ZMod M) × ZMod M × ZMod M
    let f : Param → ∀ i : Fin 3, (Fin n → I i) → ZMod M := fun p i y =>
      match i with
      | 0 => p.2.1 + ∑ t : Fin n, p.1 t * (u 0 (y t) : ZMod M)
      | 1 => p.2.2 - (2 : ZMod M)⁻¹ * ∑ t : Fin n, p.1 t * (u 1 (y t) : ZMod M)
      | 2 => 2 * p.2.2 - p.2.1 + ∑ t : Fin n, p.1 t * (u 2 (y t) : ZMod M)
    have hf_rel : ∀ (p : Param) (z : ∀ i : Fin 3, Fin n → I i),
        (∀ t : Fin n, (fun i => z i t) ∈ Φ) →
        f p 0 (z 0) + f p 2 (z 2) = 2 * f p 1 (z 1) := by
      intro p z hz
      have hsum0 : (∑ t : Fin n, p.1 t * (u 0 (z 0 t) : ZMod M)) +
          (∑ t : Fin n, p.1 t * (u 2 (z 2 t) : ZMod M)) =
          -(∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M)) := by
        rw [← Finset.sum_add_distrib]
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun t _ => ?_
        have hzt := hu0 (fun i => z i t) (hz t)
        rw [Fin.sum_univ_three] at hzt
        have hztZ : ((u 0 (z 0 t) + u 1 (z 1 t) + u 2 (z 2 t) : ℤ) : ZMod M) = 0 := by
          simp [hzt]
        push_cast at hztZ
        calc p.1 t * (u 0 (z 0 t) : ZMod M) + p.1 t * (u 2 (z 2 t) : ZMod M) +
              p.1 t * (u 1 (z 1 t) : ZMod M)
            = p.1 t * ((u 0 (z 0 t) : ZMod M) + (u 1 (z 1 t) : ZMod M) +
                (u 2 (z 2 t) : ZMod M)) := by ring
          _ = 0 := by rw [hztZ, mul_zero]
      calc f p 0 (z 0) + f p 2 (z 2)
          = 2 * p.2.2 + ((∑ t : Fin n, p.1 t * (u 0 (z 0 t) : ZMod M)) +
              (∑ t : Fin n, p.1 t * (u 2 (z 2 t) : ZMod M))) := by
            simp only [f]; ring
        _ = 2 * p.2.2 - ∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M) := by
            rw [hsum0, sub_eq_add_neg]
        _ = 2 * (p.2.2 - (2 : ZMod M)⁻¹ * ∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M)) := by
            calc 2 * p.2.2 - ∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M)
                = 2 * p.2.2 - (2 * (2 : ZMod M)⁻¹) *
                    ∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M) := by rw [h2inv, one_mul]
              _ = 2 * (p.2.2 - (2 : ZMod M)⁻¹ *
                    ∑ t : Fin n, p.1 t * (u 1 (z 1 t) : ZMod M)) := by ring
    have h3ap_zmod : ∀ b0 ∈ B, ∀ b1 ∈ B, ∀ b2 ∈ B,
        (b0 : ZMod M) + (b2 : ZMod M) = 2 * (b1 : ZMod M) → b0 = b1 ∧ b1 = b2 := by
      intro b0 hb0 b1 hb1 b2 hb2 heq
      have hlt0 : b0 < N := Finset.mem_range.mp (hBsub hb0)
      have hlt1 : b1 < N := Finset.mem_range.mp (hBsub hb1)
      have hlt2 : b2 < N := Finset.mem_range.mp (hBsub hb2)
      have hsum_lt : b0 + b2 < M := by omega
      have hmul_lt : b1 + b1 < M := by omega
      have hval : ((b0 + b2 : ℕ) : ZMod M).val = ((b1 + b1 : ℕ) : ZMod M).val := by
        congr 1
        push_cast
        simpa [two_mul] using heq
      rw [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt hmul_lt] at hval
      have hb01 : b0 = b1 := hB3ap hb0 hb1 hb2 hval
      have hb12 : b1 = b2 := by omega
      exact ⟨hb01, hb12⟩
    let W : Param → Finset (∀ i : Fin 3, Fin n → I i) := fun p =>
      T'.filter fun x => ∃ b ∈ B,
        f p 0 (x 0) = (b : ZMod M) ∧ f p 1 (x 1) = (b : ZMod M) ∧ f p 2 (x 2) = (b : ZMod M)
    let D : Param → Finset (∀ i : Fin 3, Fin n → I i) := fun p =>
      (W p).filter fun x => ∀ w' ∈ W p, w' ≠ x → ∀ i : Fin 3, w' i ≠ x i
    have hD_ind : ∀ p : Param, IsInducedMatching (suppPow Φ n) (D p) := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · rintro x hx y hy hxy i heq
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        exact absurd heq (hx'.2 y hy'.1 hxy.symm i).symm
      · intro x hx
        have hxW := (Finset.mem_filter.mp hx).1
        have hxT := (Finset.mem_filter.mp hxW).1
        exact (Finset.mem_filter.mp hxT).2.1
      · intro z hz hproj
        have hz_all : ∀ i : Fin 3, ∃ x_i ∈ D p, x_i i = z i := hproj
        obtain ⟨x0, hx0D, hx0z⟩ := hz_all 0
        obtain ⟨x1, hx1D, hx1z⟩ := hz_all 1
        obtain ⟨x2, hx2D, hx2z⟩ := hz_all 2
        have hx0W := (Finset.mem_filter.mp hx0D).1
        have hx1W := (Finset.mem_filter.mp hx1D).1
        have hx2W := (Finset.mem_filter.mp hx2D).1
        have hzT : z ∈ T' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, fun i => ?_⟩
          fin_cases i <;> dsimp
          · rw [← hx0z]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx0W).1).2.2 0
          · rw [← hx1z]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx1W).1).2.2 1
          · rw [← hx2z]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx2W).1).2.2 2
        obtain ⟨b0, hb0B, hf00, _, _⟩ := (Finset.mem_filter.mp hx0W).2
        obtain ⟨b1, hb1B, _, hf11, _⟩ := (Finset.mem_filter.mp hx1W).2
        obtain ⟨b2, hb2B, _, _, hf22⟩ := (Finset.mem_filter.mp hx2W).2
        have hrel := hf_rel p z hz
        rw [← hx0z, ← hx1z, ← hx2z, hf00, hf11, hf22] at hrel
        obtain ⟨rfl, rfl⟩ := h3ap_zmod b0 hb0B b1 hb1B b2 hb2B hrel
        have hzW : z ∈ W p := Finset.mem_filter.mpr ⟨hzT, b0, hb0B,
          hx0z ▸ hf00, hx1z ▸ hf11, hx2z ▸ hf22⟩
        have hz_eq_x0 : z = x0 := by
          by_contra hne
          exact (Finset.mem_filter.mp hx0D).2 z hzW hne 0 hx0z.symm
        exact hz_eq_x0 ▸ hx0D
    have hsum_W : ∑ p : Param, (W p).card = T'.card * B.card * M ^ n := by
      have hswap : (∑ p : Param, (W p).card) =
          ∑ x ∈ T', ∑ p : Param, if x ∈ W p then 1 else 0 := by
        simp only [W, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hxT => Finset.sum_congr rfl fun p _ => ?_
        simp only [W, Finset.mem_filter, hxT, true_and]
      rw [hswap]
      have hterm : ∀ x ∈ T', (∑ p : Param, if x ∈ W p then 1 else 0) = B.card * M ^ n := by
        intro x hxT
        have hxΦ : ∀ t : Fin n, (fun i => x i t) ∈ Φ := (Finset.mem_filter.mp hxT).2.1
        let e : Param ≃ (Fin n → ZMod M) × ZMod M × ZMod M :=
          { toFun := fun p => (p.1, f p 0 (x 0), f p 1 (x 1))
            invFun := fun q =>
              (q.1, q.2.1 - ∑ t : Fin n, q.1 t * (u 0 (x 0 t) : ZMod M),
                q.2.2 + (2 : ZMod M)⁻¹ * ∑ t : Fin n, q.1 t * (u 1 (x 1 t) : ZMod M))
            left_inv := fun ⟨h, s0, s1⟩ => by
              ext
              · rfl
              · simp [f]
              · simp [f]
            right_inv := fun ⟨h, a, b⟩ => by
              ext
              · rfl
              · simp [f]
              · simp [f] }
        have hbij : (Finset.univ.filter fun p : Param => x ∈ W p).card = B.card * M ^ n := by
          let target : Finset ((Fin n → ZMod M) × ZMod M × ZMod M) :=
            Finset.univ ×ˢ (B.image fun b : ℕ => ((b : ZMod M), (b : ZMod M)))
          have himg : (Finset.univ.filter fun p : Param => x ∈ W p).map e.toEmbedding =
              target := by
            ext ⟨h, a, bval⟩
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.coe_toEmbedding, target, Finset.mem_product, Finset.mem_image, W, hxT]
            constructor
            · rintro ⟨p, ⟨k, hkB, hf0, hf1, _⟩, hpq⟩
              have hpa : f p 0 (x 0) = a := (Prod.ext_iff.1 (Prod.ext_iff.1 hpq).2).1
              have hpb : f p 1 (x 1) = bval := (Prod.ext_iff.1 (Prod.ext_iff.1 hpq).2).2
              exact ⟨k, hkB, Prod.ext (hf0.symm.trans hpa) (hf1.symm.trans hpb)⟩
            · rintro ⟨k, hkB, hkab⟩
              refine ⟨e.symm (h, a, bval), ?_, e.apply_symm_apply _⟩
              have heq0 : f (e.symm (h, a, bval)) 0 (x 0) = a := by
                have := congrArg (fun z => z.2.1) (e.apply_symm_apply (h, a, bval))
                exact this
              have heq1 : f (e.symm (h, a, bval)) 1 (x 1) = bval := by
                have := congrArg (fun z => z.2.2) (e.apply_symm_apply (h, a, bval))
                exact this
              have ha_k : a = (k : ZMod M) := (Prod.ext_iff.1 hkab).1.symm
              have hb_k : bval = (k : ZMod M) := (Prod.ext_iff.1 hkab).2.symm
              refine ⟨k, hkB, heq0.trans ha_k, heq1.trans hb_k, ?_⟩
              have hrel := hf_rel (e.symm (h, a, bval)) x hxΦ
              rw [heq0.trans ha_k, heq1.trans hb_k] at hrel
              calc f (e.symm (h, a, bval)) 2 (x 2)
                  = 2 * (k : ZMod M) - (k : ZMod M) := eq_sub_of_add_eq' hrel
                _ = (k : ZMod M) := by ring
          rw [← Finset.card_map e.toEmbedding, himg]
          simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, ZMod.card]
          have hinjB : Set.InjOn (fun b : ℕ => ((b : ZMod M), (b : ZMod M))) (B : Set ℕ) := by
            intro b₁ hb₁ b₂ hb₂ hbb
            have h1lt : b₁ < M := lt_of_lt_of_le (Finset.mem_range.mp (hBsub hb₁)) (by omega)
            have h2lt : b₂ < M := lt_of_lt_of_le (Finset.mem_range.mp (hBsub hb₂)) (by omega)
            have hval : ((b₁ : ZMod M)).val = ((b₂ : ZMod M)).val :=
              congrArg ZMod.val (Prod.ext_iff.1 hbb).1
            simpa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] using hval
          rw [Finset.card_image_of_injOn hinjB, mul_comm]
        simpa only [Finset.card_filter] using hbij
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      ring
    have hsum_bad : ∑ p : Param, ((W p).card - (D p).card) ≤
        3 * degMax * T'.card * B.card * M ^ m := by
      have hper_p : ∀ p : Param, (W p).card - (D p).card ≤
          ∑ i : Fin 3, ∑ x ∈ T', ∑ w' ∈ T',
            if (w' ≠ x ∧ w' i = x i ∧ x ∈ W p ∧ w' ∈ W p) then 1 else 0 := by
        intro p
        have hsub : (W p) \ (D p) ⊆ (W p).filter fun x =>
            ∃ i : Fin 3, ∃ w' ∈ T', w' ≠ x ∧ w' i = x i ∧ w' ∈ W p := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxW, hxD⟩
          refine Finset.mem_filter.mpr ⟨hxW, ?_⟩
          by_contra hno
          apply hxD
          refine Finset.mem_filter.mpr ⟨hxW, fun w' hw'W hwne i hi => ?_⟩
          apply hno
          exact ⟨i, w', (Finset.mem_filter.mp hw'W).1, hwne, hi, hw'W⟩
        calc (W p).card - (D p).card
            = ((W p) \ (D p)).card :=
              (Finset.card_sdiff_of_subset (Finset.filter_subset _ _)).symm
          _ ≤ ((W p).filter fun x =>
                ∃ i : Fin 3, ∃ w' ∈ T', w' ≠ x ∧ w' i = x i ∧ w' ∈ W p).card :=
              Finset.card_le_card hsub
          _ = ∑ x ∈ W p,
                if (∃ i : Fin 3, ∃ w' ∈ T', w' ≠ x ∧ w' i = x i ∧ w' ∈ W p) then 1 else 0 := by
              simp only [Finset.card_filter]
          _ ≤ ∑ x ∈ T',
                if (x ∈ W p ∧ ∃ i : Fin 3, ∃ w' ∈ T', w' ≠ x ∧ w' i = x i ∧ w' ∈ W p)
                  then 1 else 0 := by
              have hle1 : (∑ x ∈ W p, if (∃ i : Fin 3, ∃ w' ∈ T',
                    w' ≠ x ∧ w' i = x i ∧ w' ∈ W p) then 1 else 0) =
                  ∑ x ∈ W p, if (x ∈ W p ∧ ∃ i : Fin 3, ∃ w' ∈ T',
                    w' ≠ x ∧ w' i = x i ∧ w' ∈ W p) then 1 else 0 :=
                Finset.sum_congr rfl fun x hxW => by simp only [hxW, true_and]
              rw [hle1]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hxW => (Finset.mem_filter.mp hxW).1) (fun _ _ _ => Nat.zero_le _)
          _ ≤ ∑ x ∈ T', ∑ i : Fin 3, ∑ w' ∈ T',
                if (w' ≠ x ∧ w' i = x i ∧ x ∈ W p ∧ w' ∈ W p) then 1 else 0 := by
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1
              · obtain ⟨hxW, i, w', hw'T, hne, hi, hw'W⟩ := h1
                refine (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ i)).trans' ?_
                refine (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw'T).trans' ?_
                simp [hne, hi, hxW, hw'W]
              · simp
          _ = ∑ i : Fin 3, ∑ x ∈ T', ∑ w' ∈ T',
                if (w' ≠ x ∧ w' i = x i ∧ x ∈ W p ∧ w' ∈ W p) then 1 else 0 := by
              rw [Finset.sum_comm]
      have hpair_le : ∀ (i : Fin 3), ∀ x ∈ T', ∀ w' ∈ T', w' ≠ x → w' i = x i →
          (∑ p : Param, if (x ∈ W p ∧ w' ∈ W p) then 1 else 0) ≤ B.card * M ^ m := by
        intro i x hxT w' hw'T hne hi
        let j : Fin 3 := if i = 0 then 1 else 0
        have hj01 : j = 0 ∨ j = 1 := by fin_cases i <;> simp [j]
        have hjne : w' j ≠ x j := by
          intro hj
          apply hne
          ext k t
          have hxΦ := (Finset.mem_filter.mp hxT).2.1 t
          have hwΦ := (Finset.mem_filter.mp hw'T).2.1 t
          have hu_x := hu0 (fun r => x r t) hxΦ
          have hu_w := hu0 (fun r => w' r t) hwΦ
          fin_cases i <;> fin_cases k
          · exact congrFun hi t
          · exact congrFun hj t
          · have h2 : u 2 (w' 2 t) = u 2 (x 2 t) := by
              have hi' : w' 0 t = x 0 t := congrFun hi t
              have hj' : w' 1 t = x 1 t := by simpa [j] using congrFun hj t
              rw [Fin.sum_univ_three] at hu_x hu_w
              rw [hi', hj'] at hu_w
              linarith
            exact huinj 2 h2
          · exact congrFun hj t
          · exact congrFun hi t
          · have h2 : u 2 (w' 2 t) = u 2 (x 2 t) := by
              have hi' : w' 1 t = x 1 t := congrFun hi t
              have hj' : w' 0 t = x 0 t := by simpa [j] using congrFun hj t
              rw [Fin.sum_univ_three] at hu_x hu_w
              rw [hi', hj'] at hu_w
              linarith
            exact huinj 2 h2
          · exact congrFun hj t
          · have h1 : u 1 (w' 1 t) = u 1 (x 1 t) := by
              have hi' : w' 2 t = x 2 t := congrFun hi t
              have hj' : w' 0 t = x 0 t := by simpa [j] using congrFun hj t
              rw [Fin.sum_univ_three] at hu_x hu_w
              rw [hi', hj'] at hu_w
              linarith
            exact huinj 1 h1
          · exact congrFun hi t
        have hex_t : ∃ t₀ : Fin n, w' j t₀ ≠ x j t₀ := by
          by_contra hall
          push Not at hall
          exact hjne (funext hall)
        obtain ⟨t₀, ht₀⟩ := hex_t
        let dZ : ℤ := u j (x j t₀) - u j (w' j t₀)
        have hdZ0 : dZ ≠ 0 := sub_ne_zero.mpr fun h => ht₀ (huinj j h).symm
        have hdZ_lt : dZ.natAbs < M := (hu_diff_lt j _ _).trans hM_bu
        have hd0 : (dZ : ZMod M) ≠ 0 := by
          intro h0
          have hdvd : (M : ℤ) ∣ dZ := (ZMod.intCast_zmod_eq_zero_iff_dvd dZ M).mp h0
          have hle : M ≤ dZ.natAbs :=
            Int.ofNat_le.mp (Int.le_of_dvd (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hdZ0))
              (Int.dvd_natAbs.mpr hdvd))
          omega
        have hdz_inv : (dZ : ZMod M) * (dZ : ZMod M)⁻¹ = 1 := by
          have hval_lt : (dZ : ZMod M).val < M := ZMod.val_lt _
          have hval_ne : (dZ : ZMod M).val ≠ 0 := fun hv =>
            hd0 (by rw [← ZMod.natCast_zmod_val (dZ : ZMod M), hv, Nat.cast_zero])
          have hgcd : Nat.gcd (dZ : ZMod M).val M = 1 := by
            rw [Nat.gcd_comm]
            exact hMp.coprime_iff_not_dvd.mpr fun hdvd => by
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hdvd
              omega
          simpa [hgcd] using ZMod.mul_inv_eq_gcd (dZ : ZMod M)
        let goodP := Finset.univ.filter fun p : Param => x ∈ W p ∧ w' ∈ W p
        have hinj : Set.InjOn (fun p : Param =>
              ((ZMod.val (f p 0 (x 0))), (fun k : Fin m => p.1 (t₀.succAbove k))))
            (goodP : Set Param) := by
          intro p₁ hp₁ p₂ hp₂ hp_eq
          have hp₁' := Finset.mem_filter.mp hp₁ |>.2
          have hp₂' := Finset.mem_filter.mp hp₂ |>.2
          have hval0 : f p₁ 0 (x 0) = f p₂ 0 (x 0) := by
            have := (Prod.ext_iff.1 hp_eq).1
            exact ZMod.val_injective M this
          have hrest : ∀ k : Fin m, p₁.1 (t₀.succAbove k) = p₂.1 (t₀.succAbove k) :=
            fun k => congrFun (Prod.ext_iff.1 hp_eq).2 k
          have hfp_diff : ∀ p : Param, x ∈ W p ∧ w' ∈ W p →
              ∑ t : Fin n, p.1 t * ((u j (x j t) - u j (w' j t) : ℤ) : ZMod M) = 0 := by
            intro p ⟨hxWp, hwWp⟩
            obtain ⟨b, -, hb0, hb1, hb2⟩ := (Finset.mem_filter.mp hxWp).2
            obtain ⟨b', -, hb'0, hb'1, hb'2⟩ := (Finset.mem_filter.mp hwWp).2
            have hbi : (b : ZMod M) = (b' : ZMod M) := by
              fin_cases i
              · have h0 : w' 0 = x 0 := hi; rw [← hb0, ← hb'0, h0]
              · have h1 : w' 1 = x 1 := hi; rw [← hb1, ← hb'1, h1]
              · have h2 : w' 2 = x 2 := hi; rw [← hb2, ← hb'2, h2]
            have hfj0 : j = 0 → f p 0 (x 0) = f p 0 (w' 0) := fun hj0 => by
              have hbi' : (b : ZMod M) = (b' : ZMod M) := hbi
              rw [hb0, hb'0, hbi']
            have hfj1 : j = 1 → f p 1 (x 1) = f p 1 (w' 1) := fun hj1 => by
              have hbi' : (b : ZMod M) = (b' : ZMod M) := hbi
              rw [hb1, hb'1, hbi']
            rcases hj01 with hj0 | hj1
            · rw [hj0]
              have hfj := hfj0 hj0
              simp only [f] at hfj
              have hsub : ∑ t : Fin n, p.1 t * (u 0 (x 0 t) : ZMod M) -
                  ∑ t : Fin n, p.1 t * (u 0 (w' 0 t) : ZMod M) = 0 := by
                linear_combination hfj
              simpa [Finset.sum_sub_distrib, mul_sub] using hsub
            · rw [hj1]
              have hfj := hfj1 hj1
              simp only [f] at hfj
              have hmul : (2 : ZMod M)⁻¹ * (∑ t : Fin n, p.1 t * (u 1 (x 1 t) : ZMod M) -
                  ∑ t : Fin n, p.1 t * (u 1 (w' 1 t) : ZMod M)) = 0 := by
                linear_combination -hfj
              have hsub : ∑ t : Fin n, p.1 t * (u 1 (x 1 t) : ZMod M) -
                  ∑ t : Fin n, p.1 t * (u 1 (w' 1 t) : ZMod M) = 0 := by
                calc ∑ t : Fin n, p.1 t * (u 1 (x 1 t) : ZMod M) -
                      ∑ t : Fin n, p.1 t * (u 1 (w' 1 t) : ZMod M)
                    = (2 : ZMod M) * ((2 : ZMod M)⁻¹ *
                        (∑ t : Fin n, p.1 t * (u 1 (x 1 t) : ZMod M) -
                          ∑ t : Fin n, p.1 t * (u 1 (w' 1 t) : ZMod M))) := by
                      rw [← mul_assoc, h2inv, one_mul]
                  _ = 0 := by rw [hmul, mul_zero]
              simpa [Finset.sum_sub_distrib, mul_sub] using hsub
          have hsum1 := hfp_diff p₁ hp₁'
          have hsum2 := hfp_diff p₂ hp₂'
          have hsplit : ∀ p : Param,
              (∑ t : Fin (m + 1), p.1 t * ((u j (x j t) - u j (w' j t) : ℤ) : ZMod M)) =
              p.1 t₀ * (dZ : ZMod M) + ∑ k : Fin m,
                p.1 (t₀.succAbove k) *
                  ((u j (x j (t₀.succAbove k)) - u j (w' j (t₀.succAbove k)) : ℤ) : ZMod M) := by
            intro p
            simpa [dZ] using Fin.sum_univ_succAbove
              (fun t => p.1 t * ((u j (x j t) - u j (w' j t) : ℤ) : ZMod M)) t₀
          rw [hsplit p₁] at hsum1
          rw [hsplit p₂] at hsum2
          have htail : (∑ k : Fin m, p₁.1 (t₀.succAbove k) *
                ((u j (x j (t₀.succAbove k)) - u j (w' j (t₀.succAbove k)) : ℤ) : ZMod M)) =
              ∑ k : Fin m, p₂.1 (t₀.succAbove k) *
                ((u j (x j (t₀.succAbove k)) - u j (w' j (t₀.succAbove k)) : ℤ) : ZMod M) :=
            Finset.sum_congr rfl fun k _ => by rw [hrest k]
          have hpt0_eq : p₁.1 t₀ = p₂.1 t₀ := by
            have hmul : (p₁.1 t₀ - p₂.1 t₀) * (dZ : ZMod M) = 0 := by
              linear_combination hsum1 - hsum2 - htail
            have hsub : p₁.1 t₀ - p₂.1 t₀ = 0 := by
              calc p₁.1 t₀ - p₂.1 t₀
                  = ((p₁.1 t₀ - p₂.1 t₀) * (dZ : ZMod M)) * (dZ : ZMod M)⁻¹ := by
                    rw [mul_assoc, hdz_inv, mul_one]
                _ = 0 := by rw [hmul, zero_mul]
            exact sub_eq_zero.mp hsub
          have hp_vec : p₁.1 = p₂.1 := by
            ext t
            rcases eq_or_ne t t₀ with rfl | hne_t
            · exact hpt0_eq
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne_t
              exact hrest k
          have hf1_eq : f p₁ 1 (x 1) = f p₂ 1 (x 1) := by
            obtain ⟨b₁, _, hb₁0, hb₁1, _⟩ := (Finset.mem_filter.mp hp₁'.1).2
            obtain ⟨b₂, _, hb₂0, hb₂1, _⟩ := (Finset.mem_filter.mp hp₂'.1).2
            have hb_z : (b₁ : ZMod M) = (b₂ : ZMod M) := by rw [← hb₁0, ← hb₂0, hval0]
            rw [hb₁1, hb₂1, hb_z]
          have hs0 : p₁.2.1 = p₂.2.1 := by
            have h0' := hval0
            simp only [f, hp_vec] at h0'
            linear_combination h0'
          have hs1 : p₁.2.2 = p₂.2.2 := by
            have h1' := hf1_eq
            simp only [f, hp_vec] at h1'
            linear_combination h1'
          exact Prod.ext hp_vec (Prod.ext hs0 hs1)
        have himg_sub : goodP.image (fun p : Param =>
              ((ZMod.val (f p 0 (x 0))), (fun k : Fin m => p.1 (t₀.succAbove k)))) ⊆
            B ×ˢ (Finset.univ : Finset (Fin m → ZMod M)) := by
          rintro _ hp
          rw [Finset.mem_image] at hp
          obtain ⟨p, hp, rfl⟩ := hp
          have hpW := (Finset.mem_filter.mp hp).2.1
          obtain ⟨b, hbB, hb0, -, -⟩ := (Finset.mem_filter.mp hpW).2
          have hblt : b < M := lt_of_lt_of_le (Finset.mem_range.mp (hBsub hbB)) (by omega)
          refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          simpa [hb0, ZMod.val_natCast_of_lt hblt] using hbB
        calc (∑ p : Param, if x ∈ W p ∧ w' ∈ W p then 1 else 0)
            = goodP.card := by
                dsimp only [goodP]
                rw [Finset.card_filter]
          _ = (goodP.image (fun p : Param =>
                ((ZMod.val (f p 0 (x 0))), (fun k : Fin m => p.1 (t₀.succAbove k))))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (B ×ˢ (Finset.univ : Finset (Fin m → ZMod M))).card := Finset.card_le_card himg_sub
          _ = B.card * M ^ m := by
              simp [Finset.card_product, Fintype.card_fin, ZMod.card]
      calc ∑ p : Param, ((W p).card - (D p).card)
          ≤ ∑ p : Param, ∑ i : Fin 3, ∑ x ∈ T', ∑ w' ∈ T',
              if (w' ≠ x ∧ w' i = x i ∧ x ∈ W p ∧ w' ∈ W p) then 1 else 0 :=
            Finset.sum_le_sum fun p _ => hper_p p
        _ = ∑ i : Fin 3, ∑ x ∈ T', ∑ w' ∈ T',
              ∑ p : Param, if (w' ≠ x ∧ w' i = x i ∧ x ∈ W p ∧ w' ∈ W p) then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ ≤ ∑ i : Fin 3, ∑ x ∈ T', ∑ w' ∈ T',
              if (w' ≠ x ∧ w' i = x i) then B.card * M ^ m else 0 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hxT =>
              Finset.sum_le_sum fun w' hw'T => ?_
            by_cases hxw : w' ≠ x ∧ w' i = x i
            · rw [ite_eq_left_iff.mpr fun hm => absurd hxw hm]
              refine le_trans ?_ (hpair_le i x hxT w' hw'T hxw.1 hxw.2)
              refine Finset.sum_le_sum fun p _ => ?_
              simp [hxw]
            · rw [ite_eq_right_iff.mpr fun hm => absurd hm hxw]
              refine le_of_eq (Finset.sum_eq_zero fun p _ => ?_)
              exact ite_eq_right_iff.mpr fun hm => absurd ⟨hm.1, hm.2.1⟩ hxw
        _ ≤ ∑ i : Fin 3, deg i * T'.card * (B.card * M ^ m) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hsum_deg : (∑ x ∈ T', ∑ w' ∈ T',
                  if (w' ≠ x ∧ w' i = x i) then B.card * M ^ m else 0) ≤
                ∑ x ∈ T', ∑ w' ∈ T', if w' i = x i then B.card * M ^ m else 0 := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w' _ => ?_
              by_cases hwi : w' i = x i <;> by_cases hne' : w' ≠ x <;> simp [hwi, hne']
            refine hsum_deg.trans_eq ?_
            have hinner : ∀ x ∈ T', (∑ w' ∈ T', if w' i = x i then B.card * M ^ m else 0) =
                deg i * (B.card * M ^ m) := by
              intro x hxT
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              congr 1
              exact hfib_const i ((Finset.mem_filter.mp hxT).2.2 i) (hy0_ex i).choose_spec
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
            ring
        _ ≤ ∑ _i : Fin 3, degMax * T'.card * (B.card * M ^ m) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : deg i ≤ degMax := by
              fin_cases i
              · exact le_max_left _ _
              · exact le_trans (le_max_left _ _) (le_max_right _ _)
              · exact le_trans (le_max_right _ _) (le_max_right _ _)
            gcongr
        _ = 3 * degMax * T'.card * B.card * M ^ m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
    have hD_sum_ge : 5 * (T'.card * B.card * M ^ n) ≤ 8 * ∑ p : Param, (D p).card := by
      have hsub_le : ∀ p : Param, (W p).card ≤ (D p).card + ((W p).card - (D p).card) :=
        fun p => by
          have := Finset.card_le_card
            (Finset.filter_subset (fun x => ∀ w' ∈ W p, w' ≠ x → ∀ i : Fin 3, w' i ≠ x i) (W p))
          omega
      have hsum_le : ∑ p : Param, (W p).card ≤
          (∑ p : Param, (D p).card) + ∑ p : Param, ((W p).card - (D p).card) := by
        simpa only [← Finset.sum_add_distrib] using Finset.sum_le_sum fun p _ => hsub_le p
      have h1 : T'.card * B.card * M ^ n ≤
          (∑ p : Param, (D p).card) + 3 * degMax * T'.card * B.card * M ^ m :=
        hsum_W ▸ (hsum_le.trans (Nat.add_le_add_left hsum_bad _))
      have hM8 : 8 * degMax ≤ M := Nat.le_of_lt hM_deg
      have hM_mul : T'.card * B.card * M ^ n = M * (T'.card * B.card * M ^ m) := by
        simp only [n, pow_succ']; ring
      have h3M : 8 * (3 * degMax * T'.card * B.card * M ^ m) ≤
          3 * (T'.card * B.card * M ^ n) := by
        calc 8 * (3 * degMax * T'.card * B.card * M ^ m)
            = 3 * (8 * degMax) * (T'.card * B.card * M ^ m) := by ring
          _ ≤ 3 * M * (T'.card * B.card * M ^ m) := by gcongr
          _ = 3 * (T'.card * B.card * M ^ n) := by rw [hM_mul]; ring
      have h8 : 8 * (T'.card * B.card * M ^ n) ≤
          8 * (∑ p : Param, (D p).card) + 3 * (T'.card * B.card * M ^ n) := by
        calc 8 * (T'.card * B.card * M ^ n)
            ≤ 8 * ((∑ p : Param, (D p).card) + 3 * degMax * T'.card * B.card * M ^ m) :=
              Nat.mul_le_mul_left 8 h1
          _ = 8 * (∑ p : Param, (D p).card) + 8 * (3 * degMax * T'.card * B.card * M ^ m) := by
              ring
          _ ≤ 8 * (∑ p : Param, (D p).card) + 3 * (T'.card * B.card * M ^ n) :=
              Nat.add_le_add_left h3M _
      omega
    have hex_p : ∃ p : Param,
        (5 : ℝ) * T'.card * B.card / (8 * (M : ℝ) ^ 2) ≤ ((D p).card : ℝ) := by
      set TcardR : ℝ := (T'.card : ℝ)
      set BcardR : ℝ := (B.card : ℝ)
      have hR : (5 : ℝ) * TcardR * BcardR * (M : ℝ) ^ n ≤
          8 * ∑ p : Param, ((D p).card : ℝ) := by
        dsimp only [TcardR, BcardR]
        have hR0 : ((5 * (T'.card * B.card * M ^ n) : ℕ) : ℝ) ≤
            ((8 * ∑ p : Param, (D p).card : ℕ) : ℝ) := Nat.cast_le.mpr hD_sum_ge
        push_cast at hR0
        linarith only [hR0]
      by_contra hlt_all
      push Not at hlt_all
      have hneParam : (Finset.univ : Finset Param).Nonempty := ⟨(0, 0, 0), Finset.mem_univ _⟩
      have hlt_sum : ∑ p : Param, ((D p).card : ℝ) <
          ∑ _p : Param, (5 : ℝ) * TcardR * BcardR / (8 * (M : ℝ) ^ 2) :=
        Finset.sum_lt_sum_of_nonempty hneParam fun p _ => hlt_all p
      have hcardP : (Fintype.card Param : ℝ) = (M : ℝ) ^ n * (M : ℝ) ^ 2 := by
        dsimp only [Param]
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        push_cast
        ring
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hRHS_eq : 8 * (∑ _p : Param, (5 : ℝ) * TcardR * BcardR / (8 * (M : ℝ) ^ 2)) =
          (5 : ℝ) * TcardR * BcardR * (M : ℝ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardP]
        field_simp [hM0]
      linarith
    obtain ⟨p, hpD⟩ := hex_p
    have hT_div_M : ∃ i₀ : Fin 3,
        ((histFinset n (cmarg i₀)).card : ℝ) / max (16 : ℝ) (4 * Bu + 6) ≤
          (T'.card : ℝ) / M := by
      set TcardR : ℝ := (T'.card : ℝ)
      have hTcard_nn : 0 ≤ TcardR := Nat.cast_nonneg _
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      by_cases hM16 : M ≤ 16 * degMax
      · obtain ⟨i₀, hi₀⟩ := hdegMax_att
        refine ⟨i₀, ?_⟩
        set histR : ℝ := ((histFinset n (cmarg i₀)).card : ℝ)
        have hhist_nn : 0 ≤ histR := Nat.cast_nonneg _
        have hTeq : TcardR = (degMax : ℝ) * histR := by
          dsimp only [TcardR, histR]
          exact_mod_cast (hT_eq_deg i₀).trans (by rw [hi₀])
        have h16 : (M : ℝ) ≤ 16 * (degMax : ℝ) := by exact_mod_cast hM16
        have hmax16 : (16 : ℝ) ≤ max (16 : ℝ) (4 * Bu + 6) := le_max_left _ _
        have hdgpos : (0 : ℝ) < degMax := Nat.cast_pos.2 hdegMax_pos
        have hstep1 : histR / max (16 : ℝ) (4 * Bu + 6) ≤ histR / 16 :=
          div_le_div_of_nonneg_left hhist_nn (by positivity) hmax16
        have hstep2 : histR / 16 = ((degMax : ℝ) * histR) / (16 * degMax) := by
          field_simp [hdgpos.ne']
        have hstep3 : TcardR / (16 * degMax) ≤ TcardR / M :=
          div_le_div_of_nonneg_left hTcard_nn hMpos h16
        rw [← hTeq] at hstep2
        exact hstep1.trans (hstep2.trans_le hstep3)
      · have hM_small : M ≤ 4 * Bu + 6 := by
          have hL_le : L ≤ max (8 * degMax) (max (2 * Bu) 3) := le_rfl
          omega
        refine ⟨0, ?_⟩
        have hle_T : ((histFinset n (cmarg 0)).card : ℝ) ≤ TcardR := by
          dsimp only [TcardR]
          exact_mod_cast hT_ge_marg 0
        have hM_smallR : (M : ℝ) ≤ 4 * Bu + 6 := by exact_mod_cast hM_small
        have hM_max : (M : ℝ) ≤ max (16 : ℝ) (4 * Bu + 6) :=
          hM_smallR.trans (le_max_right _ _)
        have hmax_pos : (0 : ℝ) < max (16 : ℝ) (4 * Bu + 6) := by positivity
        have hstep1 : ((histFinset n (cmarg 0)).card : ℝ) / max (16 : ℝ) (4 * Bu + 6) ≤
            TcardR / max (16 : ℝ) (4 * Bu + 6) :=
          div_le_div_of_nonneg_right hle_T hmax_pos.le
        have hstep2 : TcardR / max (16 : ℝ) (4 * Bu + 6) ≤ TcardR / M :=
          div_le_div_of_nonneg_left hTcard_nn hMpos hM_max
        exact hstep1.trans hstep2
    obtain ⟨i₀, hi₀_T⟩ := hT_div_M
    have hhist_ent : ((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) ≤
        (histFinset n (cmarg i₀)).card := by
      have hbase := histFinset_card_ge_rpow_entropy n (Nat.succ_pos m) (cmarg i₀) (hcmarg_sum i₀)
      rw [← hq_marg_eq i₀] at hbase
      have hEnti : H' ≤ entropy (q.map (· i₀)) := hEnt i₀
      have hCi : Fintype.card (I i₀) ≤ Ccard := by
        fin_cases i₀
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hn1 : (1 : ℝ) ≤ (m + 2 : ℝ) := by linarith
      have hpow1 : (2 : ℝ) ^ ((m + 1 : ℝ) * H') ≤
          (2 : ℝ) ^ ((n : ℝ) * entropy (q.map (· i₀))) := by
        have hcast : (n : ℝ) = m + 1 := by simp [n, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        gcongr
        norm_num
      have hpow2 : (n + 1 : ℝ) ^ Fintype.card (I i₀) ≤ (m + 2 : ℝ) ^ Ccard := by
        have hcast : (n + 1 : ℝ) = m + 2 := by simp [n, Nat.cast_add, Nat.cast_one]; ring
        rw [hcast]
        exact pow_le_pow_right₀ hn1 hCi
      calc ((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard))
          ≤ ((2 : ℝ) ^ ((n : ℝ) * entropy (q.map (· i₀))) / ((n + 1 : ℝ) ^ Fintype.card (I i₀))) :=
            div_le_div₀ (by positivity) hpow1 (by positivity) hpow2
        _ ≤ (histFinset n (cmarg i₀)).card := hbase
    have hB_div_M : (1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (Mup m))) ≤
        (B.card : ℝ) / M := by
      have hbeh : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ B.card := by
        rw [hBcard]
        exact Behrend.roth_lower_bound
      have hN_ge : (M : ℝ) / 2 ≤ N := by
        have hnat : M ≤ 2 * N := by dsimp [N]; omega
        have : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hnat
        linarith
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by dsimp [N]; omega : 1 ≤ N)
      have hNMup : (N : ℝ) ≤ Mup m := by
        have hnat : N ≤ Mup m := le_trans (by dsimp [N]; omega : N ≤ M) hM_le_Mup
        exact_mod_cast hnat
      have hlog_le : Real.log N ≤ Real.log (Mup m) := Real.log_le_log (by positivity) hNMup
      have hsqrt_le : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (Mup m)) :=
        Real.sqrt_le_sqrt hlog_le
      have hexp_le : Real.exp (-4 * Real.sqrt (Real.log (Mup m))) ≤
          Real.exp (-4 * Real.sqrt (Real.log N)) :=
        Real.exp_le_exp.mpr (by linarith [hsqrt_le])
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      calc (1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (Mup m)))
          = ((M : ℝ) / 2) * Real.exp (-4 * Real.sqrt (Real.log (Mup m))) / M := by
            field_simp [hMpos.ne']
        _ ≤ ((N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N))) / M := by
            gcongr
        _ ≤ (B.card : ℝ) / M := by gcongr
    refine ⟨D p, hD_ind p, ?_⟩
    have hT_comb : ((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) /
          max (16 : ℝ) (4 * Bu + 6) ≤ (T'.card : ℝ) / M :=
      (div_le_div_of_nonneg_right hhist_ent (by positivity)).trans hi₀_T
    have hmain : ((5 / 8 : ℝ) * ((T'.card : ℝ) / M) * ((B.card : ℝ) / M)) ≤ ((D p).card : ℝ) := by
      have heq : (5 / 8 : ℝ) * ((T'.card : ℝ) / M) * ((B.card : ℝ) / M) =
          (5 : ℝ) * T'.card * B.card / (8 * (M : ℝ) ^ 2) := by ring
      rw [heq]
      exact hpD
    calc ((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) *
          Real.exp (-4 * Real.sqrt (Real.log (Mup m))) /
          (max (16 : ℝ) (4 * Bu + 6)) * (5 / 16)
        = (5 / 8 : ℝ) *
            (((2 : ℝ) ^ ((m + 1 : ℝ) * H') / ((m + 2 : ℝ) ^ Ccard)) /
              max (16 : ℝ) (4 * Bu + 6)) *
            ((1 / 2 : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (Mup m)))) := by ring
      _ ≤ (5 / 8 : ℝ) * ((T'.card : ℝ) / M) * ((B.card : ℝ) / M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT_comb (by norm_num)) hB_div_M (by positivity)
            (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ ≤ ((D p).card : ℝ) := hmain

private lemma strassen_lower_fixed_pmf {I : Fin 3 → Type*} [∀ i, Finite (I i)]
    {Φ : Set (∀ i : Fin 3, I i)} (htight : IsTight Φ)
    (P : PMF (∀ i : Fin 3, I i)) (hPsupp : P.support ⊆ Φ) :
    min (min ((2 : ℝ) ^ entropy (P.map (· 0)))
             ((2 : ℝ) ^ entropy (P.map (· 1))))
        ((2 : ℝ) ^ entropy (P.map (· 2))) ≤
      asympInducedMatchingNum Φ := by
  classical
  let _ : ∀ i : Fin 3, Fintype (I i) := fun i => Fintype.ofFinite (I i)
  have h0_le : ∀ i : Fin 3, 0 ≤ entropy (P.map (· i)) := fun i => entropy_nonneg _
  by_cases hzero : ∃ i : Fin 3, entropy (P.map (· i)) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hmin_le1 : min (min ((2 : ℝ) ^ entropy (P.map (· 0)))
                             ((2 : ℝ) ^ entropy (P.map (· 1))))
                        ((2 : ℝ) ^ entropy (P.map (· 2))) ≤ 1 := by
      fin_cases i₀ <;> dsimp at hi₀
      · refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
        rw [hi₀, Real.rpow_zero]
      · refine le_trans (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
        rw [hi₀, Real.rpow_zero]
      · refine le_trans (min_le_right _ _) ?_
        rw [hi₀, Real.rpow_zero]
    refine hmin_le1.trans ?_
    have hΦne : Φ.Nonempty := ⟨P.support_nonempty.some, hPsupp P.support_nonempty.some_mem⟩
    have h1 : (1 : ℝ) ≤ inducedMatchingNum (suppPow Φ 1) := by
      exact_mod_cast one_le_inducedMatchingNum_of_nonempty (by omega)
        (by obtain ⟨a, ha⟩ := hΦne; exact ⟨fun _ _ => a _, fun _ => ha⟩)
    have h2 := rpow_inducedMatchingNum_suppPow_le_asymp (k := 3) (by norm_num) Φ (n := 1)
      (by norm_num)
    rw [Nat.cast_one, inv_one, Real.rpow_one] at h2
    exact h1.trans h2
  push Not at hzero
  have hent_pos : ∀ i : Fin 3, 0 < entropy (P.map (· i)) := fun i =>
    lt_of_le_of_ne (h0_le i) (Ne.symm (hzero i))
  set Hstar : ℝ := min (min (entropy (P.map (· 0))) (entropy (P.map (· 1))))
      (entropy (P.map (· 2))) with hHstar_def
  have hHstar_pos : 0 < Hstar := lt_min (lt_min (hent_pos 0) (hent_pos 1)) (hent_pos 2)
  suffices hgoal : ∀ ε : ℝ, 0 < ε → ε < Hstar →
      (2 : ℝ) ^ (Hstar - ε) ≤ asympInducedMatchingNum Φ by
    have hmin_eq : min (min ((2 : ℝ) ^ entropy (P.map (· 0)))
                            ((2 : ℝ) ^ entropy (P.map (· 1))))
                       ((2 : ℝ) ^ entropy (P.map (· 2))) = (2 : ℝ) ^ Hstar := by
      have hm01 : min ((2 : ℝ) ^ entropy (P.map (· 0))) ((2 : ℝ) ^ entropy (P.map (· 1))) =
          (2 : ℝ) ^ min (entropy (P.map (· 0))) (entropy (P.map (· 1))) := by
        rcases le_total (entropy (P.map (· 0))) (entropy (P.map (· 1))) with h | h
        · rw [min_eq_left h, min_eq_left]; gcongr; norm_num
        · rw [min_eq_right h, min_eq_right]; gcongr; norm_num
      rw [hm01, hHstar_def]
      rcases le_total (min (entropy (P.map (· 0))) (entropy (P.map (· 1))))
          (entropy (P.map (· 2))) with h | h
      · rw [min_eq_left (by gcongr; norm_num), min_eq_left h]
      · rw [min_eq_right (by gcongr; norm_num), min_eq_right h]
    rw [hmin_eq]
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) Hstar :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by norm_num))
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.mp hcont δ hδ
    set ε := min (η / 2) (Hstar / 2)
    have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
    have hεlt : ε < Hstar := (min_le_right _ _).trans_lt (by linarith)
    have hdist : dist ((2 : ℝ) ^ (Hstar - ε)) ((2 : ℝ) ^ Hstar) < δ := by
      refine hη ?_
      rw [Real.dist_eq]
      have : Hstar - ε - Hstar = -ε := by ring
      rw [this, abs_neg, abs_of_pos hεpos]
      exact (min_le_left _ _).trans_lt (by linarith)
    rw [Real.dist_eq, abs_lt] at hdist
    have hle := hgoal ε hεpos hεlt
    linarith
  intro ε hεpos hεlt
  obtain ⟨u, huinj, hu0⟩ := htight
  let Bu : ℕ := 1 + Finset.univ.sup (fun i : Fin 3 =>
    Finset.univ.sup fun a : I i => (u i a).natAbs)
  have hu_diff_lt : ∀ (i : Fin 3) (a b : I i), (u i a - u i b).natAbs < 2 * Bu := by
    intro i a b
    have ha : (u i a).natAbs < Bu := by
      have hsup := Finset.le_sup (f := fun a : I i => (u i a).natAbs) (Finset.mem_univ a)
      have hsup2 := Finset.le_sup (f := fun i : Fin 3 =>
        Finset.univ.sup fun a : I i => (u i a).natAbs) (Finset.mem_univ i)
      omega
    have hb : (u i b).natAbs < Bu := by
      have hsup := Finset.le_sup (f := fun a : I i => (u i a).natAbs) (Finset.mem_univ b)
      have hsup2 := Finset.le_sup (f := fun i : Fin 3 =>
        Finset.univ.sup fun a : I i => (u i a).natAbs) (Finset.mem_univ i)
      omega
    have htri : (u i a - u i b).natAbs ≤ (u i a).natAbs + (u i b).natAbs := by
      have := Int.natAbs_sub_le (u i a) (u i b)
      simpa using this
    omega
  obtain ⟨a₀, ha₀⟩ := P.support_nonempty
  have hmarg_tend := fun i : Fin 3 => tendsto_empirical_marginal_entropy P a₀ i
  have hev_ent : ∀ᶠ n in atTop, ∀ i : Fin 3,
      Hstar - ε / 2 ≤ entropy ((empiricalPMF (n + 1) (Nat.succ_pos n)
        (roundCounts P a₀ (n + 1)) (sum_roundCounts P a₀ (n + 1))).map (· i)) := by
    have h0 : ∀ i : Fin 3, ∀ᶠ n in atTop,
        Hstar - ε / 2 ≤ entropy ((empiricalPMF (n + 1) (Nat.succ_pos n)
          (roundCounts P a₀ (n + 1)) (sum_roundCounts P a₀ (n + 1))).map (· i)) := by
      intro i
      have hlt : Hstar - ε / 2 < entropy (P.map (· i)) := by
        have hle : Hstar ≤ entropy (P.map (· i)) := by
          fin_cases i
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact min_le_right _ _
        linarith
      exact (hmarg_tend i).eventually (Ioi_mem_nhds hlt) |>.mono fun n hn => le_of_lt hn
    exact ((h0 0).and ((h0 1).and (h0 2))).mono fun n ⟨h0', h1', h2'⟩ i => by
      fin_cases i <;> assumption
  let Ccard : ℕ := max (Fintype.card (I 0)) (max (Fintype.card (I 1)) (Fintype.card (I 2)))
  let Acard : ℕ := max 1 (Fintype.card (∀ i : Fin 3, I i))
  have hL_tend := strassen_asymp_root_tendsto Acard Ccard Bu (le_max_left 1 _) (Hstar - ε / 2)
  have hlt_pow : (2 : ℝ) ^ (Hstar - ε) < (2 : ℝ) ^ (Hstar - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hev_lb : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (Hstar - ε) ≤
      (((2 : ℝ) ^ ((m + 1 : ℝ) * (Hstar - ε / 2)) / ((m + 2 : ℝ) ^ Ccard)) *
        Real.exp (-4 * Real.sqrt (Real.log ((16 * Acard ^ (m + 1) + 4 * Bu + 6 : ℕ) : ℝ))) *
        ((5 / 16 : ℝ) / max (16 : ℝ) (4 * Bu + 6))) ^ ((m + 1 : ℝ)⁻¹) :=
    (hL_tend.eventually (Ioi_mem_nhds hlt_pow)).mono fun _ hm => le_of_lt hm
  obtain ⟨m, hm_ent, hm_lb⟩ := (hev_ent.and hev_lb).exists
  obtain ⟨D, hD, hDc⟩ := strassen_lower_step P hPsupp u huinj hu0 Bu hu_diff_lt a₀ ha₀
    (Hstar - ε / 2) m hm_ent
  have hD_pow : (2 : ℝ) ^ (Hstar - ε) ≤ (D.card : ℝ) ^ ((m + 1 : ℝ)⁻¹) := by
    refine hm_lb.trans ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc ((2 : ℝ) ^ ((m + 1 : ℝ) * (Hstar - ε / 2)) / ((m + 2 : ℝ) ^ Ccard)) *
          Real.exp (-4 * Real.sqrt (Real.log ((16 * Acard ^ (m + 1) + 4 * Bu + 6 : ℕ) : ℝ))) *
          ((5 / 16 : ℝ) / max (16 : ℝ) (4 * Bu + 6))
        = ((2 : ℝ) ^ ((m + 1 : ℝ) * (Hstar - ε / 2)) / ((m + 2 : ℝ) ^ Ccard)) *
          Real.exp (-4 * Real.sqrt (Real.log ((16 * Acard ^ (m + 1) + 4 * Bu + 6 : ℕ) : ℝ))) /
          max (16 : ℝ) (4 * Bu + 6) * (5 / 16) := by ring
      _ ≤ (D.card : ℝ) := hDc
  have hD_im : (D.card : ℝ) ^ ((m + 1 : ℝ)⁻¹) ≤
      (inducedMatchingNum (suppPow Φ (m + 1)) : ℝ) ^ ((m + 1 : ℝ)⁻¹) := by
    gcongr
    exact_mod_cast card_le_inducedMatchingNum (by omega) hD
  exact hD_pow.trans (hD_im.trans (by
    simpa [Nat.cast_add, Nat.cast_one] using
      rpow_inducedMatchingNum_suppPow_le_asymp (by omega) Φ (Nat.succ_pos m)))

/-- **Theorem 35 (Strassen)**: For every nonempty tight subset `Φ ⊆ ∏ i : Fin 3, I i` of finite
index sets, the asymptotic induced matching number equals the maximum over distributions `P`
supported on `Φ` of the minimum marginal exponential entropy:
`Q̃_IM(Φ) = sup_{P ∈ P(Φ)} min_{i ∈ Fin 3} 2^{H(P_i)}`. -/
public theorem strassen_asympInducedMatchingNum_tight {I : Fin 3 → Type*}
    [∀ i, Finite (I i)] {Φ : Set (∀ i : Fin 3, I i)}
    (hΦ : Φ.Nonempty) (htight : IsTight Φ) :
    asympInducedMatchingNum Φ =
      ⨆ (P : {P : PMF (∀ i : Fin 3, I i) // P.support ⊆ Φ}),
        min (min ((2 : ℝ) ^ entropy (P.1.map (· 0)))
                 ((2 : ℝ) ^ entropy (P.1.map (· 1))))
            ((2 : ℝ) ^ entropy (P.1.map (· 2))) := by
  classical
  let _ := Fintype.ofFinite (I 0)
  let _ := Fintype.ofFinite (I 1)
  let _ := Fintype.ofFinite (I 2)
  have : Nonempty {P : PMF (∀ i : Fin 3, I i) // P.support ⊆ Φ} :=
    ⟨⟨PMF.pure hΦ.some, by simp [hΦ.some_mem]⟩⟩
  refine le_antisymm (strassen_upper_bound hΦ) (ciSup_le ?_)
  rintro ⟨P, hPsupp⟩
  exact strassen_lower_fixed_pmf htight P hPsupp

end StrassenLower

section CornerTightAndMaximal

private lemma base_pair_inj {B a₁ b₁ a₂ b₂ : ℤ} (hB : 0 < B)
    (ha₁ : 0 ≤ a₁) (ha₁' : a₁ < B) (ha₂ : 0 ≤ a₂) (ha₂' : a₂ < B)
    (h : a₁ + B * b₁ = a₂ + B * b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by subst hb; linarith, hb⟩

/-- **Theorem 36**: For every finite abelian group `G`, the support `Φ_{H_{cor, G}}` of the corner
hypergraph `H_{cor, G}` is tight. -/
public theorem cornerHypergraph_support_isTight (G : Type*) [AddCommGroup G] [Finite G] :
    IsTight (cornerHypergraph G).support := by
  let _ := Fintype.ofFinite G
  let M : ℤ := Fintype.card G
  have hMpos : 0 < M := Int.natCast_pos.mpr Fintype.card_pos
  have hM1 : 1 ≤ M := by omega
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let u : Fin 3 → (G × G → ℤ) := fun i p =>
    match i with
    | 0 => -((e p.1 : ℤ) + M * (e p.2 : ℤ))
    | 1 => M * (e p.2 : ℤ) + M ^ 2 * (e (p.1 + p.2) : ℤ)
    | 2 => (e p.1 : ℤ) - M ^ 2 * (e (p.1 + p.2) : ℤ)
  have he0 : ∀ x : G, 0 ≤ (e x : ℤ) := fun x => Int.natCast_nonneg _
  have heM : ∀ x : G, (e x : ℤ) < M := fun x => Int.ofNat_lt.mpr (e x).2
  refine ⟨u, ?_, ?_⟩
  · intro i p q hpq
    fin_cases i
    · have hpq' : (e p.1 : ℤ) + M * (e p.2 : ℤ) = (e q.1 : ℤ) + M * (e q.2 : ℤ) := by
        dsimp [u] at hpq; linarith
      obtain ⟨h1, h2⟩ := base_pair_inj hMpos (he0 p.1) (heM p.1) (he0 q.1) (heM q.1) hpq'
      have hx : p.1 = q.1 := e.injective (Fin.ext (by omega))
      have hy : p.2 = q.2 := e.injective (Fin.ext (by omega))
      exact Prod.ext hx hy
    · have hpq' : M * ((e p.2 : ℤ) + M * (e (p.1 + p.2) : ℤ)) =
          M * ((e q.2 : ℤ) + M * (e (q.1 + q.2) : ℤ)) := by
        dsimp [u] at hpq; linear_combination hpq
      have hpq'' := mul_left_cancel₀ hMpos.ne' hpq'
      obtain ⟨h2, h12⟩ := base_pair_inj hMpos (he0 p.2) (heM p.2) (he0 q.2) (heM q.2) hpq''
      have hy : p.2 = q.2 := e.injective (Fin.ext (by omega))
      have hxy : p.1 + p.2 = q.1 + q.2 := e.injective (Fin.ext (by omega))
      have hx : p.1 = q.1 := add_right_cancel (by rwa [hy] at hxy)
      exact Prod.ext hx hy
    · have hM2_pos : 0 < M ^ 2 := by positivity
      have heM2 : ∀ x : G, (e x : ℤ) < M ^ 2 := fun x =>
        lt_of_lt_of_le (heM x) (by nlinarith)
      have hpq' : (e p.1 : ℤ) + M ^ 2 * (e (q.1 + q.2) : ℤ) =
          (e q.1 : ℤ) + M ^ 2 * (e (p.1 + p.2) : ℤ) := by
        dsimp [u] at hpq; linarith
      obtain ⟨h1, h12⟩ := base_pair_inj hM2_pos (he0 p.1) (heM2 p.1) (he0 q.1) (heM2 q.1) hpq'
      have hx : p.1 = q.1 := e.injective (Fin.ext (by omega))
      have hxy : q.1 + q.2 = p.1 + p.2 := e.injective (Fin.ext (by omega))
      have hy : p.2 = q.2 := (add_left_cancel (by rwa [hx] at hxy)).symm
      exact Prod.ext hx hy
  · intro a ha
    have htri : ∃ x y lam : G, a 0 = (x, y) ∧ a 1 = (x + lam, y) ∧ a 2 = (x, y + lam) := by
      rcases ha with ⟨x, y, lam, -, h0, h1, h2⟩ | ⟨⟨x, y⟩, hconst⟩
      · exact ⟨x, y, lam, h0, h1, h2⟩
      · exact ⟨x, y, 0, hconst 0, by simpa using hconst 1, by simpa using hconst 2⟩
    obtain ⟨x, y, lam, h0, h1, h2⟩ := htri
    rw [Fin.sum_univ_three, h0, h1, h2]
    have hcomm : (x + lam) + y = x + (y + lam) := by abel
    dsimp [u]
    rw [hcomm]
    ring

/-- **Corollary 37**: For every finite abelian group `G`, the asymptotic induced matching number of
`H_{cor, G}` equals `|G|^2`. -/
public theorem corollary37_corner_asympInducedMatchingNum (G : Type*) [AddCommGroup G]
    [Fintype G] :
    asympInducedMatchingNum (cornerHypergraph G).support = (Fintype.card G : ℝ) ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc asympInducedMatchingNum (cornerHypergraph G).support
        ≤ Fintype.card (G × G) := asympInducedMatchingNum_le_card _ 0
      _ = (Fintype.card G : ℝ) ^ 2 := by
          rw [Fintype.card_prod, Nat.cast_mul]; ring
  · have hΦne : (cornerHypergraph G).support.Nonempty :=
      ⟨fun _ => (0, 0), (cornerHypergraph G).const_mem_support (0, 0)⟩
    have htight := cornerHypergraph_support_isTight G
    rw [strassen_asympInducedMatchingNum_tight hΦne htight]
    have hbdd : BddAbove (Set.range fun
        (P : {P : PMF (Fin 3 → G × G) // P.support ⊆ (cornerHypergraph G).support}) =>
        min (min ((2 : ℝ) ^ entropy (P.1.map (· 0)))
                 ((2 : ℝ) ^ entropy (P.1.map (· 1))))
            ((2 : ℝ) ^ entropy (P.1.map (· 2)))) := by
      refine ⟨(Fintype.card (G × G) : ℝ), ?_⟩
      rintro _ ⟨P, rfl⟩
      refine le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ?_)
      calc (2 : ℝ) ^ entropy (P.1.map (· 0))
          ≤ (2 : ℝ) ^ Real.logb 2 (Fintype.card (G × G)) := by
            gcongr
            · norm_num
            · exact entropy_le_log_card _
        _ = Fintype.card (G × G) := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    let Pdiag : PMF (Fin 3 → G × G) := (uniformOfFintype (G × G)).map (fun v _ => v)
    have hPsupp : Pdiag.support ⊆ (cornerHypergraph G).support := by
      intro a ha
      obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      exact (cornerHypergraph G).const_mem_support v
    have hmarg_unif : ∀ i : Fin 3, Pdiag.map (· i) = uniformOfFintype (G × G) := by
      intro i
      dsimp [Pdiag]
      rw [PMF.map_comp]
      exact PMF.map_id _
    have hcard_sq : ((2 : ℝ) ^ entropy (uniformOfFintype (G × G))) = (Fintype.card G : ℝ) ^ 2 := by
      rw [entropy_uniform, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      rw [Fintype.card_prod, Nat.cast_mul, sq]
    refine le_trans ?_ (le_ciSup hbdd ⟨Pdiag, hPsupp⟩)
    rw [hmarg_unif 0, hmarg_unif 1, hmarg_unif 2, hcard_sq]
    simp

/-- **Theorem 8**: For every finite abelian group `G`:
1. The induced matching number of `H_{cor, G^n} ≃ H_{cor, G}^{⊠ n}` satisfies
   `Q_IM(H_{cor, G^n})^{1/n} → |G|^2` as `n → ∞`.
2. For every `ε > 0`, for all sufficiently large `n`, there exist lists
   `I₀, I₁, I₂ : Fin s → (Fin (n + 1) → G) × (Fin (n + 1) → G)` of size
   `s ≥ |G|^{(2 - ε)(n + 1)}` such that `(I₀ α, I₁ β, I₂ γ)` lies in `(cornerHypergraph _).support`
   if and only if `α = β ∧ β = γ`. -/
public theorem theorem8_corner_inducedMatching_rate (G : Type*) [AddCommGroup G] [Fintype G] :
    Tendsto (fun n : ℕ =>
        (inducedMatchingNum (cornerHypergraph (Fin (n + 1) → G)).support : ℝ) ^ ((n + 1 : ℝ)⁻¹))
      atTop (𝓝 ((Fintype.card G : ℝ) ^ 2)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ (s : ℕ)
      (I₀ I₁ I₂ : Fin s → (Fin (n + 1) → G) × (Fin (n + 1) → G)),
        ((Fintype.card G : ℝ) ^ (2 - ε)) ^ (n + 1) ≤ s ∧
        ∀ α β γ : Fin s,
          (![I₀ α, I₁ β, I₂ γ] ∈ (cornerHypergraph (Fin (n + 1) → G)).support ↔ α = β ∧ β = γ) := by
  have heq_num : ∀ n : ℕ,
      inducedMatchingNum (cornerHypergraph (Fin (n + 1) → G)).support =
        inducedMatchingNum (suppPow (cornerHypergraph G).support (n + 1)) := by
    intro n
    rw [suppPow_support_eq_strongPow_support]
    let iso := cornerHypergraphPowIso G (n + 1)
    refine inducedMatchingNum_eq_of_equiv (by omega) (fun _ => iso.toEquiv) fun x => ?_
    constructor
    · rintro (hx | ⟨v, hv⟩)
      · exact Or.inl ((iso.map_mem_edges_iff x).mp hx)
      · exact Or.inr ⟨iso.toEquiv.symm v, fun i => iso.toEquiv.eq_symm_apply.mpr (hv i)⟩
    · rintro (hx | ⟨w, hw⟩)
      · exact Or.inl ((iso.map_mem_edges_iff x).mpr hx)
      · exact Or.inr ⟨iso.toEquiv w, fun i => congrArg iso.toEquiv (hw i)⟩
  have htend : Tendsto (fun n : ℕ =>
      (inducedMatchingNum (cornerHypergraph (Fin (n + 1) → G)).support : ℝ) ^ ((n + 1 : ℝ)⁻¹))
      atTop (𝓝 ((Fintype.card G : ℝ) ^ 2)) := by
    simp_rw [heq_num]
    simpa only [corollary37_corner_asympInducedMatchingNum G] using
      tendsto_asympInducedMatchingNum (k := 3) (by omega) (cornerHypergraph G).support
  refine ⟨htend, fun ε hε => ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := G))) with hG1 | hG2
  · have hG_one : (Fintype.card G : ℝ) = 1 := by exact_mod_cast hG1.symm
    refine Eventually.of_forall fun n => ?_
    refine ⟨1, fun _ => (0, 0), fun _ => (0, 0), fun _ => (0, 0), ?_, ?_⟩
    · rw [hG_one, Real.one_rpow, one_pow, Nat.cast_one]
    · intro α β γ
      fin_cases α; fin_cases β; fin_cases γ
      have hvec0 : (![(0, 0), (0, 0), (0, 0)] :
          Fin 3 → (Fin (n + 1) → G) × (Fin (n + 1) → G)) = fun _ => (0, 0) := by
        funext i; fin_cases i <;> rfl
      simp only [true_and, iff_true, hvec0]
      exact (cornerHypergraph (Fin (n + 1) → G)).const_mem_support (0, 0)
  · have hlt : (Fintype.card G : ℝ) ^ (2 - ε) < (Fintype.card G : ℝ) ^ 2 := by
      have hGgt1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast hG2
      calc (Fintype.card G : ℝ) ^ (2 - ε)
          < (Fintype.card G : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hGgt1 (by linarith)
        _ = (Fintype.card G : ℝ) ^ 2 := by norm_cast
    refine (htend.eventually (Ioi_mem_nhds hlt)).mono fun n hn => ?_
    obtain ⟨D, hD, hDc⟩ := exists_isInducedMatching_card_eq (by omega)
      (cornerHypergraph (Fin (n + 1) → G)).support
    let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    refine ⟨D.card, fun α => (e α).1 0, fun β => (e β).1 1, fun γ => (e γ).1 2, ?_, ?_⟩
    · have hpow_le : (Fintype.card G : ℝ) ^ (2 - ε) ≤
          (D.card : ℝ) ^ ((n + 1 : ℝ)⁻¹) := by
        rw [hDc]
        exact le_of_lt hn
      calc ((Fintype.card G : ℝ) ^ (2 - ε)) ^ (n + 1)
          ≤ ((D.card : ℝ) ^ ((n + 1 : ℝ)⁻¹)) ^ (n + 1) := by gcongr
        _ = D.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_add,
              Nat.cast_one, inv_mul_cancel₀ (by positivity), Real.rpow_one]
    · intro α β γ
      constructor
      · intro hx
        let x : Fin 3 → (Fin (n + 1) → G) × (Fin (n + 1) → G) :=
          ![(e α).1 0, (e β).1 1, (e γ).1 2]
        have hxproj : ∀ i : Fin 3, ∃ a ∈ D, a i = x i := fun i => by
          fin_cases i
          · exact ⟨(e α).1, (e α).2, rfl⟩
          · exact ⟨(e β).1, (e β).2, rfl⟩
          · exact ⟨(e γ).1, (e γ).2, rfl⟩
        have hxD : x ∈ D := hD.2.2 x hx hxproj
        have hx_eq_α : x = (e α).1 := by
          by_contra hne
          exact hD.1 hxD (e α).2 hne 0 rfl
        have hβ : e β = e α := by
          by_contra hne
          have hne' : (e β).1 ≠ (e α).1 := fun h => hne (Subtype.ext h)
          exact hD.1 (e β).2 (e α).2 hne' 1 (congrFun hx_eq_α 1)
        have hγ : e γ = e α := by
          by_contra hne
          have hne' : (e γ).1 ≠ (e α).1 := fun h => hne (Subtype.ext h)
          exact hD.1 (e γ).2 (e α).2 hne' 2 (congrFun hx_eq_α 2)
        have hαβ : α = β := e.injective hβ.symm
        have hβγ : β = γ := e.injective (hβ.trans hγ.symm)
        exact ⟨hαβ, hβγ⟩
      · rintro ⟨rfl, rfl⟩
        have hvec : ![((e α).1 0), ((e α).1 1), ((e α).1 2)] = (e α).1 := by
          funext i; fin_cases i <;> rfl
        rw [hvec]
        exact hD.2.1 (e α).2

end CornerTightAndMaximal

end Papers.lipics_itcs_2022_48
