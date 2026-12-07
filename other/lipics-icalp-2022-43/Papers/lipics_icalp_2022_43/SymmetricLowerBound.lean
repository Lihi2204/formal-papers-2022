module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Dor Minzer, Shir Peleg, Aaron
   Potechin, and Amnon Ta-Shma, "Expander Random Walks: The General Case and Limitations",
   lipics-icalp-2022-43, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_43.SymmetricUpperBound
public import Papers.lipics_icalp_2022_43.CayleyExpander
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 11 and Theorem 1: Tight $\Omega(\lambda)$ Lower Bound for Symmetric Functions

This module proves:
- **Theorem 11** (`theorem11_symmetric_lower_bound`): on any regular $\lambda$-expander `G`
  with a balanced $\pm 1$ eigenvector `signVal ∘ val` of eigenvalue $\lambda$, any symmetric
  bounded function $f : \{\pm 1\}^t \to [-1, 1]$ with
  $|\widehat{f}(\{0, 1\})| \ge c_0 / \sqrt{\binom{t}{2}}$ satisfies
  $\mathcal{E}_{G, \mathrm{val}}(f) \ge \frac{c_0}{2} \lambda$ for
  $0 < \lambda < \frac{c_0}{2048 e^2}$.
- Elementary binomial lower bounds showing that the $\pm 1$-valued threshold function
  `thresholdSign t` (with $w = \lfloor (t - 1 - \lfloor \sqrt{t - 1} \rfloor) / 2 \rfloor$)
  satisfies $|\widehat{f_t}(\{0, 1\})| \ge \frac{1}{63} / \sqrt{\binom{t}{2}}$ for every $t \ge 2$.
- **Theorem 1** (`theorem1_symmetric_lower_bound`): combining `exists_hypercubeExpander` with
  Theorem 11 yields an absolute constant $c > 0$ such that for every real $\lambda \in (0, 1]$,
  there is a simple Cayley expander $G_m$ (`hypercubeExpander m`) with spectral expansion
  $\le \lambda$ and balanced labelling `hypercubeVal m` such that
  $\mathcal{E}_{G_m, \mathrm{val}_m}(\mathrm{thresholdSign}\, t) \ge c \lambda$ for all $t \ge 2$.
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap
open scoped BigOperators

section Theorem11

private lemma deltaOdd_pair {t : ℕ} {i j : Fin t} (hij : i < j) :
    deltaOdd ({i, j} : Finset (Fin t)) = j.1 - i.1 := by
  have hne : i ≠ j := ne_of_lt hij
  have hcard : #({i, j} : Finset (Fin t)) = 2 := Finset.card_pair hne
  have hgl : gapList ({i, j} : Finset (Fin t)) = [j.1 - i.1] := by
    have hlen : (gapList ({i, j} : Finset (Fin t))).length = 1 := by
      rw [gapList_length, hcard]
    apply List.ext_getElem
    · simpa using hlen
    · intro idx h1 _
      have hidx : idx = 0 := by omega
      subst hidx
      rw [gapList_getElem, gapAt_apply, List.getElem_singleton]
      have hemb0 : ({i, j} : Finset (Fin t)).orderEmbOfFin rfl ⟨0, by omega⟩ = i := by
        have h0 := Finset.orderEmbOfFin_zero (s := ({i, j} : Finset (Fin t))) rfl (by omega)
        rw [h0]
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp)
        · exact Finset.le_min' _ _ _ fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · rw [mem_singleton.mp hx']; exact le_of_lt hij
      have hemb1 : ({i, j} : Finset (Fin t)).orderEmbOfFin rfl ⟨1, by omega⟩ = j := by
        have h1' := Finset.orderEmbOfFin_last (s := ({i, j} : Finset (Fin t))) rfl (by omega)
        have hcast : (⟨1, by omega⟩ : Fin #({i, j} : Finset (Fin t))) =
            ⟨#({i, j} : Finset (Fin t)) - 1, by omega⟩ := Fin.ext (by simp [hcard])
        rw [hcast, h1']
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'
            · exact le_of_lt hij
            · rw [mem_singleton.mp hx']
        · exact Finset.le_max' _ _ (by simp)
      change (({i, j} : Finset (Fin t)).orderEmbOfFin rfl ⟨1, by omega⟩).1 -
          (({i, j} : Finset (Fin t)).orderEmbOfFin rfl ⟨0, by omega⟩).1 = j.1 - i.1
      rw [hemb0, hemb1]
  rw [deltaOdd_eq_sumEvenPos, hgl, sumEvenPos_singleton]

private lemma sum_walkExpect_chi_card_two_ge {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    (hlam0 : 0 ≤ lam) {t : ℕ} :
    ((t - 1 : ℕ) : ℝ) * lam ≤
      ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)), walkExpect G val t (chi ℝ S) := by
  let adjEmb : Fin (t - 1) ↪ Finset (Fin t) :=
    ⟨fun i : Fin (t - 1) =>
        ({(⟨i.1, by omega⟩ : Fin t), (⟨i.1 + 1, by omega⟩ : Fin t)} : Finset (Fin t)), by
      intro a b h
      dsimp only at h
      have ha_mem : (⟨a.1, by omega⟩ : Fin t) ∈
          ({(⟨b.1, by omega⟩ : Fin t), (⟨b.1 + 1, by omega⟩ : Fin t)} : Finset (Fin t)) := by
        rw [← h]; simp
      have ha1_mem : (⟨a.1 + 1, by omega⟩ : Fin t) ∈
          ({(⟨b.1, by omega⟩ : Fin t), (⟨b.1 + 1, by omega⟩ : Fin t)} : Finset (Fin t)) := by
        rw [← h]; simp
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha_mem ha1_mem
      exact Fin.ext (by omega)⟩
  have hsub :
      (univ : Finset (Fin (t - 1))).map adjEmb ⊆ powersetCard 2 (univ : Finset (Fin t)) := by
    intro S hS
    obtain ⟨i, _, rfl⟩ := mem_map.mp hS
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    exact Finset.card_pair (fun heq => by have := congrArg Fin.val heq; simp at this)
  have hnn : ∀ S ∈ powersetCard 2 (univ : Finset (Fin t)),
      0 ≤ walkExpect G val t (chi ℝ S) := by
    intro S hS
    rw [corollary10_walkExpect_chi_eq G val hmean heig S, (mem_powersetCard.mp hS).2]
    rw [ite_eq_left (by decide : Even 2)]
    exact pow_nonneg hlam0 _
  calc ((t - 1 : ℕ) : ℝ) * lam
      = ∑ _i : Fin (t - 1), lam := by simp
    _ = ∑ S ∈ (univ : Finset (Fin (t - 1))).map adjEmb, walkExpect G val t (chi ℝ S) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlt : (⟨i.1, by omega⟩ : Fin t) < ⟨i.1 + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
        have hcard : #({⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩} : Finset (Fin t)) = 2 :=
          Finset.card_pair (ne_of_lt hlt)
        change lam = walkExpect G val t (chi ℝ {⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩})
        rw [corollary10_walkExpect_chi_eq G val hmean heig, hcard,
          ite_eq_left (by decide : Even 2), deltaOdd_pair hlt]
        simp
    _ ≤ ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)), walkExpect G val t (chi ℝ S) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => hnn S hS

private lemma walkExpect_sub_biasedExpect_eq_sum {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool)
    {t : ℕ} (f : (Fin t → Bool) → ℝ) :
    walkExpect G val t f - biasedExpect 0 f =
      ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
        fourierCoeff f S * walkExpect G val t (chi ℝ S) := by
  have hf_exp : ∀ x : Fin t → Bool, f x = ∑ S : Finset (Fin t), fourierCoeff f S * chi ℝ S x :=
    fun x => (sum_fourierCoeff_mul_chi f x).symm
  have hwalk : walkExpect G val t f =
      ∑ S : Finset (Fin t), fourierCoeff f S * walkExpect G val t (chi ℝ S) := by
    have hfun : f = fun x => ∑ S : Finset (Fin t), fourierCoeff f S * chi ℝ S x := funext hf_exp
    conv_lhs => rw [hfun]
    rw [walkExpect_sum]
    refine Finset.sum_congr rfl fun S _ => walkExpect_const_mul G val t _ _
  have hmean_eq : biasedExpect 0 f = fourierCoeff f ∅ := by
    rw [← biasedFourierCoeff_zero, biasedFourierCoeff_empty]
  have hchi0 : walkExpect G val t (chi ℝ (∅ : Finset (Fin t))) = 1 := by
    have h1 : chi ℝ (∅ : Finset (Fin t)) = fun _ => 1 := funext chi_empty
    rw [h1, walkExpect_const]
  rw [hwalk, hmean_eq, ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin t))), hchi0, mul_one]
  ring

private lemma sum_pow_ceil_half_le (t : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr_half : r ≤ 1 / 2) :
    ∑ k ∈ Icc 3 t, r ^ ((k + 1) / 2) ≤ 4 * r ^ 2 := by
  by_cases ht : 3 ≤ t
  · have hpair : ∀ k ∈ Icc 3 t, r ^ ((k + 1) / 2) ≤
        r ^ 2 * (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2) := by
      intro k hk
      have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
      have hge2 : 2 ≤ (k + 1) / 2 := by omega
      have hsplit : (k + 1) / 2 = 2 + (((k + 1) / 2) - 2) := by omega
      conv_lhs => rw [hsplit, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_half _) (sq_nonneg r)
    have hstep1 : ∑ k ∈ Icc 3 t, r ^ ((k + 1) / 2) ≤
        r ^ 2 * ∑ k ∈ Icc 3 t, (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpair
    have hodd_even : ∑ k ∈ Icc 3 t, (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2) ≤
        2 * ∑ m ∈ range t, (1 / 2 : ℝ) ^ m := by
      have hsplit_sum : ∑ k ∈ Icc 3 t, (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2) =
          (∑ k ∈ (Icc 3 t).filter (fun k => k % 2 = 1), (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2)) +
          (∑ k ∈ (Icc 3 t).filter (fun k => k % 2 ≠ 1), (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2)) :=
        (Finset.sum_filter_add_sum_filter_not (Icc 3 t) (fun k => k % 2 = 1) _).symm
      rw [hsplit_sum, two_mul]
      refine add_le_add ?_ ?_
      · let emb1 : {k // k ∈ (Icc 3 t).filter (fun k => k % 2 = 1)} ↪ ℕ :=
          ⟨fun k => ((k.1 + 1) / 2) - 2, fun a b hab => by
            dsimp only at hab
            have ha := mem_filter.mp a.2
            have hb := mem_filter.mp b.2
            have ha3 := (mem_Icc.mp ha.1).1
            have hb3 := (mem_Icc.mp hb.1).1
            exact Subtype.ext (by omega)⟩
        rw [← Finset.sum_attach ((Icc 3 t).filter (fun k => k % 2 = 1))]
        have hmap : ∑ x ∈ ((Icc 3 t).filter (fun k => k % 2 = 1)).attach,
              (1 / 2 : ℝ) ^ (((x.1 + 1) / 2) - 2) =
            ∑ m ∈ (((Icc 3 t).filter (fun k => k % 2 = 1)).attach).map emb1, (1 / 2 : ℝ) ^ m := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
        obtain ⟨x, _, rfl⟩ := mem_map.mp hm
        have hx := mem_Icc.mp (mem_filter.mp x.2).1
        exact mem_range.mpr (by change ((x.1 + 1) / 2) - 2 < t; omega)
      · let emb2 : {k // k ∈ (Icc 3 t).filter (fun k => k % 2 ≠ 1)} ↪ ℕ :=
          ⟨fun k => ((k.1 + 1) / 2) - 2, fun a b hab => by
            dsimp only at hab
            have ha := mem_filter.mp a.2
            have hb := mem_filter.mp b.2
            have ha3 := (mem_Icc.mp ha.1).1
            have hb3 := (mem_Icc.mp hb.1).1
            exact Subtype.ext (by omega)⟩
        rw [← Finset.sum_attach ((Icc 3 t).filter (fun k => k % 2 ≠ 1))]
        have hmap : ∑ x ∈ ((Icc 3 t).filter (fun k => k % 2 ≠ 1)).attach,
              (1 / 2 : ℝ) ^ (((x.1 + 1) / 2) - 2) =
            ∑ m ∈ (((Icc 3 t).filter (fun k => k % 2 ≠ 1)).attach).map emb2, (1 / 2 : ℝ) ^ m := by
          rw [Finset.sum_map]; rfl
        rw [hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
        obtain ⟨x, _, rfl⟩ := mem_map.mp hm
        have hx := mem_Icc.mp (mem_filter.mp x.2).1
        exact mem_range.mpr (by change ((x.1 + 1) / 2) - 2 < t; omega)
    have hgeom : ∑ m ∈ range t, (1 / 2 : ℝ) ^ m ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) t]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ t - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ t := by ring
      linarith
    calc ∑ k ∈ Icc 3 t, r ^ ((k + 1) / 2)
        ≤ r ^ 2 * ∑ k ∈ Icc 3 t, (1 / 2 : ℝ) ^ (((k + 1) / 2) - 2) := hstep1
      _ ≤ r ^ 2 * (2 * ∑ m ∈ range t, (1 / 2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hodd_even (sq_nonneg r)
      _ ≤ r ^ 2 * (2 * 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      _ = 4 * r ^ 2 := by ring
  · have hem : Icc 3 t = ∅ := by
      ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hem, sum_empty]; positivity

/-- **Theorem 11**: let `G` be a regular $\lambda$-spectral expander with a balanced $\pm 1$
eigenvector `signVal ∘ val` of eigenvalue $\lambda$, let $t \ge 2$, and let
$f : \{\pm 1\}^t \to [-1, 1]$ be symmetric with
$|\widehat{f}(\{0, 1\})| \ge c_0 / \sqrt{\binom{t}{2}}$ for $c_0 \in (0, 1]$.
Then for all $0 < \lambda < \frac{c_0}{2048 e^2}$,
$$\mathcal{E}_{G, \mathrm{val}}(f) \ge \frac{c_0}{2} \cdot \lambda.$$ -/
theorem theorem11_symmetric_lower_bound {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam c₀ : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    (hspec : G.spectralExpansion ≤ lam)
    (hc0_pos : 0 < c₀) (hc0_le : c₀ ≤ 1)
    (hlam_pos : 0 < lam) (hlam_lt : lam < c₀ / (2048 * Real.exp 1 ^ 2))
    {t : ℕ} (ht : 2 ≤ t)
    (f : (Fin t → Bool) → ℝ) (hsym : IsSymmetric f) (hbound : ∀ x, |f x| ≤ 1)
    (hf2 : c₀ / Real.sqrt (Nat.choose t 2 : ℝ) ≤
      |fourierCoeff f {⟨0, by omega⟩, ⟨1, by omega⟩}|) :
    (c₀ / 2) * lam ≤ walkError G val t f := by
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16e_le : 16 * Real.exp 1 * lam ≤ 1 / 2 := by
    have hdenom : 0 < 2048 * Real.exp 1 ^ 2 := by positivity
    have hlt := (lt_div_iff₀ hdenom).mp hlam_lt
    nlinarith [Real.exp_pos 1]
  have hlam_half : lam ≤ 1 / 2 := by nlinarith [Real.exp_pos 1]
  have hμ0 : |labelMean val| < 1 := by rw [hmean]; norm_num
  -- Split `walkExpect f - biasedExpect 0 f` into level 2 and levels ≥ 3
  have hpart : ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
      fourierCoeff f S * walkExpect G val t (chi ℝ S) =
      (∑ S ∈ powersetCard 2 (univ : Finset (Fin t)),
        fourierCoeff f S * walkExpect G val t (chi ℝ S)) +
      (∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        fourierCoeff f S * walkExpect G val t (chi ℝ S)) := by
    have hbi : ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
        fourierCoeff f S * walkExpect G val t (chi ℝ S) =
        ∑ k ∈ Icc 1 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          fourierCoeff f S * walkExpect G val t (chi ℝ S) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext S
        simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
          subset_univ, true_and]
        constructor
        · intro hne
          exact ⟨#S, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
            (card_le_univ S).trans (by simp)⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, hcard⟩
          intro hempty; subst hempty; simp at hcard; omega
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    rw [hbi]
    have hIcc1 : Icc 1 t = insert 1 (insert 2 (Icc 3 t)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hzero1 : ∑ S ∈ powersetCard 1 (univ : Finset (Fin t)),
        fourierCoeff f S * walkExpect G val t (chi ℝ S) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [corollary10_walkExpect_chi_eq G val hmean heig S, (mem_powersetCard.mp hS).2,
        ite_eq_right (by decide : ¬ Even 1), mul_zero]
    rw [hzero1, zero_add]
  -- Lower bound the level-2 contribution
  set S₀ : Finset (Fin t) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hS₀_card : #S₀ = 2 := Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this)
  have hlev2_eq : ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)),
      fourierCoeff f S * walkExpect G val t (chi ℝ S) =
      fourierCoeff f S₀ *
        ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)), walkExpect G val t (chi ℝ S) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : #S = #S₀ := by rw [(mem_powersetCard.mp hS).2, hS₀_card]
    have hfeq : fourierCoeff f S = fourierCoeff f S₀ := by
      rw [← biasedFourierCoeff_zero, ← biasedFourierCoeff_zero]
      exact hsym.biasedFourierCoeff_eq_of_card_eq 0 hcard
    rw [hfeq]
  have hchoose2_le : (Nat.choose t 2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : Nat.choose t 2 ≤ (t - 1) ^ 2 := by
      rw [Nat.choose_two_right]
      have hmul : t * (t - 1) ≤ 2 * (t - 1) ^ 2 := by
        have ht2 : t ≤ 2 * (t - 1) := by omega
        calc t * (t - 1) ≤ (2 * (t - 1)) * (t - 1) := Nat.mul_le_mul_right _ ht2
          _ = 2 * (t - 1) ^ 2 := by ring
      omega
    exact_mod_cast hnat
  have hsqrt2_le : Real.sqrt (Nat.choose t 2 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
    exact hchoose2_le
  have hchoose2_pos : (0 : ℝ) < Real.sqrt (Nat.choose t 2 : ℝ) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < Nat.choose t 2 := Nat.choose_pos ht
    exact_mod_cast this
  have hlev2_lb : c₀ * lam ≤
      |∑ S ∈ powersetCard 2 (univ : Finset (Fin t)),
        fourierCoeff f S * walkExpect G val t (chi ℝ S)| := by
    rw [hlev2_eq, abs_mul]
    have hsum_ge := sum_walkExpect_chi_card_two_ge G val hmean heig hlam_pos.le (t := t)
    have hsum_nn : 0 ≤ ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)),
        walkExpect G val t (chi ℝ S) := (mul_nonneg (Nat.cast_nonneg _) hlam_pos.le).trans hsum_ge
    rw [abs_of_nonneg hsum_nn]
    calc c₀ * lam
        = (c₀ / Real.sqrt (Nat.choose t 2 : ℝ)) * (Real.sqrt (Nat.choose t 2 : ℝ) * lam) := by
          field_simp
      _ ≤ |fourierCoeff f S₀| * (((t - 1 : ℕ) : ℝ) * lam) := by
          refine mul_le_mul hf2 (mul_le_mul_of_nonneg_right hsqrt2_le hlam_pos.le)
            (by positivity) (abs_nonneg _)
      _ ≤ |fourierCoeff f S₀| *
            ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)), walkExpect G val t (chi ℝ S) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
  -- Upper bound the tail k ≥ 3
  have htail_le : |∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
      fourierCoeff f S * walkExpect G val t (chi ℝ S)| ≤ (c₀ / 2) * lam := by
    have hstep1 : |∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        fourierCoeff f S * walkExpect G val t (chi ℝ S)| ≤
        ∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          |fourierCoeff f S| * walkError G val t (chi ℝ S) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hne : S ≠ ∅ := by
        intro hem; subst hem
        have hcard := (mem_powersetCard.mp hS).2
        have hk3 := (mem_Icc.mp hk).1
        simp at hcard; omega
      have hwe : walkError G val t (chi ℝ S) = |walkExpect G val t (chi ℝ S)| := by
        rw [walkError_eq_abs_sub, hmean]
        have h0 := biasedExpect_biasedChi (μ := 0) (by norm_num) S
        rw [ite_eq_right hne] at h0
        have hchi : biasedChi 0 S = chi ℝ S := funext (biasedChi_zero S)
        rw [hchi] at h0
        rw [h0, sub_zero]
      rw [hwe]
    have hlevel : ∀ k ∈ Icc 3 t,
        ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          |fourierCoeff f S| * walkError G val t (chi ℝ S) ≤
          (16 * Real.exp 1 * lam) ^ ((k + 1) / 2) := by
      intro k hk
      have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
      have hkt : k ≤ t := (mem_Icc.mp hk).2
      have hcoeff : ∀ S ∈ powersetCard k (univ : Finset (Fin t)),
          |fourierCoeff f S| * walkError G val t (chi ℝ S) ≤
          (1 / Real.sqrt (Nat.choose t k : ℝ)) * walkError G val t (chi ℝ S) := by
        intro S hS
        refine mul_le_mul_of_nonneg_right ?_ (walkError_nonneg _ _ _ _)
        have h := hsym.abs_biasedFourierCoeff_le_inv_sqrt_choose (μ := 0) (by norm_num) hbound S
        rw [biasedFourierCoeff_zero, Fintype.card_fin, (mem_powersetCard.mp hS).2] at h
        exact h
      have hsum_step := (Finset.sum_le_sum hcoeff).trans_eq (Finset.mul_sum _ _ _).symm
      have hlem12 := lemma12_sum_walkError_balanced_le (t := t) G val hmean hspec
        (by linarith : lam < 1) (by omega : 2 ≤ k)
      have hbin := choose_half_div_sqrt_choose_le (by omega : 2 ≤ k) hkt
      have h2lam : lam / (1 - lam) ≤ 2 * lam := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h2pow : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ ((k + 1) / 2) := by
        calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * ((k + 1) / 2)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((2 : ℝ) ^ 2) ^ ((k + 1) / 2) := by rw [pow_mul]
          _ = (4 : ℝ) ^ ((k + 1) / 2) := by norm_num
      have h2epow : (2 * Real.exp 1) ^ ((k : ℝ) / 2) ≤ (2 * Real.exp 1) ^ ((k + 1) / 2) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        have : k ≤ 2 * ((k + 1) / 2) := by omega
        have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
            |fourierCoeff f S| * walkError G val t (chi ℝ S)
          ≤ (1 / Real.sqrt (Nat.choose t k : ℝ)) *
              ∑ S ∈ powersetCard k (univ : Finset (Fin t)), walkError G val t (chi ℝ S) := hsum_step
        _ ≤ (1 / Real.sqrt (Nat.choose t k : ℝ)) *
              ((2 : ℝ) ^ k * (Nat.choose (t - 1) (k / 2) : ℝ) *
                (lam / (1 - lam)) ^ ((k + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hlem12 (by positivity)
        _ = (2 : ℝ) ^ k * ((Nat.choose (t - 1) (k / 2) : ℝ) / Real.sqrt (Nat.choose t k : ℝ)) *
              (lam / (1 - lam)) ^ ((k + 1) / 2) := by ring
        _ ≤ (2 : ℝ) ^ k * (2 * Real.exp 1) ^ ((k : ℝ) / 2) *
              (2 * lam) ^ ((k + 1) / 2) := by
            have h1 : 0 ≤ lam / (1 - lam) := div_nonneg hlam_pos.le (by linarith)
            refine mul_le_mul (mul_le_mul_of_nonneg_left hbin (by positivity))
              (pow_le_pow_left₀ h1 h2lam _) (by positivity) (by positivity)
        _ ≤ (4 : ℝ) ^ ((k + 1) / 2) * (2 * Real.exp 1) ^ ((k + 1) / 2) *
              (2 * lam) ^ ((k + 1) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul h2pow h2epow (by positivity) (by positivity)
        _ = (16 * Real.exp 1 * lam) ^ ((k + 1) / 2) := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
    have htail_sq : 4 * (16 * Real.exp 1 * lam) ^ 2 ≤ (c₀ / 2) * lam := by
      have hdenom : 0 < 2048 * Real.exp 1 ^ 2 := by positivity
      have hlt := (lt_div_iff₀ hdenom).mp hlam_lt
      have heq : 4 * (16 * Real.exp 1 * lam) ^ 2 = (1024 * Real.exp 1 ^ 2 * lam) * lam := by ring
      rw [heq]
      have hlin : 1024 * Real.exp 1 ^ 2 * lam ≤ c₀ / 2 := by linarith
      exact mul_le_mul_of_nonneg_right hlin hlam_pos.le
    calc |∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
            fourierCoeff f S * walkExpect G val t (chi ℝ S)|
        ≤ ∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
            |fourierCoeff f S| * walkError G val t (chi ℝ S) := hstep1
      _ ≤ ∑ k ∈ Icc 3 t, (16 * Real.exp 1 * lam) ^ ((k + 1) / 2) := Finset.sum_le_sum hlevel
      _ ≤ 4 * (16 * Real.exp 1 * lam) ^ 2 :=
          sum_pow_ceil_half_le t (by positivity) h16e_le
      _ ≤ (c₀ / 2) * lam := htail_sq
  -- Reverse triangle inequality
  rw [walkError_eq_abs_sub, hmean, walkExpect_sub_biasedExpect_eq_sum G val f, hpart]
  set A := ∑ S ∈ powersetCard 2 (univ : Finset (Fin t)),
    fourierCoeff f S * walkExpect G val t (chi ℝ S)
  set B := ∑ k ∈ Icc 3 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
    fourierCoeff f S * walkExpect G val t (chi ℝ S)
  have htri : |A| - |B| ≤ |A + B| := by
    have h := abs_add_le (A + B) (-B)
    simp only [add_neg_cancel_right, abs_neg] at h
    linarith
  linarith

end Theorem11

/-! ### Elementary binomial lower bounds and Theorem 1 -/

section Theorem1

private lemma central_binom_sq_mul_ge (m : ℕ) :
    16 ^ m ≤ Nat.choose (2 * m) m ^ 2 * (4 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
      have h2 : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
        have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
          rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
          congr 1; omega
        rw [hsym]
        have hstep := Nat.add_one_mul_choose_eq (2 * m) m
        linarith
      have h3 : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
          congr 1; omega
        have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [heq, Nat.choose_succ_succ, hsym]
        ring
      rw [h3]
      linarith
    have hsq : (m + 1) ^ 2 * Nat.choose (2 * (m + 1)) (m + 1) ^ 2 =
        4 * (2 * m + 1) ^ 2 * Nat.choose (2 * m) m ^ 2 := by
      calc (m + 1) ^ 2 * Nat.choose (2 * (m + 1)) (m + 1) ^ 2
          = ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * Nat.choose (2 * m) m) ^ 2 := by rw [hrec]
        _ = 4 * (2 * m + 1) ^ 2 * Nat.choose (2 * m) m ^ 2 := by ring
    have hmul : (m + 1) ^ 2 * 16 ^ (m + 1) ≤
        (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1) ^ 2 * (4 * (m + 1) + 1)) := by
      calc (m + 1) ^ 2 * 16 ^ (m + 1)
          = 16 * (m + 1) ^ 2 * 16 ^ m := by ring
        _ ≤ 16 * (m + 1) ^ 2 * (Nat.choose (2 * m) m ^ 2 * (4 * m + 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = (16 * (m + 1) ^ 2 * (4 * m + 1)) * Nat.choose (2 * m) m ^ 2 := by ring
        _ ≤ (4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1)) * Nat.choose (2 * m) m ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = (4 * (2 * m + 1) ^ 2 * Nat.choose (2 * m) m ^ 2) * (4 * (m + 1) + 1) := by ring
        _ = ((m + 1) ^ 2 * Nat.choose (2 * (m + 1)) (m + 1) ^ 2) * (4 * (m + 1) + 1) := by
            rw [hsq]
        _ = (m + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1) ^ 2 * (4 * (m + 1) + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma central_binom_ge_two_pow_div_sqrt (n : ℕ) :
    (2 : ℝ) ^ n / Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
  have hnat : 4 ^ n ≤ Nat.choose n (n / 2) ^ 2 * (2 * n + 3) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      rw [h2m, hdiv]
      calc 4 ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
        _ ≤ Nat.choose (2 * m) m ^ 2 * (4 * m + 1) := central_binom_sq_mul_ge m
        _ ≤ Nat.choose (2 * m) m ^ 2 * (2 * (2 * m) + 3) := Nat.mul_le_mul_left _ (by omega)
    · have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hdouble : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
          congr 1; omega
        have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [heq, Nat.choose_succ_succ, hsym]
        ring
      have h4 : 4 * 4 ^ (2 * m + 1) ≤
          4 * (Nat.choose (2 * m + 1) m ^ 2 * (2 * (2 * m + 1) + 3)) := by
        calc 4 * 4 ^ (2 * m + 1) = 16 ^ (m + 1) := by
              rw [show 2 * m + 1 = 2 * m + 1 from rfl, pow_succ, pow_mul]; norm_num; ring
          _ ≤ Nat.choose (2 * (m + 1)) (m + 1) ^ 2 * (4 * (m + 1) + 1) :=
              central_binom_sq_mul_ge (m + 1)
          _ = (2 * Nat.choose (2 * m + 1) m) ^ 2 * (4 * (m + 1) + 1) := by rw [hdouble]
          _ = 4 * (Nat.choose (2 * m + 1) m ^ 2 * (2 * (2 * m + 1) + 3)) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
  have hreal : ((2 : ℝ) ^ n) ^ 2 ≤ (Nat.choose n (n / 2) : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ) := by
    have h4 : ((4 : ℕ) ^ n : ℝ) ≤
        ((Nat.choose n (n / 2) ^ 2 * (2 * n + 3) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hpow : ((4 : ℕ) ^ n : ℝ) = ((2 : ℝ) ^ n) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow] at h4
    push_cast at h4 ⊢
    exact h4
  have hpos : (0 : ℝ) < Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hpos]
  have hsq : ((2 : ℝ) ^ n) ^ 2 ≤
      ((Nat.choose n (n / 2) : ℝ) * Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hreal
  have hnn : 0 ≤ (Nat.choose n (n / 2) : ℝ) * Real.sqrt ((2 * n + 3 : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ n -
    (Nat.choose n (n / 2) : ℝ) * Real.sqrt ((2 * n + 3 : ℕ) : ℝ))]

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have h3 : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  have h4 : Real.exp (-2 * x) * 1 ≤ Real.exp (-2 * x) * (Real.exp (2 * x) * (1 - x)) :=
    mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  have hcancel : Real.exp (-2 * x) * (Real.exp (2 * x) * (1 - x)) = 1 - x := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  linarith

private lemma choose_sub_eq_mul_prod {n m : ℕ} (hm : m ≤ n) :
    ∀ k ≤ m, (Nat.choose n (m - k) : ℝ) =
      (Nat.choose n m : ℝ) *
        ∏ j ∈ range k, ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.prod_range_succ, ← mul_assoc, ← choose_sub_eq_mul_prod hm k (by omega)]
    have hstep : Nat.choose n (m - (k + 1)) * (n - m + k + 1) =
        Nat.choose n (m - k) * (m - k) := by
      have h1 := Nat.choose_succ_right_eq n (m - (k + 1))
      have hsub1 : m - (k + 1) + 1 = m - k := by omega
      have hsub2 : n - (m - (k + 1)) = n - m + k + 1 := by omega
      rw [hsub1, hsub2] at h1
      linarith
    have hden : ((n - m + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : (Nat.choose n (m - (k + 1)) : ℝ) * ((n - m + k + 1 : ℕ) : ℝ) =
        (Nat.choose n (m - k) : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hstep
    rw [mul_div_assoc', eq_div_iff hden]
    exact hreal

private lemma choose_threshold_div_central_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 9 : ℝ) * (Nat.choose n (n / 2) : ℝ) ≤
      (Nat.choose n ((n - Nat.sqrt n) / 2) : ℝ) := by
  set s := Nat.sqrt n
  set w := (n - s) / 2
  set k := n / 2 - w
  have hs_le : s ≤ n := Nat.sqrt_le_self n
  have hw_le : w ≤ n / 2 := Nat.div_le_div_right (Nat.sub_le n s)
  have hmk : n / 2 - k = w := by omega
  have hprod := choose_sub_eq_mul_prod (Nat.div_le_self n 2) k (Nat.sub_le _ _)
  rw [hmk] at hprod
  rw [hprod, mul_comm (1 / 9 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hk_bound : 2 * k ≤ s + 1 := by omega
  by_cases hn25 : 25 ≤ n
  · have hs5 : 5 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_sq : s * s ≤ n := Nat.sqrt_le n
    have hterm : ∀ j ∈ range k,
        Real.exp (-8 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
          ((n / 2 - j : ℕ) : ℝ) / ((n - n / 2 + j + 1 : ℕ) : ℝ) := by
      intro j hj
      have hjlt : j < k := mem_range.mp hj
      have hx_le : 4 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : 8 * (j + 1) ≤ n := by
          have : 4 * (s + 1) ≤ s * s := by nlinarith
          omega
        have : (8 * (j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hexp := exp_neg_two_mul_le_one_sub (x := 4 * ((j + 1 : ℕ) : ℝ) / (n : ℝ))
        (by positivity) hx_le
      have harg : -2 * (4 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) =
          -8 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by ring
      rw [harg] at hexp
      refine hexp.trans ?_
      have hden_pos : (0 : ℝ) < ((n - n / 2 + j + 1 : ℕ) : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsub_le : 1 - 4 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) ≤
          ((n / 2 - j : ℕ) : ℝ) / ((n - n / 2 + j + 1 : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', one_sub_div hden_pos.ne']
        have hnum : ((n - n / 2 + j + 1 : ℕ) : ℝ) - ((n / 2 - j : ℕ) : ℝ) ≤
            2 * ((j + 1 : ℕ) : ℝ) := by
          have hj_le : j ≤ n / 2 := by omega
          have hcast1 : ((n - n / 2 + j + 1 : ℕ) : ℝ) =
              (n : ℝ) - ((n / 2 : ℕ) : ℝ) + (j : ℝ) + 1 := by
            have hle : n / 2 ≤ n := Nat.div_le_self n 2
            simp [Nat.cast_add, Nat.cast_sub hle]
          have hcast2 : ((n / 2 - j : ℕ) : ℝ) = ((n / 2 : ℕ) : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub hj_le]
          have h2div : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
            have : n ≤ 2 * (n / 2) + 1 := by omega
            exact_mod_cast this
          rw [hcast1, hcast2]
          push_cast
          linarith
        have hden_ge : (n : ℝ) / 2 ≤ ((n - n / 2 + j + 1 : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - n / 2 + j + 1) := by omega
          have : (n : ℝ) ≤ 2 * ((n - n / 2 + j + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        calc (((n - n / 2 + j + 1 : ℕ) : ℝ) - ((n / 2 - j : ℕ) : ℝ)) /
              ((n - n / 2 + j + 1 : ℕ) : ℝ)
            ≤ (2 * ((j + 1 : ℕ) : ℝ)) / ((n - n / 2 + j + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ)) / ((n : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = 4 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by ring
      exact hsub_le
    have hprod_ge : ∏ j ∈ range k, Real.exp (-8 * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) ≤
        ∏ j ∈ range k, ((n / 2 - j : ℕ) : ℝ) / ((n - n / 2 + j + 1 : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm
    rw [← Real.exp_sum] at hprod_ge
    have hsum_ge : -2 ≤ ∑ j ∈ range k, -8 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
      have htri : ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ j ∈ range k, (j + 1) = k * (k + 1) := by
          induction k with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, mul_add, ihr]; ring
        have hreal : 2 * ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hrew : ∑ j ∈ range k, -8 * ((j + 1 : ℕ) : ℝ) / (n : ℝ) =
          (-8 / (n : ℝ)) * ∑ j ∈ range k, ((j + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew, htri]
      have hk_sq : 2 * (k * (k + 1)) ≤ n := by
        have h1 : 4 * k * (k + 1) ≤ (s + 1) * (s + 3) := by nlinarith
        have h2 : (s + 1) * (s + 3) ≤ 2 * (s * s) := by nlinarith
        nlinarith
      have hk_sqR : 2 * ((k * (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_sq
      have heq : (-8 / (n : ℝ)) * (((k * (k + 1) : ℕ) : ℝ) / 2) =
          -(4 * ((k * (k + 1) : ℕ) : ℝ) / (n : ℝ)) := by ring
      rw [heq]
      have hle2 : 4 * ((k * (k + 1) : ℕ) : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 ≤ 9 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) he2
    exact hexp_ge.trans ((Real.exp_le_exp.mpr hsum_ge).trans hprod_ge)
  · have hs_le4 : s ≤ 4 := by
      by_contra h
      have hs5 : 5 ≤ s := by omega
      have hsq : 25 ≤ s * s := by nlinarith
      have hle : s * s ≤ n := Nat.sqrt_le n
      omega
    have hk_le2 : k ≤ 2 := by omega
    interval_cases hk_val : k
    · simp; norm_num
    · rw [Finset.prod_range_one]
      have hn2 : 2 ≤ n := by
        by_contra h
        have hn1 : n = 1 := by omega
        subst hn1; simp [k, w, s] at hk_val
      have hden_pos : (0 : ℝ) < ((n - n / 2 + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hden_pos]
      have hnat : n - n / 2 + 1 ≤ 9 * (n / 2) := by omega
      have hreal : ((n - n / 2 + 1 : ℕ) : ℝ) ≤ 9 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Nat.sub_zero]
      linarith
    · rw [Finset.prod_range_succ, Finset.prod_range_one]
      have hn9 : 9 ≤ n := by
        by_contra h
        have hs_le2 : s ≤ 2 := by
          by_contra hs3
          have : 3 ≤ s := by omega
          have hsq : 9 ≤ s * s := by nlinarith
          have hle : s * s ≤ n := Nat.sqrt_le n
          omega
        omega
      have hd1 : (0 : ℝ) < ((n - n / 2 + 1 : ℕ) : ℝ) := by positivity
      have hd2 : (0 : ℝ) < ((n - n / 2 + 1 + 1 : ℕ) : ℝ) := by positivity
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hd1 hd2)]
      have hnat : (n - n / 2 + 1) * (n - n / 2 + 2) ≤ 9 * ((n / 2) * (n / 2 - 1)) := by
        have h1 : n - n / 2 + 1 ≤ 2 * (n / 2) := by omega
        have h2 : n - n / 2 + 2 ≤ 3 * (n / 2 - 1) := by omega
        nlinarith
      have hreal : ((n - n / 2 + 1 : ℕ) : ℝ) * ((n - n / 2 + 1 + 1 : ℕ) : ℝ) ≤
          9 * (((n / 2 : ℕ) : ℝ) * ((n / 2 - 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
      simp only [Nat.sub_zero]
      linarith

/-- The $\pm 1$-valued symmetric threshold function on $n + 1$ bits with threshold
$w = \lfloor (n - \lfloor \sqrt{n} \rfloor) / 2 \rfloor$. -/
@[expose] def thresholdSignSucc (n : ℕ) (x : Fin (n + 1) → Bool) : ℝ :=
  2 * weightGtIndicator n ((n - Nat.sqrt n) / 2) x - 1

/-- The $\pm 1$-valued symmetric threshold function on $t$ bits ($t \ge 1$);
equals `1` at $t = 0$. -/
@[expose] def thresholdSign (t : ℕ) (x : Fin t → Bool) : ℝ :=
  if h : 1 ≤ t then
    thresholdSignSucc (t - 1) (fun i => x (i.cast (by omega)))
  else 1

theorem isSymmetric_thresholdSign (t : ℕ) : IsSymmetric (thresholdSign t) := by
  intro σ x
  unfold thresholdSign
  by_cases h : 1 ≤ t
  · rw [dite_eq_left h, dite_eq_left h]
    unfold thresholdSignSucc
    congr 1; congr 1
    let e : Fin (t - 1 + 1) ≃ Fin t := finCongr (by omega)
    let τ : Equiv.Perm (Fin (t - 1 + 1)) := (e.trans σ).trans e.symm
    have hsym := isSymmetric_weightGtIndicator (t - 1) ((t - 1 - Nat.sqrt (t - 1)) / 2) τ
      (fun i => x (i.cast (by omega)))
    convert hsym using 2
    funext i
    simp [τ, e, finCongr]
  · rw [dite_eq_right h, dite_eq_right h]

theorem abs_thresholdSign_eq_one (t : ℕ) (x : Fin t → Bool) : |thresholdSign t x| = 1 := by
  unfold thresholdSign
  by_cases h : 1 ≤ t
  · rw [dite_eq_left h]
    unfold thresholdSignSucc
    rw [weightGtIndicator_apply]
    split_ifs <;> norm_num
  · rw [dite_eq_right h]; norm_num

/-- Level-2 Fourier lower bound for `thresholdSign t`: for every $t \ge 2$,
$$|\widehat{\mathrm{thresholdSign}_t}(\{0, 1\})| \ge \frac{1}{63 \sqrt{\binom{t}{2}}}.$$ -/
theorem abs_fourierCoeff_thresholdSign_pair_ge {t : ℕ} (ht : 2 ≤ t) :
    (1 / 63 : ℝ) / Real.sqrt (Nat.choose t 2 : ℝ) ≤
      |fourierCoeff (thresholdSign t) {⟨0, by omega⟩, ⟨1, by omega⟩}| := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  -- Relate `thresholdSign (n + 1)` to `thresholdSignSucc n`
  have hfun : thresholdSign (n + 1) = thresholdSignSucc n := by
    funext x
    unfold thresholdSign
    rw [dite_eq_left (by omega : 1 ≤ n + 1)]
    rfl
  rw [hfun]
  set w := (n - Nat.sqrt n) / 2
  set S₂ : Finset (Fin (n + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hS₂_eq : S₂ = insert (0 : Fin (n + 1))
      (({(⟨0, hn⟩ : Fin n)} : Finset (Fin n)).map (Fin.succEmb n)) := by
    ext i
    simp only [S₂, mem_insert, mem_singleton, mem_map, Fin.succEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | rfl)
      · left; rfl
      · right; exact ⟨⟨0, hn⟩, rfl, Fin.ext (by simp)⟩
    · rintro (rfl | ⟨j, rfl, rfl⟩)
      · left; rfl
      · right; exact Fin.ext (by simp)
  have hS₂_ne : S₂ ≠ ∅ := by simp [S₂]
  -- Exact level-2 coefficient via Claim 13
  have hcoeff_eq : fourierCoeff (thresholdSignSucc n) S₂ =
      fourierCoeff (weightIndicator n w) {⟨0, hn⟩} := by
    have hcl := claim13_biasedFourierCoeff_weightIndicator (t := n) (w := w) (μ := 0)
      (by norm_num) {⟨0, hn⟩}
    rw [biasedFourierCoeff_zero, biasedFourierCoeff_zero, ← hS₂_eq] at hcl
    have hsqrt1 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsqrt1, div_one] at hcl
    rw [hcl]
    have hlin : fourierCoeff (thresholdSignSucc n) S₂ =
        2 * fourierCoeff (weightGtIndicator n w) S₂ - fourierCoeff (fun _ => (1 : ℝ)) S₂ := by
      unfold thresholdSignSucc
      rw [fourierCoeff_sub, fourierCoeff_const_mul]
    rw [hlin]
    have hconst0 : fourierCoeff (fun _ : Fin (n + 1) → Bool => (1 : ℝ)) S₂ = 0 := by
      rw [← biasedFourierCoeff_zero]
      have h1 : (fun _ : Fin (n + 1) → Bool => (1 : ℝ)) = biasedChi 0 ∅ :=
        funext fun x => (biasedChi_empty 0 x).symm
      rw [h1, biasedFourierCoeff_apply, biasedExpect_biasedChi_mul (by norm_num),
        ite_eq_right hS₂_ne.symm]
    rw [hconst0, sub_zero]
  rw [hcoeff_eq, fourierCoeff_weightIndicator_singleton hn ⟨0, hn⟩]
  -- Evaluate the absolute value and combine the elementary binomial bounds
  set s := Nat.sqrt n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_le : s ≤ n := Nat.sqrt_le_self n
  have hw_le : 2 * w ≤ n := by omega
  have hdiff_ge : (s : ℝ) ≤ (n : ℝ) - 2 * (w : ℝ) := by
    have : s ≤ n - 2 * w := by omega
    have hcast : (s : ℝ) ≤ ((n - 2 * w : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub hw_le] at hcast
    push_cast at hcast
    exact hcast
  have habs : |((2 * (w : ℝ) - (n : ℝ)) / (n : ℝ)) * (Nat.choose n w : ℝ) / 2 ^ n| =
      (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) * ((Nat.choose n w : ℝ) / 2 ^ n) := by
    have hneg : 2 * (w : ℝ) - (n : ℝ) ≤ 0 := by
      have : (2 * w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hw_le
      linarith
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ n) (by positivity), abs_mul,
      abs_of_nonneg (a := (Nat.choose n w : ℝ)) (Nat.cast_nonneg _),
      abs_div, abs_of_pos (a := (n : ℝ)) (by positivity), abs_of_nonpos hneg]
    ring
  rw [habs]
  have hbinom1 := choose_threshold_div_central_ge hn
  have hbinom2 := central_binom_ge_two_pow_div_sqrt n
  have hratio_ge : (1 / 9 : ℝ) / Real.sqrt ((2 * n + 3 : ℕ) : ℝ) ≤
      (Nat.choose n w : ℝ) / 2 ^ n := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
    have h1 : (1 / 9 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) ≤
        (Nat.choose n w : ℝ) :=
      (mul_le_mul_of_nonneg_left hbinom2 (by norm_num)).trans hbinom1
    have hsq_pos : (0 : ℝ) < Real.sqrt ((2 * n + 3 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hsq_pos.le
    have hcancel : (1 / 9 : ℝ) * ((2 : ℝ) ^ n / Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) *
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ) = (1 / 9 : ℝ) * (2 : ℝ) ^ n := by
      field_simp
    linarith
  have hchoose_ge : (n : ℝ) ^ 2 / 2 ≤ (Nat.choose (n + 1) 2 : ℝ) := by
    have hnat : n ^ 2 ≤ 2 * Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hmul : (n + 1) * n = 2 * ((n + 1) * n / 2) := by
        have heven : Even ((n + 1) * n) := Nat.even_mul_pred_self (n + 1)
        obtain ⟨r, hr⟩ := heven
        omega
      have : n ^ 2 ≤ (n + 1) * n := by nlinarith
      omega
    have hreal : (n : ℝ) ^ 2 ≤ 2 * (Nat.choose (n + 1) 2 : ℝ) := by exact_mod_cast hnat
    linarith
  have hs_sq_ge : (n : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
    have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have h4 : (s + 1) * (s + 1) ≤ 4 * s ^ 2 := by nlinarith
    have hnat : n ≤ 4 * s ^ 2 := by omega
    exact_mod_cast hnat
  have h2n3_le : ((2 * n + 3 : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by
    have : 2 * n + 3 ≤ 5 * n := by omega
    exact_mod_cast this
  have hsqrt_prod : (1 / 7 : ℝ) ≤
      ((s : ℝ) / (n : ℝ)) * (Real.sqrt (Nat.choose (n + 1) 2 : ℝ) /
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) := by
    have hrhs_nn : 0 ≤ ((s : ℝ) / (n : ℝ)) * (Real.sqrt (Nat.choose (n + 1) 2 : ℝ) /
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) := by positivity
    have hsq : (1 / 7 : ℝ) ^ 2 ≤
        (((s : ℝ) / (n : ℝ)) * (Real.sqrt (Nat.choose (n + 1) 2 : ℝ) /
          Real.sqrt ((2 * n + 3 : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have hd_pos : (0 : ℝ) < (n : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ) := by positivity
      have heq : (s : ℝ) ^ 2 / (n : ℝ) ^ 2 *
          ((Nat.choose (n + 1) 2 : ℝ) / ((2 * n + 3 : ℕ) : ℝ)) =
          ((s : ℝ) ^ 2 * (Nat.choose (n + 1) 2 : ℝ)) /
            ((n : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ)) := by ring
      rw [heq, le_div_iff₀ hd_pos]
      have h1 : (n : ℝ) ^ 3 / 8 ≤ (s : ℝ) ^ 2 * (Nat.choose (n + 1) 2 : ℝ) := by nlinarith
      have h2 : (n : ℝ) ^ 2 * ((2 * n + 3 : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by nlinarith
      nlinarith [pow_pos (by positivity : (0 : ℝ) < (n : ℝ)) 3]
    nlinarith [sq_nonneg ((1 / 7 : ℝ) -
      ((s : ℝ) / (n : ℝ)) * (Real.sqrt (Nat.choose (n + 1) 2 : ℝ) /
        Real.sqrt ((2 * n + 3 : ℕ) : ℝ)))]
  have hchoose_pos : (0 : ℝ) < Real.sqrt (Nat.choose (n + 1) 2 : ℝ) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < Nat.choose (n + 1) 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  rw [div_le_iff₀ hchoose_pos]
  calc (1 / 63 : ℝ)
      = (1 / 9 : ℝ) * (1 / 7 : ℝ) := by norm_num
    _ ≤ (1 / 9 : ℝ) * (((s : ℝ) / (n : ℝ)) * (Real.sqrt (Nat.choose (n + 1) 2 : ℝ) /
          Real.sqrt ((2 * n + 3 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_prod (by norm_num)
    _ = ((s : ℝ) / (n : ℝ)) * ((1 / 9 : ℝ) / Real.sqrt ((2 * n + 3 : ℕ) : ℝ)) *
          Real.sqrt (Nat.choose (n + 1) 2 : ℝ) := by ring
    _ ≤ (((n : ℝ) - 2 * (w : ℝ)) / (n : ℝ)) * ((Nat.choose n w : ℝ) / 2 ^ n) *
          Real.sqrt (Nat.choose (n + 1) 2 : ℝ) := by
        have hdiff_nn : 0 ≤ (n : ℝ) - 2 * (w : ℝ) := by linarith
        refine mul_le_mul_of_nonneg_right ?_ hchoose_pos.le
        exact mul_le_mul (div_le_div_of_nonneg_right hdiff_ge (by positivity))
          hratio_ge (by positivity) (by positivity)

/-- **Theorem 1**: there exists an explicit absolute constant $c > 0$ such that for every
$\lambda \in (0, 1]$, there is a simple Cayley expander $G_m$ (`hypercubeExpander m`) with
spectral expansion at most $\lambda$ and a balanced labelling `hypercubeVal m` such that for
every walk length $t \ge 2$, the symmetric $\pm 1$-valued threshold function `thresholdSign t`
satisfies
$$\mathcal{E}_{G_m, \mathrm{val}_m}(\mathrm{thresholdSign}\, t) \ge c \cdot \lambda.$$ -/
theorem theorem1_symmetric_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {lam : ℝ}, 0 < lam → lam ≤ 1 →
      ∃ m : ℕ, 2 ≤ m ∧
        (hypercubeExpander m).IsSimple ∧
        (hypercubeExpander m).spectralExpansion ≤ lam ∧
        labelMean (hypercubeVal m) = 0 ∧
        ∀ {t : ℕ}, 2 ≤ t →
          c * lam ≤ walkError (hypercubeExpander m) (hypercubeVal m) t (thresholdSign t) := by
  let α : ℝ := 1 / (63 * 4096 * Real.exp 1 ^ 2)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hden : 1 ≤ 63 * 4096 * Real.exp 1 ^ 2 := by nlinarith
    exact div_le_one_of_le₀ hden (by positivity)
  refine ⟨α / 252, by positivity, ?_⟩
  intro lam hlam0 hlam1
  set lam' := α * lam
  have hlam'_pos : 0 < lam' := mul_pos hα_pos hlam0
  have hlam'_le1 : lam' ≤ 1 := by nlinarith
  obtain ⟨m, hm2, hlb, hub⟩ := exists_hypercubeExpander hlam'_pos hlam'_le1
  have : NeZero (hypercubeDegree m) := ⟨(card_hypercubeGenerators_pos hm2).ne'⟩
  have : Nonempty (Fin (hypercubeDegree m)) := ⟨⟨0, card_hypercubeGenerators_pos hm2⟩⟩
  refine ⟨m, hm2, hypercubeExpander_isSimple m, ?_, labelMean_hypercubeVal m, ?_⟩
  · rw [spectralExpansion_hypercubeExpander hm2]
    exact hub.trans (by nlinarith)
  · intro t ht
    have hspec_m : (hypercubeExpander m).spectralExpansion ≤ hypercubeLambda m :=
      (spectralExpansion_hypercubeExpander hm2).le
    have hlam_m_pos : 0 < hypercubeLambda m := by linarith
    have hlam_m_lt : hypercubeLambda m < (1 / 63 : ℝ) / (2048 * Real.exp 1 ^ 2) := by
      have h1 : lam' < (1 / 63 : ℝ) / (2048 * Real.exp 1 ^ 2) := by
        have hden : 0 < 2048 * Real.exp 1 ^ 2 := by positivity
        have : α = (1 / 63 : ℝ) / (4096 * Real.exp 1 ^ 2) := by unfold α; ring
        have hlt2 : α < (1 / 63 : ℝ) / (2048 * Real.exp 1 ^ 2) := by
          rw [this]
          exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith [Real.exp_pos 1])
        calc lam' = α * lam := rfl
          _ ≤ α * 1 := mul_le_mul_of_nonneg_left hlam1 hα_pos.le
          _ = α := mul_one α
          _ < (1 / 63 : ℝ) / (2048 * Real.exp 1 ^ 2) := hlt2
      exact hub.trans_lt h1
    have hthm11 := theorem11_symmetric_lower_bound (hypercubeExpander m) (hypercubeVal m)
      (labelMean_hypercubeVal m) (hypercubeExpander_walk_val hm2) hspec_m
      (by norm_num : (0 : ℝ) < 1 / 63) (by norm_num : (1 / 63 : ℝ) ≤ 1)
      hlam_m_pos hlam_m_lt ht (thresholdSign t) (isSymmetric_thresholdSign t)
      (fun x => (abs_thresholdSign_eq_one t x).le)
      (abs_fourierCoeff_thresholdSign_pair_ge ht)
    have hlb2 : (α / 252) * lam ≤ ((1 / 63 : ℝ) / 2) * hypercubeLambda m := by
      have : (α / 252) * lam = ((1 / 63 : ℝ) / 2) * (lam' / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlb (by norm_num)
    exact hlb2.trans hthm11

end Theorem1

end Papers.lipics_icalp_2022_43
