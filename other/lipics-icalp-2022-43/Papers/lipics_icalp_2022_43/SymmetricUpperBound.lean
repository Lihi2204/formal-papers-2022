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

public import Papers.lipics_icalp_2022_43.WalkFramework
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 12 and Theorem 3: Tight Upper Bound for Symmetric Functions

This module proves:
- `ceil_half_le_card_validGapSets`: every $I \in \mathcal{F}_k$ has $|I| \ge \lceil k / 2 \rceil$.
- `sum_pow_gapAtNat_le`: the geometric-sum bound over $|S| = k$ for a fixed $I \in \mathcal{F}_k$.
- **Lemma 12** (`lemma12_sum_walkError_biased_le` and `lemma12_sum_walkError_balanced_le`).
- `choose_half_div_sqrt_choose_le`:
  $\binom{t-1}{\lfloor k/2 \rfloor} / \sqrt{\binom{t}{k}} \le (2e)^{k/2}$.
- **Theorem 3** (`theorem3_symmetric_upper_bound` and `theorem3_maxWalkError_le`):
  for every symmetric $f : \{\pm 1\}^t \to \{\pm 1\}$, $\mu \in (-1, 1)$, and
  $0 < \lambda < \frac{1 - |\mu|}{128 e}$,
  $\mathcal{E}_{\lambda, \mu}(f) \le \frac{124}{\sqrt{1 - |\mu|}} \lambda$.
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap
open scoped BigOperators

section Lemma12

/-- Combinatorial lower bound on the size of every valid gap set $I \in \mathcal{F}_k$:
$|I| \ge \lceil k / 2 \rceil = (k + 1) / 2$. -/
theorem ceil_half_le_card_validGapSets {k : ℕ} {I : Finset (Fin (k - 1))}
    (hI : I ∈ validGapSets k) : (k + 1) / 2 ≤ #I := by
  by_cases hk : 2 ≤ k
  · obtain ⟨h0, hlast, hpair⟩ := (mem_validGapSets_of_ge hk).mp hI
    let f : Fin ((k - 2) / 2) → Fin (k - 1) := fun r =>
      if (⟨2 * r.1 + 1, by omega⟩ : Fin (k - 1)) ∈ I then ⟨2 * r.1 + 1, by omega⟩
      else ⟨2 * r.1 + 2, by omega⟩
    have hf_mem : ∀ r : Fin ((k - 2) / 2), f r ∈ I := by
      intro r
      unfold f
      by_cases h1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (k - 1)) ∈ I
      · rw [ite_eq_left h1]; exact h1
      · rw [ite_eq_right h1]
        rcases hpair ⟨2 * r.1 + 1, by omega⟩ with ha | hb
        · exact absurd ha h1
        · exact hb
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      have hv := congrArg Fin.val heq
      unfold f at hv
      split_ifs at hv <;> simp only at hv <;> exact Fin.ext (by omega)
    have h0_not : (⟨0, by omega⟩ : Fin (k - 1)) ∉ univ.image f := by
      intro hmem
      obtain ⟨r, _, hr⟩ := mem_image.mp hmem
      have hv := congrArg Fin.val hr
      unfold f at hv
      split_ifs at hv
    have hsub : insert (⟨0, by omega⟩ : Fin (k - 1)) (univ.image f) ⊆ I := by
      intro x hx
      rcases mem_insert.mp hx with rfl | himg
      · exact h0
      · obtain ⟨r, _, rfl⟩ := mem_image.mp himg
        exact hf_mem r
    have hcard_base : 1 + (k - 2) / 2 ≤ #I := by
      calc 1 + (k - 2) / 2 = #(insert (⟨0, by omega⟩ : Fin (k - 1)) (univ.image f)) := by
            rw [card_insert_of_notMem h0_not, card_image_of_injective _ hf_inj, card_univ,
              Fintype.card_fin]; omega
        _ ≤ #I := card_le_card hsub
    by_cases hodd : k % 2 = 1
    · have hlast_not : (⟨k - 2, by omega⟩ : Fin (k - 1)) ∉
          insert (⟨0, by omega⟩ : Fin (k - 1)) (univ.image f) := by
        intro hmem
        rcases mem_insert.mp hmem with heq | himg
        · have hv := congrArg Fin.val heq; simp only at hv; omega
        · obtain ⟨r, _, hr⟩ := mem_image.mp himg
          have hv := congrArg Fin.val hr
          unfold f at hv
          split_ifs at hv <;> simp only at hv <;> omega
      have hsub2 : insert (⟨k - 2, by omega⟩ : Fin (k - 1))
          (insert (⟨0, by omega⟩ : Fin (k - 1)) (univ.image f)) ⊆ I :=
        insert_subset hlast hsub
      have hc2 := card_le_card hsub2
      rw [card_insert_of_notMem hlast_not, card_insert_of_notMem h0_not,
        card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin] at hc2
      omega
    · omega
  · rw [validGapSets_eq_empty_of_lt hk] at hI; exact absurd hI (notMem_empty _)

private lemma choose_sub_le_choose :
    ∀ (r a b : ℕ), r ≤ b → b ≤ a → Nat.choose (a - r) (b - r) ≤ Nat.choose a b
  | 0, a, b, _, _ => by simp
  | r + 1, a, b, hr, hba => by
    cases a with
    | zero => omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        calc Nat.choose ((a' + 1) - (r + 1)) ((b' + 1) - (r + 1))
            = Nat.choose (a' - r) (b' - r) := by congr 1 <;> omega
          _ ≤ Nat.choose a' b' := choose_sub_le_choose r a' b' (by omega) (by omega)
          _ ≤ Nat.choose a' b' + Nat.choose a' (b' + 1) := Nat.le_add_right _ _
          _ = Nat.choose (a' + 1) (b' + 1) := (Nat.choose_succ_succ a' b').symm

private lemma geom_sum_fin_pow_succ_le (t : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∑ d : Fin t, lam ^ (d.1 + 1) ≤ lam / (1 - lam) := by
  have h1m : 0 < 1 - lam := by linarith
  rw [le_div_iff₀ h1m, Finset.sum_mul]
  have htel : ∑ d ∈ range t, (lam ^ (d + 1) - lam ^ (d + 2)) = lam - lam ^ (t + 1) := by
    induction t with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
  have hrew : ∑ d : Fin t, lam ^ (d.1 + 1) * (1 - lam) =
      ∑ d ∈ range t, (lam ^ (d + 1) - lam ^ (d + 2)) := by
    have hterm : ∀ d : Fin t, lam ^ (d.1 + 1) * (1 - lam) =
        lam ^ (d.1 + 1) - lam ^ (d.1 + 2) := fun d => by ring
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun d => lam ^ (d + 1) - lam ^ (d + 2)) t
  rw [hrew, htel]
  linarith [pow_nonneg hlam0 (t + 1)]

/-- Key geometric-sum bound for a single gap set $I \in \mathcal{F}_k$:
$$\sum_{|S| = k} \lambda^{\sum_{i \in I} \delta_i(S)} \le
  \binom{t - 1}{\lfloor k / 2 \rfloor}
    \left(\frac{\lambda}{1 - \lambda}\right)^{\lceil k / 2 \rceil}$$
for all $0 \le \lambda \le 1 / 2$ and $k \ge 2$. -/
theorem sum_pow_gapAtNat_le {t k : ℕ} (hk : 2 ≤ k) {I : Finset (Fin (k - 1))}
    (hI : I ∈ validGapSets k) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin t)), lam ^ (∑ i ∈ I, gapAtNat S i.1) ≤
      (Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2) := by
  by_cases hkt : k ≤ t
  · have hIcard : (k + 1) / 2 ≤ #I := ceil_half_le_card_validGapSets hI
    have hIcard_le : #I ≤ k - 1 := by
      calc #I ≤ #(univ : Finset (Fin (k - 1))) := card_le_univ I
        _ = k - 1 := by simp
    let nonColl : Finset (Fin k) :=
      univ.filter fun j : Fin k =>
        j.1 = 0 ∨ ∀ h : j.1 - 1 < k - 1, (⟨j.1 - 1, h⟩ : Fin (k - 1)) ∉ I
    have hnonColl_card : #nonColl = k - #I := by
      let shiftEmb : Fin (k - 1) ↪ Fin k :=
        ⟨fun i => ⟨i.1 + 1, by omega⟩,
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hcompl : (univ : Finset (Fin k)) \ nonColl = I.map shiftEmb := by
        ext j
        simp only [mem_sdiff, mem_univ, true_and, nonColl, mem_filter, mem_map]
        push Not
        constructor
        · rintro ⟨hj0, ⟨h, hi⟩⟩
          exact ⟨⟨j.1 - 1, h⟩, hi, Fin.ext (by change (j.1 - 1) + 1 = j.1; omega)⟩
        · rintro ⟨i, hi, rfl⟩
          change i.1 + 1 ≠ 0 ∧ ∃ h : (i.1 + 1) - 1 < k - 1, (⟨(i.1 + 1) - 1, h⟩ : Fin (k - 1)) ∈ I
          exact ⟨by omega, ⟨by omega, by simpa using hi⟩⟩
      have hcard_sdiff : #((univ : Finset (Fin k)) \ nonColl) = k - #nonColl := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      rw [hcompl, card_map] at hcard_sdiff
      have hle : #nonColl ≤ k := (card_le_univ _).trans (by simp)
      omega
    have hgap_eq : ∀ (S : Finset (Fin t)) (hS : #S = k) (i : Fin (k - 1)),
        gapAtNat S i.1 =
          (S.orderEmbOfFin hS ⟨i.1 + 1, by omega⟩).1 - (S.orderEmbOfFin hS ⟨i.1, by omega⟩).1 := by
      intro S hS i
      subst hS
      rw [gapAtNat_eq_gapAt S i]
      rfl
    have hgap_pos : ∀ (S : Finset (Fin t)) (hS : #S = k) (i : Fin (k - 1)),
        0 < gapAtNat S i.1 := by
      intro S hS i
      subst hS
      rw [gapAtNat_eq_gapAt S i]
      exact gapAt_pos S i
    let cumGap (S : Finset (Fin t)) (j : Fin k) : ℕ :=
      ∑ i ∈ I.filter (fun i => i.1 < j.1), gapAtNat S i.1
    have htot_range : ∀ (S : Finset (Fin t)) (hS : #S = k) (a b : ℕ) (hb : b < k) (hab : a ≤ b),
        ∑ i ∈ (univ : Finset (Fin (k - 1))).filter (fun i => a ≤ i.1 ∧ i.1 < b),
          gapAtNat S i.1 =
          (S.orderEmbOfFin hS ⟨b, hb⟩).1 - (S.orderEmbOfFin hS ⟨a, by omega⟩).1 := by
      intro S hS a b
      induction b with
      | zero =>
        intro hb hab
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ b ihb =>
        intro hb hab
        by_cases hab' : a ≤ b
        · have hfilt : (univ : Finset (Fin (k - 1))).filter (fun i => a ≤ i.1 ∧ i.1 < b + 1) =
              insert ⟨b, by omega⟩ ((univ : Finset (Fin (k - 1))).filter
                (fun i => a ≤ i.1 ∧ i.1 < b)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          rw [hfilt, Finset.sum_insert (by simp), ihb (by omega) hab', hgap_eq S hS ⟨b, by omega⟩]
          dsimp only
          have hm1 : (S.orderEmbOfFin hS ⟨a, by omega⟩).1 ≤
              (S.orderEmbOfFin hS ⟨b, by omega⟩).1 := (S.orderEmbOfFin hS).monotone hab'
          have hm2 : (S.orderEmbOfFin hS ⟨b, by omega⟩).1 ≤
              (S.orderEmbOfFin hS ⟨b + 1, hb⟩).1 := (S.orderEmbOfFin hS).monotone (Nat.le_succ _)
          omega
        · have haeq : a = b + 1 := by omega
          subst haeq
          have hem : (univ : Finset (Fin (k - 1))).filter
              (fun i => b + 1 ≤ i.1 ∧ i.1 < b + 1) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
          rw [hem, sum_empty]; omega
    have hcum_le : ∀ (S : Finset (Fin t)) (hS : #S = k) (j : Fin k),
        cumGap S j ≤ (S.orderEmbOfFin hS j).1 := by
      intro S hS j
      calc cumGap S j
          ≤ ∑ i ∈ (univ : Finset (Fin (k - 1))).filter (fun i => 0 ≤ i.1 ∧ i.1 < j.1),
              gapAtNat S i.1 := by
            refine Finset.sum_le_sum_of_subset fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact ⟨Nat.zero_le _, hi.2⟩
        _ = (S.orderEmbOfFin hS j).1 - (S.orderEmbOfFin hS ⟨0, by omega⟩).1 :=
            htot_range S hS 0 j.1 j.2 (Nat.zero_le _)
        _ ≤ (S.orderEmbOfFin hS j).1 := Nat.sub_le _ _
    have hdiff_lt : ∀ (S : Finset (Fin t)) (hS : #S = k) (j : Fin k),
        (S.orderEmbOfFin hS j).1 - cumGap S j < t - #I := by
      intro S hS j
      have hge1 : #(I.filter (fun i => i.1 < j.1)) ≤ cumGap S j := by
        calc #(I.filter (fun i => i.1 < j.1))
            = ∑ _i ∈ I.filter (fun i => i.1 < j.1), 1 := by simp
          _ ≤ ∑ i ∈ I.filter (fun i => i.1 < j.1), gapAtNat S i.1 :=
              Finset.sum_le_sum fun i _ => hgap_pos S hS i
      have hge2 : #(I.filter (fun i => j.1 ≤ i.1)) ≤
          (S.orderEmbOfFin hS ⟨k - 1, by omega⟩).1 - (S.orderEmbOfFin hS j).1 := by
        calc #(I.filter (fun i => j.1 ≤ i.1))
            = ∑ _i ∈ I.filter (fun i => j.1 ≤ i.1), 1 := by simp
          _ ≤ ∑ i ∈ I.filter (fun i => j.1 ≤ i.1), gapAtNat S i.1 :=
              Finset.sum_le_sum fun i _ => hgap_pos S hS i
          _ ≤ ∑ i ∈ (univ : Finset (Fin (k - 1))).filter (fun i => j.1 ≤ i.1 ∧ i.1 < k - 1),
                gapAtNat S i.1 := by
              refine Finset.sum_le_sum_of_subset fun i hi => ?_
              simp only [mem_filter, mem_univ, true_and] at hi ⊢
              exact ⟨hi.2, i.isLt⟩
          _ = (S.orderEmbOfFin hS ⟨k - 1, by omega⟩).1 - (S.orderEmbOfFin hS j).1 :=
              htot_range S hS j.1 (k - 1) (by omega) (by omega)
      have hpart : #(I.filter (fun i => i.1 < j.1)) + #(I.filter (fun i => j.1 ≤ i.1)) = #I := by
        have h := Finset.card_filter_add_card_filter_not (s := I)
          (p := fun i : Fin (k - 1) => i.1 < j.1)
        simpa [not_lt] using h
      have hlast_lt : (S.orderEmbOfFin hS ⟨k - 1, by omega⟩).1 < t := (S.orderEmbOfFin hS _).2
      have hjm : (S.orderEmbOfFin hS j).1 ≤ (S.orderEmbOfFin hS ⟨k - 1, by omega⟩).1 :=
        (S.orderEmbOfFin hS).monotone (Fin.le_def.mpr (by simp; omega))
      have hcj := hcum_le S hS j
      omega
    have hstrict_nonColl : ∀ (S : Finset (Fin t)) (hS : #S = k) {j₁ j₂ : Fin k},
        j₁ ∈ nonColl → j₂ ∈ nonColl → j₁ < j₂ →
        (S.orderEmbOfFin hS j₁).1 - cumGap S j₁ <
          (S.orderEmbOfFin hS j₂).1 - cumGap S j₂ := by
      intro S hS j₁ j₂ _ hj₂ hlt
      have hj₂_pos : 0 < j₂.1 := by omega
      have hnotI : (⟨j₂.1 - 1, by omega⟩ : Fin (k - 1)) ∉ I := by
        rcases (mem_filter.mp hj₂).2 with h0 | hnot
        · omega
        · exact hnot (by omega)
      have hcum_diff : cumGap S j₂ = cumGap S j₁ +
          ∑ i ∈ I.filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1), gapAtNat S i.1 := by
        unfold cumGap
        have hdisj : Disjoint (I.filter fun i => i.1 < j₁.1)
            (I.filter fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext i; simp only [mem_union, mem_filter]; constructor
        · intro ⟨hi, hlt2⟩
          by_cases h1 : i.1 < j₁.1
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, by omega, hlt2⟩
        · rintro (⟨hi, h1⟩ | ⟨hi, _, h2⟩)
          · exact ⟨hi, lt_trans h1 hlt⟩
          · exact ⟨hi, h2⟩
      have hsub_strict : (∑ i ∈ I.filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1), gapAtNat S i.1) + 1 ≤
          ∑ i ∈ (univ : Finset (Fin (k - 1))).filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1),
            gapAtNat S i.1 := by
        have hsub : insert (⟨j₂.1 - 1, by omega⟩ : Fin (k - 1))
            (I.filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1)) ⊆
            (univ : Finset (Fin (k - 1))).filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hmem
          · simp only [mem_filter, mem_univ, true_and]; omega
          · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem).2⟩
        have hnotmem : (⟨j₂.1 - 1, by omega⟩ : Fin (k - 1)) ∉
            I.filter (fun i => j₁.1 ≤ i.1 ∧ i.1 < j₂.1) := fun h => hnotI (mem_filter.mp h).1
        have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (k - 1) => gapAtNat S i.1) hsub
        rw [Finset.sum_insert hnotmem] at hle
        have hpos' := hgap_pos S hS ⟨j₂.1 - 1, by omega⟩
        omega
      have htot := htot_range S hS j₁.1 j₂.1 j₂.2 (le_of_lt hlt)
      simp only [Fin.eta] at htot
      have hcj1 := hcum_le S hS j₁
      have hcj2 := hcum_le S hS j₂
      have hs12 : (S.orderEmbOfFin hS j₁).1 ≤ (S.orderEmbOfFin hS j₂).1 :=
        (S.orderEmbOfFin hS).monotone (le_of_lt hlt)
      omega
    let encode (S : Finset (Fin t)) (hS : #S = k) :
        (I → Fin t) × Finset (Fin (t - #I)) :=
      (fun i => ⟨gapAtNat S i.1.1 - 1, by
          have hlt := (S.orderEmbOfFin hS ⟨i.1.1 + 1, by omega⟩).2
          have heq := hgap_eq S hS i.1
          have hp := hgap_pos S hS i.1
          omega⟩,
       nonColl.image fun j => ⟨(S.orderEmbOfFin hS j).1 - cumGap S j, hdiff_lt S hS j⟩)
    have henc_inj : ∀ S₁ hS₁ S₂ hS₂, encode S₁ hS₁ = encode S₂ hS₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hgap_eq' : ∀ i : I, gapAtNat S₁ i.1.1 = gapAtNat S₂ i.1.1 := by
        intro i
        have hv := congrArg Fin.val (congrFun (congrArg Prod.fst heq) i)
        have hp1 := hgap_pos S₁ hS₁ i.1
        have hp2 := hgap_pos S₂ hS₂ i.1
        simp only [encode] at hv
        omega
      have hW_eq : (encode S₁ hS₁).2 = (encode S₂ hS₂).2 := congrArg Prod.snd heq
      have hnonColl_eq : ∀ j ∈ nonColl,
          (S₁.orderEmbOfFin hS₁ j).1 - cumGap S₁ j =
            (S₂.orderEmbOfFin hS₂ j).1 - cumGap S₂ j := by
        let f₁ : Fin #nonColl ↪o Fin (t - #I) :=
          OrderEmbedding.ofStrictMono (fun r =>
            ⟨(S₁.orderEmbOfFin hS₁ (nonColl.orderEmbOfFin rfl r)).1 -
              cumGap S₁ (nonColl.orderEmbOfFin rfl r), hdiff_lt S₁ hS₁ _⟩)
            (fun r₁ r₂ hr => hstrict_nonColl S₁ hS₁ (Finset.orderEmbOfFin_mem _ _ _)
              (Finset.orderEmbOfFin_mem _ _ _) ((nonColl.orderEmbOfFin rfl).strictMono hr))
        let f₂ : Fin #nonColl ↪o Fin (t - #I) :=
          OrderEmbedding.ofStrictMono (fun r =>
            ⟨(S₂.orderEmbOfFin hS₂ (nonColl.orderEmbOfFin rfl r)).1 -
              cumGap S₂ (nonColl.orderEmbOfFin rfl r), hdiff_lt S₂ hS₂ _⟩)
            (fun r₁ r₂ hr => hstrict_nonColl S₂ hS₂ (Finset.orderEmbOfFin_mem _ _ _)
              (Finset.orderEmbOfFin_mem _ _ _) ((nonColl.orderEmbOfFin rfl).strictMono hr))
        have hcard1 : #(encode S₁ hS₁).2 = #nonColl := by
          rw [card_image_of_injOn]
          intro a ha b hb hab
          have hv := congrArg Fin.val hab
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hv (ne_of_lt (hstrict_nonColl S₁ hS₁ ha hb hlt))
          · rfl
          · exact absurd hv.symm (ne_of_lt (hstrict_nonColl S₁ hS₁ hb ha hgt))
        have hf1_eq : f₁ = (encode S₁ hS₁).2.orderEmbOfFin hcard1 := by
          apply Finset.orderEmbOfFin_unique' hcard1
          intro r; simp only [encode, mem_image]
          exact ⟨nonColl.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
        have hcard2 : #(encode S₂ hS₂).2 = #nonColl := by rw [← hW_eq]; exact hcard1
        have hf2_eq : f₂ = (encode S₂ hS₂).2.orderEmbOfFin hcard2 := by
          apply Finset.orderEmbOfFin_unique' hcard2
          intro r; simp only [encode, mem_image]
          exact ⟨nonColl.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
        have hf_eq : f₁ = f₂ := by rw [hf1_eq, hf2_eq]; congr 1
        intro j hj
        have hj' : j ∈ Set.range (nonColl.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        obtain ⟨r, rfl⟩ := hj'
        exact congrArg (fun f : Fin #nonColl ↪o Fin (t - #I) => (f r).1) hf_eq
      have hcum_eq : ∀ j : Fin k, cumGap S₁ j = cumGap S₂ j := fun j =>
        Finset.sum_congr rfl fun i hi => hgap_eq' ⟨i, (mem_filter.mp hi).1⟩
      have hemb_eq : ∀ n : ℕ, (hn : n < k) →
          S₁.orderEmbOfFin hS₁ ⟨n, hn⟩ = S₂.orderEmbOfFin hS₂ ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero =>
          intro hn
          have h0 : (⟨0, hn⟩ : Fin k) ∈ nonColl := by simp [nonColl]
          have hne := hnonColl_eq ⟨0, hn⟩ h0
          have hc0 : cumGap S₁ ⟨0, hn⟩ = 0 := by simp [cumGap]
          have hc0' : cumGap S₂ ⟨0, hn⟩ = 0 := by simp [cumGap]
          rw [hc0, hc0'] at hne
          exact Fin.ext (by omega)
        | succ n ihn =>
          intro hn
          by_cases hI_mem : (⟨n, by omega⟩ : Fin (k - 1)) ∈ I
          · have hprev := congrArg Fin.val (ihn (by omega))
            have hg := hgap_eq' ⟨⟨n, by omega⟩, hI_mem⟩
            have hg1 := hgap_eq S₁ hS₁ ⟨n, by omega⟩
            have hg2 := hgap_eq S₂ hS₂ ⟨n, by omega⟩
            dsimp only at hg hg1 hg2
            have hm1 : (S₁.orderEmbOfFin hS₁ ⟨n, by omega⟩).1 ≤
                (S₁.orderEmbOfFin hS₁ ⟨n + 1, hn⟩).1 :=
              (S₁.orderEmbOfFin hS₁).monotone (Nat.le_succ _)
            have hm2 : (S₂.orderEmbOfFin hS₂ ⟨n, by omega⟩).1 ≤
                (S₂.orderEmbOfFin hS₂ ⟨n + 1, hn⟩).1 :=
              (S₂.orderEmbOfFin hS₂).monotone (Nat.le_succ _)
            exact Fin.ext (by omega)
          · have hnc : (⟨n + 1, hn⟩ : Fin k) ∈ nonColl := by
              simp only [nonColl, mem_filter, mem_univ, true_and]
              right; intro h; simpa using hI_mem
            have hne := hnonColl_eq ⟨n + 1, hn⟩ hnc
            have hc := hcum_eq ⟨n + 1, hn⟩
            have hl1 := hcum_le S₁ hS₁ ⟨n + 1, hn⟩
            have hl2 := hcum_le S₂ hS₂ ⟨n + 1, hn⟩
            exact Fin.ext (by omega)
      ext x
      have hmem1 : x ∈ S₁ ↔ ∃ j : Fin k, S₁.orderEmbOfFin hS₁ j = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]; rfl
      have hmem2 : x ∈ S₂ ↔ ∃ j : Fin k, S₂.orderEmbOfFin hS₂ j = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]; rfl
      rw [hmem1, hmem2]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, by rw [← hemb_eq j.1 j.2]; exact hj⟩,
             fun ⟨j, hj⟩ => ⟨j, by rw [hemb_eq j.1 j.2]; exact hj⟩⟩
    let target : Finset ((I → Fin t) × Finset (Fin (t - #I))) :=
      (univ : Finset (I → Fin t)) ×ˢ powersetCard (k - #I) (univ : Finset (Fin (t - #I)))
    let weight (p : (I → Fin t) × Finset (Fin (t - #I))) : ℝ :=
      ∏ i : I, lam ^ ((p.1 i).1 + 1)
    have hsum_le : ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        lam ^ (∑ i ∈ I, gapAtNat S i.1) ≤ ∑ p ∈ target, weight p := by
      have hrew : ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          lam ^ (∑ i ∈ I, gapAtNat S i.1) =
          ∑ S ∈ (powersetCard k (univ : Finset (Fin t))).attach,
            weight (encode S.1 (mem_powersetCard.mp S.2).2) := by
        rw [← Finset.sum_attach (powersetCard k (univ : Finset (Fin t)))]
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only [weight, encode]
        rw [← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_coe_sort I (fun i => lam ^ gapAtNat S.1 i.1)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hpos := hgap_pos S.1 (mem_powersetCard.mp S.2).2 i.1
        congr 1; omega
      rw [hrew]
      let emb : {S // S ∈ powersetCard k (univ : Finset (Fin t))} ↪
          (I → Fin t) × Finset (Fin (t - #I)) :=
        ⟨fun S => encode S.1 (mem_powersetCard.mp S.2).2,
          fun S₁ S₂ h => Subtype.ext (henc_inj S₁.1 (mem_powersetCard.mp S₁.2).2
            S₂.1 (mem_powersetCard.mp S₂.2).2 h)⟩
      have hmap_sub : (powersetCard k (univ : Finset (Fin t))).attach.map emb ⊆ target := by
        intro p hp
        obtain ⟨S, _, rfl⟩ := mem_map.mp hp
        refine mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩
        have hS := (mem_powersetCard.mp S.2).2
        rw [← hnonColl_card]
        exact card_image_of_injOn fun a ha b hb hab => by
          have hv := congrArg Fin.val hab
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd hv (ne_of_lt (hstrict_nonColl S.1 hS ha hb hlt))
          · rfl
          · exact absurd hv.symm (ne_of_lt (hstrict_nonColl S.1 hS hb ha hgt))
      calc ∑ S ∈ (powersetCard k (univ : Finset (Fin t))).attach, weight (emb S)
          = ∑ p ∈ (powersetCard k (univ : Finset (Fin t))).attach.map emb, weight p := by
            rw [Finset.sum_map]
        _ ≤ ∑ p ∈ target, weight p :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun p _ _ =>
              Finset.prod_nonneg fun _ _ => pow_nonneg hlam0 _
    have htarget_eq : ∑ p ∈ target, weight p =
        (Nat.choose (t - #I) (k - #I) : ℝ) * (∑ d : Fin t, lam ^ (d.1 + 1)) ^ #I := by
      unfold target weight
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (_ : I) (d : Fin t) => lam ^ (d.1 + 1)), Finset.prod_const,
        Finset.card_univ, Fintype.card_coe]
    have hgeom : ∑ d : Fin t, lam ^ (d.1 + 1) ≤ lam / (1 - lam) :=
      geom_sum_fin_pow_succ_le t hlam0 (by linarith)
    have hratio_le1 : lam / (1 - lam) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hratio_nn : 0 ≤ lam / (1 - lam) := div_nonneg hlam0 (by linarith)
    have hchoose_le : Nat.choose (t - #I) (k - #I) ≤ Nat.choose (t - 1) (k / 2) := by
      let r := #I - (k + 1) / 2
      have hr : r ≤ k / 2 := by omega
      have h1 : t - #I ≤ (t - 1) - r := by omega
      have h2 : k - #I = k / 2 - r := by omega
      rw [h2]
      exact (Nat.choose_le_choose _ h1).trans
        (choose_sub_le_choose r (t - 1) (k / 2) hr (by omega))
    calc ∑ S ∈ powersetCard k (univ : Finset (Fin t)), lam ^ (∑ i ∈ I, gapAtNat S i.1)
        ≤ (Nat.choose (t - #I) (k - #I) : ℝ) * (∑ d : Fin t, lam ^ (d.1 + 1)) ^ #I := by
          rw [← htarget_eq]; exact hsum_le
      _ ≤ (Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ #I := by
          refine mul_le_mul (by exact_mod_cast hchoose_le) ?_
            (pow_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hlam0 _) _)
            (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => pow_nonneg hlam0 _) hgeom _
      _ ≤ (Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_of_le_one hratio_nn hratio_le1 hIcard
  · have hempty : powersetCard k (univ : Finset (Fin t)) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp; omega
    rw [hempty, sum_empty]
    have : 0 ≤ lam / (1 - lam) := div_nonneg hlam0 (by linarith)
    positivity

variable {V D : Type*} [Fintype V] [Fintype D]

/-- **Lemma 12 (general $\mu$-biased version)**: for any regular $\lambda$-spectral expander `G`
with `G.spectralExpansion ≤ λ ≤ 1/2`, labelling `val` with $|\mu| < 1$, and $k \ge 2$,
$$\sum_{|S| = k} \mathcal{E}_{G, \mathrm{val}}(\chi_S^\mu) \le
  \left(\frac{1 + |\mu|}{1 - |\mu|}\right)^{(k-1)/2} 2^{k-1} \binom{t-1}{\lfloor k/2 \rfloor}
    \left(\frac{\lambda}{1 - \lambda}\right)^{\lceil k/2 \rceil}.$$ -/
theorem lemma12_sum_walkError_biased_le [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : |labelMean val| < 1)
    {lam : ℝ} (hlam : G.spectralExpansion ≤ lam) (hlam_half : lam ≤ 1 / 2)
    {t k : ℕ} (hk : 2 ≤ k) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
      walkError G val t (biasedChi (labelMean val) S) ≤
      ((1 + |labelMean val|) / (1 - |labelMean val|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (k - 1) * (Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  have h1m : 0 < 1 - |labelMean val| := by linarith [abs_lt.mp hμ]
  have hstep1 : ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
      walkError G val t (biasedChi (labelMean val) S) ≤
      ((1 + |labelMean val|) / (1 - |labelMean val|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
        ∑ I ∈ validGapSets k, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          lam ^ (∑ i ∈ I, gapAtNat S i.1) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : #S = k := (mem_powersetCard.mp hS).2
    have hprop := proposition7_first G val hμ hlam (by omega : 1 ≤ #S)
    refine hprop.trans_eq ?_
    subst hcard
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ => (gapAtNat_eq_gapAt S i).symm
  refine hstep1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ I ∈ validGapSets k, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        lam ^ (∑ i ∈ I, gapAtNat S i.1)
      ≤ ∑ _I ∈ validGapSets k,
          (Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2) :=
        Finset.sum_le_sum fun I hI => sum_pow_gapAtNat_le hk hI hlam0 hlam_half
    _ = (#(validGapSets k) : ℝ) *
          ((Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (k - 1) *
          ((Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_validGapSets_le k) ?_
        have : 0 ≤ lam / (1 - lam) := div_nonneg hlam0 (by linarith)
        positivity

/-- **Lemma 12 (balanced $\mu = 0$ form from [11, Lemma 4.4])**:
$$\sum_{|S| = k} \mathcal{E}_{G, \mathrm{val}}(\chi_S) \le
  2^k \binom{t-1}{\lfloor k/2 \rfloor}
    \left(\frac{\lambda}{1 - \lambda}\right)^{\lceil k/2 \rceil}.$$ -/
theorem lemma12_sum_walkError_balanced_le [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hμ : labelMean val = 0)
    {lam : ℝ} (hlam : G.spectralExpansion ≤ lam) (hlam_half : lam ≤ 1 / 2)
    {t k : ℕ} (hk : 2 ≤ k) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
      walkError G val t (chi ℝ S) ≤
      (2 : ℝ) ^ k * (Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  have h1 := lemma12_sum_walkError_biased_le (t := t) G val
    (by rw [hμ]; norm_num) hlam hlam_half hk
  have hchi : ∀ S : Finset (Fin t), biasedChi (labelMean val) S = chi ℝ S := fun S => by
    rw [hμ]; exact funext (biasedChi_zero S)
  simp_rw [hchi, hμ, abs_zero, add_zero, sub_zero, div_one, Real.one_rpow, one_mul] at h1
  refine h1.trans ?_
  have h2le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  have hnn : 0 ≤ (Nat.choose (t - 1) (k / 2) : ℝ) * (lam / (1 - lam)) ^ ((k + 1) / 2) := by
    have : 0 ≤ lam / (1 - lam) := div_nonneg hlam0 (by linarith)
    positivity
  calc (2 : ℝ) ^ (k - 1) * (Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2)
      = (2 : ℝ) ^ (k - 1) * ((Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2)) := by ring
    _ ≤ (2 : ℝ) ^ k * ((Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2)) := mul_le_mul_of_nonneg_right h2le hnn
    _ = (2 : ℝ) ^ k * (Nat.choose (t - 1) (k / 2) : ℝ) *
        (lam / (1 - lam)) ^ ((k + 1) / 2) := by ring

end Lemma12

/-! ### Elementary binomial bounds and Theorem 3 -/

section Theorem3

/-- Standard lower bound $\left(\frac{a}{b}\right)^b \le \binom{a}{b}$ for $1 \le b \le a$. -/
private lemma div_pow_le_choose {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ((a : ℝ) / (b : ℝ)) ^ b ≤ (Nat.choose a b : ℝ) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hrec : (b + 1 : ℝ) * (Nat.choose a (b + 1) : ℝ) =
          (a : ℝ) * (Nat.choose (a - 1) b : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (a - 1) b
        have ha1 : a - 1 + 1 = a := by omega
        rw [ha1] at hnat
        have hcast : (Nat.choose a (b + 1) : ℝ) * ((b : ℝ) + 1) =
            (a : ℝ) * (Nat.choose (a - 1) b : ℝ) := by
          exact_mod_cast hnat.symm
        linarith
      have hb_pos : (0 : ℝ) < (b + 1 : ℝ) := by positivity
      have hprev := ih (by omega) (by omega : b ≤ a - 1)
      have hfrac : (a : ℝ) / (b + 1 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) / (b : ℝ) := by
        rw [div_le_div_iff₀ hb_pos (by positivity)]
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
        have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hba
        nlinarith
      have hpow_le : ((a : ℝ) / (b + 1 : ℝ)) ^ b ≤ (((a - 1 : ℕ) : ℝ) / (b : ℝ)) ^ b :=
        pow_le_pow_left₀ (by positivity) hfrac b
      have hcomb : ((a : ℝ) / (b + 1 : ℝ)) ^ (b + 1) ≤
          ((a : ℝ) / (b + 1 : ℝ)) * (Nat.choose (a - 1) b : ℝ) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (hpow_le.trans hprev) (by positivity)
      calc ((a : ℝ) / ((b + 1 : ℕ) : ℝ)) ^ (b + 1)
          = ((a : ℝ) / (b + 1 : ℝ)) ^ (b + 1) := by push_cast; rfl
        _ ≤ ((a : ℝ) / (b + 1 : ℝ)) * (Nat.choose (a - 1) b : ℝ) := hcomb
        _ = (Nat.choose a (b + 1) : ℝ) := by
            rw [div_mul_eq_mul_div, ← hrec, mul_div_cancel_left₀ _ hb_pos.ne']

/-- Standard upper bound $\binom{a}{b} \le \left(\frac{e a}{b}\right)^b$ for $1 \le b$. -/
private lemma choose_le_exp_div_pow {a b : ℕ} (hb : 1 ≤ b) :
    (Nat.choose a b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have h1 : (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) ≤ (a : ℝ) ^ b := by
    have hnat : Nat.descFactorial a b = Nat.factorial b * Nat.choose a b :=
      Nat.descFactorial_eq_factorial_mul_choose a b
    have hdesc : Nat.descFactorial a b ≤ a ^ b := Nat.descFactorial_le_pow a b
    have hle : Nat.choose a b * Nat.factorial b ≤ a ^ b := by
      rw [Nat.mul_comm, ← hnat]; exact hdesc
    exact_mod_cast hle
  have hfact : ((b : ℝ) / Real.exp 1) ^ b ≤ (Nat.factorial b : ℝ) := by
    have hexp : (b : ℝ) ^ b / (Nat.factorial b : ℝ) ≤ Real.exp (b : ℝ) :=
      Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
    have hexp_eq : Real.exp (b : ℝ) = Real.exp 1 ^ b := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_eq] at hexp
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) b)]
    rw [div_le_iff₀ (by positivity)] at hexp
    linarith
  have hfact_pos : (0 : ℝ) < (Nat.factorial b : ℝ) := by positivity
  have hdiv : (Nat.choose a b : ℝ) ≤ (a : ℝ) ^ b / (Nat.factorial b : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr h1
  have hpos_rhs : 0 < ((b : ℝ) / Real.exp 1) ^ b := by positivity
  calc (Nat.choose a b : ℝ)
      ≤ (a : ℝ) ^ b / (Nat.factorial b : ℝ) := hdiv
    _ ≤ (a : ℝ) ^ b / ((b : ℝ) / Real.exp 1) ^ b :=
        div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg a) b) hpos_rhs hfact
    _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
        rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]
        congr 1; ring

/-- Key binomial ratio bound used in both Theorem 3 and Theorem 11:
for all $2 \le k \le t$,
$$\frac{\binom{t - 1}{\lfloor k / 2 \rfloor}}{\sqrt{\binom{t}{k}}} \le (2 e)^{k / 2}.$$ -/
theorem choose_half_div_sqrt_choose_le {t k : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    (Nat.choose (t - 1) (k / 2) : ℝ) / Real.sqrt (Nat.choose t k) ≤
      (2 * Real.exp 1) ^ ((k : ℝ) / 2) := by
  have ha_pos : 1 ≤ k / 2 := by omega
  have ht_pos : 1 ≤ t := by omega
  have hch_pos : (0 : ℝ) < (Nat.choose t k : ℝ) := by exact_mod_cast Nat.choose_pos hkt
  have hsq_goal : (Nat.choose (t - 1) (k / 2) : ℝ) ^ 2 / (Nat.choose t k : ℝ) ≤
      (2 * Real.exp 1) ^ k := by
    have hnum : (Nat.choose (t - 1) (k / 2) : ℝ) ≤
        (Real.exp 1 * (t : ℝ) / ((k / 2 : ℕ) : ℝ)) ^ (k / 2) := by
      calc (Nat.choose (t - 1) (k / 2) : ℝ)
          ≤ (Nat.choose t (k / 2) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le t 1)
        _ ≤ (Real.exp 1 * (t : ℝ) / ((k / 2 : ℕ) : ℝ)) ^ (k / 2) :=
            choose_le_exp_div_pow ha_pos
    have hden : ((t : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose t k : ℝ) :=
      div_pow_le_choose (by omega) hkt
    have ha_posR : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast ha_pos
    have hk_posR : (0 : ℝ) < (k : ℝ) := by positivity
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hden_pos : 0 < ((t : ℝ) / (k : ℝ)) ^ k := by positivity
    calc (Nat.choose (t - 1) (k / 2) : ℝ) ^ 2 / (Nat.choose t k : ℝ)
        ≤ ((Real.exp 1 * (t : ℝ) / ((k / 2 : ℕ) : ℝ)) ^ (k / 2)) ^ 2 /
            ((t : ℝ) / (k : ℝ)) ^ k := by
          refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hnum 2)
            hden_pos hden
      _ ≤ (2 * Real.exp 1) ^ k := by
          set a := k / 2
          by_cases heven : k = 2 * a
          · rw [← pow_mul, show a * 2 = k by omega]
            rw [div_pow, div_pow, div_div_div_eq]
            have hsimp : (Real.exp 1 * (t : ℝ)) ^ k * (k : ℝ) ^ k / ((a : ℝ) ^ k * (t : ℝ) ^ k) =
                (2 * Real.exp 1) ^ k := by
              have hka : (k : ℝ) = 2 * (a : ℝ) := by exact_mod_cast heven
              rw [hka]
              have h1 : (Real.exp 1 * (t : ℝ)) ^ k * (2 * (a : ℝ)) ^ k =
                  (2 * Real.exp 1) ^ k * ((a : ℝ) ^ k * (t : ℝ) ^ k) := by
                simp only [mul_pow]; ring
              rw [h1, mul_div_cancel_right₀ _ (by positivity)]
            exact hsimp.le
          · have hodd : k = 2 * a + 1 := by omega
            have htk : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
            rw [← pow_mul, show a * 2 = 2 * a by ring, div_pow, div_pow, div_div_div_eq]
            have hpow_t : (t : ℝ) ^ k = (t : ℝ) ^ (2 * a) * (t : ℝ) := by rw [hodd, pow_succ]
            rw [mul_pow, hpow_t]
            have hcancel : Real.exp 1 ^ (2 * a) * (t : ℝ) ^ (2 * a) * (k : ℝ) ^ k /
                ((a : ℝ) ^ (2 * a) * ((t : ℝ) ^ (2 * a) * (t : ℝ))) =
                Real.exp 1 ^ (2 * a) * ((k : ℝ) / (a : ℝ)) ^ (2 * a) * ((k : ℝ) / (t : ℝ)) := by
              have hkt' : (k : ℝ) ^ k = (k : ℝ) ^ (2 * a) * (k : ℝ) := by rw [hodd, pow_succ]
              rw [hkt', div_pow]
              field_simp
            rw [hcancel]
            have hkt1 : (k : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_posR).mpr htk
            have hratio : ((k : ℝ) / (a : ℝ)) ^ (2 * a) ≤ 2 ^ (2 * a) * Real.exp 1 := by
              have hka : (k : ℝ) / (a : ℝ) = 2 * (1 + 1 / (2 * (a : ℝ))) := by
                have hk_eq : (k : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hodd
                rw [hk_eq]; field_simp
              rw [hka, mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc (1 + 1 / (2 * (a : ℝ))) ^ (2 * a)
                  ≤ (Real.exp (1 / (2 * (a : ℝ)))) ^ (2 * a) := by
                    refine pow_le_pow_left₀ (by positivity) ?_ _
                    linarith [Real.add_one_le_exp (1 / (2 * (a : ℝ)))]
                _ = Real.exp ((2 * a : ℕ) * (1 / (2 * (a : ℝ)))) := (Real.exp_nat_mul _ _).symm
                _ = Real.exp 1 := by congr 1; push_cast; field_simp
            calc Real.exp 1 ^ (2 * a) * ((k : ℝ) / (a : ℝ)) ^ (2 * a) * ((k : ℝ) / (t : ℝ))
                ≤ Real.exp 1 ^ (2 * a) * (2 ^ (2 * a) * Real.exp 1) * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hkt1
                    (by positivity) (by positivity)
              _ ≤ (2 * Real.exp 1) ^ (2 * a + 1) := by
                  rw [pow_succ, mul_pow]
                  have : 0 ≤ Real.exp 1 ^ (2 * a) * 2 ^ (2 * a) * Real.exp 1 := by positivity
                  linarith
              _ = (2 * Real.exp 1) ^ k := by rw [hodd]
  have hsqrt := Real.sqrt_le_sqrt hsq_goal
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt
  refine hsqrt.trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

variable {V D : Type*} [Fintype V] [Fintype D]

/-- **Theorem 3 (pointwise expander form)**: for every symmetric function
$f : \{\pm 1\}^t \to \{\pm 1\}$ (more generally, $|f(x)| \le 1$), every regular
$\lambda$-spectral expander `G` (`G.spectralExpansion ≤ λ`), every labelling `val` with
$\mu = \mathbf{E}[\mathrm{val}(V)] \in (-1, 1)$, and every $0 < \lambda < \frac{1 - |\mu|}{128 e}$,
$$\mathcal{E}_{G, \mathrm{val}}(f) \le \frac{124}{\sqrt{1 - |\mu|}} \cdot \lambda.$$ -/
theorem theorem3_symmetric_upper_bound [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool)
    (hμ : |labelMean val| < 1)
    {lam : ℝ} (hlam : G.spectralExpansion ≤ lam)
    (hlam_pos : 0 < lam) (hlam_lt : lam < (1 - |labelMean val|) / (128 * Real.exp 1))
    {t : ℕ} (f : (Fin t → Bool) → ℝ) (hsym : IsSymmetric f) (hbound : ∀ x, |f x| ≤ 1) :
    walkError G val t f ≤ (124 / Real.sqrt (1 - |labelMean val|)) * lam := by
  set μ := labelMean val
  have h1m : 0 < 1 - |μ| := by linarith [abs_lt.mp hμ]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlam_half : lam ≤ 1 / 2 := by
    have h1 : (1 - |μ|) / (128 * Real.exp 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg μ]
    exact (hlam_lt.le).trans h1
  have hlem4 := lemma4_walkError_le_sum_biasedFourier G val hμ t f
  have hpart : ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
      |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) =
      ∑ k ∈ Icc 2 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) := by
    have h1 : ∑ S ∈ (univ : Finset (Finset (Fin t))).erase ∅,
        |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) =
        ∑ k ∈ Icc 1 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext S
        simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
          subset_univ, true_and]
        constructor
        · intro hne
          refine ⟨#S, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), ?_⟩, rfl⟩
          exact (card_le_univ S).trans (by simp)
        · rintro ⟨k, ⟨hk1, _⟩, hcard⟩
          intro hempty; subst hempty; simp at hcard; omega
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    rw [h1]
    by_cases ht1 : 1 ≤ t
    · have hIcc : Icc 1 t = insert 1 (Icc 2 t) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hzero1 : ∑ S ∈ powersetCard 1 (univ : Finset (Fin t)),
          |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [walkError_biasedChi_card_one G val hμ (mem_powersetCard.mp hS).2, mul_zero]
      rw [hzero1, zero_add]
    · have h0 : t = 0 := by omega
      subst h0
      simp
  set x := lam / (1 - |μ|)
  have hx_lt : x < 1 / (128 * Real.exp 1) := by
    unfold x
    rw [div_lt_div_iff₀ h1m (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 128 * Real.exp 1)).mp hlam_lt
    linarith
  have hx_pos : 0 < x := div_pos hlam_pos h1m
  have hlevel : ∀ k ∈ Icc 2 t,
      ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) ≤
      (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) * (1 / 2 : ℝ) ^ (k - 2) := by
    intro k hk_mem
    obtain ⟨hk2, hkt⟩ := mem_Icc.mp hk_mem
    have hcoeff : ∀ S ∈ powersetCard k (univ : Finset (Fin t)),
        |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) ≤
        (1 / Real.sqrt (Nat.choose t k)) * walkError G val t (biasedChi μ S) := by
      intro S hS
      refine mul_le_mul_of_nonneg_right ?_ (walkError_nonneg _ _ _ _)
      have h := hsym.abs_biasedFourierCoeff_le_inv_sqrt_choose hμ hbound S
      rwa [Fintype.card_fin, (mem_powersetCard.mp hS).2] at h
    have hsum_step := (Finset.sum_le_sum hcoeff).trans_eq (Finset.mul_sum _ _ _).symm
    have hlem12 := lemma12_sum_walkError_biased_le (t := t) G val hμ hlam hlam_half hk2
    have hbin := choose_half_div_sqrt_choose_le hk2 hkt
    have hratio_le : (lam / (1 - lam)) ^ ((k + 1) / 2) ≤ (2 * lam) ^ ((k : ℝ) / 2) := by
      have h2lam : lam / (1 - lam) ≤ 2 * lam := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h2lam1 : 2 * lam ≤ 1 := by linarith
      have hceil : ((k : ℝ) / 2) ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
        have : k ≤ 2 * ((k + 1) / 2) := by omega
        have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      calc (lam / (1 - lam)) ^ ((k + 1) / 2)
          ≤ (2 * lam) ^ ((k + 1) / 2) :=
            pow_le_pow_left₀ (div_nonneg hlam_pos.le (by linarith)) h2lam _
        _ = (2 * lam) ^ (((k + 1) / 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 * lam) ^ ((k : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge (by positivity) h2lam1 hceil
    have hmu_le : ((1 + |μ|) / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤
        (2 / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by linarith [abs_lt.mp hμ]) h1m.le
    have hcombine : (1 / Real.sqrt (Nat.choose t k)) *
        (((1 + |μ|) / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (k - 1) * (Nat.choose (t - 1) (k / 2) : ℝ) *
          (lam / (1 - lam)) ^ ((k + 1) / 2)) ≤
        (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) *
          (1 / 2 : ℝ) ^ (k - 2) := by
      have hrearr : (1 / Real.sqrt (Nat.choose t k)) *
          (((1 + |μ|) / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (k - 1) * (Nat.choose (t - 1) (k / 2) : ℝ) *
            (lam / (1 - lam)) ^ ((k + 1) / 2)) =
          ((Nat.choose (t - 1) (k / 2) : ℝ) / Real.sqrt (Nat.choose t k)) *
            ((1 + |μ|) / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (k - 1) * (lam / (1 - lam)) ^ ((k + 1) / 2) := by ring
      rw [hrearr]
      have h1 : ((Nat.choose (t - 1) (k / 2) : ℝ) / Real.sqrt (Nat.choose t k)) *
          ((1 + |μ|) / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (k - 1) * (lam / (1 - lam)) ^ ((k + 1) / 2) ≤
          (2 * Real.exp 1) ^ ((k : ℝ) / 2) *
          (2 / (1 - |μ|)) ^ (((k - 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (k - 1) * (2 * lam) ^ ((k : ℝ) / 2) := by
        have hlam_ratio_nn : 0 ≤ lam / (1 - lam) := div_nonneg hlam_pos.le (by linarith)
        refine mul_le_mul (mul_le_mul (mul_le_mul hbin hmu_le (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)) hratio_le (by positivity) (by positivity)
      refine h1.trans ?_
      set m : ℕ := k - 2
      have hk_eq : k = m + 2 := by omega
      have hk1_eq : k - 1 = m + 1 := by omega
      rw [hk1_eq, hk_eq]
      have h32x : 32 * Real.exp 1 * x ≤ 1 / 4 := by
        have hpos : (0 : ℝ) < 128 * Real.exp 1 := by positivity
        have hlt := (lt_div_iff₀ hpos).mp hx_lt
        linarith
      have hpow_id : (2 * Real.exp 1) ^ (((m + 2 : ℕ) : ℝ) / 2) *
          (2 / (1 - |μ|)) ^ (((m + 1 : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (m + 1) * (2 * lam) ^ (((m + 2 : ℕ) : ℝ) / 2) =
          (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) *
            (32 * Real.exp 1 * x) ^ ((m : ℝ) / 2) := by
        have hsq2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
        have hsq1m : Real.sqrt (1 - |μ|) = (1 - |μ|) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        rw [hsq2, hsq1m]
        have hlam_eq : lam = x * (1 - |μ|) := by unfold x; field_simp
        rw [hlam_eq]
        have hm2 : (((m + 2 : ℕ) : ℝ) / 2) = (m : ℝ) / 2 + 1 := by push_cast; ring
        have hm1 : (((m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
        rw [hm2, hm1,
          Real.mul_rpow (by norm_num) (Real.exp_pos 1).le,
          Real.div_rpow (by norm_num) h1m.le,
          Real.mul_rpow (by norm_num) (mul_nonneg hx_pos.le h1m.le),
          Real.mul_rpow hx_pos.le h1m.le,
          Real.mul_rpow (by positivity) hx_pos.le,
          Real.mul_rpow (by norm_num) (Real.exp_pos 1).le]
        have h32 : (32 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 5 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [h32,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
          Real.rpow_add (Real.exp_pos 1), Real.rpow_one,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_add h1m,
          Real.rpow_add hx_pos, Real.rpow_one,
          Real.rpow_add h1m, Real.rpow_one]
        have h2m : (2 : ℝ) ^ (m + 1) = 2 * ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
          rw [pow_succ', ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 2; push_cast; ring
        rw [h2m]
        have h1m_ne : (1 - |μ|) ^ ((m : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1m _)
        have h1m_half_ne : (1 - |μ|) ^ ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1m _)
        field_simp
        ring
      rw [hpow_id]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (32 * Real.exp 1 * x) ^ ((m : ℝ) / 2)
          ≤ (1 / 4 : ℝ) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h32x (by positivity)
        _ = (1 / 2 : ℝ) ^ m := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
            congr 1; push_cast; ring
    exact hsum_step.trans ((mul_le_mul_of_nonneg_left hlem12 (by positivity)).trans hcombine)
  have hgeom_sum : ∑ k ∈ Icc 2 t, (1 / 2 : ℝ) ^ (k - 2) ≤ 2 := by
    by_cases ht2 : 2 ≤ t
    · have hrew : ∑ k ∈ Icc 2 t, (1 / 2 : ℝ) ^ (k - 2) =
          ∑ m ∈ range (t - 1), (1 / 2 : ℝ) ^ m := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
        · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
        · intro m hm; simp only [mem_range] at hm
          exact ⟨m + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hrew]
      have hgs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (t - 1)
      rw [hgs]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (t - 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (t - 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (t - 1) := by ring
      linarith
    · have hempty : Icc 2 t = ∅ := by
        ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hempty, sum_empty]; norm_num
  have hconst_bound : 16 * Real.sqrt 2 * Real.exp 1 ≤ 124 := by
    have hsq2 : Real.sqrt 2 ≤ 1.5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos 1]
  calc walkError G val t f
      ≤ ∑ k ∈ Icc 2 t, ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
          |biasedFourierCoeff μ f S| * walkError G val t (biasedChi μ S) := by
        rw [← hpart]; exact hlem4
    _ ≤ ∑ k ∈ Icc 2 t, (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) *
          (1 / 2 : ℝ) ^ (k - 2) := Finset.sum_le_sum hlevel
    _ = (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) *
          ∑ k ∈ Icc 2 t, (1 / 2 : ℝ) ^ (k - 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * Real.sqrt 2 * Real.exp 1 * (lam / Real.sqrt (1 - |μ|))) * 2 :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = (16 * Real.sqrt 2 * Real.exp 1) * (lam / Real.sqrt (1 - |μ|)) := by ring
    _ ≤ 124 * (lam / Real.sqrt (1 - |μ|)) :=
        mul_le_mul_of_nonneg_right hconst_bound (by positivity)
    _ = (124 / Real.sqrt (1 - |μ|)) * lam := by ring

/-- The uniform supremum distinguishability error $\mathcal{E}_{\lambda, \mu}(f)$ over all finite
regular $\lambda$-spectral expanders (on `Fin n` with degree `d`) and labellings of mean $\mu$. -/
@[expose] noncomputable def maxWalkError (lam μ : ℝ) {t : ℕ} (f : (Fin t → Bool) → ℝ) : ℝ :=
  sSup {e : ℝ | ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
    (G : RotationMap (Fin n) (Fin d)) (val : Fin n → Bool),
    G.spectralExpansion ≤ lam ∧ labelMean val = μ ∧ e = walkError G val t f}

/-- **Theorem 3 (supremum form $\mathcal{E}_{\lambda, \mu}(f)$)**: for every symmetric function
$f : \{\pm 1\}^t \to \{\pm 1\}$, all $\mu \in (-1, 1)$, and $0 < \lambda < \frac{1 - |\mu|}{128 e}$,
$$\mathcal{E}_{\lambda, \mu}(f) \le \frac{124}{\sqrt{1 - |\mu|}} \cdot \lambda.$$ -/
theorem theorem3_maxWalkError_le {μ lam : ℝ} (hμ : |μ| < 1)
    (hlam_pos : 0 < lam) (hlam_lt : lam < (1 - |μ|) / (128 * Real.exp 1))
    {t : ℕ} (f : (Fin t → Bool) → ℝ) (hsym : IsSymmetric f) (hbound : ∀ x, |f x| ≤ 1) :
    maxWalkError lam μ f ≤ (124 / Real.sqrt (1 - |μ|)) * lam := by
  unfold maxWalkError
  refine Real.sSup_le ?_ (by positivity)
  rintro e ⟨n, d, hn, hd, G, val, hspec, hmean, rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn.ne⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd.ne⟩⟩
  rw [← hmean] at hμ hlam_lt ⊢
  exact theorem3_symmetric_upper_bound G val hμ hspec hlam_pos hlam_lt f hsym hbound

end Theorem3

end Papers.lipics_icalp_2022_43
