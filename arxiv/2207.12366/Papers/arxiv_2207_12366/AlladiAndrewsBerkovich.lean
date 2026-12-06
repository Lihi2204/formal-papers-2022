module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichDefs
public import Papers.arxiv_2207_12366.AlladiAndrewsBerkovichCode

/-!
# The Alladi–Andrews–Berkovich Identity for $(5, 2)$-Regular Partitions

Combinatorial side of Section 5 (`\label{theo:AAB}`, lines 424–437) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`
(`main.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_12366.aabCodeEquivPair`: explicit bijection between valid code pairs
  `IsAABCode n` and repaired Alladi–Andrews–Berkovich pairs `aabPairs n`.
- `Papers.arxiv_2207_12366.aabPairsSeries`: ordinary generating series of `aabPairs n`.
- `Papers.arxiv_2207_12366.card_regularPartitions_five_two_eq_aab`: main identity
  `(regularPartitions n 5 2).card = (aabPairs n).card` for every `n : ℕ`.
- `Papers.arxiv_2207_12366.regularPartitionsSeries_five_two_eq_aabPairsSeries`: generating-series
  equality `regularPartitionsSeries R 5 2 = aabPairsSeries R` over any semiring `R`.
- `Papers.arxiv_2207_12366.aab_no_gap_false_at_twenty`: counterexample at `n = 20` showing the
  pairwise gap `≥ 20` on `ν` cannot be omitted.
- `Papers.arxiv_2207_12366.aab_witness_ten`: explicit non-vacuity witness at `n = 10`.

## Formalization Notes

See `README.md#formalization-notes` and `AlladiAndrewsBerkovichDefs`: the verbatim lower bound
`20 + 10 L(μ) - χ(1 ∈ μ)` fails at `n = 10` (`aab_verbatim_false_at_ten`), and omitting the
pairwise gap `≥ 20` on `ν` fails at `n = 20` (`aab_no_gap_false_at_twenty`).
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open PowerSeries (X)
open scoped PowerSeries

private theorem tri_zero_eq : tri 0 = 0 := rfl
private theorem tri_succ_eq (r : ℕ) : tri (r + 1) = tri r + r := rfl

/-! ### Level-Shift and Gap-Shift Correspondences for `IsAABCode n ↔ aabPairs n` -/

private def msToKt (off : ℕ) : List (ℕ × Fin 10) → List (ℕ × Fin 10)
  | [] => []
  | a :: t => (a.1 + off, a.2) :: msToKt (off + 1) t

private def ktToMs (off : ℕ) : List (ℕ × Fin 10) → List (ℕ × Fin 10)
  | [] => []
  | a :: t => (a.1 - off, a.2) :: ktToMs (off + 1) t

private theorem msToKt_length (off : ℕ) :
    ∀ ms : List (ℕ × Fin 10), (msToKt off ms).length = ms.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (msToKt_length (off + 1) t)

private theorem ktToMs_length (off : ℕ) :
    ∀ kt : List (ℕ × Fin 10), (ktToMs off kt).length = kt.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (ktToMs_length (off + 1) t)

private theorem ktToMs_msToKt (off : ℕ) :
    ∀ ms : List (ℕ × Fin 10), ktToMs off (msToKt off ms) = ms
  | [] => rfl
  | a :: t => by simp [msToKt, ktToMs, ktToMs_msToKt (off + 1) t]

private theorem msToKt_ktToMs (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.Pairwise aabLevelStep → (∀ a ∈ kt, off ≤ a.1) →
      msToKt off (ktToMs off kt) = kt
  | [], _, _ => rfl
  | a :: t, hpw, hle => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    have ha := hle a List.mem_cons_self
    have hle' : ∀ b ∈ t, off + 1 ≤ b.1 := fun b hb ↦ by
      have hab := hat b hb
      rw [aabLevelStep_def] at hab
      rcases hab with h1 | ⟨h1, _⟩ <;> omega
    simp only [ktToMs, msToKt, Nat.sub_add_cancel ha, msToKt_ktToMs (off + 1) ht hle']

private theorem msToKt_isChain (off : ℕ) :
    ∀ {ms : List (ℕ × Fin 10)}, ms.IsChain msStep → (msToKt off ms).IsChain aabLevelStep
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have hab := hc.1
    rw [msStep_def] at hab
    simp only [msToKt, List.isChain_cons_cons]
    refine ⟨?_, msToKt_isChain (off + 1) hc.2⟩
    rw [aabLevelStep_def]
    rcases hab with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h2⟩

private theorem ktToMs_isChain (off : ℕ) :
    ∀ {kt : List (ℕ × Fin 10)}, kt.IsChain aabLevelStep → (∀ a ∈ kt, off ≤ a.1) →
      (ktToMs off kt).IsChain msStep
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: t, hc, hle => by
    have hpw := List.pairwise_cons.mp ((isChain_iff_pairwise_of_trans aabLevelStep
      aabLevelStep_trans (a :: b :: t)).mp hc)
    rw [List.isChain_cons_cons] at hc
    have ha := hle a List.mem_cons_self
    have hle' : ∀ x ∈ b :: t, off + 1 ≤ x.1 := fun x hx ↦ by
      have hax := hpw.1 x hx
      rw [aabLevelStep_def] at hax
      rcases hax with h1 | ⟨h1, _⟩ <;> omega
    have hb := hle' b List.mem_cons_self
    have hab := hc.1
    rw [aabLevelStep_def] at hab
    simp only [ktToMs, List.isChain_cons_cons]
    refine ⟨?_, ktToMs_isChain (off + 1) hc.2 hle'⟩
    rw [msStep_def]
    rcases hab with h1 | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h2⟩

private theorem msToKt_valid (off : ℕ) (hoff : 1 ≤ off) :
    ∀ {ms : List (ℕ × Fin 10)}, ms.Pairwise msStep →
      (off = 1 → match ms.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) →
      ∀ x ∈ msToKt off ms, if aabIsPrimary x.2 then 1 ≤ x.1 else 2 ≤ x.1
  | [], _, _, _, hx => by simp [msToKt] at hx
  | a :: t, hpw, hhead, x, hx => by
    rw [msToKt] at hx; rcases List.mem_cons.mp hx with rfl | hx'
    · dsimp only
      split_ifs with hp
      · omega
      · by_cases hoff1 : off = 1
        · have ha0 : a.1 ≠ 0 := fun h0 ↦ by
            have := hhead hoff1; simp [h0, hp] at this
          omega
        · omega
    · exact msToKt_valid (off + 1) (by omega) (List.pairwise_cons.mp hpw).2
        (fun h ↦ absurd h (by omega)) x hx'

private theorem ms_small_col_ge_one {ms : List (ℕ × Fin 10)} (hpw : ms.Pairwise msStep)
    (hhead : match ms.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) :
    ∀ a ∈ ms, (a.2.1 = 0 ∨ a.2.1 = 1 ∨ a.2.1 = 2) → 1 ≤ a.1 := by
  cases ms with
  | nil => simp
  | cons h t =>
    intro a ha hsm
    rcases List.mem_cons.mp ha with rfl | ha'
    · by_contra h0; have ha0 : a.1 = 0 := by omega
      have hp : aabIsPrimary a.2 = true := hhead ha0
      rcases a with ⟨_, ⟨at', hat'⟩⟩; dsimp only at hsm hp
      interval_cases at' <;> simp at hsm <;> simp [aabIsPrimary_def] at hp
    · obtain ⟨hat, _⟩ := List.pairwise_cons.mp hpw
      have hha := hat a ha'
      rw [msStep_def] at hha
      rcases hha with hlt | ⟨_, h2⟩
      · omega
      · by_contra h0; have hh0 : h.1 = 0 := by omega
        have hp : aabIsPrimary h.2 = true := hhead hh0
        simp only [hp, ↓reduceIte] at h2
        have hle : h.2.1 ≤ a.2.1 := h2
        have ha3 : a.2.1 < 3 := by rcases hsm with hsm | hsm | hsm <;> omega
        have hh3 : 3 ≤ h.2.1 := by
          rcases h with ⟨_, ⟨ht, hht⟩⟩; dsimp only at hp ⊢
          interval_cases ht <;> simp [aabIsPrimary_def] at hp <;> decide
        omega

private theorem sum_ofAABLevelColor_msToKt :
    ∀ (o : ℕ) (ms : List (ℕ × Fin 10)),
      (∀ a ∈ ms, (a.2.1 = 0 ∨ a.2.1 = 1 ∨ a.2.1 = 2) → 1 ≤ a.1) →
      ((msToKt (1 + o) ms).map (fun x ↦ (ofAABLevelColor x).1)).sum =
        msWt ms + 5 * o * ms.length + 5 * tri ms.length
  | _, [], _ => by simp only [msToKt, List.map_nil, List.sum_nil, msWt_nil, List.length_nil,
      tri_zero_eq]; ring
  | o, a :: t, hpos => by
    have ha := hpos a List.mem_cons_self
    have ih := sum_ofAABLevelColor_msToKt (o + 1) t fun b hb ↦ hpos b (List.mem_cons_of_mem _ hb)
    simp only [msToKt, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [show 1 + (o + 1) = 1 + o + 1 by omega] at ih
    rw [msWt_cons, tri_succ_eq, show a.1 + (1 + o) = a.1 + o + 1 by omega,
      msAtomWt_shift a.1 o a.2 ha, ih]
    ring

private def dsToNu (off : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: t => (5 * d + off) :: dsToNu (off + 20) t

private def nuToDs (off : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t => ((v - off) / 5) :: nuToDs (off + 20) t

private theorem dsToNu_length (off : ℕ) : ∀ ds : List ℕ, (dsToNu off ds).length = ds.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (dsToNu_length (off + 20) t)

private theorem nuToDs_length (off : ℕ) : ∀ νl : List ℕ, (nuToDs off νl).length = νl.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (nuToDs_length (off + 20) t)

private theorem dsToNu_sum : ∀ (off : ℕ) (ds : List ℕ),
    (dsToNu off ds).sum = 5 * ds.sum + ds.length * off + 20 * tri ds.length
  | _, [] => by simp only [dsToNu, List.sum_nil, List.length_nil, tri_zero_eq]; ring
  | off, d :: t => by
    simp only [dsToNu, List.sum_cons, List.length_cons]
    rw [tri_succ_eq, dsToNu_sum (off + 20) t]; ring

private theorem dsToNu_props (base : ℕ) (hbase : 1 ≤ base) :
    ∀ (off : ℕ) (ds : List ℕ), base ≤ off → 5 ∣ off → ds.Pairwise (· ≤ ·) →
      (∀ v ∈ dsToNu off ds, 0 < v ∧ 5 ∣ v ∧ base ≤ v) ∧
        (dsToNu off ds).IsChain (fun a b ↦ a + 20 ≤ b) ∧
        (dsToNu off ds).Pairwise (· < ·)
  | _, [], _, _, _ => ⟨by simp [dsToNu], List.IsChain.nil, List.Pairwise.nil⟩
  | off, d :: t, hbo, hdvd, hpw => by
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hpw
    have hrec := dsToNu_props base hbase (off + 20) t (by omega) (dvd_add hdvd ⟨4, rfl⟩) ht
    have hge : ∀ v ∈ dsToNu (off + 20) t, 5 * d + off + 20 ≤ v := by
      cases t with
      | nil => simp [dsToNu]
      | cons d₂ t₂ =>
        have hd₂ := hat d₂ List.mem_cons_self
        intro v hv
        have hch := (isChain_iff_pairwise_of_trans _ (fun h1 h2 ↦ by omega) _).mp hrec.2.1
        rw [dsToNu] at hv; rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · have := (List.pairwise_cons.mp hch).1 v hv'; omega
    refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
    · rw [dsToNu] at hv; rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨by omega, dvd_add ⟨d, rfl⟩ hdvd, by omega⟩
      · exact hrec.1 v hv'
    · cases t with
      | nil => simp [dsToNu]
      | cons d₂ t₂ =>
        have hd₂ := hat d₂ List.mem_cons_self
        simp only [dsToNu, List.isChain_cons_cons] at hrec ⊢
        exact ⟨by omega, hrec.2.1⟩
    · simp only [dsToNu, List.pairwise_cons]
      exact ⟨fun v hv ↦ by have := hge v hv; omega, hrec.2.2⟩

private theorem dsToNu_ge_of_one_le :
    ∀ {off₀ off : ℕ} {ds : List ℕ}, off₀ ≤ off → (∀ d ∈ ds, 1 ≤ d) →
      ∀ v ∈ dsToNu off ds, 5 + off₀ ≤ v
  | _, _, [], _, _, _, hv => by simp [dsToNu] at hv
  | off₀, off, d :: t, hle, hpos, v, hv => by
    rw [dsToNu] at hv; rcases List.mem_cons.mp hv with rfl | hv'
    · have := hpos d List.mem_cons_self; omega
    · exact dsToNu_ge_of_one_le (by omega) (fun u hu ↦ hpos u (List.mem_cons_of_mem _ hu)) v hv'

private theorem nuToDs_dsToNu (off : ℕ) :
    ∀ ds : List ℕ, nuToDs off (dsToNu off ds) = ds
  | [] => rfl
  | d :: t => by
    simp only [dsToNu, nuToDs, show 5 * d + off - off = 5 * d by omega,
      show 5 * d / 5 = d by omega, nuToDs_dsToNu (off + 20) t]

private theorem nuToDs_props (off : ℕ) (hoff : 5 ∣ off) :
    ∀ {ν : List ℕ}, ν.IsChain (fun a b ↦ a + 20 ≤ b) → (∀ v ∈ ν, 5 ∣ v ∧ off ≤ v) →
      (nuToDs off ν).Pairwise (· ≤ ·) ∧ dsToNu off (nuToDs off ν) = ν
  | [], _, _ => ⟨List.Pairwise.nil, rfl⟩
  | [v], _, hv => by
    have hv' := hv v List.mem_cons_self
    obtain ⟨k, hk⟩ := hv'.1; obtain ⟨q, hq⟩ := hoff
    have hdiv : 5 * ((v - off) / 5) + off = v := by omega
    exact ⟨List.pairwise_singleton _ _, by simp [nuToDs, dsToNu, hdiv]⟩
  | v₁ :: v₂ :: rest, hc, hv => by
    have hpw_all := List.pairwise_cons.mp ((isChain_iff_pairwise_of_trans _
      (fun h1 h2 ↦ by omega) (v₁ :: v₂ :: rest)).mp hc)
    rw [List.isChain_cons_cons] at hc
    have hv1 := hv v₁ List.mem_cons_self
    have hv' : ∀ v ∈ v₂ :: rest, 5 ∣ v ∧ off + 20 ≤ v := fun v hvm ↦
      ⟨(hv v (List.mem_cons_of_mem _ hvm)).1, by have := hpw_all.1 v hvm; omega⟩
    have ih := nuToDs_props (off + 20) (dvd_add hoff ⟨4, rfl⟩) hc.2 hv'
    have hdiv : 5 * ((v₁ - off) / 5) + off = v₁ := by
      obtain ⟨k, hk⟩ := hv1.1; obtain ⟨q, hq⟩ := hoff; omega
    have hstep : (v₁ - off) / 5 ≤ (v₂ - (off + 20)) / 5 := by
      have hv2 := hv' v₂ List.mem_cons_self
      obtain ⟨k₁, hk₁⟩ := hv1.1; obtain ⟨k₂, hk₂⟩ := hv2.1; obtain ⟨q, hq⟩ := hoff
      omega
    have htrans : ∀ d ∈ nuToDs (off + 20) (v₂ :: rest), (v₁ - off) / 5 ≤ d := by
      intro d hd; simp only [nuToDs, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact hstep
      · exact le_trans hstep ((List.pairwise_cons.mp ih.1).1 d hd')
    refine ⟨List.pairwise_cons.mpr ⟨htrans, ih.1⟩, ?_⟩
    simp only [nuToDs, dsToNu, hdiv]
    exact congrArg (v₁ :: ·) ih.2

private theorem nuToDs_ge_one :
    ∀ (off : ℕ) {ν : List ℕ}, ν.IsChain (fun a b ↦ a + 20 ≤ b) → (∀ v ∈ ν, off + 5 ≤ v) →
      ∀ d ∈ nuToDs off ν, 1 ≤ d
  | _, [], _, _, _, hd => by simp [nuToDs] at hd
  | off, v :: t, hc, hv, d, hd => by
    simp only [nuToDs, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · have := hv v List.mem_cons_self; omega
    · have hpw := List.pairwise_cons.mp ((isChain_iff_pairwise_of_trans _
          (fun h1 h2 ↦ by omega) _).mp hc)
      have hct : t.IsChain (fun a b ↦ a + 20 ≤ b) := by
        cases t with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hc).2
      exact nuToDs_ge_one (off + 20) hct (fun u hu ↦ by
        have := hv v List.mem_cons_self; have := hpw.1 u hu; omega) d hd'

private theorem one_mem_parts_of_ms_iff {m : ℕ} (μ : {μ : Partition m × Finset ℕ //
    IsDistinctOverpartition μ}) (ms : List (ℕ × Fin 10))
    (hpl : (distinctOverpartEquivList m μ).1 = (msToKt 1 ms).map ofAABLevelColor)
    (hpw : ms.Pairwise msStep)
    (hhead : match ms.head? with | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True) :
    1 ∈ μ.1.1.parts ↔ ms.head? = some (0, ⟨3, by decide⟩) := by
  have h1_mem : 1 ∈ μ.1.1.parts ↔ ∃ b, (1, b) ∈ (distinctOverpartEquivList m μ).1 := by
    simp only [distinctOverpartEquivList_apply_val, List.mem_map, Multiset.mem_sort]
    exact ⟨fun h1 ↦ ⟨decide (1 ∈ μ.1.2), 1, h1, rfl⟩,
      fun ⟨_, j, hj, hji⟩ ↦ (Prod.mk.inj hji).1 ▸ hj⟩
  rw [h1_mem, hpl]
  cases ms with
  | nil => simp [msToKt]
  | cons h t =>
    simp only [msToKt, List.map_cons, List.head?_cons, Option.some.injEq]
    constructor
    · rintro ⟨b, hm⟩
      have hkt_pw : (msToKt 1 (h :: t)).Pairwise aabLevelStep :=
        (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp
          (msToKt_isChain 1 ((isChain_iff_pairwise_of_trans msStep msStep_trans _).mpr hpw))
      have hval := msToKt_valid 1 le_rfl hpw (fun _ ↦ hhead)
      have hpl_pw : ((msToKt 1 (h :: t)).map ofAABLevelColor).Pairwise (fun u v ↦ u.1 < v.1) :=
        List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
          fst_ofAABLevelColor_lt_of_step (hval u hu) huv)
      have hfirst : (ofAABLevelColor (h.1 + 1, h.2)).1 = 1 := by
        rcases List.mem_cons.mp hm with heq | hm'
        · exact congrArg Prod.fst heq.symm
        · have hlt := (List.pairwise_cons.mp hpl_pw).1 (1, b) hm'
          have hpos : 0 < (ofAABLevelColor (h.1 + 1, h.2)).1 :=
            (toAABLevelColor_ofAABLevelColor (hval _ List.mem_cons_self)).1
          dsimp at hlt; omega
      have hhp : if aabIsPrimary h.2 then 1 ≤ h.1 + 1 else 2 ≤ h.1 + 1 :=
        hval (h.1 + 1, h.2) List.mem_cons_self
      rcases h with ⟨hm', ⟨ht, hht⟩⟩
      have hnon : ht = 0 ∨ ht = 1 ∨ ht = 2 ∨ ht = 4 ∨ ht = 5 ∨ ht = 7 → 2 ≤ hm' + 1 := by
        intro hcase
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [aabIsPrimary_def] using hhp
      have hpos1 : 1 ≤ hm' + 1 := by split_ifs at hhp <;> omega
      interval_cases ht <;> simp only [ofAABLevelColor_def] at hfirst
      · have := hnon (Or.inl rfl); omega
      · have := hnon (Or.inr (Or.inl rfl)); omega
      · have := hnon (Or.inr (Or.inr (Or.inl rfl))); omega
      · exact Prod.ext (by omega) rfl
      · have := hnon (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
      · have := hnon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
      · omega
      · have := hnon (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))); omega
      · omega
      · omega
    · rintro rfl
      refine ⟨false, List.mem_cons_self⟩

private theorem aab_sigma_ext {n : ℕ} {m₁ m₂ : Fin (n + 1)}
    {x₁ : (Partition m₁.1 × Finset ℕ) × Partition (n - m₁.1)}
    {x₂ : (Partition m₂.1 × Finset ℕ) × Partition (n - m₂.1)}
    (hm : m₁ = m₂) (hmu : x₁.1.1.parts = x₂.1.1.parts) (hs : x₁.1.2 = x₂.1.2)
    (hnu : x₁.2.parts = x₂.2.parts) :
    (⟨m₁, x₁⟩ : Σ m : Fin (n + 1), (Partition m.1 × Finset ℕ) × Partition (n - m.1)) =
      ⟨m₂, x₂⟩ := by
  subst hm
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Prod.ext (Nat.Partition.ext hmu) hs)
    (Nat.Partition.ext hnu)))

private def codeToPair (n : ℕ) (p : {p // IsAABCode n p}) : {x // x ∈ aabPairs n} := by
  rcases p with ⟨⟨ms, ds⟩, hp⟩
  have hp' := (isAABCode_def n (ms, ds)).mp hp
  let hpw := hp'.1
  let hhead := hp'.2.1
  let hd_pw := hp'.2.2.1
  let hd_pos := hp'.2.2.2.1
  let hsum := hp'.2.2.2.2
  let kt := msToKt 1 ms
  let pl := kt.map ofAABLevelColor
  have hval : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 :=
    msToKt_valid 1 le_rfl hpw (fun _ ↦ hhead)
  have hkt_ch : kt.IsChain aabLevelStep :=
    msToKt_isChain 1 ((isChain_iff_pairwise_of_trans msStep msStep_trans _).mpr hpw)
  have hkt_pw : kt.Pairwise aabLevelStep :=
    (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp hkt_ch
  have hpl_pw : pl.Pairwise (fun a b ↦ a.1 < b.1) :=
    List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
      fst_ofAABLevelColor_lt_of_step (hval u hu) huv)
  have hpl_pos : ∀ a ∈ pl, 0 < a.1 := fun a ha ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (toAABLevelColor_ofAABLevelColor (hval u hu)).1
  let m := (pl.map Prod.fst).sum
  have hm_eq : m = msWt ms + 5 * tri ms.length := by
    dsimp only [m, pl, kt]; rw [List.map_map]; dsimp only [Function.comp_def]
    simpa only [mul_zero, zero_mul, add_zero] using
      sum_ofAABLevelColor_msToKt 0 ms (ms_small_col_ge_one hpw hhead)
  let νl := dsToNu (5 + 10 * ms.length) ds
  have hν_sum_add : m + νl.sum = n := by
    rw [hm_eq]; dsimp only [νl]; rw [dsToNu_sum]
    have htri := tri_add_two_mul ms.length ds.length
    have hmul : ds.length * (5 + 10 * ms.length) = 5 * ds.length + 10 * ms.length * ds.length := by
      ring
    have hsum'' : 5 * tri (ms.length + 2 * ds.length) + (msWt ms + 5 * ds.sum) = n := by
      simpa only [pairLen_def, dsLen_def, pairWt_def, dsWt_def] using hsum
    omega
  have hm_lt : m < n + 1 := by omega
  let μ_sub : {μ : Partition m × Finset ℕ // IsDistinctOverpartition μ} :=
    (distinctOverpartEquivList m).symm ⟨pl, hpl_pw, hpl_pos, rfl⟩
  have hpl_sub : (distinctOverpartEquivList m μ_sub).1 = pl :=
    congrArg Subtype.val ((distinctOverpartEquivList m).apply_symm_apply ⟨pl, hpl_pw, hpl_pos, rfl⟩)
  have hμ : IsAABMuOverpartition μ_sub.1 := (isAABMuOverpartition_iff_distinct_levelStep μ_sub).mpr
    ⟨fun a ha ↦ by
        rw [hpl_sub] at ha; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        exact (toAABLevelColor_ofAABLevelColor (hval u hu)).2.1,
      by
        rw [hpl_sub]; dsimp only [pl]; rw [List.map_map]
        have hback : kt.map (toAABLevelColor ∘ ofAABLevelColor) = kt := by
          conv_rhs => rw [← List.map_id kt]
          exact List.map_congr_left fun u hu ↦ (toAABLevelColor_ofAABLevelColor (hval u hu)).2.2
        rw [hback]; exact hkt_ch⟩
  have hds_props := dsToNu_props (5 + 10 * ms.length) (by omega) (5 + 10 * ms.length) ds le_rfl
    ⟨1 + 2 * ms.length, by ring⟩ hd_pw
  have hνl_pos : ∀ v ∈ νl, 0 < v := fun v hv ↦ (hds_props.1 v hv).1
  have hν_sum : νl.sum = n - m := by omega
  let ν : Partition (n - m) := ofNatList (n - m) νl hνl_pos hν_sum
  have hν_dist : ν ∈ distincts (n - m) := by
    simp only [ν, distincts, Finset.mem_filter, Finset.mem_univ, true_and, ofNatList_parts,
      Multiset.coe_nodup]
    exact hds_props.2.2.imp Nat.ne_of_lt
  have hν_list : (distinctsEquivList (n - m) ⟨ν, hν_dist⟩).1 = νl := by
    rw [distinctsEquivList_apply_val, ofNatList_parts]
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq (νl : Multiset ℕ) (· ≤ ·))).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (hds_props.2.2.imp Nat.le_of_lt)
  have hcard_ms : μ_sub.1.1.parts.card = ms.length := by
    rw [card_parts_eq_length_distinctOverpartEquivList, hpl_sub]; dsimp only [pl]
    rw [List.length_map, msToKt_length]
  have h1_iff : 1 ∈ μ_sub.1.1.parts ↔ ms.head? = some (0, ⟨3, by decide⟩) :=
    one_mem_parts_of_ms_iff μ_sub ms hpl_sub hpw hhead
  refine ⟨⟨⟨m, hm_lt⟩, (μ_sub.1, ν)⟩, mem_aabPairs.mpr ?_⟩
  rw [isAABPair_def]
  refine ⟨hμ, ⟨hν_dist, by rw [hν_list]; exact hds_props.2.1⟩, fun v hv ↦ ?_⟩
  have hv' : v ∈ νl := by simpa [ν, ofNatList_parts] using hv
  refine ⟨(hds_props.1 v hv').2.1, ?_⟩
  rw [hcard_ms]
  by_cases h1 : 1 ∈ μ_sub.1.1.parts
  · simp only [h1, ↓reduceIte, mul_one]; have := (hds_props.1 v hv').2.2; omega
  · simp only [h1, ↓reduceIte, mul_zero, tsub_zero]
    have hne3 : ms.head? ≠ some (0, ⟨3, by decide⟩) := fun h ↦ h1 (h1_iff.mpr h)
    have hle := dsToNu_ge_of_one_le le_rfl (hd_pos hne3) v hv'
    omega

private theorem distinctsEquivList_ofNatList (k : ℕ) (l : List ℕ)
    (hpw : l.Pairwise (· < ·)) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = k)
    (hdist : ofNatList k l hpos hsum ∈ distincts k) :
    (distinctsEquivList k ⟨ofNatList k l hpos hsum, hdist⟩).1 = l := by
  rw [distinctsEquivList_apply_val, ofNatList_parts]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≤ ·))).eq_of_pairwise'
    (Multiset.pairwise_sort _ _) (hpw.imp Nat.le_of_lt)

private def pairToCode (n : ℕ) (x : {x // x ∈ aabPairs n}) : {p // IsAABCode n p} := by
  rcases x with ⟨⟨⟨m, hm_lt⟩, ⟨μ, ν⟩⟩, hx⟩
  have hx' := (isAABPair_def ⟨⟨m, hm_lt⟩, (μ, ν)⟩).mp (mem_aabPairs.mp hx)
  dsimp only at hx'
  have hμ := hx'.1
  have hμd := hμ.isDistinctOverpartition
  let pl := (distinctOverpartEquivList m ⟨μ, hμd⟩).1
  have hpl_prop := (isAABMuOverpartition_iff_distinct_levelStep ⟨μ, hμd⟩).mp hμ
  let kt := pl.map toAABLevelColor
  let ms := ktToMs 1 kt
  have hkt_valid : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 := fun u hu ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.1 a ha)
      (hpl_prop.1 a ha)).1
  have hkt_ge1 : ∀ u ∈ kt, 1 ≤ u.1 := fun u hu ↦ by
    have := hkt_valid u hu; split_ifs at this <;> omega
  have hkt_pw : kt.Pairwise aabLevelStep :=
    (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp hpl_prop.2
  have hms_pw : ms.Pairwise msStep :=
    (isChain_iff_pairwise_of_trans msStep msStep_trans _).mp (ktToMs_isChain 1 hpl_prop.2 hkt_ge1)
  have hhead : match ms.head? with
      | some a => a.1 = 0 → aabIsPrimary a.2 = true | none => True := by
    cases hkt : kt with
    | nil => simp [ms, hkt, ktToMs]
    | cons u rest =>
      have hu := hkt_valid u (hkt ▸ List.mem_cons_self)
      simp only [ms, hkt, ktToMs, List.head?_cons]
      intro hu0; split_ifs at hu with hp
      · exact hp
      · omega
  have hms_kt : msToKt 1 ms = kt := msToKt_ktToMs 1 hkt_pw hkt_ge1
  have hpl_back : (msToKt 1 ms).map ofAABLevelColor = pl := by
    rw [hms_kt]; dsimp only [kt]; rw [List.map_map]
    conv_rhs => rw [← List.map_id pl]
    refine List.map_congr_left fun a ha ↦ ?_
    exact (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.1 a ha)
      (hpl_prop.1 a ha)).2
  have hm_eq : msWt ms + 5 * tri ms.length = m := by
    have hsm := sum_ofAABLevelColor_msToKt 0 ms (ms_small_col_ge_one hms_pw hhead)
    have hpl_sum : (pl.map Prod.fst).sum = m :=
      (distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.2
    rw [← hpl_back, List.map_map] at hpl_sum
    dsimp only [Function.comp_def] at hpl_sum
    simpa only [mul_zero, zero_mul, add_zero] using hsm.symm.trans hpl_sum
  have hcard_ms : ms.length = μ.1.parts.card := by
    dsimp only [ms, kt]; rw [ktToMs_length, List.length_map,
      ← card_parts_eq_length_distinctOverpartEquivList]
  have h1_iff : 1 ∈ μ.1.parts ↔ ms.head? = some (0, ⟨3, by decide⟩) :=
    one_mem_parts_of_ms_iff ⟨μ, hμd⟩ ms hpl_back.symm hms_pw hhead
  have hν_dist := hx'.2.1.1
  have hν_ch := hx'.2.1.2
  let νl := (distinctsEquivList (n - m) ⟨ν, hν_dist⟩).1
  let off := 5 + 10 * μ.1.parts.card
  let ds := nuToDs off νl
  have hv_prop : ∀ v ∈ νl, 5 ∣ v ∧ off ≤ v := fun v hv ↦ by
    have hvp : v ∈ ν.parts := by
      dsimp only [νl] at hv; rwa [distinctsEquivList_apply_val, Multiset.mem_sort] at hv
    have hv' := hx'.2.2 v hvp
    refine ⟨hv'.1, ?_⟩
    by_cases h1 : 1 ∈ μ.1.parts <;> simp only [h1, ↓reduceIte] at hv' <;>
      dsimp only [off] <;> omega
  have hds_props := nuToDs_props off ⟨1 + 2 * μ.1.parts.card, by ring⟩ hν_ch hv_prop
  have hd_pos : ms.head? ≠ some (0, ⟨3, by decide⟩) → ∀ d ∈ ds, 1 ≤ d := fun hne d hd ↦ by
    have h1not : ¬ 1 ∈ μ.1.parts := fun h1 ↦ hne (h1_iff.mp h1)
    refine nuToDs_ge_one off hν_ch (fun v hv ↦ ?_) d hd
    have hvp : v ∈ ν.parts := by rwa [distinctsEquivList_apply_val, Multiset.mem_sort] at hv
    have hv' := hx'.2.2 v hvp
    simp only [h1not, ↓reduceIte, mul_zero, tsub_zero] at hv'
    dsimp only [off]; omega
  have hds_sum :
      m + (5 * tri (ms.length + 2 * ds.length) - 5 * tri ms.length + 5 * ds.sum) = n := by
    have hν_sum : νl.sum = n - m := (distinctsEquivList (n - m) ⟨ν, hν_dist⟩).2.2.2
    have hback_nu : dsToNu (5 + 10 * ms.length) ds = νl := by
      change dsToNu (5 + 10 * ms.length) (nuToDs off νl) = νl
      rw [show 5 + 10 * ms.length = off by dsimp only [off]; rw [hcard_ms]]
      exact hds_props.2
    rw [← hback_nu, dsToNu_sum] at hν_sum
    have htri := tri_add_two_mul ms.length ds.length
    have hmul : ds.length * (5 + 10 * ms.length) = 5 * ds.length + 10 * ms.length * ds.length := by
      ring
    have hm_le : m ≤ n := Nat.le_of_lt_succ hm_lt
    rw [hmul] at hν_sum
    have htri_le : 5 * tri ms.length ≤ 5 * tri (ms.length + 2 * ds.length) := by
      have : 0 ≤ 5 * ds.length + 10 * ms.length * ds.length + 20 * tri ds.length := Nat.zero_le _
      omega
    omega
  refine ⟨(ms, ds), (isAABCode_def n (ms, ds)).mpr ⟨hms_pw, hhead, hds_props.1, hd_pos, ?_⟩⟩
  simp only [pairLen_def, dsLen_def, pairWt_def, dsWt_def]
  have htri_le : 5 * tri ms.length ≤ 5 * tri (ms.length + 2 * ds.length) := by
    have := tri_add_two_mul ms.length ds.length; omega
  omega

/-- Explicit equivalence between valid code pairs `IsAABCode n` and repaired
Alladi–Andrews–Berkovich pairs `aabPairs n`. -/
def aabCodeEquivPair (n : ℕ) : {p // IsAABCode n p} ≃ {x // x ∈ aabPairs n} where
  toFun := codeToPair n
  invFun := pairToCode n
  left_inv p := by
    rcases p with ⟨⟨ms, ds⟩, hp⟩
    dsimp only [pairToCode, codeToPair]
    ext1; ext1
    · dsimp only
      have hkt_ch : (msToKt 1 ms).IsChain aabLevelStep :=
        msToKt_isChain 1 ((isChain_iff_pairwise_of_trans msStep msStep_trans _).mpr hp.1)
      have hkt_pw : (msToKt 1 ms).Pairwise aabLevelStep :=
        (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp hkt_ch
      have hval := msToKt_valid 1 le_rfl hp.1 (fun _ ↦ hp.2.1)
      have hpl_pw : ((msToKt 1 ms).map ofAABLevelColor).Pairwise (fun a b ↦ a.1 < b.1) :=
        List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
          fst_ofAABLevelColor_lt_of_step (hval u hu) huv)
      have hpl_pos : ∀ a ∈ (msToKt 1 ms).map ofAABLevelColor, 0 < a.1 := fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        exact (toAABLevelColor_ofAABLevelColor (hval u hu)).1
      let pl_sub : {l : List (ℕ × Bool) //
          l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum =
            (((msToKt 1 ms).map ofAABLevelColor).map Prod.fst).sum} :=
        ⟨(msToKt 1 ms).map ofAABLevelColor, hpl_pw, hpl_pos, rfl⟩
      have hsub : (distinctOverpartEquivList _ ((distinctOverpartEquivList _).symm pl_sub)).1 =
          (msToKt 1 ms).map ofAABLevelColor :=
        congrArg Subtype.val ((distinctOverpartEquivList _).apply_symm_apply pl_sub)
      rw [hsub, List.map_map]
      have hback : (msToKt 1 ms).map (toAABLevelColor ∘ ofAABLevelColor) = msToKt 1 ms := by
        conv_rhs => rw [← List.map_id (msToKt 1 ms)]
        exact List.map_congr_left fun u hu ↦ (toAABLevelColor_ofAABLevelColor (hval u hu)).2.2
      rw [hback, ktToMs_msToKt]
    · dsimp only
      have hkt_ch : (msToKt 1 ms).IsChain aabLevelStep :=
        msToKt_isChain 1 ((isChain_iff_pairwise_of_trans msStep msStep_trans _).mpr hp.1)
      have hkt_pw : (msToKt 1 ms).Pairwise aabLevelStep :=
        (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp hkt_ch
      have hval := msToKt_valid 1 le_rfl hp.1 (fun _ ↦ hp.2.1)
      have hpl_pw : ((msToKt 1 ms).map ofAABLevelColor).Pairwise (fun a b ↦ a.1 < b.1) :=
        List.pairwise_map.mpr (hkt_pw.imp_of_mem fun {u v} hu _ huv ↦
          fst_ofAABLevelColor_lt_of_step (hval u hu) huv)
      have hpl_pos : ∀ a ∈ (msToKt 1 ms).map ofAABLevelColor, 0 < a.1 := fun a ha ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        exact (toAABLevelColor_ofAABLevelColor (hval u hu)).1
      let pl_sub : {l : List (ℕ × Bool) //
          l.Pairwise (fun a b ↦ a.1 < b.1) ∧ (∀ a ∈ l, 0 < a.1) ∧ (l.map Prod.fst).sum =
            (((msToKt 1 ms).map ofAABLevelColor).map Prod.fst).sum} :=
        ⟨(msToKt 1 ms).map ofAABLevelColor, hpl_pw, hpl_pos, rfl⟩
      have hsub : (distinctOverpartEquivList _ ((distinctOverpartEquivList _).symm pl_sub)).1 =
          (msToKt 1 ms).map ofAABLevelColor :=
        congrArg Subtype.val ((distinctOverpartEquivList _).apply_symm_apply pl_sub)
      have hcard : (((distinctOverpartEquivList _).symm pl_sub).1.1.parts).card = ms.length := by
        rw [card_parts_eq_length_distinctOverpartEquivList, hsub, List.length_map, msToKt_length]
      have hprops := dsToNu_props (5 + 10 * ms.length) (by omega) (5 + 10 * ms.length) ds
        le_rfl ⟨1 + 2 * ms.length, by ring⟩ hp.2.2.1
      rw [hcard, distinctsEquivList_ofNatList _ _ hprops.2.2, nuToDs_dsToNu]
  right_inv x := by
    rcases x with ⟨⟨⟨m, hm_lt⟩, ⟨μ, ν⟩⟩, hx⟩
    have hx' := (isAABPair_def ⟨⟨m, hm_lt⟩, (μ, ν)⟩).mp (mem_aabPairs.mp hx)
    dsimp only at hx'
    have hμd := hx'.1.isDistinctOverpartition
    have hpl_prop := (isAABMuOverpartition_iff_distinct_levelStep ⟨μ, hμd⟩).mp hx'.1
    set pl := (distinctOverpartEquivList m ⟨μ, hμd⟩).1
    set kt := pl.map toAABLevelColor
    have hkt_valid : ∀ u ∈ kt, if aabIsPrimary u.2 then 1 ≤ u.1 else 2 ≤ u.1 := fun u hu ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.1 a ha)
        (hpl_prop.1 a ha)).1
    have hkt_ge1 : ∀ u ∈ kt, 1 ≤ u.1 := fun u hu ↦ by
      have := hkt_valid u hu; split_ifs at this <;> omega
    have hkt_pw : kt.Pairwise aabLevelStep :=
      (isChain_iff_pairwise_of_trans aabLevelStep aabLevelStep_trans _).mp hpl_prop.2
    have hms_kt : msToKt 1 (ktToMs 1 kt) = kt := msToKt_ktToMs 1 hkt_pw hkt_ge1
    have hpl_back : (msToKt 1 (ktToMs 1 kt)).map ofAABLevelColor = pl := by
      rw [hms_kt]; dsimp only [kt]; rw [List.map_map]
      conv_rhs => rw [← List.map_id pl]
      exact List.map_congr_left fun a ha ↦
        (ofAABLevelColor_toAABLevelColor ((distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.1 a ha)
          (hpl_prop.1 a ha)).2
    have hm_eq : (pl.map Prod.fst).sum = m := (distinctOverpartEquivList m ⟨μ, hμd⟩).2.2.2
    have hback_μ :
        ((distinctOverpartEquivList m).symm ⟨pl, (distinctOverpartEquivList m ⟨μ, hμd⟩).2⟩).1 =
        μ := by
      change ((distinctOverpartEquivList m).symm (distinctOverpartEquivList m ⟨μ, hμd⟩)).1 = μ
      exact congrArg Subtype.val ((distinctOverpartEquivList m).left_inv ⟨μ, hμd⟩)
    rw [distinctOverpartEquivList_symm_apply] at hback_μ
    have hν_ch := hx'.2.1.2
    have hν_dist := hx'.2.1.1
    set νl := (distinctsEquivList (n - m) ⟨ν, hν_dist⟩).1
    have hcard_eq : (ktToMs 1 kt).length = μ.1.parts.card := by
      dsimp only [kt]; rw [ktToMs_length, List.length_map,
        ← card_parts_eq_length_distinctOverpartEquivList]
    have hν_back : dsToNu (5 + 10 * (ktToMs 1 kt).length) (nuToDs (5 + 10 * μ.1.parts.card) νl) =
        νl := by
      rw [hcard_eq]
      refine (nuToDs_props (5 + 10 * μ.1.parts.card) ⟨1 + 2 * μ.1.parts.card, by ring⟩
        hν_ch fun v hv ↦ ?_).2
      have hvp : v ∈ ν.parts := by
        dsimp only [νl] at hv; rwa [distinctsEquivList_apply_val, Multiset.mem_sort] at hv
      have hv' := hx'.2.2 v hvp
      refine ⟨hv'.1, ?_⟩
      by_cases h1 : 1 ∈ μ.1.parts <;> simp only [h1, ↓reduceIte] at hv' <;> omega
    refine Subtype.ext (aab_sigma_ext (Fin.ext ?_) ?_ ?_ ?_)
    · dsimp only [codeToPair, pairToCode]; rw [hpl_back, hm_eq]
    · dsimp only [codeToPair, pairToCode]
      rw [distinctOverpartEquivList_symm_apply, ofOverpartList_fst_parts]
      change ((List.map ofAABLevelColor (msToKt 1 (ktToMs 1 kt))).map Prod.fst : Multiset ℕ) =
        μ.1.parts
      rw [hpl_back]
      simpa [ofOverpartList_fst_parts] using
        congrArg (fun z : Partition m × Finset ℕ ↦ z.1.parts) hback_μ
    · dsimp only [codeToPair, pairToCode]
      rw [distinctOverpartEquivList_symm_apply, ofOverpartList_snd]
      change (((List.map ofAABLevelColor (msToKt 1 (ktToMs 1 kt))).filter Prod.snd).map
        Prod.fst).toFinset = μ.2
      rw [hpl_back]
      simpa [ofOverpartList_snd] using
        congrArg (fun z : Partition m × Finset ℕ ↦ z.2) hback_μ
    · dsimp only [codeToPair, pairToCode]
      dsimp only [νl] at hν_back ⊢
      rw [ofNatList_parts, hν_back, distinctsEquivList_apply_val, Multiset.sort_eq]

/-- Value of `(aabCodeEquivPair n).symm` when `μ` is empty (`m = 0`) and `ν` is a singleton
`{5 * d + 5}`. -/
theorem aabCodeEquivPair_symm_nil_singleton (n d : ℕ) (x : {x // x ∈ aabPairs n})
    (hm : x.1.1.1 = 0) (hnu : x.1.2.2.parts = {5 * d + 5}) :
    ((aabCodeEquivPair n).symm x).1 = ([], [d]) := by
  rcases x with ⟨⟨⟨m, hm_lt⟩, ⟨μ, ν⟩⟩, hx⟩
  dsimp only at hm hnu
  subst hm
  have hx' := (isAABPair_def _).mp (mem_aabPairs.mp hx)
  dsimp only at hx'
  dsimp only [aabCodeEquivPair, Equiv.coe_fn_symm_mk, pairToCode]
  have hcard0 : μ.1.parts.card = 0 := by simp [partition_zero_parts]
  have hpl0 : (distinctOverpartEquivList 0 ⟨μ, hx'.1.isDistinctOverpartition⟩).1 = [] := by
    rw [distinctOverpartEquivList_apply_val, List.map_eq_nil_iff,
      show (⟨μ, hx'.1.isDistinctOverpartition⟩ :
        {y // IsDistinctOverpartition y}).1.1.parts = 0 from partition_zero_parts μ.1,
      Multiset.sort_zero]
  have hνl : (distinctsEquivList (n - 0) ⟨ν, hx'.2.1.1⟩).1 = [5 * d + 5] := by
    rw [distinctsEquivList_apply_val, hnu]; simp
  rw [hpl0, hcard0, hνl]
  simp [ktToMs, nuToDs]

/-! ### Main Identities and Sharpness Counterexamples -/

/-- Ordinary generating series `∑_{n ≥ 0} |aabPairs n| q^n` over any semiring `R`. -/
@[expose] noncomputable def aabPairsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((aabPairs n).card : R)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.aabPairsSeries`. -/
theorem aabPairsSeries_def (R : Type*) [Semiring R] :
    aabPairsSeries R = PowerSeries.mk fun n ↦ ((aabPairs n).card : R) := rfl

@[simp, grind =]
theorem coeff_aabPairsSeries (R : Type*) [Semiring R] (n : ℕ) :
    (aabPairsSeries R).coeff n = ((aabPairs n).card : R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_aabPairsSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (aabPairsSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_aabPairsSeries]
  have h0 : aabPairs 0 = {⟨⟨0, Nat.zero_lt_one⟩, (default, default)⟩} := by
    ext ⟨⟨m, hm⟩, ⟨μ, ν⟩⟩
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [mem_aabPairs, Finset.mem_singleton, isAABPair_def]
    constructor
    · intro h
      have hμ0 : μ = default := by
        have hmem : μ.2 ⊆ μ.1.parts.toFinset :=
          mem_overpartitions.mp ((isAABMuOverpartition_def μ).mp h.1).1
        have h1 : μ.1 = default := Subsingleton.elim μ.1 default
        have h2 : μ.2 = ∅ := Finset.subset_empty.mp (by simpa [h1, partition_zero_parts] using hmem)
        exact Prod.ext h1 h2
      have hν0 : ν = default := by
        have hsub : Subsingleton (Partition (0 - 0)) := by rw [Nat.sub_zero]; infer_instance
        exact @Subsingleton.elim _ hsub ν default
      exact Sigma.ext rfl (heq_of_eq (Prod.ext hμ0 hν0))
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
      have hd2 : (default : Partition 0 × Finset ℕ).2 = ∅ := rfl
      refine ⟨(isAABMuOverpartition_def _).mpr ⟨mem_overpartitions.mpr (by simp [hd2]),
          ⟨by simp [barredFreq_def, hd2], by simp [barredFreq_def, hd2]⟩,
          fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
          fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
          fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
          fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2],
          fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, hd2]⟩,
        ⟨by simp [distincts, partition_zero_parts], by simp [distinctsEquivList_apply_val]⟩,
        fun p hp ↦ by simp [partition_zero_parts] at hp⟩
  rw [h0, Finset.card_singleton, Nat.cast_one]

@[simp]
theorem map_aabPairsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (aabPairsSeries R) = aabPairsSeries S := by
  ext n; simp

/-- **Alladi–Andrews–Berkovich identity for `(5, 2)`-regular partitions**:
for every `n : ℕ`, the number of `(5, 2)`-regular partitions of `n` equals `(aabPairs n).card`. -/
theorem card_regularPartitions_five_two_eq_aab (n : ℕ) :
    (regularPartitions n 5 2).card = (aabPairs n).card := by
  have hc : ((regularPartitions n 5 2).card : ℤ) = ((aabPairs n).card : ℤ) := by
    rw [← coeff_regularPartitionsSeries ℤ 5 2 n, coeff_reg_eq_card_aabCode n]
    congr 1
    refine Finset.card_bij (fun p hp ↦ (aabCodeEquivPair n ⟨p, mem_aabCodeFinset_filter.mp hp⟩).1)
      (fun p hp ↦ (aabCodeEquivPair n ⟨p, mem_aabCodeFinset_filter.mp hp⟩).2)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hinj := (aabCodeEquivPair n).injective (Subtype.ext heq)
        exact congrArg Subtype.val hinj)
      (fun x hx ↦ ⟨((aabCodeEquivPair n).symm ⟨x, hx⟩).1,
        mem_aabCodeFinset_filter.mpr ((aabCodeEquivPair n).symm ⟨x, hx⟩).2,
        congrArg Subtype.val ((aabCodeEquivPair n).apply_symm_apply ⟨x, hx⟩)⟩)
  exact Int.natCast_inj.mp hc

/-- Generating-series equality for the `(5, 2)` Alladi–Andrews–Berkovich identity over any
semiring `R`. -/
theorem regularPartitionsSeries_five_two_eq_aabPairsSeries (R : Type*) [Semiring R] :
    regularPartitionsSeries R 5 2 = aabPairsSeries R := by
  ext n; simp [card_regularPartitions_five_two_eq_aab n]

private theorem isAABMuOverpartition_empty :
    IsAABMuOverpartition (ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl) := by
  have h2 : (ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl).2 = ∅ :=
    (ofOverpartList_snd 0 [] _ rfl).trans (by simp)
  rw [isAABMuOverpartition_def]
  refine ⟨mem_overpartitions_ofOverpartList 0 [] _ rfl,
    ⟨by simp [barredFreq_def, h2], by simp [barredFreq_def, h2]⟩,
    fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, h2],
    fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, h2],
    fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, h2],
    fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, h2],
    fun i _ _ ↦ by simp [unbarredFreq_def, barredFreq_def, h2]⟩

/-- Disproof at `n = 20` showing that the pairwise gap `a + 20 ≤ b` on `ν` cannot be omitted:
`((∅, ∅), [10, 10])` satisfies `IsAABPairNoGap` but violates distinctness (`10 + 10`). -/
theorem aab_no_gap_false_at_twenty :
    (regularPartitions 20 5 2).card ≠ (aabPairsNoGap 20).card := by
  rw [card_regularPartitions_five_two_eq_aab 20]
  refine Nat.ne_of_lt (Finset.card_lt_card ?_)
  let μ0 : Partition 0 × Finset ℕ := ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl
  let ν20 : Partition (20 - 0) :=
    ofNatList 20 [10, 10] (fun a ha ↦ by simp at ha; omega) (by decide)
  let x20 : Σ m : Fin 21, (Partition m.1 × Finset ℕ) × Partition (20 - m.1) :=
    ⟨⟨0, by decide⟩, (μ0, ν20)⟩
  have hx_mem : x20 ∈ aabPairsNoGap 20 := by
    rw [mem_aabPairsNoGap, isAABPairNoGap_def]
    refine ⟨isAABMuOverpartition_empty, fun p hp ↦ ?_⟩
    simp only [x20, ν20, ofNatList_parts, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  have hx_not : x20 ∉ aabPairs 20 := fun h ↦ by
    have hp := ((isAABPair_iff_parts).mp (mem_aabPairs.mp h)).2.1.1 10
      (by simp [x20, ν20, ofNatList_parts])
    have hcnt : x20.2.2.parts.count 10 = 2 := by simp [x20, ν20, ofNatList_parts]
    omega
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ hx_not (heq ▸ hx_mem)⟩
  rw [mem_aabPairs, isAABPair_def] at hx
  rw [mem_aabPairsNoGap, isAABPairNoGap_def]
  exact ⟨hx.1, hx.2.2⟩

/-- Explicit non-vacuity witness at `n = 10`: `((∅, ∅), [10]) ∈ aabPairs 10`, and both
`(regularPartitions 10 5 2).card` and `(aabPairs 10).card` equal `7`. -/
theorem aab_witness_ten :
    (⟨⟨0, by decide⟩, (ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl,
      ofNatList 10 [10] (fun a ha ↦ by simp at ha; omega) (by decide))⟩ ∈ aabPairs 10) ∧
    (regularPartitions 10 5 2).card = 7 ∧ (aabPairs 10).card = 7 := by
  let μ0 : Partition 0 × Finset ℕ := ofOverpartList 0 [] (fun _ h ↦ by cases h) rfl
  let ν10 : Partition (10 - 0) :=
    ofNatList 10 [10] (fun a ha ↦ by simp at ha; omega) (by decide)
  have hmem : (⟨⟨0, by decide⟩, (μ0, ν10)⟩ :
      Σ m : Fin 11, (Partition m.1 × Finset ℕ) × Partition (10 - m.1)) ∈ aabPairs 10 := by
    rw [mem_aabPairs, isAABPair_iff_parts]
    refine ⟨isAABMuOverpartition_empty, ⟨fun a ha ↦ by
          rw [show ν10.parts = ({10} : Multiset ℕ) from rfl] at ha
          rw [Multiset.mem_singleton.mp ha]
          simp [ν10, ofNatList_parts],
        fun a ha b hb hab ↦ by
          simp only [ν10, ofNatList_parts, Multiset.mem_coe, List.mem_singleton] at ha hb
          omega⟩,
      fun p hp ↦ by
        simp only [ν10, ofNatList_parts, Multiset.mem_coe, List.mem_singleton] at hp
        subst hp; simp⟩
  exact ⟨hmem, card_regularPartitions_ten_five_two,
    (card_regularPartitions_five_two_eq_aab 10).symm.trans card_regularPartitions_ten_five_two⟩

end Papers.arxiv_2207_12366
