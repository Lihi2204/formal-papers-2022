module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic

import TauCeti.Probability.Independence.InfinitePi

/-!
# Threshold Invariance of Positive-Probability $C$-Recurrence

This module establishes Theorem 1 from Section 1 of Bhattacharya and Volkov (`arXiv:2205.14996`)
for $\mathbf{a}$-walks $S(n) = \sum_{k=0}^{n-1} a_k X_k$: if $a_n \to \infty$ and
$|a_{n+1} - a_n| \to 0$, then positive-probability $C$-recurrence for some $C > 0$ implies
positive-probability $\tilde C$-recurrence for every $\tilde C > 0$.

## Main declarations

- `Papers.arxiv_2205_14996.cRecurrent_two_thirds_pos_of_pos`: single-step threshold reduction
  from $C$ to $\frac{2}{3} C$.
- `Papers.arxiv_2205_14996.cRecurrent_pos_of_pos`: threshold invariance of positive-probability
  $C$-recurrence for all $C, C' > 0$ (Theorem 1).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Section 1):
  - Theorem 1 (lines 98–100): `cRecurrent_two_thirds_pos_of_pos`, `cRecurrent_pos_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

/-! ### Theorem 1: Invariance of Positive-Probability $C$-Recurrence -/

section ThresholdInvariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def nextJumpIndex (a : ℕ → ℝ) (ha_top : Tendsto a atTop atTop)
    (C : ℝ) (k : ℕ) : ℕ :=
  Nat.find (p := fun i ↦ k + 1 ≤ i ∧ a k + C / 6 ≤ a i) <| by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp ha_top) (a k + C / 6))
    exact ⟨max (k + 1) M, le_max_left _ _, hM _ (le_max_right _ _)⟩

private lemma lt_nextJumpIndex (a : ℕ → ℝ) (ha_top : Tendsto a atTop atTop) (C : ℝ) (k : ℕ) :
    k < nextJumpIndex a ha_top C k :=
  Nat.lt_of_succ_le (Nat.find_spec (p := fun i ↦ k + 1 ≤ i ∧ a k + C / 6 ≤ a i) _).1

private lemma nextJumpIndex_bounds {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop) {C : ℝ}
    (hC : 0 < C) {N₁ k : ℕ} (hk : N₁ ≤ k)
    (hdiff : ∀ i ≥ N₁, |a (i + 1) - a i| < C / 6) :
    C / 6 ≤ a (nextJumpIndex a ha_top C k) - a k ∧
      a (nextJumpIndex a ha_top C k) - a k ≤ C / 3 := by
  let j := nextJumpIndex a ha_top C k
  have hj_spec := Nat.find_spec (p := fun i ↦ k + 1 ≤ i ∧ a k + C / 6 ≤ a i)
    (by
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp ha_top) (a k + C / 6))
      exact ⟨max (k + 1) M, le_max_left _ _, hM _ (le_max_right _ _)⟩)
  change k + 1 ≤ j ∧ a k + C / 6 ≤ a j at hj_spec
  refine ⟨by linarith [hj_spec.2], ?_⟩
  rcases eq_or_lt_of_le hj_spec.1 with heq | hgt
  · have hd := abs_lt.mp (hdiff k hk)
    change a j - a k ≤ C / 3
    rw [← heq]
    linarith [hd.2]
  · have hpred_lt : j - 1 < j := by omega
    have hpred_ge : k + 1 ≤ j - 1 := by omega
    have hnot : ¬ (k + 1 ≤ j - 1 ∧ a k + C / 6 ≤ a (j - 1)) := Nat.find_min _ hpred_lt
    have hpred_val : a (j - 1) < a k + C / 6 := by
      by_contra hle; exact hnot ⟨hpred_ge, not_lt.mp hle⟩
    have hsucc_eq : (j - 1) + 1 = j := by omega
    have hd := abs_lt.mp (hdiff (j - 1) (by omega))
    rw [hsucc_eq] at hd
    linarith [hd.2]

private noncomputable def jumpSeq (a : ℕ → ℝ) (ha_top : Tendsto a atTop atTop)
    (C : ℝ) (N₁ : ℕ) : ℕ → ℕ
  | 0 => N₁
  | r + 1 => nextJumpIndex a ha_top C (jumpSeq a ha_top C N₁ r)

private lemma strictMono_jumpSeq (a : ℕ → ℝ) (ha_top : Tendsto a atTop atTop)
    (C : ℝ) (N₁ : ℕ) : StrictMono (jumpSeq a ha_top C N₁) :=
  strictMono_nat_of_lt_succ fun _ ↦ lt_nextJumpIndex a ha_top C _

private lemma jumpSeq_ge_init (a : ℕ → ℝ) (ha_top : Tendsto a atTop atTop)
    (C : ℝ) (N₁ r : ℕ) : N₁ ≤ jumpSeq a ha_top C N₁ r :=
  (strictMono_jumpSeq a ha_top C N₁).monotone (Nat.zero_le r)

private def boolStep : Bool → ℝ
  | true => 1
  | false => -1

@[simp]
private lemma boolStep_true : boolStep true = 1 := rfl

@[simp]
private lemma boolStep_false : boolStep false = -1 := rfl

private def prefixWordSum (a : ℕ → ℝ) {K : ℕ} (y : Fin K → Bool) : ℝ :=
  ∑ j : Fin K, a j.1 * boolStep (y j)

private def tailInIccEvent (a : ℕ → ℝ) (K : ℕ) (u lo hi : ℝ) : Set (RademacherSeq ℕ) :=
  {ξ | ∃ᶠ m in atTop, u + ∑ i ∈ Finset.Ico K m, a i * ξ i ∈ Set.Icc lo hi}

private lemma measurableSet_tailInIccEvent (a : ℕ → ℝ) (K : ℕ) (u lo hi : ℝ) :
    MeasurableSet (tailInIccEvent a K u lo hi) := by
  have heq : tailInIccEvent a K u lo hi =
      ⋂ N : ℕ, ⋃ m ≥ N, {ξ : RademacherSeq ℕ |
        u + ∑ i ∈ Finset.Ico K m, a i * ξ i ∈ Set.Icc lo hi} := by
    ext ξ
    simp only [tailInIccEvent, Filter.frequently_atTop, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_Icc, exists_prop]
  rw [heq]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
    measurableSet_Icc.preimage (measurable_const.add
      (Finset.measurable_sum _ fun i _ ↦ (measurable_const_mul _).comp (measurable_pi_apply i)))

private def wordCylinder (K : ℕ) (y : Fin K → Bool) : Set (RademacherSeq ℕ) :=
  {ξ | ∀ j : Fin K, ξ j.1 = boolStep (y j)}

private lemma measurableSet_wordCylinder (K : ℕ) (y : Fin K → Bool) :
    MeasurableSet (wordCylinder K y) := by
  have heq : wordCylinder K y =
      ⋂ j : Fin K, {ξ : RademacherSeq ℕ | ξ j.1 = boolStep (y j)} := by
    ext ξ; simp [wordCylinder]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const

private lemma rademacherSeq_wordCylinder_real (K : ℕ) (y : Fin K → Bool) :
    (rademacherSeqMeasure ℕ).real (wordCylinder K y) = (1 / 2 : ℝ) ^ K := by
  let e : Fin K → ℕ := Fin.val
  let S_pref : Set (Fin K → ℝ) :=
    {w | ∀ j : Fin K, w j = boolStep (y j)}
  have hS_pref : MeasurableSet S_pref := by
    have heq : S_pref = ⋂ j : Fin K, {w : Fin K → ℝ |
        w j = boolStep (y j)} := by ext w; simp [S_pref]
    rw [heq]; exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hpre :
      wordCylinder K y = (fun ξ : RademacherSeq ℕ ↦ fun j : Fin K ↦ ξ (e j)) ⁻¹' S_pref := by
    ext ξ; simp [wordCylinder, S_pref, e]
  rw [hpre, Measure.real, ← Measure.map_apply
    (Measurable.of_eval fun j ↦ measurable_pi_apply (e j)) hS_pref]
  have hmap_pref :
      (rademacherSeqMeasure ℕ).map (fun ξ : RademacherSeq ℕ ↦ fun j : Fin K ↦ ξ (e j)) =
        Measure.pi fun _ : Fin K ↦ TauCeti.Probability.rademacherMeasure := by
    rw [rademacherSeqMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hsingleton : S_pref = {fun j : Fin K ↦ boolStep (y j)} := by
    ext w; simp [S_pref, funext_iff]
  rw [hmap_pref, hsingleton, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ j : Fin K,
      (TauCeti.Probability.rademacherMeasure {boolStep (y j)}).toReal = 1 / 2 := fun j ↦ by
    cases y j
    · simp only [boolStep_false, TauCeti.Probability.rademacherMeasure_singleton,
        true_or, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    · simp only [boolStep_true, TauCeti.Probability.rademacherMeasure_singleton,
        or_true, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]

private lemma rademacherSeq_wordCylinder_inter_tailInIcc (a : ℕ → ℝ) (K : ℕ)
    (y : Fin K → Bool) (u lo hi : ℝ) :
    (rademacherSeqMeasure ℕ).real (wordCylinder K y ∩ tailInIccEvent a K u lo hi) =
      (1 / 2 : ℝ) ^ K * (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u lo hi) := by
  let e : Fin K → ℕ := Fin.val
  let g : ℕ → ℕ := fun i ↦ K + i
  have hg : Function.Injective g := fun i j h ↦ by dsimp [g] at h; omega
  have heg : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨i, hi⟩
    have := j.2; dsimp [e, g] at hi; omega
  let S_pref : Set (Fin K → ℝ) :=
    {w | ∀ j : Fin K, w j = boolStep (y j)}
  let S_tail : Set (RademacherSeq ℕ) :=
    tailInIccEvent (fun i ↦ a (K + i)) 0 u lo hi
  have hS_pref : MeasurableSet S_pref := by
    have heq : S_pref = ⋂ j : Fin K, {w : Fin K → ℝ |
        w j = boolStep (y j)} := by ext w; simp [S_pref]
    rw [heq]; exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hS_tail : MeasurableSet S_tail := measurableSet_tailInIccEvent _ 0 u lo hi
  have htail_shift : tailInIccEvent a K u lo hi =
      (fun ξ : RademacherSeq ℕ ↦ fun i : ℕ ↦ ξ (g i)) ⁻¹' S_tail := by
    ext ξ
    simp only [tailInIccEvent, S_tail, Set.mem_preimage, Set.mem_ofPred_eq,
      Filter.frequently_atTop, g]
    have hsum_shift : ∀ n : ℕ, ∑ i ∈ Finset.Ico K (K + n), a i * ξ i =
        ∑ j ∈ Finset.Ico 0 n, a (K + j) * ξ (K + j) := by
      intro n
      refine Finset.sum_bij (fun i hi ↦ i - K)
        (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨K + j, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_Ico] at hi
          have hki : K + (i - K) = i := by omega
          rw [hki])
    constructor
    · intro h N
      obtain ⟨m, hmN, hm⟩ := h (N + K)
      refine ⟨m - K, by omega, ?_⟩
      have hmk : K + (m - K) = m := by omega
      rwa [← hsum_shift, hmk]
    · intro h N
      obtain ⟨n, hnN, hn⟩ := h N
      refine ⟨K + n, by omega, ?_⟩
      rwa [hsum_shift]
  have hpair_meas : Measurable
      (fun ξ : RademacherSeq ℕ ↦ (fun j : Fin K ↦ ξ (e j), fun i : ℕ ↦ ξ (g i))) :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply (e j)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (g i))
  have hpre : wordCylinder K y ∩ tailInIccEvent a K u lo hi =
      (fun ξ : RademacherSeq ℕ ↦ (fun j : Fin K ↦ ξ (e j), fun i : ℕ ↦ ξ (g i))) ⁻¹'
        (S_pref ×ˢ S_tail) := by
    ext ξ; simp [wordCylinder, S_pref, htail_shift, e]
  have hprod_law := TauCeti.Probability.infinitePi_map_pair_comp
    (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) hg heg
  rw [rademacherSeqMeasure_def]
  rw [hpre, Measure.real, ← Measure.map_apply hpair_meas (hS_pref.prod hS_tail), hprod_law,
    Measure.prod_prod, ENNReal.toReal_mul]
  have hpref_val : (((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure).map
      fun ξ (j : Fin K) ↦ ξ (e j)) S_pref).toReal = (1 / 2 : ℝ) ^ K := by
    have h1 := rademacherSeq_wordCylinder_real K y
    rw [rademacherSeqMeasure_def] at h1
    have hpre1 : wordCylinder K y =
        (fun ξ : RademacherSeq ℕ ↦ fun j : Fin K ↦ ξ (e j)) ⁻¹' S_pref := by
      ext ξ; simp [wordCylinder, S_pref, e]
    rwa [hpre1, Measure.real, ← Measure.map_apply
      (Measurable.of_eval fun j ↦ measurable_pi_apply (e j)) hS_pref] at h1
  have htail_val : ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      S_tail).toReal =
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure).real
        (tailInIccEvent a K u lo hi) := by
    rw [htail_shift, Measure.real, ← Measure.map_apply
      (Measurable.of_eval fun i ↦ measurable_pi_apply (g i)) hS_tail,
      Measure.map_infinitePi_infinitePi_of_inj hg]
  rw [hpref_val, htail_val]

private def setTriple {K : ℕ} (y : Fin K → Bool) (i₁ i₂ i₃ : Fin K) (b : Bool × Bool × Bool) :
    Fin K → Bool :=
  fun j ↦ if j = i₁ then b.1 else if j = i₂ then b.2.1 else if j = i₃ then b.2.2 else y j

private lemma card_bad_triple_words {K M : ℕ} (i₁ i₂ i₃ : ℕ → Fin K)
    (hdistinct : ∀ r < M, i₁ r ≠ i₂ r ∧ i₁ r ≠ i₃ r ∧ i₂ r ≠ i₃ r)
    (hdisj : ∀ r₁ < M, ∀ r₂ < M, r₁ ≠ r₂ →
      ∀ a ∈ ({i₁ r₁, i₂ r₁, i₃ r₁} : Finset (Fin K)),
        a ∉ ({i₁ r₂, i₂ r₂, i₃ r₂} : Finset (Fin K))) :
    8 ^ M * #{y : Fin K → Bool | ∀ r < M,
        ¬ (y (i₁ r) = false ∧ y (i₂ r) = true ∧ y (i₃ r) = false)} =
      7 ^ M * 2 ^ K := by
  classical
  let badSet (m : ℕ) : Finset (Fin K → Bool) :=
    Finset.univ.filter fun y ↦ ∀ r < m,
      ¬ (y (i₁ r) = false ∧ y (i₂ r) = true ∧ y (i₃ r) = false)
  suffices h_ind : ∀ m ≤ M, 8 ^ m * (badSet m).card = 7 ^ m * 2 ^ K from h_ind M le_rfl
  intro m hm
  induction m with
  | zero =>
      have huniv : badSet 0 = Finset.univ := by ext y; simp [badSet]
      simp [huniv]
  | succ m ih =>
      have hm_lt : m < M := Nat.lt_of_succ_le hm
      obtain ⟨h12, h13, h23⟩ := hdistinct m hm_lt
      let goodTriples : Finset (Bool × Bool × Bool) :=
        Finset.univ.filter fun b ↦ ¬ (b.1 = false ∧ b.2.1 = true ∧ b.2.2 = false)
      have hcard_good : goodTriples.card = 7 := by decide
      have hstep : 8 * (badSet (m + 1)).card = 7 * (badSet m).card := by
        have hbij :
            #(badSet (m + 1) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))) =
              #(badSet m ×ˢ goodTriples) := by
          refine Finset.card_bij
            (fun p _ ↦
              (setTriple p.1 (i₁ m) (i₂ m) (i₃ m) p.2,
                (p.1 (i₁ m), p.1 (i₂ m), p.1 (i₃ m))))
            ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_product, Finset.mem_univ, and_true, badSet, Finset.mem_filter,
              true_and] at hp
            simp only [Finset.mem_product, badSet, goodTriples, Finset.mem_filter, Finset.mem_univ,
              true_and]
            refine ⟨fun r hr ↦ ?_, hp m (Nat.lt_succ_self m)⟩
            have hnot_mem : ∀ x ∈ ({i₁ m, i₂ m, i₃ m} : Finset (Fin K)),
                x ∉ ({i₁ r, i₂ r, i₃ r} : Finset (Fin K)) :=
              hdisj m hm_lt r (Nat.lt_trans hr hm_lt) (by omega)
            have heq_coord : ∀ x ∈ ({i₁ r, i₂ r, i₃ r} : Finset (Fin K)),
                setTriple p.1 (i₁ m) (i₂ m) (i₃ m) p.2 x = p.1 x := by
              intro x hx
              have hx1 : x ≠ i₁ m := fun h ↦ hnot_mem (i₁ m) (by simp) (h ▸ hx)
              have hx2 : x ≠ i₂ m := fun h ↦ hnot_mem (i₂ m) (by simp) (h ▸ hx)
              have hx3 : x ≠ i₃ m := fun h ↦ hnot_mem (i₃ m) (by simp) (h ▸ hx)
              simp [setTriple, hx1, hx2, hx3]
            rw [heq_coord _ (by simp), heq_coord _ (by simp), heq_coord _ (by simp)]
            exact hp r (Nat.lt_succ_of_lt hr)
          · intro p₁ _ p₂ _ heq
            obtain ⟨hy_eq, hb_eq⟩ := Prod.mk.inj heq
            have hb1 : p₁.1 (i₁ m) = p₂.1 (i₁ m) := (Prod.mk.inj hb_eq).1
            have hb2' : p₁.1 (i₂ m) = p₂.1 (i₂ m) := (Prod.mk.inj (Prod.mk.inj hb_eq).2).1
            have hb3' : p₁.1 (i₃ m) = p₂.1 (i₃ m) := (Prod.mk.inj (Prod.mk.inj hb_eq).2).2
            have hy12 : p₁.1 = p₂.1 := by
              ext j
              by_cases hj1 : j = i₁ m
              · subst hj1; exact hb1
              · by_cases hj2 : j = i₂ m
                · subst hj2; exact hb2'
                · by_cases hj3 : j = i₃ m
                  · subst hj3; exact hb3'
                  · have h := congr_fun hy_eq j
                    simpa [setTriple, hj1, hj2, hj3] using h
            have hp2_eq : p₁.2 = p₂.2 := by
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · have h := congr_fun hy_eq (i₁ m)
                simpa [setTriple] using h
              · have h := congr_fun hy_eq (i₂ m)
                simpa [setTriple, h12.symm] using h
              · have h := congr_fun hy_eq (i₃ m)
                simpa [setTriple, h13.symm, h23.symm] using h
            exact Prod.ext hy12 hp2_eq
          · intro q hq
            simp only [Finset.mem_product, badSet, goodTriples, Finset.mem_filter, Finset.mem_univ,
              true_and] at hq
            let y' := setTriple q.1 (i₁ m) (i₂ m) (i₃ m) q.2
            let b' := (q.1 (i₁ m), q.1 (i₂ m), q.1 (i₃ m))
            refine ⟨(y', b'), ?_, ?_⟩
            · simp only [Finset.mem_product, Finset.mem_univ, and_true, badSet, Finset.mem_filter,
                true_and]
              intro r hr
              rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
              · have hnot_mem : ∀ x ∈ ({i₁ m, i₂ m, i₃ m} : Finset (Fin K)),
                    x ∉ ({i₁ r, i₂ r, i₃ r} : Finset (Fin K)) :=
                  hdisj m hm_lt r (Nat.lt_trans hlt hm_lt) (by omega)
                have heq_coord : ∀ x ∈ ({i₁ r, i₂ r, i₃ r} : Finset (Fin K)),
                    y' x = q.1 x := by
                  intro x hx
                  have hx1 : x ≠ i₁ m := fun h ↦ hnot_mem (i₁ m) (by simp) (h ▸ hx)
                  have hx2 : x ≠ i₂ m := fun h ↦ hnot_mem (i₂ m) (by simp) (h ▸ hx)
                  have hx3 : x ≠ i₃ m := fun h ↦ hnot_mem (i₃ m) (by simp) (h ▸ hx)
                  simp [y', setTriple, hx1, hx2, hx3]
                rw [heq_coord _ (by simp), heq_coord _ (by simp), heq_coord _ (by simp)]
                exact hq.1 r hlt
              · subst heq
                have h1 : y' (i₁ r) = q.2.1 := by simp [y', setTriple]
                have h2 : y' (i₂ r) = q.2.2.1 := by simp [y', setTriple, h12.symm]
                have h3 : y' (i₃ r) = q.2.2.2 := by simp [y', setTriple, h13.symm, h23.symm]
                rw [h1, h2, h3]
                exact hq.2
            · refine Prod.ext ?_ ?_
              · ext j
                dsimp [y', b', setTriple]
                split_ifs with hj1 hj2 hj3 <;> simp_all
              · have h1 : y' (i₁ m) = q.2.1 := by simp [y', setTriple]
                have h2 : y' (i₂ m) = q.2.2.1 := by simp [y', setTriple, h12.symm]
                have h3 : y' (i₃ m) = q.2.2.2 := by simp [y', setTriple, h13.symm, h23.symm]
                exact Prod.ext h1 (Prod.ext h2 h3)
        simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          hcard_good] at hbij
        linarith
      calc 8 ^ (m + 1) * (badSet (m + 1)).card
          = 8 ^ m * (8 * (badSet (m + 1)).card) := by ring
        _ = 8 ^ m * (7 * (badSet m).card) := by rw [hstep]
        _ = 7 * (8 ^ m * (badSet m).card) := by ring
        _ = 7 * (7 ^ m * 2 ^ K) := by rw [ih (Nat.le_of_succ_le hm)]
        _ = 7 ^ (m + 1) * 2 ^ K := by ring

/-- **Threshold reduction step for Theorem 1** (Section 1): if `a n → +∞` and
`|a (n + 1) - a n| → 0`, then positive-probability `C`-recurrence (`C > 0`) implies
positive-probability `(2 / 3) * C`-recurrence. -/
theorem cRecurrent_two_thirds_pos_of_pos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (ha_diff : Tendsto (fun n ↦ |a (n + 1) - a n|) atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hpos : 0 < P.real {ω | IsCRecurrentAt a X C ω}) :
    0 < P.real {ω | IsCRecurrentAt a X ((2 / 3) * C) ω} := by
  let X₀ : ℕ → RademacherSeq ℕ → ℝ := fun k ξ ↦ ξ k
  let E₀ : Set (RademacherSeq ℕ) := {ξ | IsCRecurrentAt a X₀ C ξ}
  let E₀' : Set (RademacherSeq ℕ) := {ξ | IsCRecurrentAt a X₀ ((2 / 3) * C) ξ}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_isCRecurrentAt a (fun k ↦ measurable_pi_apply k) C
  have hE₀'_meas : MeasurableSet E₀' :=
    measurableSet_isCRecurrentAt a (fun k ↦ measurable_pi_apply k) ((2 / 3) * C)
  have hpre_E : {ω | IsCRecurrentAt a X C ω} = (fun ω k ↦ X k ω) ⁻¹' E₀ := rfl
  have hpre_E' : {ω | IsCRecurrentAt a X ((2 / 3) * C) ω} = (fun ω k ↦ X k ω) ⁻¹' E₀' := rfl
  rw [hpre_E] at hpos
  have hpos_E₀ : 0 < (rademacherSeqMeasure ℕ).real E₀ := by
    rwa [← hX.hasLaw_rademacherSeq.measureReal_eq hE₀_meas]
  suffices hgoal : 0 < (rademacherSeqMeasure ℕ).real E₀' by
    have hlaw_eq' := hX.hasLaw_rademacherSeq.measureReal_eq hE₀'_meas
    change 0 < P.real {ω | IsCRecurrentAt a X₀ ((2 / 3) * C) fun k ↦ X k ω}
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ha_diff).2 (C / 6) (by positivity))
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos_E₀ (by norm_num : (7 / 8 : ℝ) < 1)
  let seq := jumpSeq a ha_top C N₁
  have hseq_mono : StrictMono seq := strictMono_jumpSeq a ha_top C N₁
  let K : ℕ := seq (3 * M) + 1
  let idx : ℕ → Fin K := fun m ↦
    ⟨seq (min m (3 * M)), Nat.lt_succ_of_le (hseq_mono.monotone (Nat.min_le_right _ _))⟩
  let i₁ : ℕ → Fin K := fun r ↦ idx (3 * r)
  let i₂ : ℕ → Fin K := fun r ↦ idx (3 * r + 1)
  let i₃ : ℕ → Fin K := fun r ↦ idx (3 * r + 2)
  have hi₁_val : ∀ r < M, (i₁ r).1 = seq (3 * r) := fun r hr ↦ by
    dsimp [i₁, idx]; rw [Nat.min_eq_left (by omega)]
  have hi₂_val : ∀ r < M, (i₂ r).1 = seq (3 * r + 1) := fun r hr ↦ by
    dsimp [i₂, idx]; rw [Nat.min_eq_left (by omega)]
  have hi₃_val : ∀ r < M, (i₃ r).1 = seq (3 * r + 2) := fun r hr ↦ by
    dsimp [i₃, idx]; rw [Nat.min_eq_left (by omega)]
  have hdistinct : ∀ r < M, i₁ r ≠ i₂ r ∧ i₁ r ≠ i₃ r ∧ i₂ r ≠ i₃ r := by
    intro r hr
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val h; rw [hi₁_val r hr, hi₂_val r hr] at hv
      exact absurd (hseq_mono.injective hv) (by omega)
    · intro h; have hv := congrArg Fin.val h; rw [hi₁_val r hr, hi₃_val r hr] at hv
      exact absurd (hseq_mono.injective hv) (by omega)
    · intro h; have hv := congrArg Fin.val h; rw [hi₂_val r hr, hi₃_val r hr] at hv
      exact absurd (hseq_mono.injective hv) (by omega)
  have hdisj : ∀ r₁ < M, ∀ r₂ < M, r₁ ≠ r₂ →
      ∀ x ∈ ({i₁ r₁, i₂ r₁, i₃ r₁} : Finset (Fin K)),
        x ∉ ({i₁ r₂, i₂ r₂, i₃ r₂} : Finset (Fin K)) := by
    intro r₁ hr₁ r₂ hr₂ hr x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;>
      have hv := congrArg Fin.val h <;>
      simp only [hi₁_val r₁ hr₁, hi₂_val r₁ hr₁, hi₃_val r₁ hr₁,
        hi₁_val r₂ hr₂, hi₂_val r₂ hr₂, hi₃_val r₂ hr₂] at hv <;>
      have hinj := hseq_mono.injective hv <;> omega
  let badWords : Finset (Fin K → Bool) :=
    Finset.univ.filter fun y ↦ ∀ r < M,
      ¬ (y (i₁ r) = false ∧ y (i₂ r) = true ∧ y (i₃ r) = false)
  let goodWords : Finset (Fin K → Bool) := Finset.univ \ badWords
  have h_ae_cover : ∀ᵐ ξ ∂(rademacherSeqMeasure ℕ), ∃ y : Fin K → Bool, ξ ∈ wordCylinder K y := by
    have h_all : ∀ᵐ ξ ∂(rademacherSeqMeasure ℕ), ∀ j : Fin K, ξ j.1 = 1 ∨ ξ j.1 = -1 :=
      ae_all_iff.mpr fun j ↦ isRademacherSeq_eval.ae_eq_one_or_neg_one j.1
    filter_upwards [h_all] with ξ hξ
    refine ⟨fun j ↦ decide (ξ j.1 = 1), fun j ↦ ?_⟩
    rcases hξ j with h1 | hm1
    · simp [h1]
    · simp [hm1, show ((-1 : ℝ) = 1) ↔ False by norm_num]
  have h_sum_all : (rademacherSeqMeasure ℕ).real E₀ =
      ∑ y : Fin K → Bool, (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y) := by
    have h_eq : (rademacherSeqMeasure ℕ).real E₀ =
        (rademacherSeqMeasure ℕ).real (⋃ y : Fin K → Bool, E₀ ∩ wordCylinder K y) := by
      refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [h_ae_cover] with ξ ⟨y, hy⟩
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨y, h, hy⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [h_eq, measureReal_iUnion_fintype]
    · intro y₁ y₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ξ h₁ h₂
      apply hne; ext j
      have hc : boolStep (y₁ j) = boolStep (y₂ j) := (h₁.2 j).symm.trans (h₂.2 j)
      cases h_y1 : y₁ j <;> cases h_y2 : y₂ j <;> simp_all <;> norm_num at hc
    · intro y; exact hE₀_meas.inter (measurableSet_wordCylinder K y)
  have h_bad_le : ∑ y ∈ badWords, (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y) ≤
      (7 / 8 : ℝ) ^ M := by
    calc ∑ y ∈ badWords, (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y)
        ≤ ∑ y ∈ badWords, (rademacherSeqMeasure ℕ).real (wordCylinder K y) :=
          Finset.sum_le_sum fun y _ ↦
            measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      _ = (badWords.card : ℝ) * (1 / 2 : ℝ) ^ K := by
          simp_rw [rademacherSeq_wordCylinder_real K, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 / 8 : ℝ) ^ M := by
          have hcard := card_bad_triple_words i₁ i₂ i₃ hdistinct hdisj
          have hcard_real : (8 : ℝ) ^ M * (badWords.card : ℝ) = (7 : ℝ) ^ M * (2 : ℝ) ^ K := by
            exact_mod_cast hcard
          have h8_pos : (0 : ℝ) < (8 : ℝ) ^ M := by positivity
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
          rw [div_pow, one_pow, mul_one_div, div_pow, div_le_div_iff₀ h2_pos h8_pos]
          linarith
  have h_good_pos :
      0 < ∑ y ∈ goodWords, (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y) := by
    have hsplit := Finset.sum_sdiff (s₁ := badWords) (s₂ := Finset.univ)
      (f := fun y ↦ (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y)) (Finset.subset_univ _)
    linarith [h_sum_all, h_bad_le, hM]
  obtain ⟨y₀, hy₀_good, hy₀_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt h_good_pos)
  have hy₀_pos : 0 < (rademacherSeqMeasure ℕ).real (E₀ ∩ wordCylinder K y₀) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hy₀_ne)
  have hy₀_exists : ∃ r < M, y₀ (i₁ r) = false ∧ y₀ (i₂ r) = true ∧ y₀ (i₃ r) = false := by
    simpa only [goodWords, badWords, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      true_and, not_forall, not_not, exists_prop] using hy₀_good
  obtain ⟨r₀, hr₀_lt, hy1, hy2, hy3⟩ := hy₀_exists
  let u₀ : ℝ := prefixWordSum a y₀
  have h_pref_walk : ∀ (y : Fin K → Bool) (ξ : RademacherSeq ℕ),
      ξ ∈ wordCylinder K y → ∀ m ≥ K,
        aWalk a X₀ m ξ = prefixWordSum a y + ∑ i ∈ Finset.Ico K m, a i * ξ i := by
    intro y ξ hξy m hm
    rw [aWalk_def, ← Finset.sum_range_add_sum_Ico _ hm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [X₀]
    rw [hξy j]
  have h_sub_union : E₀ ∩ wordCylinder K y₀ ⊆
      (wordCylinder K y₀ ∩ tailInIccEvent a K u₀ 0 C) ∪
        (wordCylinder K y₀ ∩ tailInIccEvent a K u₀ (-C) 0) := by
    intro ξ ⟨hξE, hξy⟩
    have hfreq : ∃ᶠ m in atTop, K ≤ m ∧ |aWalk a X₀ m ξ| ≤ C :=
      (eventually_ge_atTop K).and_frequently hξE
    have hfreq' : ∃ᶠ m in atTop,
        u₀ + ∑ i ∈ Finset.Ico K m, a i * ξ i ∈ Set.Icc 0 C ∪ Set.Icc (-C) 0 := by
      refine hfreq.mono fun m ⟨hmK, hmC⟩ ↦ ?_
      rw [← h_pref_walk y₀ ξ hξy m hmK]
      rcases abs_le.mp hmC with ⟨hlo, hhi⟩
      rcases le_total 0 (aWalk a X₀ m ξ) with h0 | h0
      · exact Or.inl ⟨h0, hhi⟩
      · exact Or.inr ⟨hlo, h0⟩
    rcases Filter.frequently_or_distrib.mp hfreq' with hpos_f | hneg_f
    · exact Or.inl ⟨hξy, hpos_f⟩
    · exact Or.inr ⟨hξy, hneg_f⟩
  have h_tail_union_pos :
      0 < (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ 0 C) +
        (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ (-C) 0) := by
    have h1 := measureReal_mono h_sub_union (measure_ne_top (rademacherSeqMeasure ℕ) _)
    have h2 := measureReal_union_le (μ := rademacherSeqMeasure ℕ)
      (wordCylinder K y₀ ∩ tailInIccEvent a K u₀ 0 C)
      (wordCylinder K y₀ ∩ tailInIccEvent a K u₀ (-C) 0)
    rw [rademacherSeq_wordCylinder_inter_tailInIcc, rademacherSeq_wordCylinder_inter_tailInIcc,
      ← mul_add] at h2
    have hpow_pos : 0 < (1 / 2 : ℝ) ^ K := by positivity
    have hmul_pos : 0 < (1 / 2 : ℝ) ^ K *
        ((rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ 0 C) +
          (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ (-C) 0)) :=
      lt_of_lt_of_le hy₀_pos (h1.trans h2)
    exact (mul_pos_iff_of_pos_left hpow_pos).mp hmul_pos
  have hb1 := nextJumpIndex_bounds ha_top hC (jumpSeq_ge_init a ha_top C N₁ (3 * r₀)) hN₁
  have hb2 := nextJumpIndex_bounds ha_top hC (jumpSeq_ge_init a ha_top C N₁ (3 * r₀ + 1)) hN₁
  change C / 6 ≤ a (seq (3 * r₀ + 1)) - a (seq (3 * r₀)) ∧
    a (seq (3 * r₀ + 1)) - a (seq (3 * r₀)) ≤ C / 3 at hb1
  change C / 6 ≤ a (seq (3 * r₀ + 2)) - a (seq (3 * r₀ + 1)) ∧
    a (seq (3 * r₀ + 2)) - a (seq (3 * r₀ + 1)) ≤ C / 3 at hb2
  rw [← hi₁_val r₀ hr₀_lt, ← hi₂_val r₀ hr₀_lt] at hb1
  rw [← hi₂_val r₀ hr₀_lt, ← hi₃_val r₀ hr₀_lt] at hb2
  obtain ⟨h12, _, h23⟩ := hdistinct r₀ hr₀_lt
  by_cases h_pos_branch : 0 < (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ 0 C)
  · let y_plus : Fin K → Bool :=
      fun j ↦ if j = i₁ r₀ then true else if j = i₂ r₀ then false else y₀ j
    have hdiff_plus : prefixWordSum a y_plus - u₀ = 2 * (a (i₁ r₀).1 - a (i₂ r₀).1) := by
      dsimp [u₀, prefixWordSum, y_plus]
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i₁ r₀)),
        ← Finset.add_sum_erase (Finset.univ.erase (i₁ r₀)) _
          (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (i₁ r₀)).erase (i₂ r₀),
          (a x.1 * boolStep
            (if x = i₁ r₀ then true else if x = i₂ r₀ then false else y₀ x) -
            a x.1 * boolStep (y₀ x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        simp [hx.1, hx.2.1]
      rw [hrest]
      simp [hy1, hy2, h12.symm]
      ring
    have hsub_E' : wordCylinder K y_plus ∩ tailInIccEvent a K u₀ 0 C ⊆ E₀' := by
      intro ξ ⟨hξy, hξt⟩
      have hfreq := (eventually_ge_atTop K).and_frequently hξt
      refine hfreq.mono fun m ⟨hmK, hm⟩ ↦ ?_
      rw [h_pref_walk y_plus ξ hξy m hmK, abs_le]
      rcases hm with ⟨hlo, hhi⟩
      constructor <;> linarith [hb1.1, hb1.2, hdiff_plus]
    have hmeas_le := measureReal_mono hsub_E' (measure_ne_top (rademacherSeqMeasure ℕ) _)
    rw [rademacherSeq_wordCylinder_inter_tailInIcc] at hmeas_le
    exact lt_of_lt_of_le (by positivity) hmeas_le
  · have h_neg_branch : 0 < (rademacherSeqMeasure ℕ).real (tailInIccEvent a K u₀ (-C) 0) := by
      linarith
    let y_minus : Fin K → Bool :=
      fun j ↦ if j = i₂ r₀ then false else if j = i₃ r₀ then true else y₀ j
    have hdiff_minus : prefixWordSum a y_minus - u₀ = 2 * (a (i₃ r₀).1 - a (i₂ r₀).1) := by
      dsimp [u₀, prefixWordSum, y_minus]
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (i₂ r₀)),
        ← Finset.add_sum_erase (Finset.univ.erase (i₂ r₀)) _
          (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase (i₂ r₀)).erase (i₃ r₀),
          (a x.1 * boolStep
            (if x = i₂ r₀ then false else if x = i₃ r₀ then true else y₀ x) -
            a x.1 * boolStep (y₀ x)) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase] at hx
        simp [hx.1, hx.2.1]
      rw [hrest]
      simp [hy2, hy3, h23.symm]
      ring
    have hsub_E' : wordCylinder K y_minus ∩ tailInIccEvent a K u₀ (-C) 0 ⊆ E₀' := by
      intro ξ ⟨hξy, hξt⟩
      have hfreq := (eventually_ge_atTop K).and_frequently hξt
      refine hfreq.mono fun m ⟨hmK, hm⟩ ↦ ?_
      rw [h_pref_walk y_minus ξ hξy m hmK, abs_le]
      rcases hm with ⟨hlo, hhi⟩
      constructor <;> linarith [hb2.1, hb2.2, hdiff_minus]
    have hmeas_le := measureReal_mono hsub_E' (measure_ne_top (rademacherSeqMeasure ℕ) _)
    rw [rademacherSeq_wordCylinder_inter_tailInIcc] at hmeas_le
    exact lt_of_lt_of_le (by positivity) hmeas_le

/-- **Theorem 1** (Section 1, lines 98–100): suppose `a n → +∞` and `|a (n + 1) - a n| → 0`. If an
`a`-walk is `C`-recurrent with positive probability for some `C > 0`, then it is `C'`-recurrent
with positive probability for every `C' > 0`. -/
theorem cRecurrent_pos_of_pos {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (ha_diff : Tendsto (fun n ↦ |a (n + 1) - a n|) atTop (𝓝 0))
    {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C')
    (hpos : 0 < P.real {ω | IsCRecurrentAt a X C ω}) :
    0 < P.real {ω | IsCRecurrentAt a X C' ω} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos hC' hC) (by norm_num : (2 / 3 : ℝ) < 1)
  have hstep : ∀ k : ℕ, 0 < P.real {ω | IsCRecurrentAt a X ((2 / 3 : ℝ) ^ k * C) ω} := by
    intro k
    induction k with
    | zero => simpa using hpos
    | succ k ih =>
        have hCk : 0 < (2 / 3 : ℝ) ^ k * C := by positivity
        have hred := cRecurrent_two_thirds_pos_of_pos hX ha_top ha_diff hCk ih
        have hpow : (2 / 3 : ℝ) ^ (k + 1) * C = (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * C) := by
          rw [pow_succ]; ring
        rw [hpow]
        exact hred
  have hd_le : (2 / 3 : ℝ) ^ d * C ≤ C' := by
    have := (lt_div_iff₀ hC).mp hd
    linarith
  have hsub : {ω | IsCRecurrentAt a X ((2 / 3 : ℝ) ^ d * C) ω} ⊆
      {ω | IsCRecurrentAt a X C' ω} := fun _ hω ↦ hω.mono hd_le
  exact lt_of_lt_of_le (hstep d) (measureReal_mono hsub (measure_ne_top P _))

end ThresholdInvariance

end Papers.arxiv_2205_14996
