module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su-Chan Park, Joachim Krug, Léo Touzo,
   Peter Mörters, "Branching with selection and mutation I: Mutant fitness of Fr\'echet type",
   arXiv:2212.02631, https://arxiv.org/abs/2212.02631, DOI:
   https://doi.org/10.1007/s10955-023-03125-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02631.UpperBoundSetup

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Upper Bound Invariants, Lookback Estimates, and `GoodState`

Formalizes the sharpened birth threshold `upBirthK`, the tagged-state validity invariant
`ValidTaggedSet`, the population/fitness sum decompositions (`popSize_mmmUntag_le_sum`,
`totalFitness_mmmUntag_le_sum`), the lookback exponent bounds (`initBound`, `zeroBound`,
`midBound`), and the single-step good-state envelope `GoodState` (`totalFitness_le_of_goodState`,
`popSize_le_of_goodState`) from `arXiv:2212.02631` (`fre_arxiv.tex`) under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

/-! ### 1. Sharpened Birth Threshold `upBirthK` and Tagged-State Invariant -/

section InvariantAndThreshold

/-- Sharpened newborn-mutant count threshold `K_{n, m} = f ^ (χ'_m - (1 + ε / 4) * κ_{n - 1, m})`
for `1 ≤ n ≤ upNHat α ε` at generation `m`. -/
def upBirthK (α ε f : ℝ) (n m : ℕ) : ℝ :=
  f ^ (upChi (upAlpha' α ε) m - (1 + ε / 4) * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1) m)

/-- Definitional unfolding of `upBirthK`. -/
theorem upBirthK_def : upBirthK = fun α ε f n m ↦
    f ^ (upChi (upAlpha' α ε) m -
      (1 + ε / 4) * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1) m) := by
  rfl

/-- Pointwise evaluation of `upBirthK`. -/
@[simp, grind =] theorem upBirthK_apply (α ε f : ℝ) (n m : ℕ) :
    upBirthK α ε f n m = f ^ (upChi (upAlpha' α ε) m -
      (1 + ε / 4) * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1) m) := by
  rfl

/-- `0 < upBirthK α ε f n m` whenever `0 < f`. -/
theorem upBirthK_pos {f : ℝ} (hf : 0 < f) (α ε : ℝ) (n m : ℕ) :
    0 < upBirthK α ε f n m := by
  rw [upBirthK_apply]; exact Real.rpow_pos_of_pos hf _

/-- `0 < upKappa α' Δ n t` for all parameters. -/
theorem upKappa_pos (α' Δ : ℝ) (n t : ℕ) : 0 < upKappa α' Δ n t := by
  rw [upKappa_apply]; exact Real.exp_pos _

/-- `0 < upChi α' t` for all parameters. -/
theorem upChi_pos (α' : ℝ) (t : ℕ) : 0 < upChi α' t := by
  rw [upChi_apply]; exact Real.exp_pos _

/-- Atom-level invariant for a tagged individual `(fitness, classIdx, genTag)` at step `k`. -/
def ValidAtom (α ε f : ℝ) (k : ℕ) (u : ℝ × ℕ × ℕ) : Prop :=
  1 ≤ u.2.2 ∧ u.2.2 ≤ k + 1 ∧
    (u.2.2 = 1 → u.2.1 < timeLag (upAlpha' α ε) ∧
      u.1 = upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) u.2.1) ∧
    (∀ k_m ∈ Finset.Icc 1 k, u.2.2 = k_m + 1 →
      u.2.1 ≤ upNHat α ε + 1 ∧
        (u.2.1 ≤ upNHat α ε →
          u.1 ≤ upThreshold α (upAlpha' α ε) ε (upDelta α ε) f u.2.1
            (timeLag (upAlpha' α ε) - 1 + k_m)))

/-- Definitional unfolding of `ValidAtom`. -/
theorem validAtom_def (α ε f : ℝ) (k : ℕ) : ValidAtom α ε f k = fun u : ℝ × ℕ × ℕ ↦
    1 ≤ u.2.2 ∧ u.2.2 ≤ k + 1 ∧
      (u.2.2 = 1 → u.2.1 < timeLag (upAlpha' α ε) ∧
        u.1 = upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) u.2.1) ∧
      (∀ k_m ∈ Finset.Icc 1 k, u.2.2 = k_m + 1 →
        u.2.1 ≤ upNHat α ε + 1 ∧
          (u.2.1 ≤ upNHat α ε →
            u.1 ≤ upThreshold α (upAlpha' α ε) ε (upDelta α ε) f u.2.1
              (timeLag (upAlpha' α ε) - 1 + k_m))) := by
  rfl

/-- Characterization of `ValidAtom α ε f k u`. -/
@[simp, grind =] theorem validAtom_iff (α ε f : ℝ) (k : ℕ) (u : ℝ × ℕ × ℕ) :
    ValidAtom α ε f k u ↔
      1 ≤ u.2.2 ∧ u.2.2 ≤ k + 1 ∧
        (u.2.2 = 1 → u.2.1 < timeLag (upAlpha' α ε) ∧
          u.1 = upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) u.2.1) ∧
        (∀ k_m ∈ Finset.Icc 1 k, u.2.2 = k_m + 1 →
          u.2.1 ≤ upNHat α ε + 1 ∧
            (u.2.1 ≤ upNHat α ε →
              u.1 ≤ upThreshold α (upAlpha' α ε) ε (upDelta α ε) f u.2.1
                (timeLag (upAlpha' α ε) - 1 + k_m))) := by
  rfl

/-- State-level invariant for tagged `MMM` populations at step `k`. -/
def ValidTaggedSet (α ε f : ℝ) (k : ℕ) : Set TaggedMmmState :=
  {s : TaggedMmmState | ∀ u ∈ s, ValidAtom α ε f k u}

/-- Definitional unfolding of `ValidTaggedSet`. -/
theorem validTaggedSet_def (α ε f : ℝ) (k : ℕ) :
    ValidTaggedSet α ε f k = {s : TaggedMmmState | ∀ u ∈ s, ValidAtom α ε f k u} := by
  rfl

/-- Membership characterization for `ValidTaggedSet`. -/
@[simp, grind =] theorem mem_validTaggedSet_iff (α ε f : ℝ) (k : ℕ) (s : TaggedMmmState) :
    s ∈ ValidTaggedSet α ε f k ↔ ∀ u ∈ s, ValidAtom α ε f k u := by
  rfl

/-- Measurability of `ValidTaggedSet α ε f k`. -/
theorem measurableSet_validTaggedSet (α ε f : ℝ) (k : ℕ) :
    MeasurableSet (ValidTaggedSet α ε f k) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have heq : ValidTaggedSet α ε f k = ⋃ len : ℕ,
      (List.ofFn : (Fin len → ℝ × ℕ × ℕ) → TaggedMmmState) ''
        ⋂ i : Fin len, {g : Fin len → ℝ × ℕ × ℕ | ValidAtom α ε f k (g i)} := by
    ext s
    simp only [ValidTaggedSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_iInter]
    refine ⟨fun hs ↦ ⟨s.length, fun i ↦ s[i], fun i ↦ hs s[i] (List.getElem_mem _),
        List.ofFn_getElem⟩, ?_⟩
    rintro ⟨len, g, hg, rfl⟩ u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact hg i
  rw [heq]
  refine MeasurableSet.iUnion fun len ↦
    (measurableEmbedding_listOfFn len).measurableSet_image.mpr (MeasurableSet.iInter fun i ↦ ?_)
  let fst := fun g : Fin len → ℝ × ℕ × ℕ ↦ (g i).1
  let cls := fun g : Fin len → ℝ × ℕ × ℕ ↦ (g i).2.1
  let tag := fun g : Fin len → ℝ × ℕ × ℕ ↦ (g i).2.2
  have hfst : Measurable fst := measurable_fst.comp (measurable_pi_apply i)
  have hcls : Measurable cls := measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
  have htag : Measurable tag := measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  have hset : {g : Fin len → ℝ × ℕ × ℕ | ValidAtom α ε f k (g i)} =
      tag ⁻¹' {t : ℕ | 1 ≤ t ∧ t ≤ k + 1} ∩
        (tag ⁻¹' {1}ᶜ ∪ ⋃ r : Fin T, cls ⁻¹' {r.1} ∩ fst ⁻¹' {upGamma α α' Δ f nHat r.1}) ∩
        ⋂ k_m ∈ Finset.Icc 1 k, tag ⁻¹' {k_m + 1}ᶜ ∪
          (cls ⁻¹' {c : ℕ | c ≤ nHat + 1} ∩ ⋂ n ∈ Finset.range (nHat + 1),
            cls ⁻¹' {n}ᶜ ∪ {g | fst g ≤ upThreshold α α' ε Δ f n (T - 1 + k_m)}) := by
    ext g
    simp only [validAtom_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Fin.exists_iff]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, ?_⟩, fun k_m hk ↦ ?_⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun h ↦ ?_, fun k_m hk hkm ↦ ?_⟩⟩
    · by_cases ht : tag g = 1
      · exact Or.inr ⟨cls g, (h3 ht).1, rfl, (h3 ht).2⟩
      · exact Or.inl ht
    · by_cases ht : tag g = k_m + 1
      · refine Or.inr ⟨(h4 k_m hk ht).1, fun n hn ↦ ?_⟩
        by_cases hcn : cls g = n
        · have hcn' : (g i).2.1 = n := hcn
          have h4' := (h4 k_m hk ht).2 (hcn' ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
          exact Or.inr (by dsimp only [fst]; rw [← hcn']; exact h4')
        · exact Or.inl hcn
      · exact Or.inl ht
    · obtain hne | ⟨r, hr, hcr, hfr⟩ := h3
      · exact absurd h hne
      · have hcr' : (g i).2.1 = r := hcr
        exact ⟨hcr' ▸ hr, by dsimp only [fst] at hfr; rw [hcr', hfr]⟩
    · obtain hne | ⟨hle, hn⟩ := h4 k_m hk
      · exact absurd hkm hne
      · exact ⟨hle, fun hcn ↦ hn (cls g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hcn)) |>.elim
          (fun hc ↦ absurd rfl hc) id⟩
  rw [hset]
  refine ((htag MeasurableSet.of_discrete).inter
    ((htag (measurableSet_singleton 1).compl).union (MeasurableSet.iUnion fun r : Fin T ↦
      (hcls (measurableSet_singleton r.1)).inter
        (hfst (measurableSet_singleton (upGamma α α' Δ f nHat r.1)))))).inter ?_
  exact MeasurableSet.biInter (Finset.Icc 1 k).countable_toSet fun k_m _ ↦
    (htag (measurableSet_singleton (k_m + 1)).compl).union
      ((hcls MeasurableSet.of_discrete).inter
        (MeasurableSet.biInter (Finset.range (nHat + 1)).countable_toSet fun n _ ↦
          (hcls (measurableSet_singleton n).compl).union
            (measurableSet_le hfst measurable_const)))

/-- The initial tagged state `tildeInit α ε f` satisfies `ValidTaggedSet α ε f 0`. -/
theorem validTaggedSet_tildeInit (α ε f : ℝ) :
    tildeInit α ε f ∈ ValidTaggedSet α ε f 0 := by
  intro u hu
  rw [tildeInit_apply, List.mem_flatMap] at hu
  obtain ⟨m, _, hm⟩ := hu
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hm
  refine (validAtom_iff _ _ _ _ _).mpr ⟨le_rfl, le_rfl, fun _ ↦ ⟨m.2, rfl⟩, fun k_m hk _ ↦ ?_⟩
  simp at hk

private lemma validTaggedSet_step (α ε f : ℝ) (k : ℕ) {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f k) (m : Fin s.length → ℕ) (c : ℕ → Bool × ℝ) :
    taggedMmmStepFn α ε f k (fun i ↦ s[i]) m c ∈ ValidTaggedSet α ε f (k + 1) := by
  intro u hu
  rw [taggedMmmStepFn_apply, List.mem_flatMap] at hu
  obtain ⟨i, _, hi⟩ := hu
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hi
  rw [validAtom_iff]
  by_cases hb : (c (globalOffset m i + r.1)).1 = true
  · simp only [hb, ite_true]
    refine ⟨by omega, by omega, fun h ↦ by omega, fun k_m hk hkm ↦ ?_⟩
    have hk_mem := Finset.mem_Icc.mp hk
    obtain rfl : k_m = k + 1 := by omega
    exact ⟨upClassOf_le _ _ _ _ _ _ _, fun hn ↦ le_upThreshold_of_upClassOf_eq rfl hn⟩
  · have hbf := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false]
    have hsi := (validAtom_iff _ _ _ _ _).mp (hs s[i] (List.getElem_mem i.2))
    have hle : s[i].2.2 ≤ k + 1 := hsi.2.1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    refine ⟨hsi.1, by omega, hsi.2.2.1, fun k_m hk hkm ↦ ?_⟩
    have hsi_le : s[i].2.2 ≤ k + 1 := hsi.2.1
    have hkm_le : k_m ≤ k := by omega
    exact hsi.2.2.2 k_m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkm_le⟩) hkm

/-- One step of `taggedMmmKernel` preserves `ValidTaggedSet`. -/
theorem taggedMmmKernel_validTaggedSet_compl_eq_zero (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (α ε f : ℝ) (k : ℕ) {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f k) :
    taggedMmmKernel β μ α ε f k s (ValidTaggedSet α ε f (k + 1))ᶜ = 0 := by
  have hm : Measurable (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
      taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) :=
    (measurable_taggedMmmStepFn α ε f k s.length).comp measurable_prodMk_left
  rw [taggedMmmKernel_apply,
    Measure.map_apply hm (measurableSet_validTaggedSet α ε f (k + 1)).compl,
    show (fun p : (Fin s.length → ℕ) × (ℕ → Bool × ℝ) ↦
        taggedMmmStepFn α ε f k (fun i : Fin s.length ↦ s[i]) p.1 p.2) ⁻¹'
        (ValidTaggedSet α ε f (k + 1))ᶜ = ∅ from by
      ext ⟨m, c⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact validTaggedSet_step α ε f k hs m c,
    measure_empty]

/-- Valid tagged states at step `k_m ≥ 1` satisfy `invBound n k_m (upThreshold ...)` for
`n ≤ upNHat α ε`. -/
theorem invBound_of_validTaggedSet_of_le {α ε f : ℝ} {k_m n : ℕ} {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f k_m) (hk : 1 ≤ k_m) (hn : n ≤ upNHat α ε) :
    s ∈ invBound n k_m (upThreshold α (upAlpha' α ε) ε (upDelta α ε) f n
      (timeLag (upAlpha' α ε) - 1 + k_m)) := by
  rw [mem_invBound_iff]
  intro u hu h1 h2
  rw [← h1]
  exact (((validAtom_iff _ _ _ _ _).mp (hs u hu)).2.2.2 k_m
    (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) h2).2 (h1 ▸ hn)

/-- Any state with `classCount n k_m s = 0` vacuously lies in `invBound n k_m b`. -/
theorem invBound_of_classCount_eq_zero {n k_m : ℕ} {s : TaggedMmmState}
    (h0 : classCount n k_m s = 0) (b : ℝ) : s ∈ invBound n k_m b := by
  rw [mem_invBound_iff]
  intro u hu h1 h2
  exfalso
  have hmem : u ∈ s.filter (fun v ↦ v.2.1 == n && v.2.2 == k_m + 1) :=
    List.mem_filter.mpr ⟨hu, by simp [h1, h2]⟩
  have hpos : 0 < classCount n k_m s := by
    rw [classCount_apply]; exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  omega

/-- Valid initial tagged states satisfy `invBound r 0 (upGamma ... r)`. -/
theorem invBound_zero_of_validTaggedSet {α ε f : ℝ} {r : ℕ} {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f 0) :
    s ∈ invBound r 0 (upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) r) := by
  rw [mem_invBound_iff]
  intro u hu h1 h2
  have heq := (((validAtom_iff _ _ _ _ _).mp (hs u hu)).2.2.1 h2).2
  rw [h1] at heq
  exact heq.le

private lemma classCount_cons (n k_m : ℕ) (u : ℝ × ℕ × ℕ) (s : TaggedMmmState) :
    classCount n k_m (u :: s) =
      classCount n k_m s + (if u.2.1 = n ∧ u.2.2 = k_m + 1 then 1 else 0) := by
  rw [classCount_apply, classCount_apply]
  by_cases h : u.2.1 = n ∧ u.2.2 = k_m + 1
  · have ht : (u.2.1 == n && u.2.2 == k_m + 1) = true := by simp [h]
    rw [List.filter_cons, ht, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, List.length_cons,
      ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
  · have hf : (u.2.1 == n && u.2.2 == k_m + 1) = false := by
      by_cases h1 : u.2.1 = n <;> by_cases h2 : u.2.2 = k_m + 1 <;> simp_all
    rw [List.filter_cons, hf, ite_eq_right_iff.mpr fun hc ↦ absurd hc Bool.false_ne_true,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h, add_zero]

/-- Initial class count bound on `tildeInit α ε f` when `0 ≤ f`. -/
theorem classCount_tildeInit_le (α ε : ℝ) {f : ℝ} (hf : 0 ≤ f) (r : ℕ) :
    (classCount r 0 (tildeInit α ε f) : ℝ) ≤
      upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) r ^
        (timeLag (upAlpha' α ε) - r - 1) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have hcc : classCount r 0 (tildeInit α ε f) =
      ∑ m : Fin T, if m.1 = r then
        Nat.floor (upGamma α α' Δ f nHat r ^ (T - r - 1)) else 0 := by
    rw [classCount_apply, tildeInit_apply, List.filter_flatMap, List.length_flatMap,
      ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.1 = r
    · subst hm
      have ht : ((upGamma α α' Δ f nHat m.1, m.1, 1).2.1 == m.1 &&
          (upGamma α α' Δ f nHat m.1, m.1, 1).2.2 == 0 + 1) = true := by simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        List.filter_replicate_of_pos (p := fun u : ℝ × ℕ × ℕ ↦ u.2.1 == m.1 && u.2.2 == 0 + 1)
          ht, List.length_replicate]
    · have hf' : ¬((upGamma α α' Δ f nHat m.1, m.1, 1).2.1 == r &&
          (upGamma α α' Δ f nHat m.1, m.1, 1).2.2 == 0 + 1) = true := by simp [hm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
        List.filter_replicate_of_neg (p := fun u : ℝ × ℕ × ℕ ↦ u.2.1 == r && u.2.2 == 0 + 1) hf',
        List.length_nil]
  rw [hcc]
  by_cases hr : r < T
  · rw [Finset.sum_eq_single ⟨r, hr⟩
        (fun m _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Nat.floor_le (pow_nonneg (upGamma_nonneg hf _ _ _ _ _) _)
  · rw [Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      Nat.cast_zero]
    exact pow_nonneg (upGamma_nonneg hf _ _ _ _ _) _

private lemma sum_ite_init_eq {A : Type*} [AddCommMonoid A] (u : ℝ × ℕ × ℕ) (T : ℕ)
    (hu1 : u.2.2 = 1) (hur : u.2.1 < T) (f : ℕ → A) :
    (∑ r ∈ Finset.range T, if u.2.1 = r ∧ u.2.2 = 0 + 1 then f r else 0) = f u.2.1 := by
  rw [Finset.sum_eq_single u.2.1
      (fun r _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hne)
      (fun h ↦ absurd (Finset.mem_range.mpr hur) h),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hu1⟩ h]

private lemma sum_ite_class_eq {A : Type*} [AddCommMonoid A] (u : ℝ × ℕ × ℕ) (k N : ℕ)
    (hk : u.2.2 - 1 ∈ Finset.Icc 1 k) (hu : u.2.1 < N) (f : ℕ → ℕ → A) :
    (∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range N,
      if u.2.1 = n ∧ u.2.2 = k_m + 1 then f n k_m else 0) = f u.2.1 (u.2.2 - 1) := by
  have h1 : 1 ≤ u.2.2 - 1 := (Finset.mem_Icc.mp hk).1
  rw [Finset.sum_eq_single (u.2.2 - 1)
      (fun k_m _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by omega : k_m = u.2.2 - 1) hne)
      (fun h ↦ absurd hk h),
    Finset.sum_eq_single u.2.1
      (fun n _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hne)
      (fun h ↦ absurd (Finset.mem_range.mpr hu) h),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, by omega⟩ h]

private lemma popSize_mmmUntag_eq_sum (α ε f : ℝ) (k : ℕ) {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f k) :
    popSize (mmmUntag k s) =
      (∑ r ∈ Finset.range (timeLag (upAlpha' α ε)), classCount r 0 s) +
        ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (upNHat α ε + 2), classCount n k_m s := by
  let T := timeLag (upAlpha' α ε)
  let nHat := upNHat α ε
  induction s with
  | nil => simp [popSize_apply, classCount_apply]
  | cons u s ih =>
    have hu := (validAtom_iff _ _ _ _ _).mp (hs u List.mem_cons_self)
    have hs' := ih fun v hv ↦ hs v (List.mem_cons_of_mem _ hv)
    rw [popSize_apply, mmmUntag_length, List.length_cons, ← mmmUntag_length k s,
      ← popSize_apply, hs']
    simp_rw [classCount_cons, Finset.sum_add_distrib]
    rcases Nat.eq_or_lt_of_le hu.1 with hu1 | hu1
    · have h1 := sum_ite_init_eq u T hu1.symm (hu.2.2.1 hu1.symm).1 (fun _ ↦ 1)
      have h2 : (∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (nHat + 2),
          if u.2.1 = n ∧ u.2.2 = k_m + 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k_m hk ↦ Finset.sum_eq_zero fun n _ ↦ by
          have hk1 : 1 ≤ k_m := (Finset.mem_Icc.mp hk).1
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
      rw [h1, h2]; omega
    · have hk0_mem : u.2.2 - 1 ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨by omega, by have := hu.2.1; omega⟩
      have hn_le : u.2.1 ≤ nHat + 1 := (hu.2.2.2 (u.2.2 - 1) hk0_mem (by omega)).1
      have h1 : (∑ r ∈ Finset.range T, if u.2.1 = r ∧ u.2.2 = 0 + 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
      have h2 := sum_ite_class_eq u k (nHat + 2) hk0_mem (by omega) (fun _ _ ↦ 1)
      rw [h1, h2]; omega

private lemma popSize_mmmUntag_le_sum (α ε f : ℝ) (k : ℕ) {s : TaggedMmmState}
    (hs : s ∈ ValidTaggedSet α ε f k)
    (hzero : ∀ k_m ∈ Finset.Icc 1 k, classCount (upNHat α ε + 1) k_m s = 0) :
    popSize (mmmUntag k s) =
      (∑ r ∈ Finset.range (timeLag (upAlpha' α ε)), classCount r 0 s) +
        ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (upNHat α ε + 1), classCount n k_m s := by
  rw [popSize_mmmUntag_eq_sum α ε f k hs]
  congr 1
  refine Finset.sum_congr rfl fun k_m hk ↦ ?_
  rw [Finset.sum_range_succ, hzero k_m hk, add_zero]

private lemma totalFitness_mmmUntag_le_sum {f : ℝ} (hf : 0 ≤ f) (α ε : ℝ) (k : ℕ)
    {s : TaggedMmmState} (hs : s ∈ ValidTaggedSet α ε f k)
    (hzero : ∀ k_m ∈ Finset.Icc 1 k, classCount (upNHat α ε + 1) k_m s = 0) :
    totalFitness (mmmUntag k s) ≤
      (∑ r ∈ Finset.range (timeLag (upAlpha' α ε)), (classCount r 0 s : ℝ) *
          upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) r) +
        ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (upNHat α ε + 1),
          (classCount n k_m s : ℝ) *
            upThreshold α (upAlpha' α ε) ε (upDelta α ε) f n
              (timeLag (upAlpha' α ε) - 1 + k_m) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  induction s with
  | nil => simp [totalFitness_apply, classCount_apply]
  | cons u s ih =>
    have hu := (validAtom_iff _ _ _ _ _).mp (hs u List.mem_cons_self)
    have hzero_s : ∀ k_m ∈ Finset.Icc 1 k, classCount (upNHat α ε + 1) k_m s = 0 :=
      fun k_m hk ↦ by have hz := hzero k_m hk; rw [classCount_cons] at hz; omega
    have hu_not : ∀ k_m ∈ Finset.Icc 1 k, ¬(u.2.1 = nHat + 1 ∧ u.2.2 = k_m + 1) :=
      fun k_m hk h ↦ by
        have hz := hzero k_m hk
        rw [classCount_cons, ite_eq_left_iff.mpr fun hc ↦ absurd h hc] at hz
        omega
    have ihs := ih (fun v hv ↦ hs v (List.mem_cons_of_mem _ hv)) hzero_s
    have htot : totalFitness (mmmUntag k (u :: s)) =
        totalFitness (mmmUntag k s) + max u.1 0 := by
      rw [totalFitness_apply, mmmUntag_apply, List.map_cons, List.map_cons, List.sum_cons,
        ← mmmUntag_apply, ← totalFitness_apply, add_comm]
    rw [htot]
    simp_rw [classCount_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
      Finset.sum_add_distrib]
    rw [add_add_add_comm]
    refine add_le_add ihs ?_
    simp_rw [ite_mul, one_mul, zero_mul]
    rcases Nat.eq_or_lt_of_le hu.1 with hu1 | hu1
    · have hur := (hu.2.2.1 hu1.symm).1
      have hug := (hu.2.2.1 hu1.symm).2
      have hmax : max u.1 0 = upGamma α α' Δ f nHat u.2.1 := by
        rw [hug]; exact max_eq_left (upGamma_nonneg hf α α' Δ nHat u.2.1)
      have hsum1 := sum_ite_init_eq u T hu1.symm hur (upGamma α α' Δ f nHat)
      have hsum2 : (∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (nHat + 1),
          if u.2.1 = n ∧ u.2.2 = k_m + 1 then
            upThreshold α α' ε Δ f n (T - 1 + k_m) else 0) ≥ 0 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs
          · exact upThreshold_nonneg hf _ _ _ _ _ _
          · exact le_rfl
      dsimp only [α', T, nHat, Δ] at hmax hsum1 hsum2 ⊢
      linarith
    · have hk0_mem : u.2.2 - 1 ∈ Finset.Icc 1 k :=
        Finset.mem_Icc.mpr ⟨by omega, by have := hu.2.1; omega⟩
      have hspec := hu.2.2.2 (u.2.2 - 1) hk0_mem (by omega)
      have hne : u.2.1 ≠ nHat + 1 := fun h ↦ hu_not (u.2.2 - 1) hk0_mem ⟨h, by omega⟩
      have hn_le : u.2.1 ≤ nHat := by have := hspec.1; omega
      have hmax : max u.1 0 ≤ upThreshold α α' ε Δ f u.2.1 (T - 1 + (u.2.2 - 1)) :=
        max_le (hspec.2 hn_le) (upThreshold_nonneg hf _ _ _ _ _ _)
      have hsum1 : (∑ r ∈ Finset.range T,
          if u.2.1 = r ∧ u.2.2 = 0 + 1 then upGamma α α' Δ f nHat r else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by omega)
      have hsum2 := sum_ite_class_eq u k (nHat + 1) hk0_mem (by omega)
        (fun n k_m ↦ upThreshold α α' ε Δ f n (T - 1 + k_m))
      dsimp only [α', T, nHat, Δ] at hmax hsum1 hsum2 ⊢
      linarith

end InvariantAndThreshold

/-! ### 2. Lookback Exponent Inequalities and Single-Step `GoodState` -/

section LookbackAndGoodState

/-- Envelope bound for initial tagged class `r` after `i` steps. -/
def initBound (α ε : ℝ) (β : unitInterval) (f : ℝ) (r i : ℕ) : ℝ :=
  let α' := upAlpha' α ε
  let g := upGamma α α' (upDelta α ε) f (upNHat α ε) r
  if i = 0 then g ^ (timeLag α' - r - 1)
  else g ^ (timeLag α' - r - 1) * f ^ (ε * upChi α' r / α) *
    ((1 - (β : ℝ)) * g * f ^ (ε * upChi α' r / α)) ^ i

/-- Definitional unfolding of `initBound`. -/
theorem initBound_def : initBound = fun (α ε : ℝ) (β : unitInterval) (f : ℝ) (r i : ℕ) ↦
    let α' := upAlpha' α ε
    let g := upGamma α α' (upDelta α ε) f (upNHat α ε) r
    if i = 0 then g ^ (timeLag α' - r - 1)
    else g ^ (timeLag α' - r - 1) * f ^ (ε * upChi α' r / α) *
      ((1 - (β : ℝ)) * g * f ^ (ε * upChi α' r / α)) ^ i := by
  rfl

/-- Pointwise evaluation of `initBound`. -/
@[simp, grind =] theorem initBound_apply (α ε : ℝ) (β : unitInterval) (f : ℝ) (r i : ℕ) :
    initBound α ε β f r i =
      let α' := upAlpha' α ε
      let g := upGamma α α' (upDelta α ε) f (upNHat α ε) r
      if i = 0 then g ^ (timeLag α' - r - 1)
      else g ^ (timeLag α' - r - 1) * f ^ (ε * upChi α' r / α) *
        ((1 - (β : ℝ)) * g * f ^ (ε * upChi α' r / α)) ^ i := by
  rfl

/-- Envelope bound for bottom mutant class `0` born at step `k_m` observed at step `i`. -/
def zeroBound (α ε : ℝ) (β : unitInterval) (f : ℝ) (k_m i : ℕ) : ℝ :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let Δ := upDelta α ε
  let m := T - 1 + k_m
  if k_m = i then (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m
  else (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m * f ^ (ε * upKappa α' Δ 0 m / α) *
    ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 m * f ^ (ε * upKappa α' Δ 0 m / α)) ^ (i - k_m)

/-- Definitional unfolding of `zeroBound`. -/
theorem zeroBound_def : zeroBound = fun (α ε : ℝ) (β : unitInterval) (f : ℝ) (k_m i : ℕ) ↦
    let α' := upAlpha' α ε
    let T := timeLag α'
    let Δ := upDelta α ε
    let m := T - 1 + k_m
    if k_m = i then (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m
    else (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m * f ^ (ε * upKappa α' Δ 0 m / α) *
      ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 m *
        f ^ (ε * upKappa α' Δ 0 m / α)) ^ (i - k_m) := by
  rfl

/-- Pointwise evaluation of `zeroBound`. -/
@[simp, grind =] theorem zeroBound_apply (α ε : ℝ) (β : unitInterval) (f : ℝ) (k_m i : ℕ) :
    zeroBound α ε β f k_m i =
      let α' := upAlpha' α ε
      let T := timeLag α'
      let Δ := upDelta α ε
      let m := T - 1 + k_m
      if k_m = i then (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m
      else (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m * f ^ (ε * upKappa α' Δ 0 m / α) *
        ((1 - (β : ℝ)) * upThreshold α α' ε Δ f 0 m *
          f ^ (ε * upKappa α' Δ 0 m / α)) ^ (i - k_m) := by
  rfl

/-- Envelope bound for intermediate mutant class `n ∈ [1, upNHat α ε]` born at step `k_m` observed
at step `i`. -/
def midBound (α ε : ℝ) (β : unitInterval) (f : ℝ) (n k_m i : ℕ) : ℝ :=
  let α' := upAlpha' α ε
  let T := timeLag α'
  let Δ := upDelta α ε
  let m := T - 1 + k_m
  if k_m = i then upBirthK α ε f n m
  else upBirthK α ε f n m * f ^ (ε * upKappa α' Δ (n - 1) m / 8) *
    ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n m * f ^ (ε * upKappa α' Δ n m / α)) ^ (i - k_m)

/-- Definitional unfolding of `midBound`. -/
theorem midBound_def : midBound = fun (α ε : ℝ) (β : unitInterval) (f : ℝ) (n k_m i : ℕ) ↦
    let α' := upAlpha' α ε
    let T := timeLag α'
    let Δ := upDelta α ε
    let m := T - 1 + k_m
    if k_m = i then upBirthK α ε f n m
    else upBirthK α ε f n m * f ^ (ε * upKappa α' Δ (n - 1) m / 8) *
      ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n m *
        f ^ (ε * upKappa α' Δ n m / α)) ^ (i - k_m) := by
  rfl

/-- Pointwise evaluation of `midBound`. -/
@[simp, grind =] theorem midBound_apply (α ε : ℝ) (β : unitInterval) (f : ℝ) (n k_m i : ℕ) :
    midBound α ε β f n k_m i =
      let α' := upAlpha' α ε
      let T := timeLag α'
      let Δ := upDelta α ε
      let m := T - 1 + k_m
      if k_m = i then upBirthK α ε f n m
      else upBirthK α ε f n m * f ^ (ε * upKappa α' Δ (n - 1) m / 8) *
        ((1 - (β : ℝ)) * upThreshold α α' ε Δ f n m *
          f ^ (ε * upKappa α' Δ n m / α)) ^ (i - k_m) := by
  rfl

private lemma pow_one_sub_mul_le (β : unitInterval) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ((1 - (β : ℝ)) * a * b) ^ n ≤ (a * b) ^ n :=
  pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sub_nonneg.mpr β.2.2) ha) hb)
    (by rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg ha hb) (sub_le_self 1 β.2.1)) n

private lemma init_lookback_exp_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {r d t : ℕ}
    (hd : 1 ≤ d) (hrd : r + d = t) :
    ((d : ℝ) / upAlpha' α ε) * upChi (upAlpha' α ε) r ≤ upChi (upAlpha' α ε) t := by
  have hα' := upAlpha'_pos hα hε
  have hle := le_mul_exp_nu hα' hd
  have hdiv : (d : ℝ) / upAlpha' α ε ≤ Real.exp (nu (upAlpha' α ε) * (d : ℝ)) :=
    (div_le_iff₀ hα').mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (nu (upAlpha' α ε) * (r : ℝ))).le
  rw [← Real.exp_add, ← mul_add, ← Nat.cast_add, add_comm d r, hrd] at hmul
  simpa only [upChi_apply] using hmul

private lemma init_totalFitness_zero_le {α ε f : ℝ} (β : unitInterval) (hα : 0 < α) (hε : 0 < ε)
    (hf : 1 ≤ f) {r : ℕ} (hr : r < timeLag (upAlpha' α ε)) :
    initBound α ε β f r 0 * upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) r ≤
      f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε)) := by
  dsimp only [initBound]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  let α' := upAlpha' α ε
  let T := timeLag α'
  have hα' := upAlpha'_pos hα hε
  have hα'_lt : α' < α := upAlpha'_lt hα hε
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hgam : upGamma α α' (upDelta α ε) f (upNHat α ε) r = f ^ (upChi α' r / α) := by
    rw [upGamma_apply, upKappa_upNHat]
  dsimp only [α', T] at hgam ⊢
  rw [hgam, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le]
  refine Real.rpow_le_rpow_of_exponent_le hf ?_
  have hsub : T - r - 1 + 1 = T - r := by dsimp only [T, α']; omega
  rw [show timeLag (upAlpha' α ε) - r - 1 + 1 = T - r from hsub,
    show upChi α' r / α * ((T - r : ℕ) : ℝ) = (((T - r : ℕ) : ℝ) / α) * upChi α' r by ring]
  have hdiv : ((T - r : ℕ) : ℝ) / α ≤ ((T - r : ℕ) : ℝ) / α' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hα' hα'_lt.le
  exact (mul_le_mul_of_nonneg_right hdiv (upChi_pos α' r).le).trans
    (init_lookback_exp_le hα hε (by dsimp only [T, α']; omega) (by dsimp only [T, α']; omega))

private lemma init_class_le {α ε f : ℝ} (β : unitInterval) (hα : 0 < α) (hε : 0 < ε)
    (hf : 1 ≤ f) {r k q : ℕ} (hr : r < timeLag (upAlpha' α ε)) (hk : 1 ≤ k) (hq : q ≤ 1) :
    initBound α ε β f r k *
        upGamma α (upAlpha' α ε) (upDelta α ε) f (upNHat α ε) r ^ q ≤
      f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k + q) := by
  dsimp only [initBound]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  let α' := upAlpha' α ε
  let T := timeLag α'
  have hT := one_le_timeLag α'
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hgam : upGamma α α' (upDelta α ε) f (upNHat α ε) r = f ^ (upChi α' r / α) := by
    rw [upGamma_apply, upKappa_upNHat]
  dsimp only [α', T] at hgam ⊢
  rw [hgam]
  have hpow := pow_one_sub_mul_le β (Real.rpow_nonneg hf0.le (upChi α' r / α))
    (Real.rpow_nonneg hf0.le (ε * upChi α' r / α)) k
  calc (f ^ (upChi α' r / α)) ^ (T - r - 1) * f ^ (ε * upChi α' r / α) *
        ((1 - (β : ℝ)) * f ^ (upChi α' r / α) * f ^ (ε * upChi α' r / α)) ^ k *
        (f ^ (upChi α' r / α)) ^ q
      ≤ (f ^ (upChi α' r / α)) ^ (T - r - 1) * f ^ (ε * upChi α' r / α) *
          (f ^ (upChi α' r / α) * f ^ (ε * upChi α' r / α)) ^ k *
          (f ^ (upChi α' r / α)) ^ q := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ ≤ f ^ upChi α' (T - 1 + k + q) := by
        rw [← Real.rpow_natCast (f ^ (upChi α' r / α)) (T - r - 1), ← Real.rpow_mul hf0.le,
          ← Real.rpow_add hf0, ← Real.rpow_add hf0 (upChi α' r / α), ← Real.rpow_natCast _ k,
          ← Real.rpow_mul hf0.le, ← Real.rpow_add hf0,
          ← Real.rpow_natCast (f ^ (upChi α' r / α)) q, ← Real.rpow_mul hf0.le,
          ← Real.rpow_add hf0]
        refine Real.rpow_le_rpow_of_exponent_le hf ?_
        let d := T - 1 + k + q - r
        have hd_eq : ((T - r - 1 : ℕ) : ℝ) + (q : ℝ) + (k : ℝ) = (d : ℝ) := by
          have : T - r - 1 + q + k = d := by dsimp only [d, T, α']; omega
          exact_mod_cast this
        have hk_le_d : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by dsimp only [d, T, α']; omega)
        have hexp : (upChi α' r / α) * ((T - r - 1 : ℕ) : ℝ) + ε * upChi α' r / α +
            (upChi α' r / α + ε * upChi α' r / α) * (k : ℝ) + (upChi α' r / α) * (q : ℝ) =
            (((T - r - 1 : ℕ) + (q : ℝ) + (k : ℝ) + ε * ((k : ℝ) + 1)) / α) *
              upChi α' r := by ring
        have hle_exp : (((T - r - 1 : ℕ) + (q : ℝ) + (k : ℝ) + ε * ((k : ℝ) + 1)) / α) *
              upChi α' r ≤
            ((d : ℝ) / α') * upChi α' r := by
          refine mul_le_mul_of_nonneg_right ?_ (upChi_pos α' r).le
          rw [hd_eq, show α' = α / (1 + 3 * ε) from by dsimp only [α']; rw [upAlpha'_apply],
            div_div_eq_mul_div, div_le_div_iff_of_pos_right hα]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
          have h2 : (k : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
          nlinarith [hε]
        rw [hexp]
        exact hle_exp.trans (init_lookback_exp_le hα hε (by dsimp only [d, T, α']; omega)
          (by dsimp only [d, T, α']; omega))

private lemma zero_class_le {α ε f : ℝ} (β : unitInterval) (hα : 0 < α) (hε : 0 < ε) (hf : 1 ≤ f)
    {k_m k q : ℕ} (hle : k_m ≤ k) (hq : q ≤ 1) :
    zeroBound α ε β f k_m k *
        upThreshold α (upAlpha' α ε) ε (upDelta α ε) f 0 (timeLag (upAlpha' α ε) - 1 + k_m) ^ q ≤
      (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) - 1 + k_m) : ℝ) *
        f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k + q) := by
  dsimp only [zeroBound]
  let α' := upAlpha' α ε
  let T := timeLag α'
  let Δ := upDelta α ε
  let m := T - 1 + k_m
  let t := T - 1 + k + q
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hth_nn : (0 : ℝ) ≤ (theta T (upNHat α ε) m : ℝ) := Nat.cast_nonneg _
  have hκ_nn : (0 : ℝ) ≤ upKappa α' Δ 0 m := (upKappa_pos α' Δ 0 m).le
  by_cases heq : k_m = k
  · subst heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hth_nn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · rw [pow_zero, mul_one, add_zero]
    · have hmt : m < t := by dsimp only [m, t]; omega
      have hlook := exp_nu_add_mul_le (upAlpha'_pos hα hε) hmt
      rw [← upChi_apply, ← upChi_apply, ← upKappa_zero α' Δ m] at hlook
      rw [pow_one, upThreshold_apply, ← Real.rpow_add hf0]
      refine Real.rpow_le_rpow_of_exponent_le hf ?_
      have htm : (t : ℝ) - (m : ℝ) = 1 := by dsimp only [m, t]; push_cast; ring
      rw [htm] at hlook
      have h1e : (1 + ε) / α ≤ 1 / α' := by
        rw [show (1 / α' : ℝ) = (1 + 3 * ε) / α by
          dsimp only [α']; rw [upAlpha'_apply]; field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hα.le
      have hmul : (1 + ε) * upKappa α' Δ 0 m / α ≤ (1 / α') * upKappa α' Δ 0 m := by
        rw [show (1 + ε) * upKappa α' Δ 0 m / α = ((1 + ε) / α) * upKappa α' Δ 0 m by ring]
        exact mul_le_mul_of_nonneg_right h1e hκ_nn
      dsimp only [α', T, Δ, m, t] at hlook hmul ⊢
      linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, upThreshold_apply]
    have hmt : m < t := by dsimp only [m, t]; omega
    have hlook := exp_nu_add_mul_le (upAlpha'_pos hα hε) hmt
    rw [← upChi_apply, ← upChi_apply, ← upKappa_zero α' Δ m] at hlook
    have hpow := pow_one_sub_mul_le β (Real.rpow_nonneg hf0.le ((1 + ε) * upKappa α' Δ 0 m / α))
      (Real.rpow_nonneg hf0.le (ε * upKappa α' Δ 0 m / α)) (k - k_m)
    dsimp only [α', T, Δ, m, t] at hlook hpow hth_nn hκ_nn ⊢
    calc (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' m * f ^ (ε * upKappa α' Δ 0 m / α) *
          ((1 - (β : ℝ)) * f ^ ((1 + ε) * upKappa α' Δ 0 m / α) *
            f ^ (ε * upKappa α' Δ 0 m / α)) ^ (k - k_m) *
          (f ^ ((1 + ε) * upKappa α' Δ 0 m / α)) ^ q
        ≤ (theta T (upNHat α ε) m : ℝ) * (f ^ upChi α' m * f ^ (ε * upKappa α' Δ 0 m / α) *
            (f ^ ((1 + ε) * upKappa α' Δ 0 m / α) *
              f ^ (ε * upKappa α' Δ 0 m / α)) ^ (k - k_m) *
            (f ^ ((1 + ε) * upKappa α' Δ 0 m / α)) ^ q) := by
          rw [mul_assoc (theta T (upNHat α ε) m : ℝ), mul_assoc (theta T (upNHat α ε) m : ℝ),
            mul_assoc (theta T (upNHat α ε) m : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (by positivity)) hth_nn
      _ ≤ (theta T (upNHat α ε) m : ℝ) * f ^ upChi α' t := by
          refine mul_le_mul_of_nonneg_left ?_ hth_nn
          rw [← Real.rpow_add hf0, ← Real.rpow_add hf0 ((1 + ε) * upKappa α' Δ 0 m / α),
            ← Real.rpow_natCast _ (k - k_m), ← Real.rpow_mul hf0.le, ← Real.rpow_add hf0,
            ← Real.rpow_natCast _ q, ← Real.rpow_mul hf0.le, ← Real.rpow_add hf0]
          refine Real.rpow_le_rpow_of_exponent_le hf ?_
          have hj1 : (1 : ℝ) ≤ ((k - k_m : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          have hq_le : (q : ℝ) ≤ 1 := by exact_mod_cast hq
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          have htm : (t : ℝ) - (m : ℝ) = ((k - k_m : ℕ) : ℝ) + (q : ℝ) := by
            dsimp only [m, t]; rw [Nat.cast_sub hle]; push_cast; ring
          have hexp : upChi α' m + ε * upKappa α' Δ 0 m / α +
              ((1 + ε) * upKappa α' Δ 0 m / α + ε * upKappa α' Δ 0 m / α) *
                ((k - k_m : ℕ) : ℝ) +
              ((1 + ε) * upKappa α' Δ 0 m / α) * (q : ℝ) =
              upChi α' m + ((((k - k_m : ℕ) : ℝ) + (q : ℝ) +
                (2 * ((k - k_m : ℕ) : ℝ) + 1 + (q : ℝ)) * ε) / α) *
                upKappa α' Δ 0 m := by ring
          have hcoeff : (((k - k_m : ℕ) : ℝ) + (q : ℝ) +
                (2 * ((k - k_m : ℕ) : ℝ) + 1 + (q : ℝ)) * ε) / α ≤
              ((t : ℝ) - (m : ℝ)) / α' := by
            rw [htm, show α' = α / (1 + 3 * ε) from by dsimp only [α']; rw [upAlpha'_apply],
              div_div_eq_mul_div]
            exact div_le_div_of_nonneg_right (by nlinarith [hε]) hα.le
          rw [hexp]
          exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff hκ_nn)).trans hlook

private lemma mid_class_lookback_exp_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {n m t : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ upNHat α ε) (hmt : m < t) :
    upChi (upAlpha' α ε) m - upKappa (upAlpha' α ε) (upDelta α ε) (n - 1) m +
        ((1 + 2 * ε) / α) * ((t : ℝ) - (m : ℝ)) * upKappa (upAlpha' α ε) (upDelta α ε) n m ≤
      upChi (upAlpha' α ε) t := by
  let α' := upAlpha' α ε
  let Δ := upDelta α ε
  let δ := (1 + 2 * ε) / (1 + 3 * ε)
  let x : ℝ := (m : ℝ) - (timeLag α' : ℝ) + (n : ℝ) * Δ
  have hα' := upAlpha'_pos hα hε
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  have hxm : x ≤ (m : ℝ) := by
    have hnΔ : (n : ℝ) * Δ ≤ (upNHat α ε : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn2) (upDelta_pos α ε).le
    linarith [upNHat_mul_upDelta α ε]
  have hlook := exp_nu_sub_add_delta_le hα' (upDelta_pos α ε) hδ
    (nu_mul_upDelta_add_le hα hε) hxm hmt
  have hκn : Real.exp (nu α' * x) = upKappa α' Δ n m := by rw [upKappa_apply]
  have hκp : Real.exp (nu α' * (x - Δ)) = upKappa α' Δ (n - 1) m := by
    rw [upKappa_apply, Nat.cast_sub hn1, Nat.cast_one]; congr 1; dsimp only [x]; ring
  have hcoeff : δ * (((t : ℝ) - (m : ℝ)) / α') = ((1 + 2 * ε) / α) * ((t : ℝ) - (m : ℝ)) := by
    dsimp only [δ, α']; rw [upAlpha'_apply]
    have h13 : (1 + 3 * ε) ≠ 0 := by linarith
    field_simp [hα.ne', h13]
  rwa [← upChi_apply, ← upChi_apply, hκp, hκn, hcoeff] at hlook

private lemma mid_class_le {α ε f : ℝ} (β : unitInterval) (hα : 0 < α) (hε : 0 < ε) (hf : 1 ≤ f)
    {n k_m k q : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ upNHat α ε) (hle : k_m ≤ k) (hq : q ≤ 1) :
    midBound α ε β f n k_m k *
        upThreshold α (upAlpha' α ε) ε (upDelta α ε) f n (timeLag (upAlpha' α ε) - 1 + k_m) ^ q ≤
      f ^ (-(ε / 8) * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1)
          (timeLag (upAlpha' α ε) - 1 + k_m)) *
        f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k + q) := by
  dsimp only [midBound]
  let α' := upAlpha' α ε
  let T := timeLag α'
  let Δ := upDelta α ε
  let m := T - 1 + k_m
  let t := T - 1 + k + q
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hκn_nn : (0 : ℝ) ≤ upKappa α' Δ n m := (upKappa_pos α' Δ n m).le
  have hκp_nn : (0 : ℝ) ≤ upKappa α' Δ (n - 1) m := (upKappa_pos α' Δ (n - 1) m).le
  by_cases heq : k_m = k
  · subst heq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, upBirthK_apply, upThreshold_apply]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · rw [pow_zero, mul_one, add_zero, ← Real.rpow_add hf0]
      refine Real.rpow_le_rpow_of_exponent_le hf ?_
      dsimp only [α', T, Δ, m] at hκp_nn ⊢
      nlinarith [hε]
    · rw [pow_one, ← Real.rpow_add hf0, ← Real.rpow_add hf0]
      refine Real.rpow_le_rpow_of_exponent_le hf ?_
      have hlook := mid_class_lookback_exp_le hα hε hn1 hn2 (by dsimp only [m, t]; omega : m < t)
      have htm : (t : ℝ) - (m : ℝ) = 1 := by dsimp only [m, t]; push_cast; ring
      rw [htm, mul_one] at hlook
      have h1e : (1 + ε) * upKappa α' Δ n m / α ≤ ((1 + 2 * ε) / α) * upKappa α' Δ n m := by
        rw [show ((1 + 2 * ε) / α) * upKappa α' Δ n m =
            (1 + 2 * ε) * upKappa α' Δ n m / α by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hκn_nn) hα.le
      dsimp only [α', T, Δ, m, t] at hlook h1e hκp_nn ⊢
      nlinarith [hε]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, upBirthK_apply, upThreshold_apply]
    have hlook := mid_class_lookback_exp_le hα hε hn1 hn2 (by dsimp only [m, t]; omega : m < t)
    have hpow := pow_one_sub_mul_le β (Real.rpow_nonneg hf0.le ((1 + ε) * upKappa α' Δ n m / α))
      (Real.rpow_nonneg hf0.le (ε * upKappa α' Δ n m / α)) (k - k_m)
    dsimp only [α', T, Δ, m, t] at hlook hpow hκn_nn hκp_nn ⊢
    calc f ^ (upChi α' m - (1 + ε / 4) * upKappa α' Δ (n - 1) m) *
          f ^ (ε * upKappa α' Δ (n - 1) m / 8) *
          ((1 - (β : ℝ)) * f ^ ((1 + ε) * upKappa α' Δ n m / α) *
            f ^ (ε * upKappa α' Δ n m / α)) ^ (k - k_m) *
          (f ^ ((1 + ε) * upKappa α' Δ n m / α)) ^ q
        ≤ f ^ (upChi α' m - (1 + ε / 4) * upKappa α' Δ (n - 1) m) *
            f ^ (ε * upKappa α' Δ (n - 1) m / 8) *
            (f ^ ((1 + ε) * upKappa α' Δ n m / α) *
              f ^ (ε * upKappa α' Δ n m / α)) ^ (k - k_m) *
            (f ^ ((1 + ε) * upKappa α' Δ n m / α)) ^ q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ ≤ f ^ (-(ε / 8) * upKappa α' Δ (n - 1) m) * f ^ upChi α' t := by
          rw [← Real.rpow_add hf0, ← Real.rpow_add hf0 ((1 + ε) * upKappa α' Δ n m / α),
            ← Real.rpow_natCast _ (k - k_m), ← Real.rpow_mul hf0.le, ← Real.rpow_add hf0,
            ← Real.rpow_natCast _ q, ← Real.rpow_mul hf0.le, ← Real.rpow_add hf0,
            ← Real.rpow_add hf0]
          refine Real.rpow_le_rpow_of_exponent_le hf ?_
          have htm : (t : ℝ) - (m : ℝ) = ((k - k_m : ℕ) : ℝ) + (q : ℝ) := by
            dsimp only [m, t]; rw [Nat.cast_sub hle]; push_cast; ring
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
          have hsub : ((1 + ε) * upKappa α' Δ n m / α + ε * upKappa α' Δ n m / α) *
                ((k - k_m : ℕ) : ℝ) +
              ((1 + ε) * upKappa α' Δ n m / α) * (q : ℝ) ≤
              ((1 + 2 * ε) / α) * ((t : ℝ) - (m : ℝ)) * upKappa α' Δ n m := by
            rw [htm]
            have hdiff : ((1 + 2 * ε) / α) * (((k - k_m : ℕ) : ℝ) + (q : ℝ)) *
                  upKappa α' Δ n m -
                (((1 + ε) * upKappa α' Δ n m / α + ε * upKappa α' Δ n m / α) *
                  ((k - k_m : ℕ) : ℝ) + ((1 + ε) * upKappa α' Δ n m / α) * (q : ℝ)) =
                (q : ℝ) * (ε * upKappa α' Δ n m / α) := by ring
            linarith [show 0 ≤ (q : ℝ) * (ε * upKappa α' Δ n m / α) by positivity]
          linarith

private lemma geom_kappa_sum_le {α ε f : ℝ} (hα : 0 < α) (hε : 0 < ε) (hf : 1 ≤ f)
    (hf1 : 2 ≤ f ^ (ε / 8)) (hf2 : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / 8)) (K : ℕ) :
    ∑ k_m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 (upNHat α ε),
        f ^ (-(ε / 8) * upKappa (upAlpha' α ε) (upDelta α ε) (n - 1)
          (timeLag (upAlpha' α ε) - 1 + k_m)) ≤ (upNHat α ε : ℝ) := by
  let α' := upAlpha' α ε
  let T := timeLag α'
  let Δ := upDelta α ε
  let nHat := upNHat α ε
  have hα' := upAlpha'_pos hα hε
  have hf0 : 0 < f := zero_lt_one.trans_le hf
  have hterm : ∀ k_m ∈ Finset.Icc 1 K, ∀ n ∈ Finset.Icc 1 nHat,
      f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m)) ≤
        (1 / 2 : ℝ) * (1 / 2) ^ (k_m - 1) := by
    intro k_m hk n _
    have hk1 : 1 ≤ k_m := (Finset.mem_Icc.mp hk).1
    have hT := one_le_timeLag α'
    have hκ : 1 + nu α' * ((k_m - 1 : ℕ) : ℝ) ≤ upKappa α' Δ (n - 1) (T - 1 + k_m) := by
      have hsub : ((T - 1 + k_m : ℕ) : ℝ) - (timeLag α' : ℝ) = ((k_m - 1 : ℕ) : ℝ) := by
        dsimp only [T]; rw [Nat.cast_add, Nat.cast_sub hT, Nat.cast_sub hk1, Nat.cast_one]; ring
      have hle := exp_nu_sub_le_upKappa hα' (upDelta_pos α ε).le (n - 1) (T - 1 + k_m)
      rw [hsub] at hle
      linarith [Real.add_one_le_exp (nu α' * ((k_m - 1 : ℕ) : ℝ))]
    have hexp : -(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m) ≤
        -(ε / 8) + (-(ε * nu α' / 8)) * ((k_m - 1 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonpos_left hκ (by linarith : -(ε / 8) ≤ 0)
      linarith
    refine (Real.rpow_le_rpow_of_exponent_le hf hexp).trans ?_
    rw [Real.rpow_add hf0, Real.rpow_mul hf0.le, Real.rpow_natCast, Real.rpow_neg hf0.le,
      Real.rpow_neg hf0.le]
    have hinv1 : (f ^ (ε / 8))⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using inv_anti₀ (by positivity) hf1
    have hinv2 : (f ^ (ε * nu α' / 8))⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using inv_anti₀ (by positivity) hf2
    exact mul_le_mul hinv1 (pow_le_pow_left₀ (by positivity) hinv2 _)
      (by positivity) (by norm_num)
  have hsum_k : ∑ k_m ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) * (1 / 2) ^ (k_m - 1)) ≤ 1 := by
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    have hsum_eq : ∑ k_m ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ (k_m - 1)) =
        ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) := by
      rw [hsub, Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ ↦ by simp
      · intro a _ b _ h; dsimp only at h; omega
    rw [hsum_eq]
    have hts : ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) ≤ ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) :=
      Summable.sum_le_tsum (Finset.range K) (fun _ _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))
    rw [tsum_geometric_two] at hts
    linarith
  calc ∑ k_m ∈ Finset.Icc 1 K, ∑ n ∈ Finset.Icc 1 nHat,
        f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m))
      = ∑ n ∈ Finset.Icc 1 nHat, ∑ k_m ∈ Finset.Icc 1 K,
          f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m)) := Finset.sum_comm
    _ ≤ ∑ _n ∈ Finset.Icc 1 nHat, ∑ k_m ∈ Finset.Icc 1 K,
          ((1 / 2 : ℝ) * (1 / 2) ^ (k_m - 1)) :=
        Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun k_m hk ↦ hterm k_m hk n hn
    _ ≤ ∑ _n ∈ Finset.Icc 1 nHat, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hsum_k
    _ = (nHat : ℝ) := by simp [Nat.card_Icc]

/-- Good state event at generation step `i` for the tagged shifted `MMM` chain. -/
def GoodState (α ε : ℝ) (β : unitInterval) (f : ℝ) (i : ℕ) : Set TaggedMmmState :=
  {s : TaggedMmmState | s ∈ ValidTaggedSet α ε f i ∧
    (∀ r < timeLag (upAlpha' α ε), (classCount r 0 s : ℝ) ≤ initBound α ε β f r i) ∧
    (∀ k_m ∈ Finset.Icc 1 i,
      (classCount 0 k_m s : ℝ) ≤ zeroBound α ε β f k_m i ∧
      (∀ n ∈ Finset.Icc 1 (upNHat α ε), (classCount n k_m s : ℝ) ≤ midBound α ε β f n k_m i) ∧
      classCount (upNHat α ε + 1) k_m s = 0)}

/-- Definitional unfolding of `GoodState`. -/
theorem goodState_def (α ε : ℝ) (β : unitInterval) (f : ℝ) (i : ℕ) :
    GoodState α ε β f i =
      {s : TaggedMmmState | s ∈ ValidTaggedSet α ε f i ∧
        (∀ r < timeLag (upAlpha' α ε), (classCount r 0 s : ℝ) ≤ initBound α ε β f r i) ∧
        (∀ k_m ∈ Finset.Icc 1 i,
          (classCount 0 k_m s : ℝ) ≤ zeroBound α ε β f k_m i ∧
          (∀ n ∈ Finset.Icc 1 (upNHat α ε),
            (classCount n k_m s : ℝ) ≤ midBound α ε β f n k_m i) ∧
          classCount (upNHat α ε + 1) k_m s = 0)} := by
  rfl

/-- Membership characterization for `GoodState`. -/
@[simp, grind =] theorem mem_goodState_iff (α ε : ℝ) (β : unitInterval) (f : ℝ) (i : ℕ)
    (s : TaggedMmmState) :
    s ∈ GoodState α ε β f i ↔ s ∈ ValidTaggedSet α ε f i ∧
      (∀ r < timeLag (upAlpha' α ε), (classCount r 0 s : ℝ) ≤ initBound α ε β f r i) ∧
      (∀ k_m ∈ Finset.Icc 1 i,
        (classCount 0 k_m s : ℝ) ≤ zeroBound α ε β f k_m i ∧
        (∀ n ∈ Finset.Icc 1 (upNHat α ε), (classCount n k_m s : ℝ) ≤ midBound α ε β f n k_m i) ∧
        classCount (upNHat α ε + 1) k_m s = 0) := by
  rfl

/-- Measurability of `GoodState α ε β f i`. -/
theorem measurableSet_goodState (α ε : ℝ) (β : unitInterval) (f : ℝ) (i : ℕ) :
    MeasurableSet (GoodState α ε β f i) := by
  let T := timeLag (upAlpha' α ε)
  let nHat := upNHat α ε
  have hmc (n k_m : ℕ) : Measurable (fun s : TaggedMmmState ↦ (classCount n k_m s : ℝ)) :=
    Measurable.of_discrete.comp (measurable_classCount n k_m)
  have heq : GoodState α ε β f i = ValidTaggedSet α ε f i ∩
      (⋂ r ∈ Finset.range T, {s | (classCount r 0 s : ℝ) ≤ initBound α ε β f r i}) ∩
      (⋂ k_m ∈ Finset.Icc 1 i,
        {s | (classCount 0 k_m s : ℝ) ≤ zeroBound α ε β f k_m i} ∩
        (⋂ n ∈ Finset.Icc 1 nHat, {s | (classCount n k_m s : ℝ) ≤ midBound α ε β f n k_m i}) ∩
        (classCount (nHat + 1) k_m ⁻¹' {0})) := by
    ext s
    simp only [mem_goodState_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun r hr ↦ h2 r hr⟩, fun k_m hk ↦
        ⟨⟨(h3 k_m hk).1, fun n hn ↦ (h3 k_m hk).2.1 n hn⟩, (h3 k_m hk).2.2⟩⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun r hr ↦ h2 r hr, fun k_m hk ↦
        ⟨(h3 k_m hk).1.1, fun n hn ↦ (h3 k_m hk).1.2 n hn, (h3 k_m hk).2⟩⟩⟩
  rw [heq]
  exact ((measurableSet_validTaggedSet α ε f i).inter
    (MeasurableSet.biInter (Finset.range T).countable_toSet fun r _ ↦
      measurableSet_le (hmc r 0) measurable_const)).inter
    (MeasurableSet.biInter (Finset.Icc 1 i).countable_toSet fun k_m _ ↦
      ((measurableSet_le (hmc 0 k_m) measurable_const).inter
        (MeasurableSet.biInter (Finset.Icc 1 nHat).countable_toSet fun n _ ↦
          measurableSet_le (hmc n k_m) measurable_const)).inter
        ((measurable_classCount (nHat + 1) k_m) (measurableSet_singleton 0)))

/-- The initial tagged state `tildeInit α ε f` satisfies `GoodState α ε β f 0` when `0 ≤ f`. -/
theorem goodState_tildeInit (α ε : ℝ) (β : unitInterval) {f : ℝ} (hf : 0 ≤ f) :
    tildeInit α ε f ∈ GoodState α ε β f 0 := by
  refine (mem_goodState_iff _ _ _ _ _ _).mpr
    ⟨validTaggedSet_tildeInit α ε f, fun r _ ↦ ?_, fun k_m hk ↦ by simp at hk⟩
  rw [initBound_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact classCount_tildeInit_le α ε hf r

private lemma theta_add_eq_sum {T nHat k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) :
    (theta T nHat (T + k) : ℝ) =
      (T : ℝ) + (∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) + (nHat : ℝ) := by
  have hrec := theta_rec (nHat := nHat) hT (by omega : T < T + k)
  have hsplit : ∑ m ∈ Finset.Icc (T - 1) (T + k - 1), theta T nHat m =
      T + ∑ k_m ∈ Finset.Icc 1 k, theta T nHat (T - 1 + k_m) := by
    have heq_set : Finset.Icc (T - 1) (T + k - 1) =
        insert (T - 1) ((Finset.Icc 1 k).image (fun k_m ↦ T - 1 + k_m)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
      · intro hm
        by_cases hm0 : m = T - 1
        · exact Or.inl hm0
        · exact Or.inr ⟨m - (T - 1), ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k_m, hk_m, rfl⟩) <;> omega
    rw [heq_set, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; omega),
      theta_of_le (Nat.sub_le T 1), Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
  rw [hrec, hsplit]; push_cast; ring

private lemma sum_range_split_zero {nHat : ℕ} (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range (nHat + 1), g n = g 0 + ∑ n ∈ Finset.Icc 1 nHat, g n := by
  have hset : Finset.range (nHat + 1) = insert 0 (Finset.Icc 1 nHat) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- On `GoodState α ε β f k`, total fitness of `mmmUntag k s` is bounded by
`theta_{T + k} * f^{χ'_{T + k}}`. -/
theorem totalFitness_le_of_goodState {α ε f : ℝ} (β : unitInterval) (hα : 0 < α)
    (hε : 0 < ε) (hf : 1 ≤ f) (hf1 : 2 ≤ f ^ (ε / 8)) (hf2 : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / 8))
    (k : ℕ) {s : TaggedMmmState} (hs : s ∈ GoodState α ε β f k) :
    totalFitness (mmmUntag k s) ≤
      (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
        f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) + k) := by
  rw [mem_goodState_iff] at hs
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  let Δ := upDelta α ε
  have hT := one_le_timeLag α'
  have hzero : ∀ k_m ∈ Finset.Icc 1 k, classCount (nHat + 1) k_m s = 0 :=
    fun k_m hk ↦ (hs.2.2 k_m hk).2.2
  refine (totalFitness_mmmUntag_le_sum (zero_le_one.trans hf) α ε k hs.1 hzero).trans ?_
  have hinit : ∑ r ∈ Finset.range T, (classCount r 0 s : ℝ) * upGamma α α' Δ f nHat r ≤
      (T : ℝ) * f ^ upChi α' (T + k) := by
    have hterm : ∀ r ∈ Finset.range T, (classCount r 0 s : ℝ) * upGamma α α' Δ f nHat r ≤
        f ^ upChi α' (T + k) := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      have hc := hs.2.1 r hr'
      have hgam_nn := upGamma_nonneg (zero_le_one.trans hf) α α' Δ nHat r
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [add_zero]
        exact (mul_le_mul_of_nonneg_right hc hgam_nn).trans
          (init_totalFitness_zero_le β hα hε hf hr')
      · have h1 := init_class_le (q := 1) β hα hε hf hr' hk_pos le_rfl
        rw [pow_one, show T - 1 + k + 1 = T + k by dsimp only [T]; omega] at h1
        exact (mul_le_mul_of_nonneg_right hc hgam_nn).trans h1
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  have hmut : ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (nHat + 1),
        (classCount n k_m s : ℝ) * upThreshold α α' ε Δ f n (T - 1 + k_m) ≤
      ((∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) + (nHat : ℝ)) *
        f ^ upChi α' (T + k) := by
    have hsplit : ∀ k_m, ∑ n ∈ Finset.range (nHat + 1),
        (classCount n k_m s : ℝ) * upThreshold α α' ε Δ f n (T - 1 + k_m) =
        (classCount 0 k_m s : ℝ) * upThreshold α α' ε Δ f 0 (T - 1 + k_m) +
          ∑ n ∈ Finset.Icc 1 nHat,
            (classCount n k_m s : ℝ) * upThreshold α α' ε Δ f n (T - 1 + k_m) :=
      fun _ ↦ sum_range_split_zero _
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h0_sum : ∑ k_m ∈ Finset.Icc 1 k,
          (classCount 0 k_m s : ℝ) * upThreshold α α' ε Δ f 0 (T - 1 + k_m) ≤
        (∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) * f ^ upChi α' (T + k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k_m hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hth_nn := upThreshold_nonneg (zero_le_one.trans hf) α α' ε Δ 0 (T - 1 + k_m)
      have h1 := zero_class_le (q := 1) β hα hε hf hk_mem.2 le_rfl
      rw [pow_one, show T - 1 + k + 1 = T + k by dsimp only [T]; omega] at h1
      exact (mul_le_mul_of_nonneg_right (hs.2.2 k_m hk).1 hth_nn).trans h1
    have hmid_sum : ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
          (classCount n k_m s : ℝ) * upThreshold α α' ε Δ f n (T - 1 + k_m) ≤
        (nHat : ℝ) * f ^ upChi α' (T + k) := by
      calc ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
            (classCount n k_m s : ℝ) * upThreshold α α' ε Δ f n (T - 1 + k_m)
          ≤ ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
              f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m)) * f ^ upChi α' (T + k) := by
            refine Finset.sum_le_sum fun k_m hk ↦ Finset.sum_le_sum fun n hn ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk
            have hn_mem := Finset.mem_Icc.mp hn
            have hth_nn := upThreshold_nonneg (zero_le_one.trans hf) α α' ε Δ n (T - 1 + k_m)
            have h1 := mid_class_le (q := 1) β hα hε hf hn_mem.1 hn_mem.2 hk_mem.2 le_rfl
            rw [pow_one, show T - 1 + k + 1 = T + k by dsimp only [T]; omega] at h1
            exact (mul_le_mul_of_nonneg_right ((hs.2.2 k_m hk).2.1 n hn) hth_nn).trans h1
        _ = (∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
              f ^ (-(ε / 8) * upKappa α' Δ (n - 1) (T - 1 + k_m))) * f ^ upChi α' (T + k) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ (nHat : ℝ) * f ^ upChi α' (T + k) :=
            mul_le_mul_of_nonneg_right (geom_kappa_sum_le hα hε hf hf1 hf2 k)
              (Real.rpow_nonneg (zero_le_one.trans hf) _)
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [add_zero, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty] at hinit ⊢
    rwa [theta_of_le le_rfl]
  · have hgoal : (T : ℝ) * f ^ upChi α' (T + k) +
        ((∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) + (nHat : ℝ)) *
          f ^ upChi α' (T + k) =
        (theta T nHat (T + k) : ℝ) * f ^ upChi α' (T + k) := by
      rw [theta_add_eq_sum hT hk_pos]; ring
    exact (add_le_add hinit hmut).trans_eq hgoal

/-- On `GoodState α ε β f k` with `1 ≤ k`, population size of `mmmUntag k s` is bounded by
`theta_{T + k} * f^{χ'_{T - 1 + k}}`. -/
theorem popSize_le_of_goodState {α ε f : ℝ} (β : unitInterval) (hα : 0 < α) (hε : 0 < ε)
    (hf : 1 ≤ f) (hf1 : 2 ≤ f ^ (ε / 8)) (hf2 : 2 ≤ f ^ (ε * nu (upAlpha' α ε) / 8))
    {k : ℕ} (hk : 1 ≤ k) {s : TaggedMmmState} (hs : s ∈ GoodState α ε β f k) :
    (popSize (mmmUntag k s) : ℝ) ≤
      (theta (timeLag (upAlpha' α ε)) (upNHat α ε) (timeLag (upAlpha' α ε) + k) : ℝ) *
        f ^ upChi (upAlpha' α ε) (timeLag (upAlpha' α ε) - 1 + k) := by
  rw [mem_goodState_iff] at hs
  let α' := upAlpha' α ε
  let T := timeLag α'
  let nHat := upNHat α ε
  have hT := one_le_timeLag α'
  have hzero : ∀ k_m ∈ Finset.Icc 1 k, classCount (nHat + 1) k_m s = 0 :=
    fun k_m hk_m ↦ (hs.2.2 k_m hk_m).2.2
  have hsum : (popSize (mmmUntag k s) : ℝ) =
      (∑ r ∈ Finset.range T, (classCount r 0 s : ℝ)) +
        ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (nHat + 1), (classCount n k_m s : ℝ) := by
    exact_mod_cast popSize_mmmUntag_le_sum α ε f k hs.1 hzero
  rw [hsum]
  have hinit : ∑ r ∈ Finset.range T, (classCount r 0 s : ℝ) ≤
      (T : ℝ) * f ^ upChi α' (T - 1 + k) := by
    have hterm : ∀ r ∈ Finset.range T, (classCount r 0 s : ℝ) ≤ f ^ upChi α' (T - 1 + k) :=
      fun r hr ↦ by
        have hc := hs.2.1 r (Finset.mem_range.mp hr)
        have h1 := init_class_le (q := 0) β hα hε hf (Finset.mem_range.mp hr) hk (Nat.zero_le 1)
        rw [pow_zero, mul_one, add_zero] at h1
        exact hc.trans h1
    exact (Finset.sum_le_sum hterm).trans_eq (by simp)
  have hmut : ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.range (nHat + 1), (classCount n k_m s : ℝ) ≤
      ((∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) + (nHat : ℝ)) *
        f ^ upChi α' (T - 1 + k) := by
    have hsplit : ∀ k_m, ∑ n ∈ Finset.range (nHat + 1), (classCount n k_m s : ℝ) =
        (classCount 0 k_m s : ℝ) + ∑ n ∈ Finset.Icc 1 nHat, (classCount n k_m s : ℝ) :=
      fun _ ↦ sum_range_split_zero _
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h0_sum : ∑ k_m ∈ Finset.Icc 1 k, (classCount 0 k_m s : ℝ) ≤
        (∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) *
          f ^ upChi α' (T - 1 + k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k_m hk_m ↦ ?_
      have hmem := Finset.mem_Icc.mp hk_m
      have h1 := zero_class_le (q := 0) β hα hε hf hmem.2 (Nat.zero_le 1)
      rw [pow_zero, mul_one, add_zero] at h1
      exact (hs.2.2 k_m hk_m).1.trans h1
    have hmid_sum : ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat, (classCount n k_m s : ℝ) ≤
        (nHat : ℝ) * f ^ upChi α' (T - 1 + k) := by
      calc ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat, (classCount n k_m s : ℝ)
          ≤ ∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
              f ^ (-(ε / 8) * upKappa α' (upDelta α ε) (n - 1) (T - 1 + k_m)) *
                f ^ upChi α' (T - 1 + k) := by
            refine Finset.sum_le_sum fun k_m hk_m ↦ Finset.sum_le_sum fun n hn ↦ ?_
            have hk_mem := Finset.mem_Icc.mp hk_m
            have hn_mem := Finset.mem_Icc.mp hn
            have h1 := mid_class_le (q := 0) β hα hε hf hn_mem.1 hn_mem.2 hk_mem.2
              (Nat.zero_le 1)
            rw [pow_zero, mul_one, add_zero] at h1
            exact ((hs.2.2 k_m hk_m).2.1 n hn).trans h1
        _ = (∑ k_m ∈ Finset.Icc 1 k, ∑ n ∈ Finset.Icc 1 nHat,
              f ^ (-(ε / 8) * upKappa α' (upDelta α ε) (n - 1) (T - 1 + k_m))) *
              f ^ upChi α' (T - 1 + k) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ (nHat : ℝ) * f ^ upChi α' (T - 1 + k) :=
            mul_le_mul_of_nonneg_right (geom_kappa_sum_le hα hε hf hf1 hf2 k)
              (Real.rpow_nonneg (zero_le_one.trans hf) _)
    linarith
  have hgoal : (T : ℝ) * f ^ upChi α' (T - 1 + k) +
      ((∑ k_m ∈ Finset.Icc 1 k, (theta T nHat (T - 1 + k_m) : ℝ)) + (nHat : ℝ)) *
        f ^ upChi α' (T - 1 + k) =
      (theta T nHat (T + k) : ℝ) * f ^ upChi α' (T - 1 + k) := by
    rw [theta_add_eq_sum hT hk]; ring
  exact (add_le_add hinit hmut).trans_eq hgoal

end LookbackAndGoodState

end Papers.arxiv_2212_02631

end
