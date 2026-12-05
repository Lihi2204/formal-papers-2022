module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.GoodTailLift

/-!
# Properties of the Telescoping Lattice Lift Measure (`arXiv:2210.08543`)

Lean 4 formalization of the telescoping restriction identity, uniform total-mass bound,
restriction to `offsetLatticeSequences`, nullity off `empFreqSet`, and finite-prefix permutation
invariance of `liftMeasure`, supporting Step 2 of Theorem 2 in A. M. Vershik, *One-dimensional
central measures on numberings of ordered sets* (`arXiv:2210.08543v1`,
`main.tex`, Section 2, lines 181–184, before `\end{document}`), under
standard Lean axioms.

## Main declarations
- `liftMeasure_succ_restrict`, `liftMeasure_univ_le`,
  `liftMeasure_apply_inter_offsetLattice`, `liftMeasure_apply_compl_empFreqSet`,
  `liftMeasure_perm_eq`.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` / `IsOffsetLatticePrefix` repair documented in
`LatticeSequences.lean` (`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Telescoping restriction, total mass, support, and exchangeability of `liftMeasure` -/

private def snocWord {P : Type*} {N : ℕ} (w : Fin N → P) (a : P) (j : Fin (N + 1)) : P :=
  if hj : (j : ℕ) < N then w ⟨j, hj⟩ else a

private def consSeq {P : Type*} (a : P) (t : ℕ → P) : ℕ → P
  | 0 => a
  | m + 1 => t m

private theorem prependPrefix_snocWord_eq {P : Type*} {N : ℕ} (w : Fin N → P) (a : P)
    (t : ℕ → P) :
    prependPrefix (snocWord w a) t = prependPrefix w (consSeq a t) := by
  funext k
  rcases lt_or_ge k N with hk | hk
  · have hk1 : k < N + 1 := by omega
    rw [prependPrefix_of_lt _ _ hk1, prependPrefix_of_lt _ _ hk]
    simp [snocWord, hk]
  · rcases hk.eq_or_lt with rfl | hgt
    · rw [prependPrefix_of_lt _ _ (Nat.lt_succ_self N), prependPrefix_of_le _ _ le_rfl]
      simp [snocWord, consSeq]
    · have hk1 : N + 1 ≤ k := hgt
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
      have hgeN : N ≤ N + 1 + m := by omega
      have hsub1 : N + 1 + m - (N + 1) = m := by omega
      have hsub2 : N + 1 + m - N = m + 1 := by omega
      rw [prependPrefix_of_le _ _ hk1, prependPrefix_of_le _ _ hgeN, hsub1, hsub2, consSeq]

private theorem wordCount_snocWord {P : Type*} [DecidableEq P] {N : ℕ} (w : Fin N → P) (a p : P) :
    wordCount (snocWord w a) p = wordCount w p + if a = p then 1 else 0 := by
  have h0 : prefixCount (prependPrefix (snocWord w a) fun _ ↦ a) (N + 1) p =
      wordCount (snocWord w a) p := by
    simpa using prefixCount_prepend_ge (snocWord w a) (fun _ ↦ a) le_rfl p
  have h1 : prefixCount (prependPrefix w (consSeq a fun _ ↦ a)) N p = wordCount w p := by
    simpa using prefixCount_prepend_ge w (consSeq a fun _ ↦ a) le_rfl p
  rw [← h0, prependPrefix_snocWord_eq, prefixCount_succ, h1, prependPrefix_of_le w _ le_rfl,
    Nat.sub_self, consSeq]

private theorem isOffsetLatticePrefix_snocWord {P : Type*} [PartialOrder P] [DecidableEq P]
    {k₀ : P → ℕ} {N : ℕ} {u : Fin N → P} (hu : IsOffsetLatticePrefix k₀ u) {a : P}
    (htop : ∀ ⦃c d : P⦄, d < c →
      wordCount u d + (if a = d then 1 else 0) + k₀ d ≤
        wordCount u c + (if a = c then 1 else 0) + k₀ c) :
    IsOffsetLatticePrefix k₀ (snocWord u a) := by
  rw [isOffsetLatticePrefix_iff]
  intro c d hdc k hk
  rcases lt_or_eq_of_le hk with hkN | rfl
  · have hk_le : k ≤ N := Nat.lt_succ_iff.mp hkN
    have hcnt : ∀ q : P,
        (Finset.univ.filter fun j : Fin (N + 1) ↦ (j : ℕ) < k ∧ snocWord u a j = q).card =
          (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k ∧ u i = q).card := fun q ↦ by
      rw [← prefixCount_prepend_le (snocWord u a) (fun _ ↦ a) hk q,
        prependPrefix_snocWord_eq, prefixCount_prepend_le u _ hk_le q]
    rw [hcnt d, hcnt c]
    exact (isOffsetLatticePrefix_iff k₀ u).mp hu hdc k hk_le
  · have hcnt : ∀ q : P,
        (Finset.univ.filter fun j : Fin (N + 1) ↦ (j : ℕ) < N + 1 ∧ snocWord u a j = q).card =
          wordCount u q + if a = q then 1 else 0 := fun q ↦ by
      have h1 : (Finset.univ.filter fun j : Fin (N + 1) ↦
          (j : ℕ) < N + 1 ∧ snocWord u a j = q) =
          Finset.univ.filter fun j : Fin (N + 1) ↦ snocWord u a j = q := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro _; exact j.isLt
      rw [h1, ← count_prefixMultiset (snocWord u a) q, ← wordCount_def, wordCount_snocWord]
    rw [hcnt d, hcnt c]
    exact htop hdc

/-- Telescoping compatibility: restricting `liftMeasure` at stage `N + 1` to `goodTailEvent` at
stage `N` recovers `liftMeasure` at stage `N`. -/
theorem liftMeasure_succ_restrict {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {μ : Measure (ℕ → P)} (hcent : IsOffsetLatticeCentral P k₀ μ)
    {N : ℕ} (hgood_ne : ∀ c : P → ℕ, (∑ p : P, c p = N) →
      (∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N) → (goodWordsOfCount k₀ N c).Nonempty) :
    (liftMeasure Λ k₀ δ μ (N + 1)).restrict (goodTailEvent Λ k₀ δ N) =
      liftMeasure Λ k₀ δ μ N := by
  classical
  ext A hA
  rw [Measure.restrict_apply hA]
  let eSnoc : (Fin N → P) × P ≃ (Fin (N + 1) → P) :=
    { toFun := fun p ↦ snocWord p.1 p.2
      invFun := fun u ↦ (fun i ↦ u i.castSucc, u (Fin.last N))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [snocWord, i.isLt])
        (by simp [snocWord])
      right_inv := fun _ ↦ funext fun j ↦ by
        obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
        · simp [snocWord, i.isLt]
        · simp [snocWord] }
  have hsum_pair : liftMeasure Λ k₀ δ μ (N + 1) (A ∩ goodTailEvent Λ k₀ δ N) =
      ∑ w : Fin N → P, ∑ a : P,
        wordLift Λ k₀ δ μ (N + 1) (snocWord w a) (A ∩ goodTailEvent Λ k₀ δ N) := by
    rw [liftMeasure_apply, ← eSnoc.sum_comp, Fintype.sum_prod_type]; rfl
  rw [hsum_pair, liftMeasure_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hclose_w : ∀ p : P, |(wordCount w p : ℝ) - N * Λ p| ≤ δ * N
  · have hne_w : (goodWordsOfCount k₀ N (wordCount w)).Nonempty :=
      hgood_ne (wordCount w) (sum_wordCount w) hclose_w
    let u := hne_w.choose
    have hu : u ∈ goodWordsOfCount k₀ N (wordCount w) := hne_w.choose_spec
    have hu_cnt : ∀ p : P, wordCount u p = wordCount w p := (mem_goodWordsOfCount.mp hu).1
    rw [wordLift_apply_of_mem_goodWordsOfCount hcent w u hu hA]
    let E_a : P → Set (ℕ → P) := fun a ↦
      (prependPrefix w ∘ shiftTail N) ⁻¹' A ∩ (prefixCyl (snocWord u a) ∩ goodTailEvent Λ k₀ δ N)
    have hdisj_a : (Set.univ : Set P).PairwiseDisjoint E_a := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne <| by
        simpa [snocWord] using
          (mem_prefixCyl.mp h1.2.1 (Fin.last N)).symm.trans (mem_prefixCyl.mp h2.2.1 (Fin.last N))
    have hunion_a : (⋃ a ∈ (Finset.univ : Finset P), E_a a) =
        (prependPrefix w ∘ shiftTail N) ⁻¹' A ∩ (prefixCyl u ∩ goodTailEvent Λ k₀ δ N) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, E_a, Set.mem_inter_iff,
        mem_prefixCyl]
      refine ⟨fun ⟨_, hA', hs, hg⟩ ↦ ⟨hA', fun i ↦ by simpa [snocWord, i.isLt] using hs i.castSucc,
        hg⟩, fun ⟨hA', hu', hg⟩ ↦ ⟨x N, hA', fun j ↦ ?_, hg⟩⟩
      obtain ⟨i, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · simpa [snocWord, i.isLt] using hu' i
      · simp [snocWord]
    rw [← hunion_a, measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_a trivial trivial hne)
      (fun _ _ ↦ (((measurable_prependPrefix w).comp (measurable_shiftTail N)) hA).inter
        ((measurableSet_prefixCyl _).inter (measurableSet_goodTailEvent Λ k₀ δ N)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases htop_a : ∀ ⦃c d : P⦄, d < c →
        wordCount u d + (if a = d then 1 else 0) + k₀ d ≤
          wordCount u c + (if a = c then 1 else 0) + k₀ c
    · have hus_good : snocWord u a ∈ goodWordsOfCount k₀ (N + 1) (wordCount (snocWord w a)) :=
        mem_goodWordsOfCount.mpr
          ⟨fun p ↦ by rw [wordCount_snocWord, wordCount_snocWord, hu_cnt p],
            isOffsetLatticePrefix_snocWord (mem_goodWordsOfCount.mp hu).2 htop_a⟩
      rw [wordLift_apply_of_mem_goodWordsOfCount hcent (snocWord w a) (snocWord u a) hus_good
        (hA.inter (measurableSet_goodTailEvent Λ k₀ δ N))]
      have hmult_wu : prefixMultiset w = prefixMultiset u :=
        Multiset.ext.mpr fun p ↦ by simpa [wordCount_def] using (hu_cnt p).symm
      have hcomp_eq : ∀ {y : ℕ → P}, y ∈ prefixCyl (snocWord u a) →
          prependPrefix (snocWord w a) (shiftTail (N + 1) y) = prependPrefix w (shiftTail N y) := by
        intro y hy; rw [prependPrefix_snocWord_eq]; congr 1; funext m
        cases m with
        | zero => simpa [consSeq, snocWord] using (mem_prefixCyl.mp hy (Fin.last N)).symm
        | succ m => simp [consSeq, shiftTail_apply, Nat.add_assoc, Nat.add_comm 1 m]
      congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, E_a]
      refine ⟨fun ⟨⟨hA', hgw⟩, hcyl, _⟩ ↦ ?_, fun ⟨hAw, hcyl, hgx⟩ ↦ ?_⟩
      · have hx_u : x ∈ prefixCyl u := mem_prefixCyl.mpr fun i : Fin N ↦ by
          simpa [snocWord, i.isLt] using mem_prefixCyl.mp hcyl i.castSucc
        rw [hcomp_eq hcyl] at hA' hgw
        refine ⟨hA', hcyl, ?_⟩
        rw [← prependPrefix_shiftTail_eq hx_u]
        exact (prependPrefix_mem_goodTailEvent_iff le_rfl hmult_wu _).mp hgw
      · have hx_u : x ∈ prefixCyl u := mem_prefixCyl.mpr fun i : Fin N ↦ by
          simpa [snocWord, i.isLt] using mem_prefixCyl.mp hcyl i.castSucc
        have hgw : prependPrefix w (shiftTail N x) ∈ goodTailEvent Λ k₀ δ N := by
          rw [prependPrefix_mem_goodTailEvent_iff le_rfl hmult_wu, prependPrefix_shiftTail_eq hx_u]
          exact hgx
        rw [← hcomp_eq hcyl] at hAw hgw
        exact ⟨⟨hAw, hgw⟩, hcyl, goodTailEvent_mono Λ k₀ δ (Nat.le_succ N) hgx⟩
    · have hE_empty : E_a a = ∅ := by
        ext x; simp only [E_a, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hcyl hg; apply htop_a; intro c d hdc
        have hstep := (mem_goodTailEvent.mp hg).2.1 hdc (N + 1) (Nat.le_succ N)
        have hcnt : ∀ q : P, prefixCount x (N + 1) q = wordCount u q + if a = q then 1 else 0 :=
          fun q ↦ by
            rw [← prependPrefix_shiftTail_eq hcyl, prefixCount_prepend_ge _ _ le_rfl q,
              Nat.sub_self, prefixCount_zero, Nat.add_zero, wordCount_snocWord]
        rwa [hcnt d, hcnt c] at hstep
      have hLHS_zero :
          wordLift Λ k₀ δ μ (N + 1) (snocWord w a) (A ∩ goodTailEvent Λ k₀ δ N) = 0 := by
        refine wordLift_apply_eq_zero _ (hA.inter (measurableSet_goodTailEvent Λ k₀ δ N))
          fun _ _ x _ _ ⟨_, hgs⟩ ↦ htop_a fun c d hdc ↦ ?_
        have hstep := (mem_goodTailEvent.mp hgs).2.1 hdc (N + 1) (Nat.le_succ N)
        have hcnt : ∀ q : P,
            prefixCount (prependPrefix (snocWord w a) (shiftTail (N + 1) x)) (N + 1) q =
              wordCount u q + if a = q then 1 else 0 := fun q ↦ by
          rw [prefixCount_prepend_ge _ _ le_rfl q, Nat.sub_self, prefixCount_zero, Nat.add_zero,
            wordCount_snocWord, hu_cnt q]
        rwa [hcnt d, hcnt c] at hstep
      rw [hE_empty, measure_empty, hLHS_zero]
  · push Not at hclose_w; obtain ⟨p₀, hp₀⟩ := hclose_w
    have hRHS_zero : wordLift Λ k₀ δ μ N w A = 0 :=
      wordLift_apply_eq_zero w hA fun u hu x hcyl hg _ ↦ not_le_of_gt hp₀ <| by
        have hcl := (mem_goodTailEvent.mp hg).2.2 N le_rfl p₀
        have hcnt : prefixCount x N p₀ = wordCount w p₀ := by
          rw [← prependPrefix_shiftTail_eq hcyl, prefixCount_prepend_ge _ _ le_rfl p₀,
            Nat.sub_self, prefixCount_zero, Nat.add_zero, (mem_goodWordsOfCount.mp hu).1 p₀]
        rwa [← hcnt]
    rw [hRHS_zero]
    refine Finset.sum_eq_zero fun a _ ↦ wordLift_apply_eq_zero _
      (hA.inter (measurableSet_goodTailEvent Λ k₀ δ N)) fun _ _ x _ _ ⟨_, hgs⟩ ↦
      not_le_of_gt hp₀ <| by
        have hcl := (mem_goodTailEvent.mp hgs).2.2 N le_rfl p₀
        have hcnt : prefixCount (prependPrefix (snocWord w a) (shiftTail (N + 1) x)) N p₀ =
            wordCount w p₀ := by
          rw [prependPrefix_snocWord_eq, prefixCount_prepend_ge w _ le_rfl p₀,
            Nat.sub_self, prefixCount_zero, Nat.add_zero]
        rwa [← hcnt]

/-- Uniform upper bound `ENNReal.ofReal α₀⁻¹` on the total mass of `liftMeasure Λ k₀ δ μ N`. -/
theorem liftMeasure_univ_le {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ α₀ : ℝ}
    (hα₀ : 0 < α₀) {μ : Measure (ℕ → P)} [IsProbabilityMeasure μ]
    (hcent : IsOffsetLatticeCentral P k₀ μ) {N : ℕ}
    (hlb : ∀ c : P → ℕ, (∑ p : P, c p = N) →
      (∀ p : P, |(c p : ℝ) - N * Λ p| ≤ δ * N) →
      α₀ * ((wordsOfCount N c).card : ℝ) ≤ ((goodWordsOfCount k₀ N c).card : ℝ)) :
    liftMeasure Λ k₀ δ μ N Set.univ ≤ ENNReal.ofReal α₀⁻¹ := by
  classical
  let C : Finset (P → ℕ) := Finset.univ.image fun w : Fin N → P ↦ wordCount w
  rw [liftMeasure_apply, ← Finset.sum_fiberwise_of_maps_to (t := C) (fun w _ ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ w))]
  have hfib_le : ∀ c ∈ C,
      (∑ w ∈ Finset.univ.filter (fun w : Fin N → P ↦ wordCount w = c),
        wordLift Λ k₀ δ μ N w Set.univ) ≤ ENNReal.ofReal α₀⁻¹ * μ (countEvent N c) := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨w_c, _, rfl⟩
    let c₀ := wordCount w_c
    rw [show (Finset.univ.filter fun w : Fin N → P ↦ wordCount w = c₀) = wordsOfCount N c₀ from by
      ext w; simp [mem_wordsOfCount, funext_iff]]
    by_cases hclose : ∀ p : P, |(c₀ p : ℝ) - N * Λ p| ≤ δ * N
    · have hcard_lb := hlb c₀ (sum_wordCount w_c) hclose
      have hw_pos : 0 < (wordsOfCount N c₀).card :=
        Finset.card_pos.mpr ⟨w_c, mem_wordsOfCount.mpr fun _ ↦ rfl⟩
      have hne_g : (goodWordsOfCount k₀ N c₀).Nonempty := Finset.card_pos.mp <|
        Nat.cast_pos.mp <| lt_of_lt_of_le (mul_pos hα₀ (Nat.cast_pos.mpr hw_pos)) hcard_lb
      let u₀ := hne_g.choose; have hu₀ := hne_g.choose_spec
      have hterm_eq : ∀ w ∈ wordsOfCount N c₀,
          wordLift Λ k₀ δ μ N w Set.univ = μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N) := by
        intro w hw
        have hw_c : wordCount w = c₀ := funext (mem_wordsOfCount.mp hw)
        rw [wordLift_apply_of_mem_goodWordsOfCount hcent w u₀ (hw_c.symm ▸ hu₀) MeasurableSet.univ,
          Set.preimage_univ, Set.univ_inter]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      have hconst_good : ∀ u ∈ goodWordsOfCount k₀ N c₀,
          μ (prefixCyl u ∩ goodTailEvent Λ k₀ δ N) =
            μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N) := fun u hu ↦ by
        have hmult : prefixMultiset u = prefixMultiset u₀ := Multiset.ext.mpr fun p ↦ by
          simpa [wordCount_def] using
            ((mem_goodWordsOfCount.mp hu).1 p).trans ((mem_goodWordsOfCount.mp hu₀).1 p).symm
        let B : Set (ℕ → P) := prependPrefix u₀ ⁻¹' goodTailEvent Λ k₀ δ N
        have hrew : ∀ {v : Fin N → P}, prefixMultiset v = prefixMultiset u₀ →
            prefixCyl v ∩ goodTailEvent Λ k₀ δ N = prefixCyl v ∩ (shiftTail N) ⁻¹' B := by
          intro v hmv; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, B]
          exact ⟨fun ⟨hcyl, hg⟩ ↦ ⟨hcyl, by
              rwa [← prependPrefix_mem_goodTailEvent_iff le_rfl hmv,
                prependPrefix_shiftTail_eq hcyl]⟩,
            fun ⟨hcyl, hg⟩ ↦ ⟨hcyl, by
              rw [← prependPrefix_shiftTail_eq hcyl]
              exact (prependPrefix_mem_goodTailEvent_iff le_rfl hmv _).mpr hg⟩⟩
        rw [hrew hmult, hrew rfl]
        exact ((isOffsetLatticeCentral_iff).mp hcent).2 N u u₀
          (mem_goodWordsOfCount.mp hu).2 (mem_goodWordsOfCount.mp hu₀).2 hmult
          ((measurable_prependPrefix u₀) (measurableSet_goodTailEvent Λ k₀ δ N))
      have hdisj_g : ((goodWordsOfCount k₀ N c₀) : Set (Fin N → P)).PairwiseDisjoint
          (fun u ↦ prefixCyl u ∩ goodTailEvent Λ k₀ δ N) := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne (funext fun i ↦ (mem_prefixCyl.mp h1.1 i).symm.trans (mem_prefixCyl.mp h2.1 i))
      have hunion_sub :
          (⋃ u ∈ goodWordsOfCount k₀ N c₀, prefixCyl u ∩ goodTailEvent Λ k₀ δ N) ⊆
            countEvent N c₀ := by
        rintro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hcyl, _⟩
        rw [mem_countEvent]; intro p
        rw [prefixCount_eq_wordCount,
          show (fun i : Fin N ↦ x i) = u from funext (mem_prefixCyl.mp hcyl)]
        exact (mem_goodWordsOfCount.mp hu).1 p
      have hgood_sum_le : ((goodWordsOfCount k₀ N c₀).card : ℝ≥0∞) *
            μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N) ≤ μ (countEvent N c₀) := by
        calc ((goodWordsOfCount k₀ N c₀).card : ℝ≥0∞) * μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N)
            = ∑ u ∈ goodWordsOfCount k₀ N c₀, μ (prefixCyl u ∩ goodTailEvent Λ k₀ δ N) := by
              rw [Finset.sum_congr rfl hconst_good, Finset.sum_const, nsmul_eq_mul]
          _ = μ (⋃ u ∈ goodWordsOfCount k₀ N c₀, prefixCyl u ∩ goodTailEvent Λ k₀ δ N) :=
              (measure_biUnion_finset hdisj_g fun u _ ↦
                (measurableSet_prefixCyl u).inter (measurableSet_goodTailEvent Λ k₀ δ N)).symm
          _ ≤ μ (countEvent N c₀) := measure_mono hunion_sub
      have hratio_le : ((wordsOfCount N c₀).card : ℝ≥0∞) ≤
          ENNReal.ofReal α₀⁻¹ * ((goodWordsOfCount k₀ N c₀).card : ℝ≥0∞) := by
        have hreal : ((wordsOfCount N c₀).card : ℝ) ≤
            α₀⁻¹ * ((goodWordsOfCount k₀ N c₀).card : ℝ) := by
          calc ((wordsOfCount N c₀).card : ℝ)
              = α₀⁻¹ * (α₀ * ((wordsOfCount N c₀).card : ℝ)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hα₀.ne', one_mul]
            _ ≤ α₀⁻¹ * ((goodWordsOfCount k₀ N c₀).card : ℝ) :=
                mul_le_mul_of_nonneg_left hcard_lb (inv_nonneg.mpr hα₀.le)
        simpa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le)] using
          ENNReal.ofReal_le_ofReal hreal
      calc ((wordsOfCount N c₀).card : ℝ≥0∞) * μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N)
          ≤ (ENNReal.ofReal α₀⁻¹ * ((goodWordsOfCount k₀ N c₀).card : ℝ≥0∞)) *
              μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N) := by gcongr
        _ = ENNReal.ofReal α₀⁻¹ * (((goodWordsOfCount k₀ N c₀).card : ℝ≥0∞) *
              μ (prefixCyl u₀ ∩ goodTailEvent Λ k₀ δ N)) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal α₀⁻¹ * μ (countEvent N c₀) := by gcongr
    · push Not at hclose; obtain ⟨p₀, hp₀⟩ := hclose
      refine (Finset.sum_eq_zero fun w hw ↦ wordLift_apply_eq_zero w MeasurableSet.univ
        fun u hu x hcyl hg _ ↦ not_le_of_gt hp₀ ?_).trans_le zero_le
      have hcnt : prefixCount x N p₀ = c₀ p₀ := by
        rw [← prependPrefix_shiftTail_eq hcyl, prefixCount_prepend_ge _ _ le_rfl p₀,
          Nat.sub_self, prefixCount_zero, Nat.add_zero, (mem_goodWordsOfCount.mp hu).1 p₀,
          mem_wordsOfCount.mp hw p₀]
      simpa [hcnt] using (mem_goodTailEvent.mp hg).2.2 N le_rfl p₀
  calc ∑ c ∈ C, ∑ w ∈ Finset.univ.filter (fun w : Fin N → P ↦ wordCount w = c),
        wordLift Λ k₀ δ μ N w Set.univ
      ≤ ∑ c ∈ C, ENNReal.ofReal α₀⁻¹ * μ (countEvent N c) := Finset.sum_le_sum hfib_le
    _ = ENNReal.ofReal α₀⁻¹ * ∑ c ∈ C, μ (countEvent N c) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal α₀⁻¹ * μ (⋃ c ∈ C, countEvent N c) := by
          rw [measure_biUnion_finset (pairwiseDisjoint_countEvent N C)
            fun c _ ↦ measurableSet_countEvent N c]
    _ = ENNReal.ofReal α₀⁻¹ := by rw [iUnion_countEvent_univ, measure_univ, mul_one]

/-- Restricting `liftMeasure Λ k₀ δ μ N` to `offsetLatticeSequences P k₀` recovers
`μ.restrict (goodTailEvent Λ k₀ δ N)`. -/
theorem liftMeasure_apply_inter_offsetLattice {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] {Λ : P → ℝ} {k₀ : P → ℕ} {δ : ℝ}
    {μ : Measure (ℕ → P)} (hcent : IsOffsetLatticeCentral P k₀ μ) (N : ℕ)
    {A : Set (ℕ → P)} (hA : MeasurableSet A) :
    liftMeasure Λ k₀ δ μ N (A ∩ offsetLatticeSequences P k₀) =
      μ (A ∩ goodTailEvent Λ k₀ δ N) := by
  classical
  have hcompl : μ (offsetLatticeSequences P k₀)ᶜ = 0 := ((isOffsetLatticeCentral_iff).mp hcent).1
  have hmeas_inter : MeasurableSet (A ∩ offsetLatticeSequences P k₀) :=
    hA.inter (measurableSet_offsetLatticeSequences k₀)
  rw [liftMeasure_apply]
  have hdisj_cyl : (Set.univ : Set (Fin N → P)).PairwiseDisjoint
      (fun w ↦ (A ∩ goodTailEvent Λ k₀ δ N ∩ offsetLatticeSequences P k₀) ∩ prefixCyl w) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (funext fun i ↦ (mem_prefixCyl.mp h1.2 i).symm.trans (mem_prefixCyl.mp h2.2 i))
  have hunion_cyl :
      (⋃ w ∈ (Finset.univ : Finset (Fin N → P)),
        (A ∩ goodTailEvent Λ k₀ δ N ∩ offsetLatticeSequences P k₀) ∩ prefixCyl w) =
        (A ∩ goodTailEvent Λ k₀ δ N) ∩ offsetLatticeSequences P k₀ := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff,
      mem_prefixCyl]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨fun i ↦ x i, h, fun _ ↦ rfl⟩⟩
  rw [← measure_inter_conull (s := A ∩ goodTailEvent Λ k₀ δ N) hcompl, ← hunion_cyl,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_cyl trivial trivial hne)
      (fun w _ ↦ ((hA.inter (measurableSet_goodTailEvent Λ k₀ δ N)).inter
        (measurableSet_offsetLatticeSequences k₀)).inter (measurableSet_prefixCyl w))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw_pref : IsOffsetLatticePrefix k₀ w
  · have hw_good : w ∈ goodWordsOfCount k₀ N (wordCount w) :=
      mem_goodWordsOfCount.mpr ⟨fun _ ↦ rfl, hw_pref⟩
    rw [wordLift_apply_of_mem_goodWordsOfCount hcent w w hw_good hmeas_inter]
    congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]
    refine ⟨fun ⟨⟨hA', hxL⟩, hcyl, hg⟩ ↦ ?_, fun ⟨⟨⟨hA', hg⟩, hxL⟩, hcyl⟩ ↦ ?_⟩
    · rw [prependPrefix_shiftTail_eq hcyl] at hA' hxL; exact ⟨⟨⟨hA', hg⟩, hxL⟩, hcyl⟩
    · rw [← prependPrefix_shiftTail_eq hcyl] at hA' hxL; exact ⟨⟨hA', hxL⟩, hcyl, hg⟩
  · have hRHS_zero :
        μ ((A ∩ goodTailEvent Λ k₀ δ N ∩ offsetLatticeSequences P k₀) ∩ prefixCyl w) = 0 := by
      convert measure_empty (μ := μ); ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨⟨_, _⟩, hxL⟩ hcyl; rw [← prependPrefix_shiftTail_eq hcyl] at hxL
      exact hw_pref (isOffsetLatticePrefix_of_prependPrefix_mem hxL)
    have hLHS_zero : wordLift Λ k₀ δ μ N w (A ∩ offsetLatticeSequences P k₀) = 0 :=
      wordLift_apply_eq_zero w hmeas_inter fun _ _ _ _ _ ⟨_, hxL⟩ ↦
        hw_pref (isOffsetLatticePrefix_of_prependPrefix_mem hxL)
    rw [hLHS_zero, hRHS_zero]

/-- `liftMeasure Λ k₀ δ μ N` assigns zero mass to the complement of `empFreqSet Λ`. -/
theorem liftMeasure_apply_compl_empFreqSet {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ)
    (μ : Measure (ℕ → P)) (N : ℕ) :
    liftMeasure Λ k₀ δ μ N (empFreqSet Λ)ᶜ = 0 := by
  classical
  rw [liftMeasure_apply]
  refine Finset.sum_eq_zero fun w _ ↦
    wordLift_apply_eq_zero w (measurableSet_empFreqSet Λ).compl fun u hu x hcyl hg hnot ↦ hnot ?_
  have hmult : prefixMultiset w = prefixMultiset u := Multiset.ext.mpr fun p ↦ by
    simpa [wordCount_def] using ((mem_goodWordsOfCount.mp hu).1 p).symm
  rw [prependPrefix_mem_empFreqSet_iff hmult, prependPrefix_shiftTail_eq hcyl]
  exact (mem_goodTailEvent.mp hg).1

/-- `liftMeasure Λ k₀ δ μ N` is invariant under replacing any length-`m` prefix (`m ≤ N`) by an
equal-multiset prefix while holding the `m`-tail measurable event `B` fixed. -/
theorem liftMeasure_perm_eq {P : Type*} [PartialOrder P] [Fintype P]
    [MeasurableSpace P] [DiscreteMeasurableSpace P] (Λ : P → ℝ) (k₀ : P → ℕ) (δ : ℝ)
    (μ : Measure (ℕ → P)) {m N : ℕ} (hmN : m ≤ N) {w₁ w₂ : Fin m → P}
    (hm : prefixMultiset w₁ = prefixMultiset w₂) {B : Set (ℕ → P)} (hB : MeasurableSet B) :
    liftMeasure Λ k₀ δ μ N (prefixCyl w₁ ∩ (shiftTail m) ⁻¹' B) =
      liftMeasure Λ k₀ δ μ N (prefixCyl w₂ ∩ (shiftTail m) ⁻¹' B) := by
  classical
  obtain ⟨σ, rfl⟩ := (prefixMultiset_eq_iff_exists_perm w₁ w₂).mp hm
  let σN : Equiv.Perm (Fin N) :=
    Equiv.ofBijective
      (fun j : Fin N ↦ if hj : (j : ℕ) < m then Fin.castLE hmN (σ ⟨j, hj⟩) else j)
      (Finite.injective_iff_bijective.mp fun j₁ j₂ h_eq ↦ by
        by_cases h1 : (j₁ : ℕ) < m <;> by_cases h2 : (j₂ : ℕ) < m
        · rw [dite_eq_left h1, dite_eq_left h2] at h_eq
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ)
            (σ.injective (Fin.castLE_injective hmN h_eq)))
        · rw [dite_eq_left h1, dite_eq_right h2] at h_eq
          exact absurd (h_eq ▸ (σ ⟨j₁, h1⟩).isLt) h2
        · rw [dite_eq_right h1, dite_eq_left h2] at h_eq
          exact absurd (h_eq.symm ▸ (σ ⟨j₂, h2⟩).isLt) h1
        · rw [dite_eq_right h1, dite_eq_right h2] at h_eq; exact h_eq)
  let BOf : (Fin N → P) → Set (ℕ → P) :=
    fun u ↦ (prependPrefix fun r : Fin (N - m) ↦ u (tailIndex hmN r)) ⁻¹' B
  have hBOf_meas : ∀ u : Fin N → P, MeasurableSet (BOf u) :=
    fun u ↦ (measurable_prependPrefix _) hB
  have hpart : ∀ v : Fin m → P,
      prefixCyl v ∩ (shiftTail m) ⁻¹' B =
        ⋃ u ∈ (Finset.univ.filter fun u : Fin N → P ↦ ∀ i : Fin m, u (Fin.castLE hmN i) = v i),
          prefixCyl u ∩ (shiftTail N) ⁻¹' (BOf u) := by
    intro v; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_prefixCyl, BOf]
    have htail_eq : ∀ u : Fin N → P, (∀ j : Fin N, x j = u j) →
        prependPrefix (fun r : Fin (N - m) ↦ u (tailIndex hmN r)) (shiftTail N x) =
          shiftTail m x := fun u hxu ↦ by
      funext k
      rcases lt_or_ge k (N - m) with hk | hk
      · rw [prependPrefix_of_lt _ _ hk, shiftTail_apply]
        simpa using (hxu (tailIndex hmN ⟨k, hk⟩)).symm
      · rw [prependPrefix_of_le _ _ hk, shiftTail_apply, shiftTail_apply]
        congr 1; omega
    refine ⟨fun ⟨hxv, hxB⟩ ↦ ⟨fun j ↦ x j, ⟨hxv, fun _ ↦ rfl, ?_⟩⟩,
      fun ⟨u, huv, hxu, hxB⟩ ↦ ⟨fun i ↦ (hxu (Fin.castLE hmN i)).trans (huv i), ?_⟩⟩
    · rwa [htail_eq _ fun _ ↦ rfl]
    · rwa [← htail_eq u hxu]
  have hdisj : ∀ (S : Finset (Fin N → P)),
      (S : Set (Fin N → P)).PairwiseDisjoint (fun u ↦ prefixCyl u ∩ (shiftTail N) ⁻¹' BOf u) :=
    fun _ u₁ _ u₂ _ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦
      hne (funext fun j ↦ (mem_prefixCyl.mp h1.1 j).symm.trans (mem_prefixCyl.mp h2.1 j))
  rw [hpart (w₂ ∘ ⇑σ), hpart w₂,
    measure_biUnion_finset (hdisj _) (fun u _ ↦ (measurableSet_prefixCyl u).inter
      ((measurable_shiftTail N) (hBOf_meas u))),
    measure_biUnion_finset (hdisj _) (fun u _ ↦ (measurableSet_prefixCyl u).inter
      ((measurable_shiftTail N) (hBOf_meas u)))]
  refine Finset.sum_bij (fun u _ ↦ u ∘ ⇑σN.symm)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
      have h1 := (Finset.mem_filter.mp hu).2 (σ.symm i)
      have hσ_app : σN.symm (Fin.castLE hmN i) = Fin.castLE hmN (σ.symm i) := by
        apply σN.injective
        rw [Equiv.apply_symm_apply]
        simp [σN, (σ.symm i).isLt]
      simpa [hσ_app] using h1⟩)
    (fun u₁ _ u₂ _ h ↦ funext fun j ↦ by
      have := congrFun h (σN j); simpa using this)
    (fun u' hu' ↦ ⟨u' ∘ ⇑σN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
      have h1 := (Finset.mem_filter.mp hu').2 (σ i)
      simpa [σN, i.isLt] using h1⟩, funext fun j ↦ by simp⟩)
    (fun u _ ↦ ?_)
  have htail_same : (fun r : Fin (N - m) ↦ (u ∘ ⇑σN.symm) (tailIndex hmN r)) =
      fun r : Fin (N - m) ↦ u (tailIndex hmN r) := funext fun r ↦ by
    have hfix : σN.symm (tailIndex hmN r) = tailIndex hmN r := by
      apply σN.injective; rw [Equiv.apply_symm_apply]
      simp [σN]
    simp [hfix]
  have hBOf_same : BOf (u ∘ ⇑σN.symm) = BOf u := by simp only [BOf, htail_same]
  have hwc_eq : wordCount (u ∘ ⇑σN.symm) = wordCount u := funext fun p ↦ by
    simp [wordCount_def, prefixMultiset_comp_perm]
  have hmult_eq : prefixMultiset u = prefixMultiset (u ∘ ⇑σN.symm) :=
    (prefixMultiset_comp_perm u σN.symm).symm
  have hgood_same : prependPrefix u ⁻¹' goodTailEvent Λ k₀ δ N =
      prependPrefix (u ∘ ⇑σN.symm) ⁻¹' goodTailEvent Λ k₀ δ N := by
    ext t; exact prependPrefix_mem_goodTailEvent_iff le_rfl hmult_eq t
  rw [liftMeasure_apply_prefixCyl_inter_shiftTail Λ k₀ δ μ N u (hBOf_meas u),
    liftMeasure_apply_prefixCyl_inter_shiftTail Λ k₀ δ μ N (u ∘ ⇑σN.symm) (hBOf_meas _)]
  simp only [hBOf_same, hwc_eq, hgood_same]

end Papers.arxiv_2210_08543
