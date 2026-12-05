module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiu Hart, Yosef Rinott, "Posterior
   Probabilities: Dominance and Optimism", arXiv:2209.11601 (v1),
   https://arxiv.org/abs/2209.11601, DOI: https://doi.org/10.1016/j.econlet.2020.109352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11601.Defs
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Monotonic Optimism and Monotonic Strengthening

Complete formalization of Subsection 2.1 of Sergiu Hart and Yosef
Rinott, *"Posterior Probabilities: Dominance and Optimism"*, `arXiv:2209.11601v1` (*Economics
Letters* 194, September 2020, Article 109352), following the full two-cycle proof in `3.tex`.
All declarations are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_11601.isMonotonicStrengthening_lawLRDominated`: `(a) ⇒ (c)`.
* `Papers.arxiv_2209_11601.lawLRDominated_mem_convexHull_upperSet_cond`: `(c) ⇒ (b)` under
  `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0`.
* `Papers.arxiv_2209_11601.mem_convexHull_upperSet_cond_isMonotonicStrengthening`: `(b) ⇒ (a)`.
* `Papers.arxiv_2209_11601.LawLRDominated.comp_mlrp`: `(c) ⇒ (d)` (MLRP composition).
* `Papers.arxiv_2209_11601.LawLRDominated.map_monotone`: `(d) ⇒ (e)` (monotone pushforward).
* `Papers.arxiv_2209_11601.posteriorProb_monotone_on_pos` and
  `Papers.arxiv_2209_11601.mlrp_upperSet_posteriorLaw_lrDominated`: `(e) ⇒ (f)`.
* `Papers.arxiv_2209_11601.isMonotonicOptimistic_lawLRDominated`: `(f) ⇒ (c)` via 4-signal
  MLRP channel on adjacent positive-prior states.
* `Papers.arxiv_2209_11601.prop4_monotonicOptimism_tfae`,
  `Papers.arxiv_2209_11601.prop4_monotonicOptimism_tfae_of_pos`, and
  `Papers.arxiv_2209_11601.prop4_cde_tfae`: full 6-way Proposition 4 equivalence and
  unconditional `(c) ↔ (d) ↔ (e)`.
* `Papers.arxiv_2209_11601.bob_carroll_comparison_of_signal_abs_cont`,
  `Papers.arxiv_2209_11601.bob_carroll_comparison`, and
  `Papers.arxiv_2209_11601.bob_carroll_comparison_of_pos`: Bob–Carroll three-agent comparison
  under signal-level absolute continuity, prior absolute continuity, and full Alice support.
* `Papers.arxiv_2209_11601.witness_prop4_and_bob_carroll_fin3`: joint witness on `Fin 3`.

## Source correspondence

* `2.tex`: Subsection 2.1 (lines 362–472), Proposition 4
  (, lines 409–424), proof outline (lines 436–454), and Bob–Carroll comparison
  (lines 458–471).
* `3.tex`: Subsection 2.1 full statement and proof of Proposition 4
  (lines 191–376): Cycle 1 `(a) ⇒ (c) ⇒ (b) ⇒ (a)` (lines 245–294) and Cycle 2
  `(c) ⇒ (d) ⇒ (e) ⇒ (f) ⇒ (c)` (lines 296–375).

## Formalization Notes

* **Zero-prior boundary condition in Proposition 4 (`2.tex:409-424`, `3.tex:205-226, 242-243`)**:
  The proof writes *"We assume without loss of generality that `π(θ) > 0` for all `θ ∈ Θ`."*
  When `π{θ} = 0 < π'{θ}`, this reduction fails (`counterexample_prop4_without_abs_cont` in
  `Errata.lean`). Imposing `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0` restores the 6-way equivalence
  (`prop4_monotonicOptimism_tfae`), while `(c) ↔ (d) ↔ (e)` holds unconditionally
  (`prop4_cde_tfae`).
* **Alice–Bob support condition in the three-agent comparison (`2.tex:458-471`)**:
  When `π_A{θ} = 0 < π_B{θ}`, a signal emitted exclusively in state `θ` has zero probability under
  Alice's prior (leaving Alice's Bayesian posterior undefined) while occurring with positive
  probability under Bob's and Carroll's priors (`counterexample_bob_carroll_without_abs_cont` in
  `Errata.lean`). Requiring `(σ ∘ₘ π_B) ≪ (σ ∘ₘ π_A)`
  (`bob_carroll_comparison_of_signal_abs_cont`), `π_B ≪ π_A` (`bob_carroll_comparison`), or full
  support of `π_A` (`bob_carroll_comparison_of_pos`) ensures `(σ ∘ₘ π_B), (σ ∘ₘ π_C) ≪ (σ ∘ₘ π_A)`.
-/

public section

namespace Papers.arxiv_2209_11601

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory

section Helpers

private lemma measure_eq_sum_univ {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (A : Set α) :
    μ A = ∑ a : α, A.indicator (fun a ↦ μ {a}) a := by
  classical
  have hdec : A = ⋃ a ∈ Finset.univ.filter (· ∈ A), ({a} : Set α) := by ext x; simp
  have hdisj : (Finset.univ.filter (· ∈ A) : Set α).PairwiseDisjoint (fun a ↦ ({a} : Set α)) :=
    fun _ _ _ _ hxy ↦ disjoint_singleton.2 hxy
  conv_lhs => rw [hdec]
  rw [measure_biUnion_finset hdisj fun a _ ↦ measurableSet_singleton a, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

private lemma measureReal_eq_sum_singletons {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (A : Set α) :
    μ.real A = ∑ a : α, A.indicator (fun a ↦ μ.real {a}) a := by
  classical
  rw [measureReal_def, measure_eq_sum_univ μ A, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, measureReal_def]
  · exact fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, measure_ne_top μ {a}]

private lemma measureReal_univ_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    μ.real univ = ∑ a : α, μ.real {a} := by rw [measureReal_eq_sum_singletons]; simp

private lemma comp_apply_singleton_real {Θ S : Type*} [Fintype Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ] (s : S) :
    (σ ∘ₘ π).real {s} = ∑ θ : Θ, π.real {θ} * (σ θ).real {s} := by
  have hsum : (σ ∘ₘ π) {s} = ∑ θ : Θ, π {θ} * σ θ {s} := by
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton s),
      tsum_fintype]
    simp [smul_eq_mul]
  rw [measureReal_def, hsum, ENNReal.toReal_sum fun θ _ ↦
    ENNReal.mul_ne_top (measure_ne_top π _) (measure_ne_top (σ θ) _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

private lemma cond_apply_singleton_real {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (A : Set α) (z : α) :
    (μ[|A]).real {z} = A.indicator (fun w ↦ μ.real {w} / μ.real A) z := by
  classical
  rw [measureReal_def, cond_apply' (measurableSet_singleton z), ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  by_cases hz : z ∈ A
  · rw [inter_eq_right.2 (singleton_subset_iff.2 hz)]; simp [hz, measureReal_def, div_eq_inv_mul]
  · have hinter : A ∩ {z} = ∅ := by
      ext w; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hw hweq ↦ hz (hweq ▸ hw)
    simp [hz, hinter]

private lemma smul_cond_add_real_singleton {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) [IsFiniteMeasure π] (Γ : Set Θ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (z : Θ) :
    (ENNReal.ofReal a • π[|Γ] + ENNReal.ofReal (1 - a) • π).real {z} =
      a * (π[|Γ]).real {z} + (1 - a) * π.real {z} := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1,
    ENNReal.toReal_ofReal (sub_nonneg.2 ha.2), ← measureReal_def, ← measureReal_def]

private lemma measure_ne_zero_iff_real_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A : Set α} : μ A ≠ 0 ↔ 0 < μ.real A := by
  rw [measureReal_def]
  exact ⟨fun h ↦ ENNReal.toReal_pos h (measure_ne_top μ A), fun h h0 ↦ by simp [h0] at h⟩

private lemma measure_eq_zero_iff_real_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A : Set α} : μ A = 0 ↔ μ.real A = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]; simp [measure_ne_top μ A]

private lemma upperSet_subset_total {α : Type*} [LinearOrder α] {Γ₁ Γ₂ : Set α}
    (h₁ : IsUpperSet Γ₁) (h₂ : IsUpperSet Γ₂) : Γ₁ ⊆ Γ₂ ∨ Γ₂ ⊆ Γ₁ := by
  by_cases h : Γ₁ ⊆ Γ₂
  · exact Or.inl h
  · refine Or.inr fun y hy ↦ ?_
    obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.1 h
    exact (le_total y x).elim (fun hyx ↦ absurd (h₂ hyx hy) hx₂) (fun hxy ↦ h₁ hxy hx₁)

private lemma exists_min_upperSet {α : Type*} [LinearOrder α]
    {ℱ : Finset (Set α)} (hne : ℱ.Nonempty) (hup : ∀ Γ ∈ ℱ, IsUpperSet Γ) :
    ∃ Γ₀ ∈ ℱ, ∀ Γ ∈ ℱ, Γ₀ ⊆ Γ := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp at hne
  | @insert A s hAs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨A, Finset.mem_singleton_self A, fun Γ hΓ ↦ (Finset.mem_singleton.1 hΓ).symm.subset⟩
    · obtain ⟨B, hBs, hBmin⟩ := ih hs fun Γ hΓ ↦ hup Γ (Finset.mem_insert_of_mem hΓ)
      rcases upperSet_subset_total (hup A (Finset.mem_insert_self A s))
        (hup B (Finset.mem_insert_of_mem hBs)) with hAB | hBA
      · exact ⟨A, Finset.mem_insert_self A s, fun Γ hΓ ↦
          (Finset.mem_insert.1 hΓ).elim (fun h ↦ h.symm.subset) (fun h ↦ hAB.trans (hBmin Γ h))⟩
      · exact ⟨B, Finset.mem_insert_of_mem hBs, fun Γ hΓ ↦
          (Finset.mem_insert.1 hΓ).elim (fun h ↦ h ▸ hBA) (hBmin Γ)⟩

end Helpers

/-! ### First Equivalence Cycle: Monotonic Strengthening, LR Order, and Upper-Set Convex Hull -/

section Cycle1

private lemma isGammaStrengthening_real_singleton_eq_zero {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {π₁ π₂ : Measure Θ} [IsFiniteMeasure π₁] {Γ : Set Θ}
    (h : IsGammaStrengthening π₁ π₂ Γ) {θ : Θ} (hθ : π₁.real {θ} = 0) : π₂.real {θ} = 0 := by
  obtain ⟨a, ha, rfl⟩ := isGammaStrengthening_iff.1 h
  rw [smul_cond_add_real_singleton π₁ Γ ha θ, cond_apply_singleton_real]
  by_cases hmem : θ ∈ Γ <;> simp [hmem, hθ]

private lemma isMonotonicStrengthening_real_singleton_eq_zero {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Preorder Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    (h : IsMonotonicStrengthening π π') {θ : Θ} (hθ : π.real {θ} = 0) : π'.real {θ} = 0 := by
  induction h with
  | refl => exact hθ
  | step h₁₂ _ _ hstep ih =>
    have hprob : IsProbabilityMeasure _ := h₁₂.isProbabilityMeasure_right
    exact isGammaStrengthening_real_singleton_eq_zero hstep ih

private lemma isGammaStrengthening_lawLRDominated {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Preorder Θ] {π₁ π₂ : Measure Θ} [IsFiniteMeasure π₁]
    {Γ : Set Θ} (hΓ : IsUpperSet Γ) (h : IsGammaStrengthening π₁ π₂ Γ) :
    LawLRDominated π₁ π₂ := by
  obtain ⟨a, ha, rfl⟩ := isGammaStrengthening_iff.1 h
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rw [smul_cond_add_real_singleton π₁ Γ ha x, smul_cond_add_real_singleton π₁ Γ ha y]
  have hcond : π₁.real {y} * (π₁[|Γ]).real {x} ≤ π₁.real {x} * (π₁[|Γ]).real {y} := by
    rw [cond_apply_singleton_real, cond_apply_singleton_real]
    by_cases hx : x ∈ Γ
    · simp only [hx, hΓ hxy hx, indicator_of_mem]; exact le_of_eq (by ring)
    · simp only [hx, not_false_eq_true, indicator_of_notMem, mul_zero]
      exact mul_nonneg measureReal_nonneg
        (by by_cases hy : y ∈ Γ <;> simp [hy, div_nonneg, measureReal_nonneg])
  linarith [mul_le_mul_of_nonneg_left hcond ha.1]

/-- If Carroll's prior `π'` is a monotonic strengthening of `π` on a finite linearly ordered state
space `Θ`, then `π'` dominates `π` in the likelihood-ratio order on `Θ`. -/
theorem isMonotonicStrengthening_lawLRDominated {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ] {π π' : Measure Θ} [IsProbabilityMeasure π]
    (h : IsMonotonicStrengthening π π') : LawLRDominated π π' := by
  induction h with
  | refl => exact LawLRDominated.refl π
  | step h₁₂ hΓ _ hstep ih =>
    have hprob : IsProbabilityMeasure _ := h₁₂.isProbabilityMeasure_right
    exact ih.trans (isGammaStrengthening_lawLRDominated hΓ hstep)

private lemma sum_step_diff_eq {m : ℕ} (h : Fin m → ℝ) (k : Fin m) :
    (∑ i : Fin m, if i ≤ k then
        (if i.val = 0 then h i else h i - h ⟨i.val - 1, by omega⟩) else 0) = h k := by
  obtain ⟨kv, hkv⟩ := k
  induction kv with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hkv⟩]
    · simp
    · intro i _ hne
      simp [show ¬ (i ≤ ⟨0, hkv⟩) from fun hle ↦ hne (Fin.ext (Nat.eq_zero_of_le_zero hle))]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  | succ n ih =>
    have hn : n < m := Nat.lt_of_succ_lt hkv
    let kn1 : Fin m := ⟨n + 1, hkv⟩
    let kn : Fin m := ⟨n, hn⟩
    have hsplit : ∀ i : Fin m,
        (if i ≤ kn1 then (if i.val = 0 then h i else h i - h ⟨i.val - 1, by omega⟩) else 0) =
        (if i ≤ kn then (if i.val = 0 then h i else h i - h ⟨i.val - 1, by omega⟩) else 0) +
        (if i = kn1 then h kn1 - h kn else 0) := fun i ↦ by
      by_cases hle : i ≤ kn
      · have hle' : i ≤ kn1 := le_trans hle (Fin.mk_le_mk.2 (Nat.le_succ n))
        have hne : i ≠ kn1 := by rintro rfl; exact absurd (Fin.mk_le_mk.1 hle) (by omega)
        simp [hle, hle', hne, kn1, kn]
      · by_cases heq : i = kn1
        · subst heq; simp [hle, kn1, kn]
        · have hle' : ¬ (i ≤ kn1) := fun hle2 ↦ heq (Fin.ext
            (Nat.le_antisymm hle2 (Nat.succ_le_of_lt (not_le.1 hle))))
          simp [hle, hle', heq]
    change (∑ i : Fin m, if i ≤ kn1 then _ else 0) = h kn1
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hn, Finset.sum_ite_eq' Finset.univ kn1]
    simp only [Finset.mem_univ, ↓reduceIte, kn]; ring

/-- Under `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0`, if `LawLRDominated π π'`, then `pmfVec π'` lies
in the convex hull of the upper-set conditioned probability vectors `pmfVec (π[|Γ])` (`Γ` upper
set with `π Γ ≠ 0`). -/
theorem lawLRDominated_mem_convexHull_upperSet_cond {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ] {π π' : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (habs : ∀ θ : Θ, π.real {θ} = 0 → π'.real {θ} = 0) (hlr : LawLRDominated π π') :
    pmfVec π' ∈ convexHull ℝ
      {v : Θ → ℝ | ∃ Γ : Set Θ, IsUpperSet Γ ∧ π Γ ≠ 0 ∧ v = pmfVec (π[|Γ])} := by
  classical
  let hfinΘ := Fintype.ofFinite Θ
  let P : Finset Θ := Finset.univ.filter fun θ ↦ 0 < π.real {θ}
  let m : ℕ := P.card
  let e : Fin m ↪o Θ := P.orderEmbOfFin rfl
  have he_pos : ∀ i : Fin m, 0 < π.real {e i} :=
    fun i ↦ (Finset.mem_filter.1 (P.orderEmbOfFin_mem rfl i)).2
  let h : Fin m → ℝ := fun i ↦ π'.real {e i} / π.real {e i}
  have hh_mono : Monotone h := fun i j hij ↦ by
    rw [show h i = _ from rfl, show h j = _ from rfl, div_le_div_iff₀ (he_pos i) (he_pos j)]
    linarith [hlr.mul_le_mul (e.monotone hij)]
  let a : Fin m → ℝ := fun i ↦ if i.val = 0 then h i else h i - h ⟨i.val - 1, by omega⟩
  have ha_nonneg : ∀ i : Fin m, 0 ≤ a i := fun i ↦ by
    dsimp only [a]; split_ifs with h0
    · exact div_nonneg measureReal_nonneg (he_pos i).le
    · exact sub_nonneg.2 (hh_mono (Fin.mk_le_mk.2 (by omega)))
  let Γ : Fin m → Set Θ := fun i ↦ Ici (e i)
  have hΓ_pos : ∀ i : Fin m, 0 < π.real (Γ i) := fun i ↦
    (he_pos i).trans_le (ENNReal.toReal_mono (measure_ne_top π _)
      (measure_mono (singleton_subset_iff.2 self_mem_Ici)))
  have hΓ_nz : ∀ i : Fin m, π (Γ i) ≠ 0 :=
    fun i ↦ (measure_ne_zero_iff_real_pos π).2 (hΓ_pos i)
  let w : Fin m → ℝ := fun i ↦ a i * π.real (Γ i)
  let z : Fin m → Θ → ℝ := fun i ↦ pmfVec (π[|Γ i])
  have hw_nonneg : ∀ i : Fin m, 0 ≤ w i := fun i ↦ mul_nonneg (ha_nonneg i) (hΓ_pos i).le
  have hz_mem : ∀ i : Fin m, z i ∈
      {v : Θ → ℝ | ∃ Γ₀ : Set Θ, IsUpperSet Γ₀ ∧ π Γ₀ ≠ 0 ∧ v = pmfVec (π[|Γ₀])} :=
    fun i ↦ ⟨Γ i, IsUpperSet.Ici (e i), hΓ_nz i, rfl⟩
  have hpt : ∀ θ : Θ, (∑ i : Fin m, w i * z i θ) = pmfVec π' θ := fun θ ↦ by
    rw [pmfVec_apply]
    by_cases hθP : θ ∈ P
    · obtain ⟨k, rfl⟩ : θ ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin P rfl]
      have hterm : ∀ i : Fin m, w i * z i (e k) =
          (if i ≤ k then a i else 0) * π.real {e k} := fun i ↦ by
        simp only [w, z, pmfVec_apply, cond_apply_singleton_real]
        have hmem_iff : e k ∈ Γ i ↔ i ≤ k := by simp [Γ, mem_Ici]
        by_cases hik : i ≤ k
        · simp only [hik, ↓reduceIte, hmem_iff.2 hik, indicator_of_mem]
          calc a i * π.real (Γ i) * (π.real {e k} / π.real (Γ i))
              = a i * (π.real (Γ i) * (π.real {e k} / π.real (Γ i))) := by ring
            _ = a i * π.real {e k} := by rw [mul_div_cancel₀ _ (hΓ_pos i).ne']
        · rw [indicator_of_notMem (fun hm ↦ hik (hmem_iff.1 hm))]; simp [hik]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [show (∑ i : Fin m, if i ≤ k then a i else 0) = h k from sum_step_diff_eq h k]
      exact div_mul_cancel₀ _ (he_pos k).ne'
    · have h0 : π.real {θ} = 0 := le_antisymm (not_lt.1 fun hp ↦
        hθP (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hp⟩)) measureReal_nonneg
      rw [habs θ h0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [z, pmfVec_apply, cond_apply_singleton_real]
      by_cases hm : θ ∈ Γ i <;> simp [hm, h0]
  have hvec : (∑ i : Fin m, w i • z i) = pmfVec π' := by
    ext θ; rw [Finset.sum_apply]; simpa [Pi.smul_apply, smul_eq_mul] using hpt θ
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    have hcond_sum : ∀ i : Fin m, ∑ θ : Θ, z i θ = 1 := fun i ↦ by
      have hprob : IsProbabilityMeasure (π[|Γ i]) := cond_isProbabilityMeasure (hΓ_nz i)
      simp only [z, pmfVec_apply]; rw [← measureReal_univ_eq_sum, probReal_univ]
    calc ∑ i : Fin m, w i = ∑ i : Fin m, w i * (∑ θ : Θ, z i θ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcond_sum i, mul_one]
      _ = ∑ θ : Θ, ∑ i : Fin m, w i * z i θ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ θ : Θ, pmfVec π' θ := Finset.sum_congr rfl fun θ _ ↦ hpt θ
      _ = 1 := by simp only [pmfVec_apply]; rw [← measureReal_univ_eq_sum, probReal_univ]
  exact mem_convexHull_of_exists_fintype w z hw_nonneg hw_sum hz_mem hvec

private lemma measure_finset_sum_apply {Θ : Type*} [MeasurableSpace Θ]
    (ℱ : Finset (Set Θ)) (f : Set Θ → Measure Θ) (A : Set Θ) :
    (∑ Γ ∈ ℱ, f Γ) A = ∑ Γ ∈ ℱ, f Γ A := by
  classical
  induction ℱ using Finset.induction_on with
  | empty => simp
  | @insert Γ s hΓ ih => rw [Finset.sum_insert hΓ, Finset.sum_insert hΓ, add_apply, ih]

private lemma finset_sum_smul_isFiniteMeasure {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) [IsFiniteMeasure π] (ℱ : Finset (Set Θ)) (a : Set Θ → ℝ)
    (hℱ : ∀ Γ ∈ ℱ, π Γ ≠ 0) : IsFiniteMeasure (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  refine ENNReal.sum_lt_top.2 fun Γ hΓ ↦ ?_
  have hprob : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure (hℱ Γ hΓ)
  rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

private lemma finset_sum_smul_real_singleton {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) [IsFiniteMeasure π] (ℱ : Finset (Set Θ)) (a : Set Θ → ℝ)
    (hℱ : ∀ Γ ∈ ℱ, π Γ ≠ 0) (ha : ∀ Γ ∈ ℱ, 0 ≤ a Γ) (θ : Θ) :
    (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]).real {θ} = ∑ Γ ∈ ℱ, a Γ * (π[|Γ]).real {θ} := by
  rw [measureReal_def, measure_finset_sum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    have hprob : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure (hℱ Γ hΓ)
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ha Γ hΓ), ← measureReal_def]
  · intro Γ hΓ
    have hprob : IsProbabilityMeasure (π[|Γ]) := cond_isProbabilityMeasure (hℱ Γ hΓ)
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

private lemma convex_comb_upperSet_isMonotonicStrengthening {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [LinearOrder Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] :
    ∀ (n : ℕ) (ℱ : Finset (Set Θ)) (a : Set Θ → ℝ),
      ℱ.card = n → univ ∈ ℱ → (∀ Γ ∈ ℱ, IsUpperSet Γ ∧ π Γ ≠ 0) →
      (∀ Γ ∈ ℱ, 0 ≤ a Γ) → (∑ Γ ∈ ℱ, a Γ) = 1 →
      IsMonotonicStrengthening π (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]) := by
  classical
  let hfinΘ := Fintype.ofFinite Θ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ℱ a hcard huniv hℱ ha hsum
    by_cases hn1 : n ≤ 1
    · obtain ⟨Γ₀, hℱ_eq⟩ := Finset.card_eq_one.1
        (le_antisymm (hcard ▸ hn1) (Finset.card_pos.2 ⟨univ, huniv⟩))
      have hΓ₀_univ : univ = Γ₀ := Finset.mem_singleton.1 (hℱ_eq ▸ huniv)
      subst hΓ₀_univ
      rw [hℱ_eq, Finset.sum_singleton] at hsum ⊢
      rw [hsum, ENNReal.ofReal_one, one_smul, cond_univ]
      exact IsMonotonicStrengthening.refl π
    · obtain ⟨Γ_min, hΓ_mem, hΓ_sub⟩ :=
        exists_min_upperSet ⟨univ, huniv⟩ fun Γ hΓ ↦ (hℱ Γ hΓ).1
      have hΓ_up : IsUpperSet Γ_min := (hℱ Γ_min hΓ_mem).1
      have hΓ_nz : π Γ_min ≠ 0 := (hℱ Γ_min hΓ_mem).2
      have hΓ_ne_univ : Γ_min ≠ univ := fun heq ↦ by
        have hsub : ℱ ⊆ {univ} := fun Γ hΓ ↦ Finset.mem_singleton.2
          (Subset.antisymm (subset_univ Γ) (heq ▸ hΓ_sub Γ hΓ))
        have hle1 : ℱ.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      let ℱ' : Finset (Set Θ) := ℱ.erase Γ_min
      have hcard' : ℱ'.card < n := hcard ▸ Finset.card_erase_lt_of_mem hΓ_mem
      have huniv' : univ ∈ ℱ' := Finset.mem_erase.2 ⟨hΓ_ne_univ.symm, huniv⟩
      have hℱ' : ∀ Γ ∈ ℱ', IsUpperSet Γ ∧ π Γ ≠ 0 :=
        fun Γ hΓ ↦ hℱ Γ (Finset.mem_of_mem_erase hΓ)
      have hsum_split : a Γ_min + ∑ Γ ∈ ℱ', a Γ = 1 := by
        rw [← hsum, ← Finset.add_sum_erase ℱ a hΓ_mem]
      have ha_rest_nn : 0 ≤ ∑ Γ ∈ ℱ', a Γ :=
        Finset.sum_nonneg fun Γ hΓ ↦ ha Γ (Finset.mem_of_mem_erase hΓ)
      have ha_min_le : a Γ_min ≤ 1 := by linarith
      rcases ha_min_le.eq_or_lt with ha1 | ha_lt
      · have hzero : ∀ Γ ∈ ℱ', a Γ = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          fun Γ hΓ ↦ ha Γ (Finset.mem_of_mem_erase hΓ)).1 (by linarith)
        rw [← Finset.add_sum_erase ℱ _ hΓ_mem, ha1, ENNReal.ofReal_one, one_smul,
          Finset.sum_eq_zero fun Γ hΓ ↦ by simp [hzero Γ hΓ], add_zero]
        exact (isGammaStrengthening_cond π Γ_min).to_isMonotonicStrengthening hΓ_up hΓ_nz
      · have h1m_pos : 0 < 1 - a Γ_min := sub_pos.2 ha_lt
        let b : Set Θ → ℝ := fun Γ ↦ a Γ / (1 - a Γ_min)
        have hb_nonneg : ∀ Γ ∈ ℱ', 0 ≤ b Γ :=
          fun Γ hΓ ↦ div_nonneg (ha Γ (Finset.mem_of_mem_erase hΓ)) h1m_pos.le
        have hb_sum : ∑ Γ ∈ ℱ', b Γ = 1 := by
          simp only [b, ← Finset.sum_div]
          rw [show ∑ Γ ∈ ℱ', a Γ = 1 - a Γ_min by linarith, div_self h1m_pos.ne']
        let π₁ : Measure Θ := ∑ Γ ∈ ℱ', ENNReal.ofReal (b Γ) • π[|Γ]
        have hms₁ : IsMonotonicStrengthening π π₁ :=
          ih ℱ'.card hcard' ℱ' b rfl huniv' hℱ' hb_nonneg hb_sum
        have hπ₁_prob : IsProbabilityMeasure π₁ := hms₁.isProbabilityMeasure_right
        have hsum_fin : IsFiniteMeasure (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]) :=
          finset_sum_smul_isFiniteMeasure π ℱ a fun Γ hΓ ↦ (hℱ Γ hΓ).2
        have hπ_min_pos : 0 < π.real Γ_min := (measure_ne_zero_iff_real_pos π).1 hΓ_nz
        let C : ℝ := ∑ Γ ∈ ℱ', b Γ / π.real Γ
        have hC_pos : 0 < C := by
          obtain ⟨Γ₁, hΓ₁_mem, hΓ₁_pos⟩ : ∃ Γ₁ ∈ ℱ', 0 < b Γ₁ := by
            by_contra! hle
            linarith [Finset.sum_eq_zero fun Γ hΓ ↦ le_antisymm (hle Γ hΓ) (hb_nonneg Γ hΓ)]
          exact lt_of_lt_of_le
            (div_pos hΓ₁_pos ((measure_ne_zero_iff_real_pos π).1 (hℱ' Γ₁ hΓ₁_mem).2))
            (Finset.single_le_sum (f := fun Γ ↦ b Γ / π.real Γ)
              (fun Γ hΓ ↦ div_nonneg (hb_nonneg Γ hΓ) measureReal_nonneg) hΓ₁_mem)
        have hπ₁_on_min : ∀ θ ∈ Γ_min, π₁.real {θ} = π.real {θ} * C := fun θ hθ ↦ by
          rw [finset_sum_smul_real_singleton π ℱ' b (fun Γ hΓ ↦ (hℱ' Γ hΓ).2) hb_nonneg θ]
          simp only [C, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
          rw [cond_apply_singleton_real,
            indicator_of_mem (hΓ_sub Γ (Finset.mem_of_mem_erase hΓ) hθ)]; ring
        have hπ₁_min_real : π₁.real Γ_min = π.real Γ_min * C := by
          rw [measureReal_eq_sum_singletons π₁ Γ_min, measureReal_eq_sum_singletons π Γ_min,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun θ _ ↦ by
            by_cases hθ : θ ∈ Γ_min <;> simp [hθ, hπ₁_on_min]
        have hπ₁_min_nz : π₁ Γ_min ≠ 0 := (measure_ne_zero_iff_real_pos π₁).2
          (by rw [hπ₁_min_real]; exact mul_pos hπ_min_pos hC_pos)
        have hcond_eq : π₁[|Γ_min] = π[|Γ_min] := by
          have hc1 : IsProbabilityMeasure (π₁[|Γ_min]) := cond_isProbabilityMeasure hπ₁_min_nz
          have hc2 : IsProbabilityMeasure (π[|Γ_min]) := cond_isProbabilityMeasure hΓ_nz
          refine pmfVec_injective (funext fun θ ↦ ?_)
          simp only [pmfVec_apply, cond_apply_singleton_real]
          by_cases hθ : θ ∈ Γ_min
          · simp only [hθ, indicator_of_mem, hπ₁_on_min θ hθ, hπ₁_min_real]
            exact mul_div_mul_right (π.real {θ}) (π.real Γ_min) hC_pos.ne'
          · simp [hθ]
        have hstep : IsGammaStrengthening π₁
            (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]) Γ_min := by
          rw [isGammaStrengthening_iff_real]
          refine ⟨a Γ_min, ⟨ha Γ_min hΓ_mem, ha_lt.le⟩, fun θ ↦ ?_⟩
          rw [hcond_eq,
            finset_sum_smul_real_singleton π ℱ a (fun Γ hΓ ↦ (hℱ Γ hΓ).2) ha θ,
            finset_sum_smul_real_singleton π ℱ' b (fun Γ hΓ ↦ (hℱ' Γ hΓ).2) hb_nonneg θ,
            ← Finset.add_sum_erase ℱ (fun Γ ↦ a Γ * (π[|Γ]).real {θ}) hΓ_mem, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
          simp only [b]
          calc a Γ * (π[|Γ]).real {θ}
              = (1 - a Γ_min) * (a Γ / (1 - a Γ_min)) * (π[|Γ]).real {θ} := by
                rw [mul_div_cancel₀ _ h1m_pos.ne']
            _ = (1 - a Γ_min) * (a Γ / (1 - a Γ_min) * (π[|Γ]).real {θ}) := by ring
        exact IsMonotonicStrengthening.step hms₁ hΓ_up hπ₁_min_nz hstep

/-- If `pmfVec π'` belongs to the convex hull of upper-set conditioned probability vectors
`pmfVec (π[|Γ])` (`Γ` upper set with `π Γ ≠ 0`), then `π'` is a monotonic strengthening of `π`. -/
theorem mem_convexHull_upperSet_cond_isMonotonicStrengthening {Θ : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [LinearOrder Θ]
    {π π' : Measure Θ} [IsProbabilityMeasure π] [IsFiniteMeasure π']
    (hmem : pmfVec π' ∈ convexHull ℝ
      {v : Θ → ℝ | ∃ Γ : Set Θ, IsUpperSet Γ ∧ π Γ ≠ 0 ∧ v = pmfVec (π[|Γ])}) :
    IsMonotonicStrengthening π π' := by
  classical
  obtain ⟨ι, hι, w, z, hw_nonneg, hw_sum, hz_mem, hz_eq⟩ :=
    mem_convexHull_iff_exists_fintype.1 hmem
  let hfin_ι : Fintype ι := hι
  choose Γf hΓf_up hΓf_nz hz_def using hz_mem
  let ℱ : Finset (Set Θ) := insert univ (Finset.univ.image Γf)
  let a : Set Θ → ℝ := fun Γ ↦ ∑ i : ι, if Γf i = Γ then w i else 0
  have huniv : univ ∈ ℱ := Finset.mem_insert_self univ _
  have hℱ : ∀ Γ ∈ ℱ, IsUpperSet Γ ∧ π Γ ≠ 0 := fun Γ hΓ ↦ by
    rcases Finset.mem_insert.1 hΓ with rfl | hΓ_img
    · exact ⟨isUpperSet_univ, by rw [measure_univ]; exact one_ne_zero⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hΓ_img; exact ⟨hΓf_up i, hΓf_nz i⟩
  have ha_nonneg : ∀ Γ ∈ ℱ, 0 ≤ a Γ := fun Γ _ ↦
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hw_nonneg i; exact le_rfl]
  have ha_sum : ∑ Γ ∈ ℱ, a Γ = 1 := by
    simp only [a]; rw [Finset.sum_comm, ← hw_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem_i : Γf i ∈ ℱ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Γf (Finset.mem_univ i))
    rw [Finset.sum_ite_eq ℱ (Γf i)]; simp [hmem_i]
  have hms := convex_comb_upperSet_isMonotonicStrengthening π ℱ.card ℱ a rfl huniv hℱ
    ha_nonneg ha_sum
  have hsum_fin : IsFiniteMeasure (∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ]) :=
    finset_sum_smul_isFiniteMeasure π ℱ a fun Γ hΓ ↦ (hℱ Γ hΓ).2
  have heq : π' = ∑ Γ ∈ ℱ, ENNReal.ofReal (a Γ) • π[|Γ] := by
    refine pmfVec_injective ?_
    rw [← hz_eq]; ext θ
    rw [pmfVec_apply, finset_sum_smul_real_singleton π ℱ a (fun Γ hΓ ↦ (hℱ Γ hΓ).2) ha_nonneg θ,
      Finset.sum_apply]
    simp only [a, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem_i : Γf i ∈ ℱ :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem Γf (Finset.mem_univ i))
    rw [Finset.sum_eq_single (Γf i) (fun x _ hx ↦ by simp [hx.symm])
      (fun habs ↦ absurd hmem_i habs)]
    simp [Pi.smul_apply, smul_eq_mul, hz_def i, pmfVec_apply]
  exact heq ▸ hms

end Cycle1

/-! ### Second Equivalence Cycle: MLRP Composition, Monotone Pushforwards, and Monotonic Optimism -/

section Cycle2

/-- Composition with any MLRP Markov kernel preserves likelihood-ratio dominance on a finite
linearly ordered state space. -/
theorem LawLRDominated.comp_mlrp {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Preorder S]
    {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    {σ : Kernel Θ S} [IsMarkovKernel σ] (hlr : LawLRDominated π π') (hσ : HasMLRP σ) :
    LawLRDominated (σ ∘ₘ π) (σ ∘ₘ π') := by
  let hfinΘ := Fintype.ofFinite Θ
  rw [lawLRDominated_iff_mul_le_mul]
  intro s₁ s₂ hs
  rw [comp_apply_singleton_real, comp_apply_singleton_real,
    comp_apply_singleton_real, comp_apply_singleton_real]
  let p : Θ → ℝ := fun θ ↦ π.real {θ}
  let q : Θ → ℝ := fun θ ↦ π'.real {θ}
  let u : Θ → ℝ := fun θ ↦ (σ θ).real {s₁}
  let v : Θ → ℝ := fun θ ↦ (σ θ).real {s₂}
  have hid :
      2 * ((∑ θ : Θ, p θ * u θ) * (∑ θ' : Θ, q θ' * v θ') -
        (∑ θ : Θ, p θ * v θ) * (∑ θ' : Θ, q θ' * u θ')) =
      ∑ θ : Θ, ∑ θ' : Θ, (p θ * q θ' - p θ' * q θ) * (u θ * v θ' - v θ * u θ') := by
    have h1 : (∑ θ : Θ, ∑ θ' : Θ, (p θ * q θ' - p θ' * q θ) * (u θ * v θ' - v θ * u θ')) =
      (∑ θ : Θ, ∑ θ' : Θ, (p θ * u θ) * (q θ' * v θ')) -
      (∑ θ : Θ, ∑ θ' : Θ, (p θ * v θ) * (q θ' * u θ')) -
      (∑ θ : Θ, ∑ θ' : Θ, (p θ' * v θ') * (q θ * u θ)) +
      (∑ θ : Θ, ∑ θ' : Θ, (p θ' * u θ') * (q θ * v θ)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hms : ∀ f g : Θ → ℝ,
        (∑ θ : Θ, ∑ θ' : Θ, f θ * g θ') = (∑ θ : Θ, f θ) * (∑ θ' : Θ, g θ') := fun f g ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    have hms' : ∀ f g : Θ → ℝ,
        (∑ θ : Θ, ∑ θ' : Θ, f θ' * g θ) = (∑ θ : Θ, f θ) * (∑ θ' : Θ, g θ') := fun f g ↦ by
      rw [Finset.sum_comm]; exact hms f g
    rw [h1, hms, hms, hms', hms']; ring
  have hnn : 0 ≤ ∑ θ : Θ, ∑ θ' : Θ, (p θ * q θ' - p θ' * q θ) * (u θ * v θ' - v θ * u θ') := by
    refine Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun θ' _ ↦ ?_
    rcases le_total θ θ' with hθ | hθ
    · exact mul_nonneg (sub_nonneg.2 (hlr.mul_le_mul hθ))
        (sub_nonneg.2 ((hasMLRP_iff.1 hσ hθ).mul_le_mul hs))
    · rw [show (p θ * q θ' - p θ' * q θ) * (u θ * v θ' - v θ * u θ') =
          (p θ' * q θ - p θ * q θ') * (u θ' * v θ - v θ' * u θ) by ring]
      exact mul_nonneg (sub_nonneg.2 (hlr.mul_le_mul hθ))
        (sub_nonneg.2 ((hasMLRP_iff.1 hσ hθ).mul_le_mul hs))
  linarith

/-- Pushing forward finite discrete measures on a finite linearly ordered space along any monotone
function preserves likelihood-ratio dominance. -/
theorem LawLRDominated.map_monotone {S β : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [LinearOrder S]
    [MeasurableSpace β] [MeasurableSingletonClass β] [PartialOrder β]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LawLRDominated μ ν) {R : S → β} (hR : Monotone R) :
    LawLRDominated (μ.map R) (ν.map R) := by
  classical
  let hfinS := Fintype.ofFinite S
  have hmap_eval : ∀ (m : Measure S) [IsFiniteMeasure m] (r : β),
      (m.map R).real {r} = ∑ s : S, if R s = r then m.real {s} else 0 := fun m _ r ↦ by
    rw [measureReal_def, Measure.map_apply (measurable_of_finite R) (measurableSet_singleton r),
      ← measureReal_def, measureReal_eq_sum_singletons m]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : R s = r <;> simp [hs]
  rw [lawLRDominated_iff_mul_le_mul]
  intro r₁ r₂ hr
  rcases hr.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [hmap_eval μ r₂, hmap_eval ν r₁, hmap_eval μ r₁, hmap_eval ν r₂]
    have hprod : ∀ a b : S → ℝ,
        (∑ s₁ : S, if R s₁ = r₁ then a s₁ else 0) *
          (∑ s₂ : S, if R s₂ = r₂ then b s₂ else 0) =
        ∑ s₁ : S, ∑ s₂ : S, if R s₁ = r₁ ∧ R s₂ = r₂ then a s₁ * b s₂ else 0 := fun a b ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s₂ _ ↦ by
        by_cases h1 : R s₁ = r₁ <;> by_cases h2 : R s₂ = r₂ <;> simp [h1, h2]
    have hprod_swap :
        (∑ s₂ : S, if R s₂ = r₂ then μ.real {s₂} else 0) *
          (∑ s₁ : S, if R s₁ = r₁ then ν.real {s₁} else 0) =
        ∑ s₁ : S, ∑ s₂ : S,
          if R s₁ = r₁ ∧ R s₂ = r₂ then μ.real {s₂} * ν.real {s₁} else 0 := by
      rw [mul_comm, hprod]
      exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by
        by_cases hcond : R s₁ = r₁ ∧ R s₂ = r₂ <;> simp [hcond, mul_comm]
    rw [hprod_swap, hprod]
    refine Finset.sum_le_sum fun s₁ _ ↦ Finset.sum_le_sum fun s₂ _ ↦ ?_
    split_ifs with hcond
    · refine h.mul_le_mul (by_contra fun hgt ↦ ?_)
      have hle := hR (not_le.1 hgt).le
      rw [hcond.1, hcond.2] at hle; exact not_lt_of_ge hle hlt
    · exact le_rfl

/-- Under MLRP, Alice's posterior probability `posteriorProb π σ Γ` of any upper set `Γ ⊆ Θ` is
monotone on the set of positive-probability signals. -/
theorem posteriorProb_monotone_on_pos {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Preorder S]
    (π : Measure Θ) [IsFiniteMeasure π] (σ : Kernel Θ S) [IsMarkovKernel σ]
    (hσ : HasMLRP σ) {Γ : Set Θ} (hΓ : IsUpperSet Γ) :
    MonotoneOn (posteriorProb π σ Γ) {s : S | (σ ∘ₘ π) {s} ≠ 0} := by
  classical
  let hfinΘ := Fintype.ofFinite Θ
  intro s₁ hs₁ s₂ hs₂ hs
  rw [posteriorProb_eq_sum, posteriorProb_eq_sum,
    div_le_div_iff₀ ((measure_ne_zero_iff_real_pos (σ ∘ₘ π)).1 hs₁)
      ((measure_ne_zero_iff_real_pos (σ ∘ₘ π)).1 hs₂),
    comp_apply_singleton_real, comp_apply_singleton_real]
  let a : S → ℝ := fun s ↦ ∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ
  let b : S → ℝ := fun s ↦ ∑ θ : Θ, Γᶜ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ
  have hab : ∀ s : S, (∑ θ : Θ, π.real {θ} * (σ θ).real {s}) = a s + b s := fun s ↦ by
    simp only [a, b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ ↦ by by_cases hθ : θ ∈ Γ <;> simp [hθ]
  change a s₁ * (∑ θ : Θ, π.real {θ} * (σ θ).real {s₂}) ≤
    a s₂ * (∑ θ : Θ, π.real {θ} * (σ θ).real {s₁})
  rw [hab s₁, hab s₂]
  have hexp : ∀ s s' : S, a s * b s' =
      ∑ θ' : Θ, ∑ θ : Θ,
        if θ' ∈ Γ ∧ θ ∉ Γ then π.real {θ'} * π.real {θ} * ((σ θ').real {s} * (σ θ).real {s'})
        else 0 := fun s s' ↦ by
    simp only [a, b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    by_cases h1 : θ' ∈ Γ <;> by_cases h2 : θ ∈ Γ
    · simp [h1, h2]
    · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, indicator_of_mem, mem_compl_iff]
      ring
    · simp [h1, h2]
    · simp [h1, h2]
  have hdiff : a s₂ * (a s₁ + b s₁) - a s₁ * (a s₂ + b s₂) =
      ∑ θ' : Θ, ∑ θ : Θ,
        if θ' ∈ Γ ∧ θ ∉ Γ then
          π.real {θ'} * π.real {θ} *
            ((σ θ').real {s₂} * (σ θ).real {s₁} - (σ θ').real {s₁} * (σ θ).real {s₂})
        else 0 := by
    rw [show a s₂ * (a s₁ + b s₁) - a s₁ * (a s₂ + b s₂) = a s₂ * b s₁ - a s₁ * b s₂ by ring,
      hexp s₂ s₁, hexp s₁ s₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hnn : 0 ≤ a s₂ * (a s₁ + b s₁) - a s₁ * (a s₂ + b s₂) := by
    rw [hdiff]
    refine Finset.sum_nonneg fun θ' _ ↦ Finset.sum_nonneg fun θ _ ↦ ?_
    split_ifs with hmem
    · have hlt : θ < θ' := by_contra fun hge ↦ hmem.2 (hΓ (not_lt.1 hge) hmem.1)
      have hmlrp := (hasMLRP_iff.1 hσ hlt.le).mul_le_mul hs
      exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (by linarith)
    · exact le_rfl
  linarith

private lemma exists_monotone_extension_nonneg {S : Type*} [Finite S] [LinearOrder S]
    {P : Set S} {f : S → ℝ} (hf_nn : ∀ s ∈ P, 0 ≤ f s) (hf_mono : MonotoneOn f P) :
    ∃ R : S → ℝ, Monotone R ∧ ∀ s ∈ P, R s = f s := by
  classical
  let hfinS := Fintype.ofFinite S
  let P_fin : Finset S := Finset.univ.filter (· ∈ P)
  let T : S → Finset ℝ := fun s ↦ insert 0 ((P_fin.filter (· ≤ s)).image f)
  refine ⟨fun s ↦ (T s).max' (Finset.insert_nonempty _ _), fun s₁ s₂ hs ↦ ?_, fun s hs ↦ ?_⟩
  · refine Finset.max'_subset _ fun x hx ↦ ?_
    rcases Finset.mem_insert.1 hx with rfl | hx_img
    · exact Finset.mem_insert_self 0 _
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx_img
      rw [Finset.mem_filter] at ht
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨ht.1, ht.2.trans hs⟩))
  · refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' (T s) (f s) ?_)
    · rcases Finset.mem_insert.1 hy with rfl | hy_img
      · exact hf_nn s hs
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy_img
        rw [Finset.mem_filter, Finset.mem_filter] at ht; exact hf_mono ht.1.2 hs ht.2
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
        (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩, le_rfl⟩))

private lemma comp_singleton_eq_zero_of_absCont {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π ν : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure ν]
    (habs : ∀ θ : Θ, π.real {θ} = 0 → ν.real {θ} = 0)
    (σ : Kernel Θ S) [IsMarkovKernel σ] {s : S} (hs : (σ ∘ₘ π) {s} = 0) :
    (σ ∘ₘ ν) {s} = 0 := by
  let hfinΘ := Fintype.ofFinite Θ
  rw [measure_eq_zero_iff_real_eq_zero] at hs ⊢
  rw [comp_apply_singleton_real] at hs ⊢
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    fun θ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg).1 hs
  refine Finset.sum_eq_zero fun θ hθ ↦ ?_
  exact (mul_eq_zero.1 (hzero θ hθ)).elim (fun hπ0 ↦ by rw [habs θ hπ0, zero_mul])
    (fun hσ0 ↦ by rw [hσ0, mul_zero])

private lemma map_eq_posteriorLaw_of_signal_abs_cont {Θ S : Type*} [MeasurableSpace Θ]
    [Finite S] [MeasurableSpace S]
    {π : Measure Θ} {μ : Measure S} {σ : Kernel Θ S}
    (hsig : ∀ s : S, (σ ∘ₘ π) {s} = 0 → μ {s} = 0)
    (Γ : Set Θ) {R : S → ℝ}
    (hR : ∀ s : S, (σ ∘ₘ π) {s} ≠ 0 → R s = posteriorProb π σ Γ s) :
    μ.map R = posteriorLaw π σ Γ μ := by
  rw [posteriorLaw_def]
  refine Measure.map_congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {s : S | ¬ R s = posteriorProb π σ Γ s} =
      ⋃ s ∈ {s : S | R s ≠ posteriorProb π σ Γ s}, ({s} : Set S) := by ext s; simp
  rw [hset]
  exact (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun s hs ↦
    hsig s (by_contra fun hnz ↦ hs (hR s hnz))

private lemma map_eq_posteriorLaw_of_eq_on_pos {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π ν : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure ν]
    (habs : ∀ θ : Θ, π.real {θ} = 0 → ν.real {θ} = 0)
    (σ : Kernel Θ S) [IsMarkovKernel σ] (Γ : Set Θ) {R : S → ℝ}
    (hR : ∀ s : S, (σ ∘ₘ π) {s} ≠ 0 → R s = posteriorProb π σ Γ s) :
    (σ ∘ₘ ν).map R = posteriorLaw π σ Γ (σ ∘ₘ ν) :=
  map_eq_posteriorLaw_of_signal_abs_cont
    (fun _ hs ↦ comp_singleton_eq_zero_of_absCont habs σ hs) Γ hR

/-- Under MLRP and `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0`, if every monotone signal function
`R : S → ℝ` has `LawLRDominated ((σ ∘ₘ π).map R) ((σ ∘ₘ π').map R)`, then
`posteriorLaw π σ Γ (σ ∘ₘ π')` dominates `posteriorLaw π σ Γ (σ ∘ₘ π)` in the likelihood-ratio
order for every upper set `Γ ⊆ Θ`. -/
theorem mlrp_upperSet_posteriorLaw_lrDominated {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [LinearOrder S]
    {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    (habs : ∀ θ : Θ, π.real {θ} = 0 → π'.real {θ} = 0)
    (σ : Kernel Θ S) [IsMarkovKernel σ] (hσ : HasMLRP σ) {Γ : Set Θ} (hΓ : IsUpperSet Γ)
    (hR_dom : ∀ R : S → ℝ, Monotone R → LawLRDominated ((σ ∘ₘ π).map R) ((σ ∘ₘ π').map R)) :
    LawLRDominated (posteriorLaw π σ Γ (σ ∘ₘ π)) (posteriorLaw π σ Γ (σ ∘ₘ π')) := by
  obtain ⟨R, hR_mono, hR_eq⟩ := exists_monotone_extension_nonneg
    (fun s _ ↦ posteriorProb_nonneg π σ Γ s) (posteriorProb_monotone_on_pos π σ hσ hΓ)
  rw [← map_eq_posteriorLaw_of_eq_on_pos (fun _ h ↦ h) σ Γ hR_eq,
    ← map_eq_posteriorLaw_of_eq_on_pos habs σ Γ hR_eq]
  exact hR_dom R hR_mono

private noncomputable def fourSignalMeasure (k : Fin 4) : Measure (Fin 4) :=
  match k with
  | 0 => Measure.dirac 0
  | 1 => ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 1 + ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 2
  | 2 => ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac 1 + ENNReal.ofReal (2 / 3 : ℝ) • Measure.dirac 2
  | 3 => Measure.dirac 3

private lemma fourSignalMeasure_isProbability (k : Fin 4) :
    IsProbabilityMeasure (fourSignalMeasure k) := by
  fin_cases k
  · exact Measure.dirac.isProbabilityMeasure
  · refine ⟨?_⟩
    simp only [fourSignalMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · refine ⟨?_⟩
    simp only [fourSignalMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · exact Measure.dirac.isProbabilityMeasure

private lemma fourSignalMeasure_real_singleton (k s : Fin 4) :
    (fourSignalMeasure k).real {s} =
      match k, s with
      | 0, 0 => 1 | 1, 1 => 2 / 3 | 1, 2 => 1 / 3
      | 2, 1 => 1 / 3 | 2, 2 => 2 / 3 | 3, 3 => 1 | _, _ => 0 := by
  fin_cases k <;> fin_cases s <;>
    simp [fourSignalMeasure, measureReal_def, smul_eq_mul] <;> norm_num

private lemma fourSignalMeasure_lrDominated {k₁ k₂ : Fin 4} (hk : k₁ ≤ k₂) :
    LawLRDominated (fourSignalMeasure k₁) (fourSignalMeasure k₂) := by
  rw [lawLRDominated_iff_mul_le_mul]
  intro s₁ s₂ hs
  rw [fourSignalMeasure_real_singleton, fourSignalMeasure_real_singleton,
    fourSignalMeasure_real_singleton, fourSignalMeasure_real_singleton]
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp_all <;> norm_num

private noncomputable def fourSignalRegime {Θ : Type*} [LinearOrder Θ] (θ₁ θ₂ θ : Θ) : Fin 4 :=
  if θ < θ₁ then 0 else if θ < θ₂ then 1 else if θ = θ₂ then 2 else 3

private lemma fourSignalRegime_mono {Θ : Type*} [LinearOrder Θ] {θ₁ θ₂ : Θ} :
    Monotone (fourSignalRegime θ₁ θ₂) := by
  intro a b hab
  dsimp only [fourSignalRegime]
  by_cases ha1 : a < θ₁
  · simp [ha1]
  · by_cases hb1 : b < θ₁
    · exact absurd (hab.trans_lt hb1) ha1
    · simp only [ha1, hb1, ↓reduceIte]
      by_cases ha2 : a < θ₂
      · by_cases hb2 : b < θ₂
        · simp [ha2, hb2]
        · simp only [ha2, hb2, ↓reduceIte]; by_cases hbe : b = θ₂ <;> simp [hbe]
      · have hb2 : ¬ (b < θ₂) := fun h ↦ ha2 (hab.trans_lt h)
        simp only [ha2, hb2, ↓reduceIte]
        by_cases hae : a = θ₂
        · by_cases hbe : b = θ₂ <;> simp [hae, hbe]
        · simp [hae, show b ≠ θ₂ from by rintro rfl; exact hae (le_antisymm hab (not_lt.1 ha2))]

private lemma adjacent_pos_mul_le_mul {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    (hopt : IsMonotonicOptimistic π π') {θ₁ θ₂ : Θ} (h₁₂ : θ₁ < θ₂)
    (hp₁ : 0 < π.real {θ₁}) (hp₂ : 0 < π.real {θ₂})
    (hmid_π : ∀ θ : Θ, θ₁ < θ → θ < θ₂ → π.real {θ} = 0)
    (hmid_π' : ∀ θ : Θ, θ₁ < θ → θ < θ₂ → π'.real {θ} = 0) :
    π.real {θ₂} * π'.real {θ₁} ≤ π.real {θ₁} * π'.real {θ₂} := by
  classical
  let hfinΘ := Fintype.ofFinite Θ
  let σ_fun : Θ → Measure (Fin 4) := fun θ ↦ fourSignalMeasure (fourSignalRegime θ₁ θ₂ θ)
  let σ : Kernel Θ (Fin 4) := Kernel.mk σ_fun (measurable_of_finite σ_fun)
  have hσ_apply : ∀ θ : Θ, σ θ = fourSignalMeasure (fourSignalRegime θ₁ θ₂ θ) := fun _ ↦ rfl
  have hσ_markov : IsMarkovKernel σ := ⟨fun _ ↦ fourSignalMeasure_isProbability _⟩
  have hσ_mlrp : HasMLRP σ := hasMLRP_iff.2 fun _ _ hab ↦
    fourSignalMeasure_lrDominated (fourSignalRegime_mono hab)
  let Γ : Set Θ := Ici θ₂
  have hdom := isMonotonicOptimistic_iff.1 hopt σ hσ_markov hσ_mlrp Γ (IsUpperSet.Ici θ₂)
  have hreg_θ₁ : fourSignalRegime θ₁ θ₂ θ₁ = 1 := by simp [fourSignalRegime, h₁₂]
  have hreg_θ₂ : fourSignalRegime θ₁ θ₂ θ₂ = 2 := by simp [fourSignalRegime, not_lt.2 h₁₂.le]
  have hcomp_mid : ∀ (m : Measure Θ) [IsFiniteMeasure m] (s : Fin 4),
      (s = 1 ∨ s = 2) → (∀ θ : Θ, θ₁ < θ → θ < θ₂ → m.real {θ} = 0) →
      (σ ∘ₘ m).real {s} = m.real {θ₁} * (fourSignalMeasure 1).real {s} +
        m.real {θ₂} * (fourSignalMeasure 2).real {s} := fun m _ s hs hm ↦ by
    rw [comp_apply_singleton_real]
    have hterm : ∀ θ : Θ, m.real {θ} * (σ θ).real {s} =
        (if θ = θ₁ then m.real {θ₁} * (fourSignalMeasure 1).real {s} else 0) +
        (if θ = θ₂ then m.real {θ₂} * (fourSignalMeasure 2).real {s} else 0) := fun θ ↦ by
      rw [hσ_apply]
      rcases lt_trichotomy θ θ₁ with hlt₁ | rfl | hgt₁
      · have hreg : fourSignalRegime θ₁ θ₂ θ = 0 := by simp [fourSignalRegime, hlt₁]
        rw [hreg]; rcases hs with rfl | rfl <;>
          simp [fourSignalMeasure_real_singleton, hlt₁.ne, (hlt₁.trans h₁₂).ne]
      · simp [hreg_θ₁, h₁₂.ne]
      · rcases lt_trichotomy θ θ₂ with hlt₂ | rfl | hgt₂
        · simp [hm θ hgt₁ hlt₂, hgt₁.ne', hlt₂.ne]
        · simp [hreg_θ₂, h₁₂.ne']
        · have hreg : fourSignalRegime θ₁ θ₂ θ = 3 := by
            simp [fourSignalRegime, not_lt.2 (h₁₂.trans hgt₂).le, not_lt.2 hgt₂.le, hgt₂.ne']
          rw [hreg]; rcases hs with rfl | rfl <;>
            simp [fourSignalMeasure_real_singleton, (h₁₂.trans hgt₂).ne', hgt₂.ne']
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ θ₁,
      Finset.sum_ite_eq' Finset.univ θ₂]; simp
  have hnum_mid : ∀ s : Fin 4, (s = 1 ∨ s = 2) →
      (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ) =
        π.real {θ₂} * (fourSignalMeasure 2).real {s} := fun s hs ↦ by
    have hterm : ∀ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {s}) θ =
        if θ = θ₂ then π.real {θ₂} * (fourSignalMeasure 2).real {s} else 0 := fun θ ↦ by
      by_cases hθ : θ ∈ Γ
      · have hge : θ₂ ≤ θ := hθ
        rw [indicator_of_mem hθ, hσ_apply]
        rcases hge.eq_or_lt with rfl | hgt₂
        · simp [hreg_θ₂]
        · have hreg : fourSignalRegime θ₁ θ₂ θ = 3 := by
            simp [fourSignalRegime, not_lt.2 (h₁₂.le.trans hgt₂.le), not_lt.2 hgt₂.le, hgt₂.ne']
          rw [hreg]; rcases hs with rfl | rfl <;>
            simp [fourSignalMeasure_real_singleton, hgt₂.ne']
      · simp [hθ, show θ ≠ θ₂ from fun heq ↦ hθ (heq ▸ self_mem_Ici)]
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ θ₂]; simp
  have hQ0 : posteriorProb π σ Γ 0 = 0 := by
    rw [posteriorProb_eq_sum]
    have hnum : (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {0}) θ) = 0 := by
      refine Finset.sum_eq_zero fun θ _ ↦ ?_
      by_cases hθ : θ ∈ Γ
      · have hge : θ₂ ≤ θ := hθ
        rw [indicator_of_mem hθ, hσ_apply]
        rcases hge.eq_or_lt with rfl | hgt₂
        · simp [hreg_θ₂, fourSignalMeasure_real_singleton]
        · have hreg : fourSignalRegime θ₁ θ₂ θ = 3 := by
            simp [fourSignalRegime, not_lt.2 (h₁₂.le.trans hgt₂.le), not_lt.2 hgt₂.le, hgt₂.ne']
          simp [hreg, fourSignalMeasure_real_singleton]
      · simp [hθ]
    rw [hnum, zero_div]
  have hQ1 : posteriorProb π σ Γ 1 =
      ((1 / 3 : ℝ) * π.real {θ₂}) / ((2 / 3 : ℝ) * π.real {θ₁} + (1 / 3 : ℝ) * π.real {θ₂}) := by
    rw [posteriorProb_eq_sum, hnum_mid 1 (Or.inl rfl), hcomp_mid π 1 (Or.inl rfl) hmid_π]
    simp only [fourSignalMeasure_real_singleton]; ring
  have hQ2 : posteriorProb π σ Γ 2 =
      ((2 / 3 : ℝ) * π.real {θ₂}) / ((1 / 3 : ℝ) * π.real {θ₁} + (2 / 3 : ℝ) * π.real {θ₂}) := by
    rw [posteriorProb_eq_sum, hnum_mid 2 (Or.inr rfl), hcomp_mid π 2 (Or.inr rfl) hmid_π]
    simp only [fourSignalMeasure_real_singleton]; ring
  have hQ3 : posteriorProb π σ Γ 3 = 0 ∨ posteriorProb π σ Γ 3 = 1 := by
    rw [posteriorProb_eq_sum, comp_apply_singleton_real]
    have heq_num : (∑ θ : Θ, Γ.indicator (fun θ ↦ π.real {θ} * (σ θ).real {3}) θ) =
        ∑ θ : Θ, π.real {θ} * (σ θ).real {3} := by
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      by_cases hθ : θ ∈ Γ
      · simp [hθ]
      · rw [indicator_of_notMem hθ, hσ_apply]
        by_cases hlt₁ : θ < θ₁
        · simp [show fourSignalRegime θ₁ θ₂ θ = 0 by simp [fourSignalRegime, hlt₁],
            fourSignalMeasure_real_singleton]
        · simp [show fourSignalRegime θ₁ θ₂ θ = 1 by simp [fourSignalRegime, hlt₁, not_le.1 hθ],
            fourSignalMeasure_real_singleton]
    rw [heq_num]
    by_cases h0 : (∑ θ : Θ, π.real {θ} * (σ θ).real {3}) = 0
    · exact Or.inl (by rw [h0, zero_div])
    · exact Or.inr (div_self h0)
  let α₁ : ℝ := posteriorProb π σ Γ 1
  let α₂ : ℝ := posteriorProb π σ Γ 2
  have hden₁_pos : 0 < (2 / 3 : ℝ) * π.real {θ₁} + (1 / 3 : ℝ) * π.real {θ₂} := by linarith
  have hden₂_pos : 0 < (1 / 3 : ℝ) * π.real {θ₁} + (2 / 3 : ℝ) * π.real {θ₂} := by linarith
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; rw [hQ1]; exact div_pos (by linarith) hden₁_pos
  have hα₁_lt_α₂ : α₁ < α₂ := by
    dsimp only [α₁, α₂]; rw [hQ1, hQ2, div_lt_div_iff₀ hden₁_pos hden₂_pos]; nlinarith
  have hα₂_lt_one : α₂ < 1 := by dsimp only [α₂]; rw [hQ2, div_lt_one hden₂_pos]; linarith
  have hlaw_mid : ∀ (m : Measure Θ) [IsFiniteMeasure m] (k : Fin 4), (k = 1 ∨ k = 2) →
      (posteriorLaw π σ Γ (σ ∘ₘ m)).real {posteriorProb π σ Γ k} = (σ ∘ₘ m).real {k} :=
    fun m _ k hk ↦ by
      have hk_pos : 0 < posteriorProb π σ Γ k :=
        hk.elim (fun h ↦ h ▸ hα₁_pos) (fun h ↦ h ▸ (hα₁_pos.trans hα₁_lt_α₂))
      have hk_lt_one : posteriorProb π σ Γ k < 1 :=
        hk.elim (fun h ↦ h ▸ (hα₁_lt_α₂.trans hα₂_lt_one)) (fun h ↦ h ▸ hα₂_lt_one)
      rw [posteriorLaw_apply_singleton, Finset.sum_eq_single k]
      · simp
      · intro s _ hs
        rw [indicator_of_notMem]
        intro hmem
        have heq : posteriorProb π σ Γ s = posteriorProb π σ Γ k := hmem
        fin_cases s
        · change posteriorProb π σ Γ 0 = posteriorProb π σ Γ k at heq
          linarith [hQ0]
        · change (1 : Fin 4) ≠ k at hs
          change posteriorProb π σ Γ 1 = posteriorProb π σ Γ k at heq
          exact hk.elim (fun h ↦ hs h.symm) (fun h ↦ by subst h; exact hα₁_lt_α₂.ne heq)
        · change (2 : Fin 4) ≠ k at hs
          change posteriorProb π σ Γ 2 = posteriorProb π σ Γ k at heq
          exact hk.elim (fun h ↦ by subst h; exact hα₁_lt_α₂.ne' heq) (fun h ↦ hs h.symm)
        · change posteriorProb π σ Γ 3 = posteriorProb π σ Γ k at heq
          rcases hQ3 with h0 | h1 <;> linarith
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  have hineq := hdom.mul_le_mul hα₁_lt_α₂.le
  rw [show α₁ = posteriorProb π σ Γ 1 from rfl, show α₂ = posteriorProb π σ Γ 2 from rfl,
    hlaw_mid π 2 (Or.inr rfl), hlaw_mid π' 1 (Or.inl rfl),
    hlaw_mid π 1 (Or.inl rfl), hlaw_mid π' 2 (Or.inr rfl),
    hcomp_mid π 2 (Or.inr rfl) hmid_π, hcomp_mid π' 1 (Or.inl rfl) hmid_π',
    hcomp_mid π 1 (Or.inl rfl) hmid_π, hcomp_mid π' 2 (Or.inr rfl) hmid_π'] at hineq
  simp only [fourSignalMeasure_real_singleton] at hineq
  linarith

/-- Under `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0`, if Carroll is monotonic-optimistic relative to
`π` on a finite linearly ordered state space `Θ`, then `LawLRDominated π π'`. -/
theorem isMonotonicOptimistic_lawLRDominated {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    (habs : ∀ θ : Θ, π.real {θ} = 0 → π'.real {θ} = 0)
    (hopt : IsMonotonicOptimistic π π') : LawLRDominated π π' := by
  classical
  let hfinΘ := Fintype.ofFinite Θ
  have hpos_pair : ∀ (k : ℕ) (x y : Θ),
      (Finset.univ.filter fun θ ↦ x < θ ∧ θ < y ∧ 0 < π.real {θ}).card = k →
      x < y → 0 < π.real {x} → 0 < π.real {y} →
      π.real {y} * π'.real {x} ≤ π.real {x} * π'.real {y} := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x y hcard hxy hx hy
      let M : Finset Θ := Finset.univ.filter fun θ ↦ x < θ ∧ θ < y ∧ 0 < π.real {θ}
      rcases M.eq_empty_or_nonempty with hemp | ⟨z, hz⟩
      · have hmid_π : ∀ θ : Θ, x < θ → θ < y → π.real {θ} = 0 := fun θ h1 h2 ↦ by
          by_contra hnz
          exact Finset.notMem_empty θ (hemp ▸ Finset.mem_filter.2
            ⟨Finset.mem_univ θ, h1, h2, lt_of_le_of_ne measureReal_nonneg (Ne.symm hnz)⟩)
        exact adjacent_pos_mul_le_mul hopt hxy hx hy hmid_π
          (fun θ h1 h2 ↦ habs θ (hmid_π θ h1 h2))
      · obtain ⟨_, hxz, hzy, hz_pos⟩ := Finset.mem_filter.1 hz
        let M₁ : Finset Θ := Finset.univ.filter fun θ ↦ x < θ ∧ θ < z ∧ 0 < π.real {θ}
        let M₂ : Finset Θ := Finset.univ.filter fun θ ↦ z < θ ∧ θ < y ∧ 0 < π.real {θ}
        have hM₁_lt : M₁.card < k := hcard ▸ Finset.card_lt_card ⟨fun θ hθ ↦ by
          obtain ⟨hu, h1, h2, h3⟩ := Finset.mem_filter.1 hθ
          exact Finset.mem_filter.2 ⟨hu, h1, h2.trans hzy, h3⟩,
          fun hsub ↦ (Finset.mem_filter.1 (hsub hz)).2.2.1.false⟩
        have hM₂_lt : M₂.card < k := hcard ▸ Finset.card_lt_card ⟨fun θ hθ ↦ by
          obtain ⟨hu, h1, h2, h3⟩ := Finset.mem_filter.1 hθ
          exact Finset.mem_filter.2 ⟨hu, hxz.trans h1, h2, h3⟩,
          fun hsub ↦ (Finset.mem_filter.1 (hsub hz)).2.1.false⟩
        have hm1 := mul_le_mul_of_nonneg_right (ih M₁.card hM₁_lt x z rfl hxz hx hz_pos) hy.le
        have hm2 := mul_le_mul_of_nonneg_left (ih M₂.card hM₂_lt z y rfl hzy hz_pos hy) hx.le
        exact le_of_mul_le_mul_right (by nlinarith : (π.real {y} * π'.real {x}) * π.real {z} ≤
          (π.real {x} * π'.real {y}) * π.real {z}) hz_pos
  rw [lawLRDominated_iff_mul_le_mul]
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_cases hx0 : π.real {x} = 0
    · rw [habs x hx0, mul_zero, hx0, zero_mul]
    · by_cases hy0 : π.real {y} = 0
      · rw [hy0, zero_mul]; exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · exact hpos_pair _ x y rfl hlt (lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0))
          (lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0))

/-- Full-support specialization of `isMonotonicOptimistic_lawLRDominated` when `0 < π.real {θ}` for
every state `θ : Θ`. -/
theorem isMonotonicOptimistic_lawLRDominated_of_pos {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    {π π' : Measure Θ} [IsFiniteMeasure π] [IsFiniteMeasure π']
    (hpos : ∀ θ : Θ, 0 < π.real {θ}) (hopt : IsMonotonicOptimistic π π') :
    LawLRDominated π π' :=
  isMonotonicOptimistic_lawLRDominated (fun θ h0 ↦ absurd h0 (hpos θ).ne') hopt

end Cycle2

/-! ### Main Equivalence Theorems, Three-Agent Comparison, and Joint Witness -/

section MainTheorems

/-- Unconditional 3-way equivalence of prior likelihood-ratio dominance, MLRP signal-marginal
likelihood-ratio dominance, and monotone signal-pushforward likelihood-ratio dominance on a finite
linearly ordered state space, requiring no support condition on `π` or `π'`. -/
theorem prop4_cde_tfae {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    (π π' : Measure Θ) [IsFiniteMeasure π] [IsFiniteMeasure π'] :
    [LawLRDominated π π',
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ → LawLRDominated (σ ∘ₘ π) (σ ∘ₘ π'),
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
          ∀ R : S → ℝ, Monotone R → LawLRDominated ((σ ∘ₘ π).map R) ((σ ∘ₘ π').map R)].TFAE := by
  tfae_have 1 → 2 := fun h _ _ _ _ _ σ hmarkov hσ ↦ by
    have hmk : IsMarkovKernel σ := hmarkov; exact h.comp_mlrp hσ
  tfae_have 2 → 3 := fun h _ _ _ _ _ σ hmarkov hσ R hR ↦ (h σ hmarkov hσ).map_monotone hR
  tfae_have 3 → 1 := fun h ↦ by
    let hfinΘ := Fintype.ofFinite Θ
    let n : ℕ := Fintype.card Θ
    let e : Fin n ≃o Θ := Fintype.orderIsoFinOfCardEq Θ rfl
    let σ : Kernel Θ (Fin n) := Kernel.deterministic e.symm (measurable_of_finite _)
    have hσ_markov : IsMarkovKernel σ := Kernel.isMarkovKernel_deterministic _
    have hσ_mlrp : HasMLRP σ := by
      rw [hasMLRP_iff]
      intro θ₁ θ₂ hθ
      rw [lawLRDominated_iff_mul_le_mul]
      intro s₁ s₂ hs
      have hd : ∀ (θ : Θ) (s : Fin n), (σ θ).real {s} = if e.symm θ = s then 1 else 0 :=
        fun θ s ↦ by
          simp only [σ, Kernel.deterministic_apply, measureReal_def]
          by_cases heq : e.symm θ = s <;> simp [heq]
      rw [hd, hd, hd, hd]
      by_cases h1 : e.symm θ₁ = s₂ <;> by_cases h2 : e.symm θ₂ = s₁
      · have hs_eq : s₁ = s₂ := le_antisymm hs (by rw [← h2, ← h1]; exact e.symm.monotone hθ)
        subst hs_eq; simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, mul_zero]
        exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      · simp only [h1, ↓reduceIte, zero_mul]
        exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      · simp only [h1, ↓reduceIte, zero_mul]
        exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    let R : Fin n → ℝ := fun i ↦ (i.val : ℝ)
    have hR_mono : Monotone R := fun _ _ hij ↦ Nat.cast_le.2 hij
    have hdom := h σ hσ_markov hσ_mlrp R hR_mono
    have heval : ∀ (m : Measure Θ) [IsFiniteMeasure m] (θ : Θ),
        ((σ ∘ₘ m).map R).real {R (e.symm θ)} = m.real {θ} := fun m _ θ ↦ by
      rw [measureReal_def, Measure.map_apply (measurable_of_finite R) (measurableSet_singleton _),
        ← measureReal_def, measureReal_eq_sum_singletons (σ ∘ₘ m),
        Finset.sum_eq_single (e.symm θ)]
      · simp only [mem_preimage, mem_singleton_iff, indicator_of_mem, comp_apply_singleton_real]
        rw [Finset.sum_eq_single θ]
        · simp [σ, Kernel.deterministic_apply, measureReal_def]
        · intro θ' _ hne
          have hne' : e.symm θ' ≠ e.symm θ := fun heq ↦ hne (e.symm.injective heq)
          simp [σ, Kernel.deterministic_apply, measureReal_def, hne'.symm]
        · exact fun habs ↦ absurd (Finset.mem_univ _) habs
      · intro s _ hs
        simp [show R s ≠ R (e.symm θ) from fun heq ↦ hs (Fin.ext (Nat.cast_injective heq))]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    rw [lawLRDominated_iff_mul_le_mul]
    intro θ₁ θ₂ hθ
    have hineq := hdom.mul_le_mul (hR_mono (e.symm.monotone hθ))
    rwa [heval π θ₂, heval π' θ₁, heval π θ₁, heval π' θ₂] at hineq
  tfae_finish

/-- Six-way equivalence characterizing monotonic optimism and monotonic strengthening on a finite
linearly ordered state space `Θ` under `∀ θ, π.real {θ} = 0 → π'.real {θ} = 0`. -/
theorem prop4_monotonicOptimism_tfae {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    (π π' : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (habs : ∀ θ : Θ, π.real {θ} = 0 → π'.real {θ} = 0) :
    [IsMonotonicStrengthening π π',
      pmfVec π' ∈ convexHull ℝ
        {v : Θ → ℝ | ∃ Γ : Set Θ, IsUpperSet Γ ∧ π Γ ≠ 0 ∧ v = pmfVec (π[|Γ])},
      LawLRDominated π π',
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ → LawLRDominated (σ ∘ₘ π) (σ ∘ₘ π'),
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
          ∀ R : S → ℝ, Monotone R → LawLRDominated ((σ ∘ₘ π).map R) ((σ ∘ₘ π').map R),
      IsMonotonicOptimistic π π'].TFAE := by
  have hcde := prop4_cde_tfae π π'
  tfae_have 1 → 3 := isMonotonicStrengthening_lawLRDominated
  tfae_have 3 → 2 := lawLRDominated_mem_convexHull_upperSet_cond habs
  tfae_have 2 → 1 := mem_convexHull_upperSet_cond_isMonotonicStrengthening
  tfae_have 3 → 4 := (hcde.out 1 2).1
  tfae_have 4 → 5 := (hcde.out 2 3).1
  tfae_have 5 → 6 := fun h ↦ isMonotonicOptimistic_iff.2 fun σ hmarkov hσ Γ hΓ ↦ by
    have hmk : IsMarkovKernel σ := hmarkov
    exact mlrp_upperSet_posteriorLaw_lrDominated habs σ hσ hΓ (h σ hmarkov hσ)
  tfae_have 6 → 3 := isMonotonicOptimistic_lawLRDominated habs
  tfae_finish

/-- Six-way equivalence characterizing monotonic optimism and monotonic strengthening on a finite
linearly ordered state space `Θ` when `0 < π.real {θ}` for every `θ : Θ`. -/
theorem prop4_monotonicOptimism_tfae_of_pos {Θ : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    (π π' : Measure Θ) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hpos : ∀ θ : Θ, 0 < π.real {θ}) :
    [IsMonotonicStrengthening π π',
      pmfVec π' ∈ convexHull ℝ
        {v : Θ → ℝ | ∃ Γ : Set Θ, IsUpperSet Γ ∧ π Γ ≠ 0 ∧ v = pmfVec (π[|Γ])},
      LawLRDominated π π',
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ → LawLRDominated (σ ∘ₘ π) (σ ∘ₘ π'),
      ∀ {S : Type} [Finite S] [MeasurableSpace S] [LinearOrder S] [MeasurableSingletonClass S]
        (σ : Kernel Θ S), IsMarkovKernel σ → HasMLRP σ →
          ∀ R : S → ℝ, Monotone R → LawLRDominated ((σ ∘ₘ π).map R) ((σ ∘ₘ π').map R),
      IsMonotonicOptimistic π π'].TFAE :=
  prop4_monotonicOptimism_tfae π π' (fun θ h0 ↦ absurd h0 (hpos θ).ne')

/-- Three-agent comparison under signal-marginal absolute continuity: if Carroll's prior `π_C` is a
monotonic strengthening of Bob's prior `π_B` and every signal with zero marginal probability under
Alice's prior `π_A` also has zero marginal probability under Bob's prior `π_B`, then Carroll's law
`posteriorLaw π_A σ Γ (σ ∘ₘ π_C)` dominates Bob's law `posteriorLaw π_A σ Γ (σ ∘ₘ π_B)` in the
likelihood-ratio order for every upper set `Γ ⊆ Θ` on an MLRP signaling structure `(S, σ)`. -/
theorem bob_carroll_comparison_of_signal_abs_cont {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [LinearOrder S]
    (π_A π_B π_C : Measure Θ) [IsFiniteMeasure π_A] [IsProbabilityMeasure π_B]
    (hBC : IsMonotonicStrengthening π_B π_C)
    (σ : Kernel Θ S) [IsMarkovKernel σ] (hσ : HasMLRP σ)
    (hAB_sig : ∀ s : S, (σ ∘ₘ π_A) {s} = 0 → (σ ∘ₘ π_B) {s} = 0)
    {Γ : Set Θ} (hΓ : IsUpperSet Γ) :
    LawLRDominated (posteriorLaw π_A σ Γ (σ ∘ₘ π_B)) (posteriorLaw π_A σ Γ (σ ∘ₘ π_C)) := by
  have hπC_prob : IsProbabilityMeasure π_C := hBC.isProbabilityMeasure_right
  have hAC_sig : ∀ s : S, (σ ∘ₘ π_A) {s} = 0 → (σ ∘ₘ π_C) {s} = 0 := fun s hs ↦
    comp_singleton_eq_zero_of_absCont
      (fun _ h0 ↦ isMonotonicStrengthening_real_singleton_eq_zero hBC h0) σ (hAB_sig s hs)
  obtain ⟨R, hR_mono, hR_eq⟩ := exists_monotone_extension_nonneg
    (fun s _ ↦ posteriorProb_nonneg π_A σ Γ s) (posteriorProb_monotone_on_pos π_A σ hσ hΓ)
  rw [← map_eq_posteriorLaw_of_signal_abs_cont hAB_sig Γ hR_eq,
    ← map_eq_posteriorLaw_of_signal_abs_cont hAC_sig Γ hR_eq]
  exact ((isMonotonicStrengthening_lawLRDominated hBC).comp_mlrp hσ).map_monotone hR_mono

/-- Three-agent comparison: if Carroll's prior `π_C` is a monotonic strengthening of Bob's prior
`π_B` and `∀ θ, π_A.real {θ} = 0 → π_B.real {θ} = 0`, then Carroll's law of Alice's posterior
`posteriorLaw π_A σ Γ (σ ∘ₘ π_C)` dominates Bob's law `posteriorLaw π_A σ Γ (σ ∘ₘ π_B)` in the
likelihood-ratio order for every upper set `Γ ⊆ Θ` and every finite MLRP signaling structure
`(S, σ)`. -/
theorem bob_carroll_comparison {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [LinearOrder S]
    (π_A π_B π_C : Measure Θ) [IsFiniteMeasure π_A] [IsProbabilityMeasure π_B]
    (hAB : ∀ θ : Θ, π_A.real {θ} = 0 → π_B.real {θ} = 0)
    (hBC : IsMonotonicStrengthening π_B π_C)
    (σ : Kernel Θ S) [IsMarkovKernel σ] (hσ : HasMLRP σ) {Γ : Set Θ} (hΓ : IsUpperSet Γ) :
    LawLRDominated (posteriorLaw π_A σ Γ (σ ∘ₘ π_B)) (posteriorLaw π_A σ Γ (σ ∘ₘ π_C)) :=
  bob_carroll_comparison_of_signal_abs_cont π_A π_B π_C hBC σ hσ
    (fun _ hs ↦ comp_singleton_eq_zero_of_absCont hAB σ hs) hΓ

/-- Three-agent comparison for a full-support market prior `π_A` (`∀ θ, 0 < π_A.real {θ}`), making
no assumptions relating Bob's prior `π_B` or Carroll's prior `π_C` to `π_A`. -/
theorem bob_carroll_comparison_of_pos {Θ S : Type*} [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [LinearOrder Θ]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [LinearOrder S]
    (π_A π_B π_C : Measure Θ) [IsFiniteMeasure π_A] [IsProbabilityMeasure π_B]
    (hpos : ∀ θ : Θ, 0 < π_A.real {θ})
    (hBC : IsMonotonicStrengthening π_B π_C)
    (σ : Kernel Θ S) [IsMarkovKernel σ] (hσ : HasMLRP σ) {Γ : Set Θ} (hΓ : IsUpperSet Γ) :
    LawLRDominated (posteriorLaw π_A σ Γ (σ ∘ₘ π_B)) (posteriorLaw π_A σ Γ (σ ∘ₘ π_C)) :=
  bob_carroll_comparison π_A π_B π_C (fun θ h0 ↦ absurd h0 (hpos θ).ne') hBC σ hσ hΓ

private noncomputable def fin3Measure (w₀ w₁ w₂ : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal w₀ • Measure.dirac 0 + ENNReal.ofReal w₁ • Measure.dirac 1 +
    ENNReal.ofReal w₂ • Measure.dirac 2

private lemma fin3Measure_isProbability {w₀ w₁ w₂ : ℝ}
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    IsProbabilityMeasure (fin3Measure w₀ w₁ w₂) := by
  refine ⟨?_⟩
  simp only [fin3Measure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h₀ h₁, ← ENNReal.ofReal_add (add_nonneg h₀ h₁) h₂, hsum,
    ENNReal.ofReal_one]

private lemma fin3Measure_real_singleton {w₀ w₁ w₂ : ℝ}
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (θ : Fin 3) :
    (fin3Measure w₀ w₁ w₂).real {θ} = match θ with | 0 => w₀ | 1 => w₁ | 2 => w₂ := by
  fin_cases θ <;> simp [fin3Measure, measureReal_def, smul_eq_mul,
    ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂]

private noncomputable def witnessKernelFun (θ : Fin 3) : Measure (Fin 2) :=
  match θ with
  | 0 => ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac 1
  | 1 => ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1
  | 2 => ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac 0 + ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 1

private noncomputable def witnessKernel : Kernel (Fin 3) (Fin 2) :=
  Kernel.mk witnessKernelFun (measurable_of_finite witnessKernelFun)

private lemma witnessKernel_isMarkov : IsMarkovKernel witnessKernel := by
  refine ⟨fun θ ↦ ⟨?_⟩⟩
  fin_cases θ <;>
    simp only [witnessKernel, Kernel.coe_mk, witnessKernelFun, add_apply, smul_apply,
      smul_eq_mul, measure_univ, mul_one] <;>
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] <;> norm_num

private lemma witnessKernel_real_singleton (θ : Fin 3) (s : Fin 2) :
    (witnessKernel θ).real {s} =
      match θ, s with
      | 0, 0 => 3 / 4 | 0, 1 => 1 / 4 | 1, 0 => 1 / 2
      | 1, 1 => 1 / 2 | 2, 0 => 1 / 4 | 2, 1 => 3 / 4 := by
  fin_cases θ <;> fin_cases s <;>
    simp [witnessKernel, witnessKernelFun, measureReal_def, smul_eq_mul] <;> norm_num

private lemma witnessKernel_mlrp : HasMLRP witnessKernel := by
  rw [hasMLRP_iff]; intro θ₁ θ₂ hθ; rw [lawLRDominated_iff_mul_le_mul]; intro s₁ s₂ hs
  rw [witnessKernel_real_singleton, witnessKernel_real_singleton,
    witnessKernel_real_singleton, witnessKernel_real_singleton]
  fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> simp_all <;> norm_num

private lemma posteriorLaw_ne_of_fin2 {Θ : Type*} [MeasurableSpace Θ]
    (π : Measure Θ) (σ : Kernel Θ (Fin 2)) (Γ : Set Θ)
    {μ ν : Measure (Fin 2)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hQ : posteriorProb π σ Γ 0 ≠ posteriorProb π σ Γ 1) (hμν : μ.real {1} ≠ ν.real {1}) :
    posteriorLaw π σ Γ μ ≠ posteriorLaw π σ Γ ν := fun heq ↦ by
  have hv := congrArg (fun m : Measure ℝ ↦ m.real {posteriorProb π σ Γ 1}) heq
  rw [posteriorLaw_apply_singleton, posteriorLaw_apply_singleton,
    Fin.sum_univ_two, Fin.sum_univ_two,
    indicator_of_notMem (show (0 : Fin 2) ∉ {s | posteriorProb π σ Γ s = posteriorProb π σ Γ 1}
      from hQ),
    indicator_of_mem (rfl : posteriorProb π σ Γ 1 = posteriorProb π σ Γ 1),
    indicator_of_notMem (show (0 : Fin 2) ∉ {s | posteriorProb π σ Γ s = posteriorProb π σ Γ 1}
      from hQ),
    indicator_of_mem (rfl : posteriorProb π σ Γ 1 = posteriorProb π σ Γ 1),
    zero_add, zero_add] at hv
  exact hμν hv

/-- Joint concrete witness on `Θ = Fin 3` exhibiting three pairwise distinct full-support
probability measures `π_A, π_B, π_C`, a nontrivial two-step monotonic strengthening from `π_B` to
`π_C`, a noisy MLRP binary signaling kernel `σ`, and `Γ = Ici 1` with strict likelihood-ratio
dominance on both Bob's and Alice's posterior laws. -/
theorem witness_prop4_and_bob_carroll_fin3 :
    ∃ (π_A π_B π_C : Measure (Fin 3)) (σ : Kernel (Fin 3) (Fin 2)) (Γ : Set (Fin 3)),
      IsProbabilityMeasure π_A ∧ IsProbabilityMeasure π_B ∧ IsProbabilityMeasure π_C ∧
      (∀ θ : Fin 3, 0 < π_A.real {θ}) ∧ (∀ θ : Fin 3, 0 < π_B.real {θ}) ∧
      π_A ≠ π_B ∧ π_B ≠ π_C ∧ π_A ≠ π_C ∧
      IsMonotonicStrengthening π_B π_C ∧
      pmfVec π_C ∈ convexHull ℝ
        {v : Fin 3 → ℝ | ∃ Γ₀ : Set (Fin 3),
          IsUpperSet Γ₀ ∧ π_B Γ₀ ≠ 0 ∧ v = pmfVec (π_B[|Γ₀])} ∧
      LawStrictLRDominated π_B π_C ∧ IsMonotonicOptimistic π_B π_C ∧
      IsMarkovKernel σ ∧ HasMLRP σ ∧ IsUpperSet Γ ∧ Γ.Nonempty ∧ Γ ≠ univ ∧
      LawStrictLRDominated
        (posteriorLaw π_B σ Γ (σ ∘ₘ π_B)) (posteriorLaw π_B σ Γ (σ ∘ₘ π_C)) ∧
      LawStrictLRDominated
        (posteriorLaw π_A σ Γ (σ ∘ₘ π_B)) (posteriorLaw π_A σ Γ (σ ∘ₘ π_C)) := by
  let π_A : Measure (Fin 3) := fin3Measure (1 / 2) (1 / 4) (1 / 4)
  let π_B : Measure (Fin 3) := fin3Measure (1 / 3) (1 / 3) (1 / 3)
  let Γ₁ : Set (Fin 3) := Ici 1
  let π_mid : Measure (Fin 3) :=
    ENNReal.ofReal (1 / 2 : ℝ) • π_B[|Γ₁] + ENNReal.ofReal (1 - 1 / 2 : ℝ) • π_B
  let Γ₂ : Set (Fin 3) := Ici 2
  let π_C : Measure (Fin 3) :=
    ENNReal.ofReal (2 / 5 : ℝ) • π_mid[|Γ₂] + ENNReal.ofReal (1 - 2 / 5 : ℝ) • π_mid
  have hπA_prob : IsProbabilityMeasure π_A :=
    fin3Measure_isProbability (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπB_prob : IsProbabilityMeasure π_B :=
    fin3Measure_isProbability (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπA_val : ∀ θ : Fin 3,
      π_A.real {θ} = match θ with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4 :=
    fin3Measure_real_singleton (by norm_num) (by norm_num) (by norm_num)
  have hπB_val : ∀ θ : Fin 3, π_B.real {θ} = 1 / 3 := fun θ ↦ by
    fin_cases θ <;> rw [show π_B = _ from rfl,
      fin3Measure_real_singleton (by norm_num) (by norm_num) (by norm_num)]
  have hπA_pos : ∀ θ : Fin 3, 0 < π_A.real {θ} := fun θ ↦ by
    fin_cases θ <;> rw [hπA_val] <;> norm_num
  have hπB_pos : ∀ θ : Fin 3, 0 < π_B.real {θ} := fun θ ↦ by rw [hπB_val]; norm_num
  have hπB_Γ₁ : π_B.real Γ₁ = 2 / 3 := by
    rw [measureReal_eq_sum_singletons π_B Γ₁, Fin.sum_univ_three]; simp [Γ₁, hπB_val]; norm_num
  have hπB_Γ₁_nz : π_B Γ₁ ≠ 0 := (measure_ne_zero_iff_real_pos π_B).2 (by rw [hπB_Γ₁]; norm_num)
  have hms_mid : IsMonotonicStrengthening π_B π_mid :=
    IsMonotonicStrengthening.step (IsMonotonicStrengthening.refl π_B) (IsUpperSet.Ici 1)
      hπB_Γ₁_nz (isGammaStrengthening_iff.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hπmid_prob : IsProbabilityMeasure π_mid := hms_mid.isProbabilityMeasure_right
  have hπmid_val : ∀ θ : Fin 3,
      π_mid.real {θ} = match θ with | 0 => 1 / 6 | 1 => 5 / 12 | 2 => 5 / 12 := fun θ ↦ by
    rw [show π_mid = _ from rfl,
      smul_cond_add_real_singleton π_B Γ₁ ⟨by norm_num, by norm_num⟩ θ,
      cond_apply_singleton_real, hπB_Γ₁]
    fin_cases θ <;> simp [Γ₁, hπB_val] <;> norm_num
  have hπmid_Γ₂ : π_mid.real Γ₂ = 5 / 12 := by
    rw [measureReal_eq_sum_singletons π_mid Γ₂, Fin.sum_univ_three]; simp [Γ₂, hπmid_val]
  have hπmid_Γ₂_nz : π_mid Γ₂ ≠ 0 :=
    (measure_ne_zero_iff_real_pos π_mid).2 (by rw [hπmid_Γ₂]; norm_num)
  have hBC : IsMonotonicStrengthening π_B π_C :=
    IsMonotonicStrengthening.step hms_mid (IsUpperSet.Ici 2) hπmid_Γ₂_nz
      (isGammaStrengthening_iff.2 ⟨2 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hπC_prob : IsProbabilityMeasure π_C := hBC.isProbabilityMeasure_right
  have hπC_val : ∀ θ : Fin 3,
      π_C.real {θ} = match θ with | 0 => 1 / 10 | 1 => 1 / 4 | 2 => 13 / 20 := fun θ ↦ by
    rw [show π_C = _ from rfl,
      smul_cond_add_real_singleton π_mid Γ₂ ⟨by norm_num, by norm_num⟩ θ,
      cond_apply_singleton_real, hπmid_Γ₂]
    fin_cases θ <;> simp [Γ₂, hπmid_val] <;> norm_num
  have hne_AB : π_A ≠ π_B := fun h ↦ by
    have h0 := congrArg (fun m : Measure (Fin 3) ↦ m.real {0}) h
    simp only [hπA_val, hπB_val] at h0; norm_num at h0
  have hne_BC : π_B ≠ π_C := fun h ↦ by
    have h0 := congrArg (fun m : Measure (Fin 3) ↦ m.real {0}) h
    simp only [hπB_val, hπC_val] at h0; norm_num at h0
  have hne_AC : π_A ≠ π_C := fun h ↦ by
    have h0 := congrArg (fun m : Measure (Fin 3) ↦ m.real {0}) h
    simp only [hπA_val, hπC_val] at h0; norm_num at h0
  have htfae := prop4_monotonicOptimism_tfae_of_pos π_B π_C hπB_pos
  have hmk : IsMarkovKernel witnessKernel := witnessKernel_isMarkov
  have hmlrp : HasMLRP witnessKernel := witnessKernel_mlrp
  have hΓ₁_up : IsUpperSet Γ₁ := IsUpperSet.Ici 1
  have hdom_B := isMonotonicOptimistic_iff.1 ((htfae.out 1 6).1 hBC)
    witnessKernel hmk hmlrp Γ₁ hΓ₁_up
  have hdom_A := bob_carroll_comparison π_A π_B π_C
    (fun θ h0 ↦ absurd h0 (hπA_pos θ).ne') hBC witnessKernel hmlrp hΓ₁_up
  have hQB_ne : posteriorProb π_B witnessKernel Γ₁ 0 ≠ posteriorProb π_B witnessKernel Γ₁ 1 := by
    rw [posteriorProb_eq_sum, posteriorProb_eq_sum, comp_apply_singleton_real,
      comp_apply_singleton_real, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Γ₁, hπB_val, witnessKernel_real_singleton]; norm_num
  have hQA_ne : posteriorProb π_A witnessKernel Γ₁ 0 ≠ posteriorProb π_A witnessKernel Γ₁ 1 := by
    rw [posteriorProb_eq_sum, posteriorProb_eq_sum, comp_apply_singleton_real,
      comp_apply_singleton_real, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [Γ₁, hπA_val, witnessKernel_real_singleton]; norm_num
  have hsig_ne : (witnessKernel ∘ₘ π_B).real {1} ≠ (witnessKernel ∘ₘ π_C).real {1} := by
    rw [comp_apply_singleton_real, comp_apply_singleton_real,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [hπB_val, hπC_val, witnessKernel_real_singleton]; norm_num
  exact ⟨π_A, π_B, π_C, witnessKernel, Γ₁, hπA_prob, hπB_prob, hπC_prob, hπA_pos, hπB_pos,
    hne_AB, hne_BC, hne_AC, hBC, (htfae.out 1 2).1 hBC,
    lawStrictLRDominated_iff.2 ⟨(htfae.out 1 3).1 hBC, hne_BC⟩, (htfae.out 1 6).1 hBC,
    hmk, hmlrp, hΓ₁_up, ⟨1, self_mem_Ici⟩,
    fun h ↦ by have h0 : (0 : Fin 3) ∈ Γ₁ := h ▸ mem_univ 0; simp [Γ₁] at h0,
    lawStrictLRDominated_iff.2
      ⟨hdom_B, posteriorLaw_ne_of_fin2 π_B witnessKernel Γ₁ hQB_ne hsig_ne⟩,
    lawStrictLRDominated_iff.2
      ⟨hdom_A, posteriorLaw_ne_of_fin2 π_A witnessKernel Γ₁ hQA_ne hsig_ne⟩⟩

end MainTheorems

end Papers.arxiv_2209_11601
