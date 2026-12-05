module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.CentralMeasures
public import Papers.arxiv_2210_08543.MultidimIdeals

import PaperLib.Order.UpperLower.Covering

/-!
# Finite-Change Invariance and First-Hit Prefixes (`arXiv:2210.08543`)

Lean 4 formalization of the finite-overlap invariance of chain frequencies from Section 1.3
(`main.tex`, lines 124–129, before `\end{document}`) and the
First-Hit prefix decomposition `FirstHitCode I` of `IdealNumberingSeq I` for any
`I : MinOneIdealPoset (Fin d → ℕ)`, under standard Lean axioms.

## Main declarations
- **Finite-change invariance**: `chainPrefixCount_mono_set`,
  `chainPrefixCount_le_card_of_injective`, `chainPrefixCount_prependPrefix_ge`,
  `hasChainFreq_prependPrefix_iff`, `hasChainFreq_congr_symmDiff_finite`.
- **First-Hit prefix decomposition**: `IsFirstHitPrefix`, `isFirstHitPrefix_iff`, `FirstHitCode`,
  `firstHitIdeal`, `mem_firstHitIdeal`, `overlapLowerSet_le_firstHitIdeal`,
  `firstHitIdeal_le_ideal`, `card_firstHitIdeal`, `firstHitCode_len_eq_zero_iff`,
  `firstHitOffset`, `firstHitOffset_def`, `firstHitOffset_mono`, `instNonemptyFirstHitCode`,
  `existsUnique_firstHitCode_of_mem_idealNumberingSeq`, `firstHitCode_pairwiseDisjoint`,
  `iUnion_firstHitCode_prefixCyl`, `exists_two_rayChains_of_mem_overlapLowerSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Finite-change invariance of chain frequencies -/

section FiniteChangeFreq

/-- Chain prefix counts are monotone with respect to subset inclusion. -/
theorem chainPrefixCount_mono_set {P : Type*} (x : ℕ → P) (n : ℕ) {l₁ l₂ : Set P}
    (hsub : l₁ ⊆ l₂) : chainPrefixCount x n l₁ ≤ chainPrefixCount x n l₂ := by
  classical
  rw [chainPrefixCount_def, chainPrefixCount_def]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hsub (Finset.mem_filter.mp hk).2⟩

/-- Along an injective sequence `x : ℕ → P`, visits to a finite set `F` are bounded by
`F.toFinset.card`. -/
theorem chainPrefixCount_le_card_of_injective {P : Type*} {x : ℕ → P}
    (hx : Function.Injective x) (n : ℕ) {F : Set P} (hF : F.Finite) :
    chainPrefixCount x n F ≤ hF.toFinset.card := by
  classical
  rw [chainPrefixCount_def]
  exact Finset.card_le_card_of_injOn x
    (fun _ hk ↦ hF.mem_toFinset.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ hx h)

/-- Prefix-count splitting for `prependPrefix w t` at `n ≥ N`. -/
theorem chainPrefixCount_prependPrefix_ge {P : Type*} {N : ℕ} (w : Fin N → P) (t : ℕ → P)
    {n : ℕ} (hn : N ≤ n) (l : Set P) [DecidablePred (· ∈ l)] :
    chainPrefixCount (prependPrefix w t) n l =
      (Finset.univ.filter fun i : Fin N ↦ w i ∈ l).card + chainPrefixCount t (n - N) l := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    rw [Nat.add_zero, chainPrefixCount_def, show chainPrefixCount t 0 l = 0 from by
      simp [chainPrefixCount_def], Nat.add_zero]
    refine Finset.card_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [prependPrefix_of_lt w t (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)] using
          (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h) fun i hi ↦
      ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, by
        simpa [prependPrefix_of_lt w t i.isLt] using (Finset.mem_filter.mp hi).2⟩, Fin.eta _ _⟩
  | succ m ih =>
    have hsucc : ∀ (y : ℕ → P) (k : ℕ),
        chainPrefixCount y (k + 1) l = chainPrefixCount y k l + if y k ∈ l then 1 else 0 := by
      intro y k
      rw [chainPrefixCount_def, chainPrefixCount_def, Finset.range_add_one, Finset.filter_insert]
      by_cases hy : y k ∈ l
      · simp [hy]
      · simp [hy]
    rw [← Nat.add_assoc, hsucc, ih, hsucc t m, prependPrefix_add, Nat.add_assoc]

/-- Prepending a finite prefix preserves `HasChainFreq`. -/
theorem hasChainFreq_prependPrefix_iff {P : Type*} {N : ℕ} (w : Fin N → P) (t : ℕ → P)
    (l : Set P) (r : ℝ) :
    HasChainFreq (prependPrefix w t) l r ↔ HasChainFreq t l r := by
  classical
  let C : ℝ := ((Finset.univ.filter fun i : Fin N ↦ w i ∈ l).card : ℝ)
  have hfreq_shift : ∀ m : ℕ, 1 ≤ m →
      (chainPrefixCount (prependPrefix w t) (N + m) l : ℝ) / ((N + m : ℕ) : ℝ) =
        C / ((N + m : ℕ) : ℝ) +
          ((m : ℝ) / ((N + m : ℕ) : ℝ)) * ((chainPrefixCount t m l : ℝ) / (m : ℝ)) := by
    intro m hm
    rw [chainPrefixCount_prependPrefix_ge w t (Nat.le_add_right N m) l, Nat.add_sub_cancel_left]
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp only [C]
    push_cast; field_simp
  have hdiv_one : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((N + m : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : (fun m : ℕ ↦ 1 - (N : ℝ) / ((N + m : ℕ) : ℝ)) =ᶠ[atTop]
        fun m : ℕ ↦ (m : ℝ) / ((N + m : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hpos : (0 : ℝ) < (N : ℝ) + (m : ℝ) := by positivity
      push_cast; field_simp; ring
    have hinv : Tendsto (fun m : ℕ ↦ (N : ℝ) / ((N + m : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_add] using tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.sub hinv).congr' h1
  have hC_zero : Tendsto (fun m : ℕ ↦ C / ((N + m : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add] using tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  constructor
  · intro h
    rw [hasChainFreq_iff] at h ⊢
    have hcomp : Tendsto (fun m : ℕ ↦
        (chainPrefixCount (prependPrefix w t) (N + m) l : ℝ) / ((N + m : ℕ) : ℝ))
        atTop (𝓝 r) := by
      refine (h.comp (tendsto_add_atTop_nat N)).congr fun m ↦ ?_
      simp [Nat.add_comm]
    have hmul : Tendsto (fun m : ℕ ↦
        ((m : ℝ) / ((N + m : ℕ) : ℝ)) * ((chainPrefixCount t m l : ℝ) / (m : ℝ)))
        atTop (𝓝 r) := by
      have hsub := hcomp.sub hC_zero
      simp only [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [hfreq_shift m hm]; ring
    have hdiv := hmul.div hdiv_one one_ne_zero
    simp only [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hpos : (0 : ℝ) < (m : ℝ) / ((N + m : ℕ) : ℝ) := by positivity
    change ((m : ℝ) / ((N + m : ℕ) : ℝ)) * ((chainPrefixCount t m l : ℝ) / (m : ℝ)) /
      ((m : ℝ) / ((N + m : ℕ) : ℝ)) = _
    rw [mul_div_cancel_left₀ _ hpos.ne']
  · intro h
    rw [hasChainFreq_iff] at h ⊢
    have hsub := hC_zero.add (hdiv_one.mul h)
    simp only [zero_add, one_mul] at hsub
    have hshifted : Tendsto (fun m : ℕ ↦
        (chainPrefixCount (prependPrefix w t) (m + N) l : ℝ) / ((m + N : ℕ) : ℝ))
        atTop (𝓝 r) := by
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      simpa [Nat.add_comm] using (hfreq_shift m hm).symm
    rw [← tendsto_add_atTop_iff_nat N]; exact hshifted

/-- **Finite-change invariance (`main.tex`, line 126)**: along any injective sequence `x : ℕ → P`,
if `l₁ \ l₂` and `l₂ \ l₁` are both finite, then `HasChainFreq x l₁ r ↔ HasChainFreq x l₂ r`. -/
theorem hasChainFreq_congr_symmDiff_finite {P : Type*} {x : ℕ → P}
    (hx : Function.Injective x) {l₁ l₂ : Set P} (h12 : (l₁ \ l₂).Finite)
    (h21 : (l₂ \ l₁).Finite) (r : ℝ) :
    HasChainFreq x l₁ r ↔ HasChainFreq x l₂ r := by
  let C : ℝ := (h12.toFinset.card : ℝ) + (h21.toFinset.card : ℝ)
  have hdiff_bound : ∀ n : ℕ, 1 ≤ n →
      |(chainPrefixCount x n l₁ : ℝ) / n - (chainPrefixCount x n l₂ : ℝ) / n| ≤ C / n := by
    intro n hn
    have hsub : ∀ {A B : Set P} (hAB : (A \ B).Finite),
        chainPrefixCount x n A ≤ chainPrefixCount x n B + hAB.toFinset.card := by
      intro A B hAB
      classical
      have hunion : A ⊆ B ∪ (A \ B) := fun a ha ↦ by
        by_cases hb : a ∈ B
        · exact Or.inl hb
        · exact Or.inr ⟨ha, hb⟩
      have h1 := chainPrefixCount_mono_set x n hunion
      have h2 : chainPrefixCount x n (B ∪ (A \ B)) ≤
          chainPrefixCount x n B + chainPrefixCount x n (A \ B) := by
        simp only [chainPrefixCount_def, Set.mem_union]
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hk ⊢
        rcases hk.2 with hB | hD
        · exact Or.inl ⟨hk.1, hB⟩
        · exact Or.inr ⟨hk.1, hD⟩
      exact h1.trans (h2.trans
        (Nat.add_le_add_left (chainPrefixCount_le_card_of_injective hx n hAB) _))
    have h1 := hsub h12
    have h2 := hsub h21
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rw [abs_le]
    have h1' : (chainPrefixCount x n l₁ : ℝ) ≤
        (chainPrefixCount x n l₂ : ℝ) + (h12.toFinset.card : ℝ) := by exact_mod_cast h1
    have h2' : (chainPrefixCount x n l₂ : ℝ) ≤
        (chainPrefixCount x n l₁ : ℝ) + (h21.toFinset.card : ℝ) := by exact_mod_cast h2
    have hc1 : (0 : ℝ) ≤ (h12.toFinset.card : ℝ) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ (h21.toFinset.card : ℝ) := Nat.cast_nonneg _
    constructor <;> dsimp [C] <;> linarith
  have hzero : Tendsto (fun n : ℕ ↦
      (chainPrefixCount x n l₁ : ℝ) / n - (chainPrefixCount x n l₂ : ℝ) / n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ C / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [Real.norm_eq_abs] using hdiff_bound n hn
  constructor
  · intro h
    rw [hasChainFreq_iff] at h ⊢
    have hsub := h.sub hzero
    simp only [sub_zero] at hsub
    exact hsub.congr fun n ↦ by ring
  · intro h
    rw [hasChainFreq_iff] at h ⊢
    have hadd := h.add hzero
    simp only [add_zero] at hadd
    exact hadd.congr fun n ↦ by ring

end FiniteChangeFreq

/-! ### 2. First-Hit prefix decomposition of `IdealNumberingSeq I` -/

section FirstHitPrefixes

/-- A finite prefix `w : Fin N → Fin d → ℕ` is a *first-hit prefix* for `I` if it forms a valid
injective order-preserving initial segment of a numbering of `I` and hits the finite overlap ideal
`overlapLowerSet I` minimally at length `N`. -/
def IsFirstHitPrefix {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {N : ℕ}
    (w : Fin N → Fin d → ℕ) : Prop :=
  (∀ i : Fin N, w i ∈ I.1) ∧
  Function.Injective w ∧
  (∀ ⦃i₁ i₂ : Fin N⦄, w i₁ < w i₂ → i₁ < i₂) ∧
  (∀ (i : Fin N) (y : Fin d → ℕ), y < w i → ∃ j : Fin N, j < i ∧ w j = y) ∧
  (∀ z ∈ overlapLowerSet I, ∃ i : Fin N, w i = z) ∧
  (N = 0 ∨ ∃ hm : 0 < N, w ⟨N - 1, Nat.sub_lt hm zero_lt_one⟩ ∈ overlapLowerSet I)

/-- Unfolding characterization of `IsFirstHitPrefix`. -/
theorem isFirstHitPrefix_iff {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) {N : ℕ}
    (w : Fin N → Fin d → ℕ) :
    IsFirstHitPrefix I w ↔
      (∀ i : Fin N, w i ∈ I.1) ∧
      Function.Injective w ∧
      (∀ ⦃i₁ i₂ : Fin N⦄, w i₁ < w i₂ → i₁ < i₂) ∧
      (∀ (i : Fin N) (y : Fin d → ℕ), y < w i → ∃ j : Fin N, j < i ∧ w j = y) ∧
      (∀ z ∈ overlapLowerSet I, ∃ i : Fin N, w i = z) ∧
      (N = 0 ∨ ∃ hm : 0 < N, w ⟨N - 1, Nat.sub_lt hm zero_lt_one⟩ ∈ overlapLowerSet I) :=
  Iff.rfl

/-- Canonical subtype of all First-Hit prefix codes `(N, w)` for `I`. -/
abbrev FirstHitCode {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :=
  { p : Σ N : ℕ, (Fin N → Fin d → ℕ) // IsFirstHitPrefix I p.2 }

/-- The finite lower set `FinLowerSet (Fin d → ℕ)` enumerated by a First-Hit prefix `p`. -/
def firstHitIdeal {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    (p : FirstHitCode I) : FinLowerSet (Fin d → ℕ) where
  toLowerSet :=
    { carrier := Set.range p.1.2
      lower' := by
        rintro x y hyx ⟨i, rfl⟩
        rcases eq_or_lt_of_le hyx with rfl | hlt
        · exact ⟨i, rfl⟩
        · obtain ⟨j, _, hj⟩ := (isFirstHitPrefix_iff I p.1.2).mp p.2 |>.2.2.2.1 i y hlt
          exact ⟨j, hj⟩ }
  finite' := Set.finite_range p.1.2

/-- Membership characterization for `firstHitIdeal p`. -/
@[simp, grind =]
theorem mem_firstHitIdeal {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {p : FirstHitCode I} {x : Fin d → ℕ} :
    x ∈ firstHitIdeal p ↔ ∃ i : Fin p.1.1, p.1.2 i = x := Iff.rfl

/-- `firstHitIdeal p` contains `overlapLowerSet I`. -/
theorem overlapLowerSet_le_firstHitIdeal {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    (p : FirstHitCode I) : overlapLowerSet I ≤ firstHitIdeal p := fun z hz ↦
  (isFirstHitPrefix_iff I p.1.2).mp p.2 |>.2.2.2.2.1 z hz

/-- `firstHitIdeal p` is contained in `I.1`. -/
theorem firstHitIdeal_le_ideal {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    (p : FirstHitCode I) : (firstHitIdeal p).toLowerSet ≤ I.1 := by
  rintro x ⟨i, rfl⟩
  exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).1 i

/-- Cardinality of `firstHitIdeal p` equals its length `p.1.1`. -/
@[simp]
theorem card_firstHitIdeal {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    (p : FirstHitCode I) : (firstHitIdeal p).card = p.1.1 := by
  classical
  have hfin : (firstHitIdeal p).toFinset = Finset.univ.image p.1.2 := by
    ext x; simp [mem_firstHitIdeal]
  rw [FinLowerSet.card_def, hfin,
    Finset.card_image_of_injective _ ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1,
    Finset.card_univ, Fintype.card_fin]

/-- Length `0` occurs in `FirstHitCode I` iff `overlapLowerSet I = ⊥`. -/
theorem firstHitCode_len_eq_zero_iff {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    (p : FirstHitCode I) : p.1.1 = 0 ↔ overlapLowerSet I = ⊥ := by
  constructor
  · intro h0
    apply SetLike.coe_injective; ext z
    simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false, SetLike.mem_coe]
    intro hz
    obtain ⟨i, _⟩ := ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.1 z hz
    have hi := i.isLt; omega
  · intro hbot
    rcases ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.2.2.2 with h0 | ⟨_, hmem⟩
    · exact h0
    · exfalso; exact FinLowerSet.notMem_bot _ (hbot ▸ hmem)

/-- Ray offset function `k_p : (RayIndex I)ᵒᵈ → ℕ` associated with `firstHitIdeal p`. -/
def firstHitOffset {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (c : (RayIndex I)ᵒᵈ) : ℕ :=
  rayPrefixLen I (firstHitIdeal p) (OrderDual.ofDual c)

/-- Definitional unfolding of `firstHitOffset`. -/
theorem firstHitOffset_def {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    (c : (RayIndex I)ᵒᵈ) :
    firstHitOffset I p c = rayPrefixLen I (firstHitIdeal p) (OrderDual.ofDual c) := by rfl

/-- `firstHitOffset I p` is monotone along `(RayIndex I)ᵒᵈ`. -/
theorem firstHitOffset_mono {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I) :
    ∀ ⦃a b : (RayIndex I)ᵒᵈ⦄, b < a → firstHitOffset I p b ≤ firstHitOffset I p a := by
  intro a b hba
  exact rayPrefixLen_antitone I (firstHitIdeal p) hba.le

/-- `FirstHitCode I` is always nonempty (`Fin.elim0` if `O = ⊥`, or a linear extension of `O`). -/
instance instNonemptyFirstHitCode {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    Nonempty (FirstHitCode I) := by
  classical
  by_cases hbot : overlapLowerSet I = ⊥
  · refine ⟨⟨⟨0, Fin.elim0⟩, ?_⟩⟩
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun z hz ↦ ?_, Or.inl rfl⟩
    rw [hbot] at hz; exact False.elim (FinLowerSet.notMem_bot z hz)
  · have hne : ((overlapLowerSet I : Set (Fin d → ℕ))).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hbot; apply SetLike.coe_injective; ext z
      simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false]
      intro hz; change z ∈ (overlapLowerSet I : Set (Fin d → ℕ)) at hz
      rw [hemp] at hz; exact hz
    let OSet := (overlapLowerSet I).toFinset
    have hcard_pos : 0 < OSet.card := Finset.card_pos.mpr
      (let ⟨z, hz⟩ := hne; ⟨z, FinLowerSet.mem_toFinset.mpr hz⟩)
    obtain ⟨e, he⟩ := Order.exists_linearExtension ↥OSet
    let m := Fintype.card ↥OSet
    have hm_pos : 0 < m := by
      dsimp only [m, OSet]; rw [Fintype.card_coe]; exact hcard_pos
    let w : Fin m → Fin d → ℕ := fun i ↦ (e i).1
    have hw_inj : Function.Injective w := fun i₁ i₂ h ↦ e.injective (Subtype.ext h)
    have hw_mem : ∀ i : Fin m, w i ∈ I.1 := fun i ↦
      overlapLowerSet_le_ideal I (FinLowerSet.mem_toFinset.mp (e i).2)
    have hw_ord : ∀ ⦃i₁ i₂ : Fin m⦄, w i₁ < w i₂ → i₁ < i₂ := fun i₁ i₂ hlt ↦ by
      have h12 : e i₁ ≤ e i₂ := hlt.le
      have hsymm := he h12
      rw [e.symm_apply_apply, e.symm_apply_apply] at hsymm
      exact lt_of_le_of_ne hsymm fun heq ↦ hlt.ne (congrArg w heq)
    have hw_down : ∀ (i : Fin m) (y : Fin d → ℕ), y < w i → ∃ j : Fin m, j < i ∧ w j = y := by
      intro i y hy
      have hyO : y ∈ OSet := FinLowerSet.mem_toFinset.mpr
        ((overlapLowerSet I).mem_of_le hy.le (FinLowerSet.mem_toFinset.mp (e i).2))
      let j : Fin m := e.symm ⟨y, hyO⟩
      refine ⟨j, hw_ord ?_, ?_⟩
      · simpa [w, j] using hy
      · simp [w, j]
    refine ⟨⟨⟨m, w⟩, hw_mem, hw_inj, hw_ord, hw_down, fun z hz ↦ ?_, Or.inr ⟨hm_pos, ?_⟩⟩⟩
    · exact ⟨e.symm ⟨z, FinLowerSet.mem_toFinset.mpr hz⟩, by simp [w]⟩
    · exact FinLowerSet.mem_toFinset.mp (e ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩).2

/-- Every `x ∈ IdealNumberingSeq I` extends a unique First-Hit prefix `p : FirstHitCode I`. -/
theorem existsUnique_firstHitCode_of_mem_idealNumberingSeq {d : ℕ}
    (I : MinOneIdealPoset (Fin d → ℕ)) {x : ℕ → Fin d → ℕ} (hx : x ∈ IdealNumberingSeq I) :
    ∃! p : FirstHitCode I, x ∈ prefixCyl p.1.2 := by
  classical
  obtain ⟨ψ, rfl⟩ := (mem_idealNumberingSeq).mp hx
  by_cases hbot : overlapLowerSet I = ⊥
  · refine ⟨⟨⟨0, Fin.elim0⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun z hz ↦ ?_, Or.inl rfl⟩,
      mem_prefixCyl.mpr fun i ↦ Fin.elim0 i, ?_⟩
    · rw [hbot] at hz; exact False.elim (FinLowerSet.notMem_bot z hz)
    · rintro ⟨⟨N, w⟩, hw⟩ _
      have hN0 : N = 0 := (firstHitCode_len_eq_zero_iff ⟨⟨N, w⟩, hw⟩).mpr hbot
      subst hN0
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.elim0 i)))
  · have hne : ((overlapLowerSet I).toFinset).Nonempty := by
      by_contra! hemp
      apply hbot; apply SetLike.coe_injective; ext z
      simp only [FinLowerSet.coe_bot, Set.mem_empty_iff_false, iff_false, SetLike.mem_coe]
      rw [← FinLowerSet.mem_toFinset, hemp]; exact Finset.notMem_empty z
    let idxs : Finset ℕ := (overlapLowerSet I).toFinset.attach.image
      fun z ↦ ψ.toEquiv.symm ⟨z.1, overlapLowerSet_le_ideal I (FinLowerSet.mem_toFinset.mp z.2)⟩
    have hidxs_ne : idxs.Nonempty := hne.attach.image _
    let N₀ := idxs.max' hidxs_ne
    let N := N₀ + 1
    let w : Fin N → Fin d → ℕ := fun i ↦ ψ.val i
    have hw_cov : ∀ z ∈ overlapLowerSet I, ∃ i : Fin N, w i = z := fun z hz ↦ by
      let k := ψ.toEquiv.symm ⟨z, overlapLowerSet_le_ideal I hz⟩
      have hk_le : k ≤ N₀ := Finset.le_max' idxs k (Finset.mem_image.mpr
        ⟨⟨z, FinLowerSet.mem_toFinset.mpr hz⟩, Finset.mem_attach _ _, rfl⟩)
      exact ⟨⟨k, by omega⟩, by simp [w, IdealNumbering.val_def, k]⟩
    have hmax_mem : ψ.val N₀ ∈ overlapLowerSet I := by
      rcases Finset.mem_image.mp (Finset.max'_mem idxs hidxs_ne) with ⟨⟨z, hz⟩, _, hzk⟩
      dsimp only [N₀]
      have hval : ψ.val (idxs.max' hidxs_ne) = z := by rw [← hzk]; simp [IdealNumbering.val_def]
      exact hval ▸ FinLowerSet.mem_toFinset.mp hz
    have hw : IsFirstHitPrefix I w := by
      refine ⟨fun i ↦ ψ.val_mem i, fun _ _ h ↦ Fin.ext (ψ.val_injective h),
        fun i₁ i₂ hlt ↦ ?_, fun i y hlt ↦ ?_, hw_cov, Or.inr ⟨Nat.succ_pos N₀, hmax_mem⟩⟩
      · have h12 : ψ i₁.1 < ψ i₂.1 :=
          Subtype.coe_lt_coe.mp (by simpa only [w, IdealNumbering.val_def] using hlt)
        exact Fin.lt_def.mpr (by simpa only [IdealNumbering.symm_apply] using ψ.strictMono_symm h12)
      · have hyI : y ∈ I.1 := I.1.lower hlt.le (ψ.val_mem i)
        let k := ψ.toEquiv.symm ⟨y, hyI⟩
        have hlt_sub : (⟨y, hyI⟩ : I.1) < ψ i.1 :=
          Subtype.coe_lt_coe.mp (by simpa only [w, IdealNumbering.val_def] using hlt)
        have hki : k < i.1 := by simpa [k] using ψ.strictMono_symm hlt_sub
        exact ⟨⟨k, hki.trans i.isLt⟩, hki, by simp [w, k, IdealNumbering.val_def]⟩
    let p : FirstHitCode I := ⟨⟨N, w⟩, hw⟩
    refine ⟨p, mem_prefixCyl.mpr fun _ ↦ rfl, ?_⟩
    rintro ⟨⟨M, v⟩, hv⟩ hv_cyl
    have hv_val : ∀ j : Fin M, v j = ψ.val j := fun j ↦ (mem_prefixCyl.mp hv_cyl j).symm
    have hMN : M = N := by
      have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦
        hbot ((firstHitCode_len_eq_zero_iff ⟨⟨M, v⟩, hv⟩).mp h0)
      rcases ((isFirstHitPrefix_iff I v).mp hv).2.2.2.2.2 with h0 | ⟨hmM, hlast⟩
      · exact absurd h0 hM_pos.ne'
      · have hv_N₀ : ∃ j : Fin M, v j = ψ.val N₀ :=
          ((isFirstHitPrefix_iff I v).mp hv).2.2.2.2.1 _ hmax_mem
        rcases hv_N₀ with ⟨j, hj⟩
        have hj_eq : (j : ℕ) = N₀ := ψ.val_injective ((hv_val j).symm.trans hj)
        have hN_le_M : N ≤ M := Nat.succ_le_of_lt (hj_eq ▸ j.isLt)
        obtain ⟨i, hi⟩ := hw_cov (v ⟨M - 1, Nat.sub_lt hmM zero_lt_one⟩) hlast
        have hi_eq : (i : ℕ) = M - 1 :=
          ψ.val_injective (hi.trans (hv_val ⟨M - 1, Nat.sub_lt hmM zero_lt_one⟩))
        have hM_le_N : M ≤ N := by
          have hi_lt : (i : ℕ) < N := i.isLt
          omega
        exact le_antisymm hM_le_N hN_le_M
    subst hMN
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i ↦ hv_val i)))

/-- Pairwise disjointness of first-hit cylinders inside `IdealNumberingSeq I`. -/
theorem firstHitCode_pairwiseDisjoint {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (Set.univ : Set (FirstHitCode I)).PairwiseDisjoint
      (fun p ↦ prefixCyl p.1.2 ∩ IdealNumberingSeq I) := by
  intro p₁ _ p₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  have hu := existsUnique_firstHitCode_of_mem_idealNumberingSeq I hx₁.2
  exact (hu.unique hx₁.1 hx₂.1)

/-- Partition of `IdealNumberingSeq I` by first-hit cylinders. -/
theorem iUnion_firstHitCode_prefixCyl {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) :
    (⋃ p : FirstHitCode I, prefixCyl p.1.2 ∩ IdealNumberingSeq I) = IdealNumberingSeq I := by
  ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦
    let ⟨p, hp, _⟩ := existsUnique_firstHitCode_of_mem_idealNumberingSeq I hx
    ⟨p, hp, hx⟩⟩

/-- Any element of `overlapLowerSet I` belongs to two ray chains in distinct irreducible
components of `I`. -/
theorem exists_two_rayChains_of_mem_overlapLowerSet {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    {z : Fin d → ℕ} (hz : z ∈ overlapLowerSet I) :
    ∃ c₁ c₂ : RayIndex I, c₁.1 ≠ c₂.1 ∧ z ∈ rayChain I c₁ ∧ z ∈ rayChain I c₂ := by
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, hz₁, hz₂⟩ := (mem_overlapLowerSet I z).mp hz
  rw [mem_irredOneDimIdeal] at hz₁ hz₂
  refine ⟨⟨⟨i₁, hi₁⟩, ⟨dropCoord i₁ z, hz₁⟩⟩, ⟨⟨i₂, hi₂⟩, ⟨dropCoord i₂ z, hz₂⟩⟩,
    fun h ↦ hne (congrArg Subtype.val h),
    mem_rayChain.mpr ⟨z i₁, (insertCoord_dropCoord i₁ z).symm⟩,
    mem_rayChain.mpr ⟨z i₂, (insertCoord_dropCoord i₂ z).symm⟩⟩

end FirstHitPrefixes

end Papers.arxiv_2210_08543
