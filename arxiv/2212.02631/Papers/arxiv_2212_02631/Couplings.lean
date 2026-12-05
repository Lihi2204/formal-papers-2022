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

public import Papers.arxiv_2212_02631.Models

import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Population Dominance Couplings (`FMM` / `MMM`) and Non-Mutated Offspring Envelopes

Formalizes list-product measurability, the population dominance relation `PopDom`, general Markov
coupling lifting and monotonicity transfer lemmas, the explicit Poisson-splitting coupling kernels
(`mmmCoupledKernel`, `fmmCoupledKernel`, `fmmMmmCoupledKernel`) yielding `FMM ≤ MMM` and
initial-fitness monotonicity couplings, the general step-lintegral Galton–Watson upper envelope
(`inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le`), and the non-mutated offspring envelope
(`nonMutStepKernel`, `thNonmut`) from `arXiv:2212.02631` under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_02631

open TauCeti.Probability (markovChainLaw markovChainLaw_map_eval_zero)

/-! ### 1. List-Product Measurability and Population Dominance (`PopDom`) -/

section ListProdAndPopDom

private lemma list_ofFn_injective {α : Type*} {n : ℕ} :
    Function.Injective (List.ofFn : (Fin n → α) → List α) := fun _ _ h ↦ funext fun i ↦ by
  simpa [List.getElem_ofFn] using congrArg (fun l : List α ↦ l[i.1]?) h

private lemma ofFn_apply_eq {α β : Type*} (F : ∀ m, (Fin m → α) → β) {n : ℕ} (g : Fin n → α) :
    F (List.ofFn g).length (fun i ↦ (List.ofFn g)[i]) = F n g := by
  have h {m : ℕ} (hm : m = n) (f : Fin m → α) (hf : ∀ i, f i = g (Fin.cast hm i)) :
      F m f = F n g := by subst hm; exact congrArg (F _) (funext hf)
  exact h List.length_ofFn _ fun i ↦ by simp; rfl

/-- `List.ofFn : (Fin n → α) → List α` is a measurable embedding for any measurable space `α`. -/
theorem measurableEmbedding_listOfFn {α : Type*} [MeasurableSpace α] (n : ℕ) :
    MeasurableEmbedding (List.ofFn : (Fin n → α) → List α) where
  injective := list_ofFn_injective
  measurable := TauCeti.measurable_list_ofFn
  measurableSet_image' s hs := by
    classical
    let ind : List α → Bool := fun l ↦ if l ∈ List.ofFn '' s then true else false
    have hind : Measurable ind := TauCeti.measurable_from_list_iff.mpr fun m ↦ by
      by_cases hmn : m = n
      · subst hmn
        exact (funext fun g ↦ by dsimp [ind]; rw [list_ofFn_injective.mem_set_image] :
            (fun g : Fin m → α ↦ ind (List.ofFn g)) = fun g ↦ if g ∈ s then true else false) ▸
          Measurable.ite hs measurable_const measurable_const
      · exact (funext fun g ↦ ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨_, _, heq⟩ ↦ hmn (by
            simpa using (congrArg List.length heq).symm) :
            (fun g : Fin m → α ↦ ind (List.ofFn g)) = fun _ ↦ false) ▸ measurable_const
    exact (by ext; simp [ind] : List.ofFn '' s = ind ⁻¹' {true}) ▸
      hind (measurableSet_singleton _)

/-- A map out of `List α × List β` is measurable iff its restriction to each `(Fin n₁ → α) ×
(Fin n₂ → β)` stratum is measurable. -/
theorem measurable_from_list_prod_iff {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : List α × List β → γ} :
    Measurable f ↔ ∀ n₁ n₂ : ℕ, Measurable fun p : (Fin n₁ → α) × (Fin n₂ → β) ↦
      f (List.ofFn p.1, List.ofFn p.2) := by
  refine ⟨fun hf _ _ ↦ hf.comp (TauCeti.measurable_list_ofFn.prodMap
    TauCeti.measurable_list_ofFn), fun h S hS ↦ ?_⟩
  have hpre : f ⁻¹' S = ⋃ n₁, ⋃ n₂,
      Prod.map (List.ofFn : (Fin n₁ → α) → List α) (List.ofFn : (Fin n₂ → β) → List β) ''
        ((fun p ↦ f (List.ofFn p.1, List.ofFn p.2)) ⁻¹' S) := by
    ext ⟨l₁, l₂⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists]
    exact ⟨fun hl ↦ ⟨l₁.length, l₂.length, fun i ↦ l₁[i], fun j ↦ l₂[j],
      by simpa [List.ofFn_getElem] using hl, by simp [Prod.map, List.ofFn_getElem]⟩,
      fun ⟨_, _, _, _, hp, he⟩ ↦ by obtain ⟨h1, h2⟩ := Prod.mk.inj he; rwa [← h1, ← h2]⟩
  exact hpre ▸ MeasurableSet.iUnion fun n₁ ↦ MeasurableSet.iUnion fun n₂ ↦
    ((measurableEmbedding_listOfFn (α := α) n₁).prodMap
      (measurableEmbedding_listOfFn (α := β) n₂)).measurableSet_image.mpr ((h n₁ n₂) hS)

/-- Individual-wise fitness dominance between two population states: `s₁` embeds injectively into
`s₂` with `max s₁[i].1 0 ≤ max s₂[emb i].1 0`. -/
def PopDom (s₁ s₂ : PopState) : Prop :=
  ∃ emb : Fin s₁.length ↪ Fin s₂.length, ∀ i : Fin s₁.length, max s₁[i].1 0 ≤ max s₂[emb i].1 0

/-- Definitional unfolding of `PopDom`. -/
theorem popDom_def : PopDom = fun s₁ s₂ ↦ ∃ emb : Fin s₁.length ↪ Fin s₂.length,
    ∀ i : Fin s₁.length, max s₁[i].1 0 ≤ max s₂[emb i].1 0 := by rfl

/-- Pointwise evaluation of `PopDom`. -/
@[simp, grind =] theorem popDom_apply (s₁ s₂ : PopState) : PopDom s₁ s₂ ↔
    ∃ emb : Fin s₁.length ↪ Fin s₂.length,
      ∀ i : Fin s₁.length, max s₁[i].1 0 ≤ max s₂[emb i].1 0 := by rfl

/-- `PopDom` is reflexive. -/
theorem popDom_refl (s : PopState) : PopDom s s := ⟨Function.Embedding.refl _, fun _ ↦ le_rfl⟩

/-- `PopDom` is transitive. -/
theorem popDom_trans {s₁ s₂ s₃ : PopState} : PopDom s₁ s₂ → PopDom s₂ s₃ → PopDom s₁ s₃ :=
  fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁.trans e₂, fun i ↦ (h₁ i).trans (h₂ (e₁ i))⟩

private lemma le_foldr_max_base (f0 : ℝ) (fs : List ℝ) : f0 ≤ fs.foldr max f0 := by
  induction fs with | nil => simp | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma le_foldr_max_of_mem {l : List ℝ} {a b : ℝ} (hb : b ∈ l) : b ≤ l.foldr max a := by
  induction l with | nil => cases hb | cons _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | h
    exacts [le_max_left _ _, (ih h).trans (le_max_right _ _)]

private lemma exists_mem_eq_foldr_max {α : Type*} (f : α → ℝ) (a₀ : α) (as : List α) :
    ∃ a ∈ a₀ :: as, (as.map f).foldr max (f a₀) = f a := by
  induction as with
  | nil => exact ⟨a₀, List.mem_cons_self, rfl⟩
  | cons a₁ as ih =>
    obtain ⟨a, ha, heq⟩ := ih; simp only [List.map_cons, List.foldr_cons, heq]
    rcases le_total (f a₁) (f a) with h | h
    exacts [⟨a, (List.mem_cons.mp ha).elim (· ▸ List.mem_cons_self)
        (fun h' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')), max_eq_right h⟩,
      ⟨a₁, List.mem_cons_of_mem _ List.mem_cons_self, max_eq_left h⟩]

private lemma exists_mem_foldr_max_zero_of_pos_le {l : List ℝ} {x : ℝ}
    (hx : 0 < x) (hle : x ≤ l.foldr max 0) : ∃ a ∈ l, x ≤ a := by
  induction l with
  | nil => simp at hle; linarith
  | cons a l ih =>
    rcases (by simpa only [List.foldr_cons, le_max_iff] using hle) with h | h
    exacts [⟨a, List.mem_cons_self, h⟩,
      let ⟨b, hb, hxb⟩ := ih h; ⟨b, List.mem_cons_of_mem _ hb, hxb⟩]

private lemma list_filter_eq_map_finRange {α : Type*} (s : List α) (p : α → Bool) :
    s.filter p = ((List.finRange s.length).filter (fun j ↦ p s[j])).map (fun j ↦ s[j]) := by
  conv_lhs => arg 2; rw [← List.ofFn_getElem (xs := s), List.ofFn_eq_map]
  rw [List.filter_map]; rfl

private lemma list_getElem_filter_finRange_eq {α : Type*} (s : List α) (p : α → Bool)
    (idx : List (Fin s.length)) (hidx : idx = (List.finRange s.length).filter (fun j ↦ p s[j]))
    (k : Fin idx.length) : (s.filter p)[k.1]'(by
      rw [list_filter_eq_map_finRange, List.length_map, ← hidx]; exact k.2) = s[idx[k.1]] := by
  have hm := list_filter_eq_map_finRange s p; rw [← hidx] at hm; simp [hm]

private lemma popDom_of_idx {s₁ s₂ : PopState} (idx : List (Fin s₂.length))
    (hnodup : idx.Nodup) (hlen : s₁.length = idx.length)
    (hle : ∀ (k : ℕ) (hk₁ : k < s₁.length) (hk₂ : k < idx.length),
      max s₁[k].1 0 ≤ max s₂[idx[k].1].1 0) : PopDom s₁ s₂ :=
  ⟨⟨fun k ↦ idx[k.1]'(Nat.lt_of_lt_of_eq k.2 hlen),
    fun _ _ h ↦ Fin.ext (hnodup.getElem_inj_iff.mp h)⟩,
   fun k ↦ by simp only [Fin.getElem_fin]; exact hle k.1 k.2 (Nat.lt_of_lt_of_eq k.2 hlen)⟩

/-- Reducing a population via `fmmReduce` yields a state dominated by the original state. -/
theorem popDom_fmmReduce (s : PopState) : PopDom (fmmReduce s) s := by
  let nmIdx := (List.finRange s.length).filter (fun j ↦ !s[j].2)
  let mIdx := (List.finRange s.length).filter (fun j ↦ s[j].2)
  have hm_map : (s.filter (·.2)).map Prod.fst = mIdx.map (fun j ↦ s[j].1) := by
    rw [list_filter_eq_map_finRange s (·.2), List.map_map]; rfl
  have hnm_len : (s.filter (!·.2)).length = nmIdx.length := by
    rw [list_filter_eq_map_finRange s (!·.2), List.length_map]
  cases hm_eq : mIdx with
  | nil =>
    rw [show fmmReduce s = s.filter (!·.2) by simp [fmmReduce_apply, hm_map, hm_eq]]
    exact popDom_of_idx nmIdx ((List.nodup_finRange _).filter _) hnm_len fun k _ hk₂ ↦ by
      simp [list_getElem_filter_finRange_eq s (!·.2) nmIdx rfl ⟨k, hk₂⟩]
  | cons j₀ js =>
    obtain ⟨jM, hjM_mem, hjM_eq⟩ := exists_mem_eq_foldr_max (fun j ↦ s[j].1) j₀ js
    have hidx_nodup : (nmIdx ++ [jM]).Nodup := List.nodup_append.mpr
      ⟨(List.nodup_finRange _).filter _, List.nodup_singleton _, fun x ha y hb hxy ↦ by
        have := (List.mem_filter.mp (hm_eq.symm ▸ hjM_mem : jM ∈ mIdx)).2
        have := (List.mem_filter.mp ha).2; simp_all⟩
    rw [show fmmReduce s = s.filter (!·.2) ++ [(s[jM].1, true)] by
      rw [fmmReduce_apply, hm_map, hm_eq]; simp only [List.map_cons]; rw [hjM_eq]]
    refine popDom_of_idx (nmIdx ++ [jM]) hidx_nodup (by simp [hnm_len]) fun k _ hk₂ ↦ ?_
    by_cases hk : k < nmIdx.length
    · simp [List.getElem_append_left (hnm_len.symm ▸ hk), List.getElem_append_left hk,
        list_getElem_filter_finRange_eq s (!·.2) nmIdx rfl ⟨k, hk⟩]
    · obtain rfl : k = nmIdx.length := by simp at hk₂; omega
      simp [List.getElem_append_right hnm_len.le, hnm_len]

/-- Singleton dominance from clamped fitness comparison. -/
theorem popDom_singleton_le_of_max_le {x y : ℝ} (hxy : max x 0 ≤ max y 0) :
    PopDom [(x, false)] [(y, false)] :=
  ⟨Function.Embedding.refl _, fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hxy⟩

/-- Singleton dominance from direct fitness comparison `x ≤ y`. -/
theorem popDom_singleton_le {x y : ℝ} (hxy : x ≤ y) : PopDom [(x, false)] [(y, false)] :=
  popDom_singleton_le_of_max_le (max_le_max_right 0 hxy)

/-- A single individual with nonnegative fitness `f` is dominated by any population containing an
individual of fitness at least `f`. -/
theorem popDom_singleton_of_mem {f : ℝ} (hf : 0 ≤ f) {s : PopState} {u : ℝ × Bool}
    (hu : u ∈ s) (hfu : f ≤ u.1) : PopDom [(f, false)] s := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  exact ⟨⟨fun _ ↦ ⟨j, hj⟩,
      fun i₁ i₂ _ ↦ by rw [Fin.fin_one_eq_zero i₁, Fin.fin_one_eq_zero i₂]⟩, fun i ↦ by
    rw [Fin.fin_one_eq_zero i]; simpa [max_eq_left hf] using hfu.trans (le_max_left _ 0)⟩

/-- A single individual with `0 ≤ f < maxMutant s` is dominated by `s`. -/
theorem popDom_singleton_of_lt_maxMutant {f : ℝ} (hf : 0 ≤ f) {s : PopState}
    (h : f < maxMutant s) : PopDom [(f, false)] s :=
  let ⟨_, hu, _, hfu⟩ := (lt_maxMutant_iff hf).mp h; popDom_singleton_of_mem hf hu hfu.le

/-- A single individual with `0 < f ≤ maxMutant s` is dominated by `s`. -/
theorem popDom_singleton_of_pos_le_maxMutant {f : ℝ} (hf : 0 < f) {s : PopState}
    (h : f ≤ maxMutant s) : PopDom [(f, false)] s := by
  obtain ⟨_, ha, hfa⟩ := exists_mem_foldr_max_zero_of_pos_le hf (maxMutant_apply s ▸ h)
  obtain ⟨_, hu, rfl⟩ := List.mem_map.mp ha
  exact popDom_singleton_of_mem hf.le (List.mem_filter.mp hu).1 hfa

/-- Population size is monotone under `PopDom`. -/
theorem popSize_le_of_popDom {s₁ s₂ : PopState} (h : PopDom s₁ s₂) : popSize s₁ ≤ popSize s₂ :=
  let ⟨emb, _⟩ := h; by simpa [popSize_apply] using Fintype.card_le_of_injective emb emb.injective

/-- Total branching rate `totalFitness` is monotone under `PopDom`. -/
theorem totalFitness_le_of_popDom {s₁ s₂ : PopState} (h : PopDom s₁ s₂) :
    totalFitness s₁ ≤ totalFitness s₂ := by
  obtain ⟨emb, he⟩ := h
  have hsum (s : PopState) : totalFitness s = ∑ i : Fin s.length, max s[i].1 0 := by
    rw [totalFitness_apply]; conv_lhs => rw [← List.ofFn_getElem (xs := s), List.map_ofFn]
    rw [List.sum_ofFn]; rfl
  rw [hsum s₁, hsum s₂]
  exact (Finset.sum_le_sum fun i _ ↦ he i).trans <|
    (Finset.sum_map Finset.univ emb (fun j : Fin s₂.length ↦ max s₂[j].1 0)).symm ▸
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _

private def finCastEmb {m n : ℕ} (h : m = n) : Fin m ↪ Fin n := ⟨Fin.cast h, Fin.cast_injective h⟩

private lemma getElem_ofFn_finCast {α : Type*} {n : ℕ} (g : Fin n → α)
    (k : Fin (List.ofFn g).length) : (List.ofFn g)[k] = g (finCastEmb List.length_ofFn k) := by
  simp [finCastEmb, List.getElem_ofFn]; rfl

private def domTest {n₁ n₂ : ℕ} (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool)
    (e : Fin n₁ ↪ Fin n₂) : Bool := by
  classical exact decide (∀ i : Fin n₁, max (g₁ i).1 0 ≤ max (g₂ (e i)).1 0)

private lemma measurableSet_domTest {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) : MeasurableSet
    {p : (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool) | domTest p.1 p.2 e = true} :=
  (by ext p; simp only [domTest, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_iInter] :
      {p : (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool) | domTest p.1 p.2 e = true} =
      ⋂ i : Fin n₁, {p | max (p.1 i).1 0 ≤ max (p.2 (e i)).1 0}) ▸
    MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) (by fun_prop)

private lemma popDom_ofFn_iff_exists_domTest {n₁ n₂ : ℕ} (g₁ : Fin n₁ → ℝ × Bool)
    (g₂ : Fin n₂ → ℝ × Bool) :
    PopDom (List.ofFn g₁) (List.ofFn g₂) ↔ ∃ e : Fin n₁ ↪ Fin n₂, domTest g₁ g₂ e = true := by
  rw [popDom_apply]; simp only [domTest, decide_eq_true_eq]
  refine ⟨fun ⟨emb, he⟩ ↦ ⟨(finCastEmb List.length_ofFn.symm).trans
      (emb.trans (finCastEmb List.length_ofFn)), fun i ↦ by
    have h := he (finCastEmb List.length_ofFn.symm i)
    rwa [getElem_ofFn_finCast, getElem_ofFn_finCast] at h⟩, fun ⟨e, he⟩ ↦
      ⟨(finCastEmb List.length_ofFn).trans (e.trans (finCastEmb List.length_ofFn.symm)),
      fun i ↦ by
        have h := he (finCastEmb List.length_ofFn i)
        rwa [getElem_ofFn_finCast, getElem_ofFn_finCast]⟩⟩

/-- The relation `{p : PopState × PopState | PopDom p.1 p.2}` is measurable. -/
theorem measurableSet_popDom : MeasurableSet {p : PopState × PopState | PopDom p.1 p.2} := by
  classical
  let ind : PopState × PopState → Bool := fun p ↦ if PopDom p.1 p.2 then true else false
  have hind : Measurable ind := measurable_from_list_prod_iff.mpr fun n₁ n₂ ↦
    Measurable.ite ((by ext ⟨g₁, g₂⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
        popDom_ofFn_iff_exists_domTest] :
      {p : (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool) |
        PopDom (List.ofFn p.1) (List.ofFn p.2)} =
        ⋃ e : Fin n₁ ↪ Fin n₂, {p | domTest p.1 p.2 e = true}) ▸
      MeasurableSet.iUnion fun e ↦ measurableSet_domTest e) measurable_const measurable_const
  exact (by ext p; simp [ind] : {p : PopState × PopState | PopDom p.1 p.2} = ind ⁻¹' {true}) ▸
    hind (measurableSet_singleton true)

end ListProdAndPopDom

/-! ### 2. General Markov-Chain Coupling Lifting and Explicit `FMM` / `MMM` Couplings -/

section MarkovCouplingLifting

private lemma markovChainLaw_map_coord {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [IsFiniteMeasure ν] (κA : Kernel A A) [IsMarkovKernel κA]
    (κB : Kernel B B) [IsMarkovKernel κB] (φ : A → B) (hφ : Measurable φ)
    (hκ : ∀ a : A, (κA a).map φ = κB (φ a)) :
    (markovChainLaw ν κA).map (fun ω t ↦ φ (ω t)) = markovChainLaw (ν.map φ) κB := by
  let π : (ℕ → A) → (ℕ → B) := fun ω t ↦ φ (ω t)
  have hπ : Measurable π := by fun_prop
  refine MeasureTheory.Measure.eq_markovChainLaw (ν.map φ) κB ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ,
      show (fun x : ℕ → B ↦ x 0) ∘ π = φ ∘ fun ω : ℕ → A ↦ ω 0 from rfl,
      ← Measure.map_map hφ (measurable_pi_apply 0), markovChainLaw_map_eval_zero]
  · let liftP : (Fin (n + 1) → A) → (Fin (n + 1) → B) := fun w i ↦ φ (w i)
    let prefA : (ℕ → A) → Fin (n + 1) → A := fun ω i ↦ ω i.1
    let prefB : (ℕ → B) → Fin (n + 1) → B := fun x i ↦ x i.1
    have hK_map : (κA.comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n))
          (measurable_pi_apply _)).map φ = (κB.comap (fun w : Fin (n + 1) → B ↦ w (Fin.last n))
          (measurable_pi_apply _)).comap liftP (by fun_prop) := by
      ext w : 1; simp only [Kernel.map_apply _ hφ, Kernel.comap_apply, hκ]; rfl
    rw [Measure.map_map (by fun_prop) hπ,
      show (fun x : ℕ → B ↦ (prefB x, x (n + 1))) ∘ π =
        Prod.map liftP φ ∘ (fun ω : ℕ → A ↦ (prefA ω, ω (n + 1))) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      show Prod.map liftP φ = Prod.map liftP id ∘ Prod.map id φ from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.compProd_map hφ, hK_map, Measure.map_prodMap_compProd_comap _ _ (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), show liftP ∘ prefA = prefB ∘ π from rfl,
      ← Measure.map_map (by fun_prop) hπ]

/-- First marginal of a Markov coupling chain equals the Markov chain driven by `κX`. -/
theorem markovChainLaw_coupling_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (νXY : Measure (X × Y)) [IsFiniteMeasure νXY] (κXY : Kernel (X × Y) (X × Y))
    [IsMarkovKernel κXY] (κX : Kernel X X) [IsMarkovKernel κX]
    (hκX : ∀ p : X × Y, (κXY p).map Prod.fst = κX p.1) :
    (markovChainLaw νXY κXY).map (fun ω t ↦ (ω t).1) = markovChainLaw (νXY.map Prod.fst) κX :=
  markovChainLaw_map_coord νXY κXY κX Prod.fst measurable_fst hκX

/-- Second marginal of a Markov coupling chain equals the Markov chain driven by `κY`. -/
theorem markovChainLaw_coupling_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (νXY : Measure (X × Y)) [IsFiniteMeasure νXY] (κXY : Kernel (X × Y) (X × Y))
    [IsMarkovKernel κXY] (κY : Kernel Y Y) [IsMarkovKernel κY]
    (hκY : ∀ p : X × Y, (κXY p).map Prod.snd = κY p.2) :
    (markovChainLaw νXY κXY).map (fun ω t ↦ (ω t).2) = markovChainLaw (νXY.map Prod.snd) κY :=
  markovChainLaw_map_coord νXY κXY κY Prod.snd measurable_snd hκY

/-- If a measurable relation `R` holds initially a.e. and is preserved a.s. by `κXY`, then the
coupled Markov chain stays inside `R` at all times almost surely. -/
theorem markovChainLaw_coupling_ae_mem_of_invariant {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {νXY : Measure (X × Y)} [IsFiniteMeasure νXY]
    {κXY : Kernel (X × Y) (X × Y)} [IsMarkovKernel κXY]
    {R : Set (X × Y)} (hR : MeasurableSet R) (h₀ : νXY Rᶜ = 0) (hstep : ∀ p ∈ R, κXY p Rᶜ = 0) :
    ∀ᵐ ω ∂markovChainLaw νXY κXY, ∀ t : ℕ, ω t ∈ R := by
  have hnull (k : ℕ) : (markovChainLaw νXY κXY) {ω | ω k ∈ Rᶜ} = 0 := by
    induction k with
    | zero => rw [show {ω : ℕ → X × Y | ω 0 ∈ Rᶜ} = (fun ω ↦ ω 0) ⁻¹' Rᶜ from rfl,
        ← Measure.map_apply (measurable_pi_apply 0) hR.compl, markovChainLaw_map_eval_zero, h₀]
    | succ k ih =>
      have hae : ∀ᵐ p ∂((markovChainLaw νXY κXY).map (fun ω ↦ ω k)), p ∈ R := ae_iff.mpr (by
        rwa [show {a : X × Y | a ∉ R} = Rᶜ from rfl,
          Measure.map_apply (measurable_pi_apply k) hR.compl])
      rw [show {ω : ℕ → X × Y | ω (k + 1) ∈ Rᶜ} =
          (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' (Set.univ ×ˢ Rᶜ) by ext; simp,
        ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
          (MeasurableSet.univ.prod hR.compl), TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply (MeasurableSet.univ.prod hR.compl)]
      exact (lintegral_congr_ae (hae.mono fun p hp ↦ by
        simp [show Prod.mk p ⁻¹' (Set.univ ×ˢ Rᶜ) = Rᶜ by ext; simp, hstep p hp])).trans
        lintegral_zero
  exact ae_all_iff.mpr fun t ↦ ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull t)

/-- Dirac-initialization specialization of `markovChainLaw_coupling_ae_mem_of_invariant`. -/
theorem markovChainLaw_dirac_coupling_ae_mem_of_invariant {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {x₀ : X} {y₀ : Y} {κXY : Kernel (X × Y) (X × Y)} [IsMarkovKernel κXY]
    {R : Set (X × Y)} (hR : MeasurableSet R) (h₀ : (x₀, y₀) ∈ R)
    (hstep : ∀ p ∈ R, κXY p Rᶜ = 0) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac (x₀, y₀)) κXY, ∀ t : ℕ, ω t ∈ R :=
  markovChainLaw_coupling_ae_mem_of_invariant hR (by rw [Measure.dirac_apply' _ hR.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h₀)]) hstep

/-- Real-probability comparison from a coupling satisfying `π₁ ω ∈ E₁ → π₂ ω ∈ E₂` a.s. -/
theorem measureReal_le_of_coupling {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {P₁ : Measure α} {P₂ : Measure β}
    {π₁ : Ω → α} {π₂ : Ω → β} (hπ₁ : Measurable π₁) (hπ₂ : Measurable π₂) (h₁ : P.map π₁ = P₁)
    (h₂ : P.map π₂ = P₂) {E₁ : Set α} {E₂ : Set β} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂) (hae : ∀ᵐ ω ∂P, π₁ ω ∈ E₁ → π₂ ω ∈ E₂) :
    P₁.real E₁ ≤ P₂.real E₂ := by
  rw [← h₁, ← h₂, map_measureReal_apply hπ₁ hE₁, map_measureReal_apply hπ₂ hE₂]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

end MarkovCouplingLifting

section CoupledKernel

private def invEmb {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (j : Fin n₂) : Option (Fin n₁) :=
  (List.finRange n₁).find? (fun i ↦ decide (e i = j))

private lemma invEmb_eq_some_iff {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (j : Fin n₂) (i : Fin n₁) :
    invEmb e j = some i ↔ e i = j := by
  refine ⟨fun h ↦ by simpa using List.find?_some h, fun hij ↦ ?_⟩
  cases hf : invEmb e j with
  | none => exact absurd (List.find?_eq_none.mp hf i (List.mem_finRange i)) (by simp [hij])
  | some i' => exact congrArg some (e.injective
      ((by simpa using List.find?_some hf : e i' = j).trans hij.symm))

private lemma invEmb_apply_self {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (i : Fin n₁) :
    invEmb e (e i) = some i := (invEmb_eq_some_iff e (e i) i).mpr rfl

private lemma invEmb_eq_none_iff {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (j : Fin n₂) :
    invEmb e j = none ↔ ∀ i : Fin n₁, e i ≠ j := by dsimp [invEmb]; rw [List.find?_eq_none]; simp

private def embList (n₁ n₂ : ℕ) : List (Fin n₁ ↪ Fin n₂) := by
  classical exact (Finset.univ : Finset (Fin n₁ ↪ Fin n₂)).toList

private def chooseDomEmb {n₁ n₂ : ℕ} (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool) :
    Option (Fin n₁ ↪ Fin n₂) := (embList n₁ n₂).find? (domTest g₁ g₂)

private lemma chooseDomEmb_eq_some_imp {n₁ n₂ : ℕ} {g₁ : Fin n₁ → ℝ × Bool}
    {g₂ : Fin n₂ → ℝ × Bool} {e : Fin n₁ ↪ Fin n₂} (h : chooseDomEmb g₁ g₂ = some e) : ∀ i,
      max (g₁ i).1 0 ≤ max (g₂ (e i)).1 0 := by simpa [domTest] using List.find?_some h

private lemma chooseDomEmb_eq_some_of_popDom {n₁ n₂ : ℕ} {g₁ : Fin n₁ → ℝ × Bool}
    {g₂ : Fin n₂ → ℝ × Bool} (h : PopDom (List.ofFn g₁) (List.ofFn g₂)) :
    ∃ e : Fin n₁ ↪ Fin n₂, chooseDomEmb g₁ g₂ = some e := by
  obtain ⟨e₀, he₀⟩ := (popDom_ofFn_iff_exists_domTest g₁ g₂).mp h
  cases hc : chooseDomEmb g₁ g₂ with
  | some e => exact ⟨e, rfl⟩
  | none => exact absurd (List.find?_eq_none.mp hc e₀
      (by classical exact Finset.mem_toList.mpr (Finset.mem_univ _))) (by simp [he₀])

private abbrev CoupledNoise (n₁ n₂ : ℕ) : Type :=
  ((Fin n₁ → ℕ) × (Fin n₁ → ℕ → Bool × ℝ)) × ((Fin n₂ → ℕ) × (Fin n₂ → ℕ → Bool × ℝ))

private def domRateAt {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool) (j : Fin n₂) :
    ℝ≥0 := (invEmb e j).elim 0 (fun i ↦ Real.toNNReal (g₁ i).1)

private def domNoiseMeasure {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool) :
    Measure (CoupledNoise n₁ n₂) :=
  let Q := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  ((Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (g₁ i).1)).prod (Measure.pi fun _ ↦ Q)).prod
    ((Measure.pi fun j ↦ poissonMeasure (Real.toNNReal (g₂ j).1 - domRateAt e g₁ j)).prod
      (Measure.pi fun _ ↦ Q))

private def domAssemble {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool)
    (g₂ : Fin n₂ → ℝ × Bool) (z : CoupledNoise n₁ n₂) : PopState × PopState :=
  (mmmIndepStepFn g₁ (fun i ↦ (z.1.1 i, z.1.2 i)),
   mmmIndepStepFn g₂ (fun j ↦ match invEmb e j with
     | some i => (z.1.1 i + z.2.1 j, z.1.2 i) | none => (z.2.1 j, z.2.2 j)))

private lemma measurable_flatMap_ofFn {X γ : Type*} [MeasurableSpace X] [MeasurableSpace γ]
    {n : ℕ} (k : Fin n → ℕ) (f : ∀ i : Fin n, Fin (k i) → X → γ) (hf : ∀ i j,
      Measurable (f i j)) : Measurable (fun x : X ↦ (List.finRange n).flatMap fun i ↦
      List.ofFn fun j ↦ f i j x) := by
  let idx : List ((i : Fin n) × Fin (k i)) :=
    (List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (k i) ↦ ⟨i, j⟩
  have h : (fun x : X ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ f i j x) =
      fun x ↦ List.ofFn fun m : Fin idx.length ↦ f idx[m].1 idx[m].2 x := funext fun x ↦ by
    rw [show ((List.finRange n).flatMap fun i ↦ List.ofFn fun j ↦ f i j x) =
        idx.map (fun p : (i : Fin n) × Fin (k i) ↦ f p.1 p.2 x) by
      simp only [idx, List.map_flatMap, List.map_ofFn]; rfl]
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  exact h ▸ TauCeti.measurable_list_ofFn.comp (measurable_pi_iff.mpr fun _ ↦ hf _ _)

private lemma measurable_mmmIndepStep_components {X : Type*} [MeasurableSpace X] {n : ℕ}
    (k : Fin n → ℕ) (g : X → Fin n → ℝ × Bool) (c : X → Fin n → ℕ → Bool × ℝ)
    (hg : Measurable g) (hc : ∀ i (j : ℕ), Measurable (fun x ↦ c x i j)) :
    Measurable (fun x : X ↦ mmmIndepStepFn (g x) (fun i ↦ (k i, c x i))) := by
  simp_rw [mmmIndepStepFn_apply]
  refine measurable_flatMap_ofFn k (fun i j x ↦
    let off := c x i j.1; (if off.1 then off.2 else (g x i).1, off.1)) fun i j ↦ ?_
  exact (Measurable.ite ((measurableSet_singleton true).preimage (measurable_fst.comp (hc i j.1)))
    (measurable_snd.comp (hc i j.1))
    (measurable_fst.comp ((measurable_pi_apply i).comp hg))).prodMk
    (measurable_fst.comp (hc i j.1))

private lemma measurable_domAssemble {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) :
    Measurable (fun q : ((Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)) × CoupledNoise n₁ n₂ ↦
      domAssemble e q.1.1 q.1.2 q.2) := by
  let W := ((Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)) ×
    ((Fin n₁ → ℕ → Bool × ℝ) × (Fin n₂ → ℕ → Bool × ℝ))
  have hf : Measurable (fun q : ((Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)) ×
      CoupledNoise n₁ n₂ ↦ ((q.2.1.1, q.2.2.1), (q.1, (q.2.1.2, q.2.2.2)))) := by fun_prop
  refine (?_ : Measurable (fun r : ((Fin n₁ → ℕ) × (Fin n₂ → ℕ)) × W ↦
      domAssemble e r.2.1.1 r.2.1.2 ((r.1.1, r.2.2.1), (r.1.2, r.2.2.2)))).comp hf
  refine measurable_from_prod_countable_right fun ⟨k₁, Δ⟩ ↦ Measurable.prodMk
    (measurable_mmmIndepStep_components k₁ (fun w : W ↦ w.1.1) (fun w : W ↦ w.2.1)
      (by fun_prop) fun _ _ ↦ by fun_prop) ?_
  let len₂ (j : Fin n₂) : ℕ := match invEmb e j with | some i => k₁ i + Δ j | none => Δ j
  let cs₂ (w : W) (j : Fin n₂) := match invEmb e j with | some i => w.2.1 i | none => w.2.2 j
  have heq : (fun w : W ↦ mmmIndepStepFn w.1.2 fun j ↦ match invEmb e j with
        | some i => (k₁ i + Δ j, w.2.1 i) | none => (Δ j, w.2.2 j)) =
      fun w : W ↦ mmmIndepStepFn w.1.2 (fun j ↦ (len₂ j, cs₂ w j)) := by
    funext w; congr 2; funext j; dsimp [len₂, cs₂]; cases invEmb e j <;> rfl
  exact heq ▸ measurable_mmmIndepStep_components len₂ (fun w : W ↦ w.1.2) cs₂
    (by fun_prop) fun j _ ↦ by dsimp [cs₂]; cases invEmb e j <;> fun_prop

private lemma measurable_domAssemble_snd {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂)
    (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool) : Measurable (domAssemble e g₁ g₂) :=
  (measurable_domAssemble e).comp ((measurable_const (a := (g₁, g₂))).prodMk measurable_id)

private def domCoupledMeasure {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool) :
    Measure (PopState × PopState) := (domNoiseMeasure β μ e g₁ g₂).map (domAssemble e g₁ g₂)

private lemma measurable_domCoupledMeasure {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (e : Fin n₁ ↪ Fin n₂) : Measurable fun p : (Fin n₁ → ℝ × Bool) ×
      (Fin n₂ → ℝ × Bool) ↦ domCoupledMeasure β μ e p.1 p.2 := by
  let P := (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)
  have hm₁ (i : Fin n₁) : Measurable fun p : P ↦ Real.toNNReal (p.1 i).1 :=
    (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).real_toNNReal
  have hm₂ (j : Fin n₂) : Measurable fun p : P ↦ Real.toNNReal (p.2 j).1 :=
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).real_toNNReal
  have hm_dom (j : Fin n₂) : Measurable fun p : P ↦ domRateAt e p.1 j := by
    dsimp only [domRateAt]; cases invEmb e j <;> dsimp; exacts [measurable_const, hm₁ _]
  let po₁ : Kernel P (Fin n₁ → ℕ) :=
    ⟨fun p ↦ Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (p.1 i).1),
      TauCeti.Probability.measurable_pi_poissonMeasure.comp (measurable_pi_iff.mpr hm₁)⟩
  let po₂ : Kernel P (Fin n₂ → ℕ) :=
    ⟨fun p ↦ Measure.pi fun j ↦ poissonMeasure (Real.toNNReal (p.2 j).1 - domRateAt e p.1 j),
      TauCeti.Probability.measurable_pi_poissonMeasure.comp (measurable_pi_iff.mpr fun j ↦
        continuous_sub.measurable.comp ((hm₂ j).prodMk (hm_dom j)))⟩
  have : IsMarkovKernel po₁ := ⟨fun _ ↦ by dsimp [po₁]; infer_instance⟩
  have : IsMarkovKernel po₂ := ⟨fun _ ↦ by dsimp [po₂]; infer_instance⟩
  let Q := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  let tk := (Kernel.id ×ₖ ((po₁ ×ₖ Kernel.const _ (Measure.pi fun _ : Fin n₁ ↦ Q)) ×ₖ
    (po₂ ×ₖ Kernel.const _ (Measure.pi fun _ : Fin n₂ ↦ Q)))).map
      (fun q ↦ domAssemble e q.1.1 q.1.2 q.2)
  convert tk.measurable using 1; ext p : 1
  rw [Kernel.map_apply _ (measurable_domAssemble e), Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map (measurable_domAssemble e) measurable_prodMk_left]
  simp only [domCoupledMeasure, domNoiseMeasure, Kernel.prod_apply, Kernel.const_apply]; rfl

private lemma mmmStepKernel_ofFn {n : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : Fin n → ℝ × Bool) : mmmStepKernel β μ (List.ofFn g) =
      (Measure.pi fun i : Fin n ↦ (poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map (mmmIndepStepFn g) := by
  rw [mmmStepKernel_eq_pi_bind]
  have hcast : ∀ {m : ℕ} (hm : m = n) (f : Fin m → ℝ × Bool),
      (∀ i, f i = g (Fin.cast hm i)) →
      (Measure.pi fun i : Fin m ↦ (poissonMeasure (Real.toNNReal (f i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map (mmmIndepStepFn f) =
      (Measure.pi fun i : Fin n ↦ (poissonMeasure (Real.toNNReal (g i).1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ)).map (mmmIndepStepFn g) := by
    intro m hm f hf; subst hm; obtain rfl : f = g := funext hf; rfl
  exact hcast List.length_ofFn (fun i ↦ (List.ofFn g)[i]) fun i ↦ by simp; rfl

private lemma measurable_mmmIndepStepFn_local {n : ℕ} (g : Fin n → ℝ × Bool) :
    Measurable (mmmIndepStepFn g) := by
  rw [show mmmIndepStepFn g = (fun p : (Fin n → ℕ → Bool × ℝ) × (Fin n → ℕ) ↦
      mmmIndepStepFn g (fun i ↦ (p.2 i, p.1 i))) ∘ (fun ind ↦ (fun i ↦ (ind i).2,
        fun i ↦ (ind i).1)) from funext fun _ ↦ by simp [mmmIndepStepFn_apply]]
  exact (measurable_from_prod_countable_left fun k ↦ measurable_mmmIndepStep_components k
    (fun _ ↦ g) id measurable_const fun i j ↦ by fun_prop).comp (by fun_prop)

private lemma domCoupledMeasure_map_fst {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool)
    (g₂ : Fin n₂ → ℝ × Bool) : (domCoupledMeasure β μ e g₁ g₂).map Prod.fst =
      mmmStepKernel β μ (List.ofFn g₁) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  let eqv := (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → Bool × ℝ) (Fin n₁)).symm
  rw [domCoupledMeasure, Measure.map_map measurable_fst (measurable_domAssemble_snd e g₁ g₂),
    show Prod.fst ∘ domAssemble e g₁ g₂ = (mmmIndepStepFn g₁) ∘ ⇑eqv ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_mmmIndepStepFn_local g₁) (eqv.measurable.comp measurable_fst),
    ← Measure.map_map eqv.measurable measurable_fst,
    show (domNoiseMeasure β μ e g₁ g₂).map Prod.fst = _ from Measure.fst_prod,
    ((measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → Bool × ℝ) (Fin n₁)
      (fun i ↦ poissonMeasure (Real.toNNReal (g₁ i).1)) (fun _ ↦ Q)).symm).map_eq]
  dsimp [Q]; rw [← mmmStepKernel_ofFn]

private lemma measure_map_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μ₁ : Measure α) (μ₂ : Measure β)
    (ν₁ : Measure γ) (ν₂ : Measure δ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] : ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map
      (fun z : (α × γ) × (β × δ) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  have hmp := (measurePreserving_prodAssoc μ₁ μ₂ _).symm.comp
    (((MeasurePreserving.id _).prod (measurePreserving_prodAssoc μ₂ ν₁ ν₂)).comp
      (((MeasurePreserving.id _).prod (Measure.measurePreserving_swap.prod
        (MeasurePreserving.id _))).comp (((MeasurePreserving.id _).prod
          (measurePreserving_prodAssoc ν₁ μ₂ ν₂).symm).comp (measurePreserving_prodAssoc _ _ _))))
  convert hmp.map_eq using 2; funext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma sum_emb_filter {n₁ n₂ : ℕ} {M : Type*} [AddCommMonoid M] (e : Fin n₁ ↪ Fin n₂)
    (s : Fin n₁ → M) (j : Fin n₂) : (∑ i with (e : Fin n₁ → Fin n₂) i = j, s i) =
      match invEmb e j with | some i => s i | none => 0 := by
  cases hij : invEmb e j with
  | none => simp [Finset.filter_eq_empty_iff.mpr fun i _ ↦ (invEmb_eq_none_iff e j).mp hij i]
  | some i₀ =>
    have hi₀ : e i₀ = j := (invEmb_eq_some_iff e j i₀).mp hij
    exact Finset.sum_eq_single i₀ (fun _ hi hne ↦ absurd (e.injective
      ((Finset.mem_filter.mp hi).2.trans hi₀.symm)) hne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩) hnot)

private lemma domCoupledMeasure_map_snd {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool)
    (g₂ : Fin n₂ → ℝ × Bool) (hdom : ∀ i : Fin n₁, max (g₁ i).1 0 ≤ max (g₂ (e i)).1 0) :
    (domCoupledMeasure β μ e g₁ g₂).map Prod.snd = mmmStepKernel β μ (List.ofFn g₂) := by
  let Q := Measure.infinitePi fun _ : ℕ ↦ mutStepLaw β μ
  let eqv := (MeasurableEquiv.arrowProdEquivProdArrow ℕ (ℕ → Bool × ℝ) (Fin n₂)).symm
  let rearr (z : CoupledNoise n₁ n₂) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  let extK (k₁ : Fin n₁ → ℕ) (j : Fin n₂) : ℕ := (invEmb e j).elim 0 k₁
  let mergeC (p : (Fin n₁ → ℕ → Bool × ℝ) × (Fin n₂ → ℕ → Bool × ℝ)) (j : Fin n₂) :=
    (invEmb e j).elim (p.2 j) p.1
  have hmergeC : Measurable mergeC := measurable_pi_iff.mpr fun j ↦ by
    dsimp [mergeC]; cases invEmb e j <;> dsimp <;> fun_prop
  have hrearr : Measurable rearr := by fun_prop
  have hcomp_snd : Prod.snd ∘ domAssemble e g₁ g₂ = (mmmIndepStepFn g₂ ∘ ⇑eqv) ∘
      (Prod.map (fun p : (Fin n₁ → ℕ) × (Fin n₂ → ℕ) ↦ extK p.1 + p.2) mergeC ∘ rearr) :=
    funext fun ⟨⟨k₁, c₁⟩, ⟨Δ, _⟩⟩ ↦ by
      dsimp [Function.comp_def, Prod.map, domAssemble, rearr]; congr 1; funext j
      change (match invEmb e j with | some i => (k₁ i + Δ j, c₁ i) | none => (Δ j, _)) =
        ((extK k₁ + Δ) j, mergeC (c₁, _) j)
      rw [Pi.add_apply]; cases h : invEmb e j <;> simp [extK, mergeC, h]
  rw [domCoupledMeasure, Measure.map_map measurable_snd (measurable_domAssemble_snd e g₁ g₂),
    hcomp_snd, ← Measure.map_map ((measurable_mmmIndepStepFn_local g₂).comp eqv.measurable)
      ((Measurable.of_discrete.prodMap hmergeC).comp hrearr),
    ← Measure.map_map (Measurable.of_discrete.prodMap hmergeC) hrearr]
  let po₁ := Measure.pi fun i ↦ poissonMeasure (Real.toNNReal (g₁ i).1)
  let po₂ := Measure.pi fun j ↦ poissonMeasure (Real.toNNReal (g₂ j).1 - domRateAt e g₁ j)
  let Q₁ := Measure.pi fun _ : Fin n₁ ↦ Q; let Q₂ := Measure.pi fun _ : Fin n₂ ↦ Q
  rw [show (domNoiseMeasure β μ e g₁ g₂).map rearr = _ from measure_map_prodProdProdComm _ _ _ _,
    ← Measure.map_prod_map (po₁.prod po₂) (Q₁.prod Q₂) Measurable.of_discrete hmergeC]
  have hrate_le (j : Fin n₂) : domRateAt e g₁ j ≤ Real.toNNReal (g₂ j).1 := by
    cases hij : invEmb e j with
    | none => simp [domRateAt, hij]
    | some i =>
      obtain rfl := (invEmb_eq_some_iff e j i).mp hij
      have hmax (x : ℝ) : Real.toNNReal (max x 0) = Real.toNNReal x := NNReal.coe_injective
        (by rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_left (le_max_right x 0)])
      simpa only [domRateAt, hij, Option.elim_some, hmax] using Real.toNNReal_le_toNNReal (hdom i)
  have hpo₁_map : po₁.map extK = Measure.pi fun j ↦ poissonMeasure (domRateAt e g₁ j) := by
    rw [show extK = FunOnFinite.map (M := ℕ) (e : Fin n₁ → Fin n₂) from funext fun _ ↦
        funext fun j ↦ by dsimp [extK]; rw [FunOnFinite.map_apply_apply, sum_emb_filter]
                          cases invEmb e j <;> rfl,
      TauCeti.Probability.map_funOnFinite_map_pi_poissonMeasure]
    congr 1; funext j; rw [sum_emb_filter]; dsimp [domRateAt]; cases invEmb e j <;> rfl
  have hpo_sum : (po₁.prod po₂).map (fun p ↦ extK p.1 + p.2) =
      Measure.pi fun j ↦ poissonMeasure (Real.toNNReal (g₂ j).1) := by
    rw [show (fun p : (Fin n₁ → ℕ) × (Fin n₂ → ℕ) ↦ extK p.1 + p.2) =
        (fun q : (Fin n₂ → ℕ) × (Fin n₂ → ℕ) ↦ q.1 + q.2) ∘ Prod.map extK id from rfl,
      ← Measure.map_map Measurable.of_discrete (Measurable.of_discrete.prodMap measurable_id),
      ← Measure.map_prod_map po₁ po₂ Measurable.of_discrete measurable_id, Measure.map_id]
    rw [hpo₁_map]; change (Measure.pi fun j ↦ poissonMeasure (domRateAt e g₁ j)) ∗
      (Measure.pi fun j ↦ poissonMeasure (Real.toNNReal (g₂ j).1 - domRateAt e g₁ j)) = _
    rw [TauCeti.Probability.pi_poissonMeasure_conv_pi_poissonMeasure]
    congr 1; funext j; rw [add_tsub_cancel_of_le (hrate_le j)]
  have hc_merge : (Q₁.prod Q₂).map mergeC = Measure.pi fun _ : Fin n₂ ↦ Q := by
    refine (Measure.pi_eq fun T hT ↦ ?_).symm
    have hpre : mergeC ⁻¹' Set.univ.pi T = (Set.univ.pi fun i ↦ T (e i)) ×ˢ (Set.univ.pi fun j ↦
        if j ∈ Finset.univ.image e then Set.univ else T j) := by
      ext ⟨c₁, c₂⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
        Set.mem_prod, mergeC, Finset.mem_image]
      refine ⟨fun h ↦ ⟨fun i ↦ by simpa [invEmb_apply_self] using h (e i), fun j ↦ by
        split_ifs with hj; exacts [trivial,
          by simpa [(invEmb_eq_none_iff e j).mpr (by simpa using hj)] using h j]⟩,
        fun ⟨h₁, h₂⟩ j ↦ by cases hij : invEmb e j with
          | some i => rw [← (invEmb_eq_some_iff e j i).mp hij]; exact h₁ i
          | none => simpa [hij, (invEmb_eq_none_iff e j).mp hij] using h₂ j⟩
    rw [Measure.map_apply hmergeC (MeasurableSet.univ_pi hT), hpre, Measure.prod_prod,
      Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_image (f := fun j ↦ Q (T j)) fun _ _ _ _ h ↦ e.injective h]
    simp_rw [apply_ite Q, measure_univ, Finset.prod_ite, Finset.prod_const_one, one_mul]
    rw [show Finset.univ.filter (fun j ↦ j ∉ Finset.univ.image e) =
      (Finset.univ.image e)ᶜ by ext; simp, Finset.prod_mul_prod_compl]
  rw [hpo_sum, hc_merge, ← Measure.map_map (measurable_mmmIndepStepFn_local g₂) eqv.measurable,
    ((measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → Bool × ℝ) (Fin n₂)
      (fun j ↦ poissonMeasure (Real.toNNReal (g₂ j).1)) (fun _ ↦ Q)).symm).map_eq]
  dsimp [Q]; rw [← mmmStepKernel_ofFn]

private def PopDomMutPres (s₁ s₂ : PopState) : Prop :=
  ∃ emb : Fin s₁.length ↪ Fin s₂.length,
    ∀ i : Fin s₁.length, s₂[emb i].2 = s₁[i].2 ∧ max s₁[i].1 0 ≤ max s₂[emb i].1 0

private lemma flatMap_finRange_map {γ : Type*} {n : ℕ} (L : Fin n → List γ) :
    ((List.finRange n).flatMap fun i ↦ List.ofFn fun j : Fin (L i).length ↦
      (⟨i, j⟩ : (i : Fin n) × Fin (L i).length)).map (fun p ↦ (L p.1)[p.2]) =
      (List.finRange n).flatMap L := by
  simp only [List.map_flatMap, List.map_ofFn]; congr 1; funext i; exact List.ofFn_getElem

private lemma flatMap_of_embed {α β : Type*} {R : α → β → Prop} {n₁ n₂ : ℕ}
    (L₁ : Fin n₁ → List α) (L₂ : Fin n₂ → List β) (e : Fin n₁ ↪ Fin n₂)
    (f : ∀ i : Fin n₁, Fin (L₁ i).length ↪ Fin (L₂ (e i)).length) (hf : ∀ i j,
      R (L₁ i)[j] (L₂ (e i))[f i j]) : ∃ emb : Fin ((List.finRange n₁).flatMap L₁).length ↪
        Fin ((List.finRange n₂).flatMap L₂).length,
      ∀ m, R ((List.finRange n₁).flatMap L₁)[m] ((List.finRange n₂).flatMap L₂)[emb m] := by
  classical
  let ps₁ : List ((i : Fin n₁) × Fin (L₁ i).length) :=
    (List.finRange n₁).flatMap fun i ↦ List.ofFn fun j : Fin (L₁ i).length ↦ ⟨i, j⟩
  let ps₂ : List ((j : Fin n₂) × Fin (L₂ j).length) :=
    (List.finRange n₂).flatMap fun j ↦ List.ofFn fun l : Fin (L₂ j).length ↦ ⟨j, l⟩
  have hm₁ := flatMap_finRange_map L₁; have hm₂ := flatMap_finRange_map L₂
  have hnd₁ : ps₁.Nodup := List.nodup_flatMap.mpr
    ⟨fun _ _ ↦ List.nodup_ofFn.mpr fun _ _ h ↦ by simpa using h,
     (List.nodup_finRange n₁).imp fun hne _ hp₁ hp₂ ↦ by
       obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hp₁; obtain ⟨_, hj⟩ := List.mem_ofFn.mp hp₂
       exact hne (congrArg Sigma.fst hj).symm⟩
  have hl₁ : ps₁.length = ((List.finRange n₁).flatMap L₁).length := by rw [← hm₁, List.length_map]
  have hl₂ : ps₂.length = ((List.finRange n₂).flatMap L₂).length := by rw [← hm₂, List.length_map]
  let targ (m : Fin ((List.finRange n₁).flatMap L₁).length) : (j : Fin n₂) × Fin (L₂ j).length :=
    let p := ps₁[m.1]'(Nat.lt_of_lt_of_eq m.2 hl₁.symm); ⟨e p.1, f p.1 p.2⟩
  have hmem (m) : targ m ∈ ps₂ :=
    List.mem_flatMap.mpr ⟨e _, List.mem_finRange _, List.mem_ofFn.mpr ⟨f _ _, rfl⟩⟩
  let fn (m) : Fin ((List.finRange n₂).flatMap L₂).length :=
    ⟨ps₂.idxOf (targ m), Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmem m)) hl₂⟩
  refine ⟨⟨fn, fun m₁ m₂ hm ↦ ?_⟩, fun m ↦ ?_⟩
  · have hpos := (List.idxOf_inj (hmem m₁)).mp (congrArg Fin.val hm)
    cases hp1 : ps₁[m₁.1]'(Nat.lt_of_lt_of_eq m₁.2 hl₁.symm) with | mk i₁ j₁ =>
    cases hp2 : ps₁[m₂.1]'(Nat.lt_of_lt_of_eq m₂.2 hl₁.symm) with | mk i₂ j₂ =>
    dsimp only [targ] at hpos; rw [hp1, hp2] at hpos
    obtain rfl : i₁ = i₂ := e.injective (congrArg Sigma.fst hpos)
    obtain rfl : j₁ = j₂ := (f i₁).injective (eq_of_heq (Sigma.ext_iff.mp hpos).2)
    exact Fin.ext (hnd₁.getElem_inj_iff.mp (hp1.trans hp2.symm))
  · have h2 : ((List.finRange n₂).flatMap L₂)[fn m] = (L₂ (targ m).1)[(targ m).2] := by
      simpa only [← hm₂, Fin.getElem_fin, List.getElem_map] using congrArg
        (fun p : (j : Fin n₂) × Fin (L₂ j).length ↦ (L₂ p.1)[p.2])
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem m)))
    change R ((List.finRange n₁).flatMap L₁)[m] ((List.finRange n₂).flatMap L₂)[fn m]
    rw [h2]; simp only [← hm₁, Fin.getElem_fin, List.getElem_map]; exact hf _ _

private lemma domAssemble_popDomMutPres {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool)
    (g₂ : Fin n₂ → ℝ × Bool) (hdom : ∀ i : Fin n₁, max (g₁ i).1 0 ≤ max (g₂ (e i)).1 0)
    (z : CoupledNoise n₁ n₂) :
    PopDomMutPres (domAssemble e g₁ g₂ z).1 (domAssemble e g₁ g₂ z).2 := by
  dsimp [domAssemble]; rw [mmmIndepStepFn_apply, mmmIndepStepFn_apply]
  let s2 (j : Fin n₂) := match invEmb e j with
    | some i => (z.1.1 i + z.2.1 j, z.1.2 i) | none => (z.2.1 j, z.2.2 j)
  let L₁ (i : Fin n₁) := List.ofFn fun j : Fin (z.1.1 i) ↦
    let off := z.1.2 i j.1; (if off.1 then off.2 else (g₁ i).1, off.1)
  let L₂ (j : Fin n₂) := List.ofFn fun l : Fin (s2 j).1 ↦
    let off := (s2 j).2 l.1; (if off.1 then off.2 else (g₂ j).1, off.1)
  let f (i : Fin n₁) : Fin (L₁ i).length ↪ Fin (L₂ (e i)).length :=
    ⟨fun j ↦ ⟨j.1, by have hj := j.2; simp [L₁, L₂, s2, invEmb_apply_self] at hj ⊢; omega⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine flatMap_of_embed (R := fun a b ↦ b.2 = a.2 ∧ max a.1 0 ≤ max b.1 0) L₁ L₂ e f
    fun i j ↦ ?_
  have hL₂i : L₂ (e i) = List.ofFn fun l : Fin (z.1.1 i + z.2.1 (e i)) ↦ let off := z.1.2 i l.1
      (if off.1 then off.2 else (g₂ (e i)).1, off.1) := by dsimp [L₂, s2]; rw [invEmb_apply_self]
  simp only [L₁, hL₂i, Fin.getElem_fin, List.getElem_ofFn]
  refine ⟨rfl, ?_⟩; cases (z.1.2 i j.1).1; exacts [hdom i, le_rfl]

private lemma popDom_append {a₁ b₁ a₂ b₂ : PopState}
    (ha : PopDom a₁ a₂) (hb : PopDom b₁ b₂) : PopDom (a₁ ++ b₁) (a₂ ++ b₂) := by
  obtain ⟨ea, hea⟩ := ha; obtain ⟨eb, heb⟩ := hb
  let L₁ (i : Fin 2) := if i.1 = 0 then a₁ else b₁
  let L₂ (i : Fin 2) := if i.1 = 0 then a₂ else b₂
  rw [show a₁ ++ b₁ = (List.finRange 2).flatMap L₁ by simp [List.finRange_succ, L₁],
    show a₂ ++ b₂ = (List.finRange 2).flatMap L₂ by simp [List.finRange_succ, L₂]]
  exact flatMap_of_embed (R := fun a b ↦ max a.1 0 ≤ max b.1 0) L₁ L₂
    (Function.Embedding.refl _) (fun | ⟨0, _⟩ => ea | ⟨1, _⟩ => eb)
    (fun | ⟨0, _⟩ => hea | ⟨1, _⟩ => heb)

private lemma exists_popDom_filter {s₁ s₂ : PopState} {p₁ p₂ : ℝ × Bool → Bool}
    {emb : Fin s₁.length ↪ Fin s₂.length} (hp : ∀ i, p₁ s₁[i] = true → p₂ s₂[emb i] = true)
    (hle : ∀ i, p₁ s₁[i] = true → max s₁[i].1 0 ≤ max s₂[emb i].1 0) :
    PopDom (s₁.filter p₁) (s₂.filter p₂) := by
  classical
  let idx₁ := (List.finRange s₁.length).filter (fun i ↦ p₁ s₁[i])
  let idx₂ := (List.finRange s₂.length).filter (fun j ↦ p₂ s₂[j])
  have h1 : (s₁.filter p₁).length = idx₁.length := by
    rw [list_filter_eq_map_finRange, List.length_map]
  have h2 : (s₂.filter p₂).length = idx₂.length := by
    rw [list_filter_eq_map_finRange, List.length_map]
  have hmem (k : Fin (s₁.filter p₁).length) :
      emb (idx₁[k.1]'(Nat.lt_of_lt_of_eq k.2 h1)) ∈ idx₂ := List.mem_filter.mpr ⟨List.mem_finRange
    _, hp _ (List.mem_filter.mp (List.getElem_mem (Nat.lt_of_lt_of_eq k.2 h1))).2⟩
  refine ⟨⟨fun k ↦ ⟨idx₂.idxOf (emb (idx₁[k.1]'(Nat.lt_of_lt_of_eq k.2 h1))),
      Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (hmem k)) h2.symm⟩,
    fun k₁ k₂ h ↦ Fin.ext (((List.nodup_finRange _).filter _).getElem_inj_iff.mp
      (emb.injective ((List.idxOf_inj (hmem k₁)).mp (congrArg Fin.val h))))⟩, fun k ↦ ?_⟩
  have hk₁ := Nat.lt_of_lt_of_eq k.2 h1; have hidx₂ := List.idxOf_lt_length_of_mem (hmem k)
  change max (s₁.filter p₁)[k.1].1 0 ≤ max (s₂.filter p₂)[idx₂.idxOf _].1 0
  rw [list_getElem_filter_finRange_eq s₁ p₁ idx₁ rfl ⟨k.1, hk₁⟩,
    (list_getElem_filter_finRange_eq s₂ p₂ idx₂ rfl ⟨_, hidx₂⟩).trans
      (congrArg (fun j : Fin s₂.length ↦ s₂[j]) (List.getElem_idxOf hidx₂))]
  exact hle _ (List.mem_filter.mp (List.getElem_mem hk₁)).2

private lemma popDomMutPres_imp_popDom_fmmReduce {s₁ s₂ : PopState}
    (h : PopDomMutPres s₁ s₂) : PopDom (fmmReduce s₁) (fmmReduce s₂) := by
  obtain ⟨emb, he⟩ := h
  have hnm : PopDom (s₁.filter (!·.2)) (s₂.filter (!·.2)) := exists_popDom_filter (emb := emb)
    (fun i hi ↦ by rw [(he i).1]; exact hi) fun i _ ↦ (he i).2
  rw [fmmReduce_apply, fmmReduce_apply]
  cases hm₁ : (s₁.filter (·.2)).map Prod.fst with
  | nil => exact popDom_append hnm ⟨⟨Fin.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0⟩
  | cons f0 fs =>
    obtain ⟨r, hr_mem, hr_eq⟩ := exists_mem_eq_foldr_max id f0 fs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hm₁ ▸ hr_mem : r ∈ (s₁.filter (·.2)).map Prod.fst)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hu).1
    have hv_in : s₂[emb ⟨i, hi⟩].1 ∈ (s₂.filter (·.2)).map Prod.fst := List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨List.getElem_mem _, (he _).1.trans (List.mem_filter.mp hu).2⟩, rfl⟩
    cases hm₂ : (s₂.filter (·.2)).map Prod.fst with
    | nil => rw [hm₂] at hv_in; cases hv_in
    | cons g0 gs =>
      have hv_le : s₂[emb ⟨i, hi⟩].1 ≤ gs.foldr max g0 := by
        rcases List.mem_cons.mp (hm₂ ▸ hv_in) with h0 | hgs
        exacts [h0 ▸ le_foldr_max_base _ _, le_foldr_max_of_mem hgs]
      exact popDom_append hnm ⟨Function.Embedding.refl _, fun k ↦ by
        rw [Fin.fin_one_eq_zero k]; dsimp only; rw [(by simpa using hr_eq : fs.foldr max f0 = _)]
        exact ((he ⟨i, hi⟩).2).trans (max_le_max_right 0 hv_le)⟩

private lemma domCoupledMeasure_ae_dom {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    (e : Fin n₁ ↪ Fin n₂) (g₁ : Fin n₁ → ℝ × Bool) (g₂ : Fin n₂ → ℝ × Bool)
    (hdom : ∀ i : Fin n₁, max (g₁ i).1 0 ≤ max (g₂ (e i)).1 0) :
    ∀ᵐ q ∂(domCoupledMeasure β μ e g₁ g₂),
      PopDom q.1 q.2 ∧ PopDom (fmmReduce q.1) (fmmReduce q.2) ∧ PopDom (fmmReduce q.1) q.2 := by
  have hS : MeasurableSet {q : PopState × PopState | PopDom q.1 q.2 ∧
      PopDom (fmmReduce q.1) (fmmReduce q.2) ∧ PopDom (fmmReduce q.1) q.2} :=
    measurableSet_popDom.inter
      ((measurableSet_popDom.preimage (measurable_fmmReduce.prodMap measurable_fmmReduce)).inter
        (measurableSet_popDom.preimage (measurable_fmmReduce.prodMap measurable_id)))
  rw [domCoupledMeasure, ae_map_iff (measurable_domAssemble_snd e g₁ g₂).aemeasurable hS]
  refine Eventually.of_forall fun z ↦ ?_
  have hp := domAssemble_popDomMutPres e g₁ g₂ hdom z
  have h1 : PopDom _ _ := let ⟨emb, he⟩ := hp; ⟨emb, fun i ↦ (he i).2⟩
  exact ⟨h1, popDomMutPres_imp_popDom_fmmReduce hp, popDom_trans (popDom_fmmReduce _) h1⟩

private lemma measurable_list_find_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (l : List β) (t : α → β → Bool) (ht : ∀ b, MeasurableSet {a | t a b = true})
    (g : β → α → γ) (hg : ∀ b, Measurable (g b)) (d : α → γ) (hd : Measurable d) :
    Measurable fun a ↦ (l.find? (t a)).elim (d a) (fun b ↦ g b a) := by
  induction l with
  | nil => exact hd
  | cons b l ih => exact (funext fun a ↦ by dsimp [List.find?_cons]; cases t a b <;> rfl :
      (fun a ↦ ((b :: l).find? (t a)).elim (d a) (fun b ↦ g b a)) = fun a ↦
        if t a b = true then g b a else (l.find? (t a)).elim (d a) (fun b ↦ g b a)) ▸
      Measurable.ite (ht b) (hg b) ih

private def mmmCoupledStratum {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (p : (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)) :
    Measure (PopState × PopState) :=
  (chooseDomEmb p.1 p.2).elim
    ((mmmStepKernel β μ (List.ofFn p.1)).prod (mmmStepKernel β μ (List.ofFn p.2)))
    (fun e ↦ domCoupledMeasure β μ e p.1 p.2)

private lemma measurable_mmmCoupledStratum {n₁ n₂ : ℕ} (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Measurable (mmmCoupledStratum (n₁ := n₁) (n₂ := n₂) β μ) := by
  let P := (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool)
  let k₁ : Kernel P PopState := (mmmStepKernel β μ).comap (fun p ↦ List.ofFn p.1)
    (TauCeti.measurable_list_ofFn.comp measurable_fst)
  let k₂ : Kernel P PopState := (mmmStepKernel β μ).comap (fun p ↦ List.ofFn p.2)
    (TauCeti.measurable_list_ofFn.comp measurable_snd)
  exact measurable_list_find_map (embList n₁ n₂) (fun p : P ↦ domTest p.1 p.2)
    measurableSet_domTest (fun e p ↦ domCoupledMeasure β μ e p.1 p.2)
    (measurable_domCoupledMeasure β μ) _ ((show (k₁ ×ₖ k₂ : P → Measure (PopState × PopState)) =
      fun p ↦ (mmmStepKernel β μ (List.ofFn p.1)).prod (mmmStepKernel β μ (List.ofFn p.2)) from
      funext fun p ↦ by rw [Kernel.prod_apply]; rfl) ▸ (k₁ ×ₖ k₂).measurable)

/-- Coupled one-step Markov kernel for two `MMM` processes on `PopState × PopState`, splitting
Poisson offspring rates along a dominating embedding whenever `PopDom p.1 p.2`. -/
def mmmCoupledKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Kernel (PopState × PopState) (PopState × PopState) where
  toFun p := mmmCoupledStratum β μ (fun i ↦ p.1[i], fun j ↦ p.2[j])
  measurable' := measurable_from_list_prod_iff.mpr fun n₁ n₂ ↦
    (show (fun p : (Fin n₁ → ℝ × Bool) × (Fin n₂ → ℝ × Bool) ↦ mmmCoupledStratum β μ
        (fun i ↦ (List.ofFn p.1)[i], fun j ↦ (List.ofFn p.2)[j])) = mmmCoupledStratum β μ from
      funext fun p ↦ (ofFn_apply_eq (fun m₁ f₁ ↦ mmmCoupledStratum (n₁ := m₁) β μ
        (f₁, fun j ↦ (List.ofFn p.2)[j])) p.1).trans (ofFn_apply_eq (fun m₂ f₂ ↦
        mmmCoupledStratum (n₂ := m₂) β μ (p.1, f₂)) p.2)) ▸ measurable_mmmCoupledStratum β μ

/-- `mmmCoupledKernel β μ` is a Markov kernel. -/
instance instIsMarkovKernelMmmCoupledKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (mmmCoupledKernel β μ) := ⟨fun p ↦ by
  change IsProbabilityMeasure (mmmCoupledStratum β μ (fun i ↦ p.1[i], fun j ↦ p.2[j]))
  dsimp [mmmCoupledStratum]; cases chooseDomEmb _ _ <;> dsimp
  exacts [inferInstance,
    by dsimp [domCoupledMeasure, domNoiseMeasure]; exact instIsProbabilityMeasureMap]⟩

/-- First marginal of `mmmCoupledKernel β μ p` equals `mmmStepKernel β μ p.1`. -/
theorem mmmCoupledKernel_map_fst (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (mmmCoupledKernel β μ p).map Prod.fst = mmmStepKernel β μ p.1 := by
  change (mmmCoupledStratum β μ (fun i ↦ p.1[i], fun j ↦ p.2[j])).map Prod.fst = _
  dsimp [mmmCoupledStratum]; conv_rhs => rw [← List.ofFn_getElem (xs := p.1)]
  cases chooseDomEmb _ _; exacts [Measure.fst_prod, domCoupledMeasure_map_fst β μ _ _ _]

/-- Second marginal of `mmmCoupledKernel β μ p` equals `mmmStepKernel β μ p.2`. -/
theorem mmmCoupledKernel_map_snd (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (mmmCoupledKernel β μ p).map Prod.snd = mmmStepKernel β μ p.2 := by
  change (mmmCoupledStratum β μ (fun i ↦ p.1[i], fun j ↦ p.2[j])).map Prod.snd = _
  dsimp [mmmCoupledStratum]; conv_rhs => rw [← List.ofFn_getElem (xs := p.2)]
  cases hc : chooseDomEmb _ _
  exacts [Measure.snd_prod, domCoupledMeasure_map_snd β μ _ _ _ (chooseDomEmb_eq_some_imp hc)]

/-- Whenever `PopDom p.1 p.2`, one step of `mmmCoupledKernel β μ` preserves `PopDom` (both raw and
under `fmmReduce`) almost surely. -/
theorem mmmCoupledKernel_ae_popDom_all (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : PopState × PopState} (hp : PopDom p.1 p.2) : ∀ᵐ q ∂(mmmCoupledKernel β μ p),
      PopDom q.1 q.2 ∧ PopDom (fmmReduce q.1) (fmmReduce q.2) ∧ PopDom (fmmReduce q.1) q.2 := by
  obtain ⟨e, he⟩ := chooseDomEmb_eq_some_of_popDom (by simpa [List.ofFn_getElem] using hp :
    PopDom (List.ofFn fun i ↦ p.1[i]) (List.ofFn fun j ↦ p.2[j]))
  simp only [Fin.getElem_fin] at he
  change ∀ᵐ q ∂(mmmCoupledStratum β μ (fun i ↦ p.1[i], fun j ↦ p.2[j])), _
  dsimp [mmmCoupledStratum]; rw [he]
  exact domCoupledMeasure_ae_dom β μ e _ _ (chooseDomEmb_eq_some_imp he)

/-- Whenever `PopDom p.1 p.2`, one step of `mmmCoupledKernel β μ` satisfies `PopDom q.1 q.2` a.s.
-/
theorem mmmCoupledKernel_ae_popDom (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : PopState × PopState} (hp : PopDom p.1 p.2) :
    ∀ᵐ q ∂(mmmCoupledKernel β μ p), PopDom q.1 q.2 :=
  (mmmCoupledKernel_ae_popDom_all β μ hp).mono fun _ h ↦ h.1

private lemma mmmCoupled_prodMap_fst {β : unitInterval} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ ψ : PopState → PopState} (hφ : Measurable φ) (hψ : Measurable ψ)
    (p : PopState × PopState) : ((mmmCoupledKernel β μ p).map (Prod.map φ ψ)).map Prod.fst =
      (mmmStepKernel β μ p.1).map φ := by
  rw [Measure.map_map measurable_fst (hφ.prodMap hψ), show Prod.fst ∘ Prod.map φ ψ = φ ∘ Prod.fst
    from rfl, ← Measure.map_map hφ measurable_fst, mmmCoupledKernel_map_fst]

private lemma mmmCoupled_prodMap_snd {β : unitInterval} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ ψ : PopState → PopState} (hφ : Measurable φ) (hψ : Measurable ψ)
    (p : PopState × PopState) : ((mmmCoupledKernel β μ p).map (Prod.map φ ψ)).map Prod.snd =
      (mmmStepKernel β μ p.2).map ψ := by
  rw [Measure.map_map measurable_snd (hφ.prodMap hψ), show Prod.snd ∘ Prod.map φ ψ = ψ ∘ Prod.snd
    from rfl, ← Measure.map_map hψ measurable_snd, mmmCoupledKernel_map_snd]

/-- Coupled one-step Markov kernel for two `FMM` processes on `PopState × PopState`. -/
def fmmCoupledKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Kernel (PopState × PopState) (PopState × PopState) :=
  (mmmCoupledKernel β μ).map (Prod.map fmmReduce fmmReduce)

/-- Definitional unfolding of `fmmCoupledKernel`. -/
theorem fmmCoupledKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    fmmCoupledKernel β μ = (mmmCoupledKernel β μ).map (Prod.map fmmReduce fmmReduce) := by rfl

/-- Pointwise evaluation of `fmmCoupledKernel`. -/
@[simp, grind =] theorem fmmCoupledKernel_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (p : PopState × PopState) :
    fmmCoupledKernel β μ p = (mmmCoupledKernel β μ p).map (Prod.map fmmReduce fmmReduce) := by
  rw [fmmCoupledKernel_def,
    Kernel.map_apply _ (measurable_fmmReduce.prodMap measurable_fmmReduce)]

/-- `fmmCoupledKernel β μ` is a Markov kernel. -/
instance instIsMarkovKernelFmmCoupledKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (fmmCoupledKernel β μ) :=
  fmmCoupledKernel_def β μ ▸ Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- First marginal of `fmmCoupledKernel β μ p` equals `fmmStepKernel β μ p.1`. -/
theorem fmmCoupledKernel_map_fst (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (fmmCoupledKernel β μ p).map Prod.fst = fmmStepKernel β μ p.1 := by
  rw [fmmCoupledKernel_apply, mmmCoupled_prodMap_fst measurable_fmmReduce measurable_fmmReduce,
    fmmStepKernel_eq_map_fmmReduce]

/-- Second marginal of `fmmCoupledKernel β μ p` equals `fmmStepKernel β μ p.2`. -/
theorem fmmCoupledKernel_map_snd (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (fmmCoupledKernel β μ p).map Prod.snd = fmmStepKernel β μ p.2 := by
  rw [fmmCoupledKernel_apply, mmmCoupled_prodMap_snd measurable_fmmReduce measurable_fmmReduce,
    fmmStepKernel_eq_map_fmmReduce]

/-- Whenever `PopDom p.1 p.2`, one step of `fmmCoupledKernel β μ` preserves `PopDom` a.s. -/
theorem fmmCoupledKernel_ae_popDom (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : PopState × PopState} (hp : PopDom p.1 p.2) :
    ∀ᵐ q ∂(fmmCoupledKernel β μ p), PopDom q.1 q.2 := by
  rw [fmmCoupledKernel_apply, ae_map_iff (by fun_prop) measurableSet_popDom]
  exact (mmmCoupledKernel_ae_popDom_all β μ hp).mono fun _ h ↦ h.2.1

/-- Coupled one-step Markov kernel comparing `FMM` (first coordinate) with `MMM` (second
coordinate) on `PopState × PopState`. -/
def fmmMmmCoupledKernel (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Kernel (PopState × PopState) (PopState × PopState) :=
  (mmmCoupledKernel β μ).map (Prod.map fmmReduce id)

/-- Definitional unfolding of `fmmMmmCoupledKernel`. -/
theorem fmmMmmCoupledKernel_def (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    fmmMmmCoupledKernel β μ = (mmmCoupledKernel β μ).map (Prod.map fmmReduce id) := by rfl

/-- Pointwise evaluation of `fmmMmmCoupledKernel`. -/
@[simp, grind =] theorem fmmMmmCoupledKernel_apply (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (p : PopState × PopState) :
    fmmMmmCoupledKernel β μ p = (mmmCoupledKernel β μ p).map (Prod.map fmmReduce id) := by
  rw [fmmMmmCoupledKernel_def, Kernel.map_apply _ (measurable_fmmReduce.prodMap measurable_id)]

/-- `fmmMmmCoupledKernel β μ` is a Markov kernel. -/
instance instIsMarkovKernelFmmMmmCoupledKernel (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsMarkovKernel (fmmMmmCoupledKernel β μ) :=
  fmmMmmCoupledKernel_def β μ ▸ Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- First marginal of `fmmMmmCoupledKernel β μ p` equals `fmmStepKernel β μ p.1`. -/
theorem fmmMmmCoupledKernel_map_fst (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (fmmMmmCoupledKernel β μ p).map Prod.fst = fmmStepKernel β μ p.1 := by
  rw [fmmMmmCoupledKernel_apply, mmmCoupled_prodMap_fst measurable_fmmReduce measurable_id,
    fmmStepKernel_eq_map_fmmReduce]

/-- Second marginal of `fmmMmmCoupledKernel β μ p` equals `mmmStepKernel β μ p.2`. -/
theorem fmmMmmCoupledKernel_map_snd (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : PopState × PopState) :
    (fmmMmmCoupledKernel β μ p).map Prod.snd = mmmStepKernel β μ p.2 := by
  rw [fmmMmmCoupledKernel_apply, mmmCoupled_prodMap_snd measurable_fmmReduce measurable_id,
    Measure.map_id]

/-- Whenever `PopDom p.1 p.2`, one step of `fmmMmmCoupledKernel β μ` preserves `PopDom` a.s. -/
theorem fmmMmmCoupledKernel_ae_popDom (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : PopState × PopState} (hp : PopDom p.1 p.2) :
    ∀ᵐ q ∂(fmmMmmCoupledKernel β μ p), PopDom q.1 q.2 := by
  rw [fmmMmmCoupledKernel_apply, ae_map_iff (by fun_prop) measurableSet_popDom]
  exact (mmmCoupledKernel_ae_popDom_all β μ hp).mono fun _ h ↦ h.2.2

end CoupledKernel

section CouplingTheorems

private lemma popDom_chain_coupling {κXY : Kernel (PopState × PopState) (PopState × PopState)}
    [IsMarkovKernel κXY] {κ₁ κ₂ : Kernel PopState PopState} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] (hfst : ∀ p, (κXY p).map Prod.fst = κ₁ p.1)
    (hsnd : ∀ p, (κXY p).map Prod.snd = κ₂ p.2)
    (hae : ∀ {p : PopState × PopState}, PopDom p.1 p.2 → ∀ᵐ q ∂(κXY p), PopDom q.1 q.2)
    {s₁ s₂ : PopState} (h : PopDom s₁ s₂) : ∃ P : Measure (ℕ → PopState × PopState),
      IsProbabilityMeasure P ∧ P.map (fun ω t ↦ (ω t).1) = markovChainLaw (Measure.dirac s₁) κ₁ ∧
      P.map (fun ω t ↦ (ω t).2) = markovChainLaw (Measure.dirac s₂) κ₂ ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  ⟨markovChainLaw (Measure.dirac (s₁, s₂)) κXY, inferInstance,
    (markovChainLaw_coupling_fst _ κXY κ₁ hfst).trans (by rw [Measure.map_dirac' measurable_fst]),
    (markovChainLaw_coupling_snd _ κXY κ₂ hsnd).trans (by rw [Measure.map_dirac' measurable_snd]),
    markovChainLaw_dirac_coupling_ae_mem_of_invariant measurableSet_popDom h
      fun _ hp ↦ ae_iff.mp (hae hp)⟩

/-- Monotone Markov coupling between two `MMM` processes from `PopDom s₁ s₂`. -/
theorem mmm_dom_coupling (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s₁ s₂ : PopState} (h : PopDom s₁ s₂) : ∃ P : Measure (ℕ → PopState × PopState),
      IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = markovChainLaw (Measure.dirac s₁) (mmmStepKernel β μ) ∧
      P.map (fun ω t ↦ (ω t).2) = markovChainLaw (Measure.dirac s₂) (mmmStepKernel β μ) ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  popDom_chain_coupling (mmmCoupledKernel_map_fst β μ) (mmmCoupledKernel_map_snd β μ)
    (fun hp ↦ mmmCoupledKernel_ae_popDom β μ hp) h

/-- Monotone Markov coupling between two `FMM` processes from `PopDom s₁ s₂`. -/
theorem fmm_dom_coupling (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s₁ s₂ : PopState} (h : PopDom s₁ s₂) : ∃ P : Measure (ℕ → PopState × PopState),
      IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = markovChainLaw (Measure.dirac s₁) (fmmStepKernel β μ) ∧
      P.map (fun ω t ↦ (ω t).2) = markovChainLaw (Measure.dirac s₂) (fmmStepKernel β μ) ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  popDom_chain_coupling (fmmCoupledKernel_map_fst β μ) (fmmCoupledKernel_map_snd β μ)
    (fun hp ↦ fmmCoupledKernel_ae_popDom β μ hp) h

/-- Monotone Markov coupling between `FMM` at `s₁` and `MMM` at `s₂` whenever `PopDom s₁ s₂`. -/
theorem fmm_le_mmm_coupling_of_popDom (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {s₁ s₂ : PopState} (h : PopDom s₁ s₂) : ∃ P : Measure (ℕ → PopState × PopState),
      IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = markovChainLaw (Measure.dirac s₁) (fmmStepKernel β μ) ∧
      P.map (fun ω t ↦ (ω t).2) = markovChainLaw (Measure.dirac s₂) (mmmStepKernel β μ) ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  popDom_chain_coupling (fmmMmmCoupledKernel_map_fst β μ) (fmmMmmCoupledKernel_map_snd β μ)
    (fun hp ↦ fmmMmmCoupledKernel_ae_popDom β μ hp) h

/-- Canonical `FMM ≤ MMM` path coupling starting from the same initial fitness `f`. -/
theorem fmm_le_mmm_coupling (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ) :
    ∃ P : Measure (ℕ → PopState × PopState), IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = fmmLaw β μ f ∧ P.map (fun ω t ↦ (ω t).2) = mmmLaw β μ f ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 := by
  simpa only [fmmLaw_apply, mmmLaw_apply] using
    fmm_le_mmm_coupling_of_popDom β μ (popDom_refl [(f, false)])

/-- Initial-fitness monotonicity coupling for `MMM` when `x ≤ y`. -/
theorem mmm_single_dom_coupling (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) : ∃ P : Measure (ℕ → PopState × PopState), IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = mmmLaw β μ x ∧ P.map (fun ω t ↦ (ω t).2) = mmmLaw β μ y ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  by simpa only [mmmLaw_apply] using mmm_dom_coupling β μ (popDom_singleton_le hxy)

/-- Initial-fitness monotonicity coupling for `FMM` when `x ≤ y`. -/
theorem fmm_single_dom_coupling (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) : ∃ P : Measure (ℕ → PopState × PopState), IsProbabilityMeasure P ∧
      P.map (fun ω t ↦ (ω t).1) = fmmLaw β μ x ∧ P.map (fun ω t ↦ (ω t).2) = fmmLaw β μ y ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2 :=
  by simpa only [fmmLaw_apply] using fmm_dom_coupling β μ (popDom_singleton_le hxy)

private lemma measFst : Measurable (fun (ω : ℕ → PopState × PopState) (t : ℕ) ↦ (ω t).1) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)

private lemma measSnd : Measurable (fun (ω : ℕ → PopState × PopState) (t : ℕ) ↦ (ω t).2) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_snd.comp (measurable_pi_apply _)

private lemma real_le_of_popDom_coupling {P₁ P₂ : Measure (ℕ → PopState)}
    (hc : ∃ P : Measure (ℕ → PopState × PopState), IsProbabilityMeasure P ∧ P.map (fun ω t ↦
      (ω t).1) = P₁ ∧ P.map (fun ω t ↦ (ω t).2) = P₂ ∧ ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2)
    {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    P₁.real E₁ ≤ P₂.real E₂ :=
  let ⟨_, _, h₁, h₂, hae⟩ := hc
  measureReal_le_of_coupling measFst measSnd h₁ h₂ hE₁ hE₂ (hae.mono fun _ h ↦ hmono h)

private lemma real_le_of_popDom_coupling_rev {P₁ P₂ : Measure (ℕ → PopState)}
    (hc : ∃ P : Measure (ℕ → PopState × PopState), IsProbabilityMeasure P ∧ P.map (fun ω t ↦
      (ω t).1) = P₁ ∧ P.map (fun ω t ↦ (ω t).2) = P₂ ∧ ∀ᵐ ω ∂P, ∀ t : ℕ, PopDom (ω t).1 (ω t).2)
    {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hanti : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₂ ∈ E₂ → ω₁ ∈ E₁) :
    P₂.real E₂ ≤ P₁.real E₁ :=
  let ⟨_, _, h₁, h₂, hae⟩ := hc
  measureReal_le_of_coupling measSnd measFst h₂ h₁ hE₂ hE₁ (hae.mono fun _ h ↦ hanti h)

/-- Monotone event probability comparison `FMM ≤ MMM` from `f`. -/
theorem fmmLaw_real_le_mmmLaw_of_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    (fmmLaw β μ f).real E₁ ≤ (mmmLaw β μ f).real E₂ :=
  real_le_of_popDom_coupling (fmm_le_mmm_coupling β μ f) hE₁ hE₂ hmono

/-- Monotone event probability comparison along `x ≤ y` for `MMM`. -/
theorem mmmLaw_real_le_of_le_of_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    (mmmLaw β μ x).real E₁ ≤ (mmmLaw β μ y).real E₂ :=
  real_le_of_popDom_coupling (mmm_single_dom_coupling β μ hxy) hE₁ hE₂ hmono

/-- Monotone event probability comparison along `x ≤ y` for `FMM`. -/
theorem fmmLaw_real_le_of_le_of_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁)
    (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    (fmmLaw β μ x).real E₁ ≤ (fmmLaw β μ y).real E₂ :=
  real_le_of_popDom_coupling (fmm_single_dom_coupling β μ hxy) hE₁ hE₂ hmono

/-- Monotone event probability comparison from `mmmLaw β μ f` to `markovChainLaw (dirac s)`. -/
theorem mmmLaw_real_le_markovChainLaw_of_popDom_of_mono (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) {s : PopState} (hdom : PopDom [(f, false)] s)
    {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    (mmmLaw β μ f).real E₁ ≤ (markovChainLaw (Measure.dirac s) (mmmStepKernel β μ)).real E₂ :=
  mmmLaw_apply β μ f ▸ real_le_of_popDom_coupling (mmm_dom_coupling β μ hdom) hE₁ hE₂ hmono

/-- Monotone event probability comparison from `fmmLaw β μ f` to `markovChainLaw (dirac s)`. -/
theorem fmmLaw_real_le_markovChainLaw_of_popDom_of_mono (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) {s : PopState} (hdom : PopDom [(f, false)] s)
    {E₁ E₂ : Set (ℕ → PopState)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hmono : ∀ {ω₁ ω₂ : ℕ → PopState}, (∀ t : ℕ, PopDom (ω₁ t) (ω₂ t)) → ω₁ ∈ E₁ → ω₂ ∈ E₂) :
    (fmmLaw β μ f).real E₁ ≤ (markovChainLaw (Measure.dirac s) (fmmStepKernel β μ)).real E₂ :=
  fmmLaw_apply β μ f ▸ real_le_of_popDom_coupling (fmm_dom_coupling β μ hdom) hE₁ hE₂ hmono

private lemma ms_pop_set (S : ℕ → Set ℝ) (hS : ∀ t, MeasurableSet (S t)) :
    MeasurableSet {ω : ℕ → PopState | ∀ t ≥ 1, (popSize (ω t) : ℝ) ∈ S t} :=
  (show {ω : ℕ → PopState | ∀ t ≥ 1, (popSize (ω t) : ℝ) ∈ S t} =
      ⋂ t : {t : ℕ // 1 ≤ t}, (fun ω ↦ (popSize (ω t.1) : ℝ)) ⁻¹' S t.1 by ext; simp) ▸
    MeasurableSet.iInter fun t ↦ (Measurable.of_discrete.comp
      (measurable_popSize.comp (measurable_pi_apply t.1))) (hS t.1)

/-- Lower-envelope domination `FMM ≤ MMM`. -/
theorem fmmLaw_real_forall_ge_le_mmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) (a : ℕ → ℝ) :
    (fmmLaw β μ f).real {ω | ∀ t ≥ 1, a t ≤ (popSize (ω t) : ℝ)} ≤
      (mmmLaw β μ f).real {ω | ∀ t ≥ 1, a t ≤ (popSize (ω t) : ℝ)} :=
  fmmLaw_real_le_mmmLaw_of_mono β μ f (ms_pop_set _ fun _ ↦ measurableSet_Ici)
    (ms_pop_set _ fun _ ↦ measurableSet_Ici)
    fun hd h t ht ↦ (h t ht).trans (Nat.cast_le.mpr (popSize_le_of_popDom (hd t)))

/-- Upper-envelope domination `FMM ≤ MMM`. -/
theorem mmmLaw_real_forall_le_le_fmmLaw (β : unitInterval) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (f : ℝ) (b : ℕ → ℝ) :
    (mmmLaw β μ f).real {ω | ∀ t ≥ 1, (popSize (ω t) : ℝ) ≤ b t} ≤
      (fmmLaw β μ f).real {ω | ∀ t ≥ 1, (popSize (ω t) : ℝ) ≤ b t} :=
  real_le_of_popDom_coupling_rev (fmm_le_mmm_coupling β μ f)
    (ms_pop_set _ fun _ ↦ measurableSet_Iic) (ms_pop_set _ fun _ ↦ measurableSet_Iic)
    fun hd h t ht ↦ (Nat.cast_le.mpr (popSize_le_of_popDom (hd t))).trans (h t ht)

/-- Upper-envelope monotonicity in initial fitness for `MMM`. -/
theorem mmmLaw_real_forall_le_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) (b : ℕ → ℝ) : (mmmLaw β μ y).real {ω | ∀ t ≥ 1,
      (popSize (ω t) : ℝ) ≤ b t} ≤ (mmmLaw β μ x).real {ω | ∀ t ≥ 1, (popSize (ω t) : ℝ) ≤ b t} :=
  real_le_of_popDom_coupling_rev (mmm_single_dom_coupling β μ hxy)
    (ms_pop_set _ fun _ ↦ measurableSet_Iic) (ms_pop_set _ fun _ ↦ measurableSet_Iic)
    fun hd h t ht ↦ (Nat.cast_le.mpr (popSize_le_of_popDom (hd t))).trans (h t ht)

/-- Lower-envelope monotonicity in initial fitness for `MMM`. -/
theorem mmmLaw_real_forall_ge_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) (a : ℕ → ℝ) : (mmmLaw β μ x).real {ω | ∀ t ≥ 1,
      a t ≤ (popSize (ω t) : ℝ)} ≤ (mmmLaw β μ y).real {ω | ∀ t ≥ 1, a t ≤ (popSize (ω t) : ℝ)} :=
  mmmLaw_real_le_of_le_of_mono β μ hxy (ms_pop_set _ fun _ ↦ measurableSet_Ici)
    (ms_pop_set _ fun _ ↦ measurableSet_Ici)
    fun hd h t ht ↦ (h t ht).trans (Nat.cast_le.mpr (popSize_le_of_popDom (hd t)))

/-- Survival probability of `FMM` is at most that of `MMM`. -/
theorem fmmLaw_real_survival_le_mmmLaw (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ) : (fmmLaw β μ f).real survivalEvent ≤ (mmmLaw β μ f).real survivalEvent :=
  fmmLaw_real_le_mmmLaw_of_mono β μ f measurableSet_survivalEvent measurableSet_survivalEvent
    fun hd h ↦ (mem_survivalEvent_iff _).mpr fun t ↦
      lt_of_lt_of_le ((mem_survivalEvent_iff _).mp h t) (popSize_le_of_popDom (hd t))

/-- Survival probability of `MMM` is monotone in initial fitness `x ≤ y`. -/
theorem mmmLaw_real_survival_mono (β : unitInterval) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x y : ℝ} (hxy : x ≤ y) :
    (mmmLaw β μ x).real survivalEvent ≤ (mmmLaw β μ y).real survivalEvent :=
  mmmLaw_real_le_of_le_of_mono β μ hxy measurableSet_survivalEvent measurableSet_survivalEvent
    fun hd h ↦ (mem_survivalEvent_iff _).mpr fun t ↦
      lt_of_lt_of_le ((mem_survivalEvent_iff _).mp h t) (popSize_le_of_popDom (hd t))

end CouplingTheorems

/-! ### 3. Step-Lintegral Galton–Watson Envelope and `Th:nonmut` -/

section StepLintegralAndNonmut

/-- Invariance of a measurable set `inv` propagates across all inhomogeneous marginals. -/
theorem inhomMarginal_compl_eq_zero {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (κ : ℕ → Kernel X X) {inv : Set X} (hinv : MeasurableSet inv)
    (hinv0 : μ₀ invᶜ = 0) (hinv_step : ∀ t, ∀ x ∈ inv, κ t x invᶜ = 0) (t : ℕ) :
    (inhomMarginal μ₀ κ t) invᶜ = 0 := by
  induction t with
  | zero => simpa only [inhomMarginal_zero] using hinv0
  | succ t ih =>
    rw [inhomMarginal_succ, Measure.bind_apply hinv.compl (Kernel.aemeasurable _),
      lintegral_congr_ae ((ae_iff.mpr ih).mono fun x hx ↦ hinv_step t x hx), lintegral_zero]

/-- Stepwise `lintegral` upper bound `∫⁻ Z ∂(κ t x) ≤ ofReal N * Z x` on `inv` propagates to
`∫⁻ Z ∂(inhomMarginal μ₀ κ t) ≤ ofReal (K₀ * N ^ t)`. -/
theorem lintegral_inhomMarginal_le_of_step_le {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) (κ : ℕ → Kernel X X) (Z : X → ℕ) (hZ : Measurable Z) {inv : Set X}
    (hinv : MeasurableSet inv) (hinv0 : μ₀ invᶜ = 0) (hinv_step : ∀ t, ∀ x ∈ inv, κ t x invᶜ = 0)
    {N K₀ : ℝ} (hN : 0 ≤ N) (h0 : ∫⁻ x, (Z x : ℝ≥0∞) ∂μ₀ ≤ ENNReal.ofReal K₀)
    (hstep : ∀ t, ∀ x ∈ inv, ∫⁻ y, (Z y : ℝ≥0∞) ∂(κ t x) ≤ ENNReal.ofReal N * (Z x : ℝ≥0∞))
    (t : ℕ) : ∫⁻ x, (Z x : ℝ≥0∞) ∂(inhomMarginal μ₀ κ t) ≤ ENNReal.ofReal (K₀ * N ^ t) := by
  have hmZ : Measurable (fun x : X ↦ (Z x : ℝ≥0∞)) := Measurable.of_discrete.comp hZ
  induction t with
  | zero => simpa only [inhomMarginal_zero, pow_zero, mul_one] using h0
  | succ t ih =>
    rw [inhomMarginal_succ, Measure.lintegral_bind (Kernel.aemeasurable _) hmZ.aemeasurable]
    refine (lintegral_mono_ae ((ae_iff.mpr (inhomMarginal_compl_eq_zero μ₀ κ hinv hinv0 hinv_step
      t)).mono fun x hx ↦ hstep t x hx)).trans <| (lintegral_const_mul _ hmZ).symm ▸
        (mul_le_mul_right ih _).trans_eq (by rw [← ENNReal.ofReal_mul hN]; congr 1; ring)

/-- General step-lintegral Galton–Watson upper-envelope bound for inhomogeneous Markov chains. -/
theorem inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (κ : ℕ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (Z : X → ℕ) (hZ : Measurable Z) (inv : Set X) (hinv : MeasurableSet inv) (hinv0 : μ₀ invᶜ = 0)
    (hinv_step : ∀ t, ∀ x ∈ inv, κ t x invᶜ = 0) {N K₀ : ℝ} (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀)
    (h0 : ∫⁻ x, (Z x : ℝ≥0∞) ∂μ₀ ≤ ENNReal.ofReal K₀) (hstep : ∀ t, ∀ x ∈ inv,
      ∫⁻ y, (Z y : ℝ≥0∞) ∂(κ t x) ≤ ENNReal.ofReal N * (Z x : ℝ≥0∞)) {B K : ℝ} (hB : 1 < B)
    (hK : 0 < K) : 1 - K₀ / (K * (B - 1)) ≤
      (inhomMarkovChainLaw μ₀ κ).real {ω | ∀ t ≥ 1, (Z (ω t) : ℝ) ≤ K * N ^ t * B ^ t} := by
  have hmZ : Measurable (fun x : X ↦ (Z x : ℝ)) := Measurable.of_discrete.comp hZ
  have hlint (t : ℕ) : ∫⁻ ω, (Z (ω t) : ℝ≥0∞) ∂(inhomMarkovChainLaw μ₀ κ) ≤
      ENNReal.ofReal (K₀ * N ^ t) := by
    have hl := lintegral_inhomMarginal_le_of_step_le μ₀ κ Z hZ hinv hinv0 hinv_step hN h0 hstep t
    rwa [← inhomMarkovChainLaw_map_eval μ₀ κ t, lintegral_map (f := fun x : X ↦ (Z x : ℝ≥0∞))
      (Measurable.of_discrete.comp hZ) (measurable_pi_apply t)] at hl
  refine tdG_bound_of_integral_le (Z := fun t (ω : ℕ → X) ↦ Z (ω t))
    (fun t ↦ (hZ.comp (measurable_pi_apply t)).aemeasurable) hN hK₀ (fun t _ ↦
      ⟨(hmZ.comp (measurable_pi_apply t)).aestronglyMeasurable, by
        simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_of_nonneg (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast] using (hlint t).trans_lt ENNReal.ofReal_lt_top⟩)
    (fun t _ ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        (hmZ.comp (measurable_pi_apply t)).aestronglyMeasurable]; simp_rw [ENNReal.ofReal_natCast]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint t)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hK₀ (pow_nonneg hN t)))) hB hK

/-- Specialization of `inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le` with `inv = univ`. -/
theorem inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le_univ {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (κ : ℕ → Kernel X X) [∀ t, IsMarkovKernel (κ t)]
    (Z : X → ℕ) (hZ : Measurable Z) {N K₀ : ℝ} (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀)
    (h0 : ∫⁻ x, (Z x : ℝ≥0∞) ∂μ₀ ≤ ENNReal.ofReal K₀) (hstep : ∀ t x,
      ∫⁻ y, (Z y : ℝ≥0∞) ∂(κ t x) ≤ ENNReal.ofReal N * (Z x : ℝ≥0∞)) {B K : ℝ} (hB : 1 < B)
    (hK : 0 < K) : 1 - K₀ / (K * (B - 1)) ≤
      (inhomMarkovChainLaw μ₀ κ).real {ω | ∀ t ≥ 1, (Z (ω t) : ℝ) ≤ K * N ^ t * B ^ t} :=
  inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le μ₀ κ Z hZ Set.univ MeasurableSet.univ
    (by simp) (fun _ _ _ ↦ by simp) hN hK₀ h0 (fun t x _ ↦ hstep t x) hB hK

/-- Homogeneous Markov-chain version of `inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le`. -/
theorem markovChainLaw_tdG_bound_of_step_lintegral_le {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (κ₀ : Kernel X X) [IsMarkovKernel κ₀]
    (Z : X → ℕ) (hZ : Measurable Z) (inv : Set X) (hinv : MeasurableSet inv) (hinv0 : μ₀ invᶜ = 0)
    (hinv_step : ∀ x ∈ inv, κ₀ x invᶜ = 0) {N K₀ : ℝ} (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀)
    (h0 : ∫⁻ x, (Z x : ℝ≥0∞) ∂μ₀ ≤ ENNReal.ofReal K₀) (hstep : ∀ x ∈ inv,
      ∫⁻ y, (Z y : ℝ≥0∞) ∂(κ₀ x) ≤ ENNReal.ofReal N * (Z x : ℝ≥0∞)) {B K : ℝ} (hB : 1 < B)
    (hK : 0 < K) : 1 - K₀ / (K * (B - 1)) ≤
      (markovChainLaw μ₀ κ₀).real {ω | ∀ t ≥ 1, (Z (ω t) : ℝ) ≤ K * N ^ t * B ^ t} := by
  simpa only [inhomMarkovChainLaw_const] using
    inhomMarkovChainLaw_tdG_bound_of_step_lintegral_le μ₀ (fun _ ↦ κ₀) Z hZ inv hinv hinv0
      (fun _ ↦ hinv_step) hN hK₀ h0 (fun _ ↦ hstep) hB hK

/-- Homogeneous Markov-chain version with `inv = Set.univ`. -/
theorem markovChainLaw_tdG_bound_of_step_lintegral_le_univ {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (κ₀ : Kernel X X) [IsMarkovKernel κ₀]
    (Z : X → ℕ) (hZ : Measurable Z) {N K₀ : ℝ} (hN : 0 ≤ N) (hK₀ : 0 ≤ K₀)
    (h0 : ∫⁻ x, (Z x : ℝ≥0∞) ∂μ₀ ≤ ENNReal.ofReal K₀) (hstep : ∀ x,
      ∫⁻ y, (Z y : ℝ≥0∞) ∂(κ₀ x) ≤ ENNReal.ofReal N * (Z x : ℝ≥0∞)) {B K : ℝ} (hB : 1 < B)
    (hK : 0 < K) : 1 - K₀ / (K * (B - 1)) ≤
      (markovChainLaw μ₀ κ₀).real {ω | ∀ t ≥ 1, (Z (ω t) : ℝ) ≤ K * N ^ t * B ^ t} :=
  markovChainLaw_tdG_bound_of_step_lintegral_le μ₀ κ₀ Z hZ Set.univ MeasurableSet.univ
    (by simp) (fun _ _ ↦ by simp) hN hK₀ h0 (fun x _ ↦ hstep x) hB hK

/-- Deterministic assembly of non-mutated offspring lists from per-parent offspring counts `m`. -/
def nonMutStepFn {n : ℕ} (g : Fin n → ℝ) (m : Fin n → ℕ) : List ℝ :=
  (List.finRange n).flatMap fun i ↦ List.replicate (m i) (g i)

/-- Definitional unfolding of `nonMutStepFn`. -/
theorem nonMutStepFn_def {n : ℕ} : @nonMutStepFn n =
    fun g m ↦ (List.finRange n).flatMap fun i ↦ List.replicate (m i) (g i) := by rfl

/-- Pointwise evaluation of `nonMutStepFn`. -/
@[simp, grind =] theorem nonMutStepFn_apply {n : ℕ} (g : Fin n → ℝ) (m : Fin n → ℕ) :
    nonMutStepFn g m = (List.finRange n).flatMap fun i ↦ List.replicate (m i) (g i) := by rfl

/-- Total offspring count after one step of `nonMutStepFn` equals `∑ i, m i`. -/
theorem length_nonMutStepFn {n : ℕ} (g : Fin n → ℝ) (m : Fin n → ℕ) :
    (nonMutStepFn g m).length = ∑ i : Fin n, m i := by
  rw [nonMutStepFn_apply, List.length_flatMap]; simp [← List.ofFn_eq_map, List.sum_ofFn]

/-- Every fitness in `nonMutStepFn g m` comes from `g i` for some parent `i`. -/
theorem mem_nonMutStepFn {n : ℕ} {g : Fin n → ℝ} {m : Fin n → ℕ} {x : ℝ}
    (hx : x ∈ nonMutStepFn g m) : ∃ i : Fin n, x = g i := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp (nonMutStepFn_apply g m ▸ hx)
  exact ⟨i, (List.mem_replicate.mp hi).2⟩

private lemma measurable_nonMutStepFn (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℕ) ↦ nonMutStepFn p.1 p.2) :=
  measurable_from_prod_countable_left fun m ↦ (funext fun g ↦ by
      simp [nonMutStepFn_apply, List.ofFn_const] : (fun g : Fin n → ℝ ↦ nonMutStepFn g m) =
      fun g ↦ (List.finRange n).flatMap fun i ↦ List.ofFn fun _ : Fin (m i) ↦ g i) ▸
    measurable_flatMap_ofFn (X := Fin n → ℝ) m (fun i _ g ↦ g i) fun i _ ↦ measurable_pi_apply i

/-- One-step Markov kernel for the non-mutated offspring process on `List ℝ`. -/
def nonMutStepKernel (β : unitInterval) : Kernel (List ℝ) (List ℝ) where
  toFun s := (Measure.pi fun i : Fin s.length ↦
      poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * s[i]))).map
    (nonMutStepFn fun i : Fin s.length ↦ s[i])
  measurable' := TauCeti.measurable_from_list_iff.mpr fun n ↦ by
    let ck : Kernel (Fin n → ℝ) (Fin n → ℕ) :=
      ⟨fun g ↦ Measure.pi fun i ↦ poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * g i)),
        TauCeti.Probability.measurable_pi_poissonMeasure.comp (measurable_pi_iff.mpr fun i ↦
          (measurable_const.mul (measurable_pi_apply i)).real_toNNReal)⟩
    have : IsMarkovKernel ck := ⟨fun _ ↦ by dsimp [ck]; infer_instance⟩
    convert ((Kernel.id ×ₖ ck).map fun p : (Fin n → ℝ) × (Fin n → ℕ) ↦
      nonMutStepFn p.1 p.2).measurable using 1; ext g : 1
    rw [ofFn_apply_eq (fun m f ↦ (Measure.pi fun i : Fin m ↦
          poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * f i))).map (nonMutStepFn f)) g,
      Kernel.map_apply _ (measurable_nonMutStepFn _), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_map (measurable_nonMutStepFn _) measurable_prodMk_left]; rfl

/-- Definitional unfolding of `nonMutStepKernel`. -/
theorem nonMutStepKernel_def (β : unitInterval) : ⇑(nonMutStepKernel β) = fun s : List ℝ ↦
    (Measure.pi fun i : Fin s.length ↦ poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * s[i]))).map
      (nonMutStepFn fun i : Fin s.length ↦ s[i]) := by rfl

/-- Pointwise evaluation of `nonMutStepKernel`. -/
@[simp, grind =] theorem nonMutStepKernel_apply (β : unitInterval) (s : List ℝ) :
    nonMutStepKernel β s = (Measure.pi fun i : Fin s.length ↦
        poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * s[i]))).map
      (nonMutStepFn fun i : Fin s.length ↦ s[i]) := by rfl

/-- `nonMutStepKernel β` is a Markov kernel. -/
instance instIsMarkovKernelNonMutStepKernel (β : unitInterval) :
    IsMarkovKernel (nonMutStepKernel β) :=
  ⟨fun s ↦ by rw [nonMutStepKernel_apply]; exact instIsProbabilityMeasureMap⟩

/-- Exact equality between `nonMutStepKernel β s` and independent Bernoulli thinning of
`Po(Real.toNNReal s[i])` offspring per parent. -/
theorem nonMutStepKernel_eq_thinned_pi (β : unitInterval) (s : List ℝ) : nonMutStepKernel β s =
    (Measure.pi fun i : Fin s.length ↦ (poissonMeasure (Real.toNNReal s[i])).prod
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false β)).map
      (fun z ↦ nonMutStepFn (fun i : Fin s.length ↦ s[i])
        (fun i ↦ ((Finset.range (z i).1).filter fun j ↦ (z i).2 j = false).card)) := by
  let cnt (b : Bool) (z : ℕ × (ℕ → Bool)) : ℕ :=
    ((Finset.range z.1).filter fun j ↦ z.2 j = b).card
  have hm_cnt (b : Bool) : Measurable (cnt b) := measurable_from_prod_countable_right fun k ↦ by
    simp_rw [cnt, Finset.card_filter]; exact Finset.measurable_sum (Finset.range k) fun j _ ↦
      Measurable.ite ((measurableSet_singleton b).preimage (measurable_pi_apply j))
        measurable_const measurable_const
  have hthin (i : Fin s.length) : ((poissonMeasure (Real.toNNReal s[i])).prod
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false β)).map (cnt false) =
        poissonMeasure (Real.toNNReal ((1 - (β : ℝ)) * s[i])) := by
    rw [show cnt false = Prod.fst ∘ (fun z ↦ (cnt false z, cnt true z)) from rfl,
      ← Measure.map_map measurable_fst ((hm_cnt false).prodMk (hm_cnt true)),
      bernoulliThinning_poissonMeasure, show (Measure.prod _ _).map Prod.fst = _ from
        Measure.fst_prod]
    congr 1; apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_sub (by exact_mod_cast β.2.2), NNReal.coe_one,
      unitInterval.coe_toNNReal, Real.coe_toNNReal', Real.coe_toNNReal',
      mul_max_of_nonneg _ _ (sub_nonneg.mpr β.2.2), mul_zero]
  rw [show (fun z : Fin s.length → ℕ × (ℕ → Bool) ↦ nonMutStepFn (fun i : Fin s.length ↦ s[i])
        (fun i ↦ cnt false (z i))) = nonMutStepFn (fun i : Fin s.length ↦ s[i]) ∘
      (fun z i ↦ cnt false (z i)) from rfl, ← Measure.map_map Measurable.of_discrete
      (measurable_pi_iff.mpr fun i ↦ (hm_cnt false).comp (measurable_pi_apply i) :
        Measurable fun z : Fin s.length → ℕ × (ℕ → Bool) ↦ fun i ↦ cnt false (z i)),
    (Measure.pi_map_pi fun _ : Fin s.length ↦ (hm_cnt false).aemeasurable).trans
      (congrArg Measure.pi (funext hthin))]; rfl

/-- One-step `lintegral` bound for `List.length` under `nonMutStepKernel β s`. -/
theorem nonMutStepKernel_lintegral_length_le (β : unitInterval) {b : ℝ} (hb : 0 ≤ b)
    {s : List ℝ} (hs : ∀ F ∈ s, F ≤ b) : ∫⁻ s', (s'.length : ℝ≥0∞) ∂(nonMutStepKernel β s) ≤
      ENNReal.ofReal ((1 - (β : ℝ)) * b) * (s.length : ℝ≥0∞) := by
  let r : Fin s.length → ℝ≥0 := fun i ↦ Real.toNNReal ((1 - (β : ℝ)) * s[i])
  have h1β : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  rw [nonMutStepKernel_apply, lintegral_map (f := fun s' : List ℝ ↦ (s'.length : ℝ≥0∞))
    (Measurable.of_discrete.comp TauCeti.measurable_list_length) Measurable.of_discrete]
  simp_rw [length_nonMutStepFn, Nat.cast_sum]
  rw [MeasureTheory.lintegral_finsetSum Finset.univ fun _ _ ↦ Measurable.of_discrete]
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal ((1 - (β : ℝ)) * b))
    fun i _ ↦ ?_).trans_eq (by simp [mul_comm])
  rw [(measurePreserving_eval (fun j ↦ poissonMeasure (r j)) i).lintegral_comp
    (f := (Nat.cast : ℕ → ℝ≥0∞)) Measurable.of_discrete]
  have hmean : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure (r i) = ENNReal.ofReal (r i : ℝ) := by
    simpa only [ENNReal.ofReal_natCast] using TauCeti.Probability.lintegral_ofReal_poissonMeasure
      (fun k : ℕ ↦ Nat.cast_nonneg k) (r i) (by simpa only [Nat.descFactorial_one, pow_one] using
        TauCeti.Probability.hasSum_descFactorial_poissonMeasure (r i) 1)
  exact hmean ▸ ENNReal.ofReal_le_ofReal (Real.coe_toNNReal' _ ▸ max_le
    (mul_le_mul_of_nonneg_left (hs s[i] (List.getElem_mem i.2)) h1β) (mul_nonneg h1β hb))

/-- General real-threshold version of `Th:nonmut`: upper envelope for the non-mutated offspring
chain when `s₀.length ≤ K₀` and every fitness in `s₀` is at most `b`. -/
theorem thNonmut_of_le (β : unitInterval) (s₀ : List ℝ) {K₀ K b : ℝ} (hb : 0 ≤ b) (hK₀ : 0 ≤ K₀)
    (hK : 0 < K) (hs_len : (s₀.length : ℝ) ≤ K₀) (hs_le : ∀ F ∈ s₀, F ≤ b) {B : ℝ} (hB : 1 < B) :
    1 - K₀ / (K * (B - 1)) ≤ (markovChainLaw (Measure.dirac s₀) (nonMutStepKernel β)).real
      {ω | ∀ t ≥ 1, ((ω t).length : ℝ) ≤ K * ((1 - (β : ℝ)) * b * B) ^ t} := by
  let inv : Set (List ℝ) := {s | ∀ F ∈ s, F ≤ b}
  have hinv : MeasurableSet inv := (by
    ext s; simp only [inv, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_iInter]
    exact ⟨fun hs ↦ ⟨_, fun i ↦ s[i], fun i ↦ hs _ (List.getElem_mem _), List.ofFn_getElem⟩,
      fun ⟨_, _, hg, h⟩ _ hF ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp (h ▸ hF); hi ▸ hg i⟩ :
      inv = ⋃ n : ℕ, List.ofFn '' ⋂ i : Fin n, {g : Fin n → ℝ | g i ≤ b}) ▸
    MeasurableSet.iUnion fun n ↦ (measurableEmbedding_listOfFn n).measurableSet_image.mpr
      (MeasurableSet.iInter fun i ↦ measurableSet_le (measurable_pi_apply i) measurable_const)
  have hinv0 : (Measure.dirac s₀) invᶜ = 0 := by
    rw [Measure.dirac_apply' _ hinv.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hs_le)]
  have hinv_step : ∀ s ∈ inv, (nonMutStepKernel β s) invᶜ = 0 := fun s hs ↦ by
    rw [nonMutStepKernel_apply, Measure.map_apply Measurable.of_discrete hinv.compl,
      show nonMutStepFn (fun i : Fin s.length ↦ s[i]) ⁻¹' invᶜ = ∅ by
        ext m; simp only [Set.mem_preimage, Set.mem_compl_iff, inv, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_not]
        exact fun _ hF ↦ let ⟨i, hi⟩ := mem_nonMutStepFn hF; hi ▸ hs s[i] (List.getElem_mem i.2),
      measure_empty]
  have h0 : ∫⁻ s, (s.length : ℝ≥0∞) ∂Measure.dirac s₀ ≤ ENNReal.ofReal K₀ := by
    rw [lintegral_dirac' _ (f := fun s : List ℝ ↦ (s.length : ℝ≥0∞))
      (Measurable.of_discrete.comp TauCeti.measurable_list_length), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hs_len
  refine (markovChainLaw_tdG_bound_of_step_lintegral_le (Measure.dirac s₀) (nonMutStepKernel β)
    List.length TauCeti.measurable_list_length inv hinv hinv0 hinv_step
    (mul_nonneg (sub_nonneg.mpr β.2.2) hb) hK₀ h0
    (fun _ hs ↦ nonMutStepKernel_lintegral_length_le β hb hs) hB hK).trans_eq
    (congrArg (Measure.real _) (by ext; simp only [Set.mem_ofPred_eq, mul_pow, ← mul_assoc]))

/-- `Th:nonmut`: the number of non-mutated descendants at generation `t` of at most `K`
individuals with fitness at most `b ≥ 0` satisfies `(ω t).length ≤ K * ((1 - β) * b * B) ^ t`
simultaneously for all `t ≥ 1` with probability at least `1 - 1 / (B - 1)`. -/
theorem thNonmut (β : unitInterval) (s₀ : List ℝ) (K : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hs_len : s₀.length ≤ K) (hs_le : ∀ F ∈ s₀, F ≤ b) {B : ℝ} (hB : 1 < B) (hK : 0 < K) :
    1 - 1 / (B - 1) ≤ (markovChainLaw (Measure.dirac s₀) (nonMutStepKernel β)).real
      {ω | ∀ t ≥ 1, ((ω t).length : ℝ) ≤ (K : ℝ) * ((1 - (β : ℝ)) * b * B) ^ t} := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h := thNonmut_of_le β s₀ hb hK_pos.le hK_pos (Nat.cast_le.mpr hs_len) hs_le hB
  rwa [show (K : ℝ) / ((K : ℝ) * (B - 1)) = 1 / (B - 1) by field_simp [hK_pos.ne']] at h

end StepLintegralAndNonmut

end Papers.arxiv_2212_02631
