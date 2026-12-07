module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.NeutsKernel
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Section 5: Bernoulli Survivor Sequence, Renewal Patterns, and Compound Influx Law

This module constructs the canonical joint law `berSeqLaw` for the environment and Bernoulli
survivor sequence `(β, (ξ_j)_{j ≥ 0})` (`main.tex:592`), develops the finite-prefix renewal-pattern
and block-sum independence machinery (`main.tex:588-615`), and proves that the compound influx
variables `(neutsCompoundZ G Z (n + 1))_{n ≥ 0}` are i.i.d. with law
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ`
(`hasLaw_neutsCompoundZ`, `iIndepFun_neutsCompoundZ`, `main.tex:612`) of Fontes, Machado, and
Schinazi (`arXiv:2211.14193v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Bernoulli survivor sequence law (`main.tex:592`) -/

private lemma measurable_berInd (b : ℝ) :
    Measurable (fun u : ℝ ↦ if u ≤ b then (1 : ℕ) else 0) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Canonical joint law on `unitInterval × (ℕ → ℕ)` of `(β, (ξ_j)_{j ≥ 0})` where `β ~ νβ` and
given `β = b`, `(ξ_j)` are i.i.d. `Ber(1, 0, b)` (`main.tex:592`). -/
noncomputable def berSeqLaw (νβ : Measure unitInterval) : Measure (unitInterval × (ℕ → ℕ)) :=
  (νβ.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1))).map
    (fun p : unitInterval × (ℕ → ℝ) ↦ (p.1, fun j ↦ if p.2 j ≤ (p.1 : ℝ) then 1 else 0))

/-- Definitional unfolding of `berSeqLaw`. -/
theorem berSeqLaw_def (νβ : Measure unitInterval) :
    berSeqLaw νβ = (νβ.prod (Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1))).map
      (fun p : unitInterval × (ℕ → ℝ) ↦ (p.1, fun j ↦ if p.2 j ≤ (p.1 : ℝ) then 1 else 0)) := by
  rfl

private lemma measurable_evalBer : Measurable (fun p : unitInterval × (ℕ → ℝ) ↦
    (p.1, fun j ↦ if p.2 j ≤ (p.1 : ℝ) then (1 : ℕ) else 0)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦ Measurable.ite (measurableSet_le
    ((measurable_pi_apply j).comp measurable_snd) (measurable_subtype_coe.comp measurable_fst))
    measurable_const measurable_const)

/-- For `[IsProbabilityMeasure νβ]`, `berSeqLaw νβ` is a probability measure. -/
instance instIsProbabilityMeasureBerSeqLaw (νβ : Measure unitInterval) [IsProbabilityMeasure νβ] :
    IsProbabilityMeasure (berSeqLaw νβ) :=
  ⟨by rw [berSeqLaw_def, Measure.map_apply measurable_evalBer MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- First-coordinate marginal of `berSeqLaw νβ` is `νβ`. -/
@[simp]
theorem berSeqLaw_map_fst (νβ : Measure unitInterval) : (berSeqLaw νβ).map Prod.fst = νβ := by
  rw [berSeqLaw_def, Measure.map_map measurable_fst measurable_evalBer, show Prod.fst ∘ (fun p :
      unitInterval × (ℕ → ℝ) ↦ (p.1, fun j ↦ if p.2 j ≤ (p.1 : ℝ) then (1 : ℕ) else 0)) = Prod.fst
      from rfl, Measure.map_fst_prod, measure_univ, one_smul]

private lemma uniformMeasure_zero_one_map_bernoulli (b : unitInterval) :
    (uniformMeasure (0 : ℝ) 1).map (fun u : ℝ ↦ if u ≤ (b : ℝ) then (1 : ℕ) else 0) =
      bernoulliMeasure (1 : ℕ) 0 b := by
  let f : ℝ → ℕ := fun u ↦ if u ≤ (b : ℝ) then 1 else 0
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [measureReal_def, Measure.map_apply (measurable_berInd b) (measurableSet_singleton k),
    bernoulliMeasure_real_apply b (measurableSet_singleton k)]
  rcases eq_or_ne k 1 with rfl | hk1
  · have hpre : f ⁻¹' {1} = Set.Iic (b : ℝ) := by ext u; simp [f]
    have hinter : Set.Iic (b : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (b : ℝ) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, ⟨h.1, h.2.trans (unitInterval.le_one b)⟩⟩⟩
    change (uniformMeasure (0 : ℝ) 1 (f ⁻¹' {1})).toReal = _
    rw [hpre, uniformMeasure_apply, hinter, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (unitInterval.nonneg b)]
    simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hpre : f ⁻¹' {0} = Set.Ioi (b : ℝ) := by ext u; simp [f]
      have hinter : Set.Ioi (b : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (b : ℝ) 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
          fun h ↦ ⟨h.1, ⟨(unitInterval.nonneg b).trans_lt h.1, h.2⟩⟩⟩
      change (uniformMeasure (0 : ℝ) 1 (f ⁻¹' {0})).toReal = _
      rw [hpre, uniformMeasure_apply, hinter, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one b))]
      simp
    · have hpre : f ⁻¹' {k} = ∅ := by
        ext u; simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        split_ifs <;> [exact hk1.symm; exact hk0.symm]
      change (uniformMeasure (0 : ℝ) 1 (f ⁻¹' {k})).toReal = _
      rw [hpre, measure_empty, ENNReal.toReal_zero]
      simp [eq_comm, hk1, hk0]

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, (∑ j : Fin n, f j.1) = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, sum_fin_eq_sum_range f n]

private lemma infinitePi_unitUniform_map_sum_berInd (b : unitInterval) (x : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1)).map
      (fun u : ℕ → ℝ ↦ ∑ j ∈ Finset.range x, if u j ≤ (b : ℝ) then (1 : ℕ) else 0) =
      binomial x b := by
  let μU := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1)
  let f : (ℕ → ℝ) → ℕ :=
    fun u ↦ ∑ j ∈ Finset.range x, if u j ≤ (b : ℝ) then (1 : ℕ) else 0
  have hind : iIndepFun (fun (j : Fin x) (u : ℕ → ℝ) ↦ if u j.1 ≤ (b : ℝ) then (1 : ℕ) else 0)
      μU :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure (0 : ℝ) 1)
      (X := fun _ u ↦ if u ≤ (b : ℝ) then (1 : ℕ) else 0)
      (fun _ ↦ measurable_berInd b)).precomp (Fin.val_injective (n := x))
  have hX_law (j : Fin x) : HasLaw (fun u : ℕ → ℝ ↦ if u j.1 ≤ (b : ℝ) then (1 : ℕ) else 0)
      (bernoulliMeasure (1 : ℕ) 0 b) μU :=
    ⟨((measurable_berInd b).comp (measurable_pi_apply j.1)).aemeasurable, by
      rw [show (fun u : ℕ → ℝ ↦ if u j.1 ≤ (b : ℝ) then (1 : ℕ) else 0) =
          (fun u : ℝ ↦ if u ≤ (b : ℝ) then (1 : ℕ) else 0) ∘ (fun u : ℕ → ℝ ↦ u j.1) from rfl,
        ← Measure.map_map (measurable_berInd b) (measurable_pi_apply j.1),
        Measure.infinitePi_map_eval, uniformMeasure_zero_one_map_bernoulli]⟩
  have hbin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hX_law
  rw [Fintype.card_fin] at hbin
  have heq : (fun u : ℕ → ℝ ↦ ∑ j : Fin x, if u j.1 ≤ (b : ℝ) then (1 : ℕ) else 0) = f :=
    funext fun u ↦ sum_fin_eq_sum_range (fun j ↦ if u j ≤ (b : ℝ) then 1 else 0) x
  rw [heq] at hbin
  exact hbin.map_eq

private lemma berSeqLaw_map_sum_range_apply (νβ : Measure unitInterval)
    (x : ℕ) (s : Set ℕ) (hs : MeasurableSet s) :
    ((berSeqLaw νβ).map (fun w : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, w.2 j)) s =
      ∫⁻ b, binomial x b s ∂νβ := by
  have hg_m : Measurable (fun w : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, w.2 j) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  have hf_m (b : unitInterval) : Measurable
      (fun u : ℕ → ℝ ↦ ∑ j ∈ Finset.range x, if u j ≤ (b : ℝ) then (1 : ℕ) else 0) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_berInd b).comp (measurable_pi_apply j)
  rw [berSeqLaw_def, Measure.map_map hg_m measurable_evalBer,
    Measure.map_apply (hg_m.comp measurable_evalBer) hs,
    Measure.prod_apply ((hg_m.comp measurable_evalBer) hs)]
  refine lintegral_congr fun b ↦ ?_
  have hpre : Prod.mk b ⁻¹' (((fun w : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, w.2 j) ∘
      fun p : unitInterval × (ℕ → ℝ) ↦
        (p.1, fun j ↦ if p.2 j ≤ (p.1 : ℝ) then (1 : ℕ) else 0)) ⁻¹' s) =
      (fun u : ℕ → ℝ ↦ ∑ j ∈ Finset.range x, if u j ≤ (b : ℝ) then (1 : ℕ) else 0) ⁻¹' s := rfl
  rw [hpre, ← Measure.map_apply (hf_m b) hs, infinitePi_unitUniform_map_sum_berInd b x]

private lemma bind_binomial_apply (νβ : Measure unitInterval) (x : ℕ) (s : Set ℕ)
    (hs : MeasurableSet s) :
    (νβ.bind (fun b ↦ binomial x b)) s = ∫⁻ b, binomial x b s ∂νβ :=
  Measure.bind_apply hs
    (measurable_binomial.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- Pushforward of `berSeqLaw νβ` under the `x`-survivor sum `∑_{j < x} w.2 j` is
`νβ.bind (fun b ↦ binomial x b)`. -/
theorem berSeqLaw_map_sum_range (νβ : Measure unitInterval) (x : ℕ) :
    (berSeqLaw νβ).map (fun w : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, w.2 j) =
      νβ.bind (fun b ↦ binomial x b) := by
  ext s hs
  exact (berSeqLaw_map_sum_range_apply νβ x s hs).trans (bind_binomial_apply νβ x s hs).symm

/-- If `(β t, (ξ t j)_{j ≥ 0})` has law `berSeqLaw νβ`, then `∑_{j < x} ξ t j` has mixed binomial
law `νβ.bind (fun b ↦ binomial x b)`. -/
theorem hasLaw_berSeq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {νβ : Measure unitInterval} {β : ℕ → Ω → unitInterval}
    {ξ : ℕ → ℕ → Ω → ℕ} {t : ℕ}
    (hW : HasLaw (fun ω ↦ (β t ω, fun j ↦ ξ t j ω)) (berSeqLaw νβ) P) (x : ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range x, ξ t j ω) (νβ.bind fun b ↦ binomial x b) P := by
  have hm : Measurable (fun u : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, u.2 j) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  exact HasLaw.comp (Y := fun u : unitInterval × (ℕ → ℕ) ↦ ∑ j ∈ Finset.range x, u.2 j)
    ⟨hm.aemeasurable, berSeqLaw_map_sum_range νβ x⟩ hW

/-! ### Shared prefix, renewal-pattern, and block-sum helpers -/

/-- Measurability of finite universal conjunctions over `Fin m`. -/
theorem measurableSet_forall_fin {α : Type*} [MeasurableSpace α] {m : ℕ}
    {P : Fin m → α → Prop} (h : ∀ i, MeasurableSet {a | P i a}) :
    MeasurableSet {a | ∀ i, P i a} :=
  (show {a | ∀ i, P i a} = ⋂ i, {a | P i a} by ext; simp) ▸ MeasurableSet.iInter h

/-- Pairwise disjointness of subsets contained in distinct fibers of a function `f : Ω → ι`. -/
theorem pairwise_disjoint_fiber {Ω ι : Type*} (f : Ω → ι) {C : ι → Set Ω}
    (h : ∀ x ω, ω ∈ C x → f ω = x) : Pairwise (Function.onFun Disjoint C) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ((h _ ω h₁).symm.trans (h _ ω h₂))

/-- Measurability of `ω ↦ H (G' ω) ω` for `ℕ`-indexed measurable maps `H m`. -/
theorem measurable_select_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {G' : Ω → ℕ} (hG' : Measurable G') (H : ℕ → Ω → α) (hH : ∀ m, Measurable (H m)) :
    Measurable (fun ω ↦ H (G' ω) ω) := fun s hs ↦
  (show (fun ω ↦ H (G' ω) ω) ⁻¹' s = ⋃ m : ℕ, (G' ⁻¹' {m}) ∩ (H m ⁻¹' s) by ext ω; simp) ▸
    MeasurableSet.iUnion fun m ↦ (hG' (measurableSet_singleton m)).inter (hH m hs)

/-- Measurability of `neutsRenewalTime G k`. -/
theorem measurable_neutsRenewalTime {Ω : Type*} [MeasurableSpace Ω] {G : ℕ → Ω → ℕ}
    (hG_meas : ∀ i, Measurable (G i)) (k : ℕ) : Measurable (neutsRenewalTime G k) := by
  rw [show neutsRenewalTime G k = fun ω ↦ ∑ i ∈ Finset.Icc 1 k, G i ω from
    funext (neutsRenewalTime_def G k)]
  exact Finset.measurable_sum _ fun i _ ↦ hG_meas i

/-- Measurability of `neutsCompoundZ G Z n`. -/
theorem measurable_neutsCompoundZ {Ω : Type*} [MeasurableSpace Ω] {G Z : ℕ → Ω → ℕ}
    (hG_meas : ∀ i, Measurable (G i)) (hZ_meas : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable (neutsCompoundZ G Z n) := by
  rw [show neutsCompoundZ G Z n = fun ω ↦
      ∑ k ∈ Finset.Icc (neutsRenewalTime G (n - 1) ω + 1) (neutsRenewalTime G n ω - 1), Z k ω
    from funext (neutsCompoundZ_def G Z n)]
  exact measurable_select_nat ((measurable_neutsRenewalTime hG_meas (n - 1)).add measurable_const)
    (fun a ω ↦ ∑ k ∈ Finset.Icc a (neutsRenewalTime G n ω - 1), Z k ω) fun a ↦
    measurable_select_nat ((measurable_neutsRenewalTime hG_meas n).sub measurable_const)
      (fun b ω ↦ ∑ k ∈ Finset.Icc a b, Z k ω) fun _ ↦ Finset.measurable_sum _ fun k _ ↦ hZ_meas k

/-- Measurability of the shifted sequence `ω ↦ (fun i ↦ F (i + 1) ω)`. -/
theorem measurable_natSeq {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℕ}
    (hF : ∀ i, Measurable (F i)) : Measurable (fun ω i ↦ F (i + 1) ω) :=
  measurable_pi_iff.mpr fun i ↦ hF (i + 1)

/-- Measurability of the environment-survivor sequence
`ω ↦ (fun t ↦ (β t ω, fun j ↦ ξ t j ω))`. -/
theorem measurable_berSeq {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Ω → unitInterval}
    {ξ : ℕ → ℕ → Ω → ℕ} (hβ : ∀ t, Measurable (β t)) (hξ : ∀ t j, Measurable (ξ t j)) :
    Measurable (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) :=
  measurable_pi_iff.mpr fun t ↦ (hβ t).prodMk (measurable_pi_iff.mpr fun j ↦ hξ t j)

/-- Interchange of `ENNReal` summation over `Fin m → ℕ` and product over `Fin m`. -/
theorem ennreal_tsum_pi_prod : ∀ (m : ℕ) (F : Fin m → ℕ → ℝ≥0∞),
    (∑' g : Fin m → ℕ, ∏ i : Fin m, F i (g i)) = ∏ i : Fin m, ∑' d : ℕ, F i d
  | 0, _ => by simp
  | m + 1, F => by
    rw [← Equiv.tsum_eq (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ ℕ))
      (fun g ↦ ∏ i : Fin (m + 1), F i (g i)), tsum_prod']
    have hstep : ∀ (b : ℕ) (a : Fin m → ℕ),
        (∏ i : Fin (m + 1), F i (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ ℕ) (b, a) i)) =
          (∏ j : Fin m, F j.castSucc (a j)) * F (Fin.last m) b := by
      intro b a
      rw [Fin.prod_univ_castSucc, Fin.snocEquiv_apply, Fin.snoc_last]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fin.snoc_castSucc]
    simp_rw [hstep, ENNReal.tsum_mul_right, ennreal_tsum_pi_prod m (fun j ↦ F j.castSucc),
      ENNReal.tsum_mul_left, Fin.prod_univ_castSucc]

/-- Product over `Fin n` rewritten as a product over `Finset.range n`. -/
theorem prod_fin_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, (∏ j : Fin n, f j.1) = ∏ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [Fin.prod_univ_castSucc, Finset.prod_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last, prod_fin_eq_prod_range f n]

/-- Factorization of finite intersections `⋂ i : Fin m, X i.1 ⁻¹' S i` under `iIndepFun`. -/
theorem measure_iIndep_all_fin {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} (hX : iIndepFun X P) {m : ℕ} {S : Fin m → Set α}
    (hS : ∀ i, MeasurableSet (S i)) :
    P (⋂ i : Fin m, X i.1 ⁻¹' S i) = ∏ i : Fin m, P (X i.1 ⁻¹' S i) := by
  simpa using (hX.precomp Fin.val_injective).measure_inter_preimage_eq_mul Finset.univ
    fun i _ ↦ hS i

private lemma measure_biInter_finset_sum_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P) :
    ∀ (m : ℕ) (S : Fin m → Finset ℕ), Pairwise (Function.onFun Disjoint S) →
      ∀ (sets : Fin m → Set ℕ), P (⋂ i : Fin m, (fun ω ↦ ∑ k ∈ S i, Z k ω) ⁻¹' sets i) =
        ∏ i : Fin m, P ((fun ω ↦ ∑ k ∈ S i, Z k ω) ⁻¹' sets i)
  | 0, _, _, _ => by have := hZ_indep.isProbabilityMeasure; simp
  | m + 1, S, hS, sets => by
    let T : Finset ℕ := Finset.univ.biUnion fun j : Fin m ↦ S j.castSucc
    have hdisj : Disjoint T (S (Fin.last m)) := Finset.disjoint_left.mpr fun k hkT hkL ↦ by
      obtain ⟨j, _, hkj⟩ := Finset.mem_biUnion.mp hkT
      exact Finset.disjoint_left.mp (hS (Fin.castSucc_ne_last j)) hkj hkL
    let A : Set (T → ℕ) := {v | ∀ j : Fin m, (∑ k ∈ (S j.castSucc).attach,
      v ⟨k.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, k.2⟩⟩) ∈ sets j.castSucc}
    let B : Set (S (Fin.last m) → ℕ) := {v | (∑ k : S (Fin.last m), v k) ∈ sets (Fin.last m)}
    have hpreA : (⋂ j : Fin m, (fun ω ↦ ∑ k ∈ S j.castSucc, Z k ω) ⁻¹' sets j.castSucc) =
        (fun ω (k : T) ↦ Z k.1 ω) ⁻¹' A := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, A]
      exact forall_congr' fun j ↦ by rw [Finset.sum_attach (S j.castSucc) (fun k ↦ Z k ω)]
    have hpreB : ((fun ω ↦ ∑ k ∈ S (Fin.last m), Z k ω) ⁻¹' sets (Fin.last m)) =
        (fun ω (k : S (Fin.last m)) ↦ Z k.1 ω) ⁻¹' B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
      rw [← Finset.sum_coe_sort (S (Fin.last m)) (fun k ↦ Z k ω)]
    have hsplit : (⋂ i : Fin (m + 1), (fun ω ↦ ∑ k ∈ S i, Z k ω) ⁻¹' sets i) =
        (⋂ j : Fin m, (fun ω ↦ ∑ k ∈ S j.castSucc, Z k ω) ⁻¹' sets j.castSucc) ∩
          ((fun ω ↦ ∑ k ∈ S (Fin.last m), Z k ω) ⁻¹' sets (Fin.last m)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨fun j ↦ h j.castSucc, h (Fin.last m)⟩,
        fun h i ↦ Fin.lastCases h.2 h.1 i⟩
    have hA_m : MeasurableSet A := measurableSet_forall_fin fun j ↦
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply
        (⟨k.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, k.2⟩⟩ : T))
        MeasurableSet.of_discrete
    have hB_m : MeasurableSet B :=
      (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) MeasurableSet.of_discrete
    rw [hsplit, hpreA, hpreB, (hZ_indep.indepFun_finset T (S (Fin.last m)) hdisj
        hZ_meas).measure_inter_preimage_eq_mul A B hA_m hB_m, ← hpreA, ← hpreB,
      measure_biInter_finset_sum_eq_mul hZ_meas hZ_indep m (fun j ↦ S j.castSucc)
        (fun _ _ h ↦ hS ((Fin.castSucc_injective _).ne h)) (fun j ↦ sets j.castSucc),
      Fin.prod_univ_castSucc]

/-- Deterministic renewal times associated with shifted geometric inter-arrival prefix
`g : Fin m → ℕ` (where `G_{j+1} - 1 = g j`). -/
def detRenewalTimes {m : ℕ} (g : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, if h : i - 1 < m then g ⟨i - 1, h⟩ + 1 else 1

/-- Definitional unfolding of `detRenewalTimes`. -/
theorem detRenewalTimes_def {m : ℕ} (g : Fin m → ℕ) (k : ℕ) :
    detRenewalTimes g k =
      ∑ i ∈ Finset.Icc 1 k, if h : i - 1 < m then g ⟨i - 1, h⟩ + 1 else 1 := by rfl

/-- Strict monotonicity of `detRenewalTimes g`. -/
theorem detRenewalTimes_strictMono {m : ℕ} (g : Fin m → ℕ) : StrictMono (detRenewalTimes g) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [detRenewalTimes_def, detRenewalTimes_def]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_comm]
    split_ifs <;> omega

private lemma detRenewalTimes_step {m : ℕ} (g : Fin m → ℕ) (i : Fin m) :
    detRenewalTimes g (i.1 + 1) = detRenewalTimes g i.1 + (g i + 1) := by
  rw [detRenewalTimes_def, detRenewalTimes_def]
  rw [show Finset.Icc 1 (i.1 + 1) = insert (i.1 + 1) (Finset.Icc 1 i.1) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm, dite_eq_left (by simp [i.2]),
    show (⟨i.1 + 1 - 1, by simp [i.2]⟩ : Fin m) = i from Fin.ext (by simp)]

/-- On the event `∀ j : Fin m, G (j.1 + 1) ω - 1 = g j`, `neutsRenewalTime G k ω` agrees with
`detRenewalTimes g k` for all `k ≤ m`. -/
theorem neutsRenewalTime_eq_det {Ω : Type*} {G : ℕ → Ω → ℕ}
    (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω) {m : ℕ} (g : Fin m → ℕ) {ω : Ω}
    (hω : ∀ j : Fin m, G (j.1 + 1) ω - 1 = g j) {k : ℕ} (hk : k ≤ m) :
    neutsRenewalTime G k ω = detRenewalTimes g k := by
  rw [neutsRenewalTime_def, detRenewalTimes_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj; have hjm : j - 1 < m := by omega
  rw [dite_eq_left hjm]
  have hGj := hω ⟨j - 1, hjm⟩; have := hG_pos j hj'.1 ω
  rw [show j - 1 + 1 = j by omega] at hGj; omega

/-- On the event `∀ j : Fin m, G (j.1 + 1) ω - 1 = g j`, `neutsCompoundZ G Z (i.1 + 1) ω`
reduces to a deterministic block sum of `Z (k + 1) ω`. -/
theorem neutsCompoundZ_eq_sum_det {Ω : Type*} {G Z : ℕ → Ω → ℕ}
    (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω) {m : ℕ} (g : Fin m → ℕ) {ω : Ω}
    (hω : ∀ j : Fin m, G (j.1 + 1) ω - 1 = g j) (i : Fin m) :
    neutsCompoundZ G Z (i.1 + 1) ω =
      ∑ k ∈ Finset.Ico (detRenewalTimes g i.1) (detRenewalTimes g (i.1 + 1) - 1), Z (k + 1) ω := by
  have hlt : i.1 + 1 ≤ m := i.2
  have hstep := detRenewalTimes_step g i
  rw [neutsCompoundZ_succ, neutsRenewalTime_eq_det hG_pos g hω i.2.le,
    neutsRenewalTime_eq_det hG_pos g hω hlt]
  exact Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ h₁ _ h₂ h ↦ by have h₁' := Finset.mem_Icc.mp h₁; have h₂' := Finset.mem_Icc.mp h₂; omega)
    (fun a ha ↦ ⟨a + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Ico.mp ha; omega), by omega⟩)
    fun k hk ↦ by rw [Nat.sub_add_cancel (by have := Finset.mem_Icc.mp hk; omega)]

/-- Measurability of the shifted geometric inter-arrival prefix event
`{u : ℕ → ℕ | ∀ i : Fin m, u i - 1 = g i}`. -/
theorem measurableSet_geomPrefix {m : ℕ} (g : Fin m → ℕ) :
    MeasurableSet {u : ℕ → ℕ | ∀ i : Fin m, u i - 1 = g i} :=
  measurableSet_forall_fin fun i ↦ ((measurable_pi_apply i.1).sub_const 1)
    (measurableSet_singleton _)

/-- Measurability of the block-sum event
`{v : ℕ → ℕ | ∀ i : Fin m, ∑ k ∈ S i, v k ∈ sets i}`. -/
theorem measurableSet_blockSum {m : ℕ} (S : Fin m → Finset ℕ) (sets : Fin m → Set ℕ) :
    MeasurableSet {v : ℕ → ℕ | ∀ i : Fin m, ∑ k ∈ S i, v k ∈ sets i} :=
  measurableSet_forall_fin fun _ ↦ (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
    MeasurableSet.of_discrete

/-- Joint factorization of an i.i.d. shifted inter-arrival prefix `g` and deterministic block sums
over `detRenewalTimes g`. -/
theorem measure_geom_and_blockSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {νG μZ : Measure ℕ}
    (hG_meas : ∀ i, Measurable (G i)) (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1) νG P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    {m : ℕ} (g : Fin m → ℕ) (sets : Fin m → Set ℕ) :
    let S : Fin m → Finset ℕ := fun i ↦
      Finset.Ico (detRenewalTimes g i.1) (detRenewalTimes g (i.1 + 1) - 1)
    P (((fun ω i ↦ G (i + 1) ω) ⁻¹' {u : ℕ → ℕ | ∀ i : Fin m, u i - 1 = g i}) ∩
        ((fun ω k ↦ Z (k + 1) ω) ⁻¹' {v : ℕ → ℕ | ∀ i : Fin m, ∑ k ∈ S i, v k ∈ sets i})) =
      ∏ i : Fin m, νG {g i} * μZ.convolutionPower (g i) (sets i) := by
  intro S
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i₁ i₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro a ha₁ ha₂
    simp only [S, Finset.mem_Ico] at ha₁ ha₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : i₁.1 + 1 ≤ i₂.1 := hlt
      have hm := (detRenewalTimes_strictMono g).monotone hle
      omega
    · have hle : i₂.1 + 1 ≤ i₁.1 := hlt
      have hm := (detRenewalTimes_strictMono g).monotone hle
      omega
  rw [hGZ_indep.measure_inter_preimage_eq_mul _ _ (measurableSet_geomPrefix g)
    (measurableSet_blockSum S sets)]
  have hG_prod : P ((fun ω i ↦ G (i + 1) ω) ⁻¹' {u : ℕ → ℕ | ∀ i : Fin m, u i - 1 = g i}) =
      ∏ i : Fin m, νG {g i} := by
    rw [show (fun ω i ↦ G (i + 1) ω) ⁻¹' {u : ℕ → ℕ | ∀ i : Fin m, u i - 1 = g i} = ⋂ i : Fin m,
        (fun ω ↦ G (i.1 + 1) ω - 1) ⁻¹' {g i} by ext ω; simp, measure_iIndep_all_fin
      (X := fun i ω ↦ G (i + 1) ω - 1) (hG_indep.comp (fun _ n ↦ n - 1) fun _ ↦
      measurable_id.sub measurable_const) fun _ ↦ measurableSet_singleton _]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.map_apply ((hG_meas (i.1 + 1)).sub_const 1) (measurableSet_singleton _),
        (hG_law (i.1 + 1) (Nat.succ_pos i.1)).map_eq]
  have hZ_prod : P ((fun ω k ↦ Z (k + 1) ω) ⁻¹'
      {v : ℕ → ℕ | ∀ i : Fin m, ∑ k ∈ S i, v k ∈ sets i}) =
      ∏ i : Fin m, μZ.convolutionPower (g i) (sets i) := by
    rw [show (fun ω k ↦ Z (k + 1) ω) ⁻¹' {v : ℕ → ℕ | ∀ i : Fin m, ∑ k ∈ S i, v k ∈ sets i} =
        ⋂ i : Fin m, (fun ω ↦ ∑ k ∈ S i, Z (k + 1) ω) ⁻¹' sets i by ext ω; simp,
      measure_biInter_finset_sum_eq_mul (fun k ↦ hZ_meas (k + 1)) hZ_indep m S hS_disj]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsum := hZ_indep.hasLaw_finset_sum_convolutionPower
      (fun k ↦ hZ_law (k + 1) (Nat.succ_pos k)) (S i)
    have hcard : (S i).card = g i := by
      dsimp only [S]
      rw [Nat.card_Ico, detRenewalTimes_step]
      omega
    rw [hcard] at hsum
    have hsum_eq : (fun ω ↦ ∑ k ∈ S i, Z (k + 1) ω) = ∑ k ∈ S i, fun ω ↦ Z (k + 1) ω :=
      funext fun ω ↦ (Finset.sum_apply ω (S i) (fun k ω ↦ Z (k + 1) ω)).symm
    rw [← hsum_eq] at hsum
    rw [← Measure.map_apply (Finset.measurable_sum _ fun k _ ↦ hZ_meas (k + 1))
      MeasurableSet.of_discrete, hsum.map_eq]
  rw [hG_prod, hZ_prod, Finset.prod_mul_distrib]

private lemma neutsRenewalTime_ge_self {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) : ∀ k : ℕ, k ≤ neutsRenewalTime G k ω
  | 0 => by simp
  | k + 1 => by
    rw [neutsRenewalTime_succ]; have := neutsRenewalTime_ge_self hG k
    have := hG (k + 1) (Nat.succ_pos k); omega

private lemma neutsRenewalTime_ge_first {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω} {s : ℕ}
    (hs : 1 ≤ s) : G 1 ω ≤ neutsRenewalTime G s ω := by
  rw [neutsRenewalTime_def]
  exact Finset.single_le_sum (f := fun i ↦ G i ω) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)

/-- Bounded characterization of `IsNeutsRenewalTime G m ω` when `G_i(ω) ≥ 1`. -/
theorem isNeutsRenewalTime_iff_bounded {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) (m : ℕ) :
    IsNeutsRenewalTime G m ω ↔ ∃ k ∈ Finset.Icc 1 m, neutsRenewalTime G k ω = m := by
  rw [isNeutsRenewalTime_iff]
  exact ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2 ▸ neutsRenewalTime_ge_self hG k⟩,
      hk2⟩,
    fun ⟨k, hk, hk2⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, hk2⟩⟩

private lemma neutsRenewalTime_shift {Ω : Type*} (G : ℕ → Ω → ℕ) (ω : Ω) :
    ∀ u : ℕ, neutsRenewalTime G (u + 1) ω = G 1 ω + neutsRenewalTime (fun i ω ↦ G (i + 1) ω) u ω
  | 0 => by simp [neutsRenewalTime_def]
  | u + 1 => by
    rw [neutsRenewalTime_succ, neutsRenewalTime_shift G ω u, neutsRenewalTime_succ, add_assoc]

private lemma isNeutsRenewalTime_shift_iff {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    {k₀ t : ℕ} (hG1 : G 1 ω = k₀ + 1) (ht : 1 ≤ t) :
    IsNeutsRenewalTime G (k₀ + 1 + t) ω ↔ IsNeutsRenewalTime (fun i ω ↦ G (i + 1) ω) t ω := by
  rw [isNeutsRenewalTime_iff, isNeutsRenewalTime_iff]
  refine ⟨fun ⟨s, hs, hs_eq⟩ ↦ ?_, fun ⟨u, _, hu_eq⟩ ↦
    ⟨u + 1, Nat.succ_pos u, by rw [neutsRenewalTime_shift, hG1, hu_eq]⟩⟩
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [neutsRenewalTime_def, Finset.Icc_self, Finset.sum_singleton, hG1] at hs_eq; omega
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
    rw [add_comm 2 u] at hs_eq; change neutsRenewalTime G (u + 1 + 1) ω = k₀ + 1 + t at hs_eq
    rw [neutsRenewalTime_shift, hG1] at hs_eq; exact ⟨u + 1, Nat.succ_pos u, by omega⟩

/-- Sample-space event that the renewal indicator pattern on `{1, ..., n}` matches
`r : Fin n → Bool`. -/
@[expose] def renEvent {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (r : Fin n → Bool) : Set Ω :=
  {ω | ∀ j : Fin n, decide (IsNeutsRenewalTime G (j.1 + 1) ω) = r j}

/-- Membership characterization for `renEvent`. -/
@[simp]
theorem mem_renEvent_iff {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (r : Fin n → Bool) (ω : Ω) :
    ω ∈ renEvent G n r ↔ ∀ j : Fin n, decide (IsNeutsRenewalTime G (j.1 + 1) ω) = r j := by rfl

/-- Preimage cylinder in `ℕ → ℕ` corresponding to the renewal indicator pattern `r : Fin n → Bool`
on shifted inter-arrival lengths `(G (i + 1))_{i ≥ 0}`. -/
def renPre (n : ℕ) (r : Fin n → Bool) : Set (ℕ → ℕ) :=
  {u | ∀ j : Fin n,
    (∃ k ∈ Finset.Icc 1 (j.1 + 1), (∑ i ∈ Finset.Icc 1 k, u (i - 1)) = j.1 + 1) ↔ r j = true}

/-- Definitional unfolding of `renPre`. -/
theorem renPre_def (n : ℕ) (r : Fin n → Bool) :
    renPre n r = {u | ∀ j : Fin n,
      (∃ k ∈ Finset.Icc 1 (j.1 + 1), (∑ i ∈ Finset.Icc 1 k, u (i - 1)) = j.1 + 1) ↔
        r j = true} := by rfl

/-- Expression of `renEvent G n r` as the preimage of `renPre n r` under
`ω ↦ (fun i ↦ G (i + 1) ω)`. -/
theorem renEvent_eq_preimage {Ω : Type*} {G : ℕ → Ω → ℕ}
    (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω) (n : ℕ) (r : Fin n → Bool) :
    renEvent G n r = (fun ω i ↦ G (i + 1) ω) ⁻¹' renPre n r := by
  ext ω; simp only [renEvent, renPre_def, Set.mem_ofPred_eq, Set.mem_preimage]
  refine forall_congr' fun j ↦ ?_
  have hiff : (∃ k ∈ Finset.Icc 1 (j.1 + 1),
      (∑ i ∈ Finset.Icc 1 k, G (i - 1 + 1) ω) = j.1 + 1) ↔
      IsNeutsRenewalTime G (j.1 + 1) ω := by
    rw [isNeutsRenewalTime_iff_bounded (hG_pos · · ω) (j.1 + 1)]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [neutsRenewalTime_def, Finset.sum_congr rfl fun i hi ↦ ?_]
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
  rw [hiff]
  cases r j <;> simp

/-- Measurability of `renPre m r`. -/
theorem measurableSet_renPre {m : ℕ} (r : Fin m → Bool) : MeasurableSet (renPre m r) := by
  rw [renPre_def]
  refine measurableSet_forall_fin fun j ↦ ?_
  let E : Set (ℕ → ℕ) :=
    ⋃ k ∈ Finset.Icc 1 (j.1 + 1), {u : ℕ → ℕ | (∑ i ∈ Finset.Icc 1 k, u (i - 1)) = j.1 + 1}
  have hm : MeasurableSet E := MeasurableSet.biUnion (Finset.Icc 1 (j.1 + 1)).countable_toSet
    fun k _ ↦ (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply (i - 1))
    (measurableSet_singleton _)
  have hset : {a : ℕ → ℕ |
      (∃ k ∈ Finset.Icc 1 (j.1 + 1), (∑ i ∈ Finset.Icc 1 k, a (i - 1)) = j.1 + 1) ↔
        r j = true} = if r j then E else Eᶜ := by
    ext u; simp only [E, Set.mem_ofPred_eq]; cases r j <;> simp
  rw [hset]
  split_ifs <;> [exact hm; exact hm.compl]

/-- Exact probability of any finite renewal-indicator pattern `r : Fin m → Bool`:
`(decide (IsNeutsRenewalTime G (j + 1)))_{j < m}` is i.i.d. Bernoulli with parameter `1 - p`. -/
theorem measure_renewalPattern {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ (m : ℕ) {G : ℕ → Ω → ℕ}, (∀ i, Measurable (G i)) → (∀ i ≥ 1, ∀ ω, 1 ≤ G i ω) →
      iIndepFun (fun i ω ↦ G (i + 1) ω) P →
      (∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P) →
      ∀ (r : Fin m → Bool), P (renEvent G m r) =
        ∏ j : Fin m, if r j then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G hG_m hG_pos hG_indep hG_law r; have := hG_indep.isProbabilityMeasure
    have hq0 : (⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩ : unitInterval) ≠ 0 :=
      ne_of_apply_ne Subtype.val (sub_pos.mpr hp1).ne'
    by_cases hex : ∃ j : Fin m, r j = true
    · have hex_n : ∃ k, ∃ hk : k < m, r ⟨k, hk⟩ = true := by
        obtain ⟨j, hj⟩ := hex; exact ⟨j.1, j.2, hj⟩
      let k₀ := Nat.find hex_n; have hk₀ : k₀ < m := (Nat.find_spec hex_n).1
      have hr_k₀ : r ⟨k₀, hk₀⟩ = true := (Nat.find_spec hex_n).2
      have hr_lt : ∀ j (hj : j < k₀), r ⟨j, lt_trans hj hk₀⟩ = false := fun j hj ↦
        Bool.eq_false_of_not_eq_true fun ht ↦ Nat.find_min hex_n hj ⟨lt_trans hj hk₀, ht⟩
      let G' : ℕ → Ω → ℕ := fun i ω ↦ G (i + 1) ω
      let m' := m - (k₀ + 1); let r' : Fin m' → Bool := fun j ↦ r ⟨k₀ + 1 + j.1, by omega⟩
      have hset_eq : renEvent G m r = {ω | G 1 ω - 1 = k₀} ∩ renEvent G' m' r' := by
        ext ω; simp only [renEvent, Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
        · intro h
          have hG1 : G 1 ω = k₀ + 1 := by
            have hlt : ¬ G 1 ω < k₀ + 1 := fun hlt ↦ by
              have := hG_pos 1 le_rfl ω; have hf := h ⟨G 1 ω - 1, lt_trans (by omega) hk₀⟩
              rw [hr_lt _ (by omega), decide_eq_false_iff_not, isNeutsRenewalTime_iff] at hf
              exact hf ⟨1, le_rfl, by simpa [neutsRenewalTime_def] using by omega⟩
            have hdec := decide_eq_true_iff.mp ((h ⟨k₀, hk₀⟩).trans hr_k₀)
            rw [isNeutsRenewalTime_iff] at hdec
            obtain ⟨s, hs, hs_eq⟩ := hdec
            dsimp only at hs_eq
            have hT1 := neutsRenewalTime_ge_first (G := G) (ω := ω) hs; omega
          refine ⟨by omega, fun j ↦ ?_⟩
          have hj1 := h ⟨k₀ + 1 + j.1, by omega⟩
          dsimp only [G', r']
          rw [show k₀ + 1 + j.1 + 1 = k₀ + 1 + (j.1 + 1) by omega] at hj1
          rw [← hj1, decide_eq_decide]
          exact (isNeutsRenewalTime_shift_iff hG1 (Nat.succ_pos j.1)).symm
        · rintro ⟨hG1_sub, htail⟩ j
          have := hG_pos 1 le_rfl ω
          have hG1 : G 1 ω = k₀ + 1 := by omega
          by_cases hjk : j.1 < k₀
          · rw [hr_lt j.1 hjk, decide_eq_false_iff_not, isNeutsRenewalTime_iff]
            rintro ⟨s, hs, hs_eq⟩
            have hT1 := neutsRenewalTime_ge_first (G := G) (ω := ω) hs; omega
          · by_cases hjeq : j.1 = k₀
            · rw [show j = ⟨k₀, hk₀⟩ from Fin.ext hjeq, hr_k₀, decide_eq_true_iff,
                isNeutsRenewalTime_iff]
              exact ⟨1, le_rfl, by simpa [neutsRenewalTime_def] using hG1⟩
            · let j' : Fin m' := ⟨j.1 - (k₀ + 1), by omega⟩
              have hr_eq : r' j' = r j := by
                dsimp [r', j']
                congr 1
                exact Fin.ext (by dsimp; omega)
              have htj := htail j'
              dsimp only [G'] at htj
              rw [hr_eq] at htj
              rw [← htj, decide_eq_decide, show j.1 + 1 = k₀ + 1 + (j'.1 + 1) by dsimp [j']; omega]
              exact isNeutsRenewalTime_shift_iff hG1 (Nat.succ_pos j'.1)
      have hind_split : IndepFun (fun ω ↦ G 1 ω - 1) (fun ω i ↦ G' (i + 1) ω) P :=
        (hG_indep.indepFun_set {0} (Set.Ici 1) (Set.disjoint_singleton_left.mpr (by simp))
          (fun i ↦ hG_m (i + 1))).comp
          ((measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ({0} : Set ℕ))).sub_const 1)
          (measurable_pi_iff.mpr fun i ↦
            measurable_pi_apply (⟨i + 1, by simp⟩ : Set.Ici (1 : ℕ)))
      have hG'_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G' i ω := fun i hi ω ↦ hG_pos (i + 1) (by omega) ω
      have hIH := ih m' (by dsimp [m']; omega) (G := G') (fun i ↦ hG_m (i + 1)) hG'_pos
        (hG_indep.precomp Nat.succ_injective) (fun i hi ↦ hG_law (i + 1) (by omega)) r'
      rw [hset_eq, renEvent_eq_preimage hG'_pos]; change P ((fun ω ↦ G 1 ω - 1) ⁻¹' {k₀} ∩ _) = _
      rw [hind_split.measure_inter_preimage_eq_mul {k₀} (renPre m' r')
          (measurableSet_singleton k₀) (measurableSet_renPre r'), ← renEvent_eq_preimage hG'_pos,
        hIH, ← Measure.map_apply ((hG_m 1).sub_const 1) (measurableSet_singleton k₀),
        (hG_law 1 le_rfl).map_eq, geometricMeasure_singleton hq0 k₀, sub_sub_cancel,
        ENNReal.ofReal_mul (pow_nonneg hp0 k₀), ENNReal.ofReal_pow hp0]
      let w : ℕ → ℝ≥0∞ := fun i ↦
        if h : i < m then (if r ⟨i, h⟩ then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) else 1
      have hw_m : (∏ j : Fin m, if r j then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) =
          ∏ i ∈ Finset.range m, w i := by
        refine Eq.trans ?_ (prod_fin_eq_prod_range w m)
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [w]
        rw [dite_eq_left j.2]
      have hw_lt : ∏ i ∈ Finset.range k₀, w i =
          ∏ _i ∈ Finset.range k₀, ENNReal.ofReal p := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik := Finset.mem_range.mp hi
        dsimp [w]
        rw [dite_eq_left (lt_trans hik hk₀), hr_lt i hik]
        simp
      have hw_k₀ : w k₀ = ENNReal.ofReal (1 - p) := by
        dsimp [w]
        rw [dite_eq_left hk₀, hr_k₀]
        simp
      have hw_tail : ∏ i ∈ Finset.range m', w (k₀ + 1 + i) =
          ∏ j : Fin m', if r' j then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
        refine (prod_fin_eq_prod_range (fun i ↦ w (k₀ + 1 + i)) m').symm.trans ?_
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp [w, r']
        rw [dite_eq_left (show k₀ + 1 + j.1 < m by omega)]
      rw [hw_m, show m = k₀ + 1 + m' by dsimp [m']; omega, Finset.prod_range_add,
        Finset.prod_range_succ, hw_lt, Finset.prod_const, Finset.card_range, hw_k₀, hw_tail]
    · have hall : ∀ j : Fin m, r j = false := fun j ↦ Bool.eq_false_of_not_eq_true fun hj ↦
        hex ⟨j, hj⟩
      have hset_all : renEvent G m r = (fun ω ↦ G 1 ω - 1) ⁻¹' Set.Ici m := by
        ext ω
        simp only [renEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        refine ⟨fun h ↦ by
          by_contra hlt
          push Not at hlt
          have := hG_pos 1 le_rfl ω
          have hfal := h ⟨G 1 ω - 1, by omega⟩
          rw [hall _, decide_eq_false_iff_not, isNeutsRenewalTime_iff] at hfal
          exact hfal ⟨1, le_rfl, by simpa [neutsRenewalTime_def] using by omega⟩,
          fun hm j ↦ by
            rw [hall j, decide_eq_false_iff_not, isNeutsRenewalTime_iff]
            rintro ⟨s, hs, hs_eq⟩
            have hT1 := neutsRenewalTime_ge_first (G := G) (ω := ω) hs
            omega⟩
      rw [hset_all, ← Measure.map_apply ((hG_m 1).sub_const 1) measurableSet_Ici,
        (hG_law 1 le_rfl).map_eq, show (Set.Ici m : Set ℕ) = {k | m ≤ k} from rfl,
        ← ofReal_measureReal (s := {k | m ≤ k}),
        TauCeti.Probability.geometricMeasure_real_Ici hq0 m, sub_sub_cancel]
      simp_rw [hall]; simp [ENNReal.ofReal_pow hp0]

/-- Independence of `f` from `(g, h)` given pairwise independence of `(f, g)` and joint
independence of `(f, g)` from `h`. -/
theorem indepFun_fst_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g P) (hh : AEMeasurable h P)
    (hfg : IndepFun f g P) (hfgh : IndepFun (fun ω ↦ (f ω, g ω)) h P) :
    IndepFun f (fun ω ↦ (g ω, h ω)) P := by
  have hgh : IndepFun g h P := hfgh.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hf (hg.prodMk hh),
    hgh.map_prod_eq_prod_map_map hg hh, ← Measure.prodAssoc_prod,
    ← hfg.map_prod_eq_prod_map_map hf hg, ← hfgh.map_prod_eq_prod_map_map (hf.prodMk hg) hh,
    AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
      ((hf.prodMk hg).prodMk hh)]; rfl

/-- Four-way cylinder factorization for `(Z 0, G_{i+1}, Z_{k+1}, (β_t, ξ_t))`. -/
theorem measure_inter_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {β : ℕ → Ω → unitInterval} {ξ : ℕ → ℕ → Ω → ℕ}
    (hGZ : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    (hZ0 : IndepFun (Z 0) (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) P)
    (hW : IndepFun (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω))
      (fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) P)
    {B0 : Set ℕ} (hB0 : MeasurableSet B0) {AG AZ : Set (ℕ → ℕ)} (hAG : MeasurableSet AG)
    (hAZ : MeasurableSet AZ) {AW : Set (ℕ → unitInterval × (ℕ → ℕ))} (hAW : MeasurableSet AW) :
    P ((Z 0 ⁻¹' B0) ∩ ((fun ω i ↦ G (i + 1) ω) ⁻¹' AG) ∩ ((fun ω k ↦ Z (k + 1) ω) ⁻¹' AZ) ∩
        ((fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) ⁻¹' AW)) =
      P (Z 0 ⁻¹' B0) * P ((fun ω i ↦ G (i + 1) ω) ⁻¹' AG) *
        P ((fun ω k ↦ Z (k + 1) ω) ⁻¹' AZ) * P ((fun ω t ↦ (β t ω, fun j ↦ ξ t j ω)) ⁻¹' AW) := by
  rw [show (Z 0 ⁻¹' B0) ∩ ((fun ω i ↦ G (i + 1) ω) ⁻¹' AG) ∩ ((fun ω k ↦ Z (k + 1) ω) ⁻¹' AZ) =
      (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) ⁻¹' (B0 ×ˢ (AG ×ˢ AZ)) by
      ext ω; simp [and_assoc],
    hW.measure_inter_preimage_eq_mul _ _ (hB0.prod (hAG.prod hAZ)) hAW,
    show (fun ω ↦ (Z 0 ω, fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) ⁻¹' (B0 ×ˢ (AG ×ˢ AZ)) =
      (Z 0 ⁻¹' B0) ∩ ((fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) ⁻¹' (AG ×ˢ AZ)) from
      rfl, hZ0.measure_inter_preimage_eq_mul B0 (AG ×ˢ AZ) hB0 (hAG.prod hAZ),
    show (fun ω ↦ (fun i ↦ G (i + 1) ω, fun k ↦ Z (k + 1) ω)) ⁻¹' (AG ×ˢ AZ) =
      ((fun ω i ↦ G (i + 1) ω) ⁻¹' AG) ∩ ((fun ω k ↦ Z (k + 1) ω) ⁻¹' AZ) from rfl,
    hGZ.measure_inter_preimage_eq_mul AG AZ hAG hAZ]; ring

/-! ### Compound influx independence and law (`main.tex:612`) -/

private lemma measure_neutsCompoundZ_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {p : ℝ} {μZ : Measure ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    (m : ℕ) (sets : Fin m → Set ℕ) :
    P (⋂ i : Fin m, neutsCompoundZ G Z (i.1 + 1) ⁻¹' sets i) =
      ∏ i : Fin m, compoundRandomSumMeasure
        (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) μZ (sets i) := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩
  let Gseq := fun ω i ↦ G (i + 1) ω; let Zseq := fun ω k ↦ Z (k + 1) ω
  let cell (g : Fin m → ℕ) : Set Ω := (Gseq ⁻¹' {u | ∀ i : Fin m, u i - 1 = g i}) ∩
    (Zseq ⁻¹' {v | ∀ i : Fin m, ∑ k ∈ Finset.Ico (detRenewalTimes g i.1)
      (detRenewalTimes g (i.1 + 1) - 1), v k ∈ sets i})
  have hpre : (⋂ i : Fin m, neutsCompoundZ G Z (i.1 + 1) ⁻¹' sets i) = ⋃ g, cell g := by
    ext ω; simp only [cell, Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun i ↦ G (i.1 + 1) ω - 1, fun _ ↦ rfl, fun i ↦ by
        rw [← neutsCompoundZ_eq_sum_det hG_pos (fun j ↦ G (j.1 + 1) ω - 1) (fun _ ↦ rfl) i]
        exact h i⟩,
      fun ⟨g, hg, hz⟩ i ↦ by rw [neutsCompoundZ_eq_sum_det hG_pos g hg i]; exact hz i⟩
  have hdisj : Pairwise (Function.onFun Disjoint cell) :=
    pairwise_disjoint_fiber (C := cell) (fun ω (i : Fin m) ↦ G (i.1 + 1) ω - 1) fun x ω h ↦ by
      dsimp only [cell] at h
      exact funext h.1
  have hcell_m (g : Fin m → ℕ) : MeasurableSet (cell g) :=
    ((measurableSet_geomPrefix g).preimage (measurable_natSeq hG_meas)).inter
      ((measurableSet_blockSum _ sets).preimage (measurable_natSeq hZ_meas))
  rw [hpre, measure_iUnion hdisj hcell_m]
  dsimp only [cell, Gseq, Zseq]
  simp_rw [measure_geom_and_blockSum hG_meas hG_indep hG_law hZ_meas hZ_indep hZ_law
    hGZ_indep _ sets]
  rw [ennreal_tsum_pi_prod m (fun i d ↦ geometricMeasure q {d} * μZ.convolutionPower d (sets i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [compoundRandomSumMeasure_def, Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable, lintegral_countable']
  exact tsum_congr fun d ↦ mul_comm _ _

/-- For `n ≥ 1`, `neutsCompoundZ G Z n` has law
`compoundRandomSumMeasure (geometricMeasure ⟨1 - p, ...⟩) μZ`. -/
theorem hasLaw_neutsCompoundZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {p : ℝ} {μZ : Measure ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (neutsCompoundZ G Z n) (compoundRandomSumMeasure
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) μZ) P := by
  have := hG_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μZ := (hZ_law 1 le_rfl).isProbabilityMeasure_iff.mp ‹_›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨(measurable_neutsCompoundZ hG_meas hZ_meas (m + 1)).aemeasurable, ?_⟩
  ext s hs; rw [Measure.map_apply (measurable_neutsCompoundZ hG_meas hZ_meas (m + 1)) hs]
  let sets : Fin (m + 1) → Set ℕ := fun i ↦ if i.1 = m then s else Set.univ
  have hpre : neutsCompoundZ G Z (m + 1) ⁻¹' s =
      ⋂ i : Fin (m + 1), neutsCompoundZ G Z (i.1 + 1) ⁻¹' sets i := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iInter, sets]
    exact ⟨fun h i ↦ by split_ifs with hi <;> [simpa [hi] using h; trivial],
      fun h ↦ by simpa using h ⟨m, Nat.lt_succ_self m⟩⟩
  rw [hpre, measure_neutsCompoundZ_inter hp0 hp1 hG_meas hG_pos hG_indep hG_law hZ_meas
      hZ_indep hZ_law hGZ_indep (m + 1) sets, Finset.prod_eq_single ⟨m, Nat.lt_succ_self m⟩
      (fun j _ hne ↦ by simp [sets, Fin.val_ne_of_ne hne]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
  simp [sets]

/-- Mutual independence of the compound influx sequence `(neutsCompoundZ G Z (n + 1))_{n ≥ 0}`
(`main.tex:612`). -/
theorem iIndepFun_neutsCompoundZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G Z : ℕ → Ω → ℕ} {p : ℝ} {μZ : Measure ℕ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hG_meas : ∀ i, Measurable (G i)) (hG_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ G i ω)
    (hG_indep : iIndepFun (fun i ω ↦ G (i + 1) ω) P)
    (hG_law : ∀ i ≥ 1, HasLaw (fun ω ↦ G i ω - 1)
      (geometricMeasure ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩) P)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun (fun i ω ↦ Z (i + 1) ω) P)
    (hZ_law : ∀ i ≥ 1, HasLaw (Z i) μZ P)
    (hGZ_indep : IndepFun (fun ω i ↦ G (i + 1) ω) (fun ω k ↦ Z (k + 1) ω) P) :
    iIndepFun (fun n ω ↦ neutsCompoundZ G Z (n + 1) ω) P := by
  have := hG_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μZ := (hZ_law 1 le_rfl).isProbabilityMeasure_iff.mp ‹_›
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0⟩
  let m := S.sup id + 1
  have hm : ∀ i ∈ S, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let sets' : Fin m → Set ℕ := fun i ↦ if i.1 ∈ S then sets i.1 else Set.univ
  let g : ℕ → ℝ≥0∞ :=
    fun i ↦ if i ∈ S then compoundRandomSumMeasure (geometricMeasure q) μZ (sets i) else 1
  have hpre : (⋂ i ∈ S, (fun ω ↦ neutsCompoundZ G Z (i + 1) ω) ⁻¹' sets i) =
      ⋂ i : Fin m, neutsCompoundZ G Z (i.1 + 1) ⁻¹' sets' i := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, sets']
    exact ⟨fun h i ↦ by split_ifs with hi <;> [exact h i.1 hi; trivial],
      fun h i hi ↦ by simpa [hi] using h ⟨i, hm i hi⟩⟩
  have hnot1 : ∏ i ∈ (Finset.range m).filter (· ∉ S), g i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [g, (Finset.mem_filter.mp hi).2]
  have hsub : (Finset.range m).filter (· ∈ S) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨(·.2), fun h ↦ ⟨hm i h, h⟩⟩
  rw [hpre, measure_neutsCompoundZ_inter hp0 hp1 hG_meas hG_pos hG_indep hG_law hZ_meas hZ_indep
      hZ_law hGZ_indep m sets',
    (Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i.1 ∈ S <;> simp [g, q, sets', hi]).trans
      (prod_fin_eq_prod_range g m),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (· ∈ S) g, hnot1, mul_one, hsub]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hlaw_i := hasLaw_neutsCompoundZ hp0 hp1 hG_meas hG_pos hG_indep hG_law hZ_meas hZ_indep
    hZ_law hGZ_indep (by omega : 1 ≤ i + 1)
  simp only [g, hi, ↓reduceIte]
  rw [← hlaw_i.map_eq, Measure.map_apply (measurable_neutsCompoundZ hG_meas hZ_meas (i + 1))
    MeasurableSet.of_discrete]

end Papers.arxiv_2211_14193
