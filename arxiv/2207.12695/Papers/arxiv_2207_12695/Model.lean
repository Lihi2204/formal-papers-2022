module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Exact results for the order picking time distribution under return routing",
   arXiv:2207.12695, https://arxiv.org/abs/2207.12695, DOI:
   https://doi.org/10.1016/j.orl.2023.02.003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic

/-!
# Warehousing Storage Policies and Poisson Order Arrival Process

This module formalizes warehouse storage policies, the Poisson order arrival process, its canonical
product-measure realization, and Laplace-Stieltjes transform interfaces from Section 2 of Engels,
Adan, Boxma, and Resing, *Exact results for the order picking time distribution under return
routing*.

## Main declarations

* `Papers.arxiv_2207_12695.StoragePolicy`: finite-aisle warehouse storage policy specifying
  sub-aisle selection probabilities `prob` and conditional fractional pick-depth distributions
  `locLaw` supported on `[0, 1]`.
* `Papers.arxiv_2207_12695.StoragePolicy.locCDF`: conditional cumulative distribution
  function $F_i(x)$ (or $F_{i,j}(x)$) of pick locations within sub-aisle `i`.
* `Papers.arxiv_2207_12695.StoragePolicy.itemLocMeasure`: joint distribution on `ι × ℝ` of
  an arbitrary item's sub-aisle index and fractional pick depth.
* `Papers.arxiv_2207_12695.IsOrderArrivalProcess`: predicate characterizing a Poisson order
  size $M \sim \mathrm{Poisson}(\lambda)$ together with an independent i.i.d. sequence of item
  locations and nonnegative pick times.
* `Papers.arxiv_2207_12695.CanonicalOrderSpace`,
  `Papers.arxiv_2207_12695.canonicalOrderMeasure`,
  `Papers.arxiv_2207_12695.isOrderArrivalProcess_canonical`: canonical product-measure
  realization of `IsOrderArrivalProcess`.
* `Papers.arxiv_2207_12695.laplaceStieltjes`, `Papers.arxiv_2207_12695.rvLST`:
  Laplace-Stieltjes transforms of real measures and real-valued random variables.

## Source correspondence

* Warehouse layout, storage policies, and arrival assumptions: .

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2207_12695

/-! ### Storage policies -/

section StoragePolicy

/-- A warehouse storage policy over a finite sub-aisle index type `ι` (`Fin k` for a single-block
warehouse or `Fin k × Fin 2` for a 2-block warehouse), assigning to each sub-aisle `i` an item
selection probability `prob i` and a conditional fractional depth distribution `locLaw i`
concentrated on `[0, 1]`. -/
@[ext]
structure StoragePolicy (ι : Type*) [Fintype ι] where
  /-- Probability $p_i$ (or $p_{i,j}$) that an arbitrary item in an order falls in sub-aisle `i`. -/
  prob : ι → ℝ
  /-- Conditional probability distribution of an item's fractional distance from the cross-aisle
  given that it falls in sub-aisle `i`. -/
  locLaw : ι → Measure ℝ
  /-- Sub-aisle selection probabilities are nonnegative. -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- Sub-aisle selection probabilities sum to `1`. -/
  sum_prob : ∑ i, prob i = 1
  /-- Each conditional location distribution is a probability measure. -/
  isProb_locLaw : ∀ i, IsProbabilityMeasure (locLaw i)
  /-- Each conditional location distribution is concentrated on `[0, 1]`. -/
  locLaw_Icc : ∀ i, locLaw i (Set.Icc 0 1) = 1

section Basic

variable {ι : Type*} [Fintype ι]

/-- Each sub-aisle location law in a `StoragePolicy` is a probability measure. -/
instance (S : StoragePolicy ι) (i : ι) : IsProbabilityMeasure (S.locLaw i) := S.isProb_locLaw i

/-- Every sub-aisle selection probability is at most `1`. -/
theorem StoragePolicy.prob_le_one (S : StoragePolicy ι) (i : ι) : S.prob i ≤ 1 := by
  rw [← S.sum_prob]
  exact Finset.single_le_sum (fun j _ ↦ S.prob_nonneg j) (Finset.mem_univ i)

/-- The sub-aisle index type of a `StoragePolicy` is nonempty. -/
theorem nonempty_of_storagePolicy (S : StoragePolicy ι) : Nonempty ι := by
  by_contra! h
  have hsum := S.sum_prob
  simp at hsum

/-- A `StoragePolicy` on `Fin k` forces `0 < k`. -/
theorem pos_of_storagePolicyFin {k : ℕ} (S : StoragePolicy (Fin k)) : 0 < k :=
  Fin.pos_iff_nonempty.mpr (nonempty_of_storagePolicy S)

/-- Conditional cumulative distribution function $F_i(x)$ (or $F_{i,j}(x)$) of fractional pick
locations in sub-aisle `i`. -/
noncomputable def StoragePolicy.locCDF (S : StoragePolicy ι) (i : ι) (x : ℝ) : ℝ :=
  cdf (S.locLaw i) x

theorem StoragePolicy.locCDF_def (S : StoragePolicy ι) (i : ι) (x : ℝ) :
    S.locCDF i x = cdf (S.locLaw i) x := by rfl

/-- `S.locCDF i x` equals the real measure of `(-∞, x]` under `S.locLaw i`. -/
theorem StoragePolicy.locCDF_eq_real (S : StoragePolicy ι) (i : ι) (x : ℝ) :
    S.locCDF i x = (S.locLaw i).real (Set.Iic x) := by exact cdf_eq_real (S.locLaw i) x

/-- `ENNReal.ofReal (S.locCDF i x)` equals `S.locLaw i (Set.Iic x)`. -/
theorem StoragePolicy.ofReal_locCDF (S : StoragePolicy ι) (i : ι) (x : ℝ) :
    ENNReal.ofReal (S.locCDF i x) = S.locLaw i (Set.Iic x) := by exact ofReal_cdf (S.locLaw i) x

/-- `S.locCDF i` is nonnegative everywhere. -/
theorem StoragePolicy.locCDF_nonneg (S : StoragePolicy ι) (i : ι) (x : ℝ) : 0 ≤ S.locCDF i x := by
  exact cdf_nonneg (S.locLaw i) x

/-- `S.locCDF i` is bounded above by `1`. -/
theorem StoragePolicy.locCDF_le_one (S : StoragePolicy ι) (i : ι) (x : ℝ) : S.locCDF i x ≤ 1 := by
  exact cdf_le_one (S.locLaw i) x

/-- `S.locCDF i` is monotone. -/
theorem StoragePolicy.monotone_locCDF (S : StoragePolicy ι) (i : ι) : Monotone (S.locCDF i) := by
  exact monotone_cdf (S.locLaw i)

/-- `S.locCDF i` is measurable. -/
@[fun_prop]
theorem StoragePolicy.measurable_locCDF (S : StoragePolicy ι) (i : ι) :
    Measurable (S.locCDF i) := (S.monotone_locCDF i).measurable

/-- Almost every point under `S.locLaw i` lies in `[0, 1]`. -/
theorem StoragePolicy.ae_mem_Icc_locLaw (S : StoragePolicy ι) (i : ι) :
    ∀ᵐ x ∂(S.locLaw i), x ∈ Set.Icc (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one isClosed_Icc.measurableSet).mpr (S.locLaw_Icc i)

/-- `S.locCDF i x = 0` for `x < 0` since `S.locLaw i` is supported on `[0, 1]`. -/
theorem StoragePolicy.locCDF_of_lt_zero (S : StoragePolicy ι) (i : ι) {x : ℝ} (hx : x < 0) :
    S.locCDF i x = 0 := by
  rw [S.locCDF_eq_real, measureReal_def]
  have hsub : Set.Iic x ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := fun y hy hmem ↦
    not_lt_of_ge hmem.1 (lt_of_le_of_lt hy hx)
  have hzero : S.locLaw i (Set.Iic x) = 0 := measure_mono_null hsub
    ((prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mpr (S.locLaw_Icc i))
  simp [hzero]

/-- `S.locCDF i x = 1` for `1 ≤ x` since `S.locLaw i` is supported on `[0, 1]`. -/
theorem StoragePolicy.locCDF_of_one_le (S : StoragePolicy ι) (i : ι) {x : ℝ} (hx : 1 ≤ x) :
    S.locCDF i x = 1 := by
  rw [S.locCDF_eq_real, measureReal_def]
  have hone : S.locLaw i (Set.Iic x) = 1 := le_antisymm MeasureTheory.prob_le_one
    ((S.locLaw_Icc i).symm.le.trans (measure_mono fun y hy ↦ hy.2.trans hx))
  simp [hone]

end Basic

section ItemLocMeasure

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- Joint probability measure on `ι × ℝ` of an arbitrary item's sub-aisle index and fractional
pick depth under storage policy `S`. -/
noncomputable def StoragePolicy.itemLocMeasure (S : StoragePolicy ι) : Measure (ι × ℝ) :=
  ∑ i : ι, ENNReal.ofReal (S.prob i) • ((Measure.dirac i).prod (S.locLaw i))

theorem StoragePolicy.itemLocMeasure_def (S : StoragePolicy ι) :
    S.itemLocMeasure =
      ∑ i : ι, ENNReal.ofReal (S.prob i) • ((Measure.dirac i).prod (S.locLaw i)) := by rfl

theorem StoragePolicy.itemLocMeasure_apply (S : StoragePolicy ι) (s : Set (ι × ℝ)) :
    S.itemLocMeasure s =
      ∑ i : ι, ENNReal.ofReal (S.prob i) * ((Measure.dirac i).prod (S.locLaw i)) s := by
  simp [StoragePolicy.itemLocMeasure_def, smul_apply, smul_eq_mul]

/-- `S.itemLocMeasure` is a probability measure on `ι × ℝ`. -/
instance StoragePolicy.isProbabilityMeasure_itemLocMeasure (S : StoragePolicy ι) :
    IsProbabilityMeasure S.itemLocMeasure where
  measure_univ := by
    rw [S.itemLocMeasure_apply]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ S.prob_nonneg i), S.sum_prob, ENNReal.ofReal_one]

/-- Almost every pair `(i, x)` under `S.itemLocMeasure` has `x ∈ [0, 1]`. -/
theorem StoragePolicy.ae_snd_mem_Icc_itemLocMeasure (S : StoragePolicy ι) :
    ∀ᵐ z ∂S.itemLocMeasure, z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : MeasurableSet (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 : Set (ι × ℝ)) :=
    MeasurableSet.univ.prod isClosed_Icc.measurableSet
  have heq : {z : ι × ℝ | z.2 ∈ Set.Icc (0 : ℝ) 1} = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨i, x⟩; simp
  change {z : ι × ℝ | z.2 ∈ Set.Icc (0 : ℝ) 1} ∈ ae S.itemLocMeasure
  rw [heq, mem_ae_iff_prob_eq_one hm, S.itemLocMeasure_apply]
  simp only [prod_prod, measure_univ, S.locLaw_Icc, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ S.prob_nonneg i), S.sum_prob, ENNReal.ofReal_one]

section MeasurableSingleton

variable [MeasurableSingletonClass ι]

/-- Evaluation of `S.itemLocMeasure` on a singleton-aisle slice `{i} ×ˢ s`. -/
@[simp, grind =]
theorem StoragePolicy.itemLocMeasure_singleton_prod (S : StoragePolicy ι) (i : ι) (s : Set ℝ) :
    S.itemLocMeasure ({i} ×ˢ s) = ENNReal.ofReal (S.prob i) * S.locLaw i s := by
  rw [S.itemLocMeasure_apply, Finset.sum_eq_single i]
  · simp [prod_prod]
  · intro j _ hji
    rw [prod_prod, Measure.dirac_apply' j (measurableSet_singleton i)]
    have hmem : j ∉ ({i} : Set ι) := fun h ↦ hji h
    simp [hmem]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Evaluation of `(S.itemLocMeasure).real` on a singleton-aisle slice `{i} ×ˢ s`. -/
@[simp, grind =]
theorem StoragePolicy.itemLocMeasure_real_singleton_prod (S : StoragePolicy ι) (i : ι)
    (s : Set ℝ) : S.itemLocMeasure.real ({i} ×ˢ s) = S.prob i * (S.locLaw i).real s := by
  rw [measureReal_def, S.itemLocMeasure_singleton_prod i s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (S.prob_nonneg i), ← measureReal_def]

@[simp]
theorem StoragePolicy.itemLocMeasure_fst_eq (S : StoragePolicy ι) (i : ι) :
    S.itemLocMeasure {z | z.1 = i} = ENNReal.ofReal (S.prob i) := by
  have hset : ({z : ι × ℝ | z.1 = i} : Set (ι × ℝ)) = {i} ×ˢ Set.univ := by ext ⟨j, x⟩; simp
  rw [hset, S.itemLocMeasure_singleton_prod i Set.univ, measure_univ, mul_one]

@[simp]
theorem StoragePolicy.itemLocMeasure_real_fst_eq (S : StoragePolicy ι) (i : ι) :
    S.itemLocMeasure.real {z | z.1 = i} = S.prob i := by
  rw [measureReal_def, S.itemLocMeasure_fst_eq i, ENNReal.toReal_ofReal (S.prob_nonneg i)]

@[simp, grind =]
theorem StoragePolicy.map_fst_itemLocMeasure_singleton (S : StoragePolicy ι) (i : ι) :
    (S.itemLocMeasure.map Prod.fst) {i} = ENNReal.ofReal (S.prob i) := by
  rw [Measure.map_apply measurable_fst (measurableSet_singleton i)]
  exact S.itemLocMeasure_fst_eq i

/-- Real marginal probability of `{i}` under `S.itemLocMeasure.map Prod.fst`. -/
@[simp, grind =]
theorem StoragePolicy.map_fst_itemLocMeasure_real_singleton (S : StoragePolicy ι) (i : ι) :
    (S.itemLocMeasure.map Prod.fst).real {i} = S.prob i := by
  rw [measureReal_def, S.map_fst_itemLocMeasure_singleton i,
    ENNReal.toReal_ofReal (S.prob_nonneg i)]

/-- Conditional probability that an item's depth is at most `x` given that it lies in sub-aisle `i`
with `0 < S.prob i` equals `S.locCDF i x`. -/
theorem StoragePolicy.cond_fst_eq_real_snd_le (S : StoragePolicy ι) (i : ι) (x : ℝ)
    (hi : 0 < S.prob i) :
    (S.itemLocMeasure[|{z | z.1 = i}]).real {z | z.2 ≤ x} = S.locCDF i x := by
  have hmeasA : MeasurableSet {z : ι × ℝ | z.1 = i} := measurable_fst (measurableSet_singleton i)
  have hinter : ({z : ι × ℝ | z.1 = i} ∩ {z : ι × ℝ | z.2 ≤ x}) = {i} ×ˢ Set.Iic x := by
    ext ⟨j, y⟩; simp [Set.mem_Iic]
  rw [measureReal_def, cond_apply hmeasA, hinter, S.itemLocMeasure_fst_eq i,
    S.itemLocMeasure_singleton_prod i (Set.Iic x), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hi).ne' ENNReal.ofReal_ne_top,
    one_mul, ← measureReal_def, ← S.locCDF_eq_real]

end MeasurableSingleton

end ItemLocMeasure

end StoragePolicy

/-! ### Poisson order arrival process and canonical probability space -/

section ArrivalProcess

/-- Predicate asserting that on `(Ω, P)`, `M` is a $\mathrm{Poisson}(\lambda)$ order size and
`((subAisle m, depth m), pickTime m)` (`m : ℕ`) is an independent i.i.d. sequence of item
locations (drawn from `S.itemLocMeasure`) and nonnegative pick times (drawn from `μP`). -/
structure IsOrderArrivalProcess {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]
    (lam : ℝ) (S : StoragePolicy ι) (μP : Measure ℝ)
    (M : Ω → ℕ) (subAisle : ℕ → Ω → ι) (depth pickTime : ℕ → Ω → ℝ)
    (P : Measure Ω) : Prop where
  /-- The underlying sample space measure `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- The mean order size `lam` is nonnegative. -/
  lam_nonneg : 0 ≤ lam
  /-- The single-item pick time distribution `μP` is a probability measure. -/
  isProb_pick : IsProbabilityMeasure μP
  /-- Single-item pick times are supported on `[0, ∞)`. -/
  pick_Ici : μP (Set.Ici 0) = 1
  /-- The order size `M` follows `poissonMeasure lam.toNNReal`. -/
  hasLaw_orderSize : HasLaw M (poissonMeasure lam.toNNReal) P
  /-- Each item `m` has joint `(location, pickTime)` distribution `S.itemLocMeasure.prod μP`. -/
  hasLaw_item : ∀ m, HasLaw (fun ω ↦ ((subAisle m ω, depth m ω), pickTime m ω))
    (S.itemLocMeasure.prod μP) P
  /-- Item `(location, pickTime)` tuples are mutually independent across `m : ℕ`. -/
  iIndep_items : iIndepFun (fun m ω ↦ ((subAisle m ω, depth m ω), pickTime m ω)) P
  /-- Order size `M` is independent of the entire sequence of item `(location, pickTime)` tuples. -/
  indep_orderSize_items : IndepFun M (fun ω m ↦ ((subAisle m ω, depth m ω), pickTime m ω)) P

section ArrivalLemmas

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]
  {lam : ℝ} {S : StoragePolicy ι} {μP : Measure ℝ}
  {M : Ω → ℕ} {subAisle : ℕ → Ω → ι} {depth pickTime : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Under `IsOrderArrivalProcess`, `M` is `P`-a.e. measurable. -/
theorem aemeasurable_orderSize (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    AEMeasurable M P := h.hasLaw_orderSize.aemeasurable

/-- Under `IsOrderArrivalProcess`, the `m`-th item tuple is `P`-a.e. measurable. -/
theorem aemeasurable_item (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : AEMeasurable (fun ω ↦ ((subAisle m ω, depth m ω), pickTime m ω)) P :=
  (h.hasLaw_item m).aemeasurable

/-- Under `IsOrderArrivalProcess`, `(subAisle m, depth m)` is `P`-a.e. measurable. -/
theorem aemeasurable_itemLoc (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : AEMeasurable (fun ω ↦ (subAisle m ω, depth m ω)) P :=
  measurable_fst.comp_aemeasurable (aemeasurable_item h m)

/-- Under `IsOrderArrivalProcess`, `subAisle m` is `P`-a.e. measurable. -/
theorem aemeasurable_subAisle (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : AEMeasurable (subAisle m) P :=
  measurable_fst.comp_aemeasurable (aemeasurable_itemLoc h m)

/-- Under `IsOrderArrivalProcess`, `depth m` is `P`-a.e. measurable. -/
theorem aemeasurable_depth (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : AEMeasurable (depth m) P :=
  measurable_snd.comp_aemeasurable (aemeasurable_itemLoc h m)

/-- Under `IsOrderArrivalProcess`, `pickTime m` is `P`-a.e. measurable. -/
theorem aemeasurable_pickTime (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : AEMeasurable (pickTime m) P :=
  measurable_snd.comp_aemeasurable (aemeasurable_item h m)

/-- Under `IsOrderArrivalProcess`, the sequence of item tuples is `P`-a.e. measurable. -/
theorem aemeasurable_items (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    AEMeasurable (fun ω m ↦ ((subAisle m ω, depth m ω), pickTime m ω)) P :=
  aemeasurable_pi_iff.mpr fun m ↦ aemeasurable_item h m

/-- Under `IsOrderArrivalProcess`, `(subAisle m, depth m)` has law `S.itemLocMeasure`. -/
theorem hasLaw_itemLoc (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (m : ℕ) :
    HasLaw (fun ω ↦ (subAisle m ω, depth m ω)) S.itemLocMeasure P := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  exact (measurePreserving_fst (μ := S.itemLocMeasure) (ν := μP)).comp_hasLaw (h.hasLaw_item m)

/-- Under `IsOrderArrivalProcess`, `pickTime m` has law `μP`. -/
theorem hasLaw_pickTime (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (m : ℕ) :
    HasLaw (pickTime m) μP P := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  exact (measurePreserving_snd (μ := S.itemLocMeasure) (ν := μP)).comp_hasLaw (h.hasLaw_item m)

/-- Under `IsOrderArrivalProcess`, `subAisle m` has law `S.itemLocMeasure.map Prod.fst`. -/
theorem hasLaw_subAisle (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (m : ℕ) :
    HasLaw (subAisle m) (S.itemLocMeasure.map Prod.fst) P :=
  (hasLaw_map measurable_fst.aemeasurable).comp (hasLaw_itemLoc h m)

/-- Under `IsOrderArrivalProcess`, `(subAisle m, depth m)` and `pickTime m` are independent. -/
theorem indep_itemLoc_pickTime (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : IndepFun (fun ω ↦ (subAisle m ω, depth m ω)) (pickTime m) P := by
  have _ : IsProbabilityMeasure P := h.isProb
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  rw [indepFun_iff_map_prod_eq_prod_map_map (aemeasurable_itemLoc h m) (aemeasurable_pickTime h m),
    (h.hasLaw_item m).map_eq, (hasLaw_itemLoc h m).map_eq, (hasLaw_pickTime h m).map_eq]

/-- Almost surely under `P`, the `m`-th item's fractional depth lies in `[0, 1]`. -/
theorem ae_depth_mem_Icc (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) (m : ℕ) :
    ∀ᵐ ω ∂P, depth m ω ∈ Set.Icc (0 : ℝ) 1 :=
  ((hasLaw_itemLoc h m).ae_iff (isClosed_Icc.measurableSet.mem.comp measurable_snd)).mpr
    S.ae_snd_mem_Icc_itemLocMeasure

/-- Almost surely under `P`, all item fractional depths lie in `[0, 1]`. -/
theorem ae_forall_depth_mem_Icc (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    ∀ᵐ ω ∂P, ∀ m, depth m ω ∈ Set.Icc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun m ↦ ae_depth_mem_Icc h m

/-- Almost surely under `P`, the `m`-th item's pick time is nonnegative. -/
theorem ae_pickTime_nonneg (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P)
    (m : ℕ) : ∀ᵐ ω ∂P, 0 ≤ pickTime m ω := by
  have _ : IsProbabilityMeasure μP := h.isProb_pick
  exact ((hasLaw_pickTime h m).ae_iff isClosed_Ici.measurableSet.mem).mpr
    ((mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mpr h.pick_Ici)

/-- Almost surely under `P`, all item pick times are nonnegative. -/
theorem ae_forall_pickTime_nonneg
    (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    ∀ᵐ ω ∂P, ∀ m, 0 ≤ pickTime m ω :=
  ae_all_iff.mpr fun m ↦ ae_pickTime_nonneg h m

/-- Probability that an arriving order has size `0` equals $\exp(-\lambda)$. -/
theorem prob_orderSize_eq_zero (h : IsOrderArrivalProcess lam S μP M subAisle depth pickTime P) :
    P.real {ω | M ω = 0} = Real.exp (-lam) := by
  rw [h.hasLaw_orderSize.measureReal_eq (measurableSet_singleton 0)]
  change (poissonMeasure lam.toNNReal).real {0} = Real.exp (-lam)
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal lam h.lam_nonneg]
  simp

end ArrivalLemmas

section CanonicalSpace

/-- Canonical sample space `ℕ × (ℕ → (ι × ℝ) × ℝ)` carrying the Poisson order size and the
infinite sequence of item `(location, pickTime)` pairs. -/
abbrev CanonicalOrderSpace (ι : Type*) : Type _ := ℕ × (ℕ → (ι × ℝ) × ℝ)

/-- Canonical product probability measure on `CanonicalOrderSpace ι` for arrival rate `lam`,
storage policy `S`, and single-item pick time law `μP`. -/
noncomputable def canonicalOrderMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (lam : ℝ) (S : StoragePolicy ι) (μP : Measure ℝ) : Measure (CanonicalOrderSpace ι) :=
  (poissonMeasure lam.toNNReal).prod (Measure.infinitePi fun _ : ℕ ↦ S.itemLocMeasure.prod μP)

theorem canonicalOrderMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (lam : ℝ) (S : StoragePolicy ι) (μP : Measure ℝ) :
    canonicalOrderMeasure lam S μP =
      (poissonMeasure lam.toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ S.itemLocMeasure.prod μP) := by rfl

/-- Canonical order size random variable $\omega \mapsto \omega.1$. -/
def canonicalOrderSize {ι : Type*} (ω : CanonicalOrderSpace ι) : ℕ := ω.1

@[simp, grind =]
theorem canonicalOrderSize_apply {ι : Type*} (ω : CanonicalOrderSpace ι) :
    canonicalOrderSize ω = ω.1 := by rfl

/-- Canonical `m`-th item sub-aisle random variable $\omega \mapsto (\omega.2\, m).1.1$. -/
def canonicalSubAisle {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) : ι := (ω.2 m).1.1

@[simp, grind =]
theorem canonicalSubAisle_apply {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) :
    canonicalSubAisle m ω = (ω.2 m).1.1 := by rfl

/-- Canonical `m`-th item fractional depth random variable $\omega \mapsto (\omega.2\, m).1.2$. -/
def canonicalDepth {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) : ℝ := (ω.2 m).1.2

@[simp, grind =]
theorem canonicalDepth_apply {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) :
    canonicalDepth m ω = (ω.2 m).1.2 := by rfl

/-- Canonical `m`-th item pick time random variable $\omega \mapsto (\omega.2\, m).2$. -/
def canonicalPickTime {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) : ℝ := (ω.2 m).2

@[simp, grind =]
theorem canonicalPickTime_apply {ι : Type*} (m : ℕ) (ω : CanonicalOrderSpace ι) :
    canonicalPickTime m ω = (ω.2 m).2 := by rfl

/-- `canonicalOrderMeasure lam S μP` is a probability measure whenever `μP` is a probability
measure. -/
instance isProbabilityMeasure_canonicalOrderMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (lam : ℝ) (S : StoragePolicy ι) (μP : Measure ℝ) [IsProbabilityMeasure μP] :
    IsProbabilityMeasure (canonicalOrderMeasure lam S μP) := by
  rw [canonicalOrderMeasure_def]; infer_instance

/-- The canonical product space `(CanonicalOrderSpace ι, canonicalOrderMeasure lam S μP)` satisfies
`IsOrderArrivalProcess` for every `0 ≤ lam`, `S : StoragePolicy ι`, and probability measure `μP`
supported on `[0, ∞)`. -/
theorem isOrderArrivalProcess_canonical {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {lam : ℝ} (hlam : 0 ≤ lam) (S : StoragePolicy ι) (μP : Measure ℝ)
    [IsProbabilityMeasure μP] (hP : μP (Set.Ici 0) = 1) :
    IsOrderArrivalProcess lam S μP canonicalOrderSize canonicalSubAisle canonicalDepth
      canonicalPickTime (canonicalOrderMeasure lam S μP) where
  isProb := inferInstance
  lam_nonneg := hlam
  isProb_pick := inferInstance
  pick_Ici := hP
  hasLaw_orderSize := by
    rw [canonicalOrderMeasure_def]
    exact (measurePreserving_fst (μ := poissonMeasure lam.toNNReal)
      (ν := Measure.infinitePi fun _ : ℕ ↦ S.itemLocMeasure.prod μP)).hasLaw
  hasLaw_item m := by
    let ν := Measure.infinitePi fun _ : ℕ ↦ S.itemLocMeasure.prod μP
    have hsnd : MeasurePreserving Prod.snd (canonicalOrderMeasure lam S μP) ν := by
      rw [canonicalOrderMeasure_def]; exact measurePreserving_snd
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ S.itemLocMeasure.prod μP) m).comp
      hsnd).hasLaw
  iIndep_items := by
    let ν := Measure.infinitePi fun _ : ℕ ↦ S.itemLocMeasure.prod μP
    have hsnd : MeasurePreserving Prod.snd (canonicalOrderMeasure lam S μP) ν := by
      rw [canonicalOrderMeasure_def]; exact measurePreserving_snd
    have hmeas : ∀ m : ℕ, Measurable (fun ω : CanonicalOrderSpace ι ↦
        ((canonicalSubAisle m ω, canonicalDepth m ω), canonicalPickTime m ω)) :=
      fun m ↦ (measurable_pi_apply m).comp measurable_snd
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
    have hfun : (fun (ω : CanonicalOrderSpace ι) (m : ℕ) ↦
        ((canonicalSubAisle m ω, canonicalDepth m ω), canonicalPickTime m ω)) = Prod.snd := by
      ext ω m <;> rfl
    rw [hfun, hsnd.map_eq]
    have hfam : (fun i : ℕ ↦ Measure.map (fun ω : CanonicalOrderSpace ι ↦
          ((canonicalSubAisle i ω, canonicalDepth i ω), canonicalPickTime i ω))
          (canonicalOrderMeasure lam S μP)) = (fun _ : ℕ ↦ S.itemLocMeasure.prod μP) := by
      funext m
      have hfun_m : (fun ω : CanonicalOrderSpace ι ↦
          ((canonicalSubAisle m ω, canonicalDepth m ω), canonicalPickTime m ω)) =
          Function.eval m ∘ Prod.snd := by ext ω <;> rfl
      rw [hfun_m]
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ S.itemLocMeasure.prod μP) m).comp
        hsnd).map_eq
    rw [hfam]
  indep_orderSize_items := by
    rw [canonicalOrderMeasure_def]
    have h1 : (canonicalOrderSize : CanonicalOrderSpace ι → ℕ) = fun ω ↦ id ω.1 := by ext ω; simp
    have h2 : (fun (ω : CanonicalOrderSpace ι) (m : ℕ) ↦
        ((canonicalSubAisle m ω, canonicalDepth m ω), canonicalPickTime m ω)) = fun ω ↦ id ω.2 := by
      ext ω m <;> simp
    rw [h1, h2]
    exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

end CanonicalSpace

end ArrivalProcess

/-! ### Laplace-Stieltjes transform -/

section LaplaceStieltjes

/-- Laplace-Stieltjes transform $\Phi_\mu(s) = \int \exp(-s x)\, d\mu(x)$ of a measure `μ` on
`ℝ`. -/
noncomputable def laplaceStieltjes (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ x, Real.exp (-s * x) ∂μ

theorem laplaceStieltjes_def (μ : Measure ℝ) (s : ℝ) :
    laplaceStieltjes μ s = ∫ x, Real.exp (-s * x) ∂μ := by rfl

/-- Laplace-Stieltjes transform $\mathbb{E}[\exp(-s X)] = \int \exp(-s X(\omega))\, dP$
of a real-valued random variable `X`. -/
noncomputable def rvLST {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s * X ω) ∂P

theorem rvLST_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    rvLST X P s = ∫ ω, Real.exp (-s * X ω) ∂P := by rfl

/-- `laplaceStieltjes μ s` coincides with `mgf id μ (-s)`. -/
theorem laplaceStieltjes_eq_mgf (μ : Measure ℝ) (s : ℝ) : laplaceStieltjes μ s = mgf id μ (-s) := by
  rfl

/-- `rvLST X P s` coincides with `mgf X P (-s)`. -/
theorem rvLST_eq_mgf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    rvLST X P s = mgf X P (-s) := by rfl

/-- For an `AEMeasurable` random variable `X`, `rvLST X P s` equals the Laplace-Stieltjes
transform of its pushforward law `P.map X`. -/
theorem rvLST_eq_laplaceStieltjes_map {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    (hX : AEMeasurable X P) (s : ℝ) : rvLST X P s = laplaceStieltjes (P.map X) s := by
  rw [rvLST_eq_mgf, laplaceStieltjes_eq_mgf, mgf_id_map hX]

/-- For `HasLaw X μ P`, `rvLST X P s = laplaceStieltjes μ s`. -/
theorem rvLST_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {μ : Measure ℝ} {P : Measure Ω} (hX : HasLaw X μ P) (s : ℝ) :
    rvLST X P s = laplaceStieltjes μ s := by
  rw [rvLST_eq_laplaceStieltjes_map hX.aemeasurable, hX.map_eq]

/-- At `s = 0`, `laplaceStieltjes μ 0 = 1` for any probability measure `μ`. -/
@[simp, grind =]
theorem laplaceStieltjes_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    laplaceStieltjes μ 0 = 1 := by simp [laplaceStieltjes_def]

/-- At `s = 0`, `rvLST X P 0 = 1` for any probability measure `P`. -/
@[simp, grind =]
theorem rvLST_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] : rvLST X P 0 = 1 := by simp [rvLST_def]

/-- `laplaceStieltjes μ s` is always nonnegative. -/
theorem laplaceStieltjes_nonneg (μ : Measure ℝ) (s : ℝ) : 0 ≤ laplaceStieltjes μ s := by
  rw [laplaceStieltjes_eq_mgf]; exact mgf_nonneg

/-- `rvLST X P s` is always nonnegative. -/
theorem rvLST_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    0 ≤ rvLST X P s := by rw [rvLST_eq_mgf]; exact mgf_nonneg

/-- Almost-everywhere congruence for `rvLST`. -/
theorem rvLST_congr_ae {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    (hXY : X =ᵐ[P] Y) (s : ℝ) : rvLST X P s = rvLST Y P s := by
  rw [rvLST_def, rvLST_def]
  refine integral_congr_ae ?_
  filter_upwards [hXY] with ω hω using by rw [hω]

/-- On a finite measure space, $\omega \mapsto \exp(-s X(\omega))$ is integrable whenever `X` is
a.e. measurable, a.e. nonnegative, and `0 ≤ s`. -/
theorem integrable_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : 0 ≤ᵐ[P] X)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun ω ↦ Real.exp (-s * X ω)) P := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.measurable_exp.comp_aemeasurable (hX.const_mul (-s))).aestronglyMeasurable ?_
  filter_upwards [hX0] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  have hmul : 0 ≤ s * X ω := mul_nonneg hs hω
  linarith

/-- For a probability measure `μ` supported on `[0, ∞)` and `0 ≤ s`, $x \mapsto \exp(-s x)$ is
`μ`-integrable. -/
theorem integrable_exp_neg_mul_of_Ici_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ici 0) = 1) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-s * x)) μ :=
  integrable_exp_neg_mul_of_ae_nonneg aemeasurable_id
    ((mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mpr hμ) hs

/-- For a probability measure `μ` supported on `[0, ∞)` and `0 ≤ s`, `0 < laplaceStieltjes μ s`. -/
theorem laplaceStieltjes_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ici 0) = 1) {s : ℝ} (hs : 0 ≤ s) : 0 < laplaceStieltjes μ s := by
  rw [laplaceStieltjes_eq_mgf]
  exact mgf_pos (integrable_exp_neg_mul_of_Ici_eq_one hμ hs)

/-- For a probability measure `μ` supported on `[0, ∞)` and `0 ≤ s`, `laplaceStieltjes μ s ≤ 1`. -/
theorem laplaceStieltjes_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Ici 0) = 1) {s : ℝ} (hs : 0 ≤ s) : laplaceStieltjes μ s ≤ 1 := by
  rw [laplaceStieltjes_def]
  have h0 : ∀ᵐ x ∂μ, 0 ≤ x := (mem_ae_iff_prob_eq_one isClosed_Ici.measurableSet).mpr hμ
  have hle : (fun x ↦ Real.exp (-s * x)) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [h0] with x hx
    rw [Real.exp_le_one_iff]
    have hmul : 0 ≤ s * x := mul_nonneg hs hx
    linarith
  calc
    ∫ x, Real.exp (-s * x) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
      integral_mono_ae (integrable_exp_neg_mul_of_Ici_eq_one hμ hs) (integrable_const 1) hle
    _ = 1 := by simp

end LaplaceStieltjes

end Papers.arxiv_2207_12695
