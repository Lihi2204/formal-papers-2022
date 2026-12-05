module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01450.MinimalRetraction

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Barcode Embedding Theorem, Sequent Filtration Benchmark, and Counterexamples

This module proves under standard Lean axioms the main barcode embedding theorem (Theorem 7) of
Section 3 of `arXiv:2208.01450v1`, instantiates it on a concrete multi-variable propositional
sequent filtration $\mathcal{F}''([[\cdot]])$ on `Sequent (Fin 2) (Fin 1)`, and establishes two
counterexamples certifying the endpoint and chain-orientation repairs needed in Section 3:

1. **Main barcode embedding theorems**:
   * `persistentMultiplicity_suspendedFiltration_one_pos_of_Ico` and
     `persistentMultiplicity_suspendedFiltration_pos_of_Ico`: for every half-open finite-death bar
     $I_p(\mathcal{F}) = [t, t')$ (`p ≠ p₀`, `t < t'`),
     $\mu^{t, t'}_1(\widetilde{\Delta}(\mathcal{F})) > 0$.
   * `persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc` and
     `persistentMultiplicity_suspendedFiltration_top_pos_of_Icc`: for every surviving closed bar
     $I_p(\mathcal{F}) = [t, 1]$ (`p ∈ Min(P_1)`),
     $\mu^{t, \infty}_1(\widetilde{\Delta}(\mathcal{F})) > 0$.
   * `exists_persistentBarcode_of_mem_posetBarcode`: unified barcode embedding theorem covering
     every bar $(p, I_p) \in \mathcal{B}(\mathcal{F})$ (`p ≠ p₀`) under `F.HasClosedEntry`.
2. **Intended-domain sequent filtration benchmark**:
   * `sequentCubeFiltration`: Filtration II on the non-linear 8-element poset
     `Sequent (Fin 2) (Fin 1)` over the 4-point uniform probability space `Fin 4`, satisfying
     `sequentCubeFiltration.sets unitZero = {⊤}` and producing incomparable interior bars
     $[1/4, 1/2)$ and $[1/2, 3/4)$ with strictly positive persistent homology multiplicity in
     $\widetilde{\Delta}(\mathcal{F}''([[\cdot]]))$ (`sequentCube_persistentMultiplicity_a_x_pos`,
     `sequentCube_persistentMultiplicity_ab_empty_pos`, `sequentCube_exists_persistentBarcode_a_x`).
3. **Counterexamples certifying Section 3 repairs**:
   * `fin2SurvivingFiltration_multiplicity_coe_one_eq_zero`: on `Fin 2` with surviving bar
     $I_0 = [1/2, 1]$, the finite-death multiplicity $\mu^{1/2, 1}_i$ at the literal finite
     endpoint $t' = 1$ vanishes for all $i \ge 0$ (the class survives to $\infty = \top$).
   * `bottomUp_fin3_multiplicity_eq_zero`: under the literal bottom-up chain suspension formula,
     on `Fin 3` with bar $(1, [1/3, 2/3)) \in \mathcal{B}(\mathcal{F})$, the persistent
     multiplicity $\mu^{1/3, 2/3}_i$ vanishes for every $i \ge 0$.

## Main declarations

* `Papers.«arxiv-2208.01450».forall_le_iff_unique_maximal`
* `Papers.«arxiv-2208.01450».persistentMultiplicity_suspendedFiltration_one_pos_of_Ico`
* `Papers.«arxiv-2208.01450».persistentMultiplicity_suspendedFiltration_pos_of_Ico`
* `Papers.«arxiv-2208.01450».persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc`
* `Papers.«arxiv-2208.01450».persistentMultiplicity_suspendedFiltration_top_pos_of_Icc`
* `Papers.«arxiv-2208.01450».exists_persistentBarcode_of_mem_posetBarcode`
* `Papers.«arxiv-2208.01450».sequentCubeMeasure`,
  `Papers.«arxiv-2208.01450».sequentCubeDataMap`,
  `Papers.«arxiv-2208.01450».sequentCubeFiltration`,
  `Papers.«arxiv-2208.01450».sequentCube_persistentMultiplicity_a_x_pos`,
  `Papers.«arxiv-2208.01450».sequentCube_persistentMultiplicity_ab_empty_pos`,
  `Papers.«arxiv-2208.01450».sequentCube_exists_persistentBarcode_a_x`
* `Papers.«arxiv-2208.01450».fin2SurvivingFiltration`,
  `Papers.«arxiv-2208.01450».fin2SurvivingFiltration_multiplicity_coe_one_eq_zero`
* `Papers.«arxiv-2208.01450».bottomUpSuspList`,
  `Papers.«arxiv-2208.01450».bottomUpChainFunctor`,
  `Papers.«arxiv-2208.01450».bottomUpSuspendedOrderComplexPoset`,
  `Papers.«arxiv-2208.01450».bottomUpIsoDualTopDown`,
  `Papers.«arxiv-2208.01450».bottomUpSuspendedFiltrationFunctor`,
  `Papers.«arxiv-2208.01450».bottomUp_fin3_multiplicity_eq_zero`

## Source correspondence

* Theorem 7 (`main.tex` lines 1186–1201):
  `forall_le_iff_unique_maximal`,
  `persistentMultiplicity_suspendedFiltration_one_pos_of_Ico`,
  `persistentMultiplicity_suspendedFiltration_pos_of_Ico`,
  `persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc`,
  `persistentMultiplicity_suspendedFiltration_top_pos_of_Icc`,
  `exists_persistentBarcode_of_mem_posetBarcode`.
* Definition 2.9 (Filtration II) and Theorem 7:
  `sequentCubeFiltration`, `sequentCube_persistentMultiplicity_a_x_pos`,
  `sequentCube_persistentMultiplicity_ab_empty_pos`,
  `sequentCube_exists_persistentBarcode_a_x`.

See `README.md#formalization-notes` for discussion of the top-down chain suspension direction and
the half-open $[t, t')$ vs. surviving $[t, 1]$ endpoint convention in Section 3.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory ConcreteCategory
open scoped ENNReal Simplicial

namespace Papers.arxiv_2208_01450

/-! ### 1. Barcode embedding theorems -/

/-- On any finite poset `P`, an element `p₀` is a greatest element (`∀ x, x ≤ p₀`) if and only if
`p₀` is the unique maximal element of `P`. -/
theorem forall_le_iff_unique_maximal {P : Type*} [PartialOrder P] [Finite P] (p₀ : P) :
    (∀ x : P, x ≤ p₀) ↔
      Maximal (fun _ : P ↦ True) p₀ ∧ ∀ m : P, Maximal (fun _ : P ↦ True) m → m = p₀ := by
  constructor
  · intro htop
    refine ⟨⟨trivial, fun y _ _ ↦ htop y⟩, fun m hm ↦ le_antisymm (htop m) (hm.2 trivial (htop m))⟩
  · rintro ⟨_, huniq⟩ x
    obtain ⟨m, hxm, hmax⟩ := Finite.exists_le_maximal (p := fun _ : P ↦ True) (a := x) trivial
    exact (huniq m hmax) ▸ hxm

/-- When $p \neq p_0$ has half-open persistence interval $I_p(\mathcal{F}) = [t, t')$
(`0 ≤ t < t' ≤ 1`) in a poset filtration with greatest element $p_0$ and $P_0 = \{p_0\}$, the
degree-`1` rational persistent homology multiplicity
$\mu^{t, t'}_1(\widetilde{\Delta}(\mathcal{F}); \mathbb{Q})$ is strictly positive. -/
theorem persistentMultiplicity_suspendedFiltration_one_pos_of_Ico
    {P : Type} [PartialOrder P] [Finite P]
    (F : PosetFiltration P) (p₀ : P) (htop : ∀ x : P, x ≤ p₀)
    (hF0 : F.sets unitZero = {p₀})
    {p : P} (hp_ne : p ≠ p₀) {t t' : UnitInterval} (htt' : t < t')
    (hIp : persistenceInterval F p = Set.Ico (t : ℝ) (t' : ℝ)) :
    0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1)
          t (t' : WithTop UnitInterval) := by
  let M := sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have : ∀ n : ℕ, Finite (((suspendedFiltrationFunctor F).obj t) _⦋n⦌) :=
    fun n ↦ instFiniteSuspendedOrderComplexPosetObj ↥(F.sets t) (op ⦋n⦌)
  have : FiniteDimensional ℚ ↥(M.obj t) :=
    finiteDimensional_sSetPersistenceModule_obj (suspendedFiltrationFunctor F) ℚ 1 t
  have ht_mem : (t : ℝ) ∈ persistenceInterval F p := by
    rw [hIp]; exact ⟨le_rfl, htt'⟩
  have hpt_min : p ∈ minElements (F.sets t) :=
    (coe_mem_persistenceInterval_iff F p t).mp ht_mem
  have hp_in_t : p ∈ F.sets t := (mem_minElements_iff_eq.mp hpt_min).1
  have hp0_in_0 : p₀ ∈ F.sets unitZero := by
    rw [hF0]; exact Set.mem_singleton p₀
  have hp0_in_t : p₀ ∈ F.sets t := F.mono (unitZero_le t) hp0_in_0
  have hpp₀ : p < p₀ := lt_of_le_of_ne (htop p) hp_ne
  have ht_gt_zero : unitZero < t := by
    refine lt_of_le_of_ne (unitZero_le t) fun h0eq ↦ ?_
    have hp_in_0 : p ∈ F.sets unitZero := h0eq ▸ hp_in_t
    rw [hF0, Set.mem_singleton_iff] at hp_in_0
    exact hp_ne hp_in_0
  let p_t : ↥(F.sets t) := ⟨p, hp_in_t⟩
  let p₀_t : ↥(F.sets t) := ⟨p₀, hp0_in_t⟩
  have hpp₀_t : p_t < p₀_t := hpp₀
  let ι_t : suspCircle ⟶ (suspendedFiltrationFunctor F).obj t :=
    pairChainCircleInclusion hpp₀_t
  let γ : ↥(M.obj t) :=
    ModuleCat.Hom.hom (SSet.homologyMap ι_t R 1) suspCircleFundClass
  have hM : γ ∈ birthDeathSubmoduleM M htt'.le := by
    rw [mem_birthDeathSubmoduleM_iff_of_exists_lt htt'.le ⟨unitZero, ht_gt_zero⟩]
    refine ⟨unitZero, ht_gt_zero, ?_⟩
    have ht'_not_Ip : (t' : ℝ) ∉ persistenceInterval F p := by
      rw [hIp]; simp
    have hpt'_not_min : p ∉ minElements (F.sets t') :=
      fun hm ↦ ht'_not_Ip ((coe_mem_persistenceInterval_iff F p t').mpr hm)
    have hp_in_t' : p ∈ F.sets t' := F.mono htt'.le hp_in_t
    rw [mem_minElements_iff_eq] at hpt'_not_min
    push Not at hpt'_not_min
    obtain ⟨q, hq_in_t', hqp, hqne⟩ := hpt'_not_min hp_in_t'
    have hqp_lt : q < p := lt_of_le_of_ne hqp hqne
    let q_t' : ↥(F.sets t') := ⟨q, hq_in_t'⟩
    let p_t' : ↥(F.sets t') := ⟨p, hp_in_t'⟩
    let p₀_t' : ↥(F.sets t') := ⟨p₀, F.mono htt'.le hp0_in_t⟩
    have hqp_t' : q_t' < p_t' := hqp_lt
    have hpp₀_t' : p_t' < p₀_t' := hpp₀
    have hcomp : ι_t ≫ (suspendedFiltrationFunctor F).map (homOfLE htt'.le) =
        pairChainCircleInclusion hpp₀_t' := by
      change pairChainCircleInclusion hpp₀_t ≫ suspendedOrderComplexSubsetMap (F.mono htt'.le) = _
      rw [suspendedOrderComplexSubsetMap_def]
      exact pairChainCircleInclusion_comp_map (subsetOrderEmbedding (F.mono htt'.le)) hpp₀_t
    have hkill : (M.map (homOfLE htt'.le)).hom γ = 0 := by
      dsimp [M, γ]
      change ModuleCat.Hom.hom
        (SSet.homologyMap ι_t R 1 ≫
          SSet.homologyMap ((suspendedFiltrationFunctor F).map (homOfLE htt'.le)) R 1)
        suspCircleFundClass = 0
      rw [← SSet.homologyMap_comp]
      have hmap_eq : SSet.homologyMap (ι_t ≫ (suspendedFiltrationFunctor F).map (homOfLE htt'.le))
          R 1 = 0 := by
        refine (congrArg (fun f ↦ SSet.homologyMap f R 1) hcomp).trans ?_
        exact chainPrepend_homologyMap_one_eq_zero (k₀ := ℚ) hqp_t' hpp₀_t'
      rw [hmap_eq]
      rfl
    rw [hkill]
    exact Submodule.zero_mem _
  have hN : γ ∉ birthDeathSubmoduleN M htt'.le := by
    intro hmemN
    rw [← SetLike.mem_coe,
      coe_birthDeathSubmoduleN_eq_iUnion M htt'.le ⟨unitZero, ht_gt_zero⟩ htt'] at hmemN
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe] at hmemN
    obtain ⟨s', hs't, u, htu, hut', hγ_im⟩ := hmemN
    have hu_Ip : (u : ℝ) ∈ persistenceInterval F p := by
      rw [hIp]; exact ⟨htu, hut'⟩
    have hpu_min : p ∈ minElements (F.sets u) :=
      (coe_mem_persistenceInterval_iff F p u).mp hu_Ip
    have hp_not_s' : p ∉ F.sets s' := by
      intro hps'
      have hps'_min : p ∈ minElements (F.sets s') := by
        rw [mem_minElements_iff_eq] at hpt_min ⊢
        exact ⟨hps', fun q hqs' hqp ↦ hpt_min.2 q (F.mono hs't.le hqs') hqp⟩
      have hs'_Ip : (s' : ℝ) ∈ persistenceInterval F p :=
        (coe_mem_persistenceInterval_iff F p s').mpr hps'_min
      rw [hIp] at hs'_Ip
      exact not_le_of_gt hs't hs'_Ip.1
    let p_u : ↥(F.sets u) := ⟨p, (mem_minElements_iff_eq.mp hpu_min).1⟩
    let p₀_u : ↥(F.sets u) := ⟨p₀, F.mono htu hp0_in_t⟩
    have hpp₀_u : p_u < p₀_u := hpp₀
    have hmin_u : ∀ y : ↥(F.sets u), ¬ y < p_u :=
      fun y hy ↦ hy.ne (Subtype.ext ((mem_minElements_iff_eq.mp hpu_min).2 y.1 y.2 hy.le))
    let r_u : (suspendedFiltrationFunctor F).obj u ⟶ suspCircle :=
      minimalElementRetraction p_u hmin_u
    have hr_γ : ModuleCat.Hom.hom (SSet.homologyMap r_u R 1)
        ((M.map (homOfLE htu)).hom γ) = suspCircleFundClass := by
      dsimp [M, γ]
      change ModuleCat.Hom.hom
        (SSet.homologyMap ι_t R 1 ≫
          SSet.homologyMap ((suspendedFiltrationFunctor F).map (homOfLE htu)) R 1 ≫
          SSet.homologyMap r_u R 1) suspCircleFundClass = suspCircleFundClass
      rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
      have hcomp_u : ι_t ≫ (suspendedFiltrationFunctor F).map (homOfLE htu) =
          pairChainCircleInclusion hpp₀_u := by
        change pairChainCircleInclusion hpp₀_t ≫ suspendedOrderComplexSubsetMap (F.mono htu) = _
        rw [suspendedOrderComplexSubsetMap_def]
        exact pairChainCircleInclusion_comp_map (subsetOrderEmbedding (F.mono htu)) hpp₀_t
      have htot : ι_t ≫ ((suspendedFiltrationFunctor F).map (homOfLE htu) ≫ r_u) = 𝟙 suspCircle :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ r_u) hcomp_u).trans
            (pairChainCircleInclusion_minimalElementRetraction hpp₀_u hmin_u))
      rw [htot, SSet.homologyMap_id]
      rfl
    rcases hγ_im with ⟨α_s', hα⟩
    have hr_zero : ModuleCat.Hom.hom (SSet.homologyMap r_u R 1)
        ((M.map (homOfLE htu)).hom γ) = 0 := by
      rw [← hα]
      change ModuleCat.Hom.hom
        (SSet.homologyMap ((suspendedFiltrationFunctor F).map (homOfLE (hs't.le.trans htu))) R 1 ≫
          SSet.homologyMap r_u R 1) α_s' = 0
      rw [← SSet.homologyMap_comp]
      have hz_map : SSet.homologyMap
          (suspendedOrderComplexSubsetMap (F.mono (hs't.le.trans htu)) ≫ r_u) R 1 = 0 :=
        homologyMap_minimalElementRetraction_eq_zero_of_notMem
          (F.mono (hs't.le.trans htu)) hpu_min hp_not_s' 0
      change ModuleCat.Hom.hom
        (SSet.homologyMap (suspendedOrderComplexSubsetMap (F.mono (hs't.le.trans htu)) ≫ r_u) R 1)
        α_s' = 0
      rw [hz_map]
      rfl
    exact suspCircleFundClass_ne_zero (hr_γ.symm.trans hr_zero)
  exact persistentMultiplicity_pos_of_mem_notMem htt'.le hM hN

/-- Existential degree corollary of `persistentMultiplicity_suspendedFiltration_one_pos_of_Ico`
for half-open finite-death bars $I_p(\mathcal{F}) = [t, t')$. -/
theorem persistentMultiplicity_suspendedFiltration_pos_of_Ico
    {P : Type} [PartialOrder P] [Finite P]
    (F : PosetFiltration P) (p₀ : P) (htop : ∀ x : P, x ≤ p₀)
    (hF0 : F.sets unitZero = {p₀})
    {p : P} (hp_ne : p ≠ p₀) {t t' : UnitInterval} (htt' : t < t')
    (hIp : persistenceInterval F p = Set.Ico (t : ℝ) (t' : ℝ)) :
    ∃ i : ℕ, 0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ i)
          t (t' : WithTop UnitInterval) :=
  ⟨1, persistentMultiplicity_suspendedFiltration_one_pos_of_Ico F p₀ htop hF0 hp_ne htt' hIp⟩

/-- When $p \neq p_0$ has a surviving closed bar $I_p(\mathcal{F}) = [t, 1]$ (`p ∈ Min(P_1)`),
the degree-`1` infinite-death persistent homology multiplicity
$\mu^{t, \infty}_1(\widetilde{\Delta}(\mathcal{F}); \mathbb{Q})$ (`⊤ : WithTop UnitInterval`)
is strictly positive. -/
theorem persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc
    {P : Type} [PartialOrder P] [Finite P]
    (F : PosetFiltration P) (p₀ : P) (htop : ∀ x : P, x ≤ p₀)
    (hF0 : F.sets unitZero = {p₀})
    {p : P} (hp_ne : p ≠ p₀) {t : UnitInterval}
    (hIp : persistenceInterval F p = Set.Icc (t : ℝ) 1) :
    0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1)
          t ⊤ := by
  let M := sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have : ∀ n : ℕ, Finite (((suspendedFiltrationFunctor F).obj t) _⦋n⦌) :=
    fun n ↦ instFiniteSuspendedOrderComplexPosetObj ↥(F.sets t) (op ⦋n⦌)
  have : FiniteDimensional ℚ ↥(M.obj t) :=
    finiteDimensional_sSetPersistenceModule_obj (suspendedFiltrationFunctor F) ℚ 1 t
  have ht_mem : (t : ℝ) ∈ persistenceInterval F p := by
    rw [hIp]; exact ⟨le_rfl, t.2.2⟩
  have hpt_min : p ∈ minElements (F.sets t) :=
    (coe_mem_persistenceInterval_iff F p t).mp ht_mem
  have hp_in_t : p ∈ F.sets t := (mem_minElements_iff_eq.mp hpt_min).1
  have hp0_in_0 : p₀ ∈ F.sets unitZero := by
    rw [hF0]; exact Set.mem_singleton p₀
  have hp0_in_t : p₀ ∈ F.sets t := F.mono (unitZero_le t) hp0_in_0
  have hpp₀ : p < p₀ := lt_of_le_of_ne (htop p) hp_ne
  have ht_gt_zero : unitZero < t := by
    refine lt_of_le_of_ne (unitZero_le t) fun h0eq ↦ ?_
    have hp_in_0 : p ∈ F.sets unitZero := h0eq ▸ hp_in_t
    rw [hF0, Set.mem_singleton_iff] at hp_in_0
    exact hp_ne hp_in_0
  let p_t : ↥(F.sets t) := ⟨p, hp_in_t⟩
  let p₀_t : ↥(F.sets t) := ⟨p₀, hp0_in_t⟩
  have hpp₀_t : p_t < p₀_t := hpp₀
  let ι_t : suspCircle ⟶ (suspendedFiltrationFunctor F).obj t :=
    pairChainCircleInclusion hpp₀_t
  let γ : ↥(M.obj t) :=
    ModuleCat.Hom.hom (SSet.homologyMap ι_t R 1) suspCircleFundClass
  refine persistentMultiplicityInf_pos_of_notMem (γ := γ) fun hmemSup ↦ ?_
  rw [← SetLike.mem_coe, coe_iSup_birthDeathSubmoduleM_eq_iUnion M t] at hmemSup
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hmemSup
  obtain ⟨u, htu, hγM⟩ := hmemSup
  rw [mem_birthDeathSubmoduleM_iff_of_exists_lt htu ⟨unitZero, ht_gt_zero⟩] at hγM
  obtain ⟨s', hs't, α_s', hα⟩ := hγM
  have hu_Ip : (u : ℝ) ∈ persistenceInterval F p := by
    rw [hIp]; exact ⟨htu, u.2.2⟩
  have hpu_min : p ∈ minElements (F.sets u) :=
    (coe_mem_persistenceInterval_iff F p u).mp hu_Ip
  have hp_not_s' : p ∉ F.sets s' := by
    intro hps'
    have hps'_min : p ∈ minElements (F.sets s') := by
      rw [mem_minElements_iff_eq] at hpt_min ⊢
      exact ⟨hps', fun q hqs' hqp ↦ hpt_min.2 q (F.mono hs't.le hqs') hqp⟩
    have hs'_Ip : (s' : ℝ) ∈ persistenceInterval F p :=
      (coe_mem_persistenceInterval_iff F p s').mpr hps'_min
    rw [hIp] at hs'_Ip
    exact not_le_of_gt hs't hs'_Ip.1
  let p_u : ↥(F.sets u) := ⟨p, (mem_minElements_iff_eq.mp hpu_min).1⟩
  let p₀_u : ↥(F.sets u) := ⟨p₀, F.mono htu hp0_in_t⟩
  have hpp₀_u : p_u < p₀_u := hpp₀
  have hmin_u : ∀ y : ↥(F.sets u), ¬ y < p_u :=
    fun y hy ↦ hy.ne (Subtype.ext ((mem_minElements_iff_eq.mp hpu_min).2 y.1 y.2 hy.le))
  let r_u : (suspendedFiltrationFunctor F).obj u ⟶ suspCircle :=
    minimalElementRetraction p_u hmin_u
  have hr_γ : ModuleCat.Hom.hom (SSet.homologyMap r_u R 1)
      ((M.map (homOfLE htu)).hom γ) = suspCircleFundClass := by
    dsimp [M, γ]
    change ModuleCat.Hom.hom
      (SSet.homologyMap ι_t R 1 ≫
        SSet.homologyMap ((suspendedFiltrationFunctor F).map (homOfLE htu)) R 1 ≫
        SSet.homologyMap r_u R 1) suspCircleFundClass = suspCircleFundClass
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
    have hcomp_u : ι_t ≫ (suspendedFiltrationFunctor F).map (homOfLE htu) =
        pairChainCircleInclusion hpp₀_u := by
      change pairChainCircleInclusion hpp₀_t ≫ suspendedOrderComplexSubsetMap (F.mono htu) = _
      rw [suspendedOrderComplexSubsetMap_def]
      exact pairChainCircleInclusion_comp_map (subsetOrderEmbedding (F.mono htu)) hpp₀_t
    have htot : ι_t ≫ ((suspendedFiltrationFunctor F).map (homOfLE htu) ≫ r_u) = 𝟙 suspCircle :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ r_u) hcomp_u).trans
          (pairChainCircleInclusion_minimalElementRetraction hpp₀_u hmin_u))
    rw [htot, SSet.homologyMap_id]
    rfl
  have hr_zero : ModuleCat.Hom.hom (SSet.homologyMap r_u R 1)
      ((M.map (homOfLE htu)).hom γ) = 0 := by
    rw [← hα]
    change ModuleCat.Hom.hom
      (SSet.homologyMap ((suspendedFiltrationFunctor F).map (homOfLE (hs't.le.trans htu))) R 1 ≫
        SSet.homologyMap r_u R 1) α_s' = 0
    rw [← SSet.homologyMap_comp]
    have hz_map : SSet.homologyMap
        (suspendedOrderComplexSubsetMap (F.mono (hs't.le.trans htu)) ≫ r_u) R 1 = 0 :=
      homologyMap_minimalElementRetraction_eq_zero_of_notMem
        (F.mono (hs't.le.trans htu)) hpu_min hp_not_s' 0
    change ModuleCat.Hom.hom
      (SSet.homologyMap (suspendedOrderComplexSubsetMap (F.mono (hs't.le.trans htu)) ≫ r_u) R 1)
      α_s' = 0
    rw [hz_map]
    rfl
  exact suspCircleFundClass_ne_zero (hr_γ.symm.trans hr_zero)

/-- Existential degree corollary of
`persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc` for surviving closed bars
$I_p(\mathcal{F}) = [t, 1]$. -/
theorem persistentMultiplicity_suspendedFiltration_top_pos_of_Icc
    {P : Type} [PartialOrder P] [Finite P]
    (F : PosetFiltration P) (p₀ : P) (htop : ∀ x : P, x ≤ p₀)
    (hF0 : F.sets unitZero = {p₀})
    {p : P} (hp_ne : p ≠ p₀) {t : UnitInterval}
    (hIp : persistenceInterval F p = Set.Icc (t : ℝ) 1) :
    ∃ i : ℕ, 0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ i)
          t ⊤ :=
  ⟨1, persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc F p₀ htop hF0 hp_ne hIp⟩

/-- Unified barcode embedding theorem: for any finite poset `P` with greatest element `p₀`
(`∀ x, x ≤ p₀`), any closed-entry filtration `F` with `F.sets unitZero = {p₀}`, and any bar
`(p, I) ∈ posetBarcode F` with `p ≠ p₀`, either:
1. `p ∉ minElements (F.sets unitOne)`, in which case `I = [t, t')` (`0 ≤ t < t' ≤ 1`) and
   `(t, ↑t', μ)` belongs to the degree-`1` persistent barcode of $\widetilde{\Delta}(\mathcal{F})$,
   or
2. `p ∈ minElements (F.sets unitOne)`, in which case `I = [t, 1]` and `(t, ⊤, μ)` belongs to the
   degree-`1` persistent barcode of $\widetilde{\Delta}(\mathcal{F})$. -/
theorem exists_persistentBarcode_of_mem_posetBarcode
    {P : Type} [PartialOrder P] [Finite P]
    (F : PosetFiltration P) (hF : F.HasClosedEntry)
    (p₀ : P) (htop : ∀ x : P, x ≤ p₀) (hF0 : F.sets unitZero = {p₀})
    {p : P} {I : Set ℝ} (hp_ne : p ≠ p₀) (hbar : (p, I) ∈ posetBarcode F) :
    (∃ (t t' : UnitInterval) (μ : ℕ),
        t < t' ∧ I = Set.Ico (t : ℝ) (t' : ℝ) ∧
        (t, (t' : WithTop UnitInterval), μ) ∈
          persistentBarcode (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1)) ∨
    (∃ (t : UnitInterval) (μ : ℕ),
        I = Set.Icc (t : ℝ) 1 ∧
        (t, (⊤ : WithTop UnitInterval), μ) ∈
          persistentBarcode (sSetPersistenceModule (suspendedFiltrationFunctor F) ℚ 1)) := by
  rcases (mem_posetBarcode_iff F (p, I)).mp hbar with ⟨hIEq, hne⟩
  dsimp at hIEq hne
  subst hIEq
  by_cases hp1 : p ∈ minElements (F.sets unitOne)
  · right
    obtain ⟨b, hb0, hb1, hEq⟩ :=
      persistenceInterval_eq_Icc_of_mem_minElements_unitOne hF hp1
    let t : UnitInterval := ⟨b, hb0, hb1⟩
    have hpos := persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc
      F p₀ htop hF0 hp_ne (t := t) hEq
    exact ⟨t, _, hEq, rfl, hpos⟩
  · left
    obtain ⟨b, d, hb0, hbd, hd1, hEq⟩ :=
      persistenceInterval_eq_Ico_of_notMem_minElements_unitOne hF hne hp1
    let t : UnitInterval := ⟨b, hb0, hbd.le.trans hd1⟩
    let t' : UnitInterval := ⟨d, hb0.trans hbd.le, hd1⟩
    have htt' : t < t' := hbd
    have hpos := persistentMultiplicity_suspendedFiltration_one_pos_of_Ico
      F p₀ htop hF0 hp_ne htt' hEq
    exact ⟨t, t', _, htt', hEq, rfl, hpos⟩

/-! ### 2. Intended-domain non-vacuity benchmark on `Sequent (Fin 2) (Fin 1)` -/

/-- Normalized uniform counting probability measure $\frac{1}{4} \cdot \mathrm{count}$ on
`Fin 4`. -/
noncomputable def sequentCubeMeasure : MeasureTheory.Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) • MeasureTheory.Measure.count

instance instIsProbabilityMeasureSequentCubeMeasure :
    MeasureTheory.IsProbabilityMeasure sequentCubeMeasure where
  measure_univ := by
    have huniv : (Set.univ : Set (Fin 4)) = ↑(Finset.univ : Finset (Fin 4)) :=
      Finset.coe_univ.symm
    rw [sequentCubeMeasure, smul_apply, smul_eq_mul, huniv,
      MeasureTheory.Measure.count_apply_finset, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma sequentCubeMeasure_real_coe_finset (A : Finset (Fin 4)) :
    sequentCubeMeasure.real (A : Set (Fin 4)) = (A.card : ℝ) / 4 := by
  rw [sequentCubeMeasure, MeasureTheory.measureReal_ennreal_smul_apply, MeasureTheory.Measure.real,
    MeasureTheory.Measure.count_apply_finset]
  have h14 : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [h14, ENNReal.toReal_natCast]
  ring

/-- Underlying finite-set assignment on `Fin 4` for two antecedent variables $a, b$ and one
succedent variable $x$, with $[[a]] = \{0, 1, 2\}$, $[[b]] = \{1, 2, 3\}$, and
$[[x]] = \{1, 2\}$. -/
def sequentCubeDataFinset : Fin 2 ⊕ Fin 1 → Finset (Fin 4)
  | .inl 0 => {0, 1, 2}
  | .inl 1 => {1, 2, 3}
  | .inr 0 => {1, 2}

/-- Measurable data map on `(Fin 4, sequentCubeMeasure)` for `Sequent (Fin 2) (Fin 1)`. -/
def sequentCubeDataMap : DataMap (Fin 2) (Fin 1) (Fin 4) where
  toFun v := sequentCubeDataFinset v
  measurableSet' _ := MeasurableSet.of_discrete

/-- Filtration II $\mathcal{F}''([[\cdot]])$ induced by `sequentCubeDataMap` on the 8-element
non-linear Boolean cube poset `Sequent (Fin 2) (Fin 1)`. -/
noncomputable abbrev sequentCubeFiltration : PosetFiltration (Sequent (Fin 2) (Fin 1)) :=
  filtrationII sequentCubeMeasure sequentCubeDataMap

private def sequentCubeTruthFinset (s : Sequent (Fin 2) (Fin 1)) : Finset (Fin 4) :=
  (s.antecedent.biUnion fun a ↦ (sequentCubeDataFinset (.inl a))ᶜ) ∪
    (s.succedent.biUnion fun x ↦ sequentCubeDataFinset (.inr x))

private lemma coe_sequentCubeTruthFinset (s : Sequent (Fin 2) (Fin 1)) :
    (sequentCubeTruthFinset s : Set (Fin 4)) = sequentCubeDataMap.truthSet s := by
  simp [sequentCubeTruthFinset, DataMap.truthSet_def, sequentCubeDataMap]

private def sequentCubeBirthNum (s : Sequent (Fin 2) (Fin 1)) : ℕ :=
  4 - (sequentCubeTruthFinset s).card

private lemma mem_sequentCubeFiltration_iff (t : UnitInterval) (s : Sequent (Fin 2) (Fin 1)) :
    s ∈ sequentCubeFiltration.sets t ↔ (sequentCubeBirthNum s : ℝ) / 4 ≤ (t : ℝ) := by
  have hle : (sequentCubeTruthFinset s).card ≤ 4 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [mem_filtrationII_sets_iff, ← coe_sequentCubeTruthFinset,
    sequentCubeMeasure_real_coe_finset, sequentCubeBirthNum, Nat.cast_sub hle]
  constructor <;> intro h <;> linarith

private lemma sequent_fin2_fin1_cases (s : Sequent (Fin 2) (Fin 1)) :
    s = ⟨∅, ∅⟩ ∨ s = ⟨∅, {0}⟩ ∨ s = ⟨{0}, ∅⟩ ∨ s = ⟨{0}, {0}⟩ ∨
    s = ⟨{1}, ∅⟩ ∨ s = ⟨{1}, {0}⟩ ∨ s = ⟨{0, 1}, ∅⟩ ∨ s = ⟨{0, 1}, {0}⟩ := by
  have hΔ : s.succedent = ∅ ∨ s.succedent = {0} := by
    by_cases h0 : (0 : Fin 1) ∈ s.succedent
    · right; ext x; fin_cases x; simp [h0]
    · left; ext x; fin_cases x; simp [h0]
  have hΓ : s.antecedent = ∅ ∨ s.antecedent = {0} ∨ s.antecedent = {1} ∨
      s.antecedent = {0, 1} := by
    by_cases ha0 : (0 : Fin 2) ∈ s.antecedent <;> by_cases ha1 : (1 : Fin 2) ∈ s.antecedent
    · right; right; right; ext a; fin_cases a <;> simp [ha0, ha1]
    · right; left; ext a; fin_cases a <;> simp [ha0, ha1]
    · right; right; left; ext a; fin_cases a <;> simp [ha0, ha1]
    · left; ext a; fin_cases a <;> simp [ha0, ha1]
  rcases s with ⟨Γ, Δ⟩
  dsimp at hΓ hΔ
  rcases hΓ with rfl | rfl | rfl | rfl <;> rcases hΔ with rfl | rfl <;> simp

private lemma sequentCubeBirthNum_eq_zero_iff (s : Sequent (Fin 2) (Fin 1)) :
    sequentCubeBirthNum s = 0 ↔ s = ⊤ := by
  have htop_eq : (⊤ : Sequent (Fin 2) (Fin 1)) = ⟨{0, 1}, {0}⟩ := by decide
  rw [htop_eq]
  rcases sequent_fin2_fin1_cases s with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At $t = 0$, `sequentCubeFiltration` consists solely of the greatest sequent
$\top = (\{a, b\} \vdash \{x\})$. -/
theorem sequentCubeFiltration_sets_unitZero :
    sequentCubeFiltration.sets unitZero = {(⊤ : Sequent (Fin 2) (Fin 1))} := by
  ext s
  rw [mem_sequentCubeFiltration_iff, coe_unitZero, Set.mem_singleton_iff]
  constructor
  · intro hle
    have hnn : (0 : ℝ) ≤ (sequentCubeBirthNum s : ℝ) := Nat.cast_nonneg _
    have h0r : (sequentCubeBirthNum s : ℝ) = 0 := by linarith
    exact (sequentCubeBirthNum_eq_zero_iff s).mp (Nat.cast_eq_zero.mp h0r)
  · rintro rfl
    rw [(sequentCubeBirthNum_eq_zero_iff ⊤).mpr rfl]; norm_num

private lemma sequentCube_persistenceInterval_eq_Ico (s : Sequent (Fin 2) (Fin 1))
    (j k : ℕ) (hbirth : sequentCubeBirthNum s = j)
    (hkiller : ∃ q : Sequent (Fin 2) (Fin 1), q < s ∧ sequentCubeBirthNum q = k)
    (hmin : ∀ q : Sequent (Fin 2) (Fin 1), q < s → k ≤ sequentCubeBirthNum q) :
    persistenceInterval sequentCubeFiltration s = Set.Ico ((j : ℝ) / 4) ((k : ℝ) / 4) := by
  rcases hkiller with ⟨q₀, hq₀lt, hq₀k⟩
  have hk4 : k ≤ 4 := hq₀k ▸ Nat.sub_le _ _
  ext t
  rw [mem_persistenceInterval_iff]
  constructor
  · rintro ⟨ht, hst⟩
    rw [mem_minElements_iff_eq] at hst
    have hjt : (j : ℝ) / 4 ≤ t := by
      have h1 := (mem_sequentCubeFiltration_iff ⟨t, ht⟩ s).mp hst.1
      rwa [hbirth] at h1
    have htk : t < (k : ℝ) / 4 := by
      by_contra hnotlt
      have hq₀t : q₀ ∈ sequentCubeFiltration.sets ⟨t, ht⟩ := by
        rw [mem_sequentCubeFiltration_iff, hq₀k]
        exact le_of_not_gt hnotlt
      exact hq₀lt.ne (hst.2 q₀ hq₀t hq₀lt.le)
    exact ⟨hjt, htk⟩
  · rintro ⟨hjt, htk⟩
    have ht0 : 0 ≤ t := (div_nonneg (Nat.cast_nonneg j) (by norm_num)).trans hjt
    have ht1 : t ≤ 1 := htk.le.trans ((div_le_one (by norm_num)).mpr (by exact_mod_cast hk4))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    refine ⟨ht, ?_⟩
    rw [mem_minElements_iff_eq]
    refine ⟨?_, fun q hqt hqs ↦ ?_⟩
    · rw [mem_sequentCubeFiltration_iff, hbirth]; exact hjt
    · by_contra hne
      have hqlt : q < s := lt_of_le_of_ne hqs hne
      have hqt' : (sequentCubeBirthNum q : ℝ) / 4 ≤ t :=
        (mem_sequentCubeFiltration_iff ⟨t, ht⟩ q).mp hqt
      have hkq : (k : ℝ) / 4 ≤ (sequentCubeBirthNum q : ℝ) / 4 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmin q hqlt) (by norm_num)
      exact not_lt_of_ge (hkq.trans hqt') htk

/-- Under `sequentCubeFiltration`, the sequent $\{a\} \vdash \{x\}$ is born at $t = 1 / 4$ and
dies at $t = 1 / 2$ when $\emptyset \vdash \{x\}$ enters, giving persistence interval
$[1 / 4, 1 / 2)$. -/
theorem sequentCube_persistenceInterval_a_x :
    persistenceInterval sequentCubeFiltration ⟨{0}, {0}⟩ = Set.Ico (1 / 4) (1 / 2) := by
  have h := sequentCube_persistenceInterval_eq_Ico ⟨{0}, {0}⟩ 1 2
    (by decide) ⟨⟨∅, {0}⟩, by decide, by decide⟩
    (fun q hq ↦ by
      rcases sequent_fin2_fin1_cases q with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        revert hq <;> decide)
  norm_num at h
  exact h

/-- Under `sequentCubeFiltration`, the incomparable sequent $\{a, b\} \vdash \emptyset$ is born at
$t = 1 / 2$ and dies at $t = 3 / 4$ when $\{a\} \vdash \emptyset$ and $\{b\} \vdash \emptyset$
enter, giving persistence interval $[1 / 2, 3 / 4)$. -/
theorem sequentCube_persistenceInterval_ab_empty :
    persistenceInterval sequentCubeFiltration ⟨{0, 1}, ∅⟩ = Set.Ico (1 / 2) (3 / 4) := by
  have h := sequentCube_persistenceInterval_eq_Ico ⟨{0, 1}, ∅⟩ 2 3
    (by decide) ⟨⟨{0}, ∅⟩, by decide, by decide⟩
    (fun q hq ↦ by
      rcases sequent_fin2_fin1_cases q with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        revert hq <;> decide)
  norm_num at h
  exact h

/-- Filtration parameter $1/4 \in [0, 1]$. -/
noncomputable def unitQuarter : UnitInterval := ⟨1 / 4, by norm_num⟩

/-- Filtration parameter $1/2 \in [0, 1]$. -/
noncomputable def unitHalf : UnitInterval := ⟨1 / 2, by norm_num⟩

/-- Filtration parameter $3/4 \in [0, 1]$. -/
noncomputable def unitThreeQuarters : UnitInterval := ⟨3 / 4, by norm_num⟩

/-- Non-vacuity instantiation of `persistentMultiplicity_suspendedFiltration_one_pos_of_Ico` on
`sequentCubeFiltration`: the sequent $\{a\} \vdash \{x\}$ yields positive degree-`1` persistent
multiplicity $\mu^{1/4, 1/2}_1(\widetilde{\Delta}(\mathcal{F}''([[\cdot]])); \mathbb{Q}) > 0$. -/
theorem sequentCube_persistentMultiplicity_a_x_pos :
    0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor sequentCubeFiltration) ℚ 1)
          unitQuarter (unitHalf : WithTop UnitInterval) :=
  persistentMultiplicity_suspendedFiltration_one_pos_of_Ico
    sequentCubeFiltration ⊤ (fun _ ↦ le_top) sequentCubeFiltration_sets_unitZero
    (p := ⟨{0}, {0}⟩) (by decide) (Subtype.mk_lt_mk.mpr (by norm_num))
    sequentCube_persistenceInterval_a_x

/-- Non-vacuity instantiation on the incomparable sequent $\{a, b\} \vdash \emptyset$: positive
degree-`1` persistent multiplicity
$\mu^{1/2, 3/4}_1(\widetilde{\Delta}(\mathcal{F}''([[\cdot]])); \mathbb{Q}) > 0$. -/
theorem sequentCube_persistentMultiplicity_ab_empty_pos :
    0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor sequentCubeFiltration) ℚ 1)
          unitHalf (unitThreeQuarters : WithTop UnitInterval) :=
  persistentMultiplicity_suspendedFiltration_one_pos_of_Ico
    sequentCubeFiltration ⊤ (fun _ ↦ le_top) sequentCubeFiltration_sets_unitZero
    (p := ⟨{0, 1}, ∅⟩) (by decide) (Subtype.mk_lt_mk.mpr (by norm_num))
    sequentCube_persistenceInterval_ab_empty

/-- Non-vacuity instantiation of the unified barcode embedding theorem
`exists_persistentBarcode_of_mem_posetBarcode` on `sequentCubeFiltration`: $(\{a\} \vdash \{x\},
[1/4, 1/2)) \in \mathcal{B}(\mathcal{F}''([[\cdot]]))$ embeds into the degree-`1` persistent
barcode of $\widetilde{\Delta}(\mathcal{F}''([[\cdot]]))$ at $(1/4, 1/2)$. -/
theorem sequentCube_exists_persistentBarcode_a_x :
    (⟨{0}, {0}⟩, Set.Ico (1 / 4 : ℝ) (1 / 2)) ∈ posetBarcode sequentCubeFiltration ∧
    ∃ μ : ℕ, (unitQuarter, (unitHalf : WithTop UnitInterval), μ) ∈
      persistentBarcode
        (sSetPersistenceModule (suspendedFiltrationFunctor sequentCubeFiltration) ℚ 1) := by
  have hbar : (⟨{0}, {0}⟩, Set.Ico (1 / 4 : ℝ) (1 / 2)) ∈ posetBarcode sequentCubeFiltration := by
    rw [mem_posetBarcode_iff, sequentCube_persistenceInterval_a_x]
    exact ⟨rfl, ⟨1 / 4, by norm_num⟩⟩
  refine ⟨hbar, ?_⟩
  rcases exists_persistentBarcode_of_mem_posetBarcode sequentCubeFiltration
      (hasClosedEntry_filtrationII sequentCubeMeasure sequentCubeDataMap)
      ⊤ (fun _ ↦ le_top) sequentCubeFiltration_sets_unitZero (by decide) hbar with
    ⟨t, t', μ, htt', hIco, hmem⟩ | ⟨t, _, hIcc, _⟩
  · have ht_eq : (t : ℝ) = 1 / 4 := by
      have h1 : (t : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2) := hIco.symm ▸ ⟨le_rfl, htt'⟩
      have h2 : (1 / 4 : ℝ) ∈ Set.Ico (t : ℝ) (t' : ℝ) := hIco ▸ ⟨le_rfl, by norm_num⟩
      exact le_antisymm h2.1 h1.1
    have ht'_eq : (t' : ℝ) = 1 / 2 := by
      have h1 := congrArg sSup hIco
      have htt'_real : (t : ℝ) < (t' : ℝ) := htt'
      rw [csSup_Ico (by norm_num), csSup_Ico htt'_real] at h1
      exact h1.symm
    have htu : t = unitQuarter := Subtype.ext ht_eq
    have ht'u : t' = unitHalf := Subtype.ext ht'_eq
    exact ⟨μ, htu ▸ ht'u ▸ hmem⟩
  · exfalso
    have h1mem : (1 : ℝ) ∈ Set.Ico (1 / 4 : ℝ) (1 / 2) := hIcc.symm ▸ ⟨t.2.2, le_rfl⟩
    norm_num at h1mem

/-! ### 3. Counterexamples certifying Section 3 repairs -/

/-! #### Counterexample 1: Surviving bar $[t, 1]$ on $\mathrm{Fin}\,2$ has $\mu^{t, 1}_i = 0$ -/

/-- Closed-entry filtration on `Fin 2` (`0 < 1`, greatest element `1`) with $P_s = \{1\}$ on
$[0, 1/2)$ and $P_s = \{0, 1\}$ on $[1/2, 1]$. -/
def fin2SurvivingFiltration : PosetFiltration (Fin 2) where
  sets s := {x : Fin 2 | x = 1 ∨ (1 / 2 : ℝ) ≤ (s : ℝ)}
  monotone' _ _ hst _ hx := hx.imp id (fun hs ↦ hs.trans hst)

theorem fin2SurvivingFiltration_unitZero :
    fin2SurvivingFiltration.sets unitZero = {(1 : Fin 2)} := by
  ext x
  simp only [fin2SurvivingFiltration, coe_unitZero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim id (fun h0 ↦ absurd h0 (by norm_num)), Or.inl⟩

theorem fin2SurvivingFiltration_persistenceInterval_zero :
    persistenceInterval fin2SurvivingFiltration (0 : Fin 2) = Set.Icc (1 / 2 : ℝ) 1 := by
  ext s
  rw [mem_persistenceInterval_iff]
  constructor
  · rintro ⟨hs, hmin⟩
    have h0in : (0 : Fin 2) ∈ fin2SurvivingFiltration.sets ⟨s, hs⟩ :=
      (mem_minElements_iff_eq.mp hmin).1
    simp only [fin2SurvivingFiltration, Set.mem_ofPred_eq] at h0in
    rcases h0in with h01 | hge
    · exact absurd h01 (by decide)
    · exact ⟨hge, hs.2⟩
  · rintro ⟨hge, hs1⟩
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hs1⟩
    refine ⟨hs, ?_⟩
    rw [mem_minElements_iff_eq]
    exact ⟨Or.inr hge, fun q _ hq0 ↦ le_antisymm hq0 (Fin.zero_le q)⟩

/-- On `Fin 2` with `fin2SurvivingFiltration`, `(0, [1/2, 1])` belongs to `posetBarcode` and
$\mu^{1/2, \infty}_1 > 0$, yet the literal finite-endpoint multiplicity $\mu^{1/2, 1}_i$ at
`(unitOne : WithTop UnitInterval)` equals `0` for **every** homological degree `i : ℕ`. -/
theorem fin2SurvivingFiltration_multiplicity_coe_one_eq_zero (i : ℕ) :
    ((0 : Fin 2), Set.Icc (1 / 2 : ℝ) 1) ∈ posetBarcode fin2SurvivingFiltration ∧
    0 < persistentMultiplicity
          (sSetPersistenceModule (suspendedFiltrationFunctor fin2SurvivingFiltration) ℚ 1)
          unitHalf ⊤ ∧
    persistentMultiplicity
      (sSetPersistenceModule (suspendedFiltrationFunctor fin2SurvivingFiltration) ℚ i)
      unitHalf (unitOne : WithTop UnitInterval) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_posetBarcode_iff, fin2SurvivingFiltration_persistenceInterval_zero]
    exact ⟨rfl, ⟨1 / 2, by norm_num⟩⟩
  · exact persistentMultiplicity_suspendedFiltration_one_top_pos_of_Icc
      fin2SurvivingFiltration 1 (fun x ↦ Fin.le_last x) fin2SurvivingFiltration_unitZero
      (by decide) fin2SurvivingFiltration_persistenceInterval_zero
  · let M := sSetPersistenceModule (suspendedFiltrationFunctor fin2SurvivingFiltration) ℚ i
    have hle : unitHalf ≤ unitOne := le_unitOne unitHalf
    apply persistentMultiplicity_eq_zero_of_M_le_N hle
    let m : UnitInterval := unitThreeQuarters
    have hm1 : unitHalf ≤ m := Subtype.mk_le_mk.mpr (by norm_num)
    have hm2 : m < unitOne := by
      rw [← Subtype.coe_lt_coe, coe_unitOne]
      change (3 / 4 : ℝ) < 1; norm_num
    have hsets_eq : fin2SurvivingFiltration.sets unitOne ⊆ fin2SurvivingFiltration.sets m := by
      intro x _
      change x = 1 ∨ (1 / 2 : ℝ) ≤ 3 / 4
      exact Or.inr (by norm_num)
    let retS : (suspendedFiltrationFunctor fin2SurvivingFiltration).obj unitOne ⟶
        (suspendedFiltrationFunctor fin2SurvivingFiltration).obj m :=
      suspendedOrderComplexSubsetMap hsets_eq
    have hret : (suspendedFiltrationFunctor fin2SurvivingFiltration).map (homOfLE hm2.le) ≫
        retS = 𝟙 _ := by
      change suspendedOrderComplexSubsetMap (fin2SurvivingFiltration.mono hm2.le) ≫
        suspendedOrderComplexSubsetMap hsets_eq = 𝟙 _
      rw [suspendedOrderComplexSubsetMap_trans, suspendedOrderComplexSubsetMap_refl]
    have hmono : ∀ x y : ↥(M.obj m),
        (M.map (homOfLE hm2.le)).hom x = (M.map (homOfLE hm2.le)).hom y → x = y := by
      intro x y hxy
      let rM : M.obj unitOne ⟶ M.obj m := SSet.homologyMap retS (ModuleCat.of ℚ ℚ) i
      have hcomp : M.map (homOfLE hm2.le) ≫ rM = 𝟙 (M.obj m) := by
        dsimp [M, rM]
        rw [← SSet.homologyMap_comp, hret, SSet.homologyMap_id]
      have hx := congrArg (ModuleCat.Hom.hom rM) hxy
      have hid : ∀ z : ↥(M.obj m), ModuleCat.Hom.hom rM ((M.map (homOfLE hm2.le)).hom z) = z :=
        fun z ↦ ConcreteCategory.congr_hom hcomp z
      rwa [hid, hid] at hx
    have hs_lt : ∃ s', s' < unitHalf := ⟨unitZero, by
      rw [← Subtype.coe_lt_coe, coe_unitZero]
      change (0 : ℝ) < 1 / 2; norm_num⟩
    have hlt_half_one : unitHalf < unitOne := by
      rw [← Subtype.coe_lt_coe, coe_unitOne]
      change (1 / 2 : ℝ) < 1; norm_num
    intro γ hγM
    rw [mem_birthDeathSubmoduleM_iff_of_exists_lt hle hs_lt] at hγM
    obtain ⟨s', hs'half, α_s', hα⟩ := hγM
    rw [← SetLike.mem_coe, coe_birthDeathSubmoduleN_eq_iUnion M hle hs_lt hlt_half_one]
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    refine ⟨s', hs'half, m, hm1, hm2, α_s', hmono _ _ ?_⟩
    have h1 : (M.map (homOfLE hm2.le)).hom
        ((M.map (homOfLE (hs'half.le.trans hm1))).hom α_s') =
        (M.map (homOfLE (hs'half.le.trans hle))).hom α_s' :=
      ConcreteCategory.congr_hom
        (M.map_comp (homOfLE (hs'half.le.trans hm1)) (homOfLE hm2.le)).symm α_s'
    have h2 : (M.map (homOfLE hm2.le)).hom ((M.map (homOfLE hm1)).hom γ) =
        (M.map (homOfLE hle)).hom γ :=
      ConcreteCategory.congr_hom (M.map_comp (homOfLE hm1) (homOfLE hm2.le)).symm γ
    exact (h1.trans hα).trans h2.symm

/-! #### Counterexample 2: Bottom-up suspension on $\mathrm{Fin}\,3$ has $\mu^{1/3, 2/3}_i = 0$ -/

/-- Literal bottom-up chain suspension, suspending at the maximum element of a strict chain, which
equals `topDownSuspList l.reverse`. -/
noncomputable def bottomUpSuspList {α : Type} (l : List α) : SSet.{0} :=
  topDownSuspList l.reverse

/-- Literal bottom-up chain suspension diagram functor `PosetChain P ⥤ SSet.{0}`, suspending chains
from the minimum up to the maximum. -/
noncomputable def bottomUpChainFunctor (P : Type) [PartialOrder P] :
    PosetChain P ⥤ SSet.{0} where
  obj c := bottomUpSuspList (sortedChainList c)
  map {c₁ c₂} f :=
    topDownSuspSublistMap _ _ (List.reverse_sublist.mpr (sortedChainList_sublist_of_le f.le))
      (List.reverse_ne_nil_iff.mpr (sortedChainList_ne_nil c₁))
  map_id c := by
    have heq := sublist_eq_of_nodup (List.nodup_reverse.mpr (sortedChainList_nodup c))
      (List.reverse_sublist.mpr (sortedChainList_sublist_of_le (le_refl c)))
      (List.Sublist.refl (sortedChainList c).reverse)
    rw [heq]
    exact topDownSuspSublistMap_refl _ (List.reverse_ne_nil_iff.mpr (sortedChainList_ne_nil c))
  map_comp {c₁ _ c₃} f g := by
    have heq := sublist_eq_of_nodup (List.nodup_reverse.mpr (sortedChainList_nodup c₃))
      (List.reverse_sublist.mpr (sortedChainList_sublist_of_le (f ≫ g).le))
      ((List.reverse_sublist.mpr (sortedChainList_sublist_of_le f.le)).trans
        (List.reverse_sublist.mpr (sortedChainList_sublist_of_le g.le)))
    rw [heq]
    exact topDownSuspSublistMap_trans (List.nodup_reverse.mpr (sortedChainList_nodup c₃)) _ _
      (List.reverse_ne_nil_iff.mpr (sortedChainList_ne_nil c₁))

/-- Literal bottom-up suspended order complex `colimit (bottomUpChainFunctor P)`, which is
canonically isomorphic to `suspendedOrderComplexPoset Pᵒᵈ`. -/
noncomputable def bottomUpSuspendedOrderComplexPoset (P : Type) [PartialOrder P] : SSet.{0} :=
  colimit (bottomUpChainFunctor P)

private def dualChainOrderIso (P : Type) [PartialOrder P] :
    PosetChain P ≃o PosetChain Pᵒᵈ where
  toFun c :=
    { finset := c.finset.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
      nonempty := c.nonempty.map
      comparable := fun a b ↦ by
        rcases Finset.mem_map.mp a.2 with ⟨x, hx, hxa⟩
        rcases Finset.mem_map.mp b.2 with ⟨y, hy, hyb⟩
        rcases c.comparable ⟨x, hx⟩ ⟨y, hy⟩ with hxy | hyx
        · right; change b.1 ≤ a.1; rw [← hxa, ← hyb]; exact hxy
        · left; change a.1 ≤ b.1; rw [← hxa, ← hyb]; exact hyx }
  invFun d :=
    { finset := d.finset.map ⟨OrderDual.ofDual, OrderDual.ofDual.injective⟩
      nonempty := d.nonempty.map
      comparable := fun a b ↦ by
        rcases Finset.mem_map.mp a.2 with ⟨x, hx, hxa⟩
        rcases Finset.mem_map.mp b.2 with ⟨y, hy, hyb⟩
        rcases d.comparable ⟨x, hx⟩ ⟨y, hy⟩ with hxy | hyx
        · right; change b.1 ≤ a.1; rw [← hxa, ← hyb]; exact hxy
        · left; change a.1 ≤ b.1; rw [← hxa, ← hyb]; exact hyx }
  left_inv c := by ext x; simp
  right_inv d := by ext x; simp
  map_rel_iff' {c₁ c₂} := by
    constructor
    · intro h x hx
      have hx' : OrderDual.toDual x ∈
          c₁.finset.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ :=
        Finset.mem_map_of_mem _ hx
      simpa using h hx'
    · intro h y hy
      rcases Finset.mem_map.mp hy with ⟨x, hx, hxy⟩
      exact hxy ▸ Finset.mem_map_of_mem _ (h hx)

private lemma sortedChainList_dualChainOrderIso {P : Type} [PartialOrder P] (c : PosetChain P) :
    sortedChainList (dualChainOrderIso P c) =
      (sortedChainList c).reverse.map OrderDual.toDual := by
  apply sortedChainList_eq_of_pairwise
  · have hrev : (sortedChainList c).reverse.Pairwise (fun a b ↦ b < a) :=
      List.pairwise_reverse.mpr (sortedChainList_pairwise_lt c)
    exact List.Pairwise.map OrderDual.toDual (fun {a b} hab ↦ hab) hrev
  · intro y
    dsimp [dualChainOrderIso]
    simp only [List.mem_map, List.mem_reverse, mem_sortedChainList_iff, Finset.mem_map,
      Function.Embedding.coeFn_mk]

private noncomputable def bottomUpChainNatIsoDual (P : Type) [PartialOrder P] :
    bottomUpChainFunctor P ≅
      (dualChainOrderIso P).monotone.functor ⋙ suspendedChainFunctor Pᵒᵈ := by
  refine NatIso.ofComponents
    (fun c ↦ topDownSuspListMapIso OrderDual.toDual (sortedChainList c).reverse ≪≫
      eqToIso (congrArg topDownSuspList (sortedChainList_dualChainOrderIso c).symm))
    (fun {c₁ c₂} φ ↦ ?_)
  dsimp [bottomUpChainFunctor, bottomUpSuspList]
  rw [← Category.assoc,
    topDownSuspSublistMap_mapIso OrderDual.toDual OrderDual.toDual.injective,
    Category.assoc,
    Category.assoc ((topDownSuspListMapIso OrderDual.toDual (sortedChainList c₁).reverse).hom)]
  refine congrArg ((topDownSuspListMapIso OrderDual.toDual (sortedChainList c₁).reverse).hom ≫ ·) ?_
  rw [suspendedChainFunctor_map]
  let d₁ := dualChainOrderIso P c₁
  let d₂ := dualChainOrderIso P c₂
  have gen : ∀ (L₁' L₂' : List Pᵒᵈ)
      (_ : L₁' = sortedChainList d₁) (_ : L₂' = sortedChainList d₂)
      (hs : List.Sublist (sortedChainList d₁) (sortedChainList d₂))
      (hne : sortedChainList d₁ ≠ [])
      (hs' : List.Sublist L₁' L₂') (hne' : L₁' ≠ [])
      (h₁ : topDownSuspList L₁' = topDownSuspList (sortedChainList d₁))
      (h₂ : topDownSuspList L₂' = topDownSuspList (sortedChainList d₂)),
      topDownSuspSublistMap L₁' L₂' hs' hne' ≫ eqToHom h₂ =
        eqToHom h₁ ≫ topDownSuspSublistMap (sortedChainList d₁) (sortedChainList d₂) hs hne := by
    rintro _ _ rfl rfl hs hne hs' hne' h₁ h₂
    have : h₁ = rfl := Subsingleton.elim _ _
    have : h₂ = rfl := Subsingleton.elim _ _
    subst_vars
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1 : (sortedChainList c₁).reverse.map OrderDual.toDual = sortedChainList d₁ :=
    (sortedChainList_dualChainOrderIso c₁).symm
  have h2 : (sortedChainList c₂).reverse.map OrderDual.toDual = sortedChainList d₂ :=
    (sortedChainList_dualChainOrderIso c₂).symm
  exact gen _ _ h1 h2
    (sortedChainList_sublist_of_le ((dualChainOrderIso P).monotone φ.le))
    (sortedChainList_ne_nil d₁) _ _ (congrArg topDownSuspList h1) (congrArg topDownSuspList h2)

/-- Canonical isomorphism
`bottomUpSuspendedOrderComplexPoset P ≅ suspendedOrderComplexPoset Pᵒᵈ`. -/
noncomputable def bottomUpIsoDualTopDown (P : Type) [PartialOrder P] :
    bottomUpSuspendedOrderComplexPoset P ≅ suspendedOrderComplexPoset Pᵒᵈ := by
  let E : PosetChain P ≌ PosetChain Pᵒᵈ :=
    { functor := (dualChainOrderIso P).monotone.functor
      inverse := (dualChainOrderIso P).symm.monotone.functor
      unitIso := NatIso.ofComponents (fun c ↦ eqToIso ((dualChainOrderIso P).left_inv c).symm)
        (fun _ ↦ Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun d ↦ eqToIso ((dualChainOrderIso P).right_inv d))
        (fun _ ↦ Subsingleton.elim _ _) }
  have : E.functor.IsEquivalence := E.isEquivalence_functor
  exact HasColimit.isoOfNatIso (bottomUpChainNatIsoDual P) ≪≫
    Functor.Final.colimitIso E.functor (suspendedChainFunctor Pᵒᵈ)

/-- Functorial morphism on `bottomUpSuspendedOrderComplexPoset` induced by `f : P ↪o Q`. -/
noncomputable def bottomUpMapOfOrderEmbedding {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) :
    bottomUpSuspendedOrderComplexPoset P ⟶ bottomUpSuspendedOrderComplexPoset Q :=
  (bottomUpIsoDualTopDown P).hom ≫
    suspendedOrderComplexMapOfOrderEmbedding f.dual ≫
    (bottomUpIsoDualTopDown Q).inv

/-- Induced simplicial-set filtration functor under the literal bottom-up chain suspension. -/
noncomputable def bottomUpSuspendedFiltrationFunctor {P : Type} [PartialOrder P]
    (F : PosetFiltration P) : UnitInterval ⥤ SSet.{0} where
  obj t := bottomUpSuspendedOrderComplexPoset ↥(F.sets t)
  map f := bottomUpMapOfOrderEmbedding (subsetOrderEmbedding (F.mono f.le))
  map_id t := by
    dsimp [bottomUpMapOfOrderEmbedding]
    have hd : (subsetOrderEmbedding (Set.Subset.refl (F.sets t))).dual =
        (RelEmbedding.refl (· ≤ ·) : (↥(F.sets t))ᵒᵈ ↪o (↥(F.sets t))ᵒᵈ) := by
      ext x; rfl
    rw [hd, suspendedOrderComplexMapOfOrderEmbedding_refl, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    dsimp [bottomUpMapOfOrderEmbedding]
    have hd : (subsetOrderEmbedding ((F.mono f.le).trans (F.mono g.le))).dual =
        (subsetOrderEmbedding (F.mono f.le)).dual.trans
          (subsetOrderEmbedding (F.mono g.le)).dual := by
      ext x; rfl
    rw [hd, suspendedOrderComplexMapOfOrderEmbedding_trans]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Closed-entry filtration on `Fin 3` (`0 < 1 < 2`, greatest element `2`) with
$P_s = \{2\}$ on $[0, 1/3)$, $P_s = \{1, 2\}$ on $[1/3, 2/3)$, and $P_s = \{0, 1, 2\}$ on
$[2/3, 1]$. -/
def fin3ChainFiltration : PosetFiltration (Fin 3) where
  sets s := {x : Fin 3 |
    x = 2 ∨ (x = 1 ∧ (1 / 3 : ℝ) ≤ (s : ℝ)) ∨ (2 / 3 : ℝ) ≤ (s : ℝ)}
  monotone' _ _ hst _ hx := by
    rcases hx with h2 | ⟨h1, hs⟩ | hs
    · exact Or.inl h2
    · exact Or.inr (Or.inl ⟨h1, hs.trans hst⟩)
    · exact Or.inr (Or.inr (hs.trans hst))

/-- Filtration parameter $1/3 \in [0, 1]$. -/
noncomputable def unitOneThird : UnitInterval := ⟨1 / 3, by norm_num⟩

/-- Filtration parameter $2/3 \in [0, 1]$. -/
noncomputable def unitTwoThirds : UnitInterval := ⟨2 / 3, by norm_num⟩

theorem fin3ChainFiltration_unitZero :
    fin3ChainFiltration.sets unitZero = {(2 : Fin 3)} := by
  ext x
  simp only [fin3ChainFiltration, coe_unitZero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (h2 | ⟨_, h⟩ | h)
    · exact h2
    · linarith
    · linarith
  · intro h; exact Or.inl h

theorem fin3ChainFiltration_persistenceInterval_one :
    persistenceInterval fin3ChainFiltration (1 : Fin 3) = Set.Ico (1 / 3 : ℝ) (2 / 3 : ℝ) := by
  ext s
  rw [mem_persistenceInterval_iff]
  constructor
  · rintro ⟨hs, hmin⟩
    rw [mem_minElements_iff_eq] at hmin
    rcases hmin with ⟨h1in, h1min⟩
    simp only [fin3ChainFiltration, Set.mem_ofPred_eq] at h1in
    have hge : (1 / 3 : ℝ) ≤ s := by
      rcases h1in with h | ⟨_, h⟩ | h
      · omega
      · exact h
      · linarith
    have hlt : s < (2 / 3 : ℝ) := by
      by_contra hnotlt
      have h0in : (0 : Fin 3) ∈ fin3ChainFiltration.sets ⟨s, hs⟩ :=
        Or.inr (Or.inr (le_of_not_gt hnotlt))
      have h01 := h1min 0 h0in (by decide)
      omega
    exact ⟨hge, hlt⟩
  · rintro ⟨hge, hlt⟩
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨hs, ?_⟩
    rw [mem_minElements_iff_eq]
    refine ⟨Or.inr (Or.inl ⟨rfl, hge⟩), fun q hqin hq1 ↦ ?_⟩
    simp only [fin3ChainFiltration, Set.mem_ofPred_eq] at hqin
    rcases hqin with h2 | ⟨h1, _⟩ | h23
    · omega
    · exact h1
    · linarith

/-- Under the literal bottom-up chain suspension on `Fin 3` (`0 < 1 < 2`, greatest element `2`,
`P_0 = {2}`), the element `1 ≠ 2` has half-open bar `(1, [1/3, 2/3)) ∈ posetBarcode`, yet for
**every** homological degree `i : ℕ`, the persistent homology multiplicity
`μ^{1/3, 2/3}_i(bottomUpSuspendedFiltrationFunctor fin3ChainFiltration; ℚ)` equals `0`: in the
dual poset `{0, 1, 2}ᵒᵈ`, `2` remains minimal when `0` enters, so `1/3 ⟶ 2/3` is a split
monomorphism in `SSet`. -/
theorem bottomUp_fin3_multiplicity_eq_zero (i : ℕ) :
    ((1 : Fin 3), Set.Ico (1 / 3 : ℝ) (2 / 3 : ℝ)) ∈ posetBarcode fin3ChainFiltration ∧
    persistentMultiplicity
      (sSetPersistenceModule (bottomUpSuspendedFiltrationFunctor fin3ChainFiltration) ℚ i)
      unitOneThird (unitTwoThirds : WithTop UnitInterval) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_posetBarcode_iff, fin3ChainFiltration_persistenceInterval_one]
    exact ⟨rfl, ⟨1 / 3, by norm_num⟩⟩
  · let B := bottomUpSuspendedFiltrationFunctor fin3ChainFiltration
    let M := sSetPersistenceModule B ℚ i
    have hle : unitOneThird ≤ unitTwoThirds := Subtype.mk_le_mk.mpr (by norm_num)
    have hlt : unitOneThird < unitTwoThirds := Subtype.mk_lt_mk.mpr (by norm_num)
    apply persistentMultiplicity_eq_zero_of_M_le_N hle
    let S₁ := fin3ChainFiltration.sets unitOneThird
    let S₂ := fin3ChainFiltration.sets unitTwoThirds
    have h1_in_S₁ : (1 : Fin 3) ∈ S₁ := Or.inr (Or.inl ⟨rfl, le_rfl⟩)
    have h2_in_S₁ : (2 : Fin 3) ∈ S₁ := Or.inl rfl
    let d2_1 : (↥S₁)ᵒᵈ := OrderDual.toDual ⟨2, h2_in_S₁⟩
    let d1_1 : (↥S₁)ᵒᵈ := OrderDual.toDual ⟨1, h1_in_S₁⟩
    have hd21_lt : d2_1 < d1_1 := by
      change (1 : Fin 3) < 2; decide
    have hmin_S₁ : ∀ y : (↥S₁)ᵒᵈ, ¬ y < d2_1 := by
      intro y hy
      have hle2 : (OrderDual.ofDual y).1 ≤ 2 := by omega
      exact not_le_of_gt hy hle2
    let d2_2 : (↥S₂)ᵒᵈ := (subsetOrderEmbedding (fin3ChainFiltration.mono hle)).dual d2_1
    have hmin_S₂ : ∀ y : (↥S₂)ᵒᵈ, ¬ y < d2_2 := by
      intro y hy
      have hle2 : (OrderDual.ofDual y).1 ≤ 2 := by omega
      exact not_le_of_gt hy hle2
    have helms : ∀ x : (↥S₁)ᵒᵈ, x = d2_1 ∨ x = d1_1 := by
      intro x
      have hv' : (OrderDual.ofDual x).1 = 2 ∨
          ((OrderDual.ofDual x).1 = 1 ∧ (1 / 3 : ℝ) ≤ 1 / 3) ∨ (2 / 3 : ℝ) ≤ 1 / 3 :=
        (OrderDual.ofDual x).2
      rcases hv' with hv2 | ⟨hv1, _⟩ | hbad
      · exact Or.inl (OrderDual.ofDual.injective (Subtype.ext hv2))
      · exact Or.inr (OrderDual.ofDual.injective (Subtype.ext hv1))
      · norm_num at hbad
    have hiso_S₁ : minimalElementRetraction d2_1 hmin_S₁ ≫ pairChainCircleInclusion hd21_lt =
        𝟙 (suspendedOrderComplexPoset (↥S₁)ᵒᵈ) :=
      minimalElementRetraction_pairChainCircleInclusion_of_two_elems hd21_lt hmin_S₁ helms
    let ret : B.obj unitTwoThirds ⟶ B.obj unitOneThird :=
      (bottomUpIsoDualTopDown ↥S₂).hom ≫
        minimalElementRetraction d2_2 hmin_S₂ ≫
        pairChainCircleInclusion hd21_lt ≫
        (bottomUpIsoDualTopDown ↥S₁).inv
    have hsplit : B.map (homOfLE hle) ≫ ret = 𝟙 (B.obj unitOneThird) := by
      dsimp [B, bottomUpSuspendedFiltrationFunctor, bottomUpMapOfOrderEmbedding, ret]
      rw [Category.assoc, Category.assoc,
        ← Category.assoc (bottomUpIsoDualTopDown ↥S₂).inv,
        Iso.inv_hom_id, Category.id_comp]
      have hnat_ret := suspendedOrderComplexMap_minimalElementRetraction
        (subsetOrderEmbedding (fin3ChainFiltration.mono hle)).dual d2_1 hmin_S₂
      have hmin_eq : (fun x hx ↦ hmin_S₂
          ((subsetOrderEmbedding (fin3ChainFiltration.mono hle)).dual x)
          ((subsetOrderEmbedding (fin3ChainFiltration.mono hle)).dual.strictMono hx)) =
          hmin_S₁ := Subsingleton.elim _ _
      rw [← Category.assoc (suspendedOrderComplexMapOfOrderEmbedding _), hnat_ret, hmin_eq,
        ← Category.assoc (minimalElementRetraction d2_1 hmin_S₁), hiso_S₁,
        Category.id_comp, Iso.hom_inv_id]
    have hmono : ∀ x y : ↥(M.obj unitOneThird),
        (M.map (homOfLE hle)).hom x = (M.map (homOfLE hle)).hom y → x = y := by
      intro x y hxy
      let rM := SSet.homologyMap ret (ModuleCat.of ℚ ℚ) i
      have hcomp : M.map (homOfLE hle) ≫ rM = 𝟙 (M.obj unitOneThird) := by
        dsimp [M, rM]
        rw [← SSet.homologyMap_comp, hsplit, SSet.homologyMap_id]
      have hx := congrArg (ModuleCat.Hom.hom rM) hxy
      have hid : ∀ z : ↥(M.obj unitOneThird),
          ModuleCat.Hom.hom rM ((M.map (homOfLE hle)).hom z) = z :=
        fun z ↦ ConcreteCategory.congr_hom hcomp z
      rwa [hid, hid] at hx
    have hs_lt : ∃ s', s' < unitOneThird := ⟨unitZero, by
      rw [← Subtype.coe_lt_coe, coe_unitZero]
      change (0 : ℝ) < 1 / 3; norm_num⟩
    intro γ hγM
    rw [mem_birthDeathSubmoduleM_iff_of_exists_lt hle hs_lt] at hγM
    obtain ⟨s', hs'13, α_s', hα⟩ := hγM
    rw [← SetLike.mem_coe, coe_birthDeathSubmoduleN_eq_iUnion M hle hs_lt hlt]
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    refine ⟨s', hs'13, unitOneThird, le_rfl, hlt, α_s', hmono _ _ ?_⟩
    have h1 : (M.map (homOfLE hle)).hom ((M.map (homOfLE hs'13.le)).hom α_s') =
        (M.map (homOfLE (hs'13.le.trans hle))).hom α_s' :=
      ConcreteCategory.congr_hom (M.map_comp (homOfLE hs'13.le) (homOfLE hle)).symm α_s'
    have h2 : (M.map (homOfLE le_rfl)).hom γ = γ := by
      have hid : M.map (homOfLE (le_refl unitOneThird)) = 𝟙 _ := M.map_id _
      rw [hid]; rfl
    rw [h1, h2]
    exact hα

end Papers.arxiv_2208_01450
