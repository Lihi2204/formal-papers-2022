module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.CompatibilityReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# One-Dimensional Multi-Marginal Optimal Transport: Theorem 7, Remark 8, Proposition 9 & eq. (8)

This module proves the uniqueness of couplings with monotone support, existence and uniqueness of
the `s`-comonotone optimal multi-marginal plan for strictly compatible $C^2$ surpluses, existence
of the `s`-comonotone optimizer for weakly compatible surpluses, and almost-everywhere Kantorovich
dual complementary slackness on `(0, 1)`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.07694».eq_sComonotoneCoupling_univ_of_monotoneSupport`,
  `Papers.«arxiv-2211.07694».isMonotoneSupport2D_support_iff_eq_quantileCoupling`: uniqueness of
  multi-marginal and 2-marginal couplings with monotone support.
* `Papers.«arxiv-2211.07694».IsSupermodularOn.lattice_ineq`,
  `Papers.«arxiv-2211.07694».IsStrictlySupermodularOn.lattice_strict_ineq`,
  `Papers.«arxiv-2211.07694».IsOptimalMultiPlan.lattice_ineq_support`: lattice supermodularity
  and support optimality inequalities.
* `Papers.«arxiv-2211.07694».eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict`,
  `Papers.«arxiv-2211.07694».isOptimalMultiPlan_sComonotoneCoupling_of_strict`,
  `Papers.«arxiv-2211.07694».exists_unique_isOptimalMultiPlan_of_triangleStrict`: existence and
  uniqueness of the `s`-comonotone optimal plan for strictly compatible $C^2$ surpluses.
* `Papers.«arxiv-2211.07694».isOptimalMultiPlan_sComonotoneCoupling_of_weak`,
  `Papers.«arxiv-2211.07694».comonotone_dual_ae_eq`: existence of an `s`-comonotone optimal plan
  for weakly compatible $C^2$ surpluses and `Leb_{(0, 1)}`-a.e. complementary slackness with
  optimal dual potentials.

## Source correspondence

* Section 2 (Theorem 7, `thm:monge state`):
  `isOptimalMultiPlan_sComonotoneCoupling_of_strict`,
  `eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict`,
  `exists_unique_isOptimalMultiPlan_of_triangleStrict`.
* Section 2 (Remark 8, `rem: 2 d monotone`):
  `isMonotoneSupport2D_support_iff_eq_quantileCoupling`,
  `eq_sComonotoneCoupling_univ_of_monotoneSupport`,
  `eq_sComonotoneCoupling_iff_twofold_marginals`.
* Section 2 (Proposition 9, `prop: non unique monge state`, and eq. (8)):
  `isOptimalMultiPlan_sComonotoneCoupling_of_weak`, `comonotone_dual_ae_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2211_07694

private lemma ext_pi_of_Iic {m : ℕ} {π₁ π₂ : Measure (Fin m → ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : ∀ c : Fin m → ℝ, π₁ (Set.Iic c) = π₂ (Set.Iic c)) : π₁ = π₂ := by
  have hgen : MeasurableSpace.generateFrom
      (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin m ↦ Set.range (Set.Iic : ℝ → Set ℝ)) =
      MeasurableSpace.pi :=
    generateFrom_eq_pi
      (fun _ ↦ (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic (α := ℝ))
        |>.symm)
      fun _ ↦ ⟨fun n : ℕ ↦ Set.Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩,
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_nat_ge x)⟩
  refine ext_of_generate_finite _ hgen.symm (IsPiSystem.pi fun _ ↦ isPiSystem_Iic) ?_ (by simp)
  rintro _ ⟨S, hS, rfl⟩
  choose c hc using fun i ↦ hS i (Set.mem_univ i)
  have heq : Set.univ.pi S = Set.Iic c := by
    ext x; simp only [Set.mem_univ_pi, Pi.le_def, ← hc, Set.mem_Iic]
  rw [heq]; exact h c

private lemma comonotone_support_sComonotoneCoupling_univ {m : ℕ} (μ : Fin m → Measure ℝ) :
    ∀ x ∈ (sComonotoneCoupling Set.univ μ).support,
      ∀ y ∈ (sComonotoneCoupling Set.univ μ).support, ∀ i j : Fin m, x i < y i → x j ≤ y j := by
  intro x hx y hy i j hxy
  by_contra hlt; push Not at hlt
  obtain ⟨a, hxa, hay⟩ := exists_between hxy
  obtain ⟨b, hyb, hbx⟩ := exists_between hlt
  have hQ : Measurable (fun t (k : Fin m) ↦ (μ k).quantile t) :=
    Measurable.of_eval fun k ↦ Measure.measurable_quantile (μ k)
  have hex {W : Set (Fin m → ℝ)} (hW : IsOpen W) {z : Fin m → ℝ}
      (hz : z ∈ (sComonotoneCoupling Set.univ μ).support) (hzW : z ∈ W) :
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, (fun k ↦ (μ k).quantile t) ∈ W := by
    have hpos := (Measure.mem_support_iff_forall z).mp hz W (hW.mem_nhds hzW)
    rw [sComonotoneCoupling_univ, Measure.map_apply hQ hW.measurableSet,
      Measure.restrict_apply (hW.measurableSet.preimage hQ)] at hpos
    have hne : ((fun t (k : Fin m) ↦ (μ k).quantile t) ⁻¹' W ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨t, htW, htIoo⟩ := hne
    exact ⟨t, htIoo, htW⟩
  obtain ⟨t₁, ht₁, ht₁a, hbt₁⟩ := hex
    ((isOpen_lt (continuous_apply i) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply j))) hx ⟨hxa, hbx⟩
  obtain ⟨t₂, ht₂, hat₂, ht₂b⟩ := hex
    ((isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply j) continuous_const)) hy ⟨hay, hyb⟩
  rcases le_total t₁ t₂ with hle | hle
  · exact (hbt₁.trans_le ((μ j).monotoneOn_quantile ht₁ ht₂ hle)).not_gt ht₂b
  · exact (hat₂.trans_le ((μ i).monotoneOn_quantile ht₂ ht₁ hle)).not_gt ht₁a

/-- **Remark 8 (multi-marginal comonotone support uniqueness)**: any probability coupling `π` of
`μ : Fin m → Measure ℝ` whose support has no discordant pair equals
`sComonotoneCoupling Set.univ μ`. -/
theorem eq_sComonotoneCoupling_univ_of_monotoneSupport {m : ℕ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {π : Measure (Fin m → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π μ)
    (hmono : ∀ x ∈ π.support, ∀ y ∈ π.support, ∀ i j : Fin m, x i < y i → x j ≤ y j) :
    π = sComonotoneCoupling Set.univ μ := by
  refine ext_pi_of_Iic fun c ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hu : Set.Iic c = Set.univ := Set.eq_univ_of_forall fun x i ↦ Fin.elim0 i
    rw [hu, measure_univ, measure_univ]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    have horth {ρ : Measure (Fin m → ℝ)} [IsProbabilityMeasure ρ]
        (hρ : TauCeti.Measure.IsMultiCoupling ρ μ)
        (hρm : ∀ x ∈ ρ.support, ∀ y ∈ ρ.support, ∀ i j : Fin m, x i < y i → x j ≤ y j) :
        ρ (Set.Iic c) = Finset.univ.inf' hne fun i ↦ μ i (Set.Iic (c i)) := by
      refine le_antisymm (Finset.le_inf' hne _ fun i _ ↦ ?_) ?_
      · rw [← hρ.marginal_eq i, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
        exact measure_mono fun x hx ↦ hx i
      · by_contra hlt; push Not at hlt
        have hex : ∀ i : Fin m, ∃ j : Fin m, 0 < ρ {x | x i ≤ c i ∧ c j < x j} := fun i ↦ by
          have hlt_i : ρ (Set.Iic c) < μ i (Set.Iic (c i)) :=
            hlt.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
          rw [← hρ.marginal_eq i, Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
            at hlt_i
          by_contra hall; push Not at hall
          have hsub : Function.eval i ⁻¹' Set.Iic (c i) ⊆
              Set.Iic c ∪ ⋃ j : Fin m, {x | x i ≤ c i ∧ c j < x j} := fun x hxi ↦ by
            by_cases hall_k : ∀ k, x k ≤ c k
            · exact Or.inl hall_k
            · rw [not_forall] at hall_k; obtain ⟨j, hj⟩ := hall_k
              exact Or.inr (Set.mem_iUnion.mpr ⟨j, hxi, lt_of_not_ge hj⟩)
          have hle := (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_iUnion_fintype_le ρ _)))
          have hsum0 : (∑ j : Fin m, ρ {x | x i ≤ c i ∧ c j < x j}) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ nonpos_iff_eq_zero.mp (hall j)
          rw [hsum0, add_zero] at hle
          exact hlt_i.not_ge hle
        choose f hf using hex
        choose p hp_mem hp_supp using fun i ↦ Measure.nonempty_inter_support_of_pos (hf i)
        have htot : ∀ u ∈ ρ.support, ∀ v ∈ ρ.support, u ≤ v ∨ v ≤ u := fun u hu v hv ↦ by
          by_cases huv : u ≤ v
          · exact Or.inl huv
          · rw [Pi.le_def, not_forall] at huv; obtain ⟨i, hi⟩ := huv
            exact Or.inr fun j ↦ hρm v hv u hu i j (lt_of_not_ge hi)
        have hmin : ∀ (F : Finset (Fin m)), F.Nonempty → ∃ i₀ ∈ F, ∀ k ∈ F, p i₀ ≤ p k := by
          intro F hF
          induction hF using Finset.Nonempty.cons_induction with
          | singleton a =>
            exact ⟨a, Finset.mem_singleton_self a, fun k hk ↦ by
              rcases Finset.mem_singleton.mp hk with rfl; exact le_rfl⟩
          | cons a F _ _ ih =>
            obtain ⟨b, hb, hble⟩ := ih
            rcases htot (p a) (hp_supp a) (p b) (hp_supp b) with hab | hba
            · refine ⟨a, Finset.mem_cons_self a F, fun k hk ↦ ?_⟩
              rcases Finset.mem_cons.mp hk with rfl | hkF
              · exact le_rfl
              · exact hab.trans (hble k hkF)
            · refine ⟨b, Finset.mem_cons_of_mem hb, fun k hk ↦ ?_⟩
              rcases Finset.mem_cons.mp hk with rfl | hkF
              · exact hba
              · exact hble k hkF
        obtain ⟨i₀, _, hi₀⟩ := hmin Finset.univ hne
        exact lt_irrefl _ ((hp_mem i₀).2.trans_le
          ((hi₀ (f i₀) (Finset.mem_univ _) (f i₀)).trans (hp_mem (f i₀)).1))
    rw [horth hπ hmono,
      horth (isMultiCoupling_sComonotoneCoupling Set.univ μ)
        (comonotone_support_sComonotoneCoupling_univ μ)]

/-- **Remark 8 (2D monotone support uniqueness)**: a coupling `π` of probability measures `μ` and
`ν` on `ℝ` has monotone nondecreasing topological support if and only if `π = μ.quantileCoupling ν`.
-/
theorem isMonotoneSupport2D_support_iff_eq_quantileCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    IsMonotoneSupport2D π.support ↔ π = μ.quantileCoupling ν := by
  have _ : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
  let μ₂ : Fin 2 → Measure ℝ := ![μ, ν]
  have hprob₂ : ∀ i, IsProbabilityMeasure (μ₂ i) := fun i ↦ by fin_cases i <;> assumption
  have hqc_eq : (sComonotoneCoupling Set.univ μ₂).map e = μ.quantileCoupling ν := by
    rw [sComonotoneCoupling_univ, Measure.quantileCoupling_def,
      Measure.map_map e.continuous.measurable
        (Measurable.of_eval fun i ↦ Measure.measurable_quantile (μ₂ i))]
    congr 1
  have hmem_supp (ρ : Measure (ℝ × ℝ)) (x : Fin 2 → ℝ) :
      x ∈ (ρ.map e.symm).support ↔ e x ∈ ρ.support := by
    simp only [Measure.mem_support_iff_forall]
    refine ⟨fun hx V hV ↦ ?_, fun hex U hU ↦ ?_⟩
    · obtain ⟨W, hWV, hWo, hexW⟩ := mem_nhds_iff.mp hV
      have hpos := hx (e ⁻¹' W) ((hWo.preimage e.continuous).mem_nhds hexW)
      rw [Measure.map_apply e.symm.continuous.measurable (hWo.preimage e.continuous).measurableSet,
        show e.symm ⁻¹' (e ⁻¹' W) = W by ext; simp] at hpos
      exact hpos.trans_le (measure_mono hWV)
    · obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
      have hpos := hex (e.symm ⁻¹' W) ((hWo.preimage e.symm.continuous).mem_nhds (by simpa))
      rw [← Measure.map_apply e.symm.continuous.measurable hWo.measurableSet] at hpos
      exact hpos.trans_le (measure_mono hWU)
  have hcouple₂ : TauCeti.Measure.IsMultiCoupling (π.map e.symm) μ₂ := ⟨fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) e.symm.continuous.measurable]
    fin_cases i
    · exact hπ.fst_eq
    · exact hπ.snd_eq⟩
  have _ : IsProbabilityMeasure (π.map e.symm) := hcouple₂.isProbabilityMeasure 0
  refine ⟨fun hmono ↦ ?_, fun h ↦ ?_⟩
  · have hm₂ : ∀ x ∈ (π.map e.symm).support, ∀ y ∈ (π.map e.symm).support,
        ∀ i j : Fin 2, x i < y i → x j ≤ y j := by
      intro x hx y hy i j hij
      rw [hmem_supp] at hx hy
      have hm := isMonotoneSupport2D_iff.mp hmono
      fin_cases i <;> fin_cases j
      · exact hij.le
      · exact hm (e x) hx (e y) hy hij
      · exact le_of_not_gt fun hlt ↦ hij.not_ge (hm (e y) hy (e x) hx hlt)
      · exact hij.le
    have heq := @eq_sComonotoneCoupling_univ_of_monotoneSupport 2 μ₂ hprob₂ _ _ hcouple₂ hm₂
    calc π = (π.map e.symm).map e := by
          rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
            e.self_comp_symm, Measure.map_id]
      _ = (sComonotoneCoupling Set.univ μ₂).map e := by rw [heq]
      _ = μ.quantileCoupling ν := hqc_eq
  · subst h; rw [isMonotoneSupport2D_iff]
    intro p hp q hq hpq
    have hinv : ((μ.quantileCoupling ν).map e.symm) = sComonotoneCoupling Set.univ μ₂ := by
      rw [← hqc_eq, Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
        e.symm_comp_self, Measure.map_id]
    have hx : e.symm p ∈ (sComonotoneCoupling Set.univ μ₂).support := by
      rw [← hinv, hmem_supp, e.apply_symm_apply]; exact hp
    have hy : e.symm q ∈ (sComonotoneCoupling Set.univ μ₂).support := by
      rw [← hinv, hmem_supp, e.apply_symm_apply]; exact hq
    exact comonotone_support_sComonotoneCoupling_univ μ₂ _ hx _ hy 0 1 hpq

private def interpVec {m : ℕ} (S : Finset (Fin m)) (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ by classical exact if k ∈ S then v k else u k

private lemma hline_hasDerivAt {m : ℕ} {f : (Fin m → ℝ) → ℝ} (p : Fin m → ℝ) (k : Fin m)
    (r : ℝ) (hdf : DifferentiableAt ℝ f (p + r • Pi.single k 1)) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • Pi.single k 1))
      (fderiv ℝ f (p + r • Pi.single k 1) (Pi.single k 1)) r := by
  have haff : HasDerivAt (fun t : ℝ ↦ p + t • Pi.single k (1 : ℝ)) (Pi.single k 1) r := by
    simpa using ((hasDerivAt_id r).smul_const (Pi.single k (1 : ℝ))).const_add p
  exact hdf.hasFDerivAt.comp_hasDerivAt r haff

private lemma seg_mem_box {m : ℕ} {a b z : Fin m → ℝ} (hz : z ∈ box a b) {k : Fin m} {d : ℝ}
    (htop : z + d • Pi.single k 1 ∈ box a b) {t : ℝ} (ht : t ∈ Set.Icc 0 d) :
    z + t • Pi.single k (1 : ℝ) ∈ box a b := by
  rw [mem_box_iff] at hz htop ⊢
  intro l
  have hzl := hz l; have htl := htop l
  by_cases hlk : l = k
  · subst hlk; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      at htl ⊢
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hlk, mul_zero,
      add_zero] at htl ⊢
    exact hzl

private lemma partialDeriv_step_mvt {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hc2 : IsC2OnBox a b s) {z : Fin m → ℝ} (hz : z ∈ box a b) (i j : Fin m) {d : ℝ}
    (hd : 0 < d) (htop : z + d • Pi.single j 1 ∈ box a b) :
    ∃ w ∈ box a b,
      partialDeriv i s (z + d • Pi.single j 1) - partialDeriv i s z = d * mixedPartial j i s w := by
  rw [isC2OnBox_iff] at hc2
  let h : ℝ → ℝ := fun t ↦ partialDeriv i s (z + t • Pi.single j 1)
  let h' : ℝ → ℝ := fun t ↦ mixedPartial j i s (z + t • Pi.single j 1)
  have hh_deriv : ∀ t ∈ Set.Icc 0 d, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hw := hc2 _ (seg_mem_box hz htop ht)
    let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
    have hdf : DifferentiableAt ℝ (partialDeriv i s) (z + t • Pi.single j 1) := by
      rw [partialDeriv_def]
      exact ev.hasFDerivAt.differentiableAt.comp _
        ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    dsimp only [h, h']; rw [mixedPartial_apply]
    exact hline_hasDerivAt z j t hdf
  obtain ⟨t₀, ht₀, hsl⟩ := exists_hasDerivAt_eq_slope h h' hd
    (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hh_deriv t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨z + t₀ • Pi.single j 1, seg_mem_box hz htop ⟨ht₀.1.le, ht₀.2.le⟩, ?_⟩
  have heq : h d - h 0 = d * h' t₀ := by rw [hsl, sub_zero, mul_div_cancel₀ _ hd.ne']
  simpa [h, h'] using heq

private lemma partialDeriv_mono_of_supermodular {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hs : IsSupermodularOn a b s) {i : Fin m} {u v : Fin m → ℝ} (hu : u ∈ box a b)
    (hv : v ∈ box a b) (huv : u ≤ v) (hui : u i = v i) :
    partialDeriv i s u ≤ partialDeriv i s v := by
  classical
  have hbox_S (S : Finset (Fin m)) : interpVec S u v ∈ box a b := by
    rw [mem_box_iff] at hu hv ⊢
    intro k; simp only [interpVec]; split_ifs <;> [exact hv k; exact hu k]
  have hind : ∀ S : Finset (Fin m), partialDeriv i s u ≤ partialDeriv i s (interpVec S u v) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have he : interpVec ∅ u v = u := by ext k; simp [interpVec]
      rw [he]
    | @insert j S hjS ih =>
      have hstep_eq : interpVec (insert j S) u v =
          interpVec S u v + (v j - u j) • Pi.single j 1 := by
        ext k; simp only [interpVec, Finset.mem_insert, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hkj : k = j
        · subst hkj; simp [hjS]
        · simp [hkj]
      rcases eq_or_lt_of_le (huv j) with hjeq | hjlt
      · rw [hstep_eq, sub_eq_zero.mpr hjeq.symm, zero_smul, add_zero]; exact ih
      · have hji : j ≠ i := fun h ↦ by subst h; exact hjlt.ne hui
        obtain ⟨w, hw, hmvt⟩ := partialDeriv_step_mvt (isSupermodularOn_iff.mp hs).1 (hbox_S S)
          i j (sub_pos.mpr hjlt) (hstep_eq ▸ hbox_S (insert j S))
        have hnn := mul_nonneg (sub_pos.mpr hjlt).le ((isSupermodularOn_iff.mp hs).2 j i hji w hw)
        rw [hstep_eq]; linarith
  have huniv : interpVec Finset.univ u v = v := by ext k; simp [interpVec]
  simpa [huniv] using hind Finset.univ

private lemma s_step_mono {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hs : IsSupermodularOn a b s) {i : Fin m} {u v : Fin m → ℝ} {d : ℝ} (hd : 0 < d)
    (hu : u ∈ box a b) (hv : v ∈ box a b) (huv : u ≤ v) (hui : u i = v i)
    (hvt : v + d • Pi.single i 1 ∈ box a b) :
    s (u + d • Pi.single i 1) - s u ≤ s (v + d • Pi.single i 1) - s v := by
  have hut : u + d • Pi.single i 1 ∈ box a b := by
    rw [mem_box_iff] at hu hvt ⊢
    intro k; by_cases hki : k = i
    · subst hki; simpa [hui] using hvt k
    · simpa [Pi.single_eq_of_ne hki] using hu k
  have hc2 := isC2OnBox_iff.mp (isSupermodularOn_iff.mp hs).1
  let g : ℝ → ℝ := fun t ↦ s (v + t • Pi.single i 1) - s (u + t • Pi.single i 1)
  let g' : ℝ → ℝ := fun t ↦
    partialDeriv i s (v + t • Pi.single i 1) - partialDeriv i s (u + t • Pi.single i 1)
  have hg_d : ∀ t ∈ Set.Icc 0 d, HasDerivAt g (g' t) t := fun t ht ↦ by
    dsimp only [g, g']; rw [partialDeriv_apply, partialDeriv_apply]
    exact (hline_hasDerivAt v i t ((hc2 _ (seg_mem_box hv hvt ht)).differentiableAt
      (by norm_num))).sub
      (hline_hasDerivAt u i t ((hc2 _ (seg_mem_box hu hut ht)).differentiableAt (by norm_num)))
  obtain ⟨t₀, ht₀, hsl⟩ := exists_hasDerivAt_eq_slope g g' hd
    (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_d t ⟨ht.1.le, ht.2.le⟩)
  have hge0 : 0 ≤ g' t₀ := sub_nonneg.mpr <| partialDeriv_mono_of_supermodular hs
    (seg_mem_box hu hut ⟨ht₀.1.le, ht₀.2.le⟩) (seg_mem_box hv hvt ⟨ht₀.1.le, ht₀.2.le⟩)
    (fun k ↦ by simp only [Pi.add_apply]; linarith [huv k]) (by simp [hui])
  have heq : g d - g 0 = d * g' t₀ := by rw [hsl, sub_zero, mul_div_cancel₀ _ hd.ne']
  have hnn : 0 ≤ g d - g 0 := heq ▸ mul_nonneg hd.le hge0
  simp only [g, zero_smul, add_zero] at hnn; linarith

/-- **Lattice supermodularity**: for any `s` satisfying `IsSupermodularOn a b s` and any
`x, y ∈ box a b`, `s x + s y ≤ s (x ⊓ y) + s (x ⊔ y)`. -/
theorem IsSupermodularOn.lattice_ineq {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hs : IsSupermodularOn a b s) {x y : Fin m → ℝ} (hx : x ∈ box a b) (hy : y ∈ box a b) :
    s x + s y ≤ s (x ⊓ y) + s (x ⊔ y) := by
  classical
  have hinf : x ⊓ y ∈ box a b := mem_box_iff.mpr fun k ↦
    ⟨le_min (mem_box_iff.mp hx k).1 (mem_box_iff.mp hy k).1,
      min_le_of_left_le (mem_box_iff.mp hx k).2⟩
  have hsup : x ⊔ y ∈ box a b := mem_box_iff.mpr fun k ↦
    ⟨le_max_of_le_left (mem_box_iff.mp hx k).1,
      max_le (mem_box_iff.mp hx k).2 (mem_box_iff.mp hy k).2⟩
  have huS (S : Finset (Fin m)) : interpVec S (x ⊓ y) y ∈ box a b := mem_box_iff.mpr fun k ↦ by
    simp only [interpVec]; split_ifs <;> [exact mem_box_iff.mp hy k; exact mem_box_iff.mp hinf k]
  have hvS (S : Finset (Fin m)) : interpVec S x (x ⊔ y) ∈ box a b := mem_box_iff.mpr fun k ↦ by
    simp only [interpVec]; split_ifs <;> [exact mem_box_iff.mp hsup k; exact mem_box_iff.mp hx k]
  have huvS (S : Finset (Fin m)) : interpVec S (x ⊓ y) y ≤ interpVec S x (x ⊔ y) := fun k ↦ by
    simp only [interpVec, Pi.inf_apply, Pi.sup_apply]
    split_ifs <;> [exact le_max_right _ _; exact min_le_left _ _]
  have hind : ∀ S : Finset (Fin m),
      s (interpVec S (x ⊓ y) y) - s (x ⊓ y) ≤ s (interpVec S x (x ⊔ y)) - s x := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have h1 : interpVec ∅ (x ⊓ y) y = x ⊓ y := by ext k; simp [interpVec]
      have h2 : interpVec ∅ x (x ⊔ y) = x := by ext k; simp [interpVec]
      rw [h1, h2, sub_self, sub_self]
    | @insert i S hiS ih =>
      rcases le_or_gt (y i) (x i) with hle | hlt
      · have h1 : interpVec (insert i S) (x ⊓ y) y = interpVec S (x ⊓ y) y := by
          ext k; simp only [interpVec, Finset.mem_insert, Pi.inf_apply]
          by_cases hki : k = i
          · subst hki; simp [hiS, min_eq_right hle]
          · simp [hki]
        have h2 : interpVec (insert i S) x (x ⊔ y) = interpVec S x (x ⊔ y) := by
          ext k; simp only [interpVec, Finset.mem_insert, Pi.sup_apply]
          by_cases hki : k = i
          · subst hki; simp [hiS, max_eq_left hle]
          · simp [hki]
        rw [h1, h2]; exact ih
      · have hu_eq : interpVec (insert i S) (x ⊓ y) y =
            interpVec S (x ⊓ y) y + (y i - x i) • Pi.single i 1 := by
          ext k; simp only [interpVec, Finset.mem_insert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.inf_apply]
          by_cases hki : k = i
          · subst hki; simp [hiS, min_eq_left hlt.le]
          · simp [hki]
        have hv_eq : interpVec (insert i S) x (x ⊔ y) =
            interpVec S x (x ⊔ y) + (y i - x i) • Pi.single i 1 := by
          ext k; simp only [interpVec, Finset.mem_insert, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.sup_apply]
          by_cases hki : k = i
          · subst hki; simp [hiS, max_eq_right hlt.le]
          · simp [hki]
        have hui : interpVec S (x ⊓ y) y i = interpVec S x (x ⊔ y) i := by
          simp [interpVec, hiS, min_eq_left hlt.le]
        have hstep := s_step_mono hs (sub_pos.mpr hlt) (huS S) (hvS S) (huvS S) hui
          (hv_eq ▸ hvS (insert i S))
        rw [hu_eq, hv_eq]; linarith
  have h1 : interpVec Finset.univ (x ⊓ y) y = y := by ext k; simp [interpVec]
  have h2 : interpVec Finset.univ x (x ⊔ y) = x ⊔ y := by ext k; simp [interpVec]
  have hfin := hind Finset.univ; rw [h1, h2] at hfin; linarith

/-- **Strict lattice supermodularity**: if `IsStrictlySupermodularOn a b s`, `x, y ∈ box a b`, and
`x` and `y` are incomparable (`x i₀ < y i₀` and `y j₀ < x j₀`), then
`s x + s y < s (x ⊓ y) + s (x ⊔ y)`. -/
theorem IsStrictlySupermodularOn.lattice_strict_ineq {m : ℕ} {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hs : IsStrictlySupermodularOn a b s) {x y : Fin m → ℝ}
    (hx : x ∈ box a b) (hy : y ∈ box a b) {i₀ j₀ : Fin m}
    (hij : x i₀ < y i₀) (hji : y j₀ < x j₀) :
    s x + s y < s (x ⊓ y) + s (x ⊔ y) := by
  classical
  have hsm : IsSupermodularOn a b s := isSupermodularOn_iff.mpr
    ⟨(isStrictlySupermodularOn_iff.mp hs).1,
      fun i j hne z hz ↦ ((isStrictlySupermodularOn_iff.mp hs).2 i j hne z hz).le⟩
  have hne_ji : j₀ ≠ i₀ := fun h ↦ by subst h; exact hij.not_gt hji
  let S' := (Finset.univ : Finset (Fin m)).erase i₀
  let u₀ := interpVec S' (x ⊓ y) y
  let v₀ := interpVec S' x (x ⊔ y)
  have hinf : x ⊓ y ∈ box a b := mem_box_iff.mpr fun k ↦
    ⟨le_min (mem_box_iff.mp hx k).1 (mem_box_iff.mp hy k).1,
      min_le_of_left_le (mem_box_iff.mp hx k).2⟩
  have hsup : x ⊔ y ∈ box a b := mem_box_iff.mpr fun k ↦
    ⟨le_max_of_le_left (mem_box_iff.mp hx k).1,
      max_le (mem_box_iff.mp hx k).2 (mem_box_iff.mp hy k).2⟩
  have hu₀_box : u₀ ∈ box a b := mem_box_iff.mpr fun k ↦ by
    simp only [u₀, interpVec]
    split_ifs <;> [exact mem_box_iff.mp hy k; exact mem_box_iff.mp hinf k]
  have hv₀_box : v₀ ∈ box a b := mem_box_iff.mpr fun k ↦ by
    simp only [v₀, interpVec]
    split_ifs <;> [exact mem_box_iff.mp hsup k; exact mem_box_iff.mp hx k]
  have hu₀_inf_x : u₀ ⊓ x = x ⊓ y := by
    ext k; simp only [Pi.inf_apply, u₀, interpVec, S', Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hki : k = i₀
    · subst hki; simp [min_eq_left hij.le]
    · simp [hki, min_comm]
  have hu₀_sup_x : u₀ ⊔ x = v₀ := by
    ext k; simp only [Pi.sup_apply, u₀, v₀, interpVec, S', Finset.mem_erase, Finset.mem_univ,
      and_true]
    by_cases hki : k = i₀
    · subst hki; simp
    · simp [hki, max_comm]
  have hle_prefix : s u₀ + s x ≤ s (x ⊓ y) + s v₀ := by
    simpa [hu₀_inf_x, hu₀_sup_x] using hsm.lattice_ineq hu₀_box hx
  have hy_eq : y = u₀ + (y i₀ - x i₀) • Pi.single i₀ 1 := by
    ext k; simp only [u₀, interpVec, S', Finset.mem_erase, Finset.mem_univ, and_true, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.inf_apply]
    by_cases hki : k = i₀
    · subst hki; simp [min_eq_left hij.le]
    · simp [hki]
  have hsup_eq : x ⊔ y = v₀ + (y i₀ - x i₀) • Pi.single i₀ 1 := by
    ext k; simp only [v₀, interpVec, S', Finset.mem_erase, Finset.mem_univ, and_true, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sup_apply]
    by_cases hki : k = i₀
    · subst hki; simp [max_eq_right hij.le]
    · simp [hki]
  have hc2 := isC2OnBox_iff.mp (isStrictlySupermodularOn_iff.mp hs).1
  let d := y i₀ - x i₀
  have hd : 0 < d := sub_pos.mpr hij
  let g : ℝ → ℝ := fun t ↦ s (v₀ + t • Pi.single i₀ 1) - s (u₀ + t • Pi.single i₀ 1)
  let g' : ℝ → ℝ := fun t ↦
    partialDeriv i₀ s (v₀ + t • Pi.single i₀ 1) - partialDeriv i₀ s (u₀ + t • Pi.single i₀ 1)
  have hg_d : ∀ t ∈ Set.Icc 0 d, HasDerivAt g (g' t) t := fun t ht ↦ by
    dsimp only [g, g']; rw [partialDeriv_apply, partialDeriv_apply]
    exact (hline_hasDerivAt v₀ i₀ t
      ((hc2 _ (seg_mem_box hv₀_box (hsup_eq ▸ hsup) ht)).differentiableAt (by norm_num))).sub
      (hline_hasDerivAt u₀ i₀ t ((hc2 _ (seg_mem_box hu₀_box (hy_eq ▸ hy) ht)).differentiableAt
        (by norm_num)))
  obtain ⟨t₀, ht₀, hsl⟩ := exists_hasDerivAt_eq_slope g g' hd
    (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_d t ⟨ht.1.le, ht.2.le⟩)
  let ut := u₀ + t₀ • Pi.single i₀ 1
  let vt := v₀ + t₀ • Pi.single i₀ 1
  let wt := ut + (x j₀ - y j₀) • Pi.single j₀ 1
  have hut_box : ut ∈ box a b := seg_mem_box hu₀_box (hy_eq ▸ hy) ⟨ht₀.1.le, ht₀.2.le⟩
  have hvt_box : vt ∈ box a b := seg_mem_box hv₀_box (hsup_eq ▸ hsup) ⟨ht₀.1.le, ht₀.2.le⟩
  have huv₀ : u₀ ≤ v₀ := fun k ↦ by
    simp only [u₀, v₀, interpVec, Pi.inf_apply, Pi.sup_apply]
    split_ifs <;> [exact le_max_right _ _; exact min_le_left _ _]
  have hwt_le_vt : wt ≤ vt := fun k ↦ by
    by_cases hkj : k = j₀
    · subst hkj
      have hu₀j : u₀ k = y k := by simp [u₀, interpVec, S', hne_ji]
      have hv₀j : v₀ k = x k := by simp [v₀, interpVec, S', hne_ji, max_eq_left hji.le]
      simp only [wt, ut, vt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hne_ji, mul_one, mul_zero, add_zero, hu₀j, hv₀j]
      linarith
    · simp only [wt, ut, vt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hkj,
        mul_zero, add_zero]
      linarith [huv₀ k]
  have hwt_box : wt ∈ box a b := mem_box_iff.mpr fun k ↦
    ⟨(mem_box_iff.mp hut_box k).1.trans (by
      simp only [wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkj : k = j₀
      · subst hkj; simp [sub_nonneg.mpr hji.le]
      · simp [hkj]),
     (hwt_le_vt k).trans (mem_box_iff.mp hvt_box k).2⟩
  obtain ⟨z₀, hz₀, hmvt_j⟩ := partialDeriv_step_mvt (isStrictlySupermodularOn_iff.mp hs).1
    hut_box i₀ j₀ (sub_pos.mpr hji) hwt_box
  have hpd_pos : partialDeriv i₀ s ut < partialDeriv i₀ s wt := by
    have hp := mul_pos (sub_pos.mpr hji)
      ((isStrictlySupermodularOn_iff.mp hs).2 j₀ i₀ hne_ji z₀ hz₀)
    linarith
  have hwt_i₀ : wt i₀ = vt i₀ := by
    simp [wt, ut, vt, Pi.single_eq_of_ne hne_ji.symm, u₀, v₀, interpVec, S', min_eq_left hij.le]
  have hpd_mono : partialDeriv i₀ s wt ≤ partialDeriv i₀ s vt :=
    partialDeriv_mono_of_supermodular hsm hwt_box hvt_box hwt_le_vt hwt_i₀
  have hg'_pos : 0 < g' t₀ := by dsimp [g', ut, vt]; linarith
  have hg_diff : 0 < g d - g 0 := by
    have heq : g d - g 0 = d * g' t₀ := by rw [hsl, sub_zero, mul_div_cancel₀ _ hd.ne']
    rw [heq]; exact mul_pos hd hg'_pos
  simp only [g, d, zero_smul, add_zero, ← hy_eq, ← hsup_eq] at hg_diff
  linarith

private lemma isCompact_box {m : ℕ} (a b : Fin m → ℝ) : IsCompact (box a b) := by
  rw [box_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma continuousOn_of_isC2OnBox {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hc2 : IsC2OnBox a b s) : ContinuousOn s (box a b) :=
  fun x hx ↦ ((isC2OnBox_iff.mp hc2) x hx).continuousAt.continuousWithinAt

private lemma measure_compl_box_eq_zero {m : ℕ} {a b : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    π (box a b)ᶜ = 0 := by
  have hsub : (box a b)ᶜ ⊆ ⋃ i : Fin m, Function.eval i ⁻¹' (Set.Icc (a i) (b i))ᶜ := fun x hx ↦ by
    rw [Set.mem_compl_iff, mem_box_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine nonpos_iff_eq_zero.mp
    ((measure_mono hsub).trans ((measure_iUnion_fintype_le π _).trans ?_))
  have hz : ∀ i : Fin m, π (Function.eval i ⁻¹' (Set.Icc (a i) (b i))ᶜ) = 0 := fun i ↦ by
    rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl, hπ.marginal_eq i,
      prob_compl_eq_zero_iff measurableSet_Icc]
    exact hsupp i
  simp only [hz, Finset.sum_const_zero, le_refl]

private lemma ae_mem_box {m : ℕ} {a b : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    ∀ᵐ x ∂π, x ∈ box a b :=
  ae_iff.mpr (measure_compl_box_eq_zero hsupp hπ)

private lemma support_subset_box {m : ℕ} {a b : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    π.support ⊆ box a b := fun x hx ↦
  Classical.not_not.mp fun hnx ↦ (measure_compl_box_eq_zero hsupp hπ).not_gt
    ((Measure.mem_support_iff_forall x).mp hx _
      ((isCompact_box a b).isClosed.isOpen_compl.mem_nhds hnx))

private lemma integrable_of_isC2OnBox {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hc2 : IsC2OnBox a b s) {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) {π : Measure (Fin m → ℝ)}
    [IsProbabilityMeasure π] (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    Integrable s π := by
  have hon : IntegrableOn s (box a b) π :=
    (continuousOn_of_isC2OnBox hc2).integrableOn_compact (isCompact_box a b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_box hsupp hπ)] at hon

/-- **Support optimality inequality**: if `π` is an optimal multi-marginal plan for `C^2` surplus
`s` on `box a b` and marginals `μ` supported on `[a i, b i]`, then
`s (x ⊓ y) + s (x ⊔ y) ≤ s x + s y` for all `x, y ∈ π.support`. -/
theorem IsOptimalMultiPlan.lattice_ineq_support {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hc2 : IsC2OnBox a b s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hopt : IsOptimalMultiPlan μ s π)
    {x₀ y₀ : Fin m → ℝ} (hx₀ : x₀ ∈ π.support) (hy₀ : y₀ ∈ π.support) :
    s (x₀ ⊓ y₀) + s (x₀ ⊔ y₀) ≤ s x₀ + s y₀ := by
  rw [isOptimalMultiPlan_iff] at hopt
  have _ : IsProbabilityMeasure π := hopt.1.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  by_cases hxy : x₀ = y₀
  · subst hxy; simp
  by_contra hgt; push Not at hgt
  have hsupp_box := support_subset_box hsupp hopt.1
  let δ := (s (x₀ ⊓ y₀) + s (x₀ ⊔ y₀) - s x₀ - s y₀) / 4
  let F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ s (p.1 ⊓ p.2) + s (p.1 ⊔ p.2) - s p.1 - s p.2
  have hcont_s := continuousOn_of_isC2OnBox hc2
  have hbox_inf : Set.MapsTo (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 ⊓ p.2)
      (box a b ×ˢ box a b) (box a b) := fun p hp ↦ mem_box_iff.mpr fun k ↦
    ⟨le_min (mem_box_iff.mp hp.1 k).1 (mem_box_iff.mp hp.2 k).1,
      min_le_of_left_le (mem_box_iff.mp hp.1 k).2⟩
  have hbox_sup : Set.MapsTo (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 ⊔ p.2)
      (box a b ×ˢ box a b) (box a b) := fun p hp ↦ mem_box_iff.mpr fun k ↦
    ⟨le_max_of_le_left (mem_box_iff.mp hp.1 k).1,
      max_le (mem_box_iff.mp hp.1 k).2 (mem_box_iff.mp hp.2 k).2⟩
  have hcont_F : ContinuousOn F (box a b ×ˢ box a b) :=
    ((hcont_s.comp (continuous_fst.inf continuous_snd).continuousOn hbox_inf).add
      (hcont_s.comp (continuous_fst.sup continuous_snd).continuousOn hbox_sup)).sub
      (hcont_s.comp continuous_fst.continuousOn Set.mapsTo_fst_prod) |>.sub
      (hcont_s.comp continuous_snd.continuousOn Set.mapsTo_snd_prod)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousOn_iff.mp hcont_F (x₀, y₀)
    ⟨hsupp_box hx₀, hsupp_box hy₀⟩ δ (by dsimp [δ]; linarith)
  obtain ⟨U₂, V₂, hU₂, hV₂, hxU₂, hyV₂, hdisj_UV⟩ := t2_separation hxy
  let U := Metric.ball x₀ r ∩ U₂; let V := Metric.ball y₀ r ∩ V₂
  have hU : IsOpen U := Metric.isOpen_ball.inter hU₂
  have hV : IsOpen V := Metric.isOpen_ball.inter hV₂
  have hdisj : Disjoint U V := hdisj_UV.mono Set.inter_subset_right Set.inter_subset_right
  have hα_pos : 0 < π U :=
    (Measure.mem_support_iff_forall x₀).mp hx₀ U (hU.mem_nhds ⟨Metric.mem_ball_self hr_pos, hxU₂⟩)
  have hβ_pos : 0 < π V :=
    (Measure.mem_support_iff_forall y₀).mp hy₀ V (hV.mem_nhds ⟨Metric.mem_ball_self hr_pos, hyV₂⟩)
  have hα_top : π U ≠ (∞ : ℝ≥0∞) := measure_ne_top π U
  have hβ_top : π V ≠ (∞ : ℝ≥0∞) := measure_ne_top π V
  let c : ℝ≥0∞ := min (π U) (π V)
  have hc_pos : 0 < c := lt_min hα_pos hβ_pos
  have hc_top : c ≠ (∞ : ℝ≥0∞) := (min_le_left _ _).trans_lt hα_top.lt_top |>.ne
  let μU := (π U)⁻¹ • π.restrict U; let μV := (π V)⁻¹ • π.restrict V
  have _ : IsProbabilityMeasure μU := ⟨by simp [μU, ENNReal.inv_mul_cancel hα_pos.ne' hα_top]⟩
  have _ : IsProbabilityMeasure μV := ⟨by simp [μV, ENNReal.inv_mul_cancel hβ_pos.ne' hβ_top]⟩
  let ρ := μU.prod μV
  let π_rem :=
    π.restrict (U ∪ V)ᶜ + (1 - c * (π U)⁻¹) • π.restrict U + (1 - c * (π V)⁻¹) • π.restrict V
  have hπ_decomp : π = π_rem + c • (ρ.map Prod.fst + ρ.map Prod.snd) := by
    have hU_eq : (1 - c * (π U)⁻¹) • π.restrict U + c • μU = π.restrict U := by
      dsimp only [μU]; rw [smul_smul, ← add_smul,
        tsub_add_cancel_of_le ((ENNReal.mul_inv_le_iff hα_pos.ne' hα_top).mpr
          (by rw [one_mul]; exact min_le_left (π U) (π V))), one_smul]
    have hV_eq : (1 - c * (π V)⁻¹) • π.restrict V + c • μV = π.restrict V := by
      dsimp only [μV]; rw [smul_smul, ← add_smul,
        tsub_add_cancel_of_le ((ENNReal.mul_inv_le_iff hβ_pos.ne' hβ_top).mpr
          (by rw [one_mul]; exact min_le_right (π U) (π V))), one_smul]
    have hsplit : π.restrict (U ∪ V)ᶜ + π.restrict U + π.restrict V = π := by
      rw [add_assoc, ← Measure.restrict_union hdisj hV.measurableSet, add_comm,
        Measure.restrict_add_restrict_compl (hU.union hV).measurableSet]
    rw [show ρ.map Prod.fst = μU by simp [ρ], show ρ.map Prod.snd = μV by simp [ρ]]
    ext E _; have hs := congrArg (fun m : Measure (Fin m → ℝ) ↦ m E) hsplit
    have u1 := congrArg (fun m : Measure (Fin m → ℝ) ↦ m E) hU_eq
    have v1 := congrArg (fun m : Measure (Fin m → ℝ) ↦ m E) hV_eq
    simp only [π_rem, add_apply, smul_apply, smul_eq_mul] at hs u1 v1 ⊢
    calc π E = (π.restrict (U ∪ V)ᶜ) E + (π.restrict U) E + (π.restrict V) E := hs.symm
      _ = (π.restrict (U ∪ V)ᶜ) E + ((1 - c * (π U)⁻¹) * (π.restrict U) E + c * μU E) +
            ((1 - c * (π V)⁻¹) * (π.restrict V) E + c * μV E) := by rw [u1, v1]
      _ = _ := by ring
  let minMap : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) := fun p ↦ p.1 ⊓ p.2
  let maxMap : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) := fun p ↦ p.1 ⊔ p.2
  have hmin_m : Measurable minMap := (continuous_fst.inf continuous_snd).measurable
  have hmax_m : Measurable maxMap := (continuous_fst.sup continuous_snd).measurable
  let π' := π_rem + c • (ρ.map minMap + ρ.map maxMap)
  have hcouple' : TauCeti.Measure.IsMultiCoupling π' μ := ⟨fun k ↦ by
    rw [← hopt.1.marginal_eq k]; ext A hA
    have hm_k : Measurable (Function.eval k : (Fin m → ℝ) → ℝ) := measurable_pi_apply k
    rw [Measure.map_apply hm_k hA, Measure.map_apply hm_k hA]
    have hswap : (ρ.map minMap) (Function.eval k ⁻¹' A) +
        (ρ.map maxMap) (Function.eval k ⁻¹' A) =
        (ρ.map Prod.fst) (Function.eval k ⁻¹' A) +
          (ρ.map Prod.snd) (Function.eval k ⁻¹' A) := by
      simp only [Measure.map_apply hmin_m (hm_k hA),
        Measure.map_apply hmax_m (hm_k hA), Measure.map_apply measurable_fst (hm_k hA),
        Measure.map_apply measurable_snd (hm_k hA),
        ← lintegral_indicator_one (hmin_m (hm_k hA)),
        ← lintegral_indicator_one (hmax_m (hm_k hA)),
        ← lintegral_indicator_one (measurable_fst (hm_k hA)),
        ← lintegral_indicator_one (measurable_snd (hm_k hA)),
        ← lintegral_add_left (measurable_one.indicator (hmin_m (hm_k hA))),
        ← lintegral_add_left (measurable_one.indicator (measurable_fst (hm_k hA)))]
      refine lintegral_congr fun ⟨u, v⟩ ↦ ?_
      classical
      simp only [Set.indicator_apply, Set.mem_preimage, Function.eval, minMap, maxMap,
        Pi.inf_apply, Pi.sup_apply, Pi.one_apply]
      rcases le_total (u k) (v k) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, add_comm]
    have hd := congrArg (fun m : Measure (Fin m → ℝ) ↦ m (Function.eval k ⁻¹' A)) hπ_decomp
    simp only [π', add_apply, smul_apply] at hd ⊢; rw [hd, hswap]⟩
  have _ : IsProbabilityMeasure π' := hcouple'.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  have hint' : Integrable s π' := integrable_of_isC2OnBox hc2 hsupp hcouple'
  have hint_rem : Integrable s π_rem := hint'.left_of_add_measure
  have hint_old : Integrable s (ρ.map Prod.fst + ρ.map Prod.snd) := by
    have hle_old : c • (ρ.map Prod.fst + ρ.map Prod.snd) ≤ π :=
      hπ_decomp ▸ Measure.le_add_left le_rfl
    exact (integrable_smul_measure hc_pos.ne' hc_top).mp (hopt.2.1.mono_measure hle_old)
  have hint_new : Integrable s (ρ.map minMap + ρ.map maxMap) :=
    (integrable_smul_measure hc_pos.ne' hc_top).mp hint'.right_of_add_measure
  have hf1 : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ s p.1) ρ :=
    (integrable_map_measure hint_old.left_of_add_measure.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint_old.left_of_add_measure
  have hf2 : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ s p.2) ρ :=
    (integrable_map_measure hint_old.right_of_add_measure.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint_old.right_of_add_measure
  have hn1 : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ s (minMap p)) ρ :=
    (integrable_map_measure hint_new.left_of_add_measure.aestronglyMeasurable
      hmin_m.aemeasurable).mp hint_new.left_of_add_measure
  have hn2 : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ s (maxMap p)) ρ :=
    (integrable_map_measure hint_new.right_of_add_measure.aestronglyMeasurable
      hmax_m.aemeasurable).mp hint_new.right_of_add_measure
  have hae_ρ : ∀ᵐ p ∂ρ, 2 * δ ≤ F p := by
    have hbx_c := (isCompact_box a b).isClosed.measurableSet.compl
    have hU_ae : ∀ᵐ x ∂μU, x ∈ U ∩ box a b := by
      rw [ae_iff]; change μU (U ∩ box a b)ᶜ = 0; rw [Set.compl_inter]
      refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
      simp [μU, Measure.restrict_apply hU.measurableSet.compl, Measure.restrict_apply hbx_c,
        measure_mono_null Set.inter_subset_left (measure_compl_box_eq_zero hsupp hopt.1)]
    have hV_ae : ∀ᵐ y ∂μV, y ∈ V ∩ box a b := by
      rw [ae_iff]; change μV (V ∩ box a b)ᶜ = 0; rw [Set.compl_inter]
      refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
      simp [μV, Measure.restrict_apply hV.measurableSet.compl, Measure.restrict_apply hbx_c,
        measure_mono_null Set.inter_subset_left (measure_compl_box_eq_zero hsupp hopt.1)]
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hU_ae,
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hV_ae]
      with p ⟨hpU, hbx1⟩ ⟨hpV, hbx2⟩
    have hdist : dist p (x₀, y₀) < r :=
      max_lt (Metric.mem_ball.mp hpU.1) (Metric.mem_ball.mp hpV.1)
    have hdF : |F p - F (x₀, y₀)| < δ :=
      Real.dist_eq (F p) (F (x₀, y₀)) ▸ hr_ball p ⟨hbx1, hbx2⟩ hdist
    have hlow := (abs_lt.mp hdF).1
    dsimp [F, δ] at hlow ⊢; linarith
  have hint_F : Integrable F ρ := by
    convert (hn1.add hn2).sub (hf1.add hf2) using 1; ext p; dsimp [F, minMap, maxMap]; ring
  have hF_pos : 2 * δ ≤ ∫ p, F p ∂ρ := by
    simpa using integral_mono_ae (integrable_const (2 * δ)) hint_F hae_ρ
  have hdiff_F : ∫ p, F p ∂ρ =
      ∫ z, s z ∂(ρ.map minMap + ρ.map maxMap) - ∫ z, s z ∂(ρ.map Prod.fst + ρ.map Prod.snd) := by
    rw [integral_add_measure hint_new.left_of_add_measure hint_new.right_of_add_measure,
      integral_map hmin_m.aemeasurable hint_new.left_of_add_measure.aestronglyMeasurable,
      integral_map hmax_m.aemeasurable hint_new.right_of_add_measure.aestronglyMeasurable,
      integral_add_measure hint_old.left_of_add_measure hint_old.right_of_add_measure,
      integral_map measurable_fst.aemeasurable hint_old.left_of_add_measure.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hint_old.right_of_add_measure.aestronglyMeasurable,
      ← integral_add hn1 hn2, ← integral_add hf1 hf2,
      ← integral_sub (show Integrable (fun p ↦ s (minMap p) + s (maxMap p)) ρ from hn1.add hn2)
        (show Integrable (fun p ↦ s p.1 + s p.2) ρ from hf1.add hf2)]
    exact integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp [F, minMap, maxMap]; ring)
  have hπ_int : ∫ z, s z ∂π =
      ∫ z, s z ∂π_rem + c.toReal * ∫ z, s z ∂(ρ.map Prod.fst + ρ.map Prod.snd) := by
    conv_lhs => rw [hπ_decomp]
    rw [integral_add_measure hint_rem (hint_old.smul_measure hc_top), integral_smul_measure,
      smul_eq_mul]
  have hπ'_int : ∫ z, s z ∂π' =
      ∫ z, s z ∂π_rem + c.toReal * ∫ z, s z ∂(ρ.map minMap + ρ.map maxMap) := by
    rw [integral_add_measure hint_rem (hint_new.smul_measure hc_top), integral_smul_measure,
      smul_eq_mul]
  have hpos_prod : 0 < c.toReal * (∫ p, F p ∂ρ) :=
    mul_pos (ENNReal.toReal_pos hc_pos.ne' hc_top) (by dsimp [δ] at hF_pos ⊢; linarith)
  rw [hdiff_F] at hpos_prod
  linarith [hopt.2.2 π' hcouple' hint', hπ_int, hπ'_int]

private lemma exists_isOptimalMultiPlan_of_isC2OnBox {m : ℕ} [NeZero m] {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hc2 : IsC2OnBox a b s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) :
    ∃ π, IsOptimalMultiPlan μ s π := by
  classical
  have hab : ∀ i, a i ≤ b i := fun i ↦ le_of_not_gt fun hlt ↦ zero_ne_one <| by
    have h1 := hsupp i; rwa [Set.Icc_eq_empty_of_lt hlt, measure_empty] at h1
  obtain ⟨xM, _, hM⟩ := (isCompact_box a b).exists_isMaxOn
    ⟨a, mem_box_iff.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩ (continuousOn_of_isC2OnBox hc2)
  let M := s xM
  let c : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ if x ∈ box a b then ENNReal.ofReal (M - s x) else ∞
  have hc_lsc : LowerSemicontinuous c := lowerSemicontinuous_iff_isClosed_preimage.mpr fun r ↦ by
    rcases eq_or_ne r ∞ with rfl | hr
    · convert isClosed_univ; ext x; simp
    · have hpre : c ⁻¹' Set.Iic r = box a b ∩ (fun x ↦ ENNReal.ofReal (M - s x)) ⁻¹' Set.Iic r := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, c]
        by_cases hx : x ∈ box a b <;> simp [hx, top_le_iff, hr]
      rw [hpre]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        (continuousOn_const.sub (continuousOn_of_isC2OnBox hc2))).preimage_isClosed_of_isClosed
        (isCompact_box a b).isClosed isClosed_Iic
  have _ : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  obtain ⟨γ, hγ_couple, hγ_min⟩ := TauCeti.exists_isMultiCoupling_isMinOn_lintegral
    (fun i ↦ isTightMeasureSet_singleton (μ := μ i)) hc_lsc
  have hlint_eq {ρ : Measure (Fin m → ℝ)} (hρ : TauCeti.Measure.IsMultiCoupling ρ μ) :
      ∫⁻ x, c x ∂ρ = ENNReal.ofReal (M - ∫ x, s x ∂ρ) := by
    have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure ⟨0, NeZero.pos m⟩
    have hint_s : Integrable s ρ := integrable_of_isC2OnBox hc2 hsupp hρ
    have hae_box := ae_mem_box hsupp hρ
    have hae_c : c =ᵐ[ρ] fun x ↦ ENNReal.ofReal (M - s x) :=
      hae_box.mono fun x hx ↦ by dsimp only [c]; simp [hx]
    have hMs : Integrable (fun x ↦ M - s x) ρ := (integrable_const M).sub hint_s
    rw [lintegral_congr_ae hae_c, ← ofReal_integral_eq_lintegral_ofReal hMs
      (hae_box.mono fun x hx ↦ sub_nonneg.mpr (hM hx)),
      integral_sub (integrable_const M) hint_s, integral_const, probReal_univ, one_smul]
  have _ : IsProbabilityMeasure γ := hγ_couple.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  refine ⟨γ, isOptimalMultiPlan_iff.mpr ⟨hγ_couple, integrable_of_isC2OnBox hc2 hsupp hγ_couple,
    fun π' hπ' _ ↦ ?_⟩⟩
  have _ : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  have hle : ∫⁻ x, c x ∂γ ≤ ∫⁻ x, c x ∂π' := hγ_min hπ'
  rw [hlint_eq hγ_couple, hlint_eq hπ'] at hle
  have hle_M : ∫ x, s x ∂π' ≤ M := by
    simpa using integral_mono_ae (integrable_of_isC2OnBox hc2 hsupp hπ') (integrable_const M)
      ((ae_mem_box hsupp hπ').mono fun x hx ↦ hM hx)
  linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hle_M)).mp hle]

private noncomputable def flippedMarginals {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) :
    Fin m → Measure ℝ :=
  fun i ↦ by classical exact if i ∈ S_pos then μ i else (μ i).map Neg.neg

private lemma isProbabilityMeasure_flippedMarginals {m : ℕ} (S_pos : Set (Fin m))
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m) :
    IsProbabilityMeasure (flippedMarginals S_pos μ i) := by
  classical simp only [flippedMarginals]; split_ifs <;> infer_instance

private lemma flippedMarginals_involutive {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) :
    flippedMarginals S_pos (flippedMarginals S_pos μ) = μ := by
  classical
  ext i s hs; simp only [flippedMarginals]
  by_cases hi : i ∈ S_pos <;> simp [hi, Measure.map_map measurable_neg measurable_neg]

private lemma supp_flipped {m : ℕ} (S_pos : Set (Fin m)) {a b : Fin m → ℝ}
    {μ : Fin m → Measure ℝ} (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) (i : Fin m) :
    flippedMarginals S_pos μ i (Set.Icc (flippedLower S_pos a b i) (flippedUpper S_pos a b i)) =
      1 := by
  classical
  simp only [flippedMarginals]
  by_cases hi : i ∈ S_pos
  · simp [hi, hsupp i]
  · simp only [hi, ↓reduceIte, not_false_eq_true, flippedLower_of_notMem, flippedUpper_of_notMem,
      Measure.map_apply measurable_neg measurableSet_Icc]
    have hpre : Neg.neg ⁻¹' Set.Icc (- b i) (- a i) = Set.Icc (a i) (b i) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre]; exact hsupp i

private lemma isOptimalMultiPlan_map_coordSignFlip {m : ℕ} (S_pos : Set (Fin m))
    {μ : Fin m → Measure ℝ} {s : (Fin m → ℝ) → ℝ} {π : Measure (Fin m → ℝ)}
    (hopt : IsOptimalMultiPlan μ s π) :
    IsOptimalMultiPlan (flippedMarginals S_pos μ) (s ∘ coordSignFlip S_pos)
      (π.map (coordSignFlip S_pos)) := by
  have hcouple_fwd : ∀ {ν : Fin m → Measure ℝ} {ρ : Measure (Fin m → ℝ)},
      TauCeti.Measure.IsMultiCoupling ρ ν →
        TauCeti.Measure.IsMultiCoupling (ρ.map (coordSignFlip S_pos))
          (flippedMarginals S_pos ν) := by
    intro ν ρ hρ; refine ⟨fun i ↦ ?_⟩
    classical
    have hmi : Measurable (Function.eval i : (Fin m → ℝ) → ℝ) := measurable_pi_apply i
    rw [Measure.map_map hmi (measurable_coordSignFlip S_pos)]
    simp only [flippedMarginals]
    by_cases hi : i ∈ S_pos
    · simp only [hi, ↓reduceIte]
      rw [show Function.eval i ∘ coordSignFlip S_pos = Function.eval i from
        funext fun x ↦ coordSignFlip_of_mem hi, hρ.marginal_eq i]
    · simp only [hi, ↓reduceIte]
      have hneg_map : (ρ.map (Function.eval i)).map Neg.neg =
          ρ.map (Neg.neg ∘ Function.eval i) := Measure.map_map measurable_neg hmi
      rw [show Function.eval i ∘ coordSignFlip S_pos = Neg.neg ∘ Function.eval i from
        funext fun x ↦ coordSignFlip_of_notMem hi, ← hneg_map, hρ.marginal_eq i]
  have hint_fwd : ∀ {ρ : Measure (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ},
      Integrable f ρ → Integrable (f ∘ coordSignFlip S_pos) (ρ.map (coordSignFlip S_pos)) := by
    intro ρ f hf
    have hmap_self : (ρ.map (coordSignFlip S_pos)).map (coordSignFlip S_pos) = ρ := by
      rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
        (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]
    have haesm : AEStronglyMeasurable (f ∘ coordSignFlip S_pos) (ρ.map (coordSignFlip S_pos)) := by
      have hf' : AEStronglyMeasurable f ((ρ.map (coordSignFlip S_pos)).map (coordSignFlip S_pos)) :=
        hmap_self.symm ▸ hf.aestronglyMeasurable
      exact hf'.comp_measurable (measurable_coordSignFlip S_pos)
    refine (integrable_map_measure haesm (measurable_coordSignFlip S_pos).aemeasurable).mpr ?_
    rwa [show (f ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos = f from
      funext fun x ↦ congrArg f (coordSignFlip_involutive S_pos x)]
  have hval_fwd : ∀ {ρ : Measure (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ}, Integrable f ρ →
      ∫ y, (f ∘ coordSignFlip S_pos) y ∂(ρ.map (coordSignFlip S_pos)) = ∫ x, f x ∂ρ := by
    intro ρ f hf
    rw [integral_map (measurable_coordSignFlip S_pos).aemeasurable
      (hint_fwd hf).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg f (coordSignFlip_involutive S_pos x))
  obtain ⟨hπ, hs, hmax⟩ := isOptimalMultiPlan_iff.mp hopt
  refine isOptimalMultiPlan_iff.mpr ⟨hcouple_fwd hπ, hint_fwd hs, fun π' hπ' hs' ↦ ?_⟩
  have hπ'_back : TauCeti.Measure.IsMultiCoupling (π'.map (coordSignFlip S_pos)) μ := by
    have := hcouple_fwd hπ'
    rwa [flippedMarginals_involutive S_pos] at this
  have hs'_back : Integrable s (π'.map (coordSignFlip S_pos)) := by
    have := hint_fwd hs'
    rwa [show (s ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos = s from
      funext fun x ↦ congrArg s (coordSignFlip_involutive S_pos x)] at this
  have hle := hmax (π'.map (coordSignFlip S_pos)) hπ'_back hs'_back
  rw [hval_fwd hs, ← hval_fwd hs']
  have hinv_comp : ((s ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos) = s :=
    funext fun x ↦ congrArg s (coordSignFlip_involutive S_pos x)
  rwa [hinv_comp]

/-- **Theorem 7 (uniqueness)**: if `s` is strictly compatible with respect to `S_pos` on `box a b`
and each marginal `μ i` is supported on `[a i, b i]`, every optimal multi-marginal plan equals
`sComonotoneCoupling S_pos μ`. -/
theorem eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict {m : ℕ} [NeZero m]
    {a b : Fin m → ℝ} {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ}
    (hs : IsStrictlyCompatibleWrt a b S_pos s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {π : Measure (Fin m → ℝ)} (hopt : IsOptimalMultiPlan μ s π) :
    π = sComonotoneCoupling S_pos μ := by
  have hsup := isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp.mp hs
  have hprob_μf := isProbabilityMeasure_flippedMarginals S_pos μ
  have hopt_f := isOptimalMultiPlan_map_coordSignFlip S_pos hopt
  have hprob_πf : IsProbabilityMeasure (π.map (coordSignFlip S_pos)) :=
    (isOptimalMultiPlan_iff.mp hopt_f).1.isProbabilityMeasure ⟨0, NeZero.pos m⟩
  have hsupp_f := supp_flipped S_pos hsupp
  have hbox_f := @support_subset_box m _ _ _ hprob_μf hsupp_f _ (isOptimalMultiPlan_iff.mp hopt_f).1
  have hmono_f : ∀ x ∈ (π.map (coordSignFlip S_pos)).support,
      ∀ y ∈ (π.map (coordSignFlip S_pos)).support, ∀ i j : Fin m, x i < y i → x j ≤ y j := by
    intro x hx y hy i j hij
    by_contra hji; push Not at hji
    have hlt := hsup.lattice_strict_ineq (hbox_f hx) (hbox_f hy) hij hji
    have hle := @IsOptimalMultiPlan.lattice_ineq_support m _ _ _ _
      (isStrictlySupermodularOn_iff.mp hsup).1 _ hprob_μf hsupp_f _ hopt_f x y hx hy
    linarith
  have heq_f : π.map (coordSignFlip S_pos) =
      sComonotoneCoupling Set.univ (flippedMarginals S_pos μ) :=
    @eq_sComonotoneCoupling_univ_of_monotoneSupport m _ hprob_μf _ hprob_πf
      (isOptimalMultiPlan_iff.mp hopt_f).1 hmono_f
  have hmap_com : (sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos) =
      sComonotoneCoupling Set.univ (flippedMarginals S_pos μ) := by
    rw [map_coordSignFlip_sComonotoneCoupling S_pos μ]; rfl
  rw [← hmap_com] at heq_f
  calc π = (π.map (coordSignFlip S_pos)).map (coordSignFlip S_pos) := by
        rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
          (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]
    _ = ((sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos)).map (coordSignFlip S_pos) := by
        rw [heq_f]
    _ = sComonotoneCoupling S_pos μ := by
        rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
          (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]

/-- **Theorem 7 (existence & optimality)**: if `s` is strictly compatible with respect to `S_pos`
on `box a b` and each marginal `μ i` is supported on `[a i, b i]`, then
`sComonotoneCoupling S_pos μ` is an optimal multi-marginal plan. -/
theorem isOptimalMultiPlan_sComonotoneCoupling_of_strict {m : ℕ} [NeZero m]
    {a b : Fin m → ℝ} {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ}
    (hs : IsStrictlyCompatibleWrt a b S_pos s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) :
    IsOptimalMultiPlan μ s (sComonotoneCoupling S_pos μ) := by
  obtain ⟨π, hopt⟩ := exists_isOptimalMultiPlan_of_isC2OnBox
    (isStrictlyCompatibleWrt_iff.mp hs).1 hsupp
  rwa [← eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict hs hsupp hopt]

/-- **Theorem 7 (combined 3-cycle version for `3 ≤ m`)**: when `3 ≤ m`, `s` is $C^2$ and satisfies
the 3-cycle strict compatibility condition `IsTriangleStrictlyCompatibleOn a b s`, and each
marginal `μ i` is supported on `[a i, b i]`, there exists a unique optimal multi-marginal plan,
which is an `s`-comonotone coupling. -/
theorem exists_unique_isOptimalMultiPlan_of_triangleStrict {m : ℕ} (hm : 3 ≤ m)
    {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} (hc2 : IsC2OnBox a b s)
    (htri : IsTriangleStrictlyCompatibleOn a b s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) :
    ∃! π, IsOptimalMultiPlan μ s π := by
  have _ : NeZero m := ⟨by omega⟩
  have hab : ∀ i, a i ≤ b i := fun i ↦ le_of_not_gt fun hlt ↦ zero_ne_one <| by
    have h1 := hsupp i; rwa [Set.Icc_eq_empty_of_lt hlt, measure_empty] at h1
  obtain ⟨S_pos, hstrict⟩ := isStrictlyCompatibleOn_iff.mp
    ((isStrictlyCompatibleOn_iff_isTriangleStrictlyCompatibleOn hm hab).mpr ⟨hc2, htri⟩)
  exact ⟨sComonotoneCoupling S_pos μ,
    isOptimalMultiPlan_sComonotoneCoupling_of_strict hstrict hsupp,
    fun π hopt ↦ eq_sComonotoneCoupling_of_isOptimalMultiPlan_of_strict hstrict hsupp hopt⟩

/-- **Proposition 9**: if `s` is weakly compatible with respect to `S_pos` on `box a b` and each
marginal `μ i` is supported on `[a i, b i]`, then `sComonotoneCoupling S_pos μ` is an optimal
multi-marginal plan. -/
theorem isOptimalMultiPlan_sComonotoneCoupling_of_weak {m : ℕ} [NeZero m]
    {a b : Fin m → ℝ} {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ}
    (hs : IsCompatibleWrt a b S_pos s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1) :
    IsOptimalMultiPlan μ s (sComonotoneCoupling S_pos μ) := by
  have hsup_only : ∀ {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ},
      IsSupermodularOn a b s → ∀ {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)],
        (∀ i, μ i (Set.Icc (a i) (b i)) = 1) →
        IsOptimalMultiPlan μ s (sComonotoneCoupling Set.univ μ) := by
    intro m _ a b s hsm μ _ hsupp_m
    let q : (Fin m → ℝ) → ℝ := fun x ↦ (∑ k : Fin m, x k) * (∑ k : Fin m, x k)
    have hq_c2 : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
    have hq_mp : ∀ i j : Fin m, ∀ x, mixedPartial i j q x = 2 := fun i j x ↦ by
      let L : (Fin m → ℝ) →L[ℝ] ℝ := ∑ k : Fin m,
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ ↦ ℝ) k
      have hfd1 : ∀ y, partialDeriv j q y = 2 * L y := fun y ↦ by
        have hqL : q = fun z ↦ L z * L z := by ext z; simp [q, L]
        have hd : HasFDerivAt (fun z ↦ L z * L z) (L y • L + L y • L) y :=
          (L.hasFDerivAt (x := y)).mul (L.hasFDerivAt (x := y))
        rw [partialDeriv_apply, hqL, hd.fderiv]; simp [L]; ring
      rw [mixedPartial_apply, funext hfd1, (L.hasFDerivAt (x := x).const_mul 2).fderiv]
      simp [L]
    have hcom_couple := isMultiCoupling_sComonotoneCoupling Set.univ μ
    have hint_s_com := integrable_of_isC2OnBox (isSupermodularOn_iff.mp hsm).1 hsupp_m hcom_couple
    refine isOptimalMultiPlan_iff.mpr ⟨hcom_couple, hint_s_com, fun π' hπ' hint_s' ↦ ?_⟩
    have _ : IsProbabilityMeasure π' := hπ'.isProbabilityMeasure ⟨0, NeZero.pos m⟩
    have hint_q_com : Integrable q (sComonotoneCoupling Set.univ μ) :=
      integrable_of_isC2OnBox (isC2OnBox_iff.mpr fun _ _ ↦ hq_c2.contDiffAt) hsupp_m hcom_couple
    have hint_q' : Integrable q π' :=
      integrable_of_isC2OnBox (isC2OnBox_iff.mpr fun _ _ ↦ hq_c2.contDiffAt) hsupp_m hπ'
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    let C := |∫ x, q x ∂(sComonotoneCoupling Set.univ μ) - ∫ x, q x ∂π'| + 1
    have hC_pos : 0 < C := by positivity
    let ε := δ / (2 * C)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hstrict_ε : IsStrictlySupermodularOn a b (fun x ↦ s x + ε * q x) := by
      rw [isSupermodularOn_iff] at hsm; rw [isStrictlySupermodularOn_iff]
      refine ⟨isC2OnBox_iff.mpr fun x hx ↦ ((isC2OnBox_iff.mp hsm.1) x hx).add
        (contDiffAt_const.mul hq_c2.contDiffAt), fun i j hij x hx ↦ ?_⟩
      have hsx := (isC2OnBox_iff.mp hsm.1) x hx
      have hpd_eq : ∀ᶠ y in 𝓝 x, partialDeriv j (fun z ↦ s z + ε * q z) y =
          partialDeriv j s y + ε * partialDeriv j q y := by
        filter_upwards [hsx.eventually (by decide)] with y hy
        simp only [partialDeriv_apply]
        have hd_add : HasFDerivAt (fun z ↦ s z + ε * q z)
            (fderiv ℝ s y + ε • fderiv ℝ q y) y :=
          (hy.differentiableAt (by norm_num)).hasFDerivAt.add
            ((hq_c2.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.const_mul ε)
        rw [hd_add.fderiv]; simp
      let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
      have hdf_s : DifferentiableAt ℝ (partialDeriv j s) x := by
        rw [partialDeriv_def]
        exact ev.hasFDerivAt.differentiableAt.comp x
          ((hsx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hdf_q : DifferentiableAt ℝ (partialDeriv j q) x := by
        rw [partialDeriv_def]
        exact ev.hasFDerivAt.differentiableAt.comp x
          ((hq_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hd2 : HasFDerivAt (fun z ↦ partialDeriv j s z + ε * partialDeriv j q z)
          (fderiv ℝ (partialDeriv j s) x + ε • fderiv ℝ (partialDeriv j q) x) x :=
        hdf_s.hasFDerivAt.add (hdf_q.hasFDerivAt.const_mul ε)
      rw [mixedPartial_apply, Filter.EventuallyEq.fderiv_eq hpd_eq, hd2.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← mixedPartial_apply, hq_mp i j x]
      linarith [hsm.2 i j hij x hx]
    have hopt_ε := isOptimalMultiPlan_sComonotoneCoupling_of_strict
      hstrict_ε.isStrictlyCompatibleWrt_univ hsupp_m
    have hle_ε := (isOptimalMultiPlan_iff.mp hopt_ε).2.2 π' hπ' (hint_s'.add (hint_q'.const_mul ε))
    rw [integral_add hint_s' (hint_q'.const_mul ε), integral_const_mul,
      integral_add hint_s_com (hint_q_com.const_mul ε), integral_const_mul] at hle_ε
    have habs : ε * (∫ x, q x ∂(sComonotoneCoupling Set.univ μ) - ∫ x, q x ∂π') < δ :=
      calc ε * (∫ x, q x ∂(sComonotoneCoupling Set.univ μ) - ∫ x, q x ∂π')
          < ε * C := mul_lt_mul_of_pos_left
            ((le_abs_self _).trans_lt (by dsimp [C]; linarith)) hε
        _ = δ / 2 := by dsimp [ε]; field_simp [hC_pos.ne']
        _ < δ := half_lt_self hδ
    linarith
  have hprob_μf := isProbabilityMeasure_flippedMarginals S_pos μ
  have hopt_f := @hsup_only m _ _ _ _ (isCompatibleWrt_iff_isSupermodularOn_comp.mp hs) _ hprob_μf
    (supp_flipped S_pos hsupp)
  have hmap_com : (sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos) =
      sComonotoneCoupling Set.univ (flippedMarginals S_pos μ) := by
    rw [map_coordSignFlip_sComonotoneCoupling S_pos μ]; rfl
  rw [← hmap_com] at hopt_f
  have hback := isOptimalMultiPlan_map_coordSignFlip S_pos hopt_f
  have hmap_inv : ((sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos)).map
      (coordSignFlip S_pos) = sComonotoneCoupling S_pos μ := by
    rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
      (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]
  have hs_inv : ((s ∘ coordSignFlip S_pos) ∘ coordSignFlip S_pos) = s :=
    funext fun x ↦ congrArg s (coordSignFlip_involutive S_pos x)
  rwa [flippedMarginals_involutive S_pos, hs_inv, hmap_inv] at hback

/-- **Optimal Kantorovich dual complementary slackness on `(0, 1)` (eq. (8))**: for any weakly
`S_pos`-compatible surplus `s` on `box a b`, marginals `μ i` supported on `[a i, b i]`, and
integrable potentials `u` satisfying `s x ≤ ∑ i, u i (x i)` on `box a b` and attaining the optimal
value `multiDualObj μ u ≤ multiOTSupValue μ s`, the pointwise identity
`∑ i, u i (comonotoneCoord S_pos μ i t) = s (fun i ↦ comonotoneCoord S_pos μ i t)` holds for
Lebesgue-almost every `t ∈ (0, 1)`. -/
theorem comonotone_dual_ae_eq {m : ℕ} [NeZero m] {a b : Fin m → ℝ} {S_pos : Set (Fin m)}
    {s : (Fin m → ℝ) → ℝ} (hs : IsCompatibleWrt a b S_pos s) {μ : Fin m → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hsupp : ∀ i, μ i (Set.Icc (a i) (b i)) = 1)
    {u : Fin m → ℝ → ℝ} (hu : ∀ i, Integrable (u i) (μ i))
    (hfeas : ∀ x ∈ box a b, s x ≤ ∑ i, u i (x i))
    (hdual : multiDualObj μ u ≤ multiOTSupValue μ s) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∑ i, u i (comonotoneCoord S_pos μ i t) = s (fun i ↦ comonotoneCoord S_pos μ i t) := by
  let lam := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let G : ℝ → Fin m → ℝ := fun t i ↦ comonotoneCoord S_pos μ i t
  have hG_meas : Measurable G := Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos μ i
  obtain ⟨hcouple, hint_s_com, hmax⟩ :=
    isOptimalMultiPlan_iff.mp (isOptimalMultiPlan_sComonotoneCoupling_of_weak hs hsupp)
  have hsup_le : multiOTSupValue μ s ≤ ∫ x, s x ∂(sComonotoneCoupling S_pos μ) := by
    rw [multiOTSupValue_apply]
    refine csSup_le ⟨_, ⟨sComonotoneCoupling S_pos μ, ⟨hcouple, hint_s_com⟩, rfl⟩⟩ ?_
    rintro _ ⟨π', ⟨hπ', hs'⟩, rfl⟩
    exact hmax π' hπ' hs'
  have hmap_i (i : Fin m) : lam.map (fun t ↦ G t i) = μ i := by
    have := hcouple.marginal_eq i
    rwa [sComonotoneCoupling_def, Measure.map_map (measurable_pi_apply i) hG_meas] at this
  have hint_uG (i : Fin m) : Integrable (fun t ↦ u i (G t i)) lam :=
    (integrable_map_measure ((hmap_i i).symm ▸ (hu i).aestronglyMeasurable)
      (measurable_comonotoneCoord S_pos μ i).aemeasurable).mp ((hmap_i i).symm ▸ hu i)
  have hint_sum : Integrable (fun t ↦ ∑ i, u i (G t i)) lam :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_uG i
  have hsum_int : ∫ t, (∑ i, u i (G t i)) ∂lam = multiDualObj μ u := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_uG i, multiDualObj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hmap_i i, integral_map (measurable_comonotoneCoord S_pos μ i).aemeasurable
        ((hmap_i i).symm ▸ (hu i).aestronglyMeasurable)]
  have hs_aem : AEStronglyMeasurable s (lam.map G) := by
    rw [← sComonotoneCoupling_def]; exact hint_s_com.aestronglyMeasurable
  have hint_sG : Integrable (s ∘ G) lam :=
    (integrable_map_measure hs_aem hG_meas.aemeasurable).mp
      (by rwa [← sComonotoneCoupling_def])
  have hsG_int : ∫ t, (s ∘ G) t ∂lam = ∫ x, s x ∂(sComonotoneCoupling S_pos μ) := by
    rw [sComonotoneCoupling_def, integral_map hG_meas.aemeasurable hs_aem]; rfl
  have hae_box : ∀ᵐ t ∂lam, G t ∈ box a b :=
    (ae_map_iff hG_meas.aemeasurable (isCompact_box a b).isClosed.measurableSet).mp
      (sComonotoneCoupling_def S_pos μ ▸ ae_mem_box hsupp hcouple)
  have hae_le : (s ∘ G) ≤ᵐ[lam] fun t ↦ ∑ i, u i (G t i) := hae_box.mono fun t ht ↦ hfeas (G t) ht
  have heq_int : ∫ t, (s ∘ G) t ∂lam = ∫ t, (∑ i, u i (G t i)) ∂lam :=
    le_antisymm (integral_mono_ae hint_sG hint_sum hae_le)
      (by linarith [hsum_int, hsG_int, hdual, hsup_le])
  exact ((integral_eq_iff_of_ae_le hint_sG hint_sum hae_le).mp heq_int).symm

/-- **Remark 8 (twofold-marginal characterization of `s`-comonotone couplings)**: a probability
coupling `π` of `μ : Fin m → Measure ℝ` equals `sComonotoneCoupling S_pos μ` if and only if every
off-diagonal twofold marginal `π.map (fun x ↦ (x i, x j))` (`i ≠ j`) coincides with the signed
twofold quantile coupling `(G_i, G_j)_# Leb_{(0, 1)}`. -/
theorem eq_sComonotoneCoupling_iff_twofold_marginals {m : ℕ} {S_pos : Set (Fin m)}
    {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {π : Measure (Fin m → ℝ)} [IsProbabilityMeasure π]
    (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    π = sComonotoneCoupling S_pos μ ↔
      ∀ i j : Fin m, i ≠ j →
        π.map (fun x ↦ (x i, x j)) =
          (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
            (fun t ↦ (comonotoneCoord S_pos μ i t, comonotoneCoord S_pos μ j t)) := by
  have hG_meas : Measurable (fun t (k : Fin m) ↦ comonotoneCoord S_pos μ k t) :=
    Measurable.of_eval fun k ↦ measurable_comonotoneCoord S_pos μ k
  refine ⟨fun h i j _ ↦ ?_, fun htwo ↦ ?_⟩
  · subst h
    rw [sComonotoneCoupling_def,
      Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hG_meas]
    rfl
  · have hprob_μf := isProbabilityMeasure_flippedMarginals S_pos μ
    let πf := π.map (coordSignFlip S_pos)
    have hcouple_f : TauCeti.Measure.IsMultiCoupling πf (flippedMarginals S_pos μ) := ⟨fun i ↦ by
      classical
      have hmi : Measurable (Function.eval i : (Fin m → ℝ) → ℝ) := measurable_pi_apply i
      rw [Measure.map_map hmi (measurable_coordSignFlip S_pos)]
      simp only [flippedMarginals]
      by_cases hi : i ∈ S_pos
      · simp only [hi, ↓reduceIte]
        rw [show Function.eval i ∘ coordSignFlip S_pos = Function.eval i from
          funext fun x ↦ coordSignFlip_of_mem hi, hπ.marginal_eq i]
      · simp only [hi, ↓reduceIte]
        rw [show Function.eval i ∘ coordSignFlip S_pos = Neg.neg ∘ Function.eval i from
          funext fun x ↦ coordSignFlip_of_notMem hi, ← Measure.map_map measurable_neg hmi,
          hπ.marginal_eq i]⟩
    have _ : IsProbabilityMeasure πf := ⟨by
      rw [Measure.map_apply (measurable_coordSignFlip S_pos) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hmono_f : ∀ x ∈ πf.support, ∀ y ∈ πf.support, ∀ i j : Fin m, x i < y i → x j ≤ y j := by
      intro x hx y hy i j hij
      by_cases hne : i = j
      · subst hne; exact hij.le
      · classical
        let sg (k : Fin m) (r : ℝ) : ℝ := if k ∈ S_pos then r else -r
        have hsg_m (k : Fin m) : Measurable (sg k) := by
          dsimp [sg]; split_ifs <;> [exact measurable_id; exact measurable_neg]
        let P2 : ℝ × ℝ → ℝ × ℝ := fun p ↦ (sg i p.1, sg j p.2)
        have hP2_m : Measurable P2 :=
          ((hsg_m i).comp measurable_fst).prodMk ((hsg_m j).comp measurable_snd)
        have hproj_cont : Continuous (fun z : Fin m → ℝ ↦ (z i, z j)) :=
          (continuous_apply i).prodMk (continuous_apply j)
        have hpair_eq : πf.map (fun z ↦ (z i, z j)) =
            (flippedMarginals S_pos μ i).quantileCoupling (flippedMarginals S_pos μ j) := by
          have h1 : πf.map (fun z ↦ (z i, z j)) = (π.map (fun z ↦ (z i, z j))).map P2 := by
            rw [Measure.map_map hproj_cont.measurable (measurable_coordSignFlip S_pos),
              Measure.map_map hP2_m hproj_cont.measurable]
            congr 1; ext z <;> simp [P2, sg, coordSignFlip_def]
          have h2 : ((sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos)).map
              (fun z ↦ (z i, z j)) =
              ((sComonotoneCoupling S_pos μ).map (fun z ↦ (z i, z j))).map P2 := by
            rw [Measure.map_map hproj_cont.measurable (measurable_coordSignFlip S_pos),
              Measure.map_map hP2_m hproj_cont.measurable]
            congr 1; ext z <;> simp [P2, sg, coordSignFlip_def]
          have h3 : (sComonotoneCoupling S_pos μ).map (fun z ↦ (z i, z j)) =
              (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
                (fun t ↦ (comonotoneCoord S_pos μ i t, comonotoneCoord S_pos μ j t)) := by
            rw [sComonotoneCoupling_def, Measure.map_map hproj_cont.measurable hG_meas]; rfl
          rw [h1, htwo i j hne, ← h3, ← h2, map_coordSignFlip_sComonotoneCoupling,
            show (fun k ↦ if k ∈ S_pos then μ k else (μ k).map Neg.neg) =
              flippedMarginals S_pos μ from rfl,
            sComonotoneCoupling_univ,
            Measure.map_map hproj_cont.measurable
              (Measurable.of_eval fun k ↦ Measure.measurable_quantile _),
            Measure.quantileCoupling_def]
          rfl
        have h2c : TauCeti.IsCoupling (πf.map (fun z ↦ (z i, z j)))
            (flippedMarginals S_pos μ i) (flippedMarginals S_pos μ j) := by
          rw [hpair_eq]
          exact @Measure.isCoupling_quantileCoupling _ _ (hprob_μf i) (hprob_μf j)
        have hm2 := (@isMonotoneSupport2D_support_iff_eq_quantileCoupling _ _ (hprob_μf i) _
          h2c).mpr hpair_eq
        have hpush_supp {z : Fin m → ℝ} (hz : z ∈ πf.support) :
            (z i, z j) ∈ (πf.map (fun w ↦ (w i, w j))).support := by
          rw [Measure.mem_support_iff_forall] at hz ⊢
          intro V hV
          obtain ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.mp hV
          have hpos := hz ((fun w : Fin m → ℝ ↦ (w i, w j)) ⁻¹' W)
            ((hWo.preimage hproj_cont).mem_nhds hzW)
          rw [← Measure.map_apply hproj_cont.measurable hWo.measurableSet] at hpos
          exact hpos.trans_le (measure_mono hWV)
        exact isMonotoneSupport2D_iff.mp hm2 _ (hpush_supp hx) _ (hpush_supp hy) hij
    have heq_f : πf = sComonotoneCoupling Set.univ (flippedMarginals S_pos μ) :=
      @eq_sComonotoneCoupling_univ_of_monotoneSupport m _ hprob_μf _ _ hcouple_f hmono_f
    have hmap_com : (sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos) =
        sComonotoneCoupling Set.univ (flippedMarginals S_pos μ) := by
      rw [map_coordSignFlip_sComonotoneCoupling S_pos μ]; rfl
    rw [← hmap_com] at heq_f
    calc π = πf.map (coordSignFlip S_pos) := by
          dsimp [πf]
          rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
            (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]
      _ = ((sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos)).map (coordSignFlip S_pos) := by
          rw [heq_f]
      _ = sComonotoneCoupling S_pos μ := by
          rw [Measure.map_map (measurable_coordSignFlip S_pos) (measurable_coordSignFlip S_pos),
            (coordSignFlip_involutive S_pos).comp_self, Measure.map_id]

end Papers.arxiv_2211_07694
