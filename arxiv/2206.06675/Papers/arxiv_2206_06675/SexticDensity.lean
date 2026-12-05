module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.SexticCells
public import Papers.arxiv_2206_06675.SexticCertificate

import Mathlib.Topology.UrysohnsLemma

/-!
# Positive Lower Density (> 1/2) of Pure-Preperiod Parry Powers for Sextic Salem Numbers

Formalizes Theorem `\ref{main2}` (`SalemParryFRev.tex:167–170, 548–1000`) and its Parry-number
corollary `main2_parry`: combining the $40$-cell shifted-addition characterization
(`SexticCells`) and the kernel-verified $320$-trapezoid torus cover (`SexticCertificate`) with
Kronecker–Weyl torus equidistribution (`TorusEquidistribution`) and Dubickas–Jankauskas
$\mathbb{Q}$-linear independence (`SalemTrace`), we prove that for every sextic Salem number
$\beta$, the set of $m \ge 1$ for which $d_{\beta^m}(1)$ has preperiod $1$ (and hence $\beta^m$
is a Parry number) has lower natural density strictly greater than $1/2$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter MeasureTheory Polynomial Set Topology UnitAddTorus
open scoped BigOperators ENNReal Real Topology

section MainTheorem

private lemma isNonresonantShift_salem_six {β : ℝ} (hβ : β.IsSalem)
    (hdeg : (minpoly ℤ β).natDegree = 6) :
    IsNonresonantShift ![salemTheta β ⟨0, by omega⟩ / (2 * Real.pi),
      salemTheta β ⟨1, by omega⟩ / (2 * Real.pi)] := by
  intro k hk ⟨m, hm⟩
  let q : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℚ := fun i ↦
    if i.1 = 0 then k 0 else k 1
  have hlin : ((-2 * m : ℚ) : ℝ) + ∑ i, (q i : ℝ) * (salemTheta β i / Real.pi) = 0 := by
    let e := finCongr (by omega : (minpoly ℤ β).natDegree / 2 - 1 = 2)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    have h0 : (q (e.symm 0) : ℝ) = (k 0 : ℝ) := by dsimp [q, e]; simp
    have h1 : (q (e.symm 1) : ℝ) = (k 1 : ℝ) := by dsimp [q, e]; simp
    have ht0 : salemTheta β (e.symm 0) = salemTheta β ⟨0, by omega⟩ := rfl
    have ht1 : salemTheta β (e.symm 1) = salemTheta β ⟨1, by omega⟩ := rfl
    rw [h0, h1, ht0, ht1]
    rw [Fin.sum_univ_two] at hm
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
    have h2 := congrArg (fun x : ℝ ↦ 2 * x) hm
    push_cast at h2 ⊢
    field_simp [Real.pi_ne_zero] at h2 ⊢
    linarith
  obtain ⟨_, hq0⟩ := salem_angles_linearIndependent_rat hβ hlin
  apply hk; ext i; fin_cases i
  · have := congrFun hq0 ⟨0, by omega⟩; dsimp [q] at this; exact Int.cast_eq_zero.mp this
  · have := congrFun hq0 ⟨1, by omega⟩; dsimp [q] at this; exact Int.cast_eq_zero.mp this

private lemma cosCircle_wellDefined : ∀ t₁ t₂ : ℝ, t₁ - t₂ ∈ AddSubgroup.zmultiples (1 : ℝ) →
    -2 * Real.cos (2 * Real.pi * t₁) = -2 * Real.cos (2 * Real.pi * t₂) := by
  intro t₁ t₂ ht
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  have h1 : t₁ = t₂ + (n : ℝ) := by
    have : (n : ℝ) = t₁ - t₂ := by simpa [zsmul_eq_mul] using hn
    linarith
  rw [h1, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi]

private noncomputable def cosCircleMap : UnitAddCircle → ℝ :=
  Quotient.lift (fun t : ℝ ↦ -2 * Real.cos (2 * Real.pi * t)) fun a b hab ↦ by
    have hmem : a - b ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.mp hab
      have := (AddSubgroup.zmultiples (1 : ℝ)).neg_mem this
      simpa [sub_eq_add_neg, add_comm] using this
    exact cosCircle_wellDefined a b hmem

private lemma continuous_cosCircleMap : Continuous cosCircleMap := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  change Continuous (fun t : ℝ ↦ -2 * Real.cos (2 * Real.pi * t))
  fun_prop

private lemma cosCircleMap_coe (t : ℝ) :
    cosCircleMap (t : UnitAddCircle) = -2 * Real.cos (2 * Real.pi * t) := rfl

private lemma cosCircleMap_eq_cosParam_foldHalf (z : UnitAddCircle) :
    cosCircleMap z = cosParam (foldHalf (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) := by
  have hz : ((AddCircle.equivIco (1 : ℝ) 0 z : ℝ) : UnitAddCircle) = z :=
    AddCircle.coe_equivIco
  conv_lhs => rw [← hz, cosCircleMap_coe]
  rw [← cosParam_def, cosParam_foldHalf]

private noncomputable def cosTorus2 (x : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  (cosCircleMap (x 0), cosCircleMap (x 1))

private lemma continuous_cosTorus2 : Continuous cosTorus2 :=
  (continuous_cosCircleMap.comp (continuous_apply 0)).prodMk
    (continuous_cosCircleMap.comp (continuous_apply 1))

private lemma cosTorus2_eq_cosParam2_foldHalf2 (x : UnitAddTorus (Fin 2)) :
    cosTorus2 x = cosParam2 (foldHalf2 (torusCoord2 x)) :=
  Prod.ext (cosCircleMap_eq_cosParam_foldHalf (x 0)) (cosCircleMap_eq_cosParam_foldHalf (x 1))

private def verifiedCellOpen : Set (ℝ × ℝ) :=
  {α : ℝ × ℝ | -2 < α.1 ∧ α.1 < 2 ∧ -2 < α.2 ∧ α.2 < 2 ∧
    ∃ k : Fin 40, inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2}

private lemma isOpen_verifiedCellOpen : IsOpen verifiedCellOpen := by
  have hcont_eval : ∀ tr : ℤ × ℤ × ℤ, Continuous (fun α : ℝ × ℝ ↦ sexticTripleEval tr α.1 α.2) := by
    intro tr
    simp only [sexticTripleEval_def]
    fun_prop
  have hopen_cell : ∀ k : Fin 40,
      IsOpen {α : ℝ × ℝ | inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2} := by
    intro k
    have hset : {α : ℝ × ℝ | inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2} =
        {α : ℝ × ℝ | -2 < α.1} ∩ {α : ℝ × ℝ | α.1 < 2} ∩ {α : ℝ × ℝ | -2 < α.2} ∩
          {α : ℝ × ℝ | α.2 < 2} ∩
          ⋂ idx : Fin (sexticTriples k).length,
            {α : ℝ × ℝ |
              let ts := sexticTriples k
              let tr := ts[idx]
              let gi := sexticTripleEval tr α.1 α.2
              let ε := 1 / (gridScale : ℝ) ^ 2
              let g1 := sexticTripleEval (ts.getD 0 (1, 0, 0)) α.1 α.2
              (ε < gi ∧ gi < 1 - ε) ∨
                (tr = (1, 0, 0) ∧
                  let tp := if 0 < idx.1 then ts.getD (idx.1 - 1) (1, 0, 0) else (1, 0, 0)
                  let tn := if idx.1 + 1 < ts.length then
                    ts.getD (idx.1 + 1) (1, 0, 0) else (1, 0, 0)
                  let gp := sexticTripleEval tp α.1 α.2
                  let gn := sexticTripleEval tn α.1 α.2
                  (g1 + ε < gp + gn ∨
                    (ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2) ∧
                      ε < g1 - gn)))} := by
      ext α
      simp only [inStr2Cell_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [hset]
    refine (((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)).inter ?_)
    refine isOpen_iInter_of_finite fun idx ↦ ?_
    let ts := sexticTriples k
    let tr := ts[idx]
    have h1 : IsOpen {α : ℝ × ℝ |
        1 / (gridScale : ℝ) ^ 2 < sexticTripleEval tr α.1 α.2 ∧
          sexticTripleEval tr α.1 α.2 < 1 - 1 / (gridScale : ℝ) ^ 2} :=
      (isOpen_lt continuous_const (hcont_eval tr)).inter
        (isOpen_lt (hcont_eval tr) continuous_const)
    by_cases htr : tr = (1, 0, 0)
    · let tp := if 0 < idx.1 then ts.getD (idx.1 - 1) (1, 0, 0) else (1, 0, 0)
      let tn := if idx.1 + 1 < ts.length then ts.getD (idx.1 + 1) (1, 0, 0) else (1, 0, 0)
      have h2a : IsOpen {α : ℝ × ℝ |
          sexticTripleEval (ts.getD 0 (1, 0, 0)) α.1 α.2 + 1 / (gridScale : ℝ) ^ 2 <
            sexticTripleEval tp α.1 α.2 + sexticTripleEval tn α.1 α.2} :=
        isOpen_lt ((hcont_eval _).add continuous_const) ((hcont_eval _).add (hcont_eval _))
      have h2b : IsOpen {α : ℝ × ℝ |
          1 / (gridScale : ℝ) ^ 2 <
            sexticTripleEval (ts.getD 0 (1, 0, 0)) α.1 α.2 - sexticTripleEval tn α.1 α.2} :=
        isOpen_lt continuous_const ((hcont_eval _).sub (hcont_eval _))
      have h2c : IsOpen {α : ℝ × ℝ |
          ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2) ∧
            1 / (gridScale : ℝ) ^ 2 <
              sexticTripleEval (ts.getD 0 (1, 0, 0)) α.1 α.2 - sexticTripleEval tn α.1 α.2} := by
        by_cases heq : ts.getD 0 (1, 0, 0) = (tp.1 + tn.1, tp.2.1 + tn.2.1, tp.2.2 + tn.2.2)
        · convert h2b using 1
          ext α
          simp only [Set.mem_ofPred_eq, heq, true_and]
        · convert isOpen_empty using 1
          ext α
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h
          exact (heq h).elim
      convert h1.union (h2a.union h2c) using 1
      ext α
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.imp id (fun h2 ↦ h2.2), fun h ↦ h.imp id (fun h2 ↦ ⟨htr, h2⟩)⟩
    · convert h1 using 1
      ext α
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.resolve_right (fun h2 ↦ htr h2.1), Or.inl⟩
  have hvset : verifiedCellOpen =
      {α : ℝ × ℝ | -2 < α.1} ∩ {α : ℝ × ℝ | α.1 < 2} ∩ {α : ℝ × ℝ | -2 < α.2} ∩
        {α : ℝ × ℝ | α.2 < 2} ∩
        ⋃ k : Fin 40, {α : ℝ × ℝ | inStr2Cell k (1 / (gridScale : ℝ) ^ 2) α.1 α.2} := by
    ext α
    simp only [verifiedCellOpen, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    tauto
  rw [hvset]
  exact (((((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    (isOpen_lt continuous_const continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)).inter (isOpen_iUnion hopen_cell))

/-- For every sextic Salem number $\beta$, the set of $m \ge 1$ such that $d_{\beta^m}(1)$ is
eventually periodic with preperiod $1$ has lower natural density strictly greater than $1/2$. -/
theorem main2 {β : ℝ} (hβ : β.IsSalem) (hdeg : (minpoly ℤ β).natDegree = 6) :
    1 / 2 < ProbabilityTheory.lowerAsymptoticDensity
      {m : ℕ | 1 ≤ m ∧ ∃ p, IsMinimalPeriodic (betaExpansionOneDigit (β ^ m)) 1 p} := by
  let i0 : Fin ((minpoly ℤ β).natDegree / 2 - 1) := ⟨0, by omega⟩
  let i1 : Fin ((minpoly ℤ β).natDegree / 2 - 1) := ⟨1, by omega⟩
  let ν : Fin 2 → ℝ := ![salemTheta β i0 / (2 * Real.pi), salemTheta β i1 / (2 * Real.pi)]
  have hν : IsNonresonantShift ν := isNonresonantShift_salem_six hβ hdeg
  let K_torus : Set (UnitAddTorus (Fin 2)) := cosTorus2 ⁻¹' verifiedTrapsUnion
  let U_torus : Set (UnitAddTorus (Fin 2)) := cosTorus2 ⁻¹' verifiedCellOpen
  have hK_closed : IsClosed K_torus := isClosed_verifiedTrapsUnion.preimage continuous_cosTorus2
  have hU_open : IsOpen U_torus := isOpen_verifiedCellOpen.preimage continuous_cosTorus2
  have hKU_sub : K_torus ⊆ U_torus := fun x hx ↦ verifiedTrapsUnion_mem_inStr2Cell hx
  have hvol_gt : (1 / 2 : ℝ) < ((volume : Measure (UnitAddTorus (Fin 2))) K_torus).toReal := by
    obtain ⟨_, hgt⟩ := verifiedTraps_torus_volume_gt_half
    have hK_eq : K_torus = {x : UnitAddTorus (Fin 2) |
        foldHalf2 (torusCoord2 x) ∈
          cosParam2 ⁻¹' verifiedTrapsUnion ∩
            (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2))} := by
      ext x
      simp only [K_torus, mem_preimage, Set.mem_ofPred_eq, mem_inter_iff, mem_prod,
        cosTorus2_eq_cosParam2_foldHalf2]
      have hx0 := (AddCircle.equivIco (1 : ℝ) 0 (x 0)).2
      have hx1 := (AddCircle.equivIco (1 : ℝ) 0 (x 1)).2
      have hx0' : (AddCircle.equivIco (1 : ℝ) 0 (x 0) : ℝ) ∈ Set.Ico 0 1 := by
        simpa [zero_add] using hx0
      have hx1' : (AddCircle.equivIco (1 : ℝ) 0 (x 1) : ℝ) ∈ Set.Ico 0 1 := by
        simpa [zero_add] using hx1
      exact ⟨fun h ↦ ⟨h, ⟨foldHalf_mem_Icc hx0'.1 hx0'.2.le, foldHalf_mem_Icc hx1'.1 hx1'.2.le⟩⟩,
        fun h ↦ h.1⟩
    rw [hK_eq]
    have hne_top : (volume : Measure (UnitAddTorus (Fin 2)))
        {x : UnitAddTorus (Fin 2) |
          foldHalf2 (torusCoord2 x) ∈
            cosParam2 ⁻¹' verifiedTrapsUnion ∩
              (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2))} ≠ ⊤ :=
      measure_ne_top _ _
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hne_top).mpr hgt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h1
  obtain ⟨f, hfU, hfK, hfrng⟩ := exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl
    hK_closed (Set.disjoint_compl_left_iff_subset.mpr hKU_sub)
  have hK_le_f : ∀ x, K_torus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) x ≤ f x := by
    intro x; by_cases hx : x ∈ K_torus
    · simp [Set.indicator_of_mem hx, hfK hx]
    · simp [Set.indicator_of_notMem hx, (hfrng x).1]
  have hf_le_U : ∀ x, f x ≤ U_torus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) x := by
    intro x; by_cases hx : x ∈ U_torus
    · simp [Set.indicator_of_mem hx, (hfrng x).2]
    · have hxc : x ∈ U_torusᶜ := hx
      simp [Set.indicator_of_notMem hx, hfU hxc]
  have hint_ge : ((volume : Measure (UnitAddTorus (Fin 2))) K_torus).toReal ≤ ∫ x, f x := by
    have h1 : ∫ x, K_torus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) x ≤ ∫ x, f x :=
      integral_mono ((integrable_const (1 : ℝ)).indicator hK_closed.measurableSet)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) hK_le_f
    rw [integral_indicator_one hK_closed.measurableSet] at h1
    exact h1
  let visitU : Set ℕ :=
    {m : ℕ | 1 ≤ m ∧ (fun i : Fin 2 ↦ ((m : ℝ) * ν i : UnitAddCircle)) ∈ U_torus}
  let w : UnitAddTorus (Fin 2) := fun i ↦ (ν i : UnitAddCircle)
  have hweyl := tendsto_ergodicAverage_continuous hν 0 f
  simp only [zero_add] at hweyl
  have hdensU : ∫ x, f x ≤ ProbabilityTheory.lowerAsymptoticDensity visitU := by
    classical
    have hlim_eq : ProbabilityTheory.lowerAsymptoticDensity visitU =
        Filter.liminf (fun M : ℕ ↦ (Dynamics.prefixCardIcc visitU M : ℝ) / (M : ℝ)) atTop := by
      rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
      congr 1; funext M
      have hset : Set.Iic M ∩ visitU = visitU ∩ Set.Icc 1 M := by
        ext k
        exact ⟨fun ⟨hkM, hk⟩ ↦ ⟨hk, hk.1, hkM⟩, fun ⟨hk, _, hkM⟩ ↦ ⟨hkM, hk⟩⟩
      rw [hset, ← Dynamics.prefixCardIcc_def]
    rw [← hweyl.liminf_eq, hlim_eq]
    have hbdd_f : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun M : ℕ ↦ 1 / (M : ℝ) * ∑ m ∈ Finset.range M, f ((m + 1 : ℕ) • w)) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun M ↦
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
          (Finset.sum_nonneg fun m _ ↦ (hfrng _).1))⟩
    have hbdd_U : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun M : ℕ ↦ (Dynamics.prefixCardIcc visitU M : ℝ) / (M : ℝ)) :=
      ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun M ↦ by
        dsimp only
        by_cases hM0 : M = 0
        · subst hM0; simp
        · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
          rw [div_le_one hM_pos]
          exact_mod_cast Dynamics.prefixCardIcc_le visitU M)⟩
    refine Filter.liminf_le_liminf ?_ hbdd_f hbdd_U.isCoboundedUnder_ge
    refine Eventually.of_forall fun M ↦ ?_
    by_cases hM0 : M = 0
    · subst hM0; simp
    · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      have hsum_le : (∑ m ∈ Finset.range M, f ((m + 1) • w)) ≤
          ∑ m ∈ Finset.range M, U_torus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) ((m + 1) • w) :=
        Finset.sum_le_sum fun m _ ↦ hf_le_U _
      have hsum_card : (∑ m ∈ Finset.range M,
          U_torus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) ((m + 1) • w)) =
          (Dynamics.prefixCardIcc visitU M : ℝ) := by
        have hcard_eq : Dynamics.prefixCardIcc visitU M =
            (Finset.filter (· ∈ visitU) (Finset.Icc 1 M)).card := by
          rw [Dynamics.prefixCardIcc_def]
          have hset_eq : visitU ∩ Set.Icc 1 M =
              ↑(Finset.filter (· ∈ visitU) (Finset.Icc 1 M)) := by
            ext k; simp [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_Icc, and_comm]
          rw [hset_eq, Set.ncard_coe_finset]
        have hsum_ind : ((Finset.filter (· ∈ visitU) (Finset.Icc 1 M)).card : ℝ) =
            ∑ k ∈ Finset.Icc 1 M, if k ∈ visitU then (1 : ℝ) else 0 := by
          rw [← Finset.sum_boole]
        rw [hcard_eq, hsum_ind]
        refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
        · intro m hm
          rw [Finset.mem_range] at hm
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro m₁ _ m₂ _ h
          omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _
          have hw_eq : (m + 1) • w =
              (fun i : Fin 2 ↦ (((m + 1 : ℕ) : ℝ) * ν i : UnitAddCircle)) := by
            ext i
            change (m + 1) • (ν i : UnitAddCircle) = _
            rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
          rw [hw_eq]
          by_cases hm : m + 1 ∈ visitU
          · have hmU : (fun i : Fin 2 ↦
                (((m + 1 : ℕ) : ℝ) * ν i : UnitAddCircle)) ∈ U_torus := hm.2
            rw [Set.indicator_of_mem hmU, Pi.one_apply,
              ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
          · have hmU : (fun i : Fin 2 ↦
                (((m + 1 : ℕ) : ℝ) * ν i : UnitAddCircle)) ∉ U_torus :=
              fun h ↦ hm ⟨by omega, h⟩
            rw [Set.indicator_of_notMem hmU, ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hsum_le.trans_eq hsum_card) hM_pos.le
  have h12_lt_U : (1 / 2 : ℝ) < ProbabilityTheory.lowerAsymptoticDensity visitU :=
    lt_of_lt_of_le hvol_gt (le_trans hint_ge hdensU)
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (max (2 / (1 / (gridScale : ℝ) ^ 2)) 8) hβ.one_lt
  refine lt_of_lt_of_le h12_lt_U ?_
  refine lowerAsymptoticDensity_le_of_eventually_mem (m₀ := max m₀ 1) fun m hm hmU ↦ ?_
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm_ge0 : m₀ ≤ m := le_of_max_le_left hm
  refine ⟨hm1, ?_⟩
  have hm_cell : cosTorus2 (fun i : Fin 2 ↦ ((m : ℝ) * ν i : UnitAddCircle)) ∈ verifiedCellOpen :=
    hmU.2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc0 : cosCircleMap (((m : ℝ) * ν 0 : ℝ) : UnitAddCircle) =
      -2 * Real.cos ((m : ℝ) * salemTheta β i0) := by
    rw [cosCircleMap_coe]; dsimp [ν]; field_simp [hpi_pos.ne']
  have hc1 : cosCircleMap (((m : ℝ) * ν 1 : ℝ) : UnitAddCircle) =
      -2 * Real.cos ((m : ℝ) * salemTheta β i1) := by
    rw [cosCircleMap_coe]; dsimp [ν]; field_simp [hpi_pos.ne']
  dsimp only [verifiedCellOpen, cosTorus2, Set.mem_ofPred_eq] at hm_cell
  rw [hc0, hc1] at hm_cell
  obtain ⟨_, _, _, _, k, hcell⟩ := hm_cell
  have hβm : (β ^ m).IsSalem := isSalem_pow hβ hm1
  have hdeg_m : (minpoly ℤ (β ^ m)).natDegree = 6 := by
    rw [natDegree_minpoly_int_pow hβ hm1, hdeg]
  have hd_m : (minpoly ℤ (β ^ m)).natDegree / 2 - 1 = 2 := by omega
  obtain ⟨φ0, ⟨hφ0_Ioo, hφ0_cos, _, hφ0_unit, hφ0_root⟩, _⟩ := salem_pow_unit_conjugates hβ hm1 i0
  obtain ⟨φ1, ⟨hφ1_Ioo, hφ1_cos, _, hφ1_unit, hφ1_root⟩, _⟩ := salem_pow_unit_conjugates hβ hm1 i1
  let α0 : ℝ := -2 * Real.cos ((m : ℝ) * salemTheta β i0)
  let α1 : ℝ := -2 * Real.cos ((m : ℝ) * salemTheta β i1)
  have hroots_eq : ({α0, α1} : Set ℝ) =
      {salemAlpha (β ^ m) ⟨0, by omega⟩, salemAlpha (β ^ m) ⟨1, by omega⟩} := by
    have hmem_sa : ∀ φ : ℝ, aeval (2 * Real.cos φ) (salemTracePoly (β ^ m)) = 0 →
        -2 * Real.cos φ = salemAlpha (β ^ m) ⟨0, by omega⟩ ∨
        -2 * Real.cos φ = salemAlpha (β ^ m) ⟨1, by omega⟩ := by
      intro φ hroot
      have hev := congrArg (eval (2 * Real.cos φ)) (salemTracePoly_map_real_eq hβm)
      rw [eval_map, ← aeval_def, hroot, eval_mul, eval_sub, eval_X, eval_C, eval_prod] at hev
      have hne_β : 2 * Real.cos φ - (β ^ m + (β ^ m)⁻¹) ≠ 0 := by
        have h1 : 1 < β ^ m := one_lt_pow₀ hβ.one_lt (by omega)
        have h2 : 0 < β ^ m := zero_lt_one.trans h1
        have h3 : 2 < β ^ m + (β ^ m)⁻¹ := by
          have hmul : 2 * β ^ m < β ^ m * β ^ m + 1 := by nlinarith
          have hdiv := (div_lt_div_iff_of_pos_right h2).mpr hmul
          rwa [mul_div_cancel_right₀ 2 h2.ne', add_div, mul_div_cancel_right₀ (β ^ m) h2.ne',
            one_div] at hdiv
        linarith [Real.cos_le_one φ]
      have hprod0 := (mul_eq_zero.mp hev.symm).resolve_left hne_β
      let e := finCongr hd_m
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_two] at hprod0
      simp only [eval_add, eval_X, eval_C] at hprod0
      have he0 : e.symm 0 = ⟨0, by omega⟩ := rfl
      have he1 : e.symm 1 = ⟨1, by omega⟩ := rfl
      rw [he0, he1] at hprod0
      rcases mul_eq_zero.mp hprod0 with h0 | h1
      · left; linarith
      · right; linarith
    have hα0_mem := hmem_sa φ0 hφ0_root; have hα1_mem := hmem_sa φ1 hφ1_root
    rw [hφ0_cos] at hα0_mem; rw [hφ1_cos] at hα1_mem
    have hne_sa : salemAlpha (β ^ m) ⟨0, by omega⟩ ≠ salemAlpha (β ^ m) ⟨1, by omega⟩ := fun h ↦ by
      have := salemAlpha_injective hβm h; simp at this
    have hne_α : α0 ≠ α1 := by
      intro heq_α
      have hcos_eq : Real.cos φ0 = Real.cos φ1 := by
        have h1 : Real.cos ((m : ℝ) * salemTheta β i0) = Real.cos ((m : ℝ) * salemTheta β i1) := by
          dsimp only [α0, α1] at heq_α; linarith
        rw [hφ0_cos, hφ1_cos, h1]
      have hφ_eq : φ0 = φ1 :=
        Real.injOn_cos (Set.Ioo_subset_Icc_self hφ0_Ioo) (Set.Ioo_subset_Icc_self hφ1_Ioo) hcos_eq
      have hexp_eq : Complex.exp ((φ0 : ℂ) * Complex.I) = Complex.exp ((φ1 : ℂ) * Complex.I) := by
        rw [hφ_eq]
      let u0 := salemUnitRoot β i0
      let u1 := salemUnitRoot β i1
      have hu1_ne : u1 ^ m ≠ 0 := pow_ne_zero m fun h ↦ by
        have hn := norm_salemUnitRoot β i1
        rw [show salemUnitRoot β i1 = u1 from rfl, h, norm_zero] at hn
        norm_num at hn
      have hrel_cases : u0 ^ (m : ℤ) * u1 ^ (-(m : ℤ)) = 1 ∨ u0 ^ (m : ℤ) * u1 ^ (m : ℤ) = 1 := by
        rcases hφ0_unit with h0 | h0 <;> rcases hφ1_unit with h1 | h1
        · left
          have hpow : u0 ^ m = u1 ^ m := h0.symm.trans (hexp_eq.trans h1)
          rw [zpow_natCast, zpow_neg, zpow_natCast, hpow, mul_inv_cancel₀ hu1_ne]
        · right
          have hpow : u0 ^ m = (u1 ^ m)⁻¹ := h0.symm.trans (hexp_eq.trans h1)
          rw [zpow_natCast, zpow_natCast, hpow, inv_mul_cancel₀ hu1_ne]
        · right
          have hpow : (u0 ^ m)⁻¹ = u1 ^ m := h0.symm.trans (hexp_eq.trans h1)
          have hpow' : u0 ^ m = (u1 ^ m)⁻¹ := by rw [← hpow, inv_inv]
          rw [zpow_natCast, zpow_natCast, hpow', inv_mul_cancel₀ hu1_ne]
        · left
          have hpow : (u0 ^ m)⁻¹ = (u1 ^ m)⁻¹ := h0.symm.trans (hexp_eq.trans h1)
          have hpow' : u0 ^ m = u1 ^ m := inv_injective hpow
          rw [zpow_natCast, zpow_neg, zpow_natCast, hpow', mul_inv_cancel₀ hu1_ne]
      have hi0_ne : i0 ≠ i1 := by intro h; simp [i0, i1] at h
      have hm_ne_zero : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      rcases hrel_cases with hrel | hrel
      · let c : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℤ :=
          fun r ↦ if r = i0 then (m : ℤ) else if r = i1 then -(m : ℤ) else 0
        have hprod1 : ∏ r : Fin ((minpoly ℤ β).natDegree / 2 - 1),
            salemUnitRoot β r ^ c r = 1 := by
          let s := Finset.univ.erase i0 |>.erase i1
          have huniv : Finset.univ = insert i0 (insert i1 s) := by
            ext r; simp only [s, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
            tauto
          have hi0_notin : i0 ∉ insert i1 s := by simp [s, hi0_ne]
          have hi1_notin : i1 ∉ s := by simp [s]
          rw [huniv, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
          have hs1 : ∏ r ∈ s, salemUnitRoot β r ^ c r = 1 :=
            Finset.prod_eq_one fun r hr ↦ by
              have hr1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
              have hr0 : r ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [c, hr0, hr1]
          rw [hs1, mul_one]
          simp only [c, ↓reduceIte, hi0_ne.symm]
          exact hrel
        have hc0 := congrFun (salem_unit_roots_multiplicatively_independent hβ hprod1) i0
        dsimp only [c] at hc0
        simp only [↓reduceIte] at hc0
        exact hm_ne_zero hc0
      · let c : Fin ((minpoly ℤ β).natDegree / 2 - 1) → ℤ :=
          fun r ↦ if r = i0 then (m : ℤ) else if r = i1 then (m : ℤ) else 0
        have hprod1 : ∏ r : Fin ((minpoly ℤ β).natDegree / 2 - 1),
            salemUnitRoot β r ^ c r = 1 := by
          let s := Finset.univ.erase i0 |>.erase i1
          have huniv : Finset.univ = insert i0 (insert i1 s) := by
            ext r; simp only [s, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
            tauto
          have hi0_notin : i0 ∉ insert i1 s := by simp [s, hi0_ne]
          have hi1_notin : i1 ∉ s := by simp [s]
          rw [huniv, Finset.prod_insert hi0_notin, Finset.prod_insert hi1_notin]
          have hs1 : ∏ r ∈ s, salemUnitRoot β r ^ c r = 1 :=
            Finset.prod_eq_one fun r hr ↦ by
              have hr1 : r ≠ i1 := (Finset.mem_erase.mp hr).1
              have hr0 : r ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [c, hr0, hr1]
          rw [hs1, mul_one]
          simp only [c, ↓reduceIte, hi0_ne.symm]
          exact hrel
        have hc0 := congrFun (salem_unit_roots_multiplicatively_independent hβ hprod1) i0
        dsimp only [c] at hc0
        simp only [↓reduceIte] at hc0
        exact hm_ne_zero hc0
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    dsimp only [α0, α1]
    rcases hα0_mem with h0 | h0 <;> rcases hα1_mem with h1 | h1
    · exact (hne_α (h0.trans h1.symm)).elim
    · rw [h0, h1]
    · rw [h0, h1]; exact or_comm
    · exact (hne_α (h0.trans h1.symm)).elim
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hβm_large : max (2 / (1 / (gridScale : ℝ) ^ 2)) 8 < β ^ m :=
    lt_of_lt_of_le hm₀ (pow_le_pow_right₀ hβ.one_lt.le hm_ge0)
  exact inStr2Cell_imp_isMinimalPeriodic (by positivity) hcell hβm hdeg_m hroots_eq hβm_large

/-- For every sextic Salem number $\beta$, the set of $m \ge 1$ such that $\beta^m$ is a Parry
number has lower natural density strictly greater than $1/2$. -/
theorem main2_parry {β : ℝ} (hβ : β.IsSalem) (hdeg : (minpoly ℤ β).natDegree = 6) :
    1 / 2 < ProbabilityTheory.lowerAsymptoticDensity {m : ℕ | 1 ≤ m ∧ IsParryNumber (β ^ m)} := by
  refine lt_of_lt_of_le (main2 hβ hdeg) (ProbabilityTheory.lowerAsymptoticDensity_mono ?_)
  rintro m ⟨hm1, p, hmin⟩
  exact ⟨hm1, one_lt_pow₀ hβ.one_lt (by omega), 1, p, hmin⟩

end MainTheorem

end Papers.arxiv_2206_06675
