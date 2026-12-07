module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalTightness
public import Papers.arxiv_2202_01806.LocalUniform
public import Papers.arxiv_2202_01806.LocalBounds
public import Papers.arxiv_2202_01806.LocalExamples
public import Papers.arxiv_2202_01806.CentralCorollaries

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Counterexamples for Source Discrepancies and Centralized Illustrative Witness

Concrete counterexamples on canonical carriers for source discrepancies in `arXiv:2202.01806v2`,
plus
the joint non-vacuity witness for the centralized illustrative example:

- `erratum_corollary1_binary_half` (Corollary 1, `Bool`, $\mathcal{E} = 1/2$,
  $P_{e,1} = P_{e,2} = 1/2$).
- `erratum_remark2_subset_nonzero` (Remark 2(2), `GenomicBase`,
  $\mathcal{L} \subseteq \mathcal{S}$).
- `disjointIndepQueryCounterexamplePMF`, `erratum_remark2_disjoint_indep_query_mech2_pos`
  (Appendix C Remark 2(1)(b), `Disjoint L S`, $I(A; \mathbf{X}_{\mathcal{S}}) = 0$,
  $P_{e,2} = 1/2$).
- `prop1CounterexamplePMF`, `erratum_prop1_localMech1_strict_lt`,
  `erratum_prop1_localMech2_strict_lt` (Proposition 1 / Appendix D strict gaps).
- `paperCorollary2Formula`, `erratum_corollary2_binary_half_nonzero`,
  `erratum_corollary2_formula_k2_mismatch`, `erratum_corollary2_formula_k1_nonempty_sdiff`
  (Corollary 2 $\mathcal{E} \le 0.5$ claim and closed form).
- `erratum_appendixB_cmi_ne_mi` (Appendix B XOR one-time pad: $I(A; Y) = 0 \ne \log 2$).
- `erratum_appendixE_marginal_mismatch` (Appendix E marginal: `3 / 4 ≠ 7 / 4`).
- `witness_central_illustrative_markov` (centralized illustrative example, `K = 3, N = 2`,
  $\phi = 1/2$).

## Source correspondence

- `main.tex`: Corollary 1 (`main.tex:371-373`), Remark 2
  (`main.tex:392, 394-395`, Appendix C `main.tex:902, 910`), Proposition 1
  (`main.tex:439-444`, Appendix D `main.tex:934-940`, Equations `(40)`–`(41)`), Centralized
  Illustrative Example (`main.tex:506-538`), Corollary 2 (`main.tex:546-549`), Appendix B
  (`main.tex:852`, Equation `(31)`), and Appendix E (`main.tex:949-950, 957`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

local instance instNonemptyGenomicBaseErrata : Nonempty GenomicBase := ⟨.A⟩
/-- Local discrete measurable space on `GenomicBase` used by errata witnesses. -/
local instance instMeasurableSpaceGenomicBaseErrata : MeasurableSpace GenomicBase := ⊤
local instance instMeasurableSingletonClassGenomicBaseErrata :
    MeasurableSingletonClass GenomicBase := ⟨fun _ ↦ trivial⟩

/-! ### Common Finite-Space Helpers -/

private def fin2PairEquiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fin2PairEquiv_symm_zero {α : Type*} (a b : α) :
    fin2PairEquiv.symm (a, b) 0 = a := by rfl

private lemma fin2PairEquiv_symm_one {α : Type*} (a b : α) :
    fin2PairEquiv.symm (a, b) 1 = b := by rfl

private lemma sum_fin2 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 2 → α) → M) :
    ∑ x : Fin 2 → α, f x = ∑ a : α, ∑ b : α, f (fin2PairEquiv.symm (a, b)) := by
  rw [Fintype.sum_equiv fin2PairEquiv f (fun p ↦ f (fin2PairEquiv.symm p)) (fun x ↦ by simp)]
  exact Fintype.sum_prod_type _

private lemma sum_fin2_genomicBase_ofReal_eq_one (w : GenomicBase → GenomicBase → ℝ)
    (hw0 : ∀ a b, 0 ≤ w a b) (hw1 : ∑ a : GenomicBase, ∑ b : GenomicBase, w a b = 1) :
    ∑ x : Fin 2 → GenomicBase, ENNReal.ofReal (w (x 0) (x 1)) = 1 := by
  rw [sum_fin2]
  simp_rw [fin2PairEquiv_symm_zero, fin2PairEquiv_symm_one,
    ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hw0 _ b]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hw0 a b, hw1,
    ENNReal.ofReal_one]

private lemma restrict_fin2_singleton_iff {α : Type*} {I : Finset (Fin 2)} {i₀ : Fin 2}
    (hmem : i₀ ∈ I) (huniq : ∀ i ∈ I, i = i₀) (x : Fin 2 → α) (a : α) :
    I.restrict x = (fun _ ↦ a) ↔ x i₀ = a :=
  ⟨fun h ↦ congrFun h ⟨i₀, hmem⟩, fun hx ↦ funext fun ⟨i, hi⟩ ↦ by cases huniq i hi; exact hx⟩

private lemma singletonBlock_surj {α : Type*} {I : Finset (Fin 2)} {i₀ : Fin 2}
    (hmem : i₀ ∈ I) (huniq : ∀ i ∈ I, i = i₀) (u : I → α) : ∃ a : α, u = fun _ ↦ a :=
  ⟨u ⟨i₀, hmem⟩, funext fun ⟨i, hi⟩ ↦ by cases huniq i hi; rfl⟩

private lemma toReal_pmf_map_eq_sum_ite {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (y : β) :
    (P.map f y).toReal = ∑ x : α, if f x = y then (P x).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : f x = y <;> simp [h, Ne.symm]

private lemma pmf_map_real_singleton {α β : Type*} [Fintype α] [DecidableEq β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : PMF α) {f : α → β} (hf : Measurable f) (y : β) :
    (P.toMeasure.map f).real {y} = ∑ x : α, if f x = y then (P x).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_map _ P hf, ← Measure.real, measureReal_toMeasure_singleton,
    toReal_pmf_map_eq_sum_ite]

private lemma jointMarginal_fin2 {α : Type*} [Finite α]
    (P : PMF (Fin 2 → α)) {I J : Finset (Fin 2)} {i₀ j₀ : Fin 2} (hne : i₀ ≠ j₀)
    (hi : i₀ ∈ I) (hui : ∀ i ∈ I, i = i₀) (hj : j₀ ∈ J) (huj : ∀ j ∈ J, j = j₀)
    (a b : α) :
    (jointMarginalPMF P I J (fun _ ↦ a, fun _ ↦ b)).toReal =
      (P (fun k ↦ if k = i₀ then a else b)).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [jointMarginalPMF_def, toReal_pmf_map_eq_sum_ite,
    Finset.sum_eq_single (fun k : Fin 2 ↦ if k = i₀ then a else b)]
  · simp [restrict_fin2_singleton_iff hi hui, restrict_fin2_singleton_iff hj huj, hne.symm]
  · intro x _ hx
    rw [ite_eq_right_iff]; intro heq
    have h0 : x i₀ = a := (restrict_fin2_singleton_iff hi hui x a).mp (Prod.mk.inj heq).1
    have h1 : x j₀ = b := (restrict_fin2_singleton_iff hj huj x b).mp (Prod.mk.inj heq).2
    exact absurd (funext fun k ↦ by
      fin_cases k <;> fin_cases i₀ <;> fin_cases j₀ <;> simp_all) hx
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma measure_eq_of_singleton_real {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext s _
  have hs : ∀ ρ : Measure α, ρ s = ∑ x ∈ Finset.univ.filter (· ∈ s), ρ {x} := fun ρ ↦ by
    have hset : s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext x; simp
    conv_lhs => rw [hset]; rw [← sum_measure_singleton]
  rw [hs μ, hs ν]
  exact Finset.sum_congr rfl fun x _ ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top ν {x})).mp (h x)

private lemma indepFun_of_pmf_real_singleton {α β γ : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ]
    (P : PMF α) {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ b c, (P.toMeasure.map fun x ↦ (f x, g x)).real {(b, c)} =
      (P.toMeasure.map f).real {b} * (P.toMeasure.map g).real {c}) :
    f ⟂ᵢ[P.toMeasure] g := by
  refine (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr ?_
  have _ : IsProbabilityMeasure (P.toMeasure.map fun x ↦ (f x, g x)) :=
    (Measure.isProbabilityMeasure_map_iff (hf.prodMk hg).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.toMeasure.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.toMeasure.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine measure_eq_of_singleton_real fun ⟨b, c⟩ ↦ ?_
  rw [h b c, Measure.real, Measure.real, Measure.real, ← Set.singleton_prod_singleton,
    Measure.prod_prod, ENNReal.toReal_mul]

private lemma toReal_aggAnsPMF_eq_sum_centralCondProb {K N : ℕ} {𝒳 : Type*} [Fintype 𝒳]
    [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) :
    (aggAnsPMF P L v a).toReal = ∑ xS : Fin K → (S → 𝒳),
      (sensitiveMatrixPMF P S xS).toReal * centralCondProb P L S v a xS := by
  have hmap : (aggSensitiveJointPMF P L S v).map Prod.fst = aggAnsPMF P L v := by
    rw [aggSensitiveJointPMF_def, aggAnsPMF_def, PMF.map_comp]; rfl
  rw [← hmap, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun xS _ ↦ (aggSensitiveJointPMF P L S v).apply_ne_top (a, xS)]
  exact Finset.sum_congr rfl fun xS _ ↦
    toReal_aggSensitiveJointPMF_eq_mul_centralCondProb P L S v a xS

private lemma centralMinCondProb_le_toReal_aggAnsPMF {K N : ℕ} {𝒳 : Type*} [Fintype 𝒳]
    [DecidableEq 𝒳] (P : Fin K → PMF (Fin N → 𝒳)) (L S : Finset (Fin N)) (v : L → 𝒳)
    (a : Fin (K + 1)) :
    centralMinCondProb P L S v a ≤ (aggAnsPMF P L v a).toReal := by
  rw [toReal_aggAnsPMF_eq_sum_centralCondProb P L S v a]
  calc centralMinCondProb P L S v a
      = ∑ xS, (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v a := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (sensitiveMatrixPMF P S), one_mul]
    _ ≤ ∑ xS, (sensitiveMatrixPMF P S xS).toReal * centralCondProb P L S v a xS := by
          refine Finset.sum_le_sum fun xS _ ↦ ?_
          by_cases hxS : sensitiveMatrixPMF P S xS = 0
          · simp [hxS]
          · exact mul_le_mul_of_nonneg_left (centralMinCondProb_le_of_ne_zero P L S v a hxS)
              ENNReal.toReal_nonneg

/-! ### Erratum 1: Corollary 1 Binary Alphabet at $\mathcal{E} = 1 / 2$ -/

/-- Counterexample over $|\mathcal{X}| = 2$ (`Bool`, `N = 1`, `L = S = Finset.univ`) under the
uniform i.i.d. prior: $\mathcal{E} = 1 / 2 \le 1 / 2$, yet
$P_{e,1} = P_{e,2} = \min\{P_{e,1}, P_{e,2}\} = 1 / 2 \ne 0$. -/
theorem erratum_corollary1_binary_half :
    let L : Finset (Fin 1) := Finset.univ
    let S : Finset (Fin 1) := Finset.univ
    let v : L → Bool := fun _ ↦ true
    let P : PMF (Fin 1 → Bool) := prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype Bool)
    overlapMismatchProb P L S v = 1 / 2 ∧ overlapMismatchProb P L S v ≤ 1 / 2 ∧
      localErrorProb P L v (localMech1 P L S v) = 1 / 2 ∧
      localErrorProb P L v (localMech2 P L S v) = 1 / 2 ∧
      min (localErrorProb P L v (localMech1 P L S v))
        (localErrorProb P L v (localMech2 P L S v)) ≠ 0 := by
  intro L S v P
  have hov : overlapLocs L S = Finset.univ := by ext i; simp [L, S]
  have hns : nonSensitiveQueryLocs L S = ∅ := by ext i; simp [L, S]
  have hE : overlapMismatchProb P L S v = 1 / 2 := by
    rw [overlapMismatchProb_uniformProd, hov, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool]; norm_num
  have hEle : overlapMismatchProb P L S v ≤ 1 / 2 := by rw [hE]
  have hPe1 : localErrorProb P L v (localMech1 P L S v) = 1 / 2 := by
    rw [localErrorProb_localMech1_uniformProd_le_half L S v hEle, hns, Finset.card_empty, hE]
    norm_num
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 1 / 2 := by
    rw [localErrorProb_localMech2_uniformProd_le_half L S v hEle, hns, Finset.card_empty, hE]
    norm_num
  exact ⟨hE, hEle, hPe1, hPe2, by rw [hPe1, hPe2]; norm_num⟩

/-! ### Erratum 2: Remark 2(2) Nonzero Error When $\mathcal{L} \subseteq \mathcal{S}$ -/

/-- Counterexample when $\mathcal{L} \subseteq \mathcal{S}$: on `GenomicBase` with `N = 1`,
`L = S = Finset.univ`, `v = fun _ ↦ .A`, and uniform prior `P`, both `localErrorLowerBound` and
$\min\{P_{e,1}, P_{e,2}\}$ equal `1 / 4 ≠ 0`. -/
theorem erratum_remark2_subset_nonzero :
    let L : Finset (Fin 1) := Finset.univ
    let S : Finset (Fin 1) := Finset.univ
    let v : L → GenomicBase := fun _ ↦ .A
    let P : PMF (Fin 1 → GenomicBase) :=
      prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype GenomicBase)
    L ⊆ S ∧ localErrorLowerBound P L S v = 1 / 4 ∧
      min (localErrorProb P L v (localMech1 P L S v))
        (localErrorProb P L v (localMech2 P L S v)) = 1 / 4 ∧
      localErrorLowerBound P L S v ≠ 0 ∧
      min (localErrorProb P L v (localMech1 P L S v))
        (localErrorProb P L v (localMech2 P L S v)) ≠ 0 := by
  intro L S v P
  have hblk : blockProb P L v = 1 / 4 := by
    rw [blockProb_uniformProd, Finset.card_univ, Fintype.card_fin, card_genomicBase]; norm_num
  obtain ⟨hlb, hmin⟩ := remark2_subset P v Finset.Subset.rfl
  rw [hblk, show min (1 / 4 : ℝ) (1 - 1 / 4) = 1 / 4 by norm_num] at hlb hmin
  refine ⟨Finset.Subset.rfl, hlb, hmin, ?_, ?_⟩ <;> [rw [hlb]; rw [hmin]] <;> norm_num

/-! ### Erratum 3: Appendix C Remark 2(1)(b) Intermediate Identity -/

private def disjointIndepW (a b : GenomicBase) : ℝ :=
  match a, b with
  | .A, .A | .T, .A | .A, .T | .T, .T | .A, .G | .G, .G | .A, .C | .C, .C => 1 / 8
  | _, _ => 0

/-- Counterexample PMF on `Fin 2 → GenomicBase` with `Disjoint L S` and query independence
$I(A; \mathbf{X}_{\mathcal{S}}) = 0$ where $P_{e,2} > 0$, assigning weight `1 / 8` to
`(A, A), (T, A), (A, T), (T, T), (A, G), (G, G), (A, C), (C, C)` and `0` elsewhere. -/
def disjointIndepQueryCounterexamplePMF : PMF (Fin 2 → GenomicBase) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (disjointIndepW (x 0) (x 1)))
    (sum_fin2_genomicBase_ofReal_eq_one disjointIndepW
      (fun a b ↦ by cases a <;> cases b <;> norm_num [disjointIndepW])
      (by simp [sum_genomicBase, disjointIndepW]; norm_num))

/-- Real-valued pointwise evaluation of `disjointIndepQueryCounterexamplePMF`. -/
@[simp] lemma toReal_disjointIndepQueryCounterexamplePMF_apply (x : Fin 2 → GenomicBase) :
    (disjointIndepQueryCounterexamplePMF x).toReal =
      match x 0, x 1 with
      | .A, .A | .T, .A | .A, .T | .T, .T
      | .A, .G | .G, .G | .A, .C | .C, .C => (1 / 8 : ℝ)
      | _, _ => 0 := by
  rw [disjointIndepQueryCounterexamplePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  · rfl
  · dsimp [disjointIndepW]; split <;> norm_num

/-- Counterexample with `L = {0}`, `S = {1}`, `v = fun _ ↦ .A`, and
`P = disjointIndepQueryCounterexamplePMF`: `Disjoint L S`,
$I(A; \mathbf{X}_{\mathcal{S}}) = 0$, and $P_{e,1} = 0$, yet $P_{e,2} = 1 / 2 \ne 0$. -/
theorem erratum_remark2_disjoint_indep_query_mech2_pos :
    let P := disjointIndepQueryCounterexamplePMF
    let L : Finset (Fin 2) := {0}
    let S : Finset (Fin 2) := {1}
    let v : L → GenomicBase := fun _ ↦ .A
    Disjoint L S ∧
      (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal = 0 ∧
      localErrorProb P L v (localMech1 P L S v) = 0 ∧
      localErrorProb P L v (localMech2 P L S v) = 1 / 2 ∧
      localErrorProb P L v (localMech2 P L S v) ≠ 0 := by
  intro P L S v
  have hLS : Disjoint L S := by decide
  have h0L : ∀ x : Fin 2 → GenomicBase, (L.restrict x = v) ↔ x 0 = .A := fun x ↦
    restrict_fin2_singleton_iff (by decide : (0 : Fin 2) ∈ L)
      (fun _ h ↦ Finset.mem_singleton.mp h) x .A
  have h1S : ∀ (x : Fin 2 → GenomicBase) (b : GenomicBase),
      (S.restrict x = fun _ ↦ b) ↔ x 1 = b := fun x b ↦
    restrict_fin2_singleton_iff (by decide : (1 : Fin 2) ∈ S)
      (fun _ h ↦ Finset.mem_singleton.mp h) x b
  have hblk_L : blockProb P L v = 1 / 2 := by
    rw [blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
    simp_rw [h0L, fin2PairEquiv_symm_zero]; simp [P, sum_genomicBase, fin2PairEquiv]; norm_num
  have hblk_S : ∀ w : S → GenomicBase, blockProb P S w = 1 / 4 := fun w ↦ by
    obtain ⟨b, rfl⟩ := singletonBlock_surj (by decide : (1 : Fin 2) ∈ S)
      (fun _ h ↦ Finset.mem_singleton.mp h) w
    rw [blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
    simp_rw [h1S, fin2PairEquiv_symm_one]
    cases b <;> simp [P, sum_genomicBase, fin2PairEquiv] <;> norm_num
  have hsupp : ∀ w : S → GenomicBase, marginalPMF P S w ≠ 0 := fun w ↦
    marginalPMF_ne_zero_of_blockProb_pos P (by rw [hblk_S]; norm_num)
  have hind : localQueryAns L v ⟂ᵢ[P.toMeasure] S.restrict := by
    refine indepFun_of_pmf_real_singleton P Measurable.of_discrete Measurable.of_discrete
      fun q w ↦ ?_
    obtain ⟨b, rfl⟩ := singletonBlock_surj (by decide : (1 : Fin 2) ∈ S)
      (fun _ h ↦ Finset.mem_singleton.mp h) w
    have hq_iff : ∀ x, localQueryAns L v x = q ↔ decide (x 0 = .A) = q := fun x ↦ by
      rw [localQueryAns_def]; by_cases hx : x 0 = .A <;> simp [h0L, hx]
    have hL : (P.toMeasure.map (localQueryAns L v)).real {q} = 1 / 2 := by
      rw [pmf_map_real_singleton P Measurable.of_discrete, sum_fin2]
      simp_rw [hq_iff, fin2PairEquiv_symm_zero]
      cases q <;> simp [P, sum_genomicBase, fin2PairEquiv] <;> norm_num
    have hS : (P.toMeasure.map S.restrict).real {fun _ ↦ b} = 1 / 4 := by
      rw [Measure.real, PMF.toMeasure_map _ P Measurable.of_discrete, ← Measure.real,
        measureReal_toMeasure_singleton, ← marginalPMF_def, ← blockProb_def, hblk_S]
    rw [pmf_map_real_singleton P Measurable.of_discrete, sum_fin2, hL, hS]
    simp_rw [Prod.mk.injEq, hq_iff, h1S, fin2PairEquiv_symm_zero, fin2PairEquiv_symm_one]
    cases q <;> cases b <;> simp [P, sum_genomicBase, fin2PairEquiv] <;> norm_num
  have hI : (mutualInfoRV (localQueryAns L v) S.restrict P.toMeasure).toReal = 0 := by
    simp [(mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr hind]
  obtain ⟨_, hPe1, _⟩ := remark2_disjoint_indep_query P v hLS hI
  have hns_mem : (0 : Fin 2) ∈ nonSensitiveQueryLocs L S :=
    mem_nonSensitiveQueryLocs.mpr ⟨by decide, by decide⟩
  have hns_uniq : ∀ i ∈ nonSensitiveQueryLocs L S, i = 0 := fun _ h ↦
    Finset.mem_singleton.mp (mem_nonSensitiveQueryLocs.mp h).1
  have hmin_other : ∀ u ≠ restrictRefNonSensitive L S v,
      minCondBlockProb P (nonSensitiveQueryLocs L S) S u = 0 := by
    intro u hu
    obtain ⟨a, rfl⟩ := singletonBlock_surj hns_mem hns_uniq u
    have haA : a ≠ .A := fun h ↦ hu <| funext fun ⟨i, hi⟩ ↦ by
      cases hns_uniq i hi; simpa [restrictRefNonSensitive_apply, v] using h
    have hz : ∀ b, (jointMarginalPMF P (nonSensitiveQueryLocs L S) S
        (fun _ ↦ a, fun _ ↦ b)).toReal = (P (fin2PairEquiv.symm (a, b))).toReal := fun b ↦ by
      rw [jointMarginal_fin2 P (by decide : (0 : Fin 2) ≠ 1) hns_mem hns_uniq
        (by decide : (1 : Fin 2) ∈ S) (fun _ h ↦ Finset.mem_singleton.mp h) a b]
      rfl
    cases a
    · exact absurd rfl haA
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _ (hsupp (fun _ ↦ .G))
        (by rw [condBlockProb_def, hz]; simp [P, fin2PairEquiv])
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _ (hsupp (fun _ ↦ .A))
        (by rw [condBlockProb_def, hz]; simp [P, fin2PairEquiv])
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P _ S _ (hsupp (fun _ ↦ .A))
        (by rw [condBlockProb_def, hz]; simp [P, fin2PairEquiv])
  have hE : overlapMismatchProb P L S v = 0 := by
    have hov : overlapLocs L S = ∅ := overlapLocs_eq_empty_iff.mpr hLS
    have : Unique (overlapLocs L S → GenomicBase) :=
      ⟨⟨fun i ↦ absurd (hov ▸ i.2) (Finset.notMem_empty i.1)⟩,
        fun _ ↦ funext fun i ↦ absurd (hov ▸ i.2) (Finset.notMem_empty i.1)⟩
    have hsum := sum_blockProb P (overlapLocs L S)
    rw [Fintype.sum_subsingleton _ (restrictRefOverlap L S v)] at hsum
    rw [overlapMismatchProb_def, hsum, sub_self]
  have hPe2 : localErrorProb P L v (localMech2 P L S v) = 1 / 2 := by
    rw [localErrorProb_localMech2_le_half P L S v (by rw [hE]; norm_num), hblk_L,
      Finset.sum_eq_zero fun u hu ↦ hmin_other u (Finset.mem_erase.mp hu).1]; norm_num
  exact ⟨hLS, hI, hPe1, hPe2, by rw [hPe2]; norm_num⟩

/-! ### Erratum 4: Proposition 1 Strict Gap Counterexamples -/

private def prop1W (a b : GenomicBase) : ℝ :=
  match a, b with
  | .A, .A | .T, .A => 1 / 3
  | .A, .T => 1 / 12
  | .G, .T => 1 / 4
  | _, _ => 0

/-- Counterexample PMF on `Fin 2 → GenomicBase` showing a strict i.i.d. aggregation gap for
`localMech1`, assigning weights `1 / 3` to `(A, A)` and `(T, A)`, `1 / 12` to `(A, T)`, `1 / 4` to
`(G, T)`, and `0` elsewhere. -/
def prop1CounterexamplePMF : PMF (Fin 2 → GenomicBase) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (prop1W (x 0) (x 1)))
    (sum_fin2_genomicBase_ofReal_eq_one prop1W
      (fun a b ↦ by cases a <;> cases b <;> norm_num [prop1W])
      (by simp [sum_genomicBase, prop1W]; norm_num))

/-- Real-valued pointwise evaluation of `prop1CounterexamplePMF`. -/
@[simp] lemma toReal_prop1CounterexamplePMF_apply (x : Fin 2 → GenomicBase) :
    (prop1CounterexamplePMF x).toReal =
      match x 0, x 1 with
      | .A, .A | .T, .A => (1 / 3 : ℝ)
      | .A, .T => (1 / 12 : ℝ)
      | .G, .T => (1 / 4 : ℝ)
      | _, _ => 0 := by
  rw [prop1CounterexamplePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  · rfl
  · dsimp [prop1W]; split <;> norm_num

/-- Counterexample showing a strict i.i.d. aggregation gap for `localMech1`: on
`prop1CounterexamplePMF` with `K = 2`, `L = {0, 1}`, `S = {1}`, `v = fun _ ↦ .A`, we have
$\mathcal{E} = 1 / 3 \le 1 / 2$, $P_{e,1} = 1 / 4 < 2 / 3 = P_{e,2}$, strict inequality
$\mathrm{EAE} < 2 \min\{P_{e,1}, P_{e,2}\}$, and the unadjusted difference formula yields
`1 / 3` instead of the true `1 / 6`. -/
theorem erratum_prop1_localMech1_strict_lt :
    let P₀ := prop1CounterexamplePMF
    let L : Finset (Fin 2) := {0, 1}
    let S : Finset (Fin 2) := {1}
    let v : L → GenomicBase := fun _ ↦ .A
    let W₁ := localMech1 P₀ L S v
    let W₂ := localMech2 P₀ L S v
    overlapMismatchProb P₀ L S v = 1 / 3 ∧ overlapMismatchProb P₀ L S v ≤ 1 / 2 ∧
      localErrorProb P₀ L v W₁ = 1 / 4 ∧ localErrorProb P₀ L v W₂ = 2 / 3 ∧
      min (localErrorProb P₀ L v W₁) (localErrorProb P₀ L v W₂) = 1 / 4 ∧
      localAggEAE (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₁) <
        2 * min (localErrorProb P₀ L v W₁) (localErrorProb P₀ L v W₂) ∧
      (2 : ℝ) * |blockProb P₀ L v -
          minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) *
            blockProb P₀ (overlapLocs L S) (restrictRefOverlap L S v)| = 1 / 3 ∧
      |∑ _k : Fin 2, (localError10 P₀ L v W₁ - localError01 P₀ L v W₁)| = 1 / 6 ∧
      (2 : ℝ) * |blockProb P₀ L v -
          minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) *
            blockProb P₀ (overlapLocs L S) (restrictRefOverlap L S v)| ≠
        |∑ _k : Fin 2, (localError10 P₀ L v W₁ - localError01 P₀ L v W₁)| := by
  intro P₀ L S v W₁ W₂
  have h1S : ∀ (x : Fin 2 → GenomicBase) (b : GenomicBase),
      (S.restrict x = fun _ ↦ b) ↔ x 1 = b := fun x b ↦
    restrict_fin2_singleton_iff (by decide : (1 : Fin 2) ∈ S)
      (fun _ h ↦ Finset.mem_singleton.mp h) x b
  have hns_mem : (0 : Fin 2) ∈ nonSensitiveQueryLocs L S :=
    mem_nonSensitiveQueryLocs.mpr ⟨by decide, by decide⟩
  have hns_uniq : ∀ i ∈ nonSensitiveQueryLocs L S, i = 0 := fun i hi ↦ by
    have h := mem_nonSensitiveQueryLocs.mp hi; fin_cases i <;> simp_all [L, S]
  have hov_mem : (1 : Fin 2) ∈ overlapLocs L S := mem_overlapLocs.mpr ⟨by decide, by decide⟩
  have hov_uniq : ∀ i ∈ overlapLocs L S, i = 1 := fun i hi ↦
    Finset.mem_singleton.mp (by simpa [L, S] using (mem_overlapLocs.mp hi).2)
  have hblk_S : ∀ b : GenomicBase, blockProb P₀ S (fun _ ↦ b) =
      match b with | .A => 2 / 3 | .T => 1 / 3 | .G => 0 | .C => 0 := fun b ↦ by
    rw [blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
    simp_rw [h1S, fin2PairEquiv_symm_one]
    cases b <;> simp [P₀, sum_genomicBase, fin2PairEquiv] <;> norm_num
  have hblk_ov : blockProb P₀ (overlapLocs L S) (restrictRefOverlap L S v) = 2 / 3 := by
    have hres : restrictRefOverlap L S v = fun _ ↦ .A :=
      funext fun ⟨i, hi⟩ ↦ by cases hov_uniq i hi; simp [restrictRefOverlap_apply, v]
    rw [hres, blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
    simp_rw [restrict_fin2_singleton_iff hov_mem hov_uniq, fin2PairEquiv_symm_one]
    simp [P₀, sum_genomicBase, fin2PairEquiv]; norm_num
  have hE : overlapMismatchProb P₀ L S v = 1 / 3 := by
    rw [overlapMismatchProb_def, hblk_ov]; norm_num
  have hEle : overlapMismatchProb P₀ L S v ≤ 1 / 2 := by rw [hE]; norm_num
  have hL_iff : ∀ x : Fin 2 → GenomicBase, L.restrict x = v ↔ x 0 = .A ∧ x 1 = .A := fun x ↦
    ⟨fun h ↦ ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩,
      fun ⟨h0, h1⟩ ↦ funext fun ⟨i, _⟩ ↦ by fin_cases i <;> assumption⟩
  have hblk_L : blockProb P₀ L v = 1 / 3 := by
    rw [blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
    simp_rw [hL_iff, fin2PairEquiv_symm_zero, fin2PairEquiv_symm_one]
    simp [P₀, sum_genomicBase, fin2PairEquiv]
  have hjoint : ∀ a b : GenomicBase,
      (jointMarginalPMF P₀ (nonSensitiveQueryLocs L S) S (fun _ ↦ a, fun _ ↦ b)).toReal =
        (P₀ (fin2PairEquiv.symm (a, b))).toReal := fun a b ↦ by
    rw [jointMarginal_fin2 P₀ (by decide : (0 : Fin 2) ≠ 1) hns_mem hns_uniq
      (by decide : (1 : Fin 2) ∈ S) (fun _ h ↦ Finset.mem_singleton.mp h) a b]; rfl
  have hsupp_A : marginalPMF P₀ S (fun _ ↦ .A) ≠ 0 :=
    marginalPMF_ne_zero_of_blockProb_pos P₀ (by rw [hblk_S]; norm_num)
  have hsupp_T : marginalPMF P₀ S (fun _ ↦ .T) ≠ 0 :=
    marginalPMF_ne_zero_of_blockProb_pos P₀ (by rw [hblk_S]; norm_num)
  have hcond_AA : condBlockProb P₀ (nonSensitiveQueryLocs L S) S
      (fun _ ↦ .A) (fun _ ↦ .A) = 1 / 2 := by
    rw [condBlockProb_def, hjoint, hblk_S]; simp [P₀, fin2PairEquiv]; norm_num
  have hcond_AT : condBlockProb P₀ (nonSensitiveQueryLocs L S) S
      (fun _ ↦ .A) (fun _ ↦ .T) = 1 / 4 := by
    rw [condBlockProb_def, hjoint, hblk_S]; simp [P₀, fin2PairEquiv]; norm_num
  have hmin_A : minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (fun _ ↦ .A) = 1 / 4 := by
    refine le_antisymm ((minCondBlockProb_le_of_ne_zero P₀ _ S _ hsupp_T).trans_eq hcond_AT) ?_
    rw [minCondBlockProb_def, Finset.le_inf'_iff]
    intro w hw
    obtain ⟨b, rfl⟩ := singletonBlock_surj (by decide : (1 : Fin 2) ∈ S)
      (fun _ h ↦ Finset.mem_singleton.mp h) w
    rw [mem_supportFinset_iff] at hw
    rcases b with _ | _ | _ | _
    · rw [hcond_AA]; norm_num
    · rw [hcond_AT]
    all_goals exact absurd (((ENNReal.toReal_eq_zero_iff _).mp
      (blockProb_def P₀ S _ ▸ hblk_S _)).resolve_right ((marginalPMF P₀ S).apply_ne_top _)) hw
  have hu_eq : restrictRefNonSensitive L S v = fun _ ↦ .A :=
    funext fun ⟨i, hi⟩ ↦ by cases hns_uniq i hi; simp [restrictRefNonSensitive_apply, v]
  have hmin_v : minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S
      (restrictRefNonSensitive L S v) = 1 / 4 := by rw [hu_eq, hmin_A]
  have hmin_other : ∀ u ≠ restrictRefNonSensitive L S v,
      minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S u = 0 := by
    intro u hu
    obtain ⟨a, rfl⟩ := singletonBlock_surj hns_mem hns_uniq u
    have haA : a ≠ .A := fun h ↦ hu (h ▸ hu_eq.symm)
    cases a
    · exact absurd rfl haA
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P₀ _ S _ hsupp_T
        (by rw [condBlockProb_def, hjoint, hblk_S]; simp [P₀, fin2PairEquiv])
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P₀ _ S _ hsupp_A
        (by rw [condBlockProb_def, hjoint, hblk_S]; simp [P₀, fin2PairEquiv])
    · exact minCondBlockProb_eq_zero_of_condBlockProb_eq_zero P₀ _ S _ hsupp_A
        (by rw [condBlockProb_def, hjoint, hblk_S]; simp [P₀, fin2PairEquiv])
  have hPe1 : localErrorProb P₀ L v W₁ = 1 / 4 := by
    rw [localErrorProb_localMech1_le_half P₀ L S v hEle, hblk_L, hE, hmin_v]; norm_num
  have hPe2 : localErrorProb P₀ L v W₂ = 2 / 3 := by
    rw [localErrorProb_localMech2_le_half P₀ L S v hEle, hblk_L,
      Finset.sum_eq_zero fun u hu ↦ hmin_other u (Finset.mem_erase.mp hu).1]; norm_num
  have hmin_Pe : min (localErrorProb P₀ L v W₁) (localErrorProb P₀ L v W₂) = 1 / 4 := by
    rw [hPe1, hPe2]; norm_num
  have h01 : localError01 P₀ L v W₁ = 1 / 6 := by
    rw [localError01_def, sum_fin2]
    have hq_iff : ∀ a b, localQueryAns L v (fin2PairEquiv.symm (a, b)) = true ↔
        a = .A ∧ b = .A := fun a b ↦ by rw [localQueryAns_eq_true_iff, hL_iff]; rfl
    have hterm : ∀ a b, (if localQueryAns L v (fin2PairEquiv.symm (a, b)) = true then
        (P₀ (fin2PairEquiv.symm (a, b))).toReal * (W₁ (fin2PairEquiv.symm (a, b)) false).toReal
        else 0) = if a = .A ∧ b = .A then 1 / 6 else 0 := fun a b ↦ by
      by_cases hq : localQueryAns L v (fin2PairEquiv.symm (a, b)) = true
      · obtain ⟨rfl, rfl⟩ := (hq_iff a b).mp hq
        have hns : (nonSensitiveQueryLocs L S).restrict
            (fin2PairEquiv.symm (GenomicBase.A, GenomicBase.A)) =
            restrictRefNonSensitive L S v := by
          rw [hu_eq, restrict_fin2_singleton_iff hns_mem hns_uniq]; rfl
        have hS : S.restrict (fin2PairEquiv.symm (GenomicBase.A, GenomicBase.A)) =
            fun _ ↦ .A := by rw [h1S]; rfl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hq h, show W₁ _ _ = localMech1 P₀ L S v _ _ from rfl,
          toReal_localMech1_false, localMech1Prob_def,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hns, hEle⟩ h, dependenceRatio_def, hns, hmin_v,
          hS, hu_eq, hcond_AA]; simp [P₀, fin2PairEquiv]; norm_num
      · have hnot : ¬ (a = .A ∧ b = .A) := fun hab ↦ hq ((hq_iff a b).mpr hab)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp_rw [hterm, sum_genomicBase]; norm_num
  have h10 : localError10 P₀ L v W₁ = 1 / 12 := by
    linarith [localError10_add_localError01 P₀ L v W₁, hPe1, h01]
  have heae_lt : localAggEAE (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₁) <
      2 * min (localErrorProb P₀ L v W₁) (localErrorProb P₀ L v W₂) := by
    rw [hmin_Pe, ← hPe1]
    refine lt_of_le_of_ne (by simpa [Finset.sum_const, nsmul_eq_mul] using
        localAggEAE_le_sum_localErrorProb (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₁)) fun heq ↦ ?_
    rcases (localAggEAE_iid_eq_mul_localErrorProb_iff (K := 2) le_rfl P₀ L v W₁).mp
        (by simpa using heq) with h | h <;> linarith
  have hAppD : (2 : ℝ) * |blockProb P₀ L v -
      minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S (restrictRefNonSensitive L S v) *
        blockProb P₀ (overlapLocs L S) (restrictRefOverlap L S v)| = 1 / 3 := by
    rw [hblk_L, hmin_v, hblk_ov]; norm_num
  have hTrue : |∑ _k : Fin 2, (localError10 P₀ L v W₁ - localError01 P₀ L v W₁)| = 1 / 6 := by
    rw [h10, h01, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  exact ⟨hE, hEle, hPe1, hPe2, hmin_Pe, heae_lt, hAppD, hTrue, by rw [hAppD, hTrue]; norm_num⟩

private lemma case2_markov_half_minCond
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase) :
    minCondBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2) (by norm_num) (by norm_num))
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u = 1 / 6 ∧
      ∀ w, condBlockProb
        (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2) (by norm_num) (by norm_num))
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u w =
          genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩) := by
  let P₀ := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
    (by norm_num) (by norm_num)
  have hcond : ∀ w, condBlockProb P₀ (nonSensitiveQueryLocs exampleQueryLocs
      exampleCase2SensitiveLocs) exampleCase2SensitiveLocs u w =
      genomicMarkovTransition (1 / 2) (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩) := fun w ↦ by
    rw [case2_condBlockProb_eq (PMF.uniformFintype GenomicBase) (by norm_num) (by norm_num)]
    simp_rw [PMF.uniformFintype_apply, card_genomicBase]
    have hu4 : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
    have hden : ∑ a : GenomicBase, (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal *
        genomicMarkovTransition (1 / 2) a (w ⟨1, mem_s2_1⟩) = 1 / 4 := by
      simp_rw [hu4, genomicMarkovTransition_comm (1 / 2) _ (w ⟨1, mem_s2_1⟩), ← Finset.mul_sum,
        sum_genomicMarkovTransition, mul_one]
    rw [hden, hu4]; ring
  let b₀ : GenomicBase := if u ⟨0, mem_ns2_0⟩ = .A then .T else .A
  let w₀ : exampleCase2SensitiveLocs → GenomicBase := s2Equiv.symm (b₀, .A)
  have hne : u ⟨0, mem_ns2_0⟩ ≠ w₀ ⟨1, mem_s2_1⟩ := by
    dsimp [w₀]; rw [s2Equiv_symm_one]; dsimp [b₀]; split_ifs with h <;> [rw [h]; exact h]; decide
  refine ⟨le_antisymm ((minCondBlockProb_le_of_ne_zero P₀ _ _ u
      (case2_all_supported _ (by norm_num) (by norm_num) w₀)).trans_eq
      (by rw [hcond, genomicMarkovTransition_of_ne (1 / 2) hne]; norm_num)) ?_, hcond⟩
  rw [minCondBlockProb_def, Finset.le_inf'_iff]
  intro w _; rw [hcond, genomicMarkovTransition_def]; split_ifs <;> norm_num

/-- Counterexample showing a strict i.i.d. aggregation gap for `localMech2`: using the
4-position Markov prior from `witness_case2_high_mismatch_markov` with `K = 2`, both
`localError10 = 1 / 3` and `localError01 = 1 / 24` are positive, giving strict inequality
`localAggEAE < 2 * P_{e,2}`, while the unadjusted difference expression equals `11 / 12` instead
of the true `7 / 12`. -/
theorem erratum_prop1_localMech2_strict_lt :
    let P₀ := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) (1 / 2)
      (by norm_num) (by norm_num)
    let L := exampleQueryLocs
    let S := exampleCase2SensitiveLocs
    let v := exampleRef
    let W₂ := localMech2 P₀ L S v
    localError10 P₀ L v W₂ = 1 / 3 ∧ 0 < localError10 P₀ L v W₂ ∧
      localError01 P₀ L v W₂ = 1 / 24 ∧ 0 < localError01 P₀ L v W₂ ∧
      localAggEAE (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₂) < 2 * localErrorProb P₀ L v W₂ ∧
      (2 : ℝ) * |1 - blockProb P₀ L v -
          ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
            minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S u| = 11 / 12 ∧
      (2 : ℝ) * |localError10 P₀ L v W₂ - localError01 P₀ L v W₂| = 7 / 12 ∧
      (2 : ℝ) * |1 - blockProb P₀ L v -
          ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
            minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S u| ≠
        (2 : ℝ) * |localError10 P₀ L v W₂ - localError01 P₀ L v W₂| := by
  intro P₀ L S v W₂
  obtain ⟨_, hE_gt, _, _, _, hPe2, _, _, _⟩ := witness_case2_high_mismatch_markov
  have hnot_E : ¬ (overlapMismatchProb P₀ L S v ≤ 1 / 2) := not_le.mpr hE_gt
  have hblk_L : blockProb P₀ L v = 1 / 24 := by
    rw [blockProb_markov4_pair01]
    simp only [v, exampleRef_zero, exampleRef_one, PMF.uniformFintype_apply, card_genomicBase]
    rw [genomicMarkovTransition_of_ne (1 / 2) (by decide)]; norm_num
  have h01 : localError01 P₀ L v W₂ = 1 / 24 := by
    rw [localError01_def, ← hblk_L, blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hq : localQueryAns L v x = true
    · have hL : L.restrict x = v := (localQueryAns_eq_true_iff L v x).mp hq
      have hx01 : x 0 = .A ∧ x 1 = .T := (localQueryAns_exampleRef_eq_true_iff x).mp hq
      have hfalse : (W₂ x false).toReal = 1 := by
        rw [show W₂ x false = localMech2 P₀ L S v x false from rfl, toReal_localMech2_false,
          localMech2Prob_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot_E, sub_sub_cancel,
          dependenceRatio_def, (case2_markov_half_minCond _).1, (case2_markov_half_minCond _).2]
        have hu0 : (nonSensitiveQueryLocs L S).restrict x ⟨0, mem_ns2_0⟩ = .A := hx01.1
        have hs1 : S.restrict x ⟨1, mem_s2_1⟩ = .T := hx01.2
        rw [hu0, hs1, genomicMarkovTransition_of_ne (1 / 2) (by decide)]; norm_num
      simp [hL.symm, hfalse]
    · have hL : L.restrict x ≠ v := fun h ↦ hq ((localQueryAns_eq_true_iff L v x).mpr h)
      simp [hq, hL]
  have h10 : localError10 P₀ L v W₂ = 1 / 3 := by
    linarith [localError10_add_localError01 P₀ L v W₂, hPe2, h01]
  have heae_lt : localAggEAE (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₂) <
      2 * localErrorProb P₀ L v W₂ := by
    refine lt_of_le_of_ne (by simpa [Finset.sum_const, nsmul_eq_mul] using
        localAggEAE_le_sum_localErrorProb (fun _ : Fin 2 ↦ P₀) L v (fun _ ↦ W₂)) fun heq ↦ ?_
    rcases (localAggEAE_iid_eq_mul_localErrorProb_iff (K := 2) le_rfl P₀ L v W₂).mp
        (by simpa using heq) with h | h <;> linarith
  have hsum_erase : ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
      minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S u = 1 / 2 := by
    rw [Finset.sum_congr rfl (fun u _ ↦ (case2_markov_half_minCond u).1), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_congr ns2Equiv, card_genomicBase, nsmul_eq_mul]; norm_num
  have hAppD : (2 : ℝ) * |1 - blockProb P₀ L v -
      ∑ u ∈ Finset.univ.erase (restrictRefNonSensitive L S v),
        minCondBlockProb P₀ (nonSensitiveQueryLocs L S) S u| = 11 / 12 := by
    rw [hblk_L, hsum_erase]; norm_num
  have hTrue : (2 : ℝ) * |localError10 P₀ L v W₂ - localError01 P₀ L v W₂| = 7 / 12 := by
    rw [h10, h01]; norm_num
  exact ⟨h10, by rw [h10]; norm_num, h01, by rw [h01]; norm_num, heae_lt, hAppD, hTrue,
    by rw [hAppD, hTrue]; norm_num⟩

/-! ### Erratum 5: Corollary 2 Zero-EAE Threshold and Closed-Form Formula -/

/-- Unadjusted closed-form expression
$2(\sum_a a P_A(a) F_A(a) - K p^2)$ for the centralized expected absolute error under uniform
i.i.d. sequences with parameter $p = |\mathcal{X}|^{-|\mathcal{L}|}$. -/
def paperCorollary2Formula (K : ℕ) (p : ℝ) (P_A : Fin (K + 1) → ℝ) : ℝ :=
  2 * ((∑ a : Fin (K + 1), (a : ℝ) * P_A a * ∑ y : Fin (K + 1) with y ≤ a, P_A y) -
    (K : ℝ) * p ^ 2)

/-- Definitional unfolding of `paperCorollary2Formula`. -/
lemma paperCorollary2Formula_def (K : ℕ) (p : ℝ) (P_A : Fin (K + 1) → ℝ) :
    paperCorollary2Formula K p P_A =
      2 * ((∑ a : Fin (K + 1), (a : ℝ) * P_A a * ∑ y : Fin (K + 1) with y ≤ a, P_A y) -
        (K : ℝ) * p ^ 2) := by rfl

private lemma toReal_aggAnsPMF_uniform_eval {𝒳 : Type*} [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    {K N : ℕ} (L : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    (aggAnsPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v a).toReal =
      (K.choose a.1 : ℝ) * (((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹) ^ a.1 *
        (1 - ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹) ^ (K - a.1) := by
  rw [toReal_aggAnsPMF_uniform_eq_binomial]
  exact ProbabilityTheory.binomial_real_singleton K a.1 _

/-- Counterexample showing positive centralized expected absolute error at $\mathcal{E} = 1 / 2$
over a binary alphabet (`Bool`, `K = 1, N = 1`, `L = S = Finset.univ`, `v = fun _ ↦ true`,
uniform prior): $\mathcal{E} = 1 / 2 \le 1 / 2$ while `centralEAE = 1 / 2 ≠ 0`. -/
theorem erratum_corollary2_binary_half_nonzero :
    let L : Finset (Fin 1) := Finset.univ
    let S : Finset (Fin 1) := Finset.univ
    let v : L → Bool := fun _ ↦ true
    let P : Fin 1 → PMF (Fin 1 → Bool) :=
      fun _ ↦ prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype Bool)
    overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype Bool)) L S v = 1 / 2 ∧
      overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype Bool)) L S v ≤ 1 / 2 ∧
      centralEAE P L v (centralMech P L S v) = 1 / 2 ∧
      centralEAE P L v (centralMech P L S v) ≠ 0 := by
  intro L S v P
  have hLS : ¬ Disjoint L S := Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  have hE : overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype Bool)) L S v =
      1 / 2 := by
    rw [overlapMismatchProb_uniform_eq, show overlapLocs L S = Finset.univ by ext i; simp [L, S],
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool]; norm_num
  have hns : (nonSensitiveQueryLocs L S).card = 0 := by
    rw [show nonSensitiveQueryLocs L S = ∅ by ext i; simp [L, S], Finset.card_empty]
  have hbin : ∀ a : Fin 2, (aggAnsPMF P L v a).toReal = 1 / 2 := fun a ↦ by
    rw [toReal_aggAnsPMF_uniform_eval, show L.card = 1 by simp [L], Fintype.card_bool]
    fin_cases a <;> norm_num
  have hEAE : centralEAE P L v (centralMech P L S v) = 1 / 2 := by
    rw [centralEAE_centralMech_uniform_eq hLS (by decide : 2 ≤ Fintype.card Bool) v, hns]
    simp_rw [show ∀ a, (aggAnsPMF (fun _ : Fin 1 ↦ prodPMF (fun _ : Fin 1 ↦
      PMF.uniformFintype Bool)) L v a).toReal = 1 / 2 from hbin, Finset.sum_filter]
    simp [Fin.sum_univ_succ]; norm_num
  exact ⟨hE, by rw [hE], hEAE, by rw [hEAE]; norm_num⟩

/-- Counterexample to `paperCorollary2Formula` for `K = 2, N = 1` on `Fin 3` (`L = S =
Finset.univ`, `v = fun _ ↦ 0`): $\mathcal{E} = 2 / 3 > 1 / 2$, `centralEAE = 56 / 81`, whereas
`paperCorollary2Formula` evaluates to `64 / 81`. -/
theorem erratum_corollary2_formula_k2_mismatch :
    let L : Finset (Fin 1) := Finset.univ
    let S : Finset (Fin 1) := Finset.univ
    let v : L → Fin 3 := fun _ ↦ 0
    let P : Fin 2 → PMF (Fin 1 → Fin 3) :=
      fun _ ↦ prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype (Fin 3))
    1 / 2 < overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype (Fin 3))) L S v ∧
      overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype (Fin 3))) L S v = 2 / 3 ∧
      centralEAE P L v (centralMech P L S v) = 56 / 81 ∧
      paperCorollary2Formula 2 (1 / 3) (fun a ↦ (aggAnsPMF P L v a).toReal) = 64 / 81 ∧
      centralEAE P L v (centralMech P L S v) ≠
        paperCorollary2Formula 2 (1 / 3) (fun a ↦ (aggAnsPMF P L v a).toReal) := by
  intro L S v P
  have hLS : ¬ Disjoint L S := Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  have hE : overlapMismatchProb (prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype (Fin 3))) L S v =
      2 / 3 := by
    rw [overlapMismatchProb_uniform_eq, show overlapLocs L S = Finset.univ by ext i; simp [L, S],
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hns : (nonSensitiveQueryLocs L S).card = 0 := by
    rw [show nonSensitiveQueryLocs L S = ∅ by ext i; simp [L, S], Finset.card_empty]
  have hbin : ∀ a : Fin 3, (aggAnsPMF P L v a).toReal =
      match a with | 0 => 4 / 9 | 1 => 4 / 9 | 2 => 1 / 9 := fun a ↦ by
    rw [toReal_aggAnsPMF_uniform_eval, show L.card = 1 by simp [L], Fintype.card_fin]
    fin_cases a <;> norm_num
  have hEAE : centralEAE P L v (centralMech P L S v) = 56 / 81 := by
    rw [centralEAE_centralMech_uniform_eq hLS (by decide : 2 ≤ Fintype.card (Fin 3)) v, hns]
    simp_rw [show ∀ a, (aggAnsPMF (fun _ : Fin 2 ↦ prodPMF (fun _ : Fin 1 ↦
      PMF.uniformFintype (Fin 3))) L v a).toReal =
      (match a with | 0 => 4 / 9 | 1 => 4 / 9 | 2 => 1 / 9) from hbin, Finset.sum_filter]
    simp [Fin.sum_univ_succ]; norm_num
  have hPap : paperCorollary2Formula 2 (1 / 3) (fun a ↦ (aggAnsPMF P L v a).toReal) = 64 / 81 := by
    rw [paperCorollary2Formula_def]
    simp_rw [show ∀ a, (aggAnsPMF P L v a).toReal =
      (match a with | 0 => 4 / 9 | 1 => 4 / 9 | 2 => 1 / 9) from hbin, Finset.sum_filter]
    simp [Fin.sum_univ_succ]; norm_num
  exact ⟨by rw [hE]; norm_num, hE, hEAE, hPap, by rw [hEAE, hPap]; norm_num⟩

/-- Counterexample to `paperCorollary2Formula` when $\mathcal{L} \setminus \mathcal{S} \ne
\emptyset$ (`GenomicBase`, `K = 1, N = 2`, `L = Finset.univ`, `S = {1}`, `v = fun _ ↦ .A`):
$\mathcal{E} = 3 / 4 > 1 / 2$, `centralEAE = 9 / 128`, whereas `paperCorollary2Formula` evaluates
to `15 / 128`. -/
theorem erratum_corollary2_formula_k1_nonempty_sdiff :
    let L : Finset (Fin 2) := Finset.univ
    let S : Finset (Fin 2) := {1}
    let v : L → GenomicBase := fun _ ↦ .A
    let P : Fin 1 → PMF (Fin 2 → GenomicBase) :=
      fun _ ↦ prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype GenomicBase)
    1 / 2 <
        overlapMismatchProb (prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype GenomicBase)) L S v ∧
      overlapMismatchProb (prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype GenomicBase)) L S v =
        3 / 4 ∧
      centralEAE P L v (centralMech P L S v) = 9 / 128 ∧
      paperCorollary2Formula 1 (1 / 16) (fun a ↦ (aggAnsPMF P L v a).toReal) = 15 / 128 ∧
      centralEAE P L v (centralMech P L S v) ≠
        paperCorollary2Formula 1 (1 / 16) (fun a ↦ (aggAnsPMF P L v a).toReal) := by
  intro L S v P
  have hLS : ¬ Disjoint L S :=
    Finset.not_disjoint_iff.mpr ⟨1, Finset.mem_univ _, Finset.mem_singleton_self 1⟩
  have hov : (overlapLocs L S).card = 1 := by
    rw [show overlapLocs L S = {1} by ext i; simp [L, S], Finset.card_singleton]
  have hns : (nonSensitiveQueryLocs L S).card = 1 := by
    rw [show nonSensitiveQueryLocs L S = {0} by ext i; fin_cases i <;> simp [L, S],
      Finset.card_singleton]
  have hLcard : L.card = 2 := by simp [L]
  have hE : overlapMismatchProb (prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype GenomicBase))
      L S v = 3 / 4 := by
    rw [overlapMismatchProb_uniform_eq, hov, card_genomicBase]; norm_num
  have hbin : ∀ a : Fin 2, (aggAnsPMF P L v a).toReal =
      if a = 0 then 15 / 16 else 1 / 16 := fun a ↦ by
    rw [toReal_aggAnsPMF_uniform_eval, hLcard, card_genomicBase]; fin_cases a <;> norm_num
  have hEAE : centralEAE P L v (centralMech P L S v) = 9 / 128 := by
    rw [centralEAE_centralMech_uniform_eq hLS (by decide : 2 ≤ Fintype.card GenomicBase) v,
      hns, hLcard, card_genomicBase]
    simp_rw [show ∀ a, (aggAnsPMF (fun _ : Fin 1 ↦ prodPMF (fun _ : Fin 2 ↦
      PMF.uniformFintype GenomicBase)) L v a).toReal =
      if a = 0 then 15 / 16 else 1 / 16 from hbin, Finset.sum_filter]
    simp [Fin.sum_univ_succ]; norm_num
  have hPap : paperCorollary2Formula 1 (1 / 16) (fun a ↦ (aggAnsPMF P L v a).toReal) =
      15 / 128 := by
    rw [paperCorollary2Formula_def]
    simp_rw [show ∀ a, (aggAnsPMF P L v a).toReal = if a = 0 then 15 / 16 else 1 / 16 from hbin,
      Finset.sum_filter]
    simp [Fin.sum_univ_succ]; norm_num
  exact ⟨by rw [hE]; norm_num, hE, hEAE, hPap, by rw [hEAE, hPap]; norm_num⟩

/-! ### Erratum 6: Appendix B ($I(A; Y) \ne I(A; Y \mid \mathbf{X}_{\mathcal{S}})$) and
Appendix E ($P_Y(y)$ Marginal) -/

/-- Counterexample showing $I(A; Y) \ne I(A; Y \mid \mathbf{X}_{\mathcal{S}})$ under local
perfect privacy: with `𝒳 = Bool`, `N = 2`, `L = {0}`, `S = {1}`, `v = fun _ ↦ true`, uniform
prior `P`, and one-time-pad channel `W x = PMF.pure (x 0 == x 1)`, `W` is locally perfectly
private and $I(A; Y) = 0$, whereas $I(A; Y \mid \mathbf{X}_{\mathcal{S}}) = \log 2 \ne 0$. -/
theorem erratum_appendixB_cmi_ne_mi :
    let P : PMF (Fin 2 → Bool) := prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype Bool)
    let L : Finset (Fin 2) := {0}
    let S : Finset (Fin 2) := {1}
    let v : L → Bool := fun _ ↦ true
    let W : DiscreteChannel (Fin 2 → Bool) Bool := fun x ↦ PMF.pure (x 0 == x 1)
    IsLocallyPerfectlyPrivate P S W ∧
      (mutualInfoRV (fun p ↦ localQueryAns L v p.1) Prod.snd
        (channelJointPMF P W).toMeasure).toReal = 0 ∧
      condMutualInfoRVReal (fun p ↦ localQueryAns L v p.1) Prod.snd (fun p ↦ S.restrict p.1)
        (channelJointPMF P W).toMeasure = Real.log 2 ∧
      condMutualInfoRVReal (fun p ↦ localQueryAns L v p.1) Prod.snd (fun p ↦ S.restrict p.1)
        (channelJointPMF P W).toMeasure ≠ 0 := by
  intro P L S v W
  let J := channelJointPMF P W
  let rvA : (Fin 2 → Bool) × Bool → Bool := fun p ↦ localQueryAns L v p.1
  let rvXS : (Fin 2 → Bool) × Bool → (S → Bool) := fun p ↦ S.restrict p.1
  have h1mem : (1 : Fin 2) ∈ S := Finset.mem_singleton_self 1
  have hJ_eval : ∀ (a b y : Bool),
      (J (fin2PairEquiv.symm (a, b), y)).toReal = if y = (a == b) then 1 / 4 else 0 := by
    intro a b y
    rw [channelJointPMF_apply, ENNReal.toReal_mul, toReal_prodPMF_apply]
    simp only [PMF.uniformFintype_apply, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, W, PMF.pure_apply, fin2PairEquiv_symm_zero, fin2PairEquiv_symm_one]
    split_ifs <;> norm_num
  have hrvA_eval : ∀ x : Fin 2 → Bool, localQueryAns L v x = x 0 := fun x ↦ by
    apply Bool.eq_iff_iff.mpr
    rw [localQueryAns_eq_true_iff, restrict_fin2_singleton_iff (by decide : (0 : Fin 2) ∈ L)
      (fun _ h ↦ Finset.mem_singleton.mp h)]
  have h1S : ∀ (x : Fin 2 → Bool) (b : Bool), (S.restrict x = fun _ ↦ b) ↔ x 1 = b := fun x b ↦
    restrict_fin2_singleton_iff h1mem (fun _ h ↦ Finset.mem_singleton.mp h) x b
  have hout_eval : ∀ y : Bool, (channelOutputPMF P W y).toReal = 1 / 2 := fun y ↦ by
    rw [toReal_channelOutputPMF_apply, sum_fin2]
    simp_rw [show ∀ a b, (P (fin2PairEquiv.symm (a, b))).toReal *
        (W (fin2PairEquiv.symm (a, b)) y).toReal = (J (fin2PairEquiv.symm (a, b), y)).toReal from
      fun a b ↦ by rw [← ENNReal.toReal_mul, ← channelJointPMF_apply], hJ_eval]
    cases y <;> simp <;> norm_num
  have hS_eval : ∀ b : Bool, blockProb P S (fun _ ↦ b) = 1 / 2 := fun b ↦ by
    rw [blockProb_uniformProd, Finset.card_singleton, Fintype.card_bool]; norm_num
  have hpriv : IsLocallyPerfectlyPrivate P S W := by
    rw [isLocallyPerfectlyPrivate_def]
    intro y xS
    obtain ⟨b, rfl⟩ := singletonBlock_surj h1mem (fun _ h ↦ Finset.mem_singleton.mp h) xS
    have hj : (J.map (fun p ↦ (p.2, S.restrict p.1)) (y, fun _ ↦ b)).toReal = 1 / 4 := by
      rw [toReal_pmf_map_eq_sum_ite, Fintype.sum_prod_type]
      simp_rw [sum_fin2, Prod.mk.injEq, h1S, fin2PairEquiv_symm_one, hJ_eval]
      cases y <;> cases b <;> simp
    rw [hj, hout_eval, hS_eval]; norm_num
  have hsum_pair : ∀ f : (Fin 2 → Bool) × Bool → ℝ, ∑ p : (Fin 2 → Bool) × Bool, f p =
      ∑ a : Bool, ∑ b : Bool, ∑ y : Bool, f (fin2PairEquiv.symm (a, b), y) := fun f ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [sum_fin2]
  have hA_eval : ∀ a : Bool, (J.toMeasure.map rvA).real {a} = 1 / 2 := fun a ↦ by
    rw [pmf_map_real_singleton J Measurable.of_discrete, hsum_pair]
    simp_rw [rvA, hrvA_eval, fin2PairEquiv_symm_zero, hJ_eval]; cases a <;> simp <;> norm_num
  have hY_eval : ∀ y : Bool, (J.toMeasure.map Prod.snd).real {y} = 1 / 2 := fun y ↦ by
    rw [Measure.real, PMF.toMeasure_map _ J measurable_snd, map_snd_channelJointPMF,
      ← Measure.real, measureReal_toMeasure_singleton]; exact hout_eval y
  have hS_map_eval : ∀ b : Bool, (J.toMeasure.map rvXS).real {fun _ ↦ b} = 1 / 2 := fun b ↦ by
    have hmap : J.toMeasure.map rvXS = (marginalPMF P S).toMeasure := by
      rw [show rvXS = S.restrict ∘ Prod.fst from rfl,
        ← Measure.map_map Measurable.of_discrete measurable_fst,
        PMF.toMeasure_map _ J measurable_fst, map_fst_channelJointPMF,
        PMF.toMeasure_map _ P Measurable.of_discrete, marginalPMF_def]
    rw [hmap, measureReal_toMeasure_singleton, ← blockProb_def]; exact hS_eval b
  have hind_AY : rvA ⟂ᵢ[J.toMeasure] Prod.snd := by
    refine indepFun_of_pmf_real_singleton J Measurable.of_discrete measurable_snd fun a y ↦ ?_
    rw [pmf_map_real_singleton J Measurable.of_discrete, hsum_pair, hA_eval a, hY_eval y]
    simp_rw [Prod.mk.injEq, rvA, hrvA_eval, fin2PairEquiv_symm_zero, hJ_eval]
    cases a <;> cases y <;> simp <;> norm_num
  have hind_AXS : rvA ⟂ᵢ[J.toMeasure] rvXS := by
    refine indepFun_of_pmf_real_singleton J Measurable.of_discrete Measurable.of_discrete
      fun a xS ↦ ?_
    obtain ⟨b, rfl⟩ := singletonBlock_surj h1mem (fun _ h ↦ Finset.mem_singleton.mp h) xS
    rw [pmf_map_real_singleton J Measurable.of_discrete, hsum_pair, hA_eval a, hS_map_eval b]
    simp_rw [Prod.mk.injEq, rvA, rvXS, hrvA_eval, h1S, fin2PairEquiv_symm_zero,
      fin2PairEquiv_symm_one, hJ_eval]
    cases a <;> cases b <;> simp <;> norm_num
  have hce0 : condEntropyRVReal rvA (fun p ↦ (p.2, rvXS p)) J.toMeasure = 0 := by
    rw [condEntropyRVReal_eq_zero_iff_measureReal Measurable.of_discrete.aemeasurable
      (measurable_snd.prodMk Measurable.of_discrete).aemeasurable]
    rintro ⟨y, xS⟩ _
    refine ⟨y == xS ⟨1, h1mem⟩, ?_⟩
    rw [Measure.real, Measure.real, J.toMeasure_apply MeasurableSet.of_discrete,
      J.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype, tsum_fintype]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.2 = y ∧ S.restrict p.1 = xS
    · have hmem : p ∈ (fun p ↦ (p.2, rvXS p)) ⁻¹' {(y, xS)} := by simp [rvXS, hp]
      by_cases hm : p.2 = (p.1 0 == p.1 1)
      · have hA : rvA p = (y == xS ⟨1, h1mem⟩) := by
          dsimp [rvA]; rw [hrvA_eval, ← hp.1, hm, ← congrFun hp.2 ⟨1, h1mem⟩]
          simp only [Finset.restrict_def]; cases p.1 0 <;> cases p.1 1 <;> rfl
        simp [hmem, hA]
      · have hJ0 : J p = 0 := by rw [channelJointPMF_apply]; simp [W, PMF.pure_apply, hm]
        simp [Set.indicator, hJ0]
    · have hnot : p ∉ (fun p ↦ (p.2, rvXS p)) ⁻¹' {(y, xS)} := by simp [rvXS, hp]
      simp [hnot]
  have hshannon : shannonEntropyRVReal rvA J.toMeasure = Real.log 2 := by
    rw [shannonEntropyRVReal_bool_eq_binEntropy J.toMeasure Measurable.of_discrete.aemeasurable]
    have hprob : J.toMeasure.real {p | rvA p = true} = 1 / 2 := by
      rw [show {p : (Fin 2 → Bool) × Bool | rvA p = true} = rvA ⁻¹' {true} from rfl,
        Measure.real, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
        ← Measure.real, hA_eval true]
    rw [hprob, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  have hcmi : condMutualInfoRVReal rvA Prod.snd rvXS J.toMeasure = Real.log 2 := by
    rw [condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
        measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable,
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable).mpr hind_AXS,
      hce0, sub_zero, hshannon]
  refine ⟨hpriv, ?_, hcmi, by rw [hcmi]; exact (Real.log_pos (by norm_num)).ne'⟩
  rw [(mutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    measurable_snd.aemeasurable).mpr hind_AY, ENNReal.toReal_zero]

/-- Counterexample refuting the unadjusted marginal formula
$1 + P_A(0) - P_A(0) \sum_a \min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$ for `centralMech`:
on `GenomicBase` with `K = 1, N = 1`, `L = S = Finset.univ`, `v = fun _ ↦ .A`, and uniform prior
`P`, the true output marginal at `y = 0` is `3 / 4 ≠ 7 / 4`. -/
theorem erratum_appendixE_marginal_mismatch :
    let L : Finset (Fin 1) := Finset.univ
    let S : Finset (Fin 1) := Finset.univ
    let v : L → GenomicBase := fun _ ↦ .A
    let P : Fin 1 → PMF (Fin 1 → GenomicBase) :=
      fun _ ↦ prodPMF (fun _ : Fin 1 ↦ PMF.uniformFintype GenomicBase)
    (channelOutputPMF (datasetPMF P) (centralMech P L S v) 0).toReal = 3 / 4 ∧
      1 + (aggAnsPMF P L v 0).toReal -
          (aggAnsPMF P L v 0).toReal * ∑ a : Fin 2, centralMinCondProb P L S v a = 7 / 4 ∧
      (channelOutputPMF (datasetPMF P) (centralMech P L S v) 0).toReal ≠
        1 + (aggAnsPMF P L v 0).toReal -
          (aggAnsPMF P L v 0).toReal * ∑ a : Fin 2, centralMinCondProb P L S v a := by
  intro L S v P
  have hLS : ¬ Disjoint L S := Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  have hns : (nonSensitiveQueryLocs L S).card = 0 := by
    rw [show nonSensitiveQueryLocs L S = ∅ by ext i; simp [L, S], Finset.card_empty]
  have hmin0 : ∀ a : Fin 2, centralMinCondProb P L S v a = 0 := fun a ↦ by
    rw [centralMinCondProb_uniform_eq hLS (by decide : 2 ≤ Fintype.card GenomicBase) v a, hns]
    simp
  have hout : channelOutputPMF (datasetPMF P) (centralMech P L S v) = aggAnsPMF P L v := by
    rw [channelOutputPMF_def, show centralMech P L S v = fun _ ↦ aggAnsPMF P L v from
        funext fun X ↦ centralMech_eq_aggAnsPMF_of_centralDependenceRatio_eq_zero P L S v X
          (by rw [centralDependenceRatio_def, hmin0, zero_div]),
      PMF.bind_const]
  have hp0 : (aggAnsPMF P L v 0).toReal = 3 / 4 := by
    rw [toReal_aggAnsPMF_uniform_eval, show L.card = 1 by simp [L], card_genomicBase]; norm_num
  have htrue : (channelOutputPMF (datasetPMF P) (centralMech P L S v) 0).toReal = 3 / 4 := by
    rw [hout, hp0]
  have hAppE : 1 + (aggAnsPMF P L v 0).toReal -
      (aggAnsPMF P L v 0).toReal * ∑ a : Fin 2, centralMinCondProb P L S v a = 7 / 4 := by
    simp_rw [hmin0, Finset.sum_const_zero, mul_zero, sub_zero, hp0]; norm_num
  exact ⟨htrue, hAppE, by rw [htrue, hAppE]; norm_num⟩

/-! ### Joint Non-Vacuity Witness for Centralized Illustrative Example -/

private lemma markov1_blockProb_0 (xS : ({0} : Finset (Fin 2)) → GenomicBase) :
    blockProb (genomicMarkovPrior 1 (PMF.uniformFintype GenomicBase) (1 / 2)
        (by norm_num) (by norm_num)) ({0} : Finset (Fin 2)) xS = 1 / 4 := by
  classical
  let c := xS ⟨0, by decide⟩
  have hxS : xS = fun _ ↦ c := funext fun ⟨i, hi⟩ ↦ by cases Finset.mem_singleton.mp hi; rfl
  rw [hxS, blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite, sum_fin2]
  simp_rw [restrict_fin2_singleton_iff (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    (fun _ h ↦ Finset.mem_singleton.mp h), fin2PairEquiv_symm_zero]
  rw [Finset.sum_eq_single c (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, toReal_genomicMarkovPrior_apply, Fin.prod_univ_one, Fin.castSucc_zero,
    Fin.succ_zero_eq_one', fin2PairEquiv_symm_zero, fin2PairEquiv_symm_one,
    PMF.uniformFintype_apply, card_genomicBase]
  have hu : (((4 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / 4 := by norm_num
  simp_rw [hu, ← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]

private lemma markov1_condBlockProb_1_0 (b : GenomicBase)
    (xS : ({0} : Finset (Fin 2)) → GenomicBase) :
    condBlockProb
        (genomicMarkovPrior 1 (PMF.uniformFintype GenomicBase) (1 / 2) (by norm_num) (by norm_num))
        ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) (fun _ ↦ b) xS =
      genomicMarkovTransition (1 / 2) (xS ⟨0, by decide⟩) b := by
  let c := xS ⟨0, by decide⟩
  have hxS : xS = fun _ ↦ c := funext fun ⟨i, hi⟩ ↦ by cases Finset.mem_singleton.mp hi; rfl
  have hj : (jointMarginalPMF
      (genomicMarkovPrior 1 (PMF.uniformFintype GenomicBase) (1 / 2) (by norm_num) (by norm_num))
      ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2)) (fun _ ↦ b, xS)).toReal =
      (1 / 4 : ℝ) * genomicMarkovTransition (1 / 2) c b := by
    rw [hxS, jointMarginal_fin2 _ (by decide : (1 : Fin 2) ≠ 0)
      (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2))) (fun _ h ↦ Finset.mem_singleton.mp h)
      (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))) (fun _ h ↦ Finset.mem_singleton.mp h),
      toReal_genomicMarkovPrior_apply, Fin.prod_univ_one]
    simp [PMF.uniformFintype_apply, card_genomicBase]
  rw [condBlockProb_def, hj, markov1_blockProb_0]; ring

/-- Joint non-vacuity witness for the centralized illustrative example (`K = 3, N = 2`,
`L = {1}`, `S = {0}`, `v = fun _ ↦ .T`) under the symmetric first-order Markov prior with
$\phi = 1 / 2$ and uniform $p_0$: `centralMech` achieves both centralized and per-user perfect
privacy, `0 < R_c = 1 / 27 < 1` at `X₀ _ _ = .T`, and `0 < centralEAE`. -/
theorem witness_central_illustrative_markov :
    let P₀ := genomicMarkovPrior 1 (PMF.uniformFintype GenomicBase) (1 / 2)
      (by norm_num) (by norm_num)
    let P : Fin 3 → PMF (Fin 2 → GenomicBase) := fun _ ↦ P₀
    let L : Finset (Fin 2) := {1}
    let S : Finset (Fin 2) := {0}
    let v : L → GenomicBase := fun _ ↦ GenomicBase.T
    let X₀ : Fin 3 → (Fin 2 → GenomicBase) := fun _ _ ↦ GenomicBase.T
    IsCentrallyPerfectlyPrivate P S (centralMech P L S v) ∧
      IsCentrallyPerUserPrivate P S (centralMech P L S v) ∧
      centralDependenceRatio P L S v (aggQueryAns L v X₀) (sensitiveMatrix S X₀) = 1 / 27 ∧
      0 < centralDependenceRatio P L S v (aggQueryAns L v X₀) (sensitiveMatrix S X₀) ∧
      centralDependenceRatio P L S v (aggQueryAns L v X₀) (sensitiveMatrix S X₀) < 1 ∧
      0 < centralEAE P L v (centralMech P L S v) := by
  intro P₀ P L S v X₀
  have hcond3 : ∀ xS : Fin 3 → (S → GenomicBase), centralCondProb P L S v 3 xS =
      ∏ k : Fin 3, genomicMarkovTransition (1 / 2) (xS k ⟨0, by decide⟩) .T := fun xS ↦ by
    rw [centralExample_centralCondProb_eq_sum P 3 xS]
    have huniq : ∀ x2 : Fin 3 → GenomicBase,
        ((∑ k : Fin 3, if x2 k = GenomicBase.T then (1 : ℕ) else 0) = (3 : Fin 4).1) ↔
          x2 = fun _ ↦ GenomicBase.T := fun x2 ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
      have ht : x2 0 = .T ∧ x2 1 = .T ∧ x2 2 = .T := by
        rw [Fin.sum_univ_three] at h
        by_cases h0 : x2 0 = .T <;> by_cases h1 : x2 1 = .T <;> by_cases h2 : x2 2 = .T <;>
          simp_all
      funext k; fin_cases k <;> simp [ht]
    rw [Finset.sum_filter, Finset.sum_eq_single (fun _ ↦ GenomicBase.T)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((huniq _).mpr rfl) h]
      exact Finset.prod_congr rfl fun k _ ↦ markov1_condBlockProb_1_0 .T (xS k)
    · intro x2 _ hx2; rw [ite_eq_right_iff.mpr fun h ↦ absurd ((huniq x2).mp h) hx2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_pos : ∀ xS : Fin 3 → (S → GenomicBase), 0 < (sensitiveMatrixPMF P S xS).toReal := by
    intro xS
    rw [toReal_sensitiveMatrixPMF_apply]
    have h1 : (∑ X : Fin 3 → (Fin 2 → GenomicBase),
        if sensitiveMatrix S X = xS then (datasetPMF P X).toReal else 0) =
        ∑ X : Fin 3 → (Fin 2 → GenomicBase),
          ∏ k : Fin 3, if S.restrict (X k) = xS k then (P₀ (X k)).toReal else 0 := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hX : sensitiveMatrix S X = xS
      · have hX' := hX; rw [sensitiveMatrix_def] at hX'
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hX hn, toReal_datasetPMF_apply]
        exact Finset.prod_congr rfl fun k _ ↦ by simp [P, congrFun hX' k]
      · obtain ⟨k0, hk0⟩ := not_forall.mp fun hk ↦
          hX (by rw [sensitiveMatrix_def]; exact funext hk)
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hX]
        exact (Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])).symm
    rw [h1, ← Fintype.prod_sum (fun (k : Fin 3) (x : Fin 2 → GenomicBase) ↦
      if S.restrict x = xS k then (P₀ x).toReal else 0)]
    refine Finset.prod_pos fun k _ ↦ ?_
    have hblk := markov1_blockProb_0 (xS k)
    rw [blockProb_def, marginalPMF_def, toReal_pmf_map_eq_sum_ite] at hblk; rw [hblk]; norm_num
  have hS_supp : ∀ xS : Fin 3 → (S → GenomicBase), sensitiveMatrixPMF P S xS ≠ 0 :=
    fun xS h0 ↦ by have hp := hS_pos xS; simp [h0] at hp
  have hmin3 : centralMinCondProb P L S v 3 = 1 / 216 := by
    let w₀ : Fin 3 → (S → GenomicBase) := fun _ _ ↦ .A
    have hw₀ : centralCondProb P L S v 3 w₀ = 1 / 216 := by
      rw [hcond3, Fin.prod_univ_three, show genomicMarkovTransition (1 / 2) .A .T = 1 / 6 by
        rw [genomicMarkovTransition_of_ne (1 / 2) (by decide)]; norm_num]; norm_num
    refine le_antisymm ((centralMinCondProb_le_of_ne_zero P L S v 3 (hS_supp w₀)).trans_eq hw₀) ?_
    rw [centralMinCondProb_def, Finset.le_inf'_iff]
    intro xS _; rw [hcond3]
    calc (1 / 216 : ℝ) = ∏ _k : Fin 3, (1 / 6 : ℝ) := by norm_num
      _ ≤ ∏ k : Fin 3, genomicMarkovTransition (1 / 2) (xS k ⟨0, by decide⟩) .T :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k _ ↦ by
            rw [genomicMarkovTransition_def]; split_ifs <;> norm_num
  have haggX₀ : aggQueryAns L v X₀ = 3 := by
    apply Fin.ext; rw [val_aggQueryAns, Fin.sum_univ_three]
    have hq : ∀ k, localQueryAns L v (X₀ k) = true := fun k ↦
      (localQueryAns_eq_true_iff L v (X₀ k)).mpr
        (funext fun ⟨i, hi⟩ ↦ by cases Finset.mem_singleton.mp hi; rfl)
    simp [localQueryAnsNat_def, hq]
  have hcondX₀ : centralCondProb P L S v 3 (sensitiveMatrix S X₀) = 1 / 8 := by
    rw [hcond3, Fin.prod_univ_three]; simp [sensitiveMatrix_def, X₀]; norm_num
  have hRc :
      centralDependenceRatio P L S v (aggQueryAns L v X₀) (sensitiveMatrix S X₀) = 1 / 27 := by
    rw [centralDependenceRatio_def, haggX₀, hmin3, hcondX₀]; norm_num
  have hp0_pos : 0 < (aggAnsPMF P L v 0).toReal := by
    let X_A : Fin 3 → (Fin 2 → GenomicBase) := fun _ _ ↦ .A
    have haggA : aggQueryAns L v X_A = 0 := by
      apply Fin.ext; rw [val_aggQueryAns, Fin.sum_univ_three]
      have hq : ∀ k, localQueryAns L v (X_A k) = false := fun k ↦
        Bool.eq_false_iff.mpr fun ht ↦ by
          have h1 := congrFun ((localQueryAns_eq_true_iff L v (X_A k)).mp ht) ⟨1, by decide⟩
          simp [X_A, v] at h1
      simp [localQueryAnsNat_def, hq]
    have hX_A_pos : 0 < (datasetPMF P X_A).toReal := by
      rw [toReal_datasetPMF_apply]
      exact Finset.prod_pos fun k _ ↦ by simp [P, P₀, X_A, PMF.uniformFintype_apply]
    rw [toReal_aggAnsPMF_apply]
    exact lt_of_lt_of_le hX_A_pos (by
      simpa [haggA] using Finset.single_le_sum
        (f := fun X ↦ if aggQueryAns L v X = 0 then (datasetPMF P X).toReal else 0)
        (fun X _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        (Finset.mem_univ X_A))
  have hmin_lt3 : centralMinCondProb P L S v 3 < (aggAnsPMF P L v 3).toReal := by
    rw [toReal_aggAnsPMF_eq_sum_centralCondProb,
      show centralMinCondProb P L S v 3 =
        ∑ xS, (sensitiveMatrixPMF P S xS).toReal * centralMinCondProb P L S v 3 by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (sensitiveMatrixPMF P S), one_mul]]
    refine Finset.sum_lt_sum (fun xS _ ↦ mul_le_mul_of_nonneg_left
      (centralMinCondProb_le_of_ne_zero P L S v 3 (hS_supp xS)) ENNReal.toReal_nonneg) ?_
    exact ⟨sensitiveMatrix S X₀, Finset.mem_univ _,
      mul_lt_mul_of_pos_left (by rw [hmin3, hcondX₀]; norm_num) (hS_pos _)⟩
  have hEAE_pos : 0 < centralEAE P L v (centralMech P L S v) := by
    rw [centralEAE_centralMech_eq]
    have hnn : ∀ a : Fin 4, ∀ y ∈ (Finset.univ : Finset (Fin 4)).erase a,
        0 ≤ |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
          ((aggAnsPMF P L v a).toReal - centralMinCondProb P L S v a) := fun a y _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
        (sub_nonneg.mpr (centralMinCondProb_le_toReal_aggAnsPMF P L S v a))
    have hpos30 : 0 < |(((0 : Fin 4) : ℕ) : ℝ) - (((3 : Fin 4) : ℕ) : ℝ)| *
        (aggAnsPMF P L v 0).toReal *
        ((aggAnsPMF P L v 3).toReal - centralMinCondProb P L S v 3) := by
      refine mul_pos (mul_pos ?_ hp0_pos) (sub_pos.mpr hmin_lt3)
      simp only [Fin.val_zero, Nat.cast_zero]; norm_num
    have h1 := Finset.single_le_sum (hnn 3) (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 0⟩)
    exact lt_of_lt_of_le hpos30 (h1.trans (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun y hy ↦ hnn a y hy) (Finset.mem_univ 3)))
  exact ⟨centralMech_isCentrallyPerfectlyPrivate P L S v,
    centralMech_isCentrallyPerUserPrivate P L S v,
    hRc, by rw [hRc]; norm_num, by rw [hRc]; norm_num, hEAE_pos⟩

end Papers.arxiv_2202_01806
end
end
