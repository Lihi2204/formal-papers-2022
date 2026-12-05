module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2208_03701.UniformizedChain
import PaperLib.Probability.MarkovProcess.RateEvolution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Probability.Process.Progressive
/-!
# Uniformized Path Law and Upper / Lower Game Values
This module constructs the explicit Poisson-uniformized path probability measure `generatedProb`
solving the martingale problem of Definition 2.5 (`\label{def:probability}`) for feedback
strategies, defines the payoff process `gamePayoffProcess` and upper/lower values `upperGameValue`
and `lowerGameValue`, and proves the weak minimax inequality `lowerGameValue_le_upperGameValue`
(Sections 2 and 3 of Yurii Averboukh, *Zero-sum continuous-time Markov games with one-side
stopping*, `arXiv:2208.03701`, `th39_markov_stopping_e.tex`).
-/
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology
public section
namespace Papers.arxiv_2208_03701
section UniformizedPathLaw
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
/-! ### 2D. Raw Path Law, Simplex Splitting, and Cylinder Transition Identity -/
private noncomputable def rawPathLaw {S : Type*} [Fintype S]
    (P : ℝ → Matrix S S ℝ) (Λ t₀ T : ℝ) (i₀ : S) : Measure (CadlagPath S T t₀) :=
  Measure.sum fun n : ℕ ↦ jumpCountMeasure P Λ t₀ T i₀ n
private lemma rawPathLaw_univ {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ T : ℝ} (hΛ : 0 ≤ Λ) (ht₀ : t₀ ≤ T) (i₀ : S) :
    rawPathLaw P Λ t₀ T i₀ Set.univ = 1 := by
  dsimp only [rawPathLaw]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [jumpCountMeasure_univ hP hP_meas hΛ ht₀ i₀]
  have hnn (n : ℕ) :
      0 ≤ Real.exp (-(Λ * (T - t₀))) * ((Λ * (T - t₀)) ^ n / (n.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hΛ (sub_nonneg.mpr ht₀)) n)
      (Nat.cast_nonneg _))
  have hsum : Summable (fun n : ℕ ↦
      Real.exp (-(Λ * (T - t₀))) * ((Λ * (T - t₀)) ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (Λ * (T - t₀))).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left,
    show (∑' n : ℕ, (Λ * (T - t₀)) ^ n / (n.factorial : ℝ)) = Real.exp (Λ * (T - t₀)) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
private lemma rawPathLaw_init {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ T : ℝ} (hΛ : 0 ≤ Λ) (ht₀ : t₀ ≤ T) (i₀ : S) :
    rawPathLaw P Λ t₀ T i₀
      {ω : CadlagPath S T t₀ | ω ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩ = i₀} = 1 := by
  let E₀ : Set (CadlagPath S T t₀) := {ω | ω ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩ = i₀}
  have hE₀ : MeasurableSet E₀ := measurable_evalPath_top ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩
    (show MeasurableSet[⊤] ({i₀} : Set S) from trivial)
  have hstep (n : ℕ) :
      jumpCountMeasure P Λ t₀ T i₀ n E₀ = jumpCountMeasure P Λ t₀ T i₀ n Set.univ := by
    rw [jumpCountMeasure_apply P i₀ n hE₀, jumpCountMeasure_apply P i₀ n MeasurableSet.univ]
    simp only [Set.preimage_univ, Set.inter_univ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E₀ =
        jumpSimplex t₀ T n by
      ext τ; simp only [mem_inter_iff, mem_preimage, E₀, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hτ
      rw [piecewiseConstPath_apply, jumpCount_eq_zero_of_lt (fun m ↦ (hτ.1 m).1), Fin.cons_zero]]
  have heq : rawPathLaw P Λ t₀ T i₀ E₀ = rawPathLaw P Λ t₀ T i₀ Set.univ := by
    dsimp only [rawPathLaw]; rw [Measure.sum_apply _ hE₀, Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr hstep
  exact heq.trans (rawPathLaw_univ hP hP_meas hΛ ht₀ i₀)
private noncomputable def appendPiEquiv (k l : ℕ) :
    (Fin k → ℝ) × (Fin l → ℝ) ≃ᵐ (Fin (k + l) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + l) ↦ ℝ) finSumFinEquiv)
private lemma volume_preserving_appendPiEquiv (k l : ℕ) :
    MeasurePreserving (appendPiEquiv k l) volume volume :=
  (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l ↦ ℝ)).symm.trans
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (k + l) ↦ ℝ) finSumFinEquiv)
private lemma appendPiEquiv_inl (k l : ℕ) (τ₁ : Fin k → ℝ) (τ₂ : Fin l → ℝ) (p : Fin k) :
    appendPiEquiv k l (τ₁, τ₂) (finSumFinEquiv (Sum.inl p)) = τ₁ p := by
  change Equiv.piCongrLeft (fun _ : Fin (k + l) ↦ ℝ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l ↦ ℝ)).symm (τ₁, τ₂))
      (finSumFinEquiv (Sum.inl p)) = τ₁ p
  rw [Equiv.piCongrLeft_apply_apply]; rfl
private lemma appendPiEquiv_inr (k l : ℕ) (τ₁ : Fin k → ℝ) (τ₂ : Fin l → ℝ) (q : Fin l) :
    appendPiEquiv k l (τ₁, τ₂) (finSumFinEquiv (Sum.inr q)) = τ₂ q := by
  change Equiv.piCongrLeft (fun _ : Fin (k + l) ↦ ℝ) finSumFinEquiv
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l ↦ ℝ)).symm (τ₁, τ₂))
      (finSumFinEquiv (Sum.inr q)) = τ₂ q
  rw [Equiv.piCongrLeft_apply_apply]; rfl
private lemma finSumFinEquiv_inl_val {k l : ℕ} (p : Fin k) :
    (finSumFinEquiv (Sum.inl p) : Fin (k + l)).1 = p.1 := rfl
private lemma finSumFinEquiv_inr_val {k l : ℕ} (q : Fin l) :
    (finSumFinEquiv (Sum.inr q) : Fin (k + l)).1 = k + q.1 := rfl
private def inlEmb (k l : ℕ) : Fin k ↪ Fin (k + l) :=
  ⟨fun p ↦ finSumFinEquiv (Sum.inl p), fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective h)⟩
private def inrEmb (k l : ℕ) : Fin l ↪ Fin (k + l) :=
  ⟨fun q ↦ finSumFinEquiv (Sum.inr q), fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective h)⟩
private def appendState {S : Type*} (k l : ℕ) (x₁ : Fin k → S) (x₂ : Fin l → S) :
    Fin (k + l) → S := fun m ↦ Sum.elim x₁ x₂ (finSumFinEquiv.symm m)
private def appendStateEquiv (S : Type*) (k l : ℕ) :
    (Fin k → S) × (Fin l → S) ≃ (Fin (k + l) → S) where
  toFun p := appendState k l p.1 p.2
  invFun x := (fun p ↦ x (finSumFinEquiv (Sum.inl p)), fun q ↦ x (finSumFinEquiv (Sum.inr q)))
  left_inv p := by ext <;> simp [appendState]
  right_inv x := by
    ext m; obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m <;> simp [appendState]
private lemma jumpCount_append_le {k l : ℕ} {a r : ℝ} {τ₁ : Fin k → ℝ} {τ₂ : Fin l → ℝ}
    (h₂ : ∀ q : Fin l, a < τ₂ q) (hra : r ≤ a) :
    (jumpCount (appendPiEquiv k l (τ₁, τ₂)) r).1 = (jumpCount τ₁ r).1 := by
  simp only [jumpCount_def]
  have hcard : (Finset.univ.filter fun m : Fin (k + l) ↦ appendPiEquiv k l (τ₁, τ₂) m ≤ r) =
      (Finset.univ.filter fun p : Fin k ↦ τ₁ p ≤ r).map (inlEmb k l) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, inlEmb]
    refine ⟨fun hm ↦ ?_, fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (appendPiEquiv_inl k l τ₁ τ₂ p).symm ▸ hp⟩
    obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m
    · exact ⟨p, (appendPiEquiv_inl k l τ₁ τ₂ p) ▸ hm, rfl⟩
    · rw [appendPiEquiv_inr] at hm; exact absurd (hra.trans_lt (h₂ q)) (not_lt.mpr hm)
  rw [hcard, Finset.card_map]
private lemma jumpCount_append_ge {k l : ℕ} {a r : ℝ} {τ₁ : Fin k → ℝ} {τ₂ : Fin l → ℝ}
    (h₁ : ∀ p : Fin k, τ₁ p < a) (har : a ≤ r) :
    (jumpCount (appendPiEquiv k l (τ₁, τ₂)) r).1 = k + (jumpCount τ₂ r).1 := by
  simp only [jumpCount_def]
  have hpart : (Finset.univ.filter fun m : Fin (k + l) ↦ appendPiEquiv k l (τ₁, τ₂) m ≤ r) =
      Finset.univ.map (inlEmb k l) ∪
        (Finset.univ.filter fun q : Fin l ↦ τ₂ q ≤ r).map (inrEmb k l) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    refine ⟨fun hm ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m
      · exact Or.inl ⟨p, rfl⟩
      · exact Or.inr ⟨q, (appendPiEquiv_inr k l τ₁ τ₂ q) ▸ hm, rfl⟩
    · rcases h with ⟨p, rfl⟩ | ⟨q, hq, rfl⟩
      · change appendPiEquiv k l (τ₁, τ₂) (finSumFinEquiv (Sum.inl p)) ≤ r
        rw [appendPiEquiv_inl]; exact ((h₁ p).trans_le har).le
      · change appendPiEquiv k l (τ₁, τ₂) (finSumFinEquiv (Sum.inr q)) ≤ r
        rw [appendPiEquiv_inr]; exact hq
  have hdisj : Disjoint (Finset.univ.map (inlEmb k l))
      ((Finset.univ.filter fun q : Fin l ↦ τ₂ q ≤ r).map (inrEmb k l)) := by
    rw [Finset.disjoint_left]; intro m hm₁ hm₂
    rcases Finset.mem_map.mp hm₁ with ⟨p, _, rfl⟩
    rcases Finset.mem_map.mp hm₂ with ⟨q, _, hq⟩
    exact absurd (finSumFinEquiv.injective hq) (by simp)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
    Fintype.card_fin, Finset.card_map]
private lemma finCons_append_of_lt {S : Type*} (i₀ : S) {k l : ℕ}
    (x₁ : Fin k → S) (x₂ : Fin l → S) (m₁ : Fin (k + l + 1)) (m₂ : Fin (k + 1))
    (hm : m₁.1 = m₂.1) :
    Fin.cons (α := fun _ ↦ S) i₀ (appendState k l x₁ x₂) m₁ =
      Fin.cons (α := fun _ ↦ S) i₀ x₁ m₂ := by
  rcases m₁ with ⟨v, hv⟩; rcases m₂ with ⟨v₂, hv₂⟩; dsimp only at hm; subst hm
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · rfl
  · have h1 : (⟨v, hv⟩ : Fin (k + l + 1)) = (finSumFinEquiv (Sum.inl ⟨v - 1, by omega⟩)).succ := by
      ext; simp; omega
    have h2 : (⟨v, hv₂⟩ : Fin (k + 1)) = (⟨v - 1, by omega⟩ : Fin k).succ := by ext; simp; omega
    rw [h1, h2, Fin.cons_succ, Fin.cons_succ, appendState, Equiv.symm_apply_apply, Sum.elim_inl]
private lemma finCons_append_of_add {S : Type*} (i₀ : S) {k l : ℕ}
    (x₁ : Fin k → S) (x₂ : Fin l → S) (m₁ : Fin (k + l + 1)) (m₂ : Fin (l + 1))
    (hm : m₁.1 = k + m₂.1) :
    Fin.cons (α := fun _ ↦ S) i₀ (appendState k l x₁ x₂) m₁ =
      Fin.cons (α := fun _ ↦ S) (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) x₂ m₂ := by
  rcases m₁ with ⟨v, hv⟩; rcases m₂ with ⟨v₂, hv₂⟩; dsimp only at hm; subst hm
  rcases Nat.eq_zero_or_pos v₂ with rfl | hpos
  · have h0 : (⟨k + 0, hv⟩ : Fin (k + l + 1)) = ⟨k, by omega⟩ := rfl
    rw [h0]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · have h1 : (⟨k, by omega⟩ : Fin (k + l + 1)) =
          (finSumFinEquiv (Sum.inl ⟨k - 1, by omega⟩)).succ := by
        ext; simp; omega
      have h2 : (Fin.last k : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).succ := by
        ext; simp; omega
      have hzero : (⟨0, hv₂⟩ : Fin (l + 1)) = 0 := Fin.ext rfl
      rw [h1, hzero, Fin.cons_succ, Fin.cons_zero, h2, Fin.cons_succ,
        appendState, Equiv.symm_apply_apply, Sum.elim_inl]
  · have h1 : (⟨k + v₂, hv⟩ : Fin (k + l + 1)) =
        (finSumFinEquiv (Sum.inr ⟨v₂ - 1, by omega⟩)).succ := by
      ext; simp; omega
    have h2 : (⟨v₂, hv₂⟩ : Fin (l + 1)) = (⟨v₂ - 1, by omega⟩ : Fin l).succ := by
      ext; simp; omega
    rw [h1, h2, Fin.cons_succ, Fin.cons_succ, appendState, Equiv.symm_apply_apply, Sum.elim_inr]
private lemma chainWeight_append {S : Type*} (P : ℝ → Matrix S S ℝ) (i₀ : S) {k l : ℕ}
    (τ₁ : Fin k → ℝ) (τ₂ : Fin l → ℝ) (x₁ : Fin k → S) (x₂ : Fin l → S) :
    chainWeight P i₀ (appendPiEquiv k l (τ₁, τ₂)) (appendState k l x₁ x₂) =
      chainWeight P i₀ τ₁ x₁ *
        chainWeight P (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂ := by
  rw [chainWeight_def]
  rw [← Equiv.prod_comp finSumFinEquiv (fun m : Fin (k + l) ↦
      P (appendPiEquiv k l (τ₁, τ₂) m)
        (Fin.cons (α := fun _ ↦ S) i₀ (appendState k l x₁ x₂) m.castSucc)
        (appendState k l x₁ x₂ m)),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [appendPiEquiv_inl, finCons_append_of_lt i₀ x₁ x₂ _ p.castSucc rfl]
    simp [appendState]
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [appendPiEquiv_inr, finCons_append_of_add i₀ x₁ x₂ _ q.castSucc rfl]
    simp [appendState]
private def splitCell (t₀ a T : ℝ) (n k : ℕ) : Set (Fin n → ℝ) :=
  {τ ∈ jumpSimplex t₀ T n | (∀ m : Fin n, m.1 < k → τ m < a) ∧ (∀ m : Fin n, k ≤ m.1 → a < τ m)}
private lemma measurableSet_splitCell (t₀ a T : ℝ) (n k : ℕ) :
    MeasurableSet (splitCell t₀ a T n k) := by
  have heq : splitCell t₀ a T n k = jumpSimplex t₀ T n ∩
      ((⋂ (m : Fin n) (_ : m.1 < k), {τ | τ m < a}) ∩
        ⋂ (m : Fin n) (_ : k ≤ m.1), {τ | a < τ m}) := by
    ext τ; simp only [splitCell, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  exact (measurableSet_jumpSimplex t₀ T n).inter
    ((MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_apply m) continuous_const).measurableSet).inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt continuous_const (continuous_apply m)).measurableSet))
private lemma splitCell_pairwiseDisjoint (t₀ a T : ℝ) (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (splitCell t₀ a T n) := by
  intro k₁ hk₁ k₂ hk₂ hne; dsimp only [Function.onFun]
  rw [Set.disjoint_left]; intro τ h₁ h₂
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hk₂ hk₁ hne.symm h₂ h₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let m : Fin n := ⟨k₁, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))⟩
  exact lt_asymm (h₂.2.1 m hlt) (h₁.2.2 m le_rfl)
private lemma volume_coord_eq_zero (n : ℕ) (m : Fin n) (a : ℝ) :
    (volume : Measure (Fin n → ℝ)) {τ : Fin n → ℝ | τ m = a} = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (Fin.pos m)).symm⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) m
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) m
  have hpre : e.symm ⁻¹' {τ : Fin (k + 1) → ℝ | τ m = a} = ({a} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨r, τ'⟩; simp [e]
  rw [← hmp.symm.measure_preimage
    ((isClosed_eq (continuous_apply m) continuous_const).measurableSet.nullMeasurableSet),
    hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
private lemma splitCell_iUnion_ae (t₀ a T : ℝ) (n : ℕ) :
    ∀ᵐ τ : Fin n → ℝ ∂volume,
      (τ ∈ ⋃ k ∈ Finset.range (n + 1), splitCell t₀ a T n k) ↔ τ ∈ jumpSimplex t₀ T n := by
  have hae : ∀ᵐ τ : Fin n → ℝ ∂volume, τ ∉ ⋃ m : Fin n, {τ : Fin n → ℝ | τ m = a} := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact measure_iUnion_null fun m ↦ volume_coord_eq_zero n m a
  filter_upwards [hae] with τ hτ_ne
  have hex : ∀ m : Fin n, τ m ≠ a := fun m hm ↦ hτ_ne (mem_iUnion.mpr ⟨m, hm⟩)
  refine ⟨fun h ↦ by
    rcases mem_iUnion₂.mp h with ⟨_, _, hτ, _⟩; exact hτ, fun hτ ↦ ?_⟩
  let k := (Finset.univ.filter fun m : Fin n ↦ τ m < a).card
  refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))), hτ, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · by_contra! hge
    have hsub : Finset.univ.filter (fun m' : Fin n ↦ τ m' < a) ⊆ Finset.Iio m := fun m' hm' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
      simp only [Finset.mem_Iio]; by_contra! hle
      exact not_lt.mpr (hge.trans (hτ.2.monotone hle)) hm'
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard; omega
  · refine lt_of_le_of_ne ?_ (Ne.symm (hex m))
    by_contra! hlt
    have hsub : Finset.Iic m ⊆ Finset.univ.filter (fun m' : Fin n ↦ τ m' < a) := fun m' hm' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hτ.2.monotone (Finset.mem_Iic.mp hm')).trans_lt hlt
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
private lemma splitCell_preimage_append {t₀ a T : ℝ} (ht₀a : t₀ ≤ a) (haT : a ≤ T) (k l : ℕ) :
    (appendPiEquiv k l) ⁻¹' (splitCell t₀ a T (k + l) k) =
      jumpSimplex t₀ a k ×ˢ jumpSimplex a T l := by
  ext ⟨τ₁, τ₂⟩
  simp only [mem_preimage, splitCell, jumpSimplex_def, mem_ofPred_eq, mem_prod]
  refine ⟨fun ⟨⟨hb, hm⟩, hlt, hgt⟩ ↦
      ⟨⟨fun p ↦ ?_, fun p₁ p₂ hp ↦ ?_⟩, ⟨fun q ↦ ?_, fun q₁ q₂ hq ↦ ?_⟩⟩,
    fun ⟨⟨hb₁, hm₁⟩, ⟨hb₂, hm₂⟩⟩ ↦ ⟨⟨fun m ↦ ?_, fun m₁ m₂ hm ↦ ?_⟩, fun m hm ↦ ?_, fun m hm ↦ ?_⟩⟩
  · have h1 := (hb (finSumFinEquiv (Sum.inl p))).1
    have h2 := hlt (finSumFinEquiv (Sum.inl p)) ((finSumFinEquiv_inl_val (l := l) p).symm ▸ p.2)
    rw [appendPiEquiv_inl] at h1 h2; exact ⟨h1, h2⟩
  · have h1 := hm (show finSumFinEquiv (Sum.inl p₁) < finSumFinEquiv (Sum.inl p₂) from
      Fin.lt_def.mpr hp)
    rwa [appendPiEquiv_inl, appendPiEquiv_inl] at h1
  · have h1 := hgt (finSumFinEquiv (Sum.inr q)) (by rw [finSumFinEquiv_inr_val]; omega)
    have h2 := (hb (finSumFinEquiv (Sum.inr q))).2
    rw [appendPiEquiv_inr] at h1 h2; exact ⟨h1, h2⟩
  · have h1 := hm (show finSumFinEquiv (Sum.inr q₁) < finSumFinEquiv (Sum.inr q₂) from
      Fin.lt_def.mpr (by rw [finSumFinEquiv_inr_val, finSumFinEquiv_inr_val]; omega))
    rwa [appendPiEquiv_inr, appendPiEquiv_inr] at h1
  · obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m
    · rw [appendPiEquiv_inl]; exact ⟨(hb₁ p).1, (hb₁ p).2.trans_le haT⟩
    · rw [appendPiEquiv_inr]; exact ⟨ht₀a.trans_lt (hb₂ q).1, (hb₂ q).2⟩
  · obtain ⟨p₁ | q₁, rfl⟩ := finSumFinEquiv.surjective m₁ <;>
      obtain ⟨p₂ | q₂, rfl⟩ := finSumFinEquiv.surjective m₂
    · rw [appendPiEquiv_inl, appendPiEquiv_inl]; exact hm₁ (Fin.lt_def.mp hm)
    · rw [appendPiEquiv_inl, appendPiEquiv_inr]; exact (hb₁ p₁).2.trans (hb₂ q₂).1
    · exfalso
      have hlt' : (finSumFinEquiv (Sum.inr q₁)).1 < (finSumFinEquiv (Sum.inl p₂)).1 := hm
      rw [finSumFinEquiv_inr_val, finSumFinEquiv_inl_val] at hlt'; omega
    · rw [appendPiEquiv_inr, appendPiEquiv_inr]
      refine hm₂ (Fin.lt_def.mpr ?_)
      have hlt' : (finSumFinEquiv (Sum.inr q₁)).1 < (finSumFinEquiv (Sum.inr q₂)).1 := hm
      rw [finSumFinEquiv_inr_val, finSumFinEquiv_inr_val] at hlt'; omega
  · obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m
    · rw [appendPiEquiv_inl]; exact (hb₁ p).2
    · rw [finSumFinEquiv_inr_val] at hm; omega
  · obtain ⟨p | q, rfl⟩ := finSumFinEquiv.surjective m
    · rw [finSumFinEquiv_inl_val] at hm; omega
    · rw [appendPiEquiv_inr]; exact (hb₂ q).1
private lemma rawPathLaw_split {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ a T : ℝ} (hΛ : 0 ≤ Λ) (ht₀a : t₀ ≤ a) (haT : a ≤ T) (i₀ : S)
    {F₁ : Set (CadlagPath S a t₀)} (hF₁ : MeasurableSet F₁)
    {F₂ : Set (CadlagPath S T a)} (hF₂ : MeasurableSet F₂) :
    rawPathLaw P Λ t₀ T i₀
      {ω : CadlagPath S T t₀ |
        @restrictPath S T t₀ t₀ a le_rfl haT ω ∈ F₁ ∧
          @restrictPath S T t₀ a T ht₀a le_rfl ω ∈ F₂} =
      ∑ k₀ : S,
        rawPathLaw P Λ t₀ a i₀ (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) *
        rawPathLaw P Λ a T k₀ F₂ := by
  classical
  let E : Set (CadlagPath S T t₀) :=
    {ω | @restrictPath S T t₀ t₀ a le_rfl haT ω ∈ F₁ ∧
      @restrictPath S T t₀ a T ht₀a le_rfl ω ∈ F₂}
  have hE_meas : MeasurableSet E :=
    ((measurable_restrictPath (S := S) (T := T) (t₀ := t₀) (s := t₀) (r := a) le_rfl haT) hF₁).inter
      ((measurable_restrictPath (S := S) (T := T) (t₀ := t₀) (s := a) (r := T) ht₀a le_rfl) hF₂)
  let termTerm (k l : ℕ) : ℝ≥0∞ :=
    ∑ k₀ : S,
      jumpCountMeasure P Λ t₀ a i₀ k (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) *
      jumpCountMeasure P Λ a T k₀ l F₂
  have hterm_eq (k l : ℕ) :
      ∑ x : Fin (k + l) → S,
        ∫⁻ τ in splitCell t₀ a T (k + l) k ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) * chainWeight P i₀ τ x) =
      termTerm k l := by
    rw [← Equiv.sum_comp (appendStateEquiv S k l), Fintype.sum_prod_type]
    have hpre_cell (x₁ : Fin k → S) (x₂ : Fin l → S) :
        (appendPiEquiv k l) ⁻¹' (splitCell t₀ a T (k + l) k ∩
          (fun τ ↦ piecewiseConstPath i₀ τ (appendState k l x₁ x₂)) ⁻¹' E) =
        (jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹' F₁) ×ˢ
        (jumpSimplex a T l ∩ (fun τ₂ ↦ piecewiseConstPath
          (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂) ⁻¹' F₂) := by
      have hres (τ₁ : Fin k → ℝ) (τ₂ : Fin l → ℝ)
          (hτ₁ : τ₁ ∈ jumpSimplex t₀ a k) (hτ₂ : τ₂ ∈ jumpSimplex a T l) :
          @restrictPath S T t₀ t₀ a le_rfl haT
            (piecewiseConstPath i₀ (appendPiEquiv k l (τ₁, τ₂)) (appendState k l x₁ x₂)) =
            piecewiseConstPath i₀ τ₁ x₁ ∧
          @restrictPath S T t₀ a T ht₀a le_rfl
            (piecewiseConstPath i₀ (appendPiEquiv k l (τ₁, τ₂)) (appendState k l x₁ x₂)) =
            piecewiseConstPath (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂ :=
        ⟨by ext t; simp only [restrictPath_apply, piecewiseConstPath_apply]
            exact finCons_append_of_lt i₀ x₁ x₂ _ _
              (jumpCount_append_le (fun q ↦ (hτ₂.1 q).1) t.2.2),
         by ext t; simp only [restrictPath_apply, piecewiseConstPath_apply]
            exact finCons_append_of_add i₀ x₁ x₂ _ _
              (jumpCount_append_ge (fun p ↦ (hτ₁.1 p).2) t.2.1)⟩
      rw [Set.preimage_inter, splitCell_preimage_append ht₀a haT k l]
      ext ⟨τ₁, τ₂⟩; simp only [mem_inter_iff, mem_prod, mem_preimage, E, mem_ofPred_eq]
      refine ⟨fun ⟨⟨hτ₁, hτ₂⟩, h1, h2⟩ ↦ ?_, fun ⟨⟨hτ₁, h1⟩, ⟨hτ₂, h2⟩⟩ ↦ ?_⟩
      · have hr := hres τ₁ τ₂ hτ₁ hτ₂; rw [hr.1] at h1; rw [hr.2] at h2
        exact ⟨⟨hτ₁, h1⟩, ⟨hτ₂, h2⟩⟩
      · have hr := hres τ₁ τ₂ hτ₁ hτ₂; rw [hr.1, hr.2]; exact ⟨⟨hτ₁, hτ₂⟩, h1, h2⟩
    have hprod_step (x₁ : Fin k → S) (x₂ : Fin l → S) :
        (∫⁻ τ in splitCell t₀ a T (k + l) k ∩
          (fun τ ↦ piecewiseConstPath i₀ τ (appendState k l x₁ x₂)) ⁻¹' E,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) *
            chainWeight P i₀ τ (appendState k l x₁ x₂))) =
        (∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹' F₁,
          ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) *
        (∫⁻ τ₂ in jumpSimplex a T l ∩ (fun τ₂ ↦ piecewiseConstPath
          (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂) ⁻¹' F₂,
          ENNReal.ofReal (Real.exp (-(Λ * (T - a))) * Λ ^ l *
            chainWeight P (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂)) := by
      let S_all := splitCell t₀ a T (k + l) k ∩
        (fun τ ↦ piecewiseConstPath i₀ τ (appendState k l x₁ x₂)) ⁻¹' E
      let S₁ := jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹' F₁
      let k₀ := Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)
      let S₂ := jumpSimplex a T l ∩ (fun τ₂ ↦ piecewiseConstPath k₀ τ₂ x₂) ⁻¹' F₂
      have hm_all : MeasurableSet S_all :=
        (measurableSet_splitCell t₀ a T (k + l) k).inter
          ((measurable_piecewiseConstPath i₀ (appendState k l x₁ x₂)) hE_meas)
      have hm₁ : MeasurableSet S₁ :=
        (measurableSet_jumpSimplex t₀ a k).inter ((measurable_piecewiseConstPath i₀ x₁) hF₁)
      have hm₂ : MeasurableSet S₂ :=
        (measurableSet_jumpSimplex a T l).inter ((measurable_piecewiseConstPath k₀ x₂) hF₂)
      have hpre_eq : ∫⁻ τ in S_all,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) *
            chainWeight P i₀ τ (appendState k l x₁ x₂)) =
          ∫⁻ z in S₁ ×ˢ S₂,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) *
            chainWeight P i₀ (appendPiEquiv k l z) (appendState k l x₁ x₂)) := by
        rw [← lintegral_indicator hm_all,
          ← (volume_preserving_appendPiEquiv k l).lintegral_comp_emb
            (appendPiEquiv k l).measurableEmbedding,
          ← lintegral_indicator (hm₁.prod hm₂), ← hpre_cell x₁ x₂]
        refine lintegral_congr fun z ↦ ?_
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage]
        by_cases hz : appendPiEquiv k l z ∈ S_all
        · have hz12 : appendPiEquiv k l z ∈ splitCell t₀ a T (k + l) k ∧
              piecewiseConstPath i₀ (appendPiEquiv k l z) (appendState k l x₁ x₂) ∈ E := hz
          simp [hz, hz12]
        · have hz12 : ¬ (appendPiEquiv k l z ∈ splitCell t₀ a T (k + l) k ∧
              piecewiseConstPath i₀ (appendPiEquiv k l z) (appendState k l x₁ x₂) ∈ E) := hz
          simp [hz, hz12]
      have hm_fn1 : Measurable (fun τ₁ : Fin k → ℝ ↦
          ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) :=
        Measurable.ennreal_ofReal (measurable_const.mul
          (Finset.measurable_prod Finset.univ fun m _ ↦
            (hP_meas _ _).comp (measurable_pi_apply m)))
      have hm_fn2 : Measurable (fun τ₂ : Fin l → ℝ ↦
          ENNReal.ofReal (Real.exp (-(Λ * (T - a))) * Λ ^ l * chainWeight P k₀ τ₂ x₂)) :=
        Measurable.ennreal_ofReal (measurable_const.mul
          (Finset.measurable_prod Finset.univ fun m _ ↦
            (hP_meas _ _).comp (measurable_pi_apply m)))
      have hfn_eq : ∀ z : (Fin k → ℝ) × (Fin l → ℝ),
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) *
            chainWeight P i₀ (appendPiEquiv k l z) (appendState k l x₁ x₂)) =
          ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ z.1 x₁) *
          ENNReal.ofReal (Real.exp (-(Λ * (T - a))) * Λ ^ l * chainWeight P k₀ z.2 x₂) := by
        intro z
        rw [chainWeight_append, ← ENNReal.ofReal_mul (mul_nonneg
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ k)) (chainWeight_nonneg hP i₀ z.1 x₁))]
        congr 1
        rw [pow_add, show -(Λ * (T - t₀)) = -(Λ * (a - t₀)) + -(Λ * (T - a)) by ring, Real.exp_add]
        ring
      rw [hpre_eq, funext hfn_eq, Measure.volume_eq_prod, setLIntegral_prod]
      · simp_rw [lintegral_const_mul _ hm_fn2]
        exact lintegral_mul_const _ hm_fn1
      · exact ((hm_fn1.comp measurable_fst).mul (hm_fn2.comp measurable_snd)).aemeasurable
    change ∑ x₁, ∑ x₂,
      ∫⁻ τ in splitCell t₀ a T (k + l) k ∩
        (fun τ ↦ piecewiseConstPath i₀ τ (appendState k l x₁ x₂)) ⁻¹' E,
        ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ (k + l) *
          chainWeight P i₀ τ (appendState k l x₁ x₂)) = termTerm k l
    rw [Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ hprod_step x₁ x₂]
    have hF₁_init (k₀ : S) : MeasurableSet
        (F₁ ∩ {ω₁ : CadlagPath S a t₀ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) :=
      hF₁.inter (measurable_evalPath_top ⟨a, Set.right_mem_Icc.mpr ht₀a⟩
        (show MeasurableSet[⊤] ({k₀} : Set S) from trivial))
    have hgroup (x₁ : Fin k → S) :
        (∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹' F₁,
          ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) =
        ∑ k₀ : S,
          ∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
            (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}),
            ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁) := by
      have hex (k₀ : S) :
          (∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
            (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}),
            ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) =
          if Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k) = k₀ then
            ∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹' F₁,
              ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)
          else 0 := by
        have hjc {τ₁ : Fin k → ℝ} (hτ₁ : τ₁ ∈ jumpSimplex t₀ a k) :
            jumpCount τ₁ a = Fin.last k := by
          ext; simp [jumpCount_def, Finset.filter_eq_self.mpr fun m _ ↦ (hτ₁.1 m).2.le]
        split_ifs with hk₀
        · congr 2; apply Set.ext; intro τ₁
          refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, ⟨h.2, ?_⟩⟩⟩
          change piecewiseConstPath i₀ τ₁ x₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀
          rw [piecewiseConstPath_apply, hjc h.1, hk₀]
        · have hemp : jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
              (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) = ∅ := by
            ext τ₁; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, iff_false, not_and]
            intro hτ₁ _ hval; rw [piecewiseConstPath_apply, hjc hτ₁] at hval; exact hk₀ hval
          rw [hemp, setLIntegral_empty]
      simp_rw [hex]
      rw [Finset.sum_ite_eq]; split_ifs with h
      · rfl
      · exact absurd (Finset.mem_univ _) h
    simp_rw [hgroup, Finset.sum_mul]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l → S)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ≥0∞) (s₁ := (Finset.univ : Finset S)) rfl fun k₀ _ ↦ ?_
    have hmatch (x₁ : Fin k → S) :
        ((∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
            (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}),
            ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) *
          ∑ x₂ : Fin l → S,
            ∫⁻ τ₂ in jumpSimplex a T l ∩
              (fun τ₂ ↦ piecewiseConstPath
                (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂) ⁻¹' F₂,
              ENNReal.ofReal (Real.exp (-(Λ * (T - a))) * Λ ^ l *
                chainWeight P (Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k)) τ₂ x₂)) =
        (∫⁻ τ₁ in jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
            (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}),
            ENNReal.ofReal (Real.exp (-(Λ * (a - t₀))) * Λ ^ k * chainWeight P i₀ τ₁ x₁)) *
          ∑ x₂ : Fin l → S,
            ∫⁻ τ₂ in jumpSimplex a T l ∩
              (fun τ₂ ↦ piecewiseConstPath k₀ τ₂ x₂) ⁻¹' F₂,
              ENNReal.ofReal (Real.exp (-(Λ * (T - a))) * Λ ^ l * chainWeight P k₀ τ₂ x₂) := by
      by_cases hk₀ : Fin.cons (α := fun _ ↦ S) i₀ x₁ (Fin.last k) = k₀
      · rw [hk₀]
      · have hemp : jumpSimplex t₀ a k ∩ (fun τ₁ ↦ piecewiseConstPath i₀ τ₁ x₁) ⁻¹'
            (F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) = ∅ := by
          ext τ₁; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hτ₁ _ hval
          have hjc : jumpCount τ₁ a = Fin.last k := by
            ext; simp [jumpCount_def, Finset.filter_eq_self.mpr fun m _ ↦ (hτ₁.1 m).2.le]
          rw [piecewiseConstPath_apply, hjc] at hval; exact hk₀ hval
        rw [hemp, setLIntegral_empty, zero_mul, zero_mul]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr (M := ℝ≥0∞) rfl fun x₁ _ ↦ hmatch x₁, ← Finset.sum_mul]
    rw [jumpCountMeasure_apply P i₀ k (hF₁_init k₀), jumpCountMeasure_apply P k₀ l hF₂]
  have hn_split (n : ℕ) :
      jumpCountMeasure P Λ t₀ T i₀ n E = ∑ k ∈ Finset.range (n + 1), termTerm k (n - k) := by
    rw [jumpCountMeasure_apply P i₀ n hE_meas]
    have hrow_eq (x : Fin n → S) :
        (∫⁻ τ in jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x)) =
        ∑ k ∈ Finset.range (n + 1),
          ∫⁻ τ in splitCell t₀ a T n k ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E,
            ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x) := by
      let S₁ := ⋃ k ∈ Finset.range (n + 1),
        splitCell t₀ a T n k ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E
      let S₂ := jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' E
      have hS₁ : MeasurableSet S₁ := Finset.measurableSet_biUnion _ fun k _ ↦
        (measurableSet_splitCell t₀ a T n k).inter ((measurable_piecewiseConstPath i₀ x) hE_meas)
      have hS₂ : MeasurableSet S₂ :=
        (measurableSet_jumpSimplex t₀ T n).inter ((measurable_piecewiseConstPath i₀ x) hE_meas)
      have hae_ind : S₂.indicator (fun τ ↦ ENNReal.ofReal
            (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x)) =ᵐ[volume]
          S₁.indicator (fun τ ↦ ENNReal.ofReal
            (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x)) := by
        filter_upwards [splitCell_iUnion_ae t₀ a T n] with τ hτ
        have hmem : τ ∈ S₁ ↔ τ ∈ S₂ := by
          simp only [S₁, S₂, ← Set.iUnion₂_inter, Set.mem_inter_iff]
          exact and_congr_left' hτ
        by_cases h : τ ∈ S₂
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]
      change ∫⁻ τ in S₂, _ = _
      rw [← lintegral_indicator hS₂, lintegral_congr_ae hae_ind, lintegral_indicator hS₁]
      exact lintegral_biUnion_finset
        (fun k₁ hk₁ k₂ hk₂ hne ↦ (splitCell_pairwiseDisjoint t₀ a T n hk₁ hk₂ hne).mono
          Set.inter_subset_left Set.inter_subset_left)
        (fun k _ ↦ (measurableSet_splitCell t₀ a T n k).inter
          ((measurable_piecewiseConstPath i₀ x) hE_meas)) _
    simp_rw [hrow_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    obtain ⟨l, rfl⟩ : ∃ l, n = k + l := ⟨n - k, hkl.symm⟩
    simpa [Nat.add_sub_cancel_left] using hterm_eq k l
  dsimp only [rawPathLaw]; rw [Measure.sum_apply _ hE_meas]; simp_rw [hn_split]
  have hfib_sum (n : ℕ) :
      (∑ k ∈ Finset.range (n + 1), termTerm k (n - k)) =
        ∑' b : ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}), termTerm b.1.1 b.1.2 := by
    let e : Finset.range (n + 1) ≃ ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}) :=
      { toFun := fun k ↦ ⟨(k.1, n - k.1),
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))⟩
        invFun := fun b ↦ ⟨b.1.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (by have hb : b.1.1 + b.1.2 = n := b.2; omega))⟩
        left_inv := fun k ↦ by ext; rfl
        right_inv := fun b ↦ by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · have hb : b.1.1 + b.1.2 = n := b.2; dsimp; omega }
    have := Fintype.ofEquiv _ e
    rw [tsum_fintype (L := SummationFilter.unconditional _),
      ← Finset.sum_coe_sort (Finset.range (n + 1)) fun k ↦ termTerm k (n - k)]
    exact Fintype.sum_equiv e (fun k : Finset.range (n + 1) ↦ termTerm k.1 (n - k.1))
      (fun b : ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {n}) ↦ termTerm b.1.1 b.1.2) fun _ ↦ rfl
  simp_rw [hfib_sum]
  rw [tsum_fiberwise (fun p : ℕ × ℕ ↦ termTerm p.1 p.2) (fun p : ℕ × ℕ ↦ p.1 + p.2), tsum_prod']
  dsimp only [termTerm]
  simp_rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  have hF₁_init' : MeasurableSet
      (F₁ ∩ {ω₁ : CadlagPath S a t₀ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) :=
    hF₁.inter (measurable_evalPath_top ⟨a, Set.right_mem_Icc.mpr ht₀a⟩
      (show MeasurableSet[⊤] ({k₀} : Set S) from trivial))
  rw [Measure.sum_apply _ hF₁_init', Measure.sum_apply _ hF₂]
private lemma rawPathLaw_map_restrictPath {S : Type*} [Fintype S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ a T : ℝ} (hΛ : 0 ≤ Λ) (ht₀a : t₀ ≤ a) (haT : a ≤ T) (i₀ : S)
    {F₁ : Set (CadlagPath S a t₀)} (hF₁ : MeasurableSet F₁) :
    rawPathLaw P Λ t₀ T i₀ ((@restrictPath S T t₀ t₀ a le_rfl haT) ⁻¹' F₁) =
      rawPathLaw P Λ t₀ a i₀ F₁ := by
  have heq : (@restrictPath S T t₀ t₀ a le_rfl haT) ⁻¹' F₁ =
      {ω : CadlagPath S T t₀ |
        @restrictPath S T t₀ t₀ a le_rfl haT ω ∈ F₁ ∧
          @restrictPath S T t₀ a T ht₀a le_rfl ω ∈ Set.univ} := by
    ext ω; simp
  rw [heq, rawPathLaw_split hP hP_meas hΛ ht₀a haT i₀ hF₁ MeasurableSet.univ]
  simp_rw [rawPathLaw_univ hP hP_meas hΛ haT, mul_one]
  have hpart : (∑ k₀ : S, rawPathLaw P Λ t₀ a i₀
      (F₁ ∩ {ω₁ : CadlagPath S a t₀ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀})) =
      rawPathLaw P Λ t₀ a i₀
        (⋃ k₀ ∈ (Finset.univ : Finset S),
          F₁ ∩ {ω₁ | ω₁ ⟨a, Set.right_mem_Icc.mpr ht₀a⟩ = k₀}) := by
    symm
    refine measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ ?_) (fun k₀ _ ↦ ?_)
    · dsimp only [Function.onFun]; rw [Set.disjoint_left]
      intro ω h₁ h₂; exact hne (h₁.2.symm.trans h₂.2)
    · exact hF₁.inter (measurable_evalPath_top ⟨a, Set.right_mem_Icc.mpr ht₀a⟩
        (show MeasurableSet[⊤] ({k₀} : Set S) from trivial))
  rw [hpart]; congr 1; ext ω₁; simp
private lemma rawPathLaw_eval_end {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ T : ℝ} (hΛ : 0 ≤ Λ) (ht₀ : t₀ ≤ T) (i₀ j : S) :
    rawPathLaw P Λ t₀ T i₀ {ω : CadlagPath S T t₀ | ω ⟨T, Set.right_mem_Icc.mpr ht₀⟩ = j} =
      ENNReal.ofReal (uniformizedEvolution P Λ t₀ T i₀ j) := by
  let Ej : Set (CadlagPath S T t₀) := {ω | ω ⟨T, Set.right_mem_Icc.mpr ht₀⟩ = j}
  have hEj : MeasurableSet Ej := measurable_evalPath_top ⟨T, Set.right_mem_Icc.mpr ht₀⟩
    (show MeasurableSet[⊤] ({j} : Set S) from trivial)
  have hstep (n : ℕ) : jumpCountMeasure P Λ t₀ T i₀ n Ej =
      ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * simplexMatrixTerm P t₀ T n i₀ j) := by
    rw [jumpCountMeasure_apply P i₀ n hEj]
    have hsum_fn : (fun τ : Fin n → ℝ ↦ ∑ x : Fin n → S,
          (jumpSimplex t₀ T n ∩ (fun τ' ↦ piecewiseConstPath i₀ τ' x) ⁻¹' Ej).indicator
            (fun τ' ↦ ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n *
              chainWeight P i₀ τ' x)) τ) =
          (jumpSimplex t₀ T n).indicator (fun τ ↦ ENNReal.ofReal
            (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * matProd (fun m ↦ P (τ m)) i₀ j)) := by
      ext τ; by_cases hτ : τ ∈ jumpSimplex t₀ T n
      · rw [Set.indicator_of_mem hτ]
        have hjc : jumpCount τ T = Fin.last n := by
          ext; simp [jumpCount_def, Finset.filter_eq_self.mpr fun m _ ↦ (hτ.1 m).2.le]
        have hterm (x : Fin n → S) :
            ((jumpSimplex t₀ T n ∩ (fun τ' ↦ piecewiseConstPath i₀ τ' x) ⁻¹' Ej).indicator
              (fun τ' ↦ ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n *
                chainWeight P i₀ τ' x)) τ) =
            ENNReal.ofReal (if Fin.cons (α := fun _ ↦ S) i₀ x (Fin.last n) = j then
              Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x else 0) := by
          by_cases hx : Fin.cons (α := fun _ ↦ S) i₀ x (Fin.last n) = j
          · have hm : τ ∈ jumpSimplex t₀ T n ∩ (fun τ' ↦ piecewiseConstPath i₀ τ' x) ⁻¹' Ej :=
              ⟨hτ, by simp [Ej, piecewiseConstPath_apply, hjc, hx]⟩
            simp [hm, hx]
          · have hm : τ ∉ jumpSimplex t₀ T n ∩ (fun τ' ↦ piecewiseConstPath i₀ τ' x) ⁻¹' Ej := by
              simp [Ej, piecewiseConstPath_apply, hjc, hx]
            simp [hm, hx]
        simp_rw [hterm]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by
          split_ifs
          · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ n))
              (chainWeight_nonneg hP i₀ τ x)
          · exact le_rfl)]
        congr 1; rw [matProd_apply_eq_sum_chainWeight, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
      · rw [Set.indicator_of_notMem hτ]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : τ ∉ jumpSimplex t₀ T n ∩ (fun τ' ↦ piecewiseConstPath i₀ τ' x) ⁻¹' Ej :=
          fun h ↦ hτ h.1
        exact Set.indicator_of_notMem hnot _
    have hsec_eq : ∀ x : Fin n → S,
        (∫⁻ τ in jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' Ej,
          ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n * chainWeight P i₀ τ x)) =
        ∫⁻ τ, (jumpSimplex t₀ T n ∩ (fun τ ↦ piecewiseConstPath i₀ τ x) ⁻¹' Ej).indicator
          (fun τ' ↦ ENNReal.ofReal (Real.exp (-(Λ * (T - t₀))) * Λ ^ n *
            chainWeight P i₀ τ' x)) τ := fun x ↦
      (lintegral_indicator ((measurableSet_jumpSimplex t₀ T n).inter
        ((measurable_piecewiseConstPath i₀ x) hEj)) _).symm
    simp_rw [hsec_eq]
    rw [sum_lintegral_eq volume Finset.univ, hsum_fn,
      lintegral_indicator (measurableSet_jumpSimplex t₀ T n)]
    · have hnonneg : 0 ≤ᵐ[volume.restrict (jumpSimplex t₀ T n)]
          fun τ : Fin n → ℝ ↦ Real.exp (-(Λ * (T - t₀))) * Λ ^ n *
            matProd (fun m ↦ P (τ m)) i₀ j := by
        filter_upwards with τ
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ n))
          (matProd_entry_nonneg_and_le_one hP τ i₀ j).1
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_jumpSimplex_matProd hP hP_meas ht₀ n i₀ j).const_mul _) hnonneg,
        integral_const_mul]; rfl
    · intro x _
      exact (Measurable.ennreal_ofReal (measurable_const.mul
        (Finset.measurable_prod Finset.univ fun m _ ↦
          (hP_meas _ _).comp (measurable_pi_apply m)))).indicator
        ((measurableSet_jumpSimplex t₀ T n).inter ((measurable_piecewiseConstPath i₀ x) hEj))
  dsimp only [rawPathLaw]; rw [uniformizedEvolution_def, Measure.sum_apply _ hEj]; simp_rw [hstep]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg hΛ n)) (simplexMatrixTerm_nonneg_and_le hP hP_meas ht₀ n i₀ j).1) ?_]
  by_cases hΛ0 : Λ = 0
  · subst hΛ0
    exact summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
  · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΛ n))
        (simplexMatrixTerm_nonneg_and_le hP hP_meas ht₀ n i₀ j).1)
      (fun n ↦ (uniformizedTerm_nonneg_and_le hP hP_meas hΛ_pos ht₀ le_rfl n i₀ j).2)
      (Real.summable_pow_div_factorial (Λ * (T - t₀)))
private lemma rawPathLaw_eval_single {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ b T : ℝ} (hΛ : 0 ≤ Λ) (ht₀b : t₀ ≤ b) (hbT : b ≤ T) (i₀ j : S) :
    rawPathLaw P Λ t₀ T i₀ {ω : CadlagPath S T t₀ | ω ⟨b, ⟨ht₀b, hbT⟩⟩ = j} =
      ENNReal.ofReal (uniformizedEvolution P Λ t₀ b i₀ j) := by
  let F₁ : Set (CadlagPath S b t₀) :=
    {ω₁ : CadlagPath S b t₀ | ω₁ ⟨b, Set.right_mem_Icc.mpr ht₀b⟩ = j}
  have hF₁ : MeasurableSet F₁ := measurable_evalPath_top ⟨b, Set.right_mem_Icc.mpr ht₀b⟩
    (show MeasurableSet[⊤] ({j} : Set S) from trivial)
  have heq : {ω : CadlagPath S T t₀ | ω ⟨b, ⟨ht₀b, hbT⟩⟩ = j} =
      (@restrictPath S T t₀ t₀ b le_rfl hbT) ⁻¹' F₁ := by
    ext ω; simp [F₁, restrictPath_apply]
  rw [heq, rawPathLaw_map_restrictPath hP hP_meas hΛ ht₀b hbT i₀ hF₁,
    rawPathLaw_eval_end hP hP_meas hΛ ht₀b i₀ j]
private def CylSet {S : Type*} {t₀ T : ℝ} (s : Set.Icc t₀ T) : Set (Set (CadlagPath S T t₀)) :=
  {B | ∃ (m : ℕ) (r : Fin m → Set.Icc t₀ T) (y : Fin m → S),
    StrictMono r ∧ (∀ k, r k ≤ s) ∧ B = {ω | ∀ k, ω (r k) = y k}}
private lemma isPiSystem_cylSet {S : Type*} {t₀ T : ℝ} (s : Set.Icc t₀ T) :
    IsPiSystem (CylSet (S := S) s) := by
  rintro B₁ ⟨m₁, r₁, y₁, _, hr₁s, rfl⟩ B₂ ⟨m₂, r₂, y₂, _, hr₂s, rfl⟩ hne
  obtain ⟨ω₀, hω₁, hω₂⟩ := hne
  let F : Finset (Set.Icc t₀ T) := Finset.univ.image r₁ ∪ Finset.univ.image r₂
  let e := F.orderIsoOfFin rfl
  refine ⟨F.card, fun k ↦ (e k).1, fun k ↦ ω₀ (e k).1,
    fun k₁ k₂ hk ↦ e.strictMono hk, fun k ↦ ?_, ?_⟩
  · change (e k).1 ≤ s
    rcases Finset.mem_union.mp (e k).2 with hm₁ | hm₂
    · rcases Finset.mem_image.mp hm₁ with ⟨i, _, hi⟩; rw [← hi]; exact hr₁s i
    · rcases Finset.mem_image.mp hm₂ with ⟨j, _, hj⟩; rw [← hj]; exact hr₂s j
  · ext ω; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h₁, h₂⟩ k ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · rcases Finset.mem_union.mp (e k).2 with hm₁ | hm₂
      · rcases Finset.mem_image.mp hm₁ with ⟨i, _, hi⟩; rw [← hi, h₁ i, hω₁ i]
      · rcases Finset.mem_image.mp hm₂ with ⟨j, _, hj⟩; rw [← hj, h₂ j, hω₂ j]
    · have hi : r₁ i ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have heq := h (e.symm ⟨r₁ i, hi⟩)
      simp only [OrderIso.apply_symm_apply] at heq; exact heq.trans (hω₁ i)
    · have hj : r₂ j ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have heq := h (e.symm ⟨r₂ j, hj⟩)
      simp only [OrderIso.apply_symm_apply] at heq; exact heq.trans (hω₂ j)
private lemma generateFrom_cylSet_eq {S : Type*} [Fintype S]
    {t₀ T : ℝ} (s : Set.Icc t₀ T) :
    MeasurableSpace.generateFrom (CylSet (S := S) s) = pathFiltration S T t₀ s := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro B ⟨m, r, y, _, hrs, rfl⟩
    have heq : {ω : CadlagPath S T t₀ | ∀ k : Fin m, ω (r k) = y k} =
        ⋂ k : Fin m, {ω | ω (r k) = y k} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurable_evalPath_top_of_le (hrs k)
      (show MeasurableSet[⊤] ({y k} : Set S) from trivial)
  · rw [pathFiltration_apply]
    refine iSup₂_le fun r' hr' ↦ ?_
    rintro _ ⟨A, _, rfl⟩
    have heq : (fun ω : CadlagPath S T t₀ ↦ ω r') ⁻¹' A =
        ⋃ y ∈ A, {ω : CadlagPath S T t₀ | ω r' = y} := by
      ext ω; simp
    rw [heq]
    refine A.toFinite.measurableSet_biUnion fun y _ ↦ MeasurableSpace.measurableSet_generateFrom ?_
    exact ⟨1, fun _ ↦ r', fun _ ↦ y, fun a b h ↦ (lt_irrefl _ (Subsingleton.elim a b ▸ h)).elim,
      fun _ ↦ hr', by ext ω; simp⟩
private lemma filtration_transition_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : ℝ → Matrix S S ℝ} (hP : ∀ t, ProbabilityTheory.IsStochasticMatrix (P t))
    (hP_meas : ∀ i j, Measurable (fun t ↦ P t i j))
    {Λ t₀ T : ℝ} (hΛ : 0 ≤ Λ) (i₀ : S) {s t : Set.Icc t₀ T} (hst : s ≤ t)
    {B : Set (CadlagPath S T t₀)} (hB : MeasurableSet[pathFiltration S T t₀ s] B) (j : S) :
    rawPathLaw P Λ t₀ T i₀ (B ∩ {ω | ω t = j}) =
      ∑ k : S, rawPathLaw P Λ t₀ T i₀ (B ∩ {ω | ω s = k}) *
        ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j) := by
  have hs0 : t₀ ≤ s.1 := s.2.1
  have hsT : s.1 ≤ T := s.2.2
  have htT : t.1 ≤ T := t.2.2
  let μ := rawPathLaw P Λ t₀ T i₀
  have hμ_prob : IsProbabilityMeasure μ := ⟨rawPathLaw_univ hP hP_meas hΛ (hs0.trans hsT) i₀⟩
  have hEt : MeasurableSet {ω : CadlagPath S T t₀ | ω t = j} :=
    measurable_evalPath_top t (show MeasurableSet[⊤] ({j} : Set S) from trivial)
  have hEs (k : S) : MeasurableSet {ω : CadlagPath S T t₀ | ω s = k} :=
    measurable_evalPath_top s (show MeasurableSet[⊤] ({k} : Set S) from trivial)
  let sEnd : Set.Icc t₀ s.1 := ⟨s.1, hs0, le_rfl⟩
  let tStart : Set.Icc s.1 T := ⟨t.1, hst, htT⟩
  induction B, hB using MeasurableSpace.induction_on_inter
    (generateFrom_cylSet_eq s).symm (isPiSystem_cylSet s) with
  | empty => simp
  | basic B hB_cyl =>
    rcases hB_cyl with ⟨m, r, y, _, hrs, rfl⟩
    let F₁ : Set (CadlagPath S s.1 t₀) :=
      {ω₁ | ∀ l : Fin m, ω₁ ⟨(r l).1, (r l).2.1, hrs l⟩ = y l}
    have hF₁ : MeasurableSet F₁ := by
      have heq : F₁ = ⋂ l : Fin m, {ω₁ | ω₁ ⟨(r l).1, (r l).2.1, hrs l⟩ = y l} := by
        ext ω₁; simp [F₁]
      rw [heq]; exact MeasurableSet.iInter fun l ↦
        measurable_evalPath_top ⟨(r l).1, (r l).2.1, hrs l⟩
          (show MeasurableSet[⊤] ({y l} : Set S) from trivial)
    let F₂ : Set (CadlagPath S T s.1) := {ω₂ | ω₂ tStart = j}
    have hF₂ : MeasurableSet F₂ := measurable_evalPath_top tStart
      (show MeasurableSet[⊤] ({j} : Set S) from trivial)
    have hB_eq : {ω : CadlagPath S T t₀ | ∀ l : Fin m, ω (r l) = y l} ∩ {ω | ω t = j} =
        {ω | @restrictPath S T t₀ t₀ s.1 le_rfl hsT ω ∈ F₁ ∧
          @restrictPath S T t₀ s.1 T hs0 le_rfl ω ∈ F₂} := by
      ext ω; simp [F₁, F₂, tStart, restrictPath_apply]
    rw [hB_eq, rawPathLaw_split hP hP_meas hΛ hs0 hsT i₀ hF₁ hF₂]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let F₁k : Set (CadlagPath S s.1 t₀) :=
      F₁ ∩ {ω₁ | ω₁ ⟨s.1, Set.right_mem_Icc.mpr hs0⟩ = k}
    have hF₁k : MeasurableSet F₁k :=
      hF₁.inter (measurable_evalPath_top ⟨s.1, Set.right_mem_Icc.mpr hs0⟩
        (show MeasurableSet[⊤] ({k} : Set S) from trivial))
    have hBk_eq : ({ω : CadlagPath S T t₀ | ∀ l : Fin m, ω (r l) = y l} ∩ {ω | ω s = k}) =
        (@restrictPath S T t₀ t₀ s.1 le_rfl hsT) ⁻¹' F₁k := by
      ext ω; simp [F₁k, F₁, restrictPath_apply]
    rw [hBk_eq, rawPathLaw_map_restrictPath hP hP_meas hΛ hs0 hsT i₀ hF₁k,
      rawPathLaw_eval_single hP hP_meas hΛ hst htT k j]
  | compl B hB_m ih =>
    have hB_top : MeasurableSet B := (pathFiltration S T t₀).le s B hB_m
    have hsplit_t : μ {ω | ω t = j} = μ (B ∩ {ω | ω t = j}) + μ (Bᶜ ∩ {ω | ω t = j}) := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          disjoint_compl_right) (hB_top.compl.inter hEt), ← Set.union_inter_distrib_right,
        Set.union_compl_self, Set.univ_inter]
    have hsplit_s (k : S) : μ {ω | ω s = k} =
        μ (B ∩ {ω | ω s = k}) + μ (Bᶜ ∩ {ω | ω s = k}) := by
      rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          disjoint_compl_right) (hB_top.compl.inter (hEs k)), ← Set.union_inter_distrib_right,
        Set.union_compl_self, Set.univ_inter]
    let F₂ : Set (CadlagPath S T s.1) := {ω₂ | ω₂ tStart = j}
    have hF₂ : MeasurableSet F₂ := measurable_evalPath_top tStart
      (show MeasurableSet[⊤] ({j} : Set S) from trivial)
    have huniv_eq : μ {ω | ω t = j} =
        ∑ k : S, μ {ω | ω s = k} * ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j) := by
      have heq_u : {ω : CadlagPath S T t₀ | ω t = j} =
          {ω | @restrictPath S T t₀ t₀ s.1 le_rfl hsT ω ∈
              (Set.univ : Set (CadlagPath S s.1 t₀)) ∧
            @restrictPath S T t₀ s.1 T hs0 le_rfl ω ∈ F₂} := by
        ext ω; simp [F₂, tStart, restrictPath_apply]
      rw [heq_u, show μ _ = rawPathLaw P Λ t₀ T i₀ _ from rfl,
        rawPathLaw_split hP hP_meas hΛ hs0 hsT i₀ MeasurableSet.univ hF₂]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let F₁k : Set (CadlagPath S s.1 t₀) :=
        {ω₁ | ω₁ ⟨s.1, Set.right_mem_Icc.mpr hs0⟩ = k}
      have hF₁k : MeasurableSet F₁k :=
        measurable_evalPath_top ⟨s.1, Set.right_mem_Icc.mpr hs0⟩
          (show MeasurableSet[⊤] ({k} : Set S) from trivial)
      have hk_eq : (Set.univ ∩ F₁k) = F₁k := Set.univ_inter _
      have hpre_k : (@restrictPath S T t₀ t₀ s.1 le_rfl hsT) ⁻¹' F₁k =
          {ω | ω s = k} := by ext ω; simp [F₁k, restrictPath_apply]
      rw [hk_eq, ← rawPathLaw_map_restrictPath hP hP_meas hΛ hs0 hsT i₀ hF₁k, hpre_k]
      dsimp only [F₂, tStart]
      rw [rawPathLaw_eval_single hP hP_meas hΛ hst htT k j]
    have hsum_add : μ (B ∩ {ω | ω t = j}) + μ (Bᶜ ∩ {ω | ω t = j}) =
        μ (B ∩ {ω | ω t = j}) +
          ∑ k : S, μ (Bᶜ ∩ {ω | ω s = k}) *
            ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j) := by
      calc μ (B ∩ {ω | ω t = j}) + μ (Bᶜ ∩ {ω | ω t = j}) = μ {ω | ω t = j} := hsplit_t.symm
        _ = ∑ k : S, (μ (B ∩ {ω | ω s = k}) + μ (Bᶜ ∩ {ω | ω s = k})) *
              ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j) := by
          rw [huniv_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsplit_s k]
        _ = (∑ k : S, μ (B ∩ {ω | ω s = k}) *
              ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j)) +
            (∑ k : S, μ (Bᶜ ∩ {ω | ω s = k}) *
              ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j)) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        _ = _ := by rw [ih]
    change μ (B ∩ {ω | ω t = j}) + μ (Bᶜ ∩ {ω | ω t = j}) =
      μ (B ∩ {ω | ω t = j}) +
        ∑ k : S, μ (Bᶜ ∩ {ω | ω s = k}) *
          ENNReal.ofReal (uniformizedEvolution P Λ s.1 t.1 k j) at hsum_add
    exact (ENNReal.add_right_inj (measure_ne_top μ _)).mp hsum_add
  | iUnion f hdisj hf_m ih =>
    have hf_top (n : ℕ) : MeasurableSet (f n) := (pathFiltration S T t₀).le s (f n) (hf_m n)
    rw [Set.iUnion_inter, measure_iUnion
      (fun m n hmn ↦ (hdisj hmn).mono Set.inter_subset_left Set.inter_subset_left)
      (fun n ↦ (hf_top n).inter hEt)]
    simp_rw [ih, ← tsum_fintype (L := SummationFilter.unconditional _)]
    rw [tsum_comm]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.tsum_mul_right, Set.iUnion_inter, measure_iUnion
      (fun m n hmn ↦ (hdisj hmn).mono Set.inter_subset_left Set.inter_subset_left)
      (fun n ↦ (hf_top n).inter (hEs k))]
/-! ### 2E. Public Uniformized Path Law and Martingale Verification -/
private lemma measurable_joint_clampState_top {S : Type*} [Fintype S]
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (t : Set.Icc t₀ T) :
    let clampT : ℝ → Set.Icc t₀ T := fun r ↦
      ⟨max t₀ (min r t.1), ⟨le_max_left _ _, max_le ht₀T ((min_le_right _ _).trans t.2.2)⟩⟩
    @Measurable (ℝ × CadlagPath S T t₀) S
      (MeasurableSpace.prod inferInstance (pathFiltration S T t₀ t)) ⊤
      (fun p ↦ p.2 (clampT p.1)) := by
  intro clampT
  let clampIic (r : ℝ) : Set.Iic t := ⟨clampT r, max_le t.2.1 (min_le_right r t.1)⟩
  let toReal (i : S) : ℝ := (Fintype.equivFin S i : ℝ)
  let mFilt := pathFiltration S T t₀ t
  let mProd := MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) mFilt
  have hpair : @Measurable (ℝ × CadlagPath S T t₀) (Set.Iic t × CadlagPath S T t₀)
      mProd (Subtype.instMeasurableSpace.prod mFilt) (fun p ↦ (clampIic p.1, p.2)) :=
    @Measurable.prodMk (ℝ × CadlagPath S T t₀) mProd (Set.Iic t) (CadlagPath S T t₀)
      Subtype.instMeasurableSpace mFilt (clampIic ∘ Prod.fst) Prod.snd
      ((Measurable.subtype_mk (Continuous.subtype_mk
        (continuous_const.max (continuous_id.min continuous_const)) _).measurable).comp
        (@measurable_fst ℝ (CadlagPath S T t₀) inferInstance mFilt))
      (@measurable_snd ℝ (CadlagPath S T t₀) inferInstance mFilt)
  have hω_real : @Measurable (ℝ × CadlagPath S T t₀) ℝ mProd inferInstance
      (fun p ↦ toReal (p.2 (clampT p.1))) :=
    (IsFeedbackStrategy.isMemoryStrategy_memoryOfFeedback
      (u := fun (_ : Set.Icc 0 T) (i : S) ↦ toReal i) ht₀₀
      (fun _ ↦ measurable_const) t).comp hpair
  intro A _
  have hpre : (fun p : ℝ × CadlagPath S T t₀ ↦ p.2 (clampT p.1)) ⁻¹' A =
      (fun p : ℝ × CadlagPath S T t₀ ↦ toReal (p.2 (clampT p.1))) ⁻¹' (toReal '' A) := by
    ext p
    simp only [mem_preimage, mem_image, toReal, Nat.cast_inj, Fin.val_inj,
      Equiv.apply_eq_iff_eq, exists_eq_right]
  rw [hpre]
  exact hω_real (Set.toFinite _).isClosed.measurableSet
private lemma measurable_stateIntegral_adapted {S : Type*} [Fintype S]
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) {F : ℝ → S → ℝ}
    (hF_meas : ∀ i : S, Measurable (fun r : ℝ ↦ F r i)) (t : Set.Icc t₀ T) :
    Measurable[pathFiltration S T t₀ t]
      (fun ω : CadlagPath S T t₀ ↦ ∫ r in t₀..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) := by
  classical
  let clampT (r : ℝ) : Set.Icc t₀ T :=
    ⟨max t₀ (min r t.1), ⟨le_max_left _ _, max_le ht₀T ((min_le_right _ _).trans t.2.2)⟩⟩
  rw [show (fun ω : CadlagPath S T t₀ ↦
        ∫ r in t₀..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) =
      fun ω ↦ ∫ r in Set.Ioc t₀ t.1, F r (ω (clampT r)) by
    ext ω; rw [intervalIntegral.integral_of_le t.2.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hrI : r ∈ Set.Icc t₀ T := ⟨hr.1.le, hr.2.trans t.2.2⟩
    have hclT : clampT r = ⟨r, hrI⟩ := by
      ext; simp [clampT, min_eq_left hr.2, max_eq_right hr.1.le]
    rw [hclT, clampToHorizon_of_mem hrI]]
  let mFilt := pathFiltration S T t₀ t
  let mProd := MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) mFilt
  have hω_top := measurable_joint_clampState_top (S := S) ht₀₀ ht₀T t
  have hF_joint : @Measurable (ℝ × CadlagPath S T t₀) ℝ mProd inferInstance
      (fun p ↦ F p.1 (p.2 (clampT p.1))) := by
    rw [show (fun p : ℝ × CadlagPath S T t₀ ↦ F p.1 (p.2 (clampT p.1))) =
        fun p ↦ ∑ i : S, if p.2 (clampT p.1) = i then F p.1 i else 0 by ext p; simp]
    refine Finset.measurable_sum Finset.univ fun i _ ↦
      ((hF_meas i).comp (@measurable_fst ℝ (CadlagPath S T t₀) inferInstance mFilt)).ite
        (hω_top (show MeasurableSet[⊤] ({i} : Set S) from trivial)) measurable_const
  exact (@MeasureTheory.StronglyMeasurable.integral_prod_left' ℝ (CadlagPath S T t₀) ℝ
    inferInstance mFilt (volume.restrict (Set.Ioc t₀ t.1)) _ _ _ _
    (@Measurable.stronglyMeasurable (ℝ × CadlagPath S T t₀) ℝ _ mProd _ _ _ _ _ hF_joint)
    ).measurable
private lemma setIntegral_state_eq_sum {S : Type*} [Fintype S]
    {T t₀ : ℝ} (P : Measure (CadlagPath S T t₀)) [IsProbabilityMeasure P]
    {B : Set (CadlagPath S T t₀)} (_hB : MeasurableSet B) (r : Set.Icc t₀ T) (h : S → ℝ) :
    ∫ ω in B, h (ω r) ∂P = ∑ j : S, (P (B ∩ {ω | ω r = j})).toReal * h j := by
  classical
  have heq : (fun ω : CadlagPath S T t₀ ↦ h (ω r)) =
      fun ω ↦ ∑ j : S, ({ω' : CadlagPath S T t₀ | ω' r = j}).indicator (fun _ ↦ h j) ω := by
    ext ω; simp [Set.indicator]
  rw [heq]
  have hint_j (j : S) : Integrable
      (({ω' : CadlagPath S T t₀ | ω' r = j}).indicator (fun _ ↦ h j)) (P.restrict B) :=
    (integrableOn_const (measure_ne_top (P.restrict B) _)).integrable_indicator
      (measurable_evalPath_top r (show MeasurableSet[⊤] ({j} : Set S) from trivial))
  have hsum_int : ∀ s : Finset S,
      (∫ ω in B, ∑ j ∈ s, ({ω' : CadlagPath S T t₀ | ω' r = j}).indicator (fun _ ↦ h j) ω ∂P) =
      ∑ j ∈ s, (P (B ∩ {ω | ω r = j})).toReal * h j := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_j a) (integrable_finsetSum s fun j _ ↦ hint_j j), ih]
      change ∫ ω in B, ((fun ω' : CadlagPath S T t₀ ↦ ω' r) ⁻¹' {a}).indicator (fun _ ↦ h a) ω ∂P +
          ∑ j ∈ s, (P (B ∩ {ω | ω r = j})).toReal * h j =
        (P (B ∩ {ω' | ω' r = a})).toReal * h a + ∑ j ∈ s, (P (B ∩ {ω | ω r = j})).toReal * h j
      rw [integral_indicator
          (measurable_evalPath_top r (show MeasurableSet[⊤] ({a} : Set S) from trivial)),
        integral_const, Measure.real, Measure.restrict_restrict
          (measurable_evalPath_top r (show MeasurableSet[⊤] ({a} : Set S) from trivial)),
        Measure.restrict_apply_univ, Set.inter_comm, smul_eq_mul]
      rfl
  exact hsum_int Finset.univ
private lemma ac_markovEvolution_entry {S : Type*} [Fintype S] [DecidableEq S]
    {A : ℝ → Matrix S S ℝ} (hA : Matrix.IsLocallyIntegrableGenerator A)
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (k j : S) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Matrix.markovEvolution A s r k j) s t := by
  have hac_mat := (Matrix.absolutelyContinuousOnInterval_markovEvolution hA hs (hst.trans htT)).mono
    (by rw [uIcc_of_le hst, uIcc_of_le (hst.trans htT)]; exact Set.Icc_subset_Icc_right htT)
  have hlip : LipschitzWith 1 (fun M : Matrix S S ℝ ↦ M k j) :=
    LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Matrix.sub_apply]
      have hrow : |(M₁ - M₂) k j| ≤ ∑ j' : S, ((‖(M₁ - M₂) k j'‖₊ : ℝ)) := by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (f := fun j' : S ↦ ‖(M₁ - M₂) k j'‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      refine hrow.trans ?_
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast Finset.le_sup (f := fun i' : S ↦ ∑ j' : S, ‖(M₁ - M₂) i' j'‖₊)
        (Finset.mem_univ k)
  exact hlip.comp_absolutelyContinuousOnInterval hac_mat
/-- Explicit Poisson-uniformized jump-history probability measure $\mathbb{P}^{u, v}_{t_0, i_0}$
on `CadlagPath S T t₀` induced by feedback strategies `u` and `v`
(Section 2, `th39_markov_stopping_e.tex`). -/
noncomputable def generatedProb {S U V : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [MetricSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T t₀ : ℝ) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    (u : Set.Icc (0 : ℝ) T → S → U) (v : Set.Icc (0 : ℝ) T → S → V)
    (i₀ : S) : MeasureTheory.Measure (CadlagPath S T t₀) :=
  rawPathLaw (uniformizedP Q (ht₀₀.trans ht₀T) hData u v)
    (uniformizationRate (ht₀₀.trans ht₀T) hData) t₀ T i₀
/-- The uniformized path law `generatedProb` is a generated probability measure in the sense of
Definition 2.5 (`\label{def:probability}`). -/
theorem isGeneratedProbability_generatedProb {S U V : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] [MetricSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {u : Set.Icc (0 : ℝ) T → S → U} (hu : IsFeedbackStrategy S U T u)
    {v : Set.Icc (0 : ℝ) T → S → V} (hv : IsFeedbackStrategy S V T v) (i₀ : S) :
    IsGeneratedProbability Q T t₀ ht₀T
      (memoryOfFeedback u ht₀₀) (memoryOfFeedback v ht₀₀) i₀
      (generatedProb Q g h T t₀ ht₀₀ ht₀T hData u v i₀) := by
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  let Pmat := uniformizedP Q hT hData u v
  let Λ := uniformizationRate hT hData
  let A := feedbackGenerator Q hT u v
  have hΛ_pos : 0 < Λ := uniformizationRate_pos hT hData
  have hP_stoch : ∀ t, ProbabilityTheory.IsStochasticMatrix (Pmat t) :=
    isStochasticMatrix_uniformizedP hT hData u v
  have hP_meas : ∀ i j, Measurable (fun t ↦ Pmat t i j) :=
    measurable_uniformizedP_entry hT hData hu hv
  have hA_loc : Matrix.IsLocallyIntegrableGenerator A :=
    isLocallyIntegrableGenerator_feedbackGenerator hT hData hu hv
  have hPA : ∀ r ∈ Set.Icc 0 T, ∀ i j, A r i j = Λ * (Pmat r i j - (1 : Matrix S S ℝ) i j) := by
    intro r _ i j
    simp only [Pmat, uniformizedP_def, Matrix.uniformizedChain_apply, add_sub_cancel_left]
    rw [← mul_assoc, mul_inv_cancel₀ hΛ_pos.ne', one_mul]
  let P := generatedProb Q g h T t₀ ht₀₀ ht₀T hData u v i₀
  have hP_prob : MeasureTheory.IsProbabilityMeasure P :=
    ⟨rawPathLaw_univ hP_stoch hP_meas hΛ_pos.le ht₀T i₀⟩
  refine ⟨hP_prob, rawPathLaw_init hP_stoch hP_meas hΛ_pos.le ht₀T i₀, fun φ hφ_ac hφ_const ↦ ?_⟩
  let α := memoryOfFeedback u ht₀₀
  let β := memoryOfFeedback v ht₀₀
  let M := dynkinProcess Q α β φ ht₀T
  have hα : IsMemoryStrategy S U T t₀ α := hu.isMemoryStrategy_memoryOfFeedback ht₀₀
  have hβ : IsMemoryStrategy S V T t₀ β := hv.isMemoryStrategy_memoryOfFeedback ht₀₀
  have hφ_cont : ∀ j : S, Continuous (fun r : ℝ ↦ φ r j) := by
    intro j
    have heq : (fun r : ℝ ↦ φ r j) = fun r : ℝ ↦ φ (clampToHorizon 0 T hT r).1 j := by
      ext r
      rcases le_total r 0 with hr0 | hr0
      · have hcl : clampToHorizon 0 T hT r = ⟨0, Set.left_mem_Icc.mpr hT⟩ := by
          ext; simp [clampToHorizon_def, show min r T ≤ 0 from (min_le_left r T).trans hr0]
        rw [hcl]; exact hφ_const.1 r hr0 j
      · rcases le_total r T with hrT | hrT
        · rw [clampToHorizon_of_mem ⟨hr0, hrT⟩]
        · have hcl : clampToHorizon 0 T hT r = ⟨T, Set.right_mem_Icc.mpr hT⟩ := by
            ext; simp [clampToHorizon_def, min_eq_right hrT, hT]
          rw [hcl]; exact hφ_const.2 r hrT j
    rw [heq]
    exact ((by simpa [uIcc_of_le hT] using (hφ_ac j).continuousOn) :
      ContinuousOn (fun x ↦ φ x j) (Set.Icc 0 T)).comp_continuous
      (continuous_subtype_val.comp (continuous_clampToHorizon 0 T hT))
      fun r ↦ (clampToHorizon 0 T hT r).2
  let F (r : ℝ) (i : S) : ℝ := deriv (fun x ↦ φ x i) r + ∑ j : S, A r i j * φ r j
  have hF_meas (i : S) : Measurable (fun r : ℝ ↦ F r i) :=
    (measurable_deriv _).add (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_feedbackGenerator hT hData hu hv).eval_matrix).mul (hφ_cont j).measurable)
  have hF_eq : ∀ r ∈ Set.Icc t₀ T, ∀ ω : CadlagPath S T t₀,
      dynkinIntegrand Q α β φ ht₀T ω r = F r (ω (clampToHorizon t₀ T ht₀T r)) := by
    intro r hr ω
    have hcl_t₀ : clampToHorizon t₀ T ht₀T r = ⟨r, hr⟩ := clampToHorizon_of_mem hr
    have hcl_0 : clampToHorizon 0 T hT r = ⟨r, ht₀₀.trans hr.1, hr.2⟩ :=
      clampToHorizon_of_mem ⟨ht₀₀.trans hr.1, hr.2⟩
    simp [dynkinIntegrand_apply, F, A, feedbackGenerator_def, α, β, memoryOfFeedback_apply,
      hcl_t₀, hcl_0, max_eq_right (ht₀₀.trans hr.1), min_eq_left hr.2]
  have hM_adapt : MeasureTheory.StronglyAdapted (pathFiltration S T t₀) M := by
    intro t
    have h1 : Measurable[pathFiltration S T t₀ t] (fun ω : CadlagPath S T t₀ ↦ φ t.1 (ω t)) :=
      Measurable.comp (mβ := ⊤) (g := fun i : S ↦ φ t.1 i) (fun _ _ ↦ trivial)
        (measurable_evalPath_top_of_le (le_rfl : t ≤ t))
    have h2_eq : (fun ω : CadlagPath S T t₀ ↦ ∫ r in t₀..t.1, dynkinIntegrand Q α β φ ht₀T ω r) =
        fun ω ↦ ∫ r in t₀..t.1, F r (ω (clampToHorizon t₀ T ht₀T r)) := by
      ext ω; refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le t.2.1] at hr
      exact hF_eq r ⟨hr.1, hr.2.trans t.2.2⟩ ω
    have h2 : Measurable[pathFiltration S T t₀ t]
        (fun ω : CadlagPath S T t₀ ↦ ∫ r in t₀..t.1, dynkinIntegrand Q α β φ ht₀T ω r) := by
      rw [h2_eq]; exact measurable_stateIntegral_adapted ht₀₀ ht₀T hF_meas t
    exact (h1.sub h2).stronglyMeasurable
  obtain ⟨C_M, hCM⟩ := abs_dynkinProcess_le ht₀₀ ht₀T hData hα hβ hφ_ac
  have hM_int (t : Set.Icc t₀ T) : Integrable (M t) P :=
    Integrable.of_bound ((hM_adapt t).mono ((pathFiltration S T t₀).le t)).aestronglyMeasurable C_M
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hCM t ω)
  refine ⟨hM_adapt, fun s t hst ↦ ?_⟩
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration S T t₀).le s)
    (hM_int t) (fun B hB _ ↦ (hM_int s).integrableOn) (fun B hB _ ↦ ?_)
    (hM_adapt s).aestronglyMeasurable).symm
  have hB_top : MeasurableSet B := (pathFiltration S T t₀).le s B hB
  have hsub_s : Set.uIcc t₀ s.1 ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le s.2.1, uIcc_of_le ht₀T]; exact Set.Icc_subset_Icc le_rfl s.2.2
  have hsub_ts : Set.uIcc s.1 t.1 ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le (Subtype.coe_le_coe.mpr hst), uIcc_of_le ht₀T]
    exact Set.Icc_subset_Icc s.2.1 t.2.2
  have hdiff_ω (ω : CadlagPath S T t₀) :
      M t ω - M s ω =
        (φ t.1 (ω t) - φ s.1 (ω s)) -
          ∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r)) := by
    have hint_all := intervalIntegrable_dynkinIntegrand ht₀₀ ht₀T hData hα hβ hφ_ac ω
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set hsub_s) (hint_all.mono_set hsub_ts)
    have hcongr : ∫ r in s.1..t.1, dynkinIntegrand Q α β φ ht₀T ω r =
        ∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r)) :=
      intervalIntegral.integral_congr fun r hr ↦ hF_eq r (uIcc_of_le ht₀T ▸ hsub_ts hr) ω
    dsimp only [M]
    rw [dynkinProcess_apply, dynkinProcess_apply]
    change (φ t.1 (ω t) - ∫ r in t₀..t.1, dynkinIntegrand Q α β φ ht₀T ω r) -
      (φ s.1 (ω s) - ∫ r in t₀..s.1, dynkinIntegrand Q α β φ ht₀T ω r) = _
    rw [← hadj, hcongr]; ring
  obtain ⟨M_Q, hMQ0, hMQ⟩ := exists_bound_Q hT hData
  obtain ⟨M_φ, _, hMφ⟩ := exists_bound_phi hT hφ_ac
  have h_end_int (r : Set.Icc t₀ T) : IntegrableOn (fun ω : CadlagPath S T t₀ ↦ φ r.1 (ω r)) B P :=
    (integrableOn_const (C := M_φ) (hs := measure_ne_top P B)).mono'
      ((Measurable.comp (mβ := ⊤) (g := fun i : S ↦ φ r.1 i) (fun _ _ ↦ trivial)
        (measurable_evalPath_top r)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hMφ r.1 ⟨ht₀₀.trans r.2.1, r.2.2⟩ (ω r))
  let B_dom (r : ℝ) : ℝ := (∑ i : S, |deriv (fun x ↦ φ x i) r|) + (Fintype.card S : ℝ) * M_Q * M_φ
  have hB_dom_int : IntegrableOn B_dom (Set.Icc s.1 t.1) := by
    have hD : IntegrableOn (fun r ↦ ∑ i : S, |deriv (fun x ↦ φ x i) r|) (Set.Icc s.1 t.1) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
          (hφ_ac i).intervalIntegrable_deriv).mono_set
          (Set.Icc_subset_Icc (ht₀₀.trans s.2.1) t.2.2)).norm
    exact hD.add (integrableOn_const measure_Icc_lt_top.ne)
  have hF_dom (r : ℝ) (hr : r ∈ Set.Icc s.1 t.1) (i : S) : |F r i| ≤ B_dom r := by
    have hr0 : r ∈ Set.Icc 0 T := ⟨(ht₀₀.trans s.2.1).trans hr.1, hr.2.trans t.2.2⟩
    refine (abs_add_le _ _).trans (add_le_add
      (Finset.single_le_sum (f := fun j : S ↦ |deriv (fun x ↦ φ x j) r|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : S ↦ M_Q * M_φ) fun j _ ↦ by
          dsimp only [A]; rw [feedbackGenerator_def, clampToHorizon_of_mem hr0, abs_mul]
          exact mul_le_mul (hMQ r hr0 _ _ i j) (hMφ r hr0 j) (abs_nonneg _) hMQ0
          ).trans_eq (by simp [mul_assoc]))))
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀T⟩
  have h_joint_int : Integrable (fun p : CadlagPath S T t₀ × ℝ ↦
      F p.2 (p.1 (clampToHorizon t₀ T ht₀T p.2)))
      ((P.restrict B).prod (volume.restrict (Set.Ioc s.1 t.1))) := by
    have hω_top : @Measurable (CadlagPath S T t₀ × ℝ) S
        (MeasurableSpace.prod inferInstance inferInstance) ⊤
        (fun p ↦ p.1 (clampToHorizon t₀ T ht₀T p.2)) := by
      have heq_cl : (fun p : CadlagPath S T t₀ × ℝ ↦ p.1 (clampToHorizon t₀ T ht₀T p.2)) =
          fun p ↦ p.1 ⟨max t₀ (min p.2 tT.1),
            ⟨le_max_left _ _, max_le ht₀T ((min_le_right _ _).trans tT.2.2)⟩⟩ := rfl
      rw [heq_cl]
      exact ((measurable_joint_clampState_top ht₀₀ ht₀T tT).comp measurable_swap).mono
        (MeasurableSpace.prod_mono ((pathFiltration S T t₀).le tT) le_rfl) le_rfl
    have hmeas_prod : Measurable (fun p : CadlagPath S T t₀ × ℝ ↦
        F p.2 (p.1 (clampToHorizon t₀ T ht₀T p.2))) := by
      rw [show (fun p : CadlagPath S T t₀ × ℝ ↦ F p.2 (p.1 (clampToHorizon t₀ T ht₀T p.2))) =
          fun p ↦ ∑ i : S, if p.1 (clampToHorizon t₀ T ht₀T p.2) = i then F p.2 i else 0 by
        ext p; simp]
      refine Finset.measurable_sum Finset.univ fun i _ ↦
        ((hF_meas i).comp measurable_snd).ite
          (hω_top (show MeasurableSet[⊤] ({i} : Set S) from trivial)) measurable_const
    have hdom_snd : Integrable (fun p : CadlagPath S T t₀ × ℝ ↦ B_dom p.2)
        ((P.restrict B).prod (volume.restrict (Set.Ioc s.1 t.1))) :=
      (hB_dom_int.mono_set Set.Ioc_subset_Icc_self).comp_snd (P.restrict B)
    have hB_dom_meas : Measurable B_dom := by
      dsimp only [B_dom]
      exact (Finset.measurable_sum (Finset.univ : Finset S) fun i _ ↦
        (measurable_deriv (fun x : ℝ ↦ φ x i)).norm).add measurable_const
    have hae_le : ∀ᵐ p ∂((P.restrict B).prod (volume.restrict (Set.Ioc s.1 t.1))),
        |F p.2 (p.1 (clampToHorizon t₀ T ht₀T p.2))| ≤ B_dom p.2 := by
      simp_rw [← Real.norm_eq_abs]
      refine (MeasureTheory.Measure.ae_prod_iff_ae_ae
        (p := fun p : CadlagPath S T t₀ × ℝ ↦
          ‖F p.2 (p.1 (clampToHorizon t₀ T ht₀T p.2))‖ ≤ B_dom p.2)
        (measurableSet_le (Measurable.norm hmeas_prod) (hB_dom_meas.comp measurable_snd))).mpr ?_
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hF_dom r ⟨hr.1.le, hr.2⟩ _
    refine hdom_snd.mono' hmeas_prod.aestronglyMeasurable ?_
    filter_upwards [hae_le] with p hp; rw [Real.norm_eq_abs]; exact hp
  have hfubini : ∫ ω in B, (∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) ∂P =
      ∫ r in s.1..t.1, ∫ ω in B, F r (ω (clampToHorizon t₀ T ht₀T r)) ∂P := by
    simp_rw [intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr hst)]
    exact MeasureTheory.integral_integral_swap h_joint_int
  have hev_eqOn : Set.EqOn (uniformizedEvolution Pmat Λ s.1)
      (Matrix.markovEvolution A s.1) (Set.Icc s.1 T) :=
    uniformizedEvolution_eq_markovEvolution hA_loc hP_stoch hP_meas hΛ_pos
      (ht₀₀.trans s.2.1) s.2.2
      (fun u hu ↦ hPA u ⟨(ht₀₀.trans s.2.1).trans hu.1, hu.2⟩)
  have hinner_r (r : ℝ) (hr : r ∈ Set.Icc s.1 t.1) :
      ∫ ω in B, F r (ω (clampToHorizon t₀ T ht₀T r)) ∂P =
        ∑ k : S, (P (B ∩ {ω | ω s = k})).toReal *
          ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i := by
    let rI : Set.Icc t₀ T := ⟨r, s.2.1.trans hr.1, hr.2.trans t.2.2⟩
    have hsrI : s ≤ rI := hr.1
    have hcl : clampToHorizon t₀ T ht₀T r = rI := clampToHorizon_of_mem rI.2
    simp_rw [hcl]
    rw [setIntegral_state_eq_sum P hB_top rI (F r)]
    have htrans (i : S) : (P (B ∩ {ω | ω rI = i})).toReal =
        ∑ k : S, (P (B ∩ {ω | ω s = k})).toReal * Matrix.markovEvolution A s.1 r k i := by
      have htr := filtration_transition_eq hP_stoch hP_meas hΛ_pos.le i₀ hsrI hB i
      change P (B ∩ {ω | ω rI = i}) =
        ∑ k : S, P (B ∩ {ω | ω s = k}) * ENNReal.ofReal (uniformizedEvolution Pmat Λ s.1 r k i)
        at htr
      rw [htr, ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
        ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hev_k := congrFun (congrFun (hev_eqOn ⟨hr.1, hr.2.trans t.2.2⟩) k) i
      rw [ENNReal.toReal_mul, hev_k, ENNReal.toReal_ofReal
        ((Matrix.isStochasticMatrix_markovEvolution hA_loc (ht₀₀.trans s.2.1) hr.1).nonneg k i)]
    simp_rw [htrans, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hftc (k : S) :
      (∫ r in s.1..t.1, ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i) =
        (∑ j : S, Matrix.markovEvolution A s.1 t.1 k j * φ t.1 j) - φ s.1 k := by
    let gk : ℝ → ℝ := fun r ↦ ∑ j ∈ Finset.univ, Matrix.markovEvolution A s.1 r k j * φ r j
    have hgk_ac : AbsolutelyContinuousOnInterval gk s.1 t.1 := by
      have hac_sub : ∀ s_fin : Finset S,
          AbsolutelyContinuousOnInterval
            (fun r ↦ ∑ j ∈ s_fin, Matrix.markovEvolution A s.1 r k j * φ r j) s.1 t.1 := by
        intro s_fin
        induction s_fin using Finset.induction_on with
        | empty =>
          have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = (fun r ↦ φ r i₀) - (fun r ↦ φ r i₀) := by ext; simp
          have hφ0 : AbsolutelyContinuousOnInterval (fun r ↦ φ r i₀) s.1 t.1 :=
            (hφ_ac i₀).mono (by
              simp only [Set.uIcc_of_le hT, Set.uIcc_of_le (Subtype.coe_le_coe.mpr hst)]
              exact Set.Icc_subset_Icc (ht₀₀.trans s.2.1) t.2.2)
          simpa [h0] using hφ0.sub hφ0
        | insert a s' ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((ac_markovEvolution_entry hA_loc (ht₀₀.trans s.2.1)
            (Subtype.coe_le_coe.mpr hst) t.2.2 k a).mul
            ((hφ_ac a).mono (by
              simp only [Set.uIcc_of_le hT, Set.uIcc_of_le (Subtype.coe_le_coe.mpr hst)]
              exact Set.Icc_subset_Icc (ht₀₀.trans s.2.1) t.2.2))).add ih
      exact hac_sub Finset.univ
    have hae_deriv : ∀ᵐ r ∂volume.restrict (Set.Ioc s.1 t.1),
        deriv gk r = ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i := by
      have hae_P := Matrix.ae_hasDerivAt_markovEvolution hA_loc (ht₀₀.trans s.2.1)
        (Subtype.coe_le_coe.mpr hst)
      have hae_φ : ∀ᵐ r ∂volume, ∀ j : S, r ∈ Set.uIcc 0 T →
          DifferentiableAt ℝ (fun x ↦ φ x j) r :=
        ae_all_iff.mpr fun j ↦ (hφ_ac j).ae_differentiableAt
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae_P,
        ae_restrict_of_ae hae_φ] with r hr hP_d hφ_d
      have hr0T : r ∈ Set.uIcc 0 T :=
        Set.uIcc_of_le hT ▸ ⟨(ht₀₀.trans s.2.1).trans hr.1.le, hr.2.trans t.2.2⟩
      have hterm_d (j : S) : HasDerivAt (fun x ↦ Matrix.markovEvolution A s.1 x k j * φ x j)
          ((Matrix.markovEvolution A s.1 r * A r) k j * φ r j +
            Matrix.markovEvolution A s.1 r k j * deriv (fun x ↦ φ x j) r) r := by
        let evCLM : Matrix S S ℝ →L[ℝ] ℝ :=
          { toFun := fun M ↦ M k j, map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl, cont := continuous_apply_apply k j }
        have hPj : HasDerivAt (fun x ↦ Matrix.markovEvolution A s.1 x k j)
            ((Matrix.markovEvolution A s.1 r * A r) k j) r :=
          evCLM.hasFDerivAt.comp_hasDerivAt r hP_d
        exact hPj.mul (hφ_d j hr0T).hasDerivAt
      have hsum_d : HasDerivAt gk
          (∑ j : S, ((Matrix.markovEvolution A s.1 r * A r) k j * φ r j +
            Matrix.markovEvolution A s.1 r k j * deriv (fun x ↦ φ x j) r)) r := by
        convert HasDerivAt.sum fun j _ ↦ hterm_d j using 1
        ext x; simp [gk]
      rw [hsum_d.deriv]
      simp only [F, Matrix.mul_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [add_comm]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hgk_s : gk s.1 = φ s.1 k := by
      simp [gk, Matrix.markovEvolution_self, Matrix.one_apply]
    rw [← hgk_s, ← hgk_ac.integral_deriv_eq_sub,
      intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr hst),
      intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr hst)]
    exact integral_congr_ae (hae_deriv.mono fun _ h ↦ h.symm)
  have hint_rhs : (∫ r in s.1..t.1, ∫ ω in B, F r (ω (clampToHorizon t₀ T ht₀T r)) ∂P) =
      (∫ ω in B, φ t.1 (ω t) ∂P) - (∫ ω in B, φ s.1 (ω s) ∂P) := by
    have hcongr_r : (∫ r in s.1..t.1, ∫ ω in B, F r (ω (clampToHorizon t₀ T ht₀T r)) ∂P) =
        ∫ r in s.1..t.1, ∑ k : S, (P (B ∩ {ω | ω s = k})).toReal *
          ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i :=
      intervalIntegral.integral_congr fun r hr ↦
        hinner_r r (uIcc_of_le (Subtype.coe_le_coe.mpr hst) ▸ hr)
    have hint_k (k : S) : IntervalIntegrable
        (fun r ↦ ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i) volume s.1 t.1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Subtype.coe_le_coe.mpr hst)]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hU_cont : ContinuousOn (fun r ↦ Matrix.markovEvolution A s.1 r k i) (Set.Icc s.1 t.1) :=
        (continuous_apply_apply k i).comp_continuousOn
          (Matrix.continuousOn_markovEvolution hA_loc (ht₀₀.trans s.2.1)
            (Subtype.coe_le_coe.mpr hst))
      refine hB_dom_int.mono'
        ((hU_cont.aestronglyMeasurable measurableSet_Icc).mul (hF_meas i).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hst_r := Matrix.isStochasticMatrix_markovEvolution hA_loc (ht₀₀.trans s.2.1) hr.1
      have hle1 : |Matrix.markovEvolution A s.1 r k i| ≤ 1 := by
        rw [abs_of_nonneg (hst_r.nonneg k i)]
        calc Matrix.markovEvolution A s.1 r k i
          _ ≤ ∑ j : S, Matrix.markovEvolution A s.1 r k j :=
            Finset.single_le_sum (fun j _ ↦ hst_r.nonneg k j) (Finset.mem_univ i)
          _ = 1 := hst_r.row_sum k
      rw [Real.norm_eq_abs, abs_mul]
      exact ((mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)).trans_eq (one_mul _)).trans
        (hF_dom r hr i)
    have hsum_int : (∫ r in s.1..t.1, ∑ k : S, (P (B ∩ {ω | ω s = k})).toReal *
          ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i) =
        ∑ k : S, (P (B ∩ {ω | ω s = k})).toReal *
          ∫ r in s.1..t.1, ∑ i : S, Matrix.markovEvolution A s.1 r k i * F r i := by
      rw [intervalIntegral.integral_finsetSum (fun k _ ↦ (hint_k k).const_mul _)]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hcongr_r, hsum_int]
    simp_rw [hftc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_t_term : (∑ j : S, ∑ k : S,
          (P (B ∩ {ω | ω s = k})).toReal * (Matrix.markovEvolution A s.1 t.1 k j * φ t.1 j)) =
        ∫ ω in B, φ t.1 (ω t) ∂P := by
      rw [setIntegral_state_eq_sum P hB_top t (φ t.1)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htr := filtration_transition_eq hP_stoch hP_meas hΛ_pos.le i₀ hst hB j
      change P (B ∩ {ω | ω t = j}) =
        ∑ k : S, P (B ∩ {ω | ω s = k}) * ENNReal.ofReal (uniformizedEvolution Pmat Λ s.1 t.1 k j)
        at htr
      rw [htr, ENNReal.toReal_sum (fun k _ ↦ ENNReal.mul_ne_top (measure_ne_top P _)
        ENNReal.ofReal_ne_top), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hev_k := congrFun (congrFun (hev_eqOn ⟨Subtype.coe_le_coe.mpr hst, t.2.2⟩) k) j
      rw [ENNReal.toReal_mul, hev_k, ENNReal.toReal_ofReal
        ((Matrix.isStochasticMatrix_markovEvolution hA_loc (ht₀₀.trans s.2.1)
          (Subtype.coe_le_coe.mpr hst)).nonneg k j)]
      ring
    have h_s_term : (∑ k : S, (P (B ∩ {ω | ω s = k})).toReal * φ s.1 k) =
        ∫ ω in B, φ s.1 (ω s) ∂P :=
      (setIntegral_state_eq_sum P hB_top s (φ s.1)).symm
    rw [h_t_term, h_s_term]
  have h_inner_int : IntegrableOn
      (fun ω : CadlagPath S T t₀ ↦ ∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) B P := by
    have heq_f : (fun ω : CadlagPath S T t₀ ↦
          ∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) =
        fun ω ↦ ∫ r in Set.Ioc s.1 t.1, F r (ω (clampToHorizon t₀ T ht₀T r)) := by
      ext ω; exact intervalIntegral.integral_of_le (Subtype.coe_le_coe.mpr hst)
    rw [IntegrableOn, heq_f]
    exact h_joint_int.integral_prod_left
  have h_sub_lhs : (∫ ω in B, M t ω ∂P) - ∫ ω in B, M s ω ∂P =
      ∫ ω in B, (M t ω - M s ω) ∂P :=
    (integral_sub (hM_int t).integrableOn (hM_int s).integrableOn).symm
  have h_sub_rhs : ∫ ω in B, (M t ω - M s ω) ∂P =
      ((∫ ω in B, φ t.1 (ω t) ∂P) - ∫ ω in B, φ s.1 (ω s) ∂P) -
        ∫ ω in B, (∫ r in s.1..t.1, F r (ω (clampToHorizon t₀ T ht₀T r))) ∂P := by
    simp_rw [hdiff_ω]
    have hsub1 := integral_sub ((h_end_int t).sub (h_end_int s)) h_inner_int
    have hsub2 := integral_sub (h_end_int t) (h_end_int s)
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2]
  linarith [h_sub_lhs, h_sub_rhs, hfubini, hint_rhs]
end UniformizedPathLaw
end Papers.arxiv_2208_03701
