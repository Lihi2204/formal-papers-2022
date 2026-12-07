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

public import Papers.arxiv_2202_01806.CentralMechanism
public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Centralized Mechanism Under Uniform Product Marginals

Formalization of the uniform-prior probability laws for the centralized count-query mechanism from
`arXiv:2202.01806v2` (Section IV.B, Corollary 2):

- `matchCount`: number of users agreeing with the reference sequence on
  $\mathcal{L} \cap \mathcal{S}$.
- `overlapMismatchProb_uniform_eq`: $\mathcal{E} = 1 - |\mathcal{X}|^{-|\mathcal{L} \cap
  \mathcal{S}|}$.
- `sensitiveMatrixPMF_uniform_ne_zero`: full support of the sensitive matrix under uniform i.i.d.
  marginals.
- `toReal_aggAnsPMF_uniform_eq_binomial`:
  $A \sim \mathrm{Bin}(K, |\mathcal{X}|^{-|\mathcal{L}|})$.
- `centralCondProb_uniform_eq_binomial`: conditional binomial law
  $A \mid \mathbf{X}_{\mathcal{S}} = x_{\mathcal{S}} \sim
  \mathrm{Bin}(\mathrm{matchCount}(x_{\mathcal{S}}), |\mathcal{X}|^{-|\bar{\mathcal{L}}|})$.

## Source correspondence

- `main.tex`: Section IV-B, Corollary 2 (`main.tex:546-549`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Uniform Product Marginals and Binomial Laws -/

section UniformAndBinomial

variable {K N : ℕ} {𝒳 : Type*}

/-- Inverse alphabet power `(|𝒳| ^ m)⁻¹` lies in `[0, 1]` whenever `𝒳` is finite and
nonempty. -/
lemma inv_card_pow_mem_Icc [Fintype 𝒳] [Nonempty 𝒳] (m : ℕ) :
    ((Fintype.card 𝒳 : ℝ) ^ m)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ (Fintype.card 𝒳 : ℝ) ^ m :=
    one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ h1⟩

/-- Number of users $k \in \mathrm{Fin}\,K$ whose sensitive subsequence $x_{\mathcal{S}}^{(k)}$
agrees with the reference sequence $v_{\mathcal{L}}$ on the overlap
$\mathcal{L} \cap \mathcal{S}$. -/
def matchCount [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (xS : Fin K → (S → 𝒳)) : ℕ :=
  (Finset.univ.filter fun k : Fin K ↦
    (fun i : overlapLocs L S ↦ xS k ⟨i.1, (mem_overlapLocs.mp i.2).2⟩) =
      restrictRefOverlap L S v).card

/-- Definitional unfolding of `matchCount`. -/
lemma matchCount_def [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (xS : Fin K → (S → 𝒳)) :
    matchCount L S v xS =
      (Finset.univ.filter fun k : Fin K ↦
        (fun i : overlapLocs L S ↦ xS k ⟨i.1, (mem_overlapLocs.mp i.2).2⟩) =
          restrictRefOverlap L S v).card := by rfl

/-- `matchCount` never exceeds the total number of users `K`. -/
lemma matchCount_le [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (xS : Fin K → (S → 𝒳)) :
    matchCount L S v xS ≤ K := by
  rw [matchCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K)

private lemma toReal_prodPMF_uniform [Fintype 𝒳] [Nonempty 𝒳] (x : Fin N → 𝒳) :
    (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳) x).toReal =
      ((Fintype.card 𝒳 : ℝ) ^ N)⁻¹ := by
  rw [toReal_prodPMF_apply]
  simp [PMF.uniformFintype_apply]

private def splitSubtypeEquiv (I : Finset (Fin N)) (𝒳 : Type*) :
    (Fin N → 𝒳) ≃ (I → 𝒳) × ({i : Fin N // i ∉ I} → 𝒳) where
  toFun x := (I.restrict x, fun i ↦ x i.1)
  invFun p i := if h : i ∈ I then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by funext i; by_cases h : i ∈ I <;> simp [h]
  right_inv p := by ext ⟨i, hi⟩ <;> simp [hi]

private lemma blockProb_uniform [Fintype 𝒳] [Nonempty 𝒳] (I : Finset (Fin N)) (u : I → 𝒳) :
    blockProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) I u =
      ((Fintype.card 𝒳 : ℝ) ^ I.card)⁻¹ := by
  classical
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  have hP0 : ∀ x, (P0 x).toReal = ((Fintype.card 𝒳 : ℝ) ^ N)⁻¹ := toReal_prodPMF_uniform
  have hsum :
      blockProb P0 I u =
        ∑ x : Fin N → 𝒳, if I.restrict x = u then (P0 x).toReal else 0 := by
    rw [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : I.restrict x = u
    · simp [← hx]
    · simp [hx, Ne.symm hx]
  rw [hsum, ← (splitSubtypeEquiv I 𝒳).symm.sum_comp, Fintype.sum_prod_type]
  have hfst : ∀ (u' : I → 𝒳) (w : {i : Fin N // i ∉ I} → 𝒳),
      I.restrict ((splitSubtypeEquiv I 𝒳).symm (u', w)) = u' := fun u' w ↦ by
    ext ⟨i, hi⟩; simp [splitSubtypeEquiv, hi]
  rw [Finset.sum_eq_single u]
  · simp_rw [hfst, ite_true, hP0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hcard_pos : (0 : ℝ) < Fintype.card 𝒳 := Nat.cast_pos.mpr Fintype.card_pos
    have hI : I.card ≤ N := I.card_le_univ.trans_eq (Fintype.card_fin N)
    rw [Nat.cast_pow, pow_sub₀ (Fintype.card 𝒳 : ℝ) hcard_pos.ne' hI, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero N hcard_pos.ne'), one_mul]
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun w _ ↦ by simp [hfst, hu']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma toReal_jointMarginalPMF_uniform_of_disjoint [Fintype 𝒳] [Nonempty 𝒳]
    {I J : Finset (Fin N)} (hIJ : Disjoint I J) (u : I → 𝒳) (w : J → 𝒳) :
    (jointMarginalPMF (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) I J (u, w)).toReal =
      ((Fintype.card 𝒳 : ℝ) ^ I.card)⁻¹ * ((Fintype.card 𝒳 : ℝ) ^ J.card)⁻¹ := by
  classical
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let uv : ↥(I ∪ J) → 𝒳 := fun i ↦
    if h : i.1 ∈ I then u ⟨i.1, h⟩ else w ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
  have hiff : ∀ x : Fin N → 𝒳,
      (I.restrict x = u ∧ J.restrict x = w) ↔ (I ∪ J).restrict x = uv := fun x ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      ext ⟨i, hi⟩
      simp only [Finset.restrict_def, uv]
      split_ifs with h
      · exact congrFun h1 ⟨i, h⟩
      · exact congrFun h2 ⟨i, (Finset.mem_union.mp hi).resolve_left h⟩
    · intro h
      refine ⟨funext fun ⟨i, hi⟩ ↦ ?_, funext fun ⟨j, hj⟩ ↦ ?_⟩
      · have h' := congrFun h ⟨i, Finset.mem_union_left J hi⟩
        simpa [Finset.restrict_def, uv, hi] using h'
      · have hjI : j ∉ I := Finset.disjoint_right.mp hIJ hj
        have h' := congrFun h ⟨j, Finset.mem_union_right I hj⟩
        simpa [Finset.restrict_def, uv, hjI] using h'
  have hj :
      (jointMarginalPMF P0 I J (u, w)).toReal =
        ∑ x : Fin N → 𝒳, if I.restrict x = u ∧ J.restrict x = w then (P0 x).toReal else 0 := by
    rw [jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : I.restrict x = u ∧ J.restrict x = w
    · have heq : (u, w) = (I.restrict x, J.restrict x) := Prod.ext h.1.symm h.2.symm
      simp [h, heq]
    · have hne : (u, w) ≠ (I.restrict x, J.restrict x) :=
        fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      simp [h, hne]
  have hm :
      blockProb P0 (I ∪ J) uv =
        ∑ x : Fin N → 𝒳, if (I ∪ J).restrict x = uv then (P0 x).toReal else 0 := by
    rw [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : (I ∪ J).restrict x = uv
    · simp [← hx]
    · simp [hx, Ne.symm hx]
  have heq_sum :
      (jointMarginalPMF P0 I J (u, w)).toReal = blockProb P0 (I ∪ J) uv := by
    rw [hj, hm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [hiff x]
  rw [heq_sum, blockProb_uniform, Finset.card_union_of_disjoint hIJ, pow_add, mul_inv]

/-- Exact overlap mismatch probability $\mathcal{E} = 1 - |\mathcal{X}|^{-|\mathcal{L} \cap
\mathcal{S}|}$ under the uniform product prior. -/
theorem overlapMismatchProb_uniform_eq [Fintype 𝒳] [Nonempty 𝒳] (L S : Finset (Fin N))
    (v : L → 𝒳) :
    overlapMismatchProb (prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v =
      1 - ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by
  rw [overlapMismatchProb_def, blockProb_uniform]

private lemma toReal_sensitiveMatrixPMF_uniform [Fintype 𝒳] [Nonempty 𝒳]
    (S : Finset (Fin N)) (xS : Fin K → (S → 𝒳)) :
    (sensitiveMatrixPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) S
        xS).toReal =
      (((Fintype.card 𝒳 : ℝ) ^ S.card)⁻¹) ^ K := by
  classical
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  rw [toReal_sensitiveMatrixPMF_apply]
  have hprod :
      (∑ X : Fin K → (Fin N → 𝒳),
          if sensitiveMatrix S X = xS then (datasetPMF (fun _ ↦ P0) X).toReal else 0) =
        ∑ X : Fin K → (Fin N → 𝒳),
          ∏ k : Fin K, if S.restrict (X k) = xS k then (P0 (X k)).toReal else 0 := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : sensitiveMatrix S X = xS
    · have hk : ∀ k : Fin K, S.restrict (X k) = xS k := fun k ↦ by
        rw [← congrFun hX k]; simp [sensitiveMatrix_def]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hX hn, toReal_datasetPMF_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [hk k]
    · have hnk : ¬ ∀ k : Fin K, S.restrict (X k) = xS k := fun hk ↦
        hX (by rw [sensitiveMatrix_def]; exact funext hk)
      obtain ⟨k0, hk0⟩ := not_forall.mp hnk
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hX]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
  have hprod_sum :
      (∏ k : Fin K, ∑ x : Fin N → 𝒳, if S.restrict x = xS k then (P0 x).toReal else 0) =
        ∑ X : Fin K → (Fin N → 𝒳),
          ∏ k : Fin K, if S.restrict (X k) = xS k then (P0 (X k)).toReal else 0 := by
    rw [Fintype.prod_sum]
  rw [hprod, ← hprod_sum]
  have hfac : ∀ k : Fin K,
      (∑ x : Fin N → 𝒳, if S.restrict x = xS k then (P0 x).toReal else 0) =
        ((Fintype.card 𝒳 : ℝ) ^ S.card)⁻¹ := fun k ↦ by
    have hblk : blockProb P0 S (xS k) = ((Fintype.card 𝒳 : ℝ) ^ S.card)⁻¹ :=
      blockProb_uniform (𝒳 := 𝒳) S (xS k)
    rw [← hblk, blockProb_def, marginalPMF_def, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : S.restrict x = xS k
    · simp [← hx]
    · simp [hx, Ne.symm hx]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Under the uniform i.i.d. prior, `sensitiveMatrixPMF` never vanishes. -/
theorem sensitiveMatrixPMF_uniform_ne_zero [Fintype 𝒳] [Nonempty 𝒳]
    (S : Finset (Fin N)) (xS : Fin K → (S → 𝒳)) :
    sensitiveMatrixPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) S
        xS ≠ 0 := by
  intro h0
  have htr : (sensitiveMatrixPMF
      (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) S xS).toReal = 0 := by
    simp [h0]
  rw [toReal_sensitiveMatrixPMF_uniform] at htr
  have hpos : (0 : ℝ) < (((Fintype.card 𝒳 : ℝ) ^ S.card)⁻¹) ^ K := by positivity
  linarith

private lemma sum_filter_count_prod {α : Type*} [Fintype α]
    (f : Fin K → α → ℝ) (g : Fin K → α → Bool) (m : ℕ) :
    (∑ X : Fin K → α with (∑ k : Fin K, if g k (X k) then (1 : ℕ) else 0) = m,
        ∏ k : Fin K, f k (X k)) =
      ∑ T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K)),
        ∏ k : Fin K, ∑ x : α with g k x = decide (k ∈ T), f k x := by
  classical
  let Tset : (Fin K → α) → Finset (Fin K) :=
    fun X ↦ Finset.univ.filter fun k : Fin K ↦ g k (X k) = true
  have hT_card : ∀ X : Fin K → α,
      (Tset X).card = ∑ k : Fin K, if g k (X k) then (1 : ℕ) else 0 := fun X ↦ by
    dsimp only [Tset]
    rw [Finset.card_filter]
  have hT_eq : ∀ (X : Fin K → α) (T : Finset (Fin K)),
      (∀ k : Fin K, g k (X k) = decide (k ∈ T)) ↔ Tset X = T := fun X T ↦ by
    simp only [Finset.ext_iff, Tset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h k
      rw [h k, decide_eq_true_eq]
    · intro h k
      apply Bool.eq_iff_iff.mpr
      rw [h k, decide_eq_true_eq]
  have hrhs_expand : ∀ T : Finset (Fin K),
      (∏ k : Fin K, ∑ x : α with g k x = decide (k ∈ T), f k x) =
        ∑ X : Fin K → α, if Tset X = T then ∏ k : Fin K, f k (X k) else 0 := fun T ↦ by
    have h1 : ∀ k : Fin K,
        (∑ x : α with g k x = decide (k ∈ T), f k x) =
          ∑ x : α, if g k x = decide (k ∈ T) then f k x else 0 := fun k ↦ by
      rw [Finset.sum_filter]
    simp_rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hXT : Tset X = T
    · have hk : ∀ k, g k (X k) = decide (k ∈ T) := (hT_eq X T).mpr hXT
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hXT hn]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [hk k]
    · have hnk : ¬ ∀ k, g k (X k) = decide (k ∈ T) := fun hk ↦ hXT ((hT_eq X T).mp hk)
      obtain ⟨k0, hk0⟩ := not_forall.mp hnk
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hXT]
      exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
  simp_rw [hrhs_expand]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← hT_card X]
  by_cases hcard : (Tset X).card = m
  · have hmem : Tset X ∈ Finset.powersetCard m (Finset.univ : Finset (Fin K)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcard hn, Finset.sum_eq_single (Tset X)]
    · simp
    · intro T _ hT; simp [Ne.symm hT]
    · intro h; exact absurd hmem h
  · have hnmem : Tset X ∉ Finset.powersetCard m (Finset.univ : Finset (Fin K)) := fun hm ↦
      hcard (Finset.mem_powersetCard.mp hm).2
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hcard]
    symm
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hne : Tset X ≠ T := fun heq ↦ hnmem (heq ▸ hT)
    simp [hne]

/-- Under uniform i.i.d. user sequences, the true aggregate count $A$ follows
$\mathrm{Bin}(K, |\mathcal{X}|^{-|\mathcal{L}|})$. -/
theorem toReal_aggAnsPMF_uniform_eq_binomial [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) :
    (aggAnsPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v a).toReal =
      (ProbabilityTheory.binomial K
        ⟨((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹,
          inv_card_pow_mem_Icc (𝒳 := 𝒳) L.card⟩).real {a.1} := by
  classical
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let lam : ℝ := ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹
  have hsum_agg :
      (aggAnsPMF (fun _ : Fin K ↦ P0) L v a).toReal =
        ∑ X : Fin K → (Fin N → 𝒳) with
            (∑ k : Fin K, if localQueryAns L v (X k) then (1 : ℕ) else 0) = a.1,
          ∏ k : Fin K, (P0 (X k)).toReal := by
    rw [toReal_aggAnsPMF_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hiff : aggQueryAns L v X = a ↔
        (∑ k : Fin K, if localQueryAns L v (X k) then (1 : ℕ) else 0) = a.1 := by
      rw [Fin.ext_iff, val_aggQueryAns]
      simp [localQueryAnsNat_def]
    by_cases h : aggQueryAns L v X = a
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp h) hn, toReal_datasetPMF_apply]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp) h]
  rw [hsum_agg, sum_filter_count_prod (fun _ x ↦ (P0 x).toReal)
    (fun _ x ↦ localQueryAns L v x) a.1]
  have hlam : blockProb P0 L v = lam := blockProb_uniform (𝒳 := 𝒳) L v
  have htrue : (∑ x : Fin N → 𝒳 with localQueryAns L v x = true, (P0 x).toReal) = lam := by
    rw [← hlam, blockProb_def, marginalPMF_def, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top], Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : L.restrict x = v
    · simp [hx, (localQueryAns_eq_true_iff L v x).mpr hx]
    · have hne : localQueryAns L v x ≠ true :=
        fun ht ↦ hx ((localQueryAns_eq_true_iff L v x).mp ht)
      simp [Ne.symm hx, hne]
  have hfalse : (∑ x : Fin N → 𝒳 with localQueryAns L v x = false, (P0 x).toReal) = 1 - lam := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → 𝒳))
      (fun x ↦ localQueryAns L v x = true) (fun x ↦ (P0 x).toReal)
    rw [PMF.sum_toReal_eq_one P0, htrue] at hsplit
    have hfil :
        (Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x ≠ true) =
          Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x = false := by
      ext x; simp [Bool.eq_false_iff]
    rw [hfil] at hsplit
    linarith
  have hterm : ∀ T ∈ Finset.powersetCard a.1 (Finset.univ : Finset (Fin K)),
      (∏ k : Fin K, ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T), (P0 x).toReal) =
        lam ^ a.1 * (1 - lam) ^ (K - a.1) := fun T hT ↦ by
    obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hT
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin K ↦ k ∈ T)]
    have h1 :
        (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∈ T),
            ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T), (P0 x).toReal) =
          lam ^ a.1 := by
      have hcongr :
          (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∈ T),
              ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T), (P0 x).toReal) =
            ∏ _k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∈ T), lam := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkT : k ∈ T := (Finset.mem_filter.mp hk).2
        simpa [hkT] using htrue
      rw [hcongr, Finset.prod_const, show (Finset.univ.filter fun k : Fin K ↦ k ∈ T) = T by
        ext k; simp, hcard]
    have h2 :
        (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∉ T),
            ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T), (P0 x).toReal) =
          (1 - lam) ^ (K - a.1) := by
      have hcongr :
          (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∉ T),
              ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T), (P0 x).toReal) =
            ∏ _k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∉ T), (1 - lam) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkT : k ∉ T := (Finset.mem_filter.mp hk).2
        simpa [hkT] using hfalse
      have hcard_compl : (Finset.univ.filter fun k : Fin K ↦ k ∉ T).card = K - a.1 := by
        have hcomp : (Finset.univ.filter fun k : Fin K ↦ k ∉ T) = Finset.univ \ T := by
          ext k; simp
        rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin, hcard]
      rw [hcongr, Finset.prod_const, hcard_compl]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ProbabilityTheory.binomial_real_singleton]
  dsimp only
  ring

/-- Under uniform i.i.d. user sequences,
$P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid x_{\mathcal{S}})$ equals the binomial probability
mass of $\mathrm{Bin}(\mathrm{matchCount}(x_{\mathcal{S}}), |\mathcal{X}|^{-|\bar{\mathcal{L}}|})$
at $a$. -/
theorem centralCondProb_uniform_eq_binomial [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L S : Finset (Fin N)) (v : L → 𝒳) (a : Fin (K + 1)) (xS : Fin K → (S → 𝒳)) :
    centralCondProb (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳))
        L S v a xS =
      (ProbabilityTheory.binomial (matchCount L S v xS)
        ⟨((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹,
          inv_card_pow_mem_Icc (𝒳 := 𝒳) (nonSensitiveQueryLocs L S).card⟩).real {a.1} := by
  classical
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let P := fun _ : Fin K ↦ P0
  let q : ℝ := ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹
  let b : ℝ := ((Fintype.card 𝒳 : ℝ) ^ S.card)⁻¹
  let M : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦
    (fun i : overlapLocs L S ↦ xS k ⟨i.1, (mem_overlapLocs.mp i.2).2⟩) =
      restrictRefOverlap L S v
  have hM_card : M.card = matchCount L S v xS := by rw [matchCount_def]
  have hjoint :
      (aggSensitiveJointPMF P L S v (a, xS)).toReal =
        ∑ T ∈ Finset.powersetCard a.1 (Finset.univ : Finset (Fin K)),
          ∏ k : Fin K,
            ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T),
              if S.restrict x = xS k then (P0 x).toReal else 0 := by
    have h1 :
        (aggSensitiveJointPMF P L S v (a, xS)).toReal =
          ∑ X : Fin K → (Fin N → 𝒳) with
              (∑ k : Fin K, if localQueryAns L v (X k) then (1 : ℕ) else 0) = a.1,
            ∏ k : Fin K, if S.restrict (X k) = xS k then (P0 (X k)).toReal else 0 := by
      rw [toReal_aggSensitiveJointPMF_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      have hiff : aggQueryAns L v X = a ↔
          (∑ k : Fin K, if localQueryAns L v (X k) then (1 : ℕ) else 0) = a.1 := by
        rw [Fin.ext_iff, val_aggQueryAns]
        simp [localQueryAnsNat_def]
      by_cases hA : aggQueryAns L v X = a
      · by_cases hS : sensitiveMatrix S X = xS
        · have hk : ∀ k : Fin K, S.restrict (X k) = xS k := fun k ↦ by
            rw [← congrFun hS k]; simp [sensitiveMatrix_def]
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hA, hS⟩ hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp hA) hn, toReal_datasetPMF_apply]
          exact Finset.prod_congr rfl fun k _ ↦ by simp [P, hk k]
        · have hnk : ¬ ∀ k : Fin K, S.restrict (X k) = xS k := fun hk ↦
            hS (by rw [sensitiveMatrix_def]; exact funext hk)
          obtain ⟨k0, hk0⟩ := not_forall.mp hnk
          rw [ite_eq_right_iff.mpr (fun hp : _ ∧ _ ↦ absurd hp.2 hS),
            ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp hA) hn]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
      · rw [ite_eq_right_iff.mpr (fun hp : _ ∧ _ ↦ absurd hp.1 hA),
          ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp) hA]
    rw [h1, sum_filter_count_prod
      (fun k x ↦ if S.restrict x = xS k then (P0 x).toReal else 0)
      (fun _ x ↦ localQueryAns L v x) a.1]
  have hb_eq : ∀ k : Fin K, blockProb P0 S (xS k) = b := fun k ↦
    blockProb_uniform (𝒳 := 𝒳) S (xS k)
  have hS_sum : ∀ k : Fin K,
      (∑ x : Fin N → 𝒳, if S.restrict x = xS k then (P0 x).toReal else 0) = b := fun k ↦ by
    rw [← hb_eq k, blockProb_def, marginalPMF_def, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : S.restrict x = xS k
    · simp [← hx]
    · simp [hx, Ne.symm hx]
  have hmatch_true : ∀ k ∈ M,
      (∑ x : Fin N → 𝒳 with localQueryAns L v x = true,
          if S.restrict x = xS k then (P0 x).toReal else 0) = q * b := fun k hk ↦ by
    have hkM : (fun i : overlapLocs L S ↦ xS k ⟨i.1, (mem_overlapLocs.mp i.2).2⟩) =
        restrictRefOverlap L S v := (Finset.mem_filter.mp hk).2
    have hiff : ∀ x : Fin N → 𝒳,
        (localQueryAns L v x = true ∧ S.restrict x = xS k) ↔
          ((nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
            S.restrict x = xS k) := fun x ↦ by
      rw [localQueryAns_eq_true_iff, restrict_eq_iff_sdiff_and_inter]
      refine ⟨fun ⟨⟨h1, _⟩, hS⟩ ↦ ⟨h1, hS⟩, fun ⟨h1, hS⟩ ↦ ⟨⟨h1, funext fun i ↦ ?_⟩, hS⟩⟩
      have h' := congrFun hS ⟨i.1, (mem_overlapLocs.mp i.2).2⟩
      have h'' := congrFun hkM i
      simpa [Finset.restrict_def] using h'.trans h''
    have hj :
        (jointMarginalPMF P0 (nonSensitiveQueryLocs L S) S
            (restrictRefNonSensitive L S v, xS k)).toReal =
          ∑ x : Fin N → 𝒳,
            if (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
                S.restrict x = xS k then
              (P0 x).toReal
            else 0 := by
      rw [jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ by
          split_ifs <;> [exact P0.apply_ne_top x; exact ENNReal.zero_ne_top]]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : (nonSensitiveQueryLocs L S).restrict x = restrictRefNonSensitive L S v ∧
          S.restrict x = xS k
      · have heq : (restrictRefNonSensitive L S v, xS k) =
            ((nonSensitiveQueryLocs L S).restrict x, S.restrict x) :=
          Prod.ext h.1.symm h.2.symm
        simp [h, heq]
      · have hne : (restrictRefNonSensitive L S v, xS k) ≠
            ((nonSensitiveQueryLocs L S).restrict x, S.restrict x) :=
          fun heq ↦ h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
        simp [h, hne]
    rw [Finset.sum_filter,
      ← toReal_jointMarginalPMF_uniform_of_disjoint (disjoint_nonSensitiveQueryLocs_right L S)
        (restrictRefNonSensitive L S v) (xS k), hj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hl : localQueryAns L v x = true <;> by_cases hS : S.restrict x = xS k
    · have hr := (hiff x).mp ⟨hl, hS⟩; simp [hl, hS, hr]
    · simp [hl, hS]
    · have hns : (nonSensitiveQueryLocs L S).restrict x ≠ restrictRefNonSensitive L S v :=
        fun h1 ↦ hl ((hiff x).mpr ⟨h1, hS⟩).1
      simp [hl, hS, hns]
    · simp [hl, hS]
  have hmatch_false : ∀ k ∈ M,
      (∑ x : Fin N → 𝒳 with localQueryAns L v x = false,
          if S.restrict x = xS k then (P0 x).toReal else 0) = (1 - q) * b := fun k hk ↦ by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → 𝒳))
      (fun x ↦ localQueryAns L v x = true)
      (fun x ↦ if S.restrict x = xS k then (P0 x).toReal else 0)
    rw [hS_sum k, hmatch_true k hk] at hsplit
    have hfil :
        (Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x ≠ true) =
          Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x = false := by
      ext x; simp [Bool.eq_false_iff]
    rw [hfil] at hsplit
    linarith
  have hmismatch_true : ∀ k ∉ M,
      (∑ x : Fin N → 𝒳 with localQueryAns L v x = true,
          if S.restrict x = xS k then (P0 x).toReal else 0) = 0 := fun k hk ↦ by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hl : L.restrict x = v := (localQueryAns_eq_true_iff L v x).mp (Finset.mem_filter.mp hx).2
    have ho : (overlapLocs L S).restrict x = restrictRefOverlap L S v :=
      ((restrict_eq_iff_sdiff_and_inter L S v x).mp hl).2
    split_ifs with hS
    · exfalso
      apply hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, funext fun i ↦ ?_⟩
      have h1 := congrFun hS ⟨i.1, (mem_overlapLocs.mp i.2).2⟩
      have h2 := congrFun ho i
      simpa [Finset.restrict_def] using h1.symm.trans h2
    · rfl
  have hmismatch_false : ∀ k ∉ M,
      (∑ x : Fin N → 𝒳 with localQueryAns L v x = false,
          if S.restrict x = xS k then (P0 x).toReal else 0) = b := fun k hk ↦ by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N → 𝒳))
      (fun x ↦ localQueryAns L v x = true)
      (fun x ↦ if S.restrict x = xS k then (P0 x).toReal else 0)
    rw [hS_sum k, hmismatch_true k hk, zero_add] at hsplit
    have hfil :
        (Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x ≠ true) =
          Finset.univ.filter fun x : Fin N → 𝒳 ↦ localQueryAns L v x = false := by
      ext x; simp [Bool.eq_false_iff]
    rwa [hfil] at hsplit
  have hsub :
      (∑ T ∈ Finset.powersetCard a.1 (Finset.univ : Finset (Fin K)),
          ∏ k : Fin K,
            ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T),
              if S.restrict x = xS k then (P0 x).toReal else 0) =
        ∑ T ∈ Finset.powersetCard a.1 M,
          ∏ k : Fin K,
            ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T),
              if S.restrict x = xS k then (P0 x).toReal else 0 := by
    symm
    refine Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ M)) ?_
    intro T hT hnM
    have hnTM : ¬ T ⊆ M := fun hsub ↦
      hnM (Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_powersetCard.mp hT).2⟩)
    obtain ⟨k0, hk0T, hk0M⟩ := Finset.not_subset.mp hnTM
    refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
    simpa [hk0T] using hmismatch_true k0 hk0M
  have hprod_eval : ∀ T ∈ Finset.powersetCard a.1 M,
      (∏ k : Fin K,
          ∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T),
            if S.restrict x = xS k then (P0 x).toReal else 0) =
        b ^ K * (q ^ a.1 * (1 - q) ^ (M.card - a.1)) := fun T hT ↦ by
    obtain ⟨hTM, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hfactor : ∀ k : Fin K,
        (∑ x : Fin N → 𝒳 with localQueryAns L v x = decide (k ∈ T),
            if S.restrict x = xS k then (P0 x).toReal else 0) =
          b * (if k ∈ M then (if k ∈ T then q else 1 - q) else 1) := fun k ↦ by
      by_cases hkM : k ∈ M
      · by_cases hkT : k ∈ T
        · simpa [hkM, hkT, mul_comm] using hmatch_true k hkM
        · simpa [hkM, hkT, mul_comm] using hmatch_false k hkM
      · have hkT : k ∉ T := fun ht ↦ hkM (hTM ht)
        simpa [hkM, hkT] using hmismatch_false k hkM
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin K ↦ k ∈ M)]
    have hM1 :
        (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∈ M),
            if k ∈ M then (if k ∈ T then q else 1 - q) else 1) =
          q ^ a.1 * (1 - q) ^ (M.card - a.1) := by
      have hfilM : (Finset.univ.filter fun k : Fin K ↦ k ∈ M) = M := by ext k; simp
      rw [hfilM]
      have hcongr1 :
          (∏ k ∈ M, if k ∈ M then (if k ∈ T then q else 1 - q) else 1) =
            ∏ k ∈ M, if k ∈ T then q else 1 - q :=
        Finset.prod_congr rfl fun k hk ↦ by simp [hk]
      rw [hcongr1, ← Finset.prod_filter_mul_prod_filter_not M (fun k ↦ k ∈ T)]
      have hfilT : M.filter (fun k ↦ k ∈ T) = T := by
        ext k; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTM h, h⟩⟩
      have hfilMT : M.filter (fun k ↦ k ∉ T) = M \ T := by
        ext k; simp [Finset.mem_sdiff]
      have hcongrT : (∏ k ∈ T, if k ∈ T then q else 1 - q) = ∏ _k ∈ T, q :=
        Finset.prod_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hk hn
      have hcongrMT : (∏ k ∈ M \ T, if k ∈ T then q else 1 - q) = ∏ _k ∈ M \ T, (1 - q) :=
        Finset.prod_congr rfl fun k hk ↦
          ite_eq_right_iff.mpr fun hp ↦ absurd hp (Finset.mem_sdiff.mp hk).2
      rw [hfilT, hfilMT, hcongrT, hcongrMT, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset hTM, hTcard]
    have hM2 :
        (∏ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ∉ M),
            if k ∈ M then (if k ∈ T then q else 1 - q) else 1) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    rw [hM1, hM2, mul_one]
  rw [centralCondProb_def, hjoint, hsub, Finset.sum_congr rfl hprod_eval, Finset.sum_const,
    Finset.card_powersetCard, nsmul_eq_mul, hM_card, toReal_sensitiveMatrixPMF_uniform]
  have hb_pos : (0 : ℝ) < b ^ K := by positivity
  rw [show (↑((matchCount L S v xS).choose a.1) : ℝ) * (b ^ K * (q ^ a.1 * (1 - q) ^
      (matchCount L S v xS - a.1))) / b ^ K =
      ↑((matchCount L S v xS).choose a.1) * q ^ a.1 * (1 - q) ^ (matchCount L S v xS - a.1) by
    field_simp]
  rw [ProbabilityTheory.binomial_real_singleton]

end UniformAndBinomial

end Papers.arxiv_2202_01806
end
end
