module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AnalyticPartitionRank
public import PaperLib.Combinatorics.Additive.TensorAnalyticRank
public import PaperLib.Combinatorics.Additive.TensorPartitionRank
public import Papers.arxiv_2209_04932.SumsetDensity

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic

/-!
# Equidistribution of Multilinear Forms on Restricted Alphabets (§3.2 & §1.1)

Inverse bounds relating the restricted-alphabet and distributional bias of $d$-linear forms over
$\mathbb{Z}/p\mathbb{Z}$ to their tensor partition rank, formalizing Section 3.2 and Proposition
`\label{bounded analytic rank implies bounded partition rank for restricted alphabets}` of Gowers
and Karam (`arXiv:2209.04932`) under standard Lean axioms and the `TensorRank` Janzer–Milićević
analytic-vs-partition rank pillar.

## Main declarations

- `multilinearBound`, `multilinearBound_nonneg`, `partitionRank_le_multilinearBound_of_bias_ge`:
  recursive bound $B_{d, p, c}(\varepsilon)$ and Proposition
  `\label{Equidistribution of multilinear forms for distributions}` (`main.tex`, line 539).
- `restrictedAnalyticPartitionBound`, `restrictedAnalyticPartitionBound_nonneg`,
  `partitionRank_le_of_biasMultilinearSet_ge`: restricted-alphabet partition rank bound
  $A_{d, p, (S_1, \dots, S_d)}(-\log_p \varepsilon)$ for all primes $p \ge 2$ (`main.tex`,
  Proposition line 194).

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Proposition `\label{Equidistribution of multilinear forms for distributions}` (line 539):
  `multilinearBound`, `partitionRank_le_multilinearBound_of_bias_ge`.
- Proposition `\label{bounded analytic rank implies bounded partition rank for restricted
  alphabets}` (line 194): `restrictedAnalyticPartitionBound`,
  `partitionRank_le_of_biasMultilinearSet_ge`.

## Formalization notes

None (the character-bias parameter $t \ne 0$ from the definition of $\mathrm{bias}_{t, D}$ is
stated explicitly in `partitionRank_le_multilinearBound_of_bias_ge` and
`partitionRank_le_of_biasMultilinearSet_ge`).
-/

public section

open scoped BigOperators Real

namespace Papers.arxiv_2209_04932

/-! ### Recursive bound and distributional multilinear equidistribution (`§3.2`) -/

section MultilinearDistributions

/-- Recursive partition-rank bound $B_{d, p, c}(\varepsilon)$ from Section 3.2 (`main.tex`,
line 536) for order-$d$ multilinear forms over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def multilinearBound : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | 2, p, c, ε => max 0 (bilinRankBound p c c ε)
  | d' + 3, p, c, ε =>
      if hp : p.Prime then
        let _ : Fact p.Prime := ⟨hp⟩
        TensorRank.janzerMilicevicBound (d := d' + 3) (by omega) (ZMod p)
          ((p - 1 : ℝ) * (mixingSteps p c : ℝ) * multilinearBound (d' + 2) p c (ε / 2) +
            (p - 1 : ℝ) * (mixingSteps p c : ℝ) * Real.logb p ((ε / 2)⁻¹))
      else 0

@[simp] lemma multilinearBound_zero (p : ℕ) (c ε : ℝ) :
    multilinearBound 0 p c ε = 0 := by rfl

@[simp] lemma multilinearBound_one (p : ℕ) (c ε : ℝ) :
    multilinearBound 1 p c ε = 0 := by rfl

lemma multilinearBound_two (p : ℕ) (c ε : ℝ) :
    multilinearBound 2 p c ε = max 0 (bilinRankBound p c c ε) := by rfl

lemma multilinearBound_add_three (d' p : ℕ) [Fact p.Prime] (c ε : ℝ) :
    multilinearBound (d' + 3) p c ε =
      TensorRank.janzerMilicevicBound (d := d' + 3) (by omega) (ZMod p)
        ((p - 1 : ℝ) * (mixingSteps p c : ℝ) * multilinearBound (d' + 2) p c (ε / 2) +
          (p - 1 : ℝ) * (mixingSteps p c : ℝ) * Real.logb p ((ε / 2)⁻¹)) := by
  simp [multilinearBound, Fact.out]

/-- `multilinearBound d p c ε` is always nonnegative. -/
theorem multilinearBound_nonneg (d p : ℕ) (c ε : ℝ) : 0 ≤ multilinearBound d p c ε := by
  match d with
  | 0 => exact le_rfl
  | 1 => exact le_rfl
  | 2 => exact le_max_left _ _
  | d' + 3 =>
    rw [multilinearBound]
    split_ifs with hp
    · let _ : Fact p.Prime := ⟨hp⟩
      exact TensorRank.janzerMilicevicBound_nonneg (d := d' + 3) (by omega) (ZMod p) _
    · exact le_rfl

private lemma finCons_update_succ {d : ℕ} [DecidableEq (Fin d)] [DecidableEq (Fin (d + 1))]
    {α : Fin (d + 1) → Type*} (u : α 0) (x : ∀ i : Fin d, α i.succ) (i : Fin d) (v : α i.succ) :
    Fin.cons (α := α) u (Function.update x i v) =
      Function.update (Fin.cons (α := α) u x) i.succ v := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
  · intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_injective _ |>.ne hk)]

private def contractMultilinearFirst {p d : ℕ} {X : Fin (d + 1) → Type*}
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) (u : X 0 → ZMod p) :
    MultilinearMap (RingHom.id (ZMod p)) (fun i : Fin d ↦ X i.succ → ZMod p) (ZMod p) where
  toFun x := m (Fin.cons (α := fun i ↦ X i → ZMod p) u x)
  map_update_add' := by
    intro _ x i a b
    have h1 := finCons_update_succ (α := fun i ↦ X i → ZMod p) u x i (a + b)
    have h2 := finCons_update_succ (α := fun i ↦ X i → ZMod p) u x i a
    have h3 := finCons_update_succ (α := fun i ↦ X i → ZMod p) u x i b
    rw [h1, h2, h3, m.map_update_add]
  map_update_smul' := by
    intro _ x i r a
    have h1 := finCons_update_succ (α := fun i ↦ X i → ZMod p) u x i (r • a)
    have h2 := finCons_update_succ (α := fun i ↦ X i → ZMod p) u x i a
    rw [h1, h2, m.map_update_smul]

private lemma contractFirst_ofMultilinearMap {p d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ i, Fintype (X i)] (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p))
    (u : X 0 → ZMod p) :
    TensorRank.contractFirst (TensorRank.ofMultilinearMap m) u =
      TensorRank.ofMultilinearMap (contractMultilinearFirst m u) := by
  apply TensorRank.toMultilinearMap_injective
  ext x
  rw [TensorRank.toMultilinearMap_contractFirst, TensorRank.toMultilinearMap_ofMultilinearMap,
    TensorRank.toMultilinearMap_ofMultilinearMap]
  rfl

private lemma contractFirst_add_right {K : Type*} [CommSemiring K] {d : ℕ}
    {X : Fin (d + 1) → Type*} [Fintype (X 0)]
    (T : (∀ i : Fin (d + 1), X i) → K) (u₁ u₂ : X 0 → K) :
    TensorRank.contractFirst T (u₁ + u₂) =
      TensorRank.contractFirst T u₁ + TensorRank.contractFirst T u₂ := by
  ext y
  simp only [TensorRank.contractFirst_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma contractFirst_zero_right {K : Type*} [CommSemiring K] {d : ℕ}
    {X : Fin (d + 1) → Type*} [Fintype (X 0)]
    (T : (∀ i : Fin (d + 1), X i) → K) :
    TensorRank.contractFirst T 0 = 0 := by
  ext y
  simp [TensorRank.contractFirst_apply]

private lemma biasMultilinearPMF_split_first {p d : ℕ} [NeZero p] {X : Fin (d + 1) → Type*}
    [∀ i, Fintype (X i)] [DecidableEq (X 0)] (t : ZMod p) (D : Fin (d + 1) → PMF (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) :
    biasMultilinearPMF t D m =
      ∑ u : X 0 → ZMod p, (∏ j : X 0, ((D 0 (u j)).toReal : ℂ)) *
        biasMultilinearPMF t (fun i : Fin d ↦ D i.succ) (contractMultilinearFirst m u) := by
  classical
  let e : ((X 0 → ZMod p) × (∀ i : Fin d, X i.succ → ZMod p)) ≃
      (∀ i : Fin (d + 1), X i → ZMod p) :=
    { toFun := fun q ↦ Fin.cons (α := fun i ↦ X i → ZMod p) q.1 q.2
      invFun := fun z ↦ (z 0, fun i ↦ z i.succ)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun z ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  rw [biasMultilinearPMF_def, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [biasMultilinearPMF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprod : (∏ i : Fin (d + 1), ∏ j : X i, ((D i (e (u, x) i j)).toReal : ℂ)) =
      (∏ j : X 0, ((D 0 (u j)).toReal : ℂ)) *
        ∏ i : Fin d, ∏ j : X i.succ, ((D i.succ (x i j)).toReal : ℂ) := by
    rw [Fin.prod_univ_succ]; rfl
  rw [hprod, mul_assoc]
  rfl

private lemma partitionRank_contractFirst_iterSumset_le {p d n₀ : ℕ}
    {X : Fin (d + 1) → Type*} [∀ i, Fintype (X i)]
    (T : (∀ i : Fin (d + 1), X i) → ZMod p) (e₀ : Fin n₀ ≃ X 0)
    (A : Finset (Fin n₀ → ZMod p)) {B : ℝ}
    (hA : ∀ v ∈ A,
      (PaperLib.Function.partitionRank (TensorRank.contractFirst T (v ∘ e₀.symm)) : ℝ) ≤ B)
    (k : ℕ) :
    ∀ v ∈ iterSumset k A,
      (PaperLib.Function.partitionRank
        (TensorRank.contractFirst T (v ∘ e₀.symm)) : ℝ) ≤ (k : ℝ) * B := by
  induction k with
  | zero =>
    intro v hv
    simp only [iterSumset_zero, Finset.mem_singleton] at hv
    subst hv
    rw [show (0 : Fin n₀ → ZMod p) ∘ e₀.symm = 0 from rfl, contractFirst_zero_right,
      PaperLib.Function.partitionRank_zero]
    simp
  | succ k ih =>
    intro v hv
    rw [iterSumset_succ] at hv
    rcases Finset.mem_add.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hcomp : (v₁ + v₂) ∘ e₀.symm = v₁ ∘ e₀.symm + v₂ ∘ e₀.symm := rfl
    rw [hcomp, contractFirst_add_right]
    have hadd : (PaperLib.Function.partitionRank
        (TensorRank.contractFirst T (v₁ ∘ e₀.symm) +
          TensorRank.contractFirst T (v₂ ∘ e₀.symm)) : ℝ) ≤
        (PaperLib.Function.partitionRank (TensorRank.contractFirst T (v₁ ∘ e₀.symm)) : ℝ) +
          (PaperLib.Function.partitionRank (TensorRank.contractFirst T (v₂ ∘ e₀.symm)) : ℝ) := by
      exact_mod_cast PaperLib.Function.partitionRank_add_le
        (TensorRank.contractFirst T (v₁ ∘ e₀.symm))
        (TensorRank.contractFirst T (v₂ ∘ e₀.symm))
    have h1 := hA v₁ hv₁
    have h2 := ih v₂ hv₂
    push_cast
    linarith

/-- Proposition (`Equidistribution of multilinear forms for distributions`, `main.tex`, line 539):
for prime $p \ge 3$, $d \ge 2$, $0 < c \le 1/2$, distributions $D_1, \dots, D_d$ on
$\mathbb{Z}/p\mathbb{Z}$ with $\max_x D_i(x) \le 1 - c$, $\varepsilon > 0$, and a $d$-linear form
$m$ with $|\mathrm{bias}_{t, D}(m)| \ge \varepsilon$ for some $t \ne 0$, the partition rank of
$m$ is at most `multilinearBound d p c ε`. -/
theorem partitionRank_le_multilinearBound_of_bias_ge {p d : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (D : Fin d → PMF (ZMod p))
    (hD : ∀ i x, (D i x).toReal ≤ 1 - c) {ε : ℝ} (hε : 0 < ε) {X : Fin d → Type*}
    [∀ i, Fintype (X i)] (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p))
    {t : ZMod p} (ht : t ≠ 0) (hbias : ε ≤ ‖biasMultilinearPMF t D m‖) :
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) : ℝ) ≤
      multilinearBound d p c ε := by
  classical
  obtain ⟨d'', rfl⟩ := Nat.exists_eq_add_of_le' hd
  suffices hrec : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ (D : Fin (k + 2) → PMF (ZMod p)),
      (∀ i x, (D i x).toReal ≤ 1 - c) → ∀ {X : Fin (k + 2) → Type _} [∀ i, Fintype (X i)]
      (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)),
      ε ≤ ‖biasMultilinearPMF t D m‖ →
      (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) : ℝ) ≤
        multilinearBound (k + 2) p c ε from
    hrec d'' ε hε D hD m hbias
  intro d''
  induction d'' with
  | zero =>
    intro ε hε D hD X _ m hbias
    refine (multilinearRankTwo_le_of_bias_ge hp hc0 hc1 hc0 hc1 D (hD 0) (hD 1) hε m ht
      hbias).trans ?_
    rw [zero_add, multilinearBound_two]
    exact le_max_right _ _
  | succ d' ih =>
    intro ε hε D hD X _ m hbias
    let T := TensorRank.ofMultilinearMap m
    let B : ℝ := multilinearBound (d' + 2) p c (ε / 2)
    let D' : Fin (d' + 2) → PMF (ZMod p) := fun i ↦ D i.succ
    have hD' : ∀ i x, (D' i x).toReal ≤ 1 - c := fun i x ↦ hD i.succ x
    let n₀ : ℕ := Fintype.card (X 0)
    let e₀ : Fin n₀ ≃ X 0 := (Fintype.equivFin (X 0)).symm
    let eArrow : (Fin n₀ → ZMod p) ≃ (X 0 → ZMod p) :=
      { toFun := fun v ↦ v ∘ e₀.symm
        invFun := fun u ↦ u ∘ e₀
        left_inv := fun v ↦ funext fun i ↦ by simp
        right_inv := fun u ↦ funext fun j ↦ by simp }
    let A : Finset (Fin n₀ → ZMod p) :=
      Finset.univ.filter (fun v ↦
        (PaperLib.Function.partitionRank (TensorRank.contractFirst T (eArrow v)) : ℝ) ≤ B)
    have hε_le_one : ε ≤ 1 := hbias.trans (norm_biasMultilinearPMF_le_one t D m)
    have hA_den : ε / 2 ≤ pmfDensity (pmfPow n₀ (D 0)) A := by
      by_contra hlt
      push Not at hlt
      let wt : (X 0 → ZMod p) → ℝ := fun u ↦ ∏ j : X 0, (D 0 (u j)).toReal
      have hwt0 : ∀ u, 0 ≤ wt u := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hwt_sum : ∑ u : X 0 → ZMod p, wt u = 1 := by
        simpa [wt] using (Fintype.prod_sum fun (_ : X 0) (a : ZMod p) ↦ (D 0 a).toReal).symm.trans
          (by simp [sum_pmf_toReal_eq_one])
      have hA_wt : ∑ u ∈ A.image eArrow, wt u = pmfDensity (pmfPow n₀ (D 0)) A := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ eArrow.injective h), pmfDensity_def]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [pmfPow_toReal]
        refine (e₀.prod_comp (fun j : X 0 ↦ (D 0 (eArrow v j)).toReal)).symm.trans ?_
        exact Finset.prod_congr rfl fun i _ ↦ by simp [eArrow]
      have hcompl_le : ∀ u ∈ (A.image eArrow)ᶜ,
          ‖biasMultilinearPMF t D' (contractMultilinearFirst m u)‖ ≤ ε / 2 := by
        intro u hu
        by_contra hgt
        push Not at hgt
        have hih := ih (ε / 2) (half_pos hε) D' hD' (contractMultilinearFirst m u) hgt.le
        rw [← contractFirst_ofMultilinearMap m u] at hih
        have hmem : eArrow.symm u ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [eArrow.apply_symm_apply]; exact hih⟩
        exact (Finset.mem_compl.mp hu)
          (Finset.mem_image.mpr ⟨eArrow.symm u, hmem, eArrow.apply_symm_apply u⟩)
      have hsplit : ‖biasMultilinearPMF t D m‖ ≤
          (∑ u ∈ A.image eArrow, wt u) +
            (∑ u ∈ (A.image eArrow)ᶜ, wt u * (ε / 2)) := by
        rw [biasMultilinearPMF_split_first]
        refine (norm_sum_le _ _).trans ?_
        rw [← Finset.sum_add_sum_compl (A.image eArrow)]
        refine add_le_add (Finset.sum_le_sum fun u _ ↦ ?_) (Finset.sum_le_sum fun u hu ↦ ?_)
        · rw [norm_mul, norm_prod]
          have hn : (∏ j : X 0, ‖((D 0 (u j)).toReal : ℂ)‖) = wt u :=
            Finset.prod_congr rfl fun _ _ ↦ by
              rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          rw [hn]
          exact mul_le_of_le_one_right (hwt0 u) (norm_biasMultilinearPMF_le_one t D' _)
        · rw [norm_mul, norm_prod]
          have hn : (∏ j : X 0, ‖((D 0 (u j)).toReal : ℂ)‖) = wt u :=
            Finset.prod_congr rfl fun _ _ ↦ by
              rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          rw [hn]
          exact mul_le_mul_of_nonneg_left (hcompl_le u hu) (hwt0 u)
      have hsum_compl : ∑ u ∈ (A.image eArrow)ᶜ, wt u * (ε / 2) ≤ ε / 2 := by
        rw [← Finset.sum_mul]
        calc
          (∑ u ∈ (A.image eArrow)ᶜ, wt u) * (ε / 2)
            ≤ (∑ u : X 0 → ZMod p, wt u) * (ε / 2) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hwt0 _)
                (by positivity)
          _ = ε / 2 := by rw [hwt_sum, one_mul]
      linarith
    let M : ℕ := mixingSteps p c
    have hdense := dense_sumset_of_pmfPow hp hc0 (le_mixingSteps p c) (D 0) (hD 0) A
      (by positivity) hA_den
    let W : Finset (Fin n₀ → ZMod p) := iterSumset ((p - 1) * M) A
    have hW_rk : ∀ v ∈ W,
        (PaperLib.Function.partitionRank (TensorRank.contractFirst T (eArrow v)) : ℝ) ≤
          ((p - 1) * M : ℕ) * B :=
      partitionRank_contractFirst_iterSumset_le T e₀ A
        (fun v hv ↦ (Finset.mem_filter.mp hv).2) ((p - 1) * M)
    have hcard_eq : Fintype.card (X 0 → ZMod p) = Fintype.card (Fin n₀ → ZMod p) :=
      Fintype.card_congr eArrow.symm
    have hbias_avg : (Fintype.card (Fin n₀ → ZMod p) : ℝ)⁻¹ *
          ∑ v ∈ W, TensorRank.piTensorBias (TensorRank.contractFirst T (eArrow v)) ≤
        TensorRank.piTensorBias T := by
      rw [TensorRank.piTensorBias_eq_avg_contractFirst T, hcard_eq, ← eArrow.sum_comp]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun _ _ _ ↦
          TensorRank.piTensorBias_nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hp_pos : (0 : ℝ) < p := by positivity
    have hp_one : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have hpt_bias : ∀ v ∈ W,
        (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) ≤
          TensorRank.piTensorBias (TensorRank.contractFirst T (eArrow v)) := fun v hv ↦ by
      have har_le : TensorRank.piAnalyticRank (TensorRank.contractFirst T (eArrow v)) ≤
          ((p : ℝ) - 1) * (M : ℝ) * B := by
        refine (TensorRank.piAnalyticRank_le_partitionRank (by omega) _).trans ?_
        have hcast : (((p - 1) * M : ℕ) : ℝ) * B = ((p : ℝ) - 1) * (M : ℝ) * B := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        exact (hW_rk v hv).trans_eq hcast
      rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank (by omega) _, ZMod.card]
      exact Real.rpow_le_rpow_of_exponent_le hp_one.le (neg_le_neg har_le)
    have hsum_lb : (W.card : ℝ) * (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) ≤
        ∑ v ∈ W, TensorRank.piTensorBias (TensorRank.contractFirst T (eArrow v)) :=
      (by simp : (W.card : ℝ) * (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) =
          ∑ _ ∈ W, (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B))).trans_le
        (Finset.sum_le_sum hpt_bias)
    have hε_rpow : (ε / 2) ^ ((p - 1) * M) =
        (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹))) := by
      have hbase : ε / 2 = (p : ℝ) ^ (-Real.logb p ((ε / 2)⁻¹)) := by
        rw [Real.rpow_neg hp_pos.le,
          Real.rpow_logb hp_pos hp_one.ne' (inv_pos.mpr (half_pos hε)), inv_inv]
      conv_lhs => rw [hbase]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hbias_lb : (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B +
          ((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹))) ≤
        TensorRank.piTensorBias T := by
      have hmul_lb :
          pmfDensity (pmfUniform (Fin n₀ → ZMod p)) W *
              (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) ≤
            TensorRank.piTensorBias T := by
        rw [pmfDensity_uniform, div_eq_mul_inv, mul_comm (W.card : ℝ), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hsum_lb
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hbias_avg
      calc
        (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B +
              ((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹)))
          = (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹))) *
              (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
        _ = (ε / 2) ^ ((p - 1) * M) * (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) := by
            rw [← hε_rpow]
        _ ≤ pmfDensity (pmfUniform (Fin n₀ → ZMod p)) W *
              (p : ℝ) ^ (-(((p : ℝ) - 1) * (M : ℝ) * B)) :=
            mul_le_mul_of_nonneg_right hdense (Real.rpow_nonneg hp_pos.le _)
        _ ≤ TensorRank.piTensorBias T := hmul_lb
    have har_T : TensorRank.piAnalyticRank T ≤
        ((p : ℝ) - 1) * (M : ℝ) * B + ((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹) := by
      rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank (by omega) T, ZMod.card,
        Real.rpow_le_rpow_left_iff hp_one] at hbias_lb
      linarith
    have hjm : (PaperLib.Function.partitionRank T : ℝ) ≤
        TensorRank.janzerMilicevicBound (d := d' + 1 + 2) (by omega) (ZMod p)
          (((p : ℝ) - 1) * (M : ℝ) * B + ((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹)) :=
      (TensorRank.partitionRank_le_janzerMilicevicBound (by omega) (ZMod p) T).trans
        (TensorRank.janzerMilicevicBound_mono (by omega) (ZMod p) har_T)
    refine hjm.trans_eq ?_
    have hcast_eq : ∀ k (hk : 2 ≤ k) (heq : k = d' + 3),
        TensorRank.janzerMilicevicBound hk (ZMod p)
          (((p : ℝ) - 1) * (M : ℝ) * B + ((p : ℝ) - 1) * (M : ℝ) * Real.logb p ((ε / 2)⁻¹)) =
        multilinearBound k p c ε := by
      rintro _ hk rfl
      exact (multilinearBound_add_three d' p c ε).symm
    exact hcast_eq (d' + 1 + 2) (by omega) (by omega)

end MultilinearDistributions

/-! ### Restricted-alphabet bound for all primes (`§1.1` Proposition L194) -/

section RestrictedAlphabets

/-- Restricted-alphabet bound $A_{d, p, (S_1, \dots, S_d)}(r)$ from Proposition
`\label{bounded analytic rank implies bounded partition rank for restricted alphabets}`
(`main.tex`, line 194): `janzerMilicevicBound` when $p = 2$, and
`multilinearBound d p (1 / 2) (p ^ (-r))` when $p \ne 2$. -/
noncomputable def restrictedAnalyticPartitionBound (d p : ℕ) (r : ℝ) : ℝ :=
  if p = 2 then
    if hd : 2 ≤ d then
      let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      max 0 (TensorRank.janzerMilicevicBound hd (ZMod 2) r)
    else 0
  else multilinearBound d p (1 / 2) ((p : ℝ) ^ (-r))

lemma restrictedAnalyticPartitionBound_def (d p : ℕ) (r : ℝ) :
    restrictedAnalyticPartitionBound d p r =
      if p = 2 then
        if hd : 2 ≤ d then
          let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          max 0 (TensorRank.janzerMilicevicBound hd (ZMod 2) r)
        else 0
      else multilinearBound d p (1 / 2) ((p : ℝ) ^ (-r)) := by rfl

lemma restrictedAnalyticPartitionBound_two {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    restrictedAnalyticPartitionBound d 2 r =
      max 0 (TensorRank.janzerMilicevicBound hd (ZMod 2) r) := by
  simp [restrictedAnalyticPartitionBound, hd]

lemma restrictedAnalyticPartitionBound_ne_two {d p : ℕ} (hp2 : p ≠ 2) (r : ℝ) :
    restrictedAnalyticPartitionBound d p r = multilinearBound d p (1 / 2) ((p : ℝ) ^ (-r)) := by
  simp [restrictedAnalyticPartitionBound, hp2]

/-- `restrictedAnalyticPartitionBound d p r` is always nonnegative. -/
theorem restrictedAnalyticPartitionBound_nonneg (d p : ℕ) (r : ℝ) :
    0 ≤ restrictedAnalyticPartitionBound d p r := by
  rw [restrictedAnalyticPartitionBound_def]
  split_ifs with hp hd
  · exact le_max_left _ _
  · exact le_rfl
  · exact multilinearBound_nonneg d p (1 / 2) ((p : ℝ) ^ (-r))

/-- Proposition (`bounded analytic rank implies bounded partition rank for restricted alphabets`,
`main.tex`, line 194): for any prime $p$, $d \ge 2$, subsets $S_1, \dots, S_d \subseteq
\mathbb{Z}/p\mathbb{Z}$ each of size at least $2$, $\varepsilon > 0$, and a $d$-linear form $m$
with $|\mathrm{bias}_{t, (S_1, \dots, S_d)}(m)| \ge \varepsilon$ for some $t \ne 0$, the partition
rank of $m$ is at most `restrictedAnalyticPartitionBound d p (-Real.logb p ε)`. -/
theorem partitionRank_le_of_biasMultilinearSet_ge {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (S : Fin d → Finset (ZMod p)) (hS : ∀ i, 2 ≤ (S i).card) {ε : ℝ} (hε : 0 < ε)
    {X : Fin d → Type*} [∀ i, Fintype (X i)]
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p))
    {t : ZMod p} (ht : t ≠ 0) (hbias : ε ≤ ‖biasMultilinearSet t S m‖) :
    (PaperLib.Function.partitionRank (TensorRank.ofMultilinearMap m) : ℝ) ≤
      restrictedAnalyticPartitionBound d p (-Real.logb p ε) := by
  classical
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [restrictedAnalyticPartitionBound_two hd]
    have hSuniv : ∀ i : Fin d, S i = Finset.univ := fun i ↦
      Finset.eq_univ_of_card (S i) (le_antisymm
        (by simpa [ZMod.card] using Finset.card_le_univ (S i)) (hS i))
    let T := TensorRank.ofMultilinearMap m
    have hbias_char : biasMultilinearSet t S m = TensorRank.tensorBiasChar (charOf 2 t) T := by
      rw [biasMultilinearSet_def, TensorRank.tensorBiasChar_def]
      have hpi : Fintype.piFinset (fun i : Fin d ↦ Fintype.piFinset (fun _ : X i ↦ S i)) =
          Finset.univ := by
        ext x; simp [hSuniv]
      have hcard : (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i)) =
          (Fintype.card (∀ i : Fin d, X i → ZMod 2) : ℂ) := by
        rw [Fintype.card_pi]
        push_cast
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hSuniv i, Finset.card_univ, Fintype.card_fun]
        push_cast; rfl
      rw [hpi, hcard]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [TensorRank.toMultilinearMap_ofMultilinearMap]
    have hchar_ne : charOf 2 t ≠ 1 := charOf_ne_one_of_ne_zero ht
    rw [hbias_char, TensorRank.tensorBiasChar_eq_piTensorBias (by omega : 1 ≤ d) hchar_ne T,
      Complex.norm_real, Real.norm_of_nonneg (TensorRank.piTensorBias_nonneg T)] at hbias
    have har : TensorRank.piAnalyticRank T ≤ -Real.logb ((2 : ℕ) : ℝ) ε := by
      have hrpow : (2 : ℝ) ^ (-(-Real.logb ((2 : ℕ) : ℝ) ε)) ≤
          (2 : ℝ) ^ (-TensorRank.piAnalyticRank T) := by
        rw [neg_neg, show ((2 : ℕ) : ℝ) = 2 by norm_num,
          Real.rpow_logb (by norm_num) (by norm_num) hε]
        calc
          ε ≤ TensorRank.piTensorBias T := hbias
          _ = (2 : ℝ) ^ (-TensorRank.piAnalyticRank T) := by
              rw [TensorRank.piTensorBias_eq_rpow_neg_piAnalyticRank hd T, ZMod.card]; norm_num
      rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at hrpow
      linarith
    exact (TensorRank.partitionRank_le_janzerMilicevicBound hd (ZMod 2) T).trans
      ((TensorRank.janzerMilicevicBound_mono hd (ZMod 2) har).trans (le_max_right _ _))
  · have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    have hSne : ∀ i : Fin d, (S i).Nonempty := fun i ↦
      Finset.card_pos.mp (by have := hS i; omega)
    let D : Fin d → PMF (ZMod p) := fun i ↦ pmfUniformFinset (S i) (hSne i)
    have hD : ∀ i x, (D i x).toReal ≤ 1 - 1 / 2 := fun i x ↦ by
      by_cases hx : x ∈ S i
      · rw [pmfUniformFinset_toReal_of_mem (hSne i) hx]
        have h2 : (2 : ℝ) ≤ (S i).card := by exact_mod_cast hS i
        have := inv_anti₀ (by positivity : (0 : ℝ) < 2) h2
        linarith
      · rw [pmfUniformFinset_toReal_of_notMem (hSne i) hx]; norm_num
    rw [biasMultilinearSet_eq_biasMultilinearPMF_uniform t hSne m] at hbias
    rw [restrictedAnalyticPartitionBound_ne_two hp2, neg_neg,
      Real.rpow_logb (by positivity) (by exact_mod_cast (by omega : p ≠ 1)) hε]
    exact partitionRank_le_multilinearBound_of_bias_ge hp3 hd (by norm_num) le_rfl D hD hε m ht
      hbias

end RestrictedAlphabets

end Papers.arxiv_2209_04932
