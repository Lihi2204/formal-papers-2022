module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_07754.CramerAndRamsey
public import Papers.arxiv_2210_07754.PluralityCalculus
public import Papers.arxiv_2210_07754.TypesAndEntropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Coding with Expurgation Lower Bound (`arXiv:2210.07754`)

Formalizes the tilted moment-generating function, saddlepoint equation, Cramér large-deviation
rate, finite-blocklength Chernoff-expurgation coding argument, and capacity/hashing lower bounds
for `arXiv:2210.07754` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Moment generating function and tilted mean**: `randExpurgMGF`, `randExpurgNum`,
   `randExpurgMean`, multinomial expansions (`randExpurgMGF_eq_multinomial`,
   `randExpurgNum_eq_multinomial`, `randExpurgMean_eq_multinomial`), boundary values
   (`randExpurgMGF_zero_eq_one`, `randExpurgMean_zero_eq_thresholdVal`), and strict lower bound
   `randExpurgMGF_gt_pow`.
2. **Saddlepoint existence and positivity**: `antitone_randExpurgMean`, `exists_lambda_star_eq`,
   `randExpurgExponent_pos_of_mean_eq`.
3. **Cramér large-deviation rate for random `L`-tuples**:
   `tendsto_neg_logb_prob_avgListRecRad_le`.
4. **Expurgation achievability bounds**: `listRecCapacity_ge_expurg_of_nonneg`,
   `listRecCapacity_ge_expurg`, `listDecCapacity_ge_blinovsky`,
   `thresholdVal_le_listRecZeroRateThreshold`, `thresholdVal_one_le_listDecZeroRateThreshold`,
   `listRecCapacity_zero_hashing_lb`, and `listRecCapacity_zero_q_hashing_lb`.

## Source correspondence

* `sec-list-rec-lb.tex`:
  * `\label{thm:lb}`: `randExpurgMGF`,
    `randExpurgNum`, `randExpurgMean`, `exists_lambda_star_eq`,
    `randExpurgExponent_pos_of_mean_eq`, `tendsto_neg_logb_prob_avgListRecRad_le`,
    `listRecCapacity_ge_expurg_of_nonneg`, `listRecCapacity_ge_expurg`.
  * `\label{rk:list-rec-lb-recover}`: `randExpurgMGF_eq_multinomial`,
    `randExpurgNum_eq_multinomial`, `randExpurgMean_eq_multinomial`,
    `expurgExponent_eq_multinomial`.
  * `\label{rk:lb-lr-hashing}`: `listRecCapacity_zero_hashing_lb`,
    `listRecCapacity_zero_q_hashing_lb`.
* `list-dec-qary-and-list-rec.tex`:
  * `\label{thm:bli-lb-listdec}`: `listDecCapacity_ge_blinovsky`.
  * `\label{thm:lb-listrec}`: `listRecCapacity_ge_expurg`.
  * `\label{eqn:fredman-komlos-lower}`, `\label{eqn:fredman-komlos-bk}`:
    `listRecCapacity_zero_hashing_lb`, `listRecCapacity_zero_q_hashing_lb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_07754

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. MGF, Tilted Mean, and Multinomial Forms -/

section MGFAndMultinomial

/-- Tilted moment generating function $\mathbb{E}_{X \sim \mathrm{Unif}([q]^L)}
[q^{-\lambda (1 - \mathrm{plur}_\ell(X)/L)}]$ for the random coding with expurgation bound. -/
noncomputable def randExpurgMGF (q ℓ L : ℕ) (lam : ℝ) : ℝ :=
  (q : ℝ) ^ (-(L : ℤ)) *
    ∑ x : Fin L → Fin q, (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L))

/-- Definitional expansion of `randExpurgMGF`. -/
theorem randExpurgMGF_def (q ℓ L : ℕ) (lam : ℝ) :
    randExpurgMGF q ℓ L lam =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ x : Fin L → Fin q, (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L)) := by rfl

/-- Numerator $\mathbb{E}_{X \sim \mathrm{Unif}([q]^L)}
[q^{-\lambda (1 - \mathrm{plur}_\ell(X)/L)} (1 - \mathrm{plur}_\ell(X)/L)]$ of the tilted mean. -/
noncomputable def randExpurgNum (q ℓ L : ℕ) (lam : ℝ) : ℝ :=
  (q : ℝ) ^ (-(L : ℤ)) *
    ∑ x : Fin L → Fin q,
      (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L)

/-- Definitional expansion of `randExpurgNum`. -/
theorem randExpurgNum_def (q ℓ L : ℕ) (lam : ℝ) :
    randExpurgNum q ℓ L lam =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ x : Fin L → Fin q,
          (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L) := by rfl

/-- Tilted mean $\frac{\mathbb{E}[q^{-\lambda \overline{\mathrm{rad}}_\ell(X)}
\overline{\mathrm{rad}}_\ell(X)]}{\mathbb{E}[q^{-\lambda \overline{\mathrm{rad}}_\ell(X)}]}$. -/
noncomputable def randExpurgMean (q ℓ L : ℕ) (lam : ℝ) : ℝ :=
  randExpurgNum q ℓ L lam / randExpurgMGF q ℓ L lam

/-- Definitional expansion of `randExpurgMean`. -/
theorem randExpurgMean_def (q ℓ L : ℕ) (lam : ℝ) :
    randExpurgMean q ℓ L lam = randExpurgNum q ℓ L lam / randExpurgMGF q ℓ L lam := by rfl

/-- Positivity of `randExpurgMGF` for `1 ≤ q`. -/
theorem randExpurgMGF_pos {q ℓ L : ℕ} (hq : 1 ≤ q) (lam : ℝ) :
    0 < randExpurgMGF q ℓ L lam := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [randExpurgMGF_def]
  refine mul_pos (zpow_pos hq0 _) (Finset.sum_pos (fun x _ ↦ rpow_pos_of_pos hq0 _) ?_)
  exact ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩

/-- Multinomial expansion of `randExpurgMGF` over `countTupleSet q L`. -/
theorem randExpurgMGF_eq_multinomial (q ℓ L : ℕ) (lam : ℝ) :
    randExpurgMGF q ℓ L lam =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) := by
  rw [randExpurgMGF_def]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := countTupleSet q L)
    (g := symbolCount) (fun x _ ↦ mem_countTupleSet.mpr (sum_symbolCount x))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ symbolCount x = a),
      (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L)) =
        (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) := fun x hx ↦ by
    rw [ellPlur_def, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fiber_eq_multinomCoeff ha, nsmul_eq_mul]

/-- Multinomial expansion of `randExpurgNum` over `countTupleSet q L`. -/
theorem randExpurgNum_eq_multinomial (q ℓ L : ℕ) (lam : ℝ) :
    randExpurgNum q ℓ L lam =
      (q : ℝ) ^ (-(L : ℤ)) *
        ∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) *
            (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) * (1 - (topSum ℓ a : ℝ) / L) := by
  rw [randExpurgNum_def]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := countTupleSet q L)
    (g := symbolCount) (fun x _ ↦ mem_countTupleSet.mpr (sum_symbolCount x))]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ symbolCount x = a),
      (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L) =
        (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) * (1 - (topSum ℓ a : ℝ) / L) :=
    fun x hx ↦ by rw [ellPlur_def, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_fiber_eq_multinomCoeff ha, nsmul_eq_mul]
  ring

/-- Multinomial ratio form of `randExpurgMean` (`1 ≤ q`). -/
theorem randExpurgMean_eq_multinomial {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) (lam : ℝ) :
    randExpurgMean q ℓ L lam =
      (∑ a ∈ countTupleSet q L,
        (multinomCoeff L a : ℝ) *
          (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) * (1 - (topSum ℓ a : ℝ) / L)) /
      (∑ a ∈ countTupleSet q L,
        (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L))) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [randExpurgMean_def, randExpurgNum_eq_multinomial, randExpurgMGF_eq_multinomial,
    mul_div_mul_left _ _ (zpow_ne_zero _ hq0)]

/-- At `lam = 0`, `randExpurgMGF q ℓ L 0 = 1` for `1 ≤ q`. -/
@[simp]
theorem randExpurgMGF_zero_eq_one {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    randExpurgMGF q ℓ L 0 = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [randExpurgMGF_def]
  simp only [neg_zero, zero_mul, rpow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero L hq0)]

/-- At `lam = 0`, `randExpurgMean q ℓ L 0` equals `thresholdVal q ℓ L` for `1 ≤ ℓ ≤ q` and
`1 ≤ L`. -/
@[simp]
theorem randExpurgMean_zero_eq_thresholdVal {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 1 ≤ L) :
    randExpurgMean q ℓ L 0 = thresholdVal q ℓ L := by
  have hq : 1 ≤ q := hℓ1.trans hℓq
  rw [randExpurgMean_def, randExpurgMGF_zero_eq_one hq, div_one, randExpurgNum_eq_multinomial,
    thresholdVal_eq_multinomial hℓ1 hℓq hL]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

private lemma ellPlur_const {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q) (a : Fin q) :
    ellPlur ℓ (fun _ : Fin L ↦ a) = L := by
  have hsupp : (Finset.univ.filter fun c : Fin q ↦ symbolCount (fun _ : Fin L ↦ a) c ≠ 0) ⊆
      {a} := by
    intro c hc
    rw [Finset.mem_filter, symbolCount_apply, Finset.card_ne_zero] at hc
    obtain ⟨i, hi⟩ := hc.2
    rw [Finset.mem_filter] at hi
    simpa using hi.2.symm
  have hcard : (Finset.univ.filter fun c : Fin q ↦ symbolCount (fun _ : Fin L ↦ a) c ≠ 0).card ≤
      ℓ :=
    (Finset.card_le_card hsupp).trans (by simpa using hℓ1)
  rw [ellPlur_def, topSum_eq_sum_of_card_le hℓq _ hcard, sum_symbolCount]

/-- Strict lower bound `q ^ (-(L - 1 : ℤ)) < randExpurgMGF q ℓ L lam` for `2 ≤ q`,
`1 ≤ ℓ ≤ q`, and `2 ≤ L`, coming from the `q` constant tuples plus at least one non-constant
tuple. -/
theorem randExpurgMGF_gt_pow {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 2 ≤ L) (lam : ℝ) :
    (q : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) < randExpurgMGF q ℓ L lam := by
  have hq0 : (0 : ℝ) < q := by positivity
  let constTup : Fin q → (Fin L → Fin q) := fun a _ ↦ a
  have hconst_inj : Function.Injective constTup := fun a b h ↦
    congr_fun h ⟨0, by omega⟩
  let constSet : Finset (Fin L → Fin q) := Finset.univ.image constTup
  let x₀ : Fin L → Fin q := fun i ↦ if i.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hx₀_notMem : x₀ ∉ constSet := by
    rw [Finset.mem_image]
    rintro ⟨a, -, ha⟩
    have h0 : a.1 = 0 := by
      simpa [constTup, x₀] using congr_arg Fin.val (congr_fun ha ⟨0, by omega⟩)
    have h1 : a.1 = 1 := by
      simpa [constTup, x₀] using congr_arg Fin.val (congr_fun ha ⟨1, by omega⟩)
    omega
  let w : (Fin L → Fin q) → ℝ := fun x ↦ (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L))
  have hw_pos : ∀ x, 0 < w x := fun x ↦ rpow_pos_of_pos hq0 _
  have hconst_sum : ∑ x ∈ constSet, w x = q := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hconst_inj h)]
    have h1 : ∀ a : Fin q, w (constTup a) = 1 := fun a ↦ by
      have hL0 : (L : ℝ) ≠ 0 := by positivity
      dsimp only [w, constTup]
      rw [ellPlur_const hℓ1 hℓq a, div_self hL0, sub_self, mul_zero, rpow_zero]
    simp [h1]
  have hsub : insert x₀ constSet ⊆ Finset.univ := Finset.subset_univ _
  have hsum_gt : (q : ℝ) < ∑ x : Fin L → Fin q, w x := by
    have hle : ∑ x ∈ insert x₀ constSet, w x ≤ ∑ x : Fin L → Fin q, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hw_pos x).le
    rw [Finset.sum_insert hx₀_notMem, hconst_sum] at hle
    linarith [hw_pos x₀]
  have hpow_eq : (q : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) = (q : ℝ) ^ (-(L : ℤ)) * q := by
    have hexp : (-((L - 1 : ℕ) : ℤ)) = -(L : ℤ) + 1 := by omega
    rw [hexp, zpow_add₀ hq0.ne', zpow_one]
  rw [randExpurgMGF_def, hpow_eq]
  exact mul_lt_mul_of_pos_left hsum_gt (zpow_pos hq0 _)

/-- For `2 ≤ q`, `1 ≤ ℓ ≤ q`, `2 ≤ L`, `0 ≤ p`, and `0 ≤ lam`, the expurgated random coding
exponent is strictly less than `L - 1` (so the achieved rate is strictly less than `1`). -/
theorem expurgExponent_lt_sub_one {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 2 ≤ L) {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    -lam * p - Real.logb q (randExpurgMGF q ℓ L lam) < ((L - 1 : ℕ) : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := zpow_pos hq0 _
  have hlt := Real.logb_lt_logb hq1 hpow_pos (randExpurgMGF_gt_pow hq hℓ1 hℓq hL lam)
  rw [← rpow_intCast, Real.logb_rpow hq0 hq1.ne'] at hlt
  have hcast : ((-((L - 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((L - 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast] at hlt
  have hlp : 0 ≤ lam * p := mul_nonneg hlam hp
  linarith

/-- Equivalence between the MGF exponent form and the explicit multinomial form. -/
theorem expurgExponent_eq_multinomial {q ℓ L : ℕ} (hq : 2 ≤ q) (p lam : ℝ) :
    (-lam * p - Real.logb q (randExpurgMGF q ℓ L lam)) / ((L - 1 : ℕ) : ℝ) =
      (L : ℝ) / ((L - 1 : ℕ) : ℝ) -
        (lam * p + Real.logb q (∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)))) /
          ((L - 1 : ℕ) : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  let S : ℝ := ∑ a ∈ countTupleSet q L,
    (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L))
  have hS_pos : 0 < S := by
    let a₀ : Fin q → ℕ := fun i ↦ if i.1 = 0 then L else 0
    have ha₀_mem : a₀ ∈ countTupleSet q L := by
      rw [mem_countTupleSet, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [a₀]
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
        simp [a₀, hb0]
      · simp
    have hterm_nonneg : ∀ a ∈ countTupleSet q L,
        0 ≤ (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)) :=
      fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (rpow_pos_of_pos hq0 _).le
    have hcoeff_pos : 0 < multinomCoeff L a₀ := by
      rw [← card_fiber_eq_multinomCoeff ha₀_mem, Finset.card_pos]
      refine ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      ext c
      simp only [symbolCount_apply, a₀]
      split_ifs with hc
      · have hc0 : c = ⟨0, by omega⟩ := Fin.ext hc
        rw [hc0]
        simp
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro _ _ h
        exact hc (congr_arg Fin.val h.symm)
    have ha₀_pos :
        0 < (multinomCoeff L a₀ : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a₀ : ℝ) / L)) :=
      mul_pos (by exact_mod_cast hcoeff_pos) (rpow_pos_of_pos hq0 _)
    exact lt_of_lt_of_le ha₀_pos (Finset.single_le_sum hterm_nonneg ha₀_mem)
  rw [randExpurgMGF_eq_multinomial]
  change (-lam * p - Real.logb q ((q : ℝ) ^ (-(L : ℤ)) * S)) / ((L - 1 : ℕ) : ℝ) = _
  rw [Real.logb_mul (zpow_ne_zero _ hq0.ne') hS_pos.ne', ← rpow_intCast,
    Real.logb_rpow hq0 hq1.ne']
  push_cast
  ring

end MGFAndMultinomial

/-! ### 2. Saddlepoint Existence, Antitonicity, and Exponent Positivity -/

section Saddlepoint

/-- Continuity of `randExpurgMGF q ℓ L` on `ℝ` (`1 ≤ q`). -/
@[fun_prop]
theorem continuous_randExpurgMGF {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    Continuous (randExpurgMGF q ℓ L) := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [funext (randExpurgMGF_def q ℓ L)]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦ ?_)
  exact Continuous.rpow continuous_const (continuous_neg.mul continuous_const)
    (fun _ ↦ Or.inl hq0.ne')

/-- Continuity of `randExpurgNum q ℓ L` on `ℝ` (`1 ≤ q`). -/
@[fun_prop]
theorem continuous_randExpurgNum {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    Continuous (randExpurgNum q ℓ L) := by
  have hq0 : (0 : ℝ) < q := by positivity
  rw [funext (randExpurgNum_def q ℓ L)]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ ↦ ?_)
  exact (Continuous.rpow continuous_const (continuous_neg.mul continuous_const)
    (fun _ ↦ Or.inl hq0.ne')).mul continuous_const

/-- Continuity of `randExpurgMean q ℓ L` on `ℝ` (`1 ≤ q`). -/
@[fun_prop]
theorem continuous_randExpurgMean {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    Continuous (randExpurgMean q ℓ L) := by
  rw [funext (randExpurgMean_def q ℓ L)]
  exact (continuous_randExpurgNum hq ℓ L).div (continuous_randExpurgMGF hq ℓ L)
    fun lam ↦ (randExpurgMGF_pos hq lam).ne'

private lemma hasDerivAt_q_rpow_neg_mul {q : ℕ} (hq : 1 ≤ q) (c lam : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (q : ℝ) ^ (-u * c)) (-Real.log q * c * (q : ℝ) ^ (-lam * c)) lam := by
  have hq0 : (0 : ℝ) < q := by positivity
  exact (((hasDerivAt_neg lam).mul_const c).const_rpow hq0).congr_deriv (by ring)

private lemma hasDerivAt_randExpurgMGF {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) (lam : ℝ) :
    HasDerivAt (randExpurgMGF q ℓ L) (-Real.log q * randExpurgNum q ℓ L lam) lam := by
  rw [funext (randExpurgMGF_def q ℓ L)]
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ x : Fin L → Fin q, (q : ℝ) ^ (-u * (1 - (ellPlur ℓ x : ℝ) / L)))
      (∑ x : Fin L → Fin q, -Real.log q * (1 - (ellPlur ℓ x : ℝ) / L) *
        (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / L))) lam :=
    HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_q_rpow_neg_mul hq (1 - (ellPlur ℓ x : ℝ) / L) lam
  refine (hsum.const_mul ((q : ℝ) ^ (-(L : ℤ)))).congr_deriv ?_
  rw [randExpurgNum_def, Finset.mul_sum, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private lemma lagrange_identity_nonneg {α : Type*} [Fintype α] (w r : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ (∑ x : α, w x) * (∑ x : α, w x * r x ^ 2) - (∑ x : α, w x * r x) ^ 2 := by
  have hid : 2 * ((∑ x : α, w x) * (∑ x : α, w x * r x ^ 2) - (∑ x : α, w x * r x) ^ 2) =
      ∑ x : α, ∑ y : α, w x * w y * (r x - r y) ^ 2 := by
    have h1 : (∑ x : α, w x) * (∑ y : α, w y * r y ^ 2) =
        ∑ x : α, ∑ y : α, w x * (w y * r y ^ 2) := by rw [Finset.sum_mul_sum]
    have h2 : (∑ x : α, w x * r x ^ 2) * (∑ y : α, w y) =
        ∑ x : α, ∑ y : α, (w x * r x ^ 2) * w y := by rw [Finset.sum_mul_sum]
    have h3 : (∑ x : α, w x * r x) ^ 2 =
        ∑ x : α, ∑ y : α, (w x * r x) * (w y * r y) := by
      rw [sq, Finset.sum_mul_sum]
    rw [show 2 * ((∑ x : α, w x) * (∑ x : α, w x * r x ^ 2) - (∑ x : α, w x * r x) ^ 2) =
        (∑ x : α, w x * r x ^ 2) * (∑ y : α, w y) +
          (∑ x : α, w x) * (∑ y : α, w y * r y ^ 2) - 2 * (∑ x : α, w x * r x) ^ 2 by ring]
    rw [h1, h2, h3, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hnonneg : 0 ≤ ∑ x : α, ∑ y : α, w x * w y * (r x - r y) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)
  linarith

/-- Global antitonicity of `randExpurgMean q ℓ L` on `ℝ` (`1 ≤ q`). -/
theorem antitone_randExpurgMean {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    Antitone (randExpurgMean q ℓ L) := by
  have hq0 : (0 : ℝ) < q := by positivity
  let r : (Fin L → Fin q) → ℝ := fun x ↦ 1 - (ellPlur ℓ x : ℝ) / L
  let S : ℝ → ℝ := fun lam ↦ ∑ x : Fin L → Fin q, (q : ℝ) ^ (-lam * r x)
  let N : ℝ → ℝ := fun lam ↦ ∑ x : Fin L → Fin q, (q : ℝ) ^ (-lam * r x) * r x
  let Q : ℝ → ℝ := fun lam ↦ ∑ x : Fin L → Fin q, (q : ℝ) ^ (-lam * r x) * r x ^ 2
  have hS_pos : ∀ lam, 0 < S lam := fun lam ↦
    Finset.sum_pos (fun x _ ↦ rpow_pos_of_pos hq0 _) ⟨fun _ ↦ ⟨0, hq⟩, Finset.mem_univ _⟩
  have hmean_eq : randExpurgMean q ℓ L = fun lam ↦ N lam / S lam := by
    ext lam
    rw [randExpurgMean_def, randExpurgNum_def, randExpurgMGF_def,
      mul_div_mul_left _ _ (zpow_ne_zero _ hq0.ne')]
  have hderiv : ∀ lam : ℝ, HasDerivAt (fun u ↦ N u / S u)
      (-Real.log q * (S lam * Q lam - (N lam) ^ 2) / (S lam) ^ 2) lam := fun lam ↦ by
    have hS : HasDerivAt S (-Real.log q * N lam) lam := by
      refine (HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_q_rpow_neg_mul hq (r x) lam).congr_deriv ?_
      dsimp only [N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hN : HasDerivAt N (-Real.log q * Q lam) lam := by
      refine (HasDerivAt.fun_sum fun x _ ↦
        (hasDerivAt_q_rpow_neg_mul hq (r x) lam).mul_const (r x)).congr_deriv ?_
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    exact (hN.div hS (hS_pos lam).ne').congr_deriv (by ring)
  rw [hmean_eq]
  refine antitone_of_deriv_nonpos (fun lam ↦ (hderiv lam).differentiableAt) fun lam ↦ ?_
  rw [(hderiv lam).deriv]
  have hlog_nn : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hlag := lagrange_identity_nonneg (fun x ↦ (q : ℝ) ^ (-lam * r x)) r
    (fun x ↦ (rpow_pos_of_pos hq0 _).le)
  have hnum_nonpos : -Real.log q * (S lam * Q lam - (N lam) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog_nn) hlag
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (sq_nonneg _)

/-- Antitonicity of `randExpurgMean q ℓ L` on `[0, ∞)` (`1 ≤ q`). -/
theorem antitoneOn_randExpurgMean {q : ℕ} (hq : 1 ≤ q) (ℓ L : ℕ) :
    AntitoneOn (randExpurgMean q ℓ L) (Set.Ici 0) :=
  (antitone_randExpurgMean hq ℓ L).antitoneOn _

/-- Existence of a positive saddlepoint `λ_* > 0` solving `randExpurgMean q ℓ L λ_* = p` for
`2 ≤ q`, `1 ≤ ℓ < q`, `2 ≤ L`, and `0 < p < thresholdVal q ℓ L`. -/
theorem exists_lambda_star_eq {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp : p < thresholdVal q ℓ L) :
    ∃ lam : ℝ, 0 < lam ∧ randExpurgMean q ℓ L lam = p := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hL0 : (0 : ℝ) < L := by positivity
  have hq_ge1 : 1 ≤ q := by omega
  let B : ℝ := max 1 ((L : ℝ) * ((L : ℝ) - Real.logb q (p / 2)))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMGF_lb : (q : ℝ) ^ (-(L : ℤ)) ≤ randExpurgMGF q ℓ L B := by
    let x₀ : Fin L → Fin q := fun _ ↦ ⟨0, hq_ge1⟩
    rw [randExpurgMGF_def]
    refine le_mul_of_one_le_right (zpow_nonneg hq0.le _) ?_
    have hterm : (1 : ℝ) = (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x₀ : ℝ) / L)) := by
      rw [ellPlur_const hℓ1 hℓq.le _, div_self hL0.ne', sub_self, mul_zero, rpow_zero]
    calc (1 : ℝ) = (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x₀ : ℝ) / L)) := hterm
      _ ≤ ∑ x : Fin L → Fin q, (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) :=
          Finset.single_le_sum
            (f := fun x : Fin L → Fin q ↦ (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)))
            (fun x _ ↦ (rpow_pos_of_pos hq0 _).le) (Finset.mem_univ x₀)
  have hNum_ub : randExpurgNum q ℓ L B ≤ (q : ℝ) ^ (-B / L) := by
    rw [randExpurgNum_def]
    have hterm : ∀ x : Fin L → Fin q,
        (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L) ≤
          (q : ℝ) ^ (-B / L) := fun x ↦ by
      have hell_le : ellPlur ℓ x ≤ L := ellPlur_le ℓ x
      rcases eq_or_lt_of_le hell_le with heq | hlt
      · rw [heq, div_self hL0.ne', sub_self, mul_zero]
        exact (rpow_pos_of_pos hq0 _).le
      · have hge1 : 1 ≤ L - ellPlur ℓ x := by omega
        have hr_ge : (1 : ℝ) / L ≤ 1 - (ellPlur ℓ x : ℝ) / L := by
          have h1 : (ellPlur ℓ x : ℝ) + 1 ≤ L := by exact_mod_cast hlt
          rw [div_le_iff₀ hL0, sub_mul, div_mul_cancel₀ _ hL0.ne', one_mul]
          linarith
        have hr_le : 1 - (ellPlur ℓ x : ℝ) / L ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hL0.le)
        have hexp_le : -B * (1 - (ellPlur ℓ x : ℝ) / L) ≤ -B / L := by
          have hmul := mul_le_mul_of_nonneg_left hr_ge hB_pos.le
          calc -B * (1 - (ellPlur ℓ x : ℝ) / L)
              = -(B * (1 - (ellPlur ℓ x : ℝ) / L)) := by ring
            _ ≤ -(B * (1 / L)) := neg_le_neg hmul
            _ = -B / L := by ring
        have hrpow_le : (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) ≤ (q : ℝ) ^ (-B / L) :=
          rpow_le_rpow_of_exponent_le hq1.le hexp_le
        calc (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L)
            ≤ (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) * 1 :=
              mul_le_mul_of_nonneg_left hr_le (rpow_pos_of_pos hq0 _).le
          _ ≤ (q : ℝ) ^ (-B / L) := by simpa using hrpow_le
    calc (q : ℝ) ^ (-(L : ℤ)) *
          ∑ x : Fin L → Fin q,
            (q : ℝ) ^ (-B * (1 - (ellPlur ℓ x : ℝ) / L)) * (1 - (ellPlur ℓ x : ℝ) / L)
        ≤ (q : ℝ) ^ (-(L : ℤ)) * ∑ _x : Fin L → Fin q, (q : ℝ) ^ (-B / L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x) (zpow_nonneg hq0.le _)
      _ = (q : ℝ) ^ (-B / L) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero L hq0.ne'),
            one_mul]
  have hMean_B : randExpurgMean q ℓ L B < p := by
    have hdiv : randExpurgMean q ℓ L B ≤ (q : ℝ) ^ (-B / L) / (q : ℝ) ^ (-(L : ℤ)) :=
      div_le_div₀ (rpow_pos_of_pos hq0 _).le hNum_ub (zpow_pos hq0 _) hMGF_lb
    have hdiv_eq : (q : ℝ) ^ (-B / L) / (q : ℝ) ^ (-(L : ℤ)) = (q : ℝ) ^ ((L : ℝ) - B / L) := by
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, ← rpow_natCast, ← rpow_add hq0]
      congr 1; ring
    have hexp : (L : ℝ) - B / L ≤ Real.logb q (p / 2) := by
      have hB_ge : (L : ℝ) * ((L : ℝ) - Real.logb q (p / 2)) ≤ B := le_max_right _ _
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hL0]
      linarith
    have hrpow_le : (q : ℝ) ^ ((L : ℝ) - B / L) ≤ p / 2 := by
      calc (q : ℝ) ^ ((L : ℝ) - B / L)
          ≤ (q : ℝ) ^ (Real.logb q (p / 2)) := rpow_le_rpow_of_exponent_le hq1.le hexp
        _ = p / 2 := Real.rpow_logb hq0 hq1.ne' (by positivity)
    linarith [hdiv, hdiv_eq]
  have hMean_0 : p < randExpurgMean q ℓ L 0 := by
    rwa [randExpurgMean_zero_eq_thresholdVal hℓ1 hℓq.le (by omega)]
  have hivt : p ∈ Set.Icc (randExpurgMean q ℓ L B) (randExpurgMean q ℓ L 0) :=
    ⟨hMean_B.le, hMean_0.le⟩
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hB_pos.le (continuous_randExpurgMean hq_ge1 ℓ L).continuousOn hivt
  refine ⟨lam, ?_, hlam_eq⟩
  rcases hlam_mem.1.eq_or_lt with rfl | hpos
  · linarith
  · exact hpos

/-- Positivity of the saddlepoint exponent `-lam * p - Real.logb q (randExpurgMGF q ℓ L lam)`
whenever `0 < lam`, `p < thresholdVal q ℓ L`, and `randExpurgMean q ℓ L lam = p`. -/
theorem randExpurgExponent_pos_of_mean_eq {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 1 ≤ L) {p lam : ℝ} (hlam : 0 < lam) (hp : p < thresholdVal q ℓ L)
    (hmean : randExpurgMean q ℓ L lam = p) :
    0 < -lam * p - Real.logb q (randExpurgMGF q ℓ L lam) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < q := by positivity
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hq_ge1 : 1 ≤ q := by omega
  let F : ℝ → ℝ := fun u ↦ -u * p - Real.logb q (randExpurgMGF q ℓ L u)
  have hF_zero : F 0 = 0 := by
    simp [F, randExpurgMGF_zero_eq_one hq_ge1]
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (randExpurgMean q ℓ L u - p) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * p) (-p) u := by
      simpa using (hasDerivAt_id u).neg.mul_const p
    have hlogb : HasDerivAt (fun t : ℝ ↦ Real.logb q (randExpurgMGF q ℓ L t))
        ((-Real.log q * randExpurgNum q ℓ L u) / (randExpurgMGF q ℓ L u * Real.log q)) u := by
      have hm := hasDerivAt_randExpurgMGF hq_ge1 ℓ L u
      have hlog := hm.log (randExpurgMGF_pos hq_ge1 u).ne'
      have hdiv := hlog.div_const (Real.log q)
      refine hdiv.congr_deriv ?_
      ring
    refine (h1.sub hlogb).congr_deriv ?_
    rw [randExpurgMean_def]
    field_simp [hlogq.ne', (randExpurgMGF_pos hq_ge1 u).ne']
    ring
  have hcont0 : ContinuousAt (randExpurgMean q ℓ L) 0 :=
    (continuous_randExpurgMean hq_ge1 ℓ L).continuousAt
  have h0_gt : p < randExpurgMean q ℓ L 0 := by
    rwa [randExpurgMean_zero_eq_thresholdVal hℓ1 hℓq hL]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), p < randExpurgMean q ℓ L u :=
    hcont0.eventually (lt_mem_nhds h0_gt)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (lam / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hlam) (half_pos hδ₀_pos)
  have hδ_lt : δ < lam := (min_le_left _ _).trans_lt (half_lt_self hlam)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun u : ℝ ↦ -u * p) := continuous_neg.mul continuous_const
    have h2 : Continuous (fun u : ℝ ↦ Real.logb q (randExpurgMGF q ℓ L u)) := by
      change Continuous (fun u : ℝ ↦ Real.log (randExpurgMGF q ℓ L u) / Real.log q)
      exact ((continuous_randExpurgMGF hq_ge1 ℓ L).log
        fun u ↦ (randExpurgMGF_pos hq_ge1 u).ne').div_const _
    exact h1.sub h2
  have hF_delta : 0 < F δ := by
    have hmvt := exists_hasDerivAt_eq_slope F (fun u ↦ randExpurgMean q ℓ L u - p)
      hδ_pos hF_cont.continuousOn (fun u _ ↦ hF_deriv u)
    obtain ⟨c, hc, hceq⟩ := hmvt
    have hc_dist : dist c 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2.trans_le ((min_le_right _ _).trans (half_lt_self hδ₀_pos).le)
    have hc_pos : 0 < randExpurgMean q ℓ L c - p := sub_pos.mpr (hδ₀ hc_dist)
    rw [hF_zero, sub_zero, sub_zero] at hceq
    have hpos : 0 < (F δ) / δ := hceq ▸ hc_pos
    rw [div_pos_iff_of_pos_right hδ_pos] at hpos
    exact hpos
  have hF_lam : F δ ≤ F lam := by
    have hmvt := exists_hasDerivAt_eq_slope F (fun u ↦ randExpurgMean q ℓ L u - p)
      hδ_lt hF_cont.continuousOn (fun u _ ↦ hF_deriv u)
    obtain ⟨c, hc, hceq⟩ := hmvt
    have hc_nn : 0 ≤ randExpurgMean q ℓ L c - p := by
      have hle := antitone_randExpurgMean hq_ge1 ℓ L hc.2.le
      linarith [hmean]
    have hsub_nn : 0 ≤ (F lam - F δ) / (lam - δ) := hceq ▸ hc_nn
    have hpos_den : 0 < lam - δ := sub_pos.mpr hδ_lt
    linarith [(div_nonneg_iff.mp hsub_nn).resolve_right (fun h ↦ by linarith)]
  exact lt_of_lt_of_le hF_delta hF_lam

end Saddlepoint

/-! ### 3. Cramér Large-Deviation Rate of Random `L`-Tuples -/

section CramerRate

/-- **Cramér large-deviation rate of `avgListRecRad` for uniform `[q]^n` `L`-tuples**
(`sec-list-rec-lb.tex:91-97`): under the infinite i.i.d. uniform measure on `ℕ → Fin L → Fin q`,
the normalized negative base-`q` log-probability that the average `ℓ`-radius over the first
`n + 1` coordinates is at most `(n + 1) * p` converges on `EReal` to the one-sided base-`q` Cramér
rate. -/
theorem tendsto_neg_logb_prob_avgListRecRad_le {q : ℕ} (hq : 2 ≤ q) (ℓ : ℕ) {L : ℕ}
    (hL : 1 ≤ L) (p : ℝ) :
    let ν : Measure (Fin L → Fin q) :=
      Measure.uniformOfFinset (Finset.univ : Finset (Fin L → Fin q))
    let μ : Measure (ℕ → Fin L → Fin q) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    Tendsto
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | avgListRecRad ℓ (fun i (k : Fin (n + 1)) ↦ ω (k : ℕ) i) ≤
            ((n + 1 : ℝ)) * p}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal)))
      atTop
      (𝓝 (⨆ lam : {l : ℝ // 0 ≤ l},
        ((-(lam : ℝ) * p - Real.logb q (randExpurgMGF q ℓ L lam) : ℝ) : EReal))) := by
  intro ν μ
  have hq0 : (0 : ℝ) < q := by positivity
  have hq_ge1 : 1 ≤ q := by omega
  have hL0 : (0 : ℝ) < L := by positivity
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    have hcard_pos : 0 < (Finset.univ : Finset (Fin L → Fin q)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      positivity
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)
  have hμ_prob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let r : (Fin L → Fin q) → ℝ := fun y ↦ 1 - (ellPlur ℓ y : ℝ) / L
  let X : ℕ → (ℕ → Fin L → Fin q) → ℝ := fun k ω ↦ r (ω k)
  have hr_meas : Measurable r := measurable_of_finite r
  have hindep : iIndepFun X μ := iIndepFun_infinitePi fun _ ↦ hr_meas
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ := fun k ↦
    { aemeasurable_fst := (hr_meas.comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := (hr_meas.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        have hmap (j : ℕ) : μ.map (X j) = ν.map r := by
          change μ.map (r ∘ fun ω ↦ ω j) = ν.map r
          rw [← Measure.map_map hr_meas (measurable_pi_apply j), Measure.infinitePi_map_eval]
        rw [hmap k, hmap 0] }
  have hint : ∀ lam : ℝ, Integrable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) μ := fun lam ↦ by
    have hX0_bd : ∀ ω, |X 0 ω| ≤ 1 := fun ω ↦ by
      dsimp only [X, r]
      have h0 : 0 ≤ 1 - (ellPlur ℓ (ω 0) : ℝ) / L :=
        sub_nonneg.mpr ((div_le_one hL0).mpr (by exact_mod_cast ellPlur_le ℓ (ω 0)))
      have h1 : 1 - (ellPlur ℓ (ω 0) : ℝ) / L ≤ 1 :=
        sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hL0.le)
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hmeas_pow : Measurable (fun ω ↦ (q : ℝ) ^ (lam * X 0 ω)) :=
      (measurable_of_finite (fun y : Fin L → Fin q ↦ (q : ℝ) ^ (lam * r y))).comp
        (measurable_pi_apply 0)
    refine Integrable.of_mem_Icc 0 ((q : ℝ) ^ |lam|) hmeas_pow.aemeasurable (ae_of_all _ fun ω ↦ ?_)
    have hle_exp : lam * X 0 ω ≤ |lam| := by
      have h1 : lam * X 0 ω ≤ |lam * X 0 ω| := le_abs_self _
      rw [abs_mul] at h1
      nlinarith [abs_nonneg lam, hX0_bd ω]
    exact ⟨(Real.rpow_pos_of_pos hq0 _).le,
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) hle_exp⟩
  have hcr := tendsto_neg_logb_prob_sum_le_cramer (μ := μ) hq hindep hident hint p
  have hset_eq : (fun n : ℕ ↦
      -(ENNReal.log (μ {ω | ∑ k ∈ Finset.range (n + 1), X k ω ≤ ((n + 1 : ℝ)) * p}) /
        (((n + 1 : ℝ) * Real.log q : ℝ) : EReal))) =
      (fun n : ℕ ↦
        -(ENNReal.log (μ {ω | avgListRecRad ℓ (fun i (k : Fin (n + 1)) ↦ ω (k : ℕ) i) ≤
            ((n + 1 : ℝ)) * p}) /
          (((n + 1 : ℝ) * Real.log q : ℝ) : EReal))) := by
    ext n
    have hpred : {ω | ∑ k ∈ Finset.range (n + 1), X k ω ≤ ((n + 1 : ℝ)) * p} =
        {ω | avgListRecRad ℓ (fun i (k : Fin (n + 1)) ↦ ω (k : ℕ) i) ≤ ((n + 1 : ℝ)) * p} := by
      ext ω
      have hsum_eq : ∑ k ∈ Finset.range (n + 1), X k ω =
          avgListRecRad ℓ (fun i (k : Fin (n + 1)) ↦ ω (k : ℕ) i) := by
        rw [avgListRecRad_def, ← Fin.sum_univ_eq_sum_range]
      simp only [Set.mem_ofPred_eq, hsum_eq]
    rw [hpred]
  have hint_eq (lam : ℝ) :
      (∫ ω, (q : ℝ) ^ (-lam * X 0 ω) ∂μ) = randExpurgMGF q ℓ L lam := by
    have hf : Integrable (fun y : Fin L → Fin q ↦ (q : ℝ) ^ (-lam * r y)) ν :=
      Integrable.of_finite
    have hint0 : (∫ ω, (q : ℝ) ^ (-lam * X 0 ω) ∂μ) =
        ∫ y, (q : ℝ) ^ (-lam * r y) ∂ν := by
      have hmeas_eval : AEMeasurable (fun ω : ℕ → Fin L → Fin q ↦ ω 0) μ :=
        (measurable_pi_apply 0).aemeasurable
      have hmeas_f : AEStronglyMeasurable (fun y : Fin L → Fin q ↦ (q : ℝ) ^ (-lam * r y))
          (μ.map (fun ω ↦ ω 0)) :=
        (measurable_of_finite _).aestronglyMeasurable
      change (∫ ω, (fun y ↦ (q : ℝ) ^ (-lam * r y)) (ω 0) ∂μ) = _
      rw [← integral_map hmeas_eval hmeas_f, Measure.infinitePi_map_eval]
    rw [hint0, integral_fintype hf, randExpurgMGF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hreal : ν.real {y} = (q : ℝ) ^ (-(L : ℤ)) := by
      dsimp only [ν]
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ y),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, zpow_neg, zpow_natCast]
    rw [hreal, smul_eq_mul]
  have hsup_eq :
      (⨆ lam : {l : ℝ // 0 ≤ l},
        ((-(lam : ℝ) * p - Real.logb q (∫ ω, (q : ℝ) ^ (-(lam : ℝ) * X 0 ω) ∂μ) : ℝ) : EReal)) =
      (⨆ lam : {l : ℝ // 0 ≤ l},
        ((-(lam : ℝ) * p - Real.logb q (randExpurgMGF q ℓ L lam) : ℝ) : EReal)) :=
    iSup_congr fun lam ↦ by rw [hint_eq]
  rwa [hset_eq, hsup_eq] at hcr

end CramerRate

/-! ### 4. Finite-`n` Chernoff + Expurgation Achievability and Main Bounds -/

section ExpurgationBounds

/-- Elementary finite-counting Chernoff bound for the fraction of `L`-tuples in `Fin n → Fin q`
with `avgListRecRad ℓ xs ≤ n * p`. -/
private lemma card_filter_avgListRecRad_le {q ℓ L n : ℕ} (hq : 1 ≤ q)
    {p lam : ℝ} (hlam : 0 ≤ lam) :
    ((Finset.univ.filter fun xs : Fin L → Fin n → Fin q ↦
        avgListRecRad ℓ xs ≤ (n : ℝ) * p).card : ℝ) ≤
      (q : ℝ) ^ (n * L) * (randExpurgMGF q ℓ L lam) ^ n * (q : ℝ) ^ ((n : ℝ) * lam * p) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let S_bad : Finset (Fin L → Fin n → Fin q) :=
    Finset.univ.filter fun xs ↦ avgListRecRad ℓ xs ≤ (n : ℝ) * p
  let w : (Fin L → Fin n → Fin q) → ℝ := fun xs ↦
    ∏ k : Fin n, (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ (fun i ↦ xs i k) : ℝ) / L))
  have hw_nonneg : ∀ xs, 0 ≤ w xs := fun xs ↦
    Finset.prod_nonneg fun k _ ↦ (rpow_pos_of_pos hq0 _).le
  have hterm_ge : ∀ xs ∈ S_bad, (q : ℝ) ^ (-(n : ℝ) * lam * p) ≤ w xs := fun xs hxs ↦ by
    have hrad : avgListRecRad ℓ xs ≤ (n : ℝ) * p := (Finset.mem_filter.mp hxs).2
    rw [avgListRecRad_def] at hrad
    have hexp_le : -(n : ℝ) * lam * p ≤
        ∑ k : Fin n, (-lam * (1 - (ellPlur ℓ (fun i ↦ xs i k) : ℝ) / L)) := by
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hrad hlam]
    have hprod_eq : w xs =
        (q : ℝ) ^ (∑ k : Fin n, (-lam * (1 - (ellPlur ℓ (fun i ↦ xs i k) : ℝ) / L))) := by
      dsimp only [w]
      rw [rpow_sum_of_pos hq0]
    rw [hprod_eq]
    exact rpow_le_rpow_of_exponent_le hq1 hexp_le
  have hsum_bad : (S_bad.card : ℝ) * (q : ℝ) ^ (-(n : ℝ) * lam * p) ≤
      ∑ xs : Fin L → Fin n → Fin q, w xs := by
    calc (S_bad.card : ℝ) * (q : ℝ) ^ (-(n : ℝ) * lam * p)
        = ∑ _xs ∈ S_bad, (q : ℝ) ^ (-(n : ℝ) * lam * p) := by simp [nsmul_eq_mul]
      _ ≤ ∑ xs ∈ S_bad, w xs := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ xs : Fin L → Fin n → Fin q, w xs :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun xs _ _ ↦ hw_nonneg xs
  have hsum_eq : ∑ xs : Fin L → Fin n → Fin q, w xs =
      (q : ℝ) ^ (n * L) * (randExpurgMGF q ℓ L lam) ^ n := by
    let e : (Fin n → Fin L → Fin q) ≃ (Fin L → Fin n → Fin q) :=
      Equiv.piComm fun _ _ ↦ Fin q
    rw [← Fintype.sum_equiv e (fun ys ↦ ∏ k : Fin n,
        (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ (ys k) : ℝ) / L))) w (fun _ ↦ rfl)]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (y : Fin L → Fin q) ↦
        (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ y : ℝ) / L)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmgf : ∑ y : Fin L → Fin q, (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ y : ℝ) / L)) =
        (q : ℝ) ^ L * randExpurgMGF q ℓ L lam := by
      rw [randExpurgMGF_def, ← mul_assoc, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero L hq0.ne'), one_mul]
    rw [hmgf, mul_pow, ← pow_mul, mul_comm L n]
  rw [hsum_eq] at hsum_bad
  have hpos : 0 < (q : ℝ) ^ (-(n : ℝ) * lam * p) := rpow_pos_of_pos hq0 _
  have hmul := mul_le_mul_of_nonneg_right hsum_bad (rpow_pos_of_pos hq0 ((n : ℝ) * lam * p)).le
  calc (S_bad.card : ℝ)
      = (S_bad.card : ℝ) * ((q : ℝ) ^ (-(n : ℝ) * lam * p) * (q : ℝ) ^ ((n : ℝ) * lam * p)) := by
        rw [← rpow_add hq0, show -(n : ℝ) * lam * p + (n : ℝ) * lam * p = 0 by ring, rpow_zero,
          mul_one]
    _ = ((S_bad.card : ℝ) * (q : ℝ) ^ (-(n : ℝ) * lam * p)) * (q : ℝ) ^ ((n : ℝ) * lam * p) := by
        ring
    _ ≤ (q : ℝ) ^ (n * L) * (randExpurgMGF q ℓ L lam) ^ n * (q : ℝ) ^ ((n : ℝ) * lam * p) := hmul

private lemma card_codebooks_eq_pair {M n q : ℕ} {r₁ r₂ : Fin M} (hneq : r₁ ≠ r₂) :
    (Finset.univ.filter fun cb : Fin M → Fin n → Fin q ↦ cb r₁ = cb r₂).card =
      (q ^ n) ^ (M - 1) := by
  let S := Finset.univ.filter fun cb : Fin M → Fin n → Fin q ↦ cb r₁ = cb r₂
  have hbij : S.card =
      (Finset.univ : Finset ({r : Fin M // r ≠ r₂} → Fin n → Fin q)).card := by
    refine Finset.card_bij (fun cb _ r ↦ cb r.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro cb₁ h₁ cb₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      funext r
      by_cases hr : r = r₂
      · subst hr
        exact (h1.symm.trans (congr_fun heq ⟨r₁, hneq⟩)).trans h2
      · exact congr_fun heq ⟨r, hr⟩
    · intro f _
      refine ⟨fun r ↦ if hr : r = r₂ then f ⟨r₁, hneq⟩ else f ⟨r, hr⟩, ?_, ?_⟩
      · simp [S, hneq]
      · funext ⟨r, hr⟩
        simp [hr]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private lemma card_codebooks_subtuple {M L n q : ℕ} (ι : Fin L → Fin M)
    (hι : Function.Injective ι) (P : (Fin L → Fin n → Fin q) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun cb : Fin M → Fin n → Fin q ↦ P (cb ∘ ι)).card =
      (Finset.univ.filter P).card * (q ^ n) ^ (M - L) := by
  let S_cb := Finset.univ.filter fun cb : Fin M → Fin n → Fin q ↦ P (cb ∘ ι)
  let S_xs := Finset.univ.filter P
  let Rest := {r : Fin M // r ∉ Set.range ι} → Fin n → Fin q
  have hbij : S_cb.card = (S_xs ×ˢ (Finset.univ : Finset Rest)).card := by
    refine Finset.card_bij (fun cb _ ↦ (cb ∘ ι, fun r ↦ cb r.1)) ?_ ?_ ?_
    · intro cb hcb
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcb).2⟩, Finset.mem_univ _⟩
    · intro cb₁ _ cb₂ _ heq
      have hfst := congr_arg Prod.fst heq
      have hsnd := congr_arg Prod.snd heq
      funext r
      by_cases hr : r ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := hr
        exact congr_fun hfst i
      · exact congr_fun hsnd ⟨r, hr⟩
    · rintro ⟨xs, rest⟩ hmem
      have hP : P xs := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      let cb : Fin M → Fin n → Fin q := fun r ↦
        if hr : ∃ i, ι i = r then xs hr.choose else rest ⟨r, fun ⟨i, hi⟩ ↦ hr ⟨i, hi⟩⟩
      have hcomp : cb ∘ ι = xs := by
        funext i
        dsimp only [cb, comp_apply]
        split_ifs with h_ex
        · rw [hι h_ex.choose_spec]
        · exact absurd ⟨i, rfl⟩ h_ex
      refine ⟨cb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp ▸ hP⟩, Prod.ext hcomp ?_⟩
      funext ⟨r, hr⟩
      dsimp only [cb]
      split_ifs with h_ex
      · exact absurd h_ex hr
      · rfl
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  have hrest_card : Fintype.card {r : Fin M // r ∉ Set.range ι} = M - L := by
    have himg : (Finset.univ.image ι).card = L := by
      rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
    have hcompl : Fintype.card {r : Fin M // r ∉ Set.range ι} =
        (Finset.univ \ Finset.univ.image ι).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun r ↦ ⟨r.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
        fun r ↦ ⟨r.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      · simpa using r.2
      · have h := (Finset.mem_sdiff.mp r.2).2
        simpa using h
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, himg]
  rw [hrest_card]

private lemma exists_expurgated_codebook {q ℓ L n M : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L)
    (hM_pos : 0 < M) {p lam : ℝ} (hlam : 0 ≤ lam)
    (hM_pair : (M : ℝ) ^ 2 * (q : ℝ) ^ (-(n : ℤ)) ≤ (1 / 4 : ℝ) * (M : ℝ))
    (hM_list : (M : ℝ) ^ L *
      (q : ℝ) ^ (-(n : ℝ) * (-lam * p - Real.logb q (randExpurgMGF q ℓ L lam))) ≤
        (1 / 4 : ℝ) * (M : ℝ)) :
    ∃ C : Finset (Fin n → Fin q),
      C.Nonempty ∧ (M : ℝ) / 2 ≤ (C.card : ℝ) ∧ IsListRecoverable p ℓ L C := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq_ge1 : 1 ≤ q := by omega
  let E : ℝ := -lam * p - Real.logb q (randExpurgMGF q ℓ L lam)
  let Ω := Fin M → Fin n → Fin q
  have hΩ_pos : 0 < Fintype.card Ω := by
    simp only [Ω, Fintype.card_fun, Fintype.card_fin]
    positivity
  let badPairs : Ω → Finset (Fin M × Fin M) := fun cb ↦
    Finset.univ.filter fun r : Fin M × Fin M ↦ r.1 < r.2 ∧ cb r.1 = cb r.2
  let badLists : Ω → Finset {S : Finset (Fin M) // S.card = L} := fun cb ↦
    Finset.univ.filter fun S ↦
      avgListRecRad ℓ (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) ≤ (n : ℝ) * p
  have hsum_pairs : ∑ cb : Ω, ((badPairs cb).card : ℝ) ≤
      (M : ℝ) ^ 2 * (q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ) := by
    let Pairs : Finset (Fin M × Fin M) := Finset.univ.filter fun r : Fin M × Fin M ↦ r.1 < r.2
    have hswap : ∑ cb : Ω, ((badPairs cb).card : ℝ) =
        ∑ r ∈ Pairs, ((Finset.univ.filter fun cb : Ω ↦ cb r.1 = cb r.2).card : ℝ) := by
      simp only [badPairs, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Pairs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r.1 < r.2
      · simp [hr]
      · simp [hr]
    rw [hswap]
    have hterm : ∀ r ∈ Pairs,
        ((Finset.univ.filter fun cb : Ω ↦ cb r.1 = cb r.2).card : ℝ) =
          (q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ) := fun r hr ↦ by
      have hne : r.1 ≠ r.2 := (Finset.mem_filter.mp hr).2.ne
      rw [card_codebooks_eq_pair hne]
      simp only [Ω, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [zpow_neg, zpow_natCast, ← pow_mul, ← pow_mul,
        show n * (M - 1) = n * M - n by rw [Nat.mul_sub_left_distrib, mul_one],
        pow_sub₀ (q : ℝ) hq0.ne' (Nat.le_mul_of_pos_right n hM_pos)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_Pairs : (Pairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hle : Pairs.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
      exact_mod_cast hle
    calc (Pairs.card : ℝ) * ((q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ))
        ≤ (M : ℝ) ^ 2 * ((q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_Pairs (by positivity)
      _ = (M : ℝ) ^ 2 * (q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ) := by ring
  have hsum_lists : ∑ cb : Ω, ((badLists cb).card : ℝ) ≤
      (M : ℝ) ^ L * (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) := by
    have hswap : ∑ cb : Ω, ((badLists cb).card : ℝ) =
        ∑ S : {S : Finset (Fin M) // S.card = L},
          ((Finset.univ.filter fun cb : Ω ↦
            avgListRecRad ℓ (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) ≤
              (n : ℝ) * p).card : ℝ) := by
      simp only [badLists, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ S : {S : Finset (Fin M) // S.card = L},
        ((Finset.univ.filter fun cb : Ω ↦
          avgListRecRad ℓ (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) ≤ (n : ℝ) * p).card : ℝ) ≤
          (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) := fun S ↦ by
      let ι : Fin L → Fin M := fun i ↦ (S.1.orderIsoOfFin S.2 i).1
      have hι : Function.Injective ι := fun i j hij ↦
        (S.1.orderIsoOfFin S.2).injective (Subtype.ext hij)
      have hLM : L ≤ M := by
        simpa [S.2] using S.1.card_le_univ
      change ((Finset.univ.filter fun cb : Ω ↦
          avgListRecRad ℓ (cb ∘ ι) ≤ (n : ℝ) * p).card : ℝ) ≤ _
      rw [card_codebooks_subtuple ι hι (fun xs ↦ avgListRecRad ℓ xs ≤ (n : ℝ) * p)]
      have hch := card_filter_avgListRecRad_le (q := q) (ℓ := ℓ) (L := L) (n := n)
        hq_ge1 hlam (p := p)
      have hmgf_rpow : (randExpurgMGF q ℓ L lam) ^ n * (q : ℝ) ^ ((n : ℝ) * lam * p) =
          (q : ℝ) ^ (-(n : ℝ) * E) := by
        have hMGF_pos := randExpurgMGF_pos (ℓ := ℓ) (L := L) hq_ge1 lam
        rw [← Real.rpow_logb hq0 hq1.ne' hMGF_pos, ← rpow_natCast, ← rpow_mul hq0.le,
          ← rpow_add hq0]
        congr 1
        dsimp only [E]
        ring
      rw [mul_assoc, hmgf_rpow] at hch
      have hΩ_eq : (q : ℝ) ^ (n * L) * ((q ^ n : ℕ) : ℝ) ^ (M - L) = (Fintype.card Ω : ℝ) := by
        simp only [Ω, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        rw [← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hLM, pow_mul]
      push_cast
      calc ((Finset.univ.filter fun xs : Fin L → Fin n → Fin q ↦
              avgListRecRad ℓ xs ≤ (n : ℝ) * p).card : ℝ) * ((q : ℝ) ^ n) ^ (M - L)
          ≤ ((q : ℝ) ^ (n * L) * (q : ℝ) ^ (-(n : ℝ) * E)) * ((q : ℝ) ^ n) ^ (M - L) :=
            mul_le_mul_of_nonneg_right hch (by positivity)
        _ = (q : ℝ) ^ (-(n : ℝ) * E) * ((q : ℝ) ^ (n * L) * ((q : ℝ) ^ n) ^ (M - L)) := by ring
        _ = (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) := by
            have : ((q : ℝ) ^ n) ^ (M - L) = ((q ^ n : ℕ) : ℝ) ^ (M - L) := by push_cast; rfl
            rw [this, hΩ_eq]
    have hsum_le : (∑ S : {S : Finset (Fin M) // S.card = L},
        ((Finset.univ.filter fun cb : Ω ↦
          avgListRecRad ℓ (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) ≤ (n : ℝ) * p).card : ℝ)) ≤
        ∑ _S : {S : Finset (Fin M) // S.card = L},
          (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) :=
      Finset.sum_le_sum fun S _ ↦ hterm S
    have hcard_S : (Fintype.card {S : Finset (Fin M) // S.card = L} : ℝ) ≤ (M : ℝ) ^ L := by
      have h1 : Fintype.card {S : Finset (Fin M) // S.card = L} = M.choose L := by
        calc Fintype.card {S : Finset (Fin M) // S.card = L}
            = Fintype.card ((Finset.univ : Finset (Fin M)).powersetCard L) :=
              Fintype.card_congr
                ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
                 fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
          _ = M.choose L := by
              rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      exact_mod_cast Nat.choose_le_pow M L
    calc _ ≤ (Fintype.card {S : Finset (Fin M) // S.card = L} : ℝ) *
            ((q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
      _ ≤ (M : ℝ) ^ L * ((q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = (M : ℝ) ^ L * (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) := by ring
  have hsum_tot :
      ∑ cb : Ω, (((badPairs cb).card : ℝ) + ((badLists cb).card : ℝ)) ≤
        ((M : ℝ) / 2) * (Fintype.card Ω : ℝ) := by
    rw [Finset.sum_add_distrib]
    calc ∑ cb : Ω, ((badPairs cb).card : ℝ) + ∑ cb : Ω, ((badLists cb).card : ℝ)
        ≤ (M : ℝ) ^ 2 * (q : ℝ) ^ (-(n : ℤ)) * (Fintype.card Ω : ℝ) +
            (M : ℝ) ^ L * (q : ℝ) ^ (-(n : ℝ) * E) * (Fintype.card Ω : ℝ) :=
          add_le_add hsum_pairs hsum_lists
      _ ≤ (1 / 4 : ℝ) * (M : ℝ) * (Fintype.card Ω : ℝ) +
            (1 / 4 : ℝ) * (M : ℝ) * (Fintype.card Ω : ℝ) := by gcongr
      _ = ((M : ℝ) / 2) * (Fintype.card Ω : ℝ) := by ring
  obtain ⟨cb, hcb⟩ :
      ∃ cb : Ω, ((badPairs cb).card : ℝ) + ((badLists cb).card : ℝ) ≤ (M : ℝ) / 2 := by
    by_contra! hgt
    let cb₀ : Ω := fun _ _ ↦ ⟨0, hq_ge1⟩
    have hsum_gt : ((M : ℝ) / 2) * (Fintype.card Ω : ℝ) <
        ∑ cb : Ω, (((badPairs cb).card : ℝ) + ((badLists cb).card : ℝ)) := by
      have hconst : ((M : ℝ) / 2) * (Fintype.card Ω : ℝ) = ∑ _cb : Ω, ((M : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      rw [hconst]
      exact Finset.sum_lt_sum (fun cb _ ↦ (hgt cb).le) ⟨cb₀, Finset.mem_univ cb₀, hgt cb₀⟩
    linarith
  let minMem : {S : Finset (Fin M) // S.card = L} → Fin M := fun S ↦
    S.1.min' (Finset.card_pos.mp (S.2.symm ▸ by omega))
  let removed : Finset (Fin M) :=
    (badPairs cb).image Prod.fst ∪ (badLists cb).image minMem
  have hrem_le : (removed.card : ℝ) ≤ (M : ℝ) / 2 := by
    have hc : removed.card ≤ (badPairs cb).card + (badLists cb).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact (Nat.cast_le.mpr hc).trans (by push_cast; exact hcb)
  let I : Finset (Fin M) := Finset.univ \ removed
  have hI_real : (M : ℝ) / 2 ≤ (I.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Finset.card_le_univ _ |>.trans (by simp))]
    linarith
  have hI_inj : Set.InjOn cb I := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hmem₁ := Finset.mem_sdiff.mp hr₁
    have hmem₂ := Finset.mem_sdiff.mp hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : (r₁, r₂) ∈ badPairs cb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩
      exact hmem₁.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(r₁, r₂), hp, rfl⟩))
    · have hp : (r₂, r₁) ∈ badPairs cb :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, heq.symm⟩
      exact hmem₂.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(r₂, r₁), hp, rfl⟩))
  let C : Finset (Fin n → Fin q) := I.image cb
  have hC_card : C.card = I.card := Finset.card_image_of_injOn hI_inj
  have hC_ne : C.Nonempty := by
    rw [← Finset.card_pos, hC_card]
    have : (0 : ℝ) < (I.card : ℝ) := lt_of_lt_of_le (by positivity) hI_real
    exact_mod_cast this
  have hC_rec : IsListRecoverable p ℓ L C := by
    rw [isListRecoverable_iff]
    intro Y
    by_contra! hge
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge
    let S_fin : Finset (Fin M) := I.filter fun r ↦ cb r ∈ T
    have hS_img : S_fin.image cb = T := by
      ext y
      simp only [Finset.mem_image, S_fin, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨_, hrT⟩, rfl⟩; exact hrT
      · intro hy
        obtain ⟨r, hrI, rfl⟩ := Finset.mem_image.mp (Finset.inter_subset_left (hT_sub hy))
        exact ⟨r, ⟨hrI, hy⟩, rfl⟩
    have hS_card : S_fin.card = L := by
      rw [← Finset.card_image_of_injOn (hI_inj.mono (Finset.filter_subset _ _)), hS_img, hT_card]
    let S : {U : Finset (Fin M) // U.card = L} := ⟨S_fin, hS_card⟩
    have hS_not_bad : S ∉ badLists cb := by
      intro hbad
      have hmin_mem : minMem S ∈ S_fin := Finset.min'_mem _ _
      have hmin_I : minMem S ∈ I := (Finset.mem_filter.mp hmin_mem).1
      exact (Finset.mem_sdiff.mp hmin_I).2
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hbad, rfl⟩))
    have hrad_gt : (n : ℝ) * p <
        avgListRecRad ℓ (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) := by
      by_contra! hle
      exact hS_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)
    have hdist_le : ∀ i : Fin L,
        (listRecDist (cb (S.1.orderIsoOfFin S.2 i).1) Y : ℝ) ≤ (n : ℝ) * p := fun i ↦ by
      have hmem_S : (S.1.orderIsoOfFin S.2 i).1 ∈ S_fin :=
        (S.1.orderIsoOfFin S.2 i).2
      have hmem_T : cb (S.1.orderIsoOfFin S.2 i).1 ∈ T := (Finset.mem_filter.mp hmem_S).2
      exact mem_listRecBallReal.mp (Finset.mem_of_mem_inter_right (hT_sub hmem_T))
    have havg_le : (∑ i : Fin L,
        (listRecDist (cb (S.1.orderIsoOfFin S.2 i).1) Y : ℝ)) / L ≤ (n : ℝ) * p := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < L)]
      calc ∑ i : Fin L, (listRecDist (cb (S.1.orderIsoOfFin S.2 i).1) Y : ℝ)
          ≤ ∑ _i : Fin L, (n : ℝ) * p := Finset.sum_le_sum fun i _ ↦ hdist_le i
        _ = (n : ℝ) * p * L := by simp [nsmul_eq_mul, mul_comm]
    have hrel := avgListRecRad_le_avg_listRecDist (by omega : 0 < L)
      (fun i ↦ cb (S.1.orderIsoOfFin S.2 i).1) Y
    linarith
  exact ⟨C, hC_ne, hC_card ▸ hI_real, hC_rec⟩

/-- **Elementary finite-counting Chernoff + expurgation bound** (`sec-list-rec-lb.tex:75-135`):
for any `2 ≤ q`, `1 ≤ ℓ ≤ q`, `2 ≤ L`, `0 ≤ p`, and `0 ≤ lam`, the `(p, ℓ, L)_q`-list-recovery
capacity is at least `(-lam * p - Real.logb q (randExpurgMGF q ℓ L lam)) / (L - 1)`. -/
theorem listRecCapacity_ge_expurg_of_nonneg {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ ≤ q) (hL : 2 ≤ L) {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 ≤ lam) :
    (-lam * p - Real.logb q (randExpurgMGF q ℓ L lam)) / ((L - 1 : ℕ) : ℝ) ≤
      listRecCapacity q ℓ L p := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hL_sub_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by
    have : 1 ≤ L - 1 := by omega
    positivity
  let E : ℝ := -lam * p - Real.logb q (randExpurgMGF q ℓ L lam)
  let Rmax : ℝ := E / ((L - 1 : ℕ) : ℝ)
  change Rmax ≤ listRecCapacity q ℓ L p
  rcases le_or_gt Rmax 0 with hle0 | hRmax_pos
  · exact hle0.trans (listRecCapacity_nonneg hq hL ℓ p)
  have hRmax_lt1 : Rmax < 1 := by
    have hE_lt : E < ((L - 1 : ℕ) : ℝ) := expurgExponent_lt_sub_one hq hℓ1 hℓq hL hp hlam
    exact (div_lt_one hL_sub_pos).mpr hE_lt
  refine le_of_forall_lt fun c hc ↦ ?_
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.trans_le (listRecCapacity_nonneg hq hL ℓ p)
  let R' : ℝ := (c + Rmax) / 2
  have hc_lt_R' : c < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < Rmax := by dsimp only [R']; linarith
  let R : ℝ := (R' + Rmax) / 2
  have hR'_lt_R : R' < R := by dsimp only [R]; linarith
  have hR_lt : R < Rmax := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt hc0 (hc_lt_R'.trans hR'_lt_R)
  have hR_lt1 : R < 1 := hR_lt.trans hRmax_lt1
  have hLR_lt_E : ((L - 1 : ℕ) : ℝ) * R < E := by
    have h := (lt_div_iff₀ hL_sub_pos).mp hR_lt
    linarith
  refine hc_lt_R'.trans_le (le_listRecCapacity_of_eventually_le hq ?_)
  have h_rpow_top : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ ((n : ℝ) * R)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (q : ℝ) hq1).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hR_pos)
  have h_ev_q2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * R) :=
    h_rpow_top.eventually_ge_atTop 2
  have h_ev_pair : ∀ᶠ n : ℕ in atTop, (q : ℝ) ^ ((n : ℝ) * (R - 1)) ≤ 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ ((n : ℝ) * (R - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one (q : ℝ) hq1).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hR_lt1))
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have h_ev_list : ∀ᶠ n : ℕ in atTop,
      (q : ℝ) ^ ((n : ℝ) * (((L - 1 : ℕ) : ℝ) * R - E)) ≤ 1 / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (q : ℝ) ^ ((n : ℝ) * (((L - 1 : ℕ) : ℝ) * R - E)))
        atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one (q : ℝ) hq1).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hLR_lt_E))
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have h_ev_rate : ∀ᶠ n : ℕ in atTop, R' ≤ R - Real.logb q 4 / n := by
    have ht : Tendsto (fun n : ℕ ↦ R - Real.logb q 4 / (n : ℝ)) atTop (𝓝 (R - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at ht
    exact ht.eventually (Ici_mem_nhds hR'_lt_R)
  filter_upwards [Filter.eventually_ge_atTop 1, h_ev_q2, h_ev_pair, h_ev_list, h_ev_rate]
    with n hn1 hq2 hpair hlist hrate
  let M : ℕ := ⌊(q : ℝ) ^ ((n : ℝ) * R)⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor hq2
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < M := by positivity
  have hM_le : (M : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * R) := Nat.floor_le (by positivity)
  have hM_ge_half : (1 / 2 : ℝ) * (q : ℝ) ^ ((n : ℝ) * R) ≤ M := by
    have hlt := Nat.lt_floor_add_one ((q : ℝ) ^ ((n : ℝ) * R))
    linarith
  have hM_pair : (M : ℝ) ^ 2 * (q : ℝ) ^ (-(n : ℤ)) ≤ (1 / 4 : ℝ) * (M : ℝ) := by
    have h1 : (M : ℝ) * (q : ℝ) ^ (-(n : ℤ)) ≤ 1 / 4 := by
      have hpow : (q : ℝ) ^ (-(n : ℤ)) = (q : ℝ) ^ (-(n : ℝ)) := by
        rw [← rpow_intCast, Int.cast_neg, Int.cast_natCast]
      calc (M : ℝ) * (q : ℝ) ^ (-(n : ℤ))
          ≤ (q : ℝ) ^ ((n : ℝ) * R) * (q : ℝ) ^ (-(n : ℝ)) := by
            rw [← hpow]
            exact mul_le_mul_of_nonneg_right hM_le (by positivity)
        _ = (q : ℝ) ^ ((n : ℝ) * (R - 1)) := by
            rw [← rpow_add hq0]; congr 1; ring
        _ ≤ 1 / 4 := hpair
    nlinarith [hM_real_pos]
  have hM_list : (M : ℝ) ^ L * (q : ℝ) ^ (-(n : ℝ) * E) ≤ (1 / 4 : ℝ) * (M : ℝ) := by
    have hpow : (M : ℝ) ^ L = (M : ℝ) * (M : ℝ) ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h1 : (M : ℝ) ^ (L - 1) * (q : ℝ) ^ (-(n : ℝ) * E) ≤ 1 / 4 := by
      have hpow_le : (M : ℝ) ^ (L - 1) ≤ ((q : ℝ) ^ ((n : ℝ) * R)) ^ (L - 1) :=
        pow_le_pow_left₀ hM_real_pos.le hM_le (L - 1)
      have hpow_eq : ((q : ℝ) ^ ((n : ℝ) * R)) ^ (L - 1) =
          (q : ℝ) ^ ((n : ℝ) * ((L - 1 : ℕ) : ℝ) * R) := by
        rw [← rpow_natCast, ← rpow_mul hq0.le]
        congr 1; ring
      calc (M : ℝ) ^ (L - 1) * (q : ℝ) ^ (-(n : ℝ) * E)
          ≤ (q : ℝ) ^ ((n : ℝ) * ((L - 1 : ℕ) : ℝ) * R) * (q : ℝ) ^ (-(n : ℝ) * E) :=
            mul_le_mul_of_nonneg_right (hpow_le.trans_eq hpow_eq) (by positivity)
        _ = (q : ℝ) ^ ((n : ℝ) * (((L - 1 : ℕ) : ℝ) * R - E)) := by
            rw [← rpow_add hq0]; congr 1; ring
        _ ≤ 1 / 4 := hlist
    rw [hpow]
    calc (M : ℝ) * (M : ℝ) ^ (L - 1) * (q : ℝ) ^ (-(n : ℝ) * E)
        = (M : ℝ) * ((M : ℝ) ^ (L - 1) * (q : ℝ) ^ (-(n : ℝ) * E)) := by ring
      _ ≤ (M : ℝ) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1 hM_real_pos.le
      _ = (1 / 4 : ℝ) * (M : ℝ) := mul_comm _ _
  obtain ⟨C, hC_ne, hC_real, hC_rec⟩ :=
    exists_expurgated_codebook hq hL hM_pos hlam hM_pair hM_list
  have hC_ge : (1 / 4 : ℝ) * (q : ℝ) ^ ((n : ℝ) * R) ≤ C.card := by linarith
  have hrate_C : R - Real.logb q 4 / n ≤ codeRate q C := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [codeRate_def, le_div_iff₀ hn_pos]
    have hpos_4 : (0 : ℝ) < (1 / 4 : ℝ) * (q : ℝ) ^ ((n : ℝ) * R) := by positivity
    have hlog := Real.logb_le_logb_of_le hq1 hpos_4 hC_ge
    rw [Real.logb_mul (by norm_num) (rpow_pos_of_pos hq0 _).ne',
      Real.logb_rpow hq0 hq1.ne', show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.logb_inv] at hlog
    calc (R - Real.logb q 4 / n) * n
        = -Real.logb q 4 + (n : ℝ) * R := by field_simp [hn_pos.ne']; ring
      _ ≤ Real.logb q C.card := hlog
  exact hrate.trans (hrate_C.trans (le_maxListRecRate hC_ne hC_rec))

/-- **Random coding with expurgation lower bound on list-recovery capacity**: for `2 ≤ q`,
`1 ≤ ℓ < q`, `2 ≤ L`, and `0 < p < thresholdVal q ℓ L`, there exists `lam > 0` solving the
saddlepoint equation `randExpurgMean q ℓ L lam = p` such that both the expectation form and the
multinomial form lower-bound `listRecCapacity q ℓ L p`, and `0 < listRecCapacity q ℓ L p`. -/
theorem listRecCapacity_ge_expurg {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp : p < thresholdVal q ℓ L) :
    ∃ lam : ℝ, 0 < lam ∧ randExpurgMean q ℓ L lam = p ∧
      (-lam * p - Real.logb q (randExpurgMGF q ℓ L lam)) / ((L - 1 : ℕ) : ℝ) ≤
        listRecCapacity q ℓ L p ∧
      ((L : ℝ) / ((L - 1 : ℕ) : ℝ) -
        (lam * p + Real.logb q (∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) * (q : ℝ) ^ (-lam * (1 - (topSum ℓ a : ℝ) / L)))) /
          ((L - 1 : ℕ) : ℝ) ≤ listRecCapacity q ℓ L p) ∧
      0 < listRecCapacity q ℓ L p := by
  obtain ⟨lam, hlam_pos, hmean⟩ := exists_lambda_star_eq hq hℓ1 hℓq hL hp0 hp
  have hexp_pos := randExpurgExponent_pos_of_mean_eq hq hℓ1 hℓq.le (by omega) hlam_pos hp hmean
  have hlb := listRecCapacity_ge_expurg_of_nonneg hq hℓ1 hℓq.le hL hp0.le hlam_pos.le
  have hmult := expurgExponent_eq_multinomial (ℓ := ℓ) (L := L) hq p lam
  have hL_sub_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by
    have : 1 ≤ L - 1 := by omega
    positivity
  have hcap_pos : 0 < listRecCapacity q ℓ L p :=
    lt_of_lt_of_le (div_pos hexp_pos hL_sub_pos) hlb
  exact ⟨lam, hlam_pos, hmean, hlb, hmult ▸ hlb, hcap_pos⟩

/-- **Blinovsky's lower bound on $q$-ary list-decoding capacity**:
specialization of `listRecCapacity_ge_expurg` to `ℓ = 1`. -/
theorem listDecCapacity_ge_blinovsky {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp : p < thresholdVal q 1 L) :
    ∃ lam : ℝ, 0 < lam ∧ randExpurgMean q 1 L lam = p ∧
      ((L : ℝ) / ((L - 1 : ℕ) : ℝ) -
        (lam * p + Real.logb q (∑ a ∈ countTupleSet q L,
          (multinomCoeff L a : ℝ) *
            (q : ℝ) ^ (-lam * (1 - ((Finset.univ.sup a : ℕ) : ℝ) / L)))) /
          ((L - 1 : ℕ) : ℝ) ≤ listDecCapacity q L p) ∧
      0 < listDecCapacity q L p := by
  obtain ⟨lam, hlam_pos, hmean, _, hmult, hcap_pos⟩ :=
    listRecCapacity_ge_expurg hq le_rfl (by omega : 1 < q) hL hp0 hp
  simp only [topSum_one_eq_sup, listRecCapacity_one_eq_listDecCapacity] at hmult hcap_pos
  exact ⟨lam, hlam_pos, hmean, hmult, hcap_pos⟩

/-- Lower bound on the list-recovery zero-rate threshold: `thresholdVal q ℓ L ≤
listRecZeroRateThreshold q ℓ L` for `2 ≤ q`, `1 ≤ ℓ < q`, `2 ≤ L`. -/
theorem thresholdVal_le_listRecZeroRateThreshold {q ℓ L : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : 2 ≤ L) :
    thresholdVal q ℓ L ≤ listRecZeroRateThreshold q ℓ L := by
  have hbdd : BddAbove {p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p} :=
    bddAbove_pos_listRecCapacity hq hL hℓq.le
  refine le_of_forall_lt fun c hc ↦ ?_
  by_cases hthr : thresholdVal q ℓ L ≤ 0
  · have hthr0 : 0 ≤ thresholdVal q ℓ L := by
      rw [thresholdVal_eq_multinomial hℓ1 hℓq.le (by omega)]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a ha ↦ ?_)
      refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
      have htop : topSum ℓ a ≤ L :=
        (topSum_le_sum ℓ a).trans_eq (mem_countTupleSet.mp ha)
      exact (div_le_one (by positivity : (0 : ℝ) < L)).mpr (by exact_mod_cast htop)
    have hthr_eq : thresholdVal q ℓ L = 0 := le_antisymm hthr hthr0
    have hzero : 0 ≤ listRecZeroRateThreshold q ℓ L := by
      rw [listRecZeroRateThreshold_def]
      rcases ({p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p}).eq_empty_or_nonempty with he | hne
      · simp [he]
      · obtain ⟨x, hx⟩ := hne
        exact hx.1.trans (le_csSup hbdd hx)
    linarith
  · push Not at hthr
    let p : ℝ := max ((c + thresholdVal q ℓ L) / 2) (thresholdVal q ℓ L / 2)
    have hp0 : 0 < p := lt_of_lt_of_le (half_pos hthr) (le_max_right _ _)
    have hp_gt : c < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hp_lt : p < thresholdVal q ℓ L := max_lt (by linarith) (half_lt_self hthr)
    obtain ⟨_, _, _, _, _, hcap⟩ := listRecCapacity_ge_expurg hq hℓ1 hℓq hL hp0 hp_lt
    have hp_mem : p ∈ {p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p} := ⟨hp0.le, hcap⟩
    rw [listRecZeroRateThreshold_def]
    exact hp_gt.trans_le (le_csSup hbdd hp_mem)

/-- Lower bound on the list-decoding zero-rate threshold: `thresholdVal q 1 L ≤
listDecZeroRateThreshold q L` for `2 ≤ q`, `2 ≤ L`. -/
theorem thresholdVal_one_le_listDecZeroRateThreshold {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) :
    thresholdVal q 1 L ≤ listDecZeroRateThreshold q L := by
  rw [← listRecZeroRateThreshold_one_eq_listDecZeroRateThreshold]
  exact thresholdVal_le_listRecZeroRateThreshold hq le_rfl (by omega : 1 < q) hL

private lemma ellPlur_succ_eq_ite {q ℓ : ℕ} (hℓ : ℓ + 1 ≤ q) (x : Fin (ℓ + 1) → Fin q) :
    ellPlur ℓ x = if Function.Injective x then ℓ else ℓ + 1 := by
  split_ifs with hinj
  · have hle : ellPlur ℓ x ≤ ℓ := by
      rw [ellPlur_eq_max]
      refine Finset.sup_le fun S hS ↦ ?_
      have hsub : (Finset.univ.filter fun i : Fin (ℓ + 1) ↦ x i ∈ S).image x ⊆ S := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hi).2
      have hcard := (Finset.card_le_card hsub).trans (Finset.mem_powersetCard.mp hS).2.le
      rwa [Finset.card_image_of_injective _ hinj] at hcard
    have hge : ℓ ≤ ellPlur ℓ x := by
      have hi0 : x 0 ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ 0)
      let S : Finset (Fin q) := (Finset.univ.image x).erase (x 0)
      have hScard : S.card = ℓ := by
        rw [Finset.card_erase_of_mem hi0, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hsum : ℓ ≤ ∑ a ∈ S, symbolCount x a := by
        have hsub : Finset.univ.erase (0 : Fin (ℓ + 1)) ⊆
            Finset.univ.filter fun i : Fin (ℓ + 1) ↦ x i ∈ S := fun i hi ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h0 ↦ ?_,
            Finset.mem_image_of_mem x (Finset.mem_univ _)⟩⟩
          exact (Finset.mem_erase.mp hi).1 (hinj h0)
        have hcard_er : (Finset.univ.erase (0 : Fin (ℓ + 1))).card = ℓ := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        have hfib : (Finset.univ.filter fun i : Fin (ℓ + 1) ↦ x i ∈ S).card =
            ∑ a ∈ S, symbolCount x a := by
          rw [Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter fun i : Fin (ℓ + 1) ↦ x i ∈ S)
            (t := S) (f := x) (fun i hi ↦ (Finset.mem_filter.mp hi).2)]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [symbolCount_apply]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩
        calc ℓ = (Finset.univ.erase (0 : Fin (ℓ + 1))).card := hcard_er.symm
          _ ≤ (Finset.univ.filter fun i : Fin (ℓ + 1) ↦ x i ∈ S).card :=
              Finset.card_le_card hsub
          _ = ∑ a ∈ S, symbolCount x a := hfib
      exact hsum.trans (by rw [ellPlur_def]; exact sum_le_topSum hScard (symbolCount x))
    exact le_antisymm hle hge
  · have hlt_img : (Finset.univ.image x).card < ℓ + 1 := by
      by_contra! hge
      have hle : (Finset.univ.image x).card ≤ ℓ + 1 :=
        Finset.card_image_le.trans (by simp)
      have heq : (Finset.univ.image x).card = (Finset.univ : Finset (Fin (ℓ + 1))).card := by
        simpa using le_antisymm hle hge
      exact hinj fun a b hab ↦
        (Finset.card_image_iff.mp heq) (Finset.mem_univ a) (Finset.mem_univ b) hab
    have hsupp : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0).card ≤ ℓ := by
      have hsub : (Finset.univ.filter fun a : Fin q ↦ symbolCount x a ≠ 0) ⊆
          Finset.univ.image x := fun a ha ↦ by
        rw [Finset.mem_filter, symbolCount_apply, Finset.card_ne_zero] at ha
        obtain ⟨i, hi⟩ := ha.2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans (Nat.lt_succ_iff.mp hlt_img)
    rw [ellPlur_def, topSum_eq_sum_of_card_le (by omega) (symbolCount x) hsupp, sum_symbolCount]

/-- **$(q, \ell + 1)$-hashing lower bound**: specializing `listRecCapacity_ge_expurg_of_nonneg`
at `p = 0`,
`L = ℓ + 1`, and taking `lam → ∞` recovers the Fredman–Körner–Marton lower bound for
`(q, ℓ + 1)`-hashing (`2 ≤ q`, `1 ≤ ℓ < q`). -/
theorem listRecCapacity_zero_hashing_lb {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    (1 / (ℓ : ℝ)) * Real.logb q
      (1 / (1 - ((q.choose (ℓ + 1) * (ℓ + 1).factorial : ℕ) : ℝ) / (q : ℝ) ^ (ℓ + 1))) ≤
      listRecCapacity q ℓ (ℓ + 1) 0 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hL1_pos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
  let K : ℕ := q.choose (ℓ + 1) * (ℓ + 1).factorial
  have hK_eq : (Finset.univ.filter fun x : Fin (ℓ + 1) → Fin q ↦ Function.Injective x).card =
      K := by
    have hcard : Fintype.card (Fin (ℓ + 1) ↪ Fin q) = K := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [← hcard]
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg DFunLike.coe h)
      (fun f _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, by ext; rfl⟩)
  have hK_lt : K < q ^ (ℓ + 1) := by
    let x₀ : Fin (ℓ + 1) → Fin q := fun _ ↦ ⟨0, by omega⟩
    have hnot : ¬ Function.Injective x₀ := fun h ↦ by
      have h01 : (0 : ℕ) = 1 :=
        congr_arg Fin.val (@h ⟨0, by omega⟩ ⟨1, by omega⟩ rfl)
      omega
    have hssub : (Finset.univ.filter fun x : Fin (ℓ + 1) → Fin q ↦ Function.Injective x) ⊂
        Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hall
      have hmem : x₀ ∈ Finset.univ := Finset.mem_univ x₀
      rw [← hall, Finset.mem_filter] at hmem
      exact hnot hmem.2
    simpa [hK_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      Finset.card_lt_card hssub
  have hK_le : K ≤ q ^ (ℓ + 1) := hK_lt.le
  let c : ℝ := (K : ℝ) / (q : ℝ) ^ (ℓ + 1)
  have hc_lt1 : c < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hK_lt)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hmgf_eq : ∀ lam : ℝ, randExpurgMGF q ℓ (ℓ + 1) lam =
      1 - c * (1 - (q : ℝ) ^ (-lam / ((ℓ + 1 : ℕ) : ℝ))) := fun lam ↦ by
    rw [randExpurgMGF_def]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (ℓ + 1) → Fin q))
      Function.Injective]
    have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) → Fin q ↦ Function.Injective x),
        (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / (ℓ + 1 : ℕ))) =
        (K : ℝ) * (q : ℝ) ^ (-lam / ((ℓ + 1 : ℕ) : ℝ)) := by
      have hcon : ∀ x ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) → Fin q ↦ Function.Injective x),
          (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / (ℓ + 1 : ℕ))) =
            (q : ℝ) ^ (-lam / ((ℓ + 1 : ℕ) : ℝ)) := fun x hx ↦ by
        rw [ellPlur_succ_eq_ite (by omega) x]
        split_ifs with hinj
        · congr 1
          push_cast
          field_simp [hL1_pos.ne']
          ring
        · exact absurd (Finset.mem_filter.mp hx).2 hinj
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hK_eq, nsmul_eq_mul]
    have hsum2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) → Fin q ↦ ¬ Function.Injective x),
        (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / (ℓ + 1 : ℕ))) =
        ((q ^ (ℓ + 1) - K : ℕ) : ℝ) := by
      have hcon : ∀ x ∈ Finset.univ.filter (fun x : Fin (ℓ + 1) → Fin q ↦ ¬ Function.Injective x),
          (q : ℝ) ^ (-lam * (1 - (ellPlur ℓ x : ℝ) / (ℓ + 1 : ℕ))) = 1 := fun x hx ↦ by
        rw [ellPlur_succ_eq_ite (by omega) x]
        split_ifs with hinj
        · exact absurd hinj (Finset.mem_filter.mp hx).2
        · rw [div_self hL1_pos.ne', sub_self, mul_zero, rpow_zero]
      have hcard_not : (Finset.univ.filter
          (fun x : Fin (ℓ + 1) → Fin q ↦ ¬ Function.Injective x)).card = q ^ (ℓ + 1) - K := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (ℓ + 1) → Fin q))) (p := Function.Injective)
        simp only [hK_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
        omega
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcard_not, nsmul_eq_mul, mul_one]
    rw [hsum1, hsum2, Nat.cast_sub hK_le, Nat.cast_pow, zpow_neg, zpow_natCast]
    have hqpow : (q : ℝ) ^ (ℓ + 1) ≠ 0 := by positivity
    dsimp only [c]
    field_simp [hqpow]
    ring
  let g : ℝ → ℝ := fun lam ↦
    (-lam * 0 - Real.logb q (randExpurgMGF q ℓ (ℓ + 1) lam)) / (((ℓ + 1 - 1 : ℕ) : ℝ))
  have hge : ∀ᶠ lam : ℝ in atTop, g lam ≤ listRecCapacity q ℓ (ℓ + 1) 0 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
    exact listRecCapacity_ge_expurg_of_nonneg hq hℓ1 hℓq.le (by omega) le_rfl hlam
  have hlim : Tendsto g atTop
      (𝓝 ((1 / (ℓ : ℝ)) * Real.logb q (1 / (1 - c)))) := by
    have hrpow : Tendsto (fun lam : ℝ ↦ (q : ℝ) ^ (-lam / ((ℓ + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one (q : ℝ) hq1).comp
        (tendsto_neg_atTop_atBot.atBot_div_const hL1_pos)
    have hmgf_lim : Tendsto (fun lam : ℝ ↦ randExpurgMGF q ℓ (ℓ + 1) lam) atTop (𝓝 (1 - c)) := by
      simp_rw [hmgf_eq]
      have h_eq : 1 - c = 1 - c * (1 - 0) := by ring
      rw [h_eq]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hrpow))
    have hlog_lim : Tendsto (fun lam : ℝ ↦ Real.logb q (randExpurgMGF q ℓ (ℓ + 1) lam))
        atTop (𝓝 (Real.logb q (1 - c))) := by
      have hcont : ContinuousAt (Real.logb q) (1 - c) := by
        change ContinuousAt (fun x : ℝ ↦ Real.log x / Real.log q) (1 - c)
        exact (Real.continuousAt_log h1c_pos.ne').div_const _
      exact hcont.tendsto.comp hmgf_lim
    have hlim_eq : (1 / (ℓ : ℝ)) * Real.logb q (1 / (1 - c)) =
        (0 - Real.logb q (1 - c)) / (((ℓ + 1 - 1 : ℕ) : ℝ)) := by
      simp_rw [one_div, Real.logb_inv, show ℓ + 1 - 1 = ℓ by omega]
      ring
    rw [hlim_eq]
    have hg_eq : g = fun lam ↦ (0 - Real.logb q (randExpurgMGF q ℓ (ℓ + 1) lam)) /
        (((ℓ + 1 - 1 : ℕ) : ℝ)) := by
      ext lam; simp [g]
    rw [hg_eq]
    exact (tendsto_const_nhds.sub hlog_lim).div_const _
  exact le_of_tendsto hlim hge

/-- **$q$-hashing specialization**: for `2 ≤ q`, setting `ℓ = q - 1` yields
`1 / (q - 1) * log_q (1 / (1 - q! / q^q)) ≤ listRecCapacity q (q - 1) q 0`. -/
theorem listRecCapacity_zero_q_hashing_lb {q : ℕ} (hq : 2 ≤ q) :
    (1 / ((q - 1 : ℕ) : ℝ)) * Real.logb q
      (1 / (1 - (q.factorial : ℝ) / (q : ℝ) ^ q)) ≤
      listRecCapacity q (q - 1) q 0 := by
  have h := listRecCapacity_zero_hashing_lb (q := q) (ℓ := q - 1) hq (by omega) (by omega)
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.choose_self] using h

end ExpurgationBounds

end Papers.arxiv_2210_07754
