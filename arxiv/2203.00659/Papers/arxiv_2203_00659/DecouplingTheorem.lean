module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Generalized Hanson-Wright
   Inequality for Random Tensors", arXiv:2203.00659, https://arxiv.org/abs/2203.00659. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00659.DecouplingLemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Tail Probability Decoupling Inequality for Random Tensor U-Statistics

This module formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
Theorem `\ref{thm:decoupling}` (Eq. `\eqref{eq1:thm:decoupling}`, lines 705–822) of
*Generalized Hanson-Wright Inequality for Random Tensors* (`arXiv:2203.00659v2`,
`Gen_HW_E_Prod_v2.tex`), via the de la Peña–Montgomery-Smith Rademacher swap and strong induction
argument built on `DecouplingLemmas`.

## Main declarations

* `decouplingConst`, `one_le_decouplingConst`, `decouplingConst_pos`: explicit universal
  decoupling constant `D_m` depending only on the U-statistic order `m`.
* `prob_uStat_kyFanNorm_gt_le_decoupled`: Theorem `\ref{thm:decoupling}` for `2 ≤ m`, `m ≤ n`,
  `0 < θ`, independent measurable random tensors `X : Fin n → Ω → EinsteinTensor I I ℂ`,
  `m` independent copies `Xcopy`, and measurable `m`-variable tensor kernels `f` (stated in full
  generality without restricting `f` to Hermitian values, hence covering Hermitian kernels as a
  special case).
* `prob_uStat_kyFanNorm_gt_le_decoupled_pi`: specialization to the canonical `m`-fold product
  probability space `(Fin m → Ω, Measure.pi (fun _ ↦ P))` with `Xcopy j i ω := X i (ω j)` for
  general `n`.

## Source correspondence

`Gen_HW_E_Prod_v2.tex` (`arXiv:2203.00659v2`):
* Theorem `\ref{thm:decoupling}`, Eq. `\eqref{eq1:thm:decoupling}` (lines 705–822):
  `decouplingConst`, `decouplingConst_pos`, `prob_uStat_kyFanNorm_gt_le_decoupled`,
  `prob_uStat_kyFanNorm_gt_le_decoupled_pi`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_00659

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section DecouplingConst

/-- Explicit universal decoupling constant `D_m` depending only on the U-statistic order `m`. -/
noncomputable def decouplingConst : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    3 * (4 * (9 : ℝ) ^ (m + 2) + 1) * (2 : ℝ) ^ (m + 2) *
      ∑ j : Fin (m + 1), decouplingConst (j.1 + 1) * decouplingConst (m + 1 - j.1)
decreasing_by all_goals omega

/-- The universal decoupling constant satisfies `1 ≤ decouplingConst m` for all `m`. -/
theorem one_le_decouplingConst : ∀ m : ℕ, 1 ≤ decouplingConst m
  | 0 => by simp [decouplingConst]
  | 1 => by simp [decouplingConst]
  | m + 2 => by
    rw [decouplingConst]
    have hprev : ∀ j : Fin (m + 1),
        0 ≤ decouplingConst (j.1 + 1) * decouplingConst (m + 1 - j.1) := fun j ↦
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_decouplingConst (j.1 + 1)))
        ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_decouplingConst (m + 1 - j.1)))
    have h0 : 1 ≤ decouplingConst (0 + 1) * decouplingConst (m + 1 - 0) := by
      simpa using mul_le_mul (one_le_decouplingConst 1) (one_le_decouplingConst (m + 1))
        (by norm_num) (by linarith [one_le_decouplingConst 1])
    have hsum : 1 ≤ ∑ j : Fin (m + 1),
        decouplingConst (j.1 + 1) * decouplingConst (m + 1 - j.1) :=
      h0.trans (Finset.single_le_sum (fun j _ ↦ hprev j) (Finset.mem_univ (0 : Fin (m + 1))))
    have hpre : (1 : ℝ) ≤ 3 * (4 * (9 : ℝ) ^ (m + 2) + 1) * (2 : ℝ) ^ (m + 2) := by
      have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
      nlinarith
    exact one_le_mul_of_one_le_of_one_le hpre hsum
decreasing_by all_goals omega

/-- Positivity of the universal decoupling constant `decouplingConst m`. -/
theorem decouplingConst_pos (m : ℕ) : 0 < decouplingConst m :=
  (by norm_num : (0 : ℝ) < 1).trans_le (one_le_decouplingConst m)

private lemma decouplingConst_mul_le (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m + 2) :
    decouplingConst a * decouplingConst b ≤
      ∑ j : Fin (m + 1), decouplingConst (j.1 + 1) * decouplingConst (m + 1 - j.1) := by
  let j₀ : Fin (m + 1) := ⟨a - 1, by omega⟩
  have h1 : j₀.1 + 1 = a := by simp [j₀]; omega
  have h2 : m + 1 - j₀.1 = b := by simp [j₀]; omega
  calc decouplingConst a * decouplingConst b
      = decouplingConst (j₀.1 + 1) * decouplingConst (m + 1 - j₀.1) := by rw [h1, h2]
    _ ≤ ∑ j : Fin (m + 1), decouplingConst (j.1 + 1) * decouplingConst (m + 1 - j.1) :=
        Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (decouplingConst_pos (j.1 + 1)).le
            (decouplingConst_pos (m + 1 - j.1)).le)
          (Finset.mem_univ j₀)

private lemma decouplingConst_step_le {m a b : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = m) :
    (3 / 2 : ℝ) * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m * (decouplingConst a * decouplingConst b) ≤
      decouplingConst m := by
  rcases m with _ | _ | m₀
  · omega
  · omega
  · have hsum_ab := decouplingConst_mul_le a b m₀ ha hb hab
    have h29 : (2 : ℝ) ^ (m₀ + 2) ≤ (9 : ℝ) ^ (m₀ + 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hlin : (3 / 2 : ℝ) * ((2 : ℝ) ^ (m₀ + 2) - 1) ≤ 3 * (4 * (9 : ℝ) ^ (m₀ + 2) + 1) := by
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m₀ + 2)]
    have hpref : (3 / 2 : ℝ) * ((2 : ℝ) ^ (m₀ + 2) - 1) * (2 : ℝ) ^ (m₀ + 2) ≤
        3 * (4 * (9 : ℝ) ^ (m₀ + 2) + 1) * (2 : ℝ) ^ (m₀ + 2) :=
      mul_le_mul_of_nonneg_right hlin (by positivity)
    rw [decouplingConst]
    exact mul_le_mul hpref hsum_ab
      (mul_nonneg (decouplingConst_pos a).le (decouplingConst_pos b).le) (by positivity)

end DecouplingConst

section BoolCoinAndSwap

private noncomputable def boolCoin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma boolCoin_univ : boolCoin Set.univ = 1 := by
  rw [boolCoin, smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_bool]
  simpa using ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)

private def radSign (b : Bool) : ℝ := if b then -1 else 1

private lemma boolCoin_map_radSign :
    boolCoin.map radSign = TauCeti.Probability.rademacherMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_from_top hs, TauCeti.Probability.rademacherMeasure_eq,
    boolCoin, smul_apply, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs]
  let t : Finset Bool := Finset.univ.filter fun b ↦ radSign b ∈ s
  have hpre : radSign ⁻¹' s = (t : Set Bool) := by ext b; simp [t]
  rw [hpre, Measure.count_apply_finset, smul_eq_mul]
  have hcard : (t.card : ℝ≥0∞) =
      (if (1 : ℝ) ∈ s then 1 else 0) + (if (-1 : ℝ) ∈ s then 1 else 0) := by
    have hc : t.card = (if (1 : ℝ) ∈ s then 1 else 0) + (if (-1 : ℝ) ∈ s then 1 else 0) := by
      dsimp only [t]
      rw [Finset.card_filter, Fintype.sum_bool]
      simp [radSign, add_comm]
    rw [hc]
    push_cast
    simp
  rw [hcard]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s
  all_goals simp [h1, h2, Set.indicator]
  · ring

private noncomputable def radCube (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦ boolCoin)

private lemma radCube_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (radCube n) := by
  let _ : IsProbabilityMeasure boolCoin := ⟨boolCoin_univ⟩
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n ↦ boolCoin)))

private lemma radCube_map_eval (n : ℕ) (i : Fin n) :
    (radCube n).map (fun ρ ↦ radSign (ρ i)) = TauCeti.Probability.rademacherMeasure := by
  let _ : IsProbabilityMeasure boolCoin := ⟨boolCoin_univ⟩
  have hcomp : (fun ρ : Fin n → Bool ↦ radSign (ρ i)) = radSign ∘ Function.eval i := rfl
  rw [hcomp, ← Measure.map_map measurable_from_top (measurable_pi_apply i), radCube,
    (measurePreserving_eval (fun _ : Fin n ↦ boolCoin) i).map_eq, boolCoin_map_radSign]

private lemma radCube_iIndepFun (n : ℕ) :
    iIndepFun (fun i (ρ : Fin n → Bool) ↦ radSign (ρ i)) (radCube n) := by
  let _ : IsProbabilityMeasure boolCoin := ⟨boolCoin_univ⟩
  exact iIndepFun_pi fun _ ↦ measurable_from_top.aemeasurable

private def swapPair {E : Type*} {n : ℕ} (ρ : Fin n → Bool) (p : (Fin n → E) × (Fin n → E)) :
    (Fin n → E) × (Fin n → E) :=
  (fun i ↦ if ρ i then p.2 i else p.1 i, fun i ↦ if ρ i then p.1 i else p.2 i)

private lemma measurePreserving_swapPair {E : Type*} [MeasurableSpace E] {n : ℕ}
    (μ : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (ρ : Fin n → Bool) :
    MeasurePreserving (swapPair ρ) ((Measure.pi μ).prod (Measure.pi μ))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  let φ := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  have mp_φ : MeasurePreserving φ (Measure.pi fun i ↦ (μ i).prod (μ i))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin n) μ μ
  let flip : Bool → E × E → E × E := fun b q ↦ if b then q.swap else q
  have mp_flip (i : Fin n) : MeasurePreserving (flip (ρ i)) ((μ i).prod (μ i))
      ((μ i).prod (μ i)) := by
    cases h : ρ i
    · have hid : flip false = id := funext fun q ↦ rfl
      rw [hid]
      exact MeasurePreserving.id ((μ i).prod (μ i))
    · have hsw : flip true = Prod.swap := funext fun q ↦ rfl
      rw [hsw]
      exact ⟨measurable_swap, Measure.prod_swap⟩
  have mp_pi : MeasurePreserving (fun g (i : Fin n) ↦ flip (ρ i) (g i))
      (Measure.pi fun i ↦ (μ i).prod (μ i)) (Measure.pi fun i ↦ (μ i).prod (μ i)) :=
    measurePreserving_pi _ _ mp_flip
  have hcomp : swapPair ρ = (φ ∘ fun g i ↦ flip (ρ i) (g i)) ∘ φ.symm := by
    ext p i <;>
    · simp only [Function.comp_apply, swapPair, φ, MeasurableEquiv.arrowProdEquivProdArrow,
        MeasurableEquiv.coe_mk, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, flip]
      cases ρ i <;> rfl
  rw [hcomp]
  exact mp_φ.comp (mp_pi.comp mp_φ.symm)

private lemma measurable_swapPair_joint {E : Type*} [MeasurableSpace E] {n : ℕ} :
    Measurable (fun q : ((Fin n → E) × (Fin n → E)) × (Fin n → Bool) ↦
      swapPair q.2 q.1) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun i ↦ ?_
    exact Measurable.ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst.snd)
      ((measurable_pi_apply i).comp measurable_fst.fst)
  · refine Measurable.of_eval fun i ↦ ?_
    exact Measurable.ite
      ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst.fst)
      ((measurable_pi_apply i).comp measurable_fst.snd)

end BoolCoinAndSwap

section ChaosIdentityAndUStatHelpers

private abbrev Idx (m n : ℕ) : Type := { p : Fin m → Fin n // Function.Injective p }

private lemma measurable_finset_sum_einsteinTensor {α X : Type*} [MeasurableSpace X]
    {M : ℕ} {I : Fin M → ℕ} (s : Finset α) (g : α → X → EinsteinTensor I I ℂ)
    (hg : ∀ a ∈ s, Measurable (g a)) :
    Measurable (fun x ↦ ∑ a ∈ s, g a x) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum s fun a ha ↦ (hg a ha).eval_matrix

private lemma measurable_uStat_eval {X : Type*} [MeasurableSpace X] {M m n k' : ℕ}
    {I : Fin M → ℕ} (j : Fin m → Fin k')
    (x : X → Fin k' → Fin n → EinsteinTensor I I ℂ) (hx : Measurable x)
    (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hf : ∀ p, Measurable (f p)) :
    Measurable (fun ω ↦ ∑ p : Idx m n, f p (fun r ↦ x ω (j r) (p.1 r))) := by
  refine measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦ (hf p).comp ?_
  exact Measurable.of_eval fun r ↦
    (measurable_pi_apply (p.1 r)).comp ((measurable_pi_apply (j r)).comp hx)

private def pickPair {E : Type*} {n : ℕ} (x₁ x₂ : Fin n → E) (b : Bool) : Fin n → E :=
  if b then x₂ else x₁

private def zPair {E : Type*} {n : ℕ} (x₁ x₂ : Fin n → E) (ρ : Fin n → Bool) (b : Bool) :
    Fin n → E :=
  if b then (swapPair ρ (x₁, x₂)).2 else (swapPair ρ (x₁, x₂)).1

private lemma zPair_eq_pickPair {E : Type*} {n : ℕ} (x₁ x₂ : Fin n → E) (ρ : Fin n → Bool)
    (b : Bool) (i : Fin n) :
    zPair x₁ x₂ ρ b i = pickPair x₁ x₂ (xor b (ρ i)) i := by
  cases b <;> cases h : ρ i <;> simp [zPair, swapPair, pickPair, h]

private def radWeight (b j : Bool) (t : ℝ) : ℝ := if j = b then 1 + t else 1 - t

private def radCoeffSign (b j : Bool) : ℝ := if j = b then 1 else -1

private lemma radWeight_eq_one_add (b j : Bool) (t : ℝ) :
    radWeight b j t = 1 + radCoeffSign b j * t := by
  dsimp only [radWeight, radCoeffSign]
  split_ifs <;> ring

private lemma radWeight_radSign (b j c : Bool) :
    radWeight b j (radSign c) = if j = xor b c then (2 : ℝ) else 0 := by
  cases b <;> cases j <;> cases c <;> simp [radWeight, radSign] <;> norm_num

private def restrictInj {m n d : ℕ} (p : Idx m n) (S : Finset (Fin m)) (hS : S.card = d + 1) :
    Idx (d + 1) n :=
  ⟨p.1 ∘ S.orderEmbOfFin hS, p.2.comp (S.orderEmbOfFin hS).injective⟩

private lemma prod_restrictInj {m n d : ℕ} (p : Idx m n) (S : Finset (Fin m)) (hS : S.card = d + 1)
    (g : Fin n → ℝ) :
    ∏ a : Fin (d + 1), g ((restrictInj p S hS).1 a) = ∏ r ∈ S, g (p.1 r) := by
  have himg : (Finset.univ : Finset (Fin (d + 1))).image (S.orderEmbOfFin hS) = S := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact Finset.orderEmbOfFin_mem S hS a
    · intro hr
      have hrg : r ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin S hS]
        exact hr
      exact hrg
  calc ∏ a : Fin (d + 1), g ((restrictInj p S hS).1 a)
      = ∏ a : Fin (d + 1), g (p.1 (S.orderEmbOfFin hS a)) := rfl
    _ = ∏ r ∈ (Finset.univ : Finset (Fin (d + 1))).image (S.orderEmbOfFin hS), g (p.1 r) :=
        (Finset.prod_image (f := fun r ↦ g (p.1 r))
          (fun a _ b _ h ↦ (S.orderEmbOfFin hS).injective h)).symm
    _ = ∏ r ∈ S, g (p.1 r) := by rw [himg]

private noncomputable def chaosCoeff {M m n : ℕ} {I : Fin M → ℕ}
    (l₀ : Fin m → Bool) (x₁ x₂ : Fin n → EinsteinTensor I I ℂ)
    (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (d : Fin m) (q : Idx (d.1 + 1) n) : EinsteinTensor I I ℂ :=
  ∑ p : Idx m n, ∑ S : { S : Finset (Fin m) // S.card = d.1 + 1 },
    if restrictInj p S.1 S.2 = q then
      ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
        f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))
    else 0

private lemma eq4_rademacher_chaos_expansion {M m n : ℕ} {I : Fin M → ℕ}
    (l₀ : Fin m → Bool) (x₁ x₂ : Fin n → EinsteinTensor I I ℂ) (ρ : Fin n → Bool)
    (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ) :
    ((2 : ℝ) ^ m) • ∑ p : Idx m n, f p (fun r ↦ zPair x₁ x₂ ρ (l₀ r) (p.1 r)) =
      (∑ j : Fin m → Bool, ∑ p : Idx m n, f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))) +
        ∑ d : Fin m, ∑ q : Idx (d.1 + 1) n,
          (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) • chaosCoeff l₀ x₁ x₂ f d q := by
  have hterm (p : Idx m n) :
      ((2 : ℝ) ^ m) • f p (fun r ↦ zPair x₁ x₂ ρ (l₀ r) (p.1 r)) =
        ∑ j : Fin m → Bool,
          (∏ r : Fin m, radWeight (l₀ r) (j r) (radSign (ρ (p.1 r)))) •
            f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r)) := by
    let j₀ : Fin m → Bool := fun r ↦ xor (l₀ r) (ρ (p.1 r))
    symm
    refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans
      ?_
    · have hdiff : ∃ r : Fin m, j r ≠ xor (l₀ r) (ρ (p.1 r)) := by
        by_contra! hall
        exact hj (funext hall)
      obtain ⟨r, hr⟩ := hdiff
      have hzero : radWeight (l₀ r) (j r) (radSign (ρ (p.1 r))) = 0 := by
        simp [radWeight_radSign, hr]
      rw [Finset.prod_eq_zero (Finset.mem_univ r) hzero, zero_smul]
    · have hprod : ∏ r : Fin m, radWeight (l₀ r) (j₀ r) (radSign (ρ (p.1 r))) = (2 : ℝ) ^ m := by
        calc ∏ r : Fin m, radWeight (l₀ r) (j₀ r) (radSign (ρ (p.1 r)))
            = ∏ r : Fin m, (2 : ℝ) :=
              Finset.prod_congr rfl fun r _ ↦ by simp [radWeight_radSign, j₀]
          _ = (2 : ℝ) ^ m := by simp
      have harg : (fun r ↦ pickPair x₁ x₂ (j₀ r) (p.1 r)) =
          (fun r ↦ zPair x₁ x₂ ρ (l₀ r) (p.1 r)) :=
        funext fun r ↦ (zPair_eq_pickPair x₁ x₂ ρ (l₀ r) (p.1 r)).symm
      rw [hprod, harg]
  rw [Finset.smul_sum]
  simp_rw [hterm]
  have hexpand (p : Idx m n) (j : Fin m → Bool) :
      (∏ r : Fin m, radWeight (l₀ r) (j r) (radSign (ρ (p.1 r)))) •
        f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r)) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((∏ r ∈ S, radCoeffSign (l₀ r) (j r)) * ∏ r ∈ S, radSign (ρ (p.1 r))) •
          f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r)) := by
    have hprod : ∏ r : Fin m, radWeight (l₀ r) (j r) (radSign (ρ (p.1 r))) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          (∏ r ∈ S, radCoeffSign (l₀ r) (j r)) * ∏ r ∈ S, radSign (ρ (p.1 r)) := by
      simp_rw [radWeight_eq_one_add, Finset.prod_one_add, Finset.prod_mul_distrib]
    rw [hprod, Finset.sum_smul]
  simp_rw [hexpand]
  have hsplit (g : Finset (Fin m) → EinsteinTensor I I ℂ) :
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, g S =
        g ∅ + ∑ d : Fin m, ∑ S : { S : Finset (Fin m) // S.card = d.1 + 1 }, g S.1 := by
    have hempty : (∅ : Finset (Fin m)) ∈ (Finset.univ : Finset (Fin m)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hempty]
    congr 1
    let φ : (Σ d : Fin m, { S : Finset (Fin m) // S.card = d.1 + 1 }) → Finset (Fin m) :=
      fun x ↦ x.2.1
    symm
    rw [Finset.sum_sigma' (Finset.univ : Finset (Fin m))
      (fun d : Fin m ↦ (Finset.univ : Finset { S : Finset (Fin m) // S.card = d.1 + 1 }))
      (fun _ S ↦ g S.1)]
    refine Finset.sum_nbij φ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x _
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, φ]
      intro h0
      have hcard := x.2.2
      rw [h0, Finset.card_empty] at hcard
      omega
    · intro x _ y _ hxy
      rcases x with ⟨dx, ⟨Sx, hSx⟩⟩
      rcases y with ⟨dy, ⟨Sy, hSy⟩⟩
      dsimp only [φ] at hxy
      subst hxy
      have hdx : dx = dy := Fin.ext (by omega)
      subst hdx
      rfl
    · intro S hS
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_powerset,
        Finset.subset_univ, Set.mem_singleton_iff] at hS
      have hne : S ≠ ∅ := hS.2
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      have hmem : S.card - 1 < m := by omega
      have hcard_eq : S.card = (⟨S.card - 1, hmem⟩ : Fin m).1 + 1 := by dsimp; omega
      exact ⟨⟨⟨S.card - 1, hmem⟩, ⟨S, hcard_eq⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.prod_empty, mul_one, one_smul]
    exact Finset.sum_comm
  · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))
      (t := (Finset.univ : Finset (Fin m)))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Bool)))
      (t := (Finset.univ : Finset { S : Finset (Fin m) // S.card = d.1 + 1 }))]
    have hRHS :
        (∑ q : Idx (d.1 + 1) n, (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) •
            chaosCoeff l₀ x₁ x₂ f d q) =
          ∑ p : Idx m n, ∑ S : { S : Finset (Fin m) // S.card = d.1 + 1 },
            ∑ q : Idx (d.1 + 1) n, (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) •
              (if restrictInj p S.1 S.2 = q then
                ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
                  f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))
              else 0) := by
      simp_rw [chaosCoeff, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    rw [hRHS]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hite :
        (∑ q : Idx (d.1 + 1) n, (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) •
          (if restrictInj p S.1 S.2 = q then
            ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
              f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))
          else 0)) =
        (∏ a : Fin (d.1 + 1), radSign (ρ ((restrictInj p S.1 S.2).1 a))) •
          ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
            f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r)) := by
      have hsplit_ite (q : Idx (d.1 + 1) n) :
          (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) •
            (if restrictInj p S.1 S.2 = q then
              ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
                f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))
            else 0) =
          if restrictInj p S.1 S.2 = q then
            (∏ a : Fin (d.1 + 1), radSign (ρ (q.1 a))) •
              ∑ j : Fin m → Bool, (∏ r ∈ S.1, radCoeffSign (l₀ r) (j r)) •
                f p (fun r ↦ pickPair x₁ x₂ (j r) (p.1 r))
          else 0 := by
        split_ifs <;> simp
      simp_rw [hsplit_ite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hite, Finset.smul_sum, prod_restrictInj p S.1 S.2 (fun i ↦ radSign (ρ i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_comm]

private lemma sum_fiberwise_eval {M m a n : ℕ} {I : Fin M → ℕ}
    (ι : Fin a ↪ Fin m)
    (G : Idx m n → (Fin a → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (v : Fin a → Fin n → EinsteinTensor I I ℂ) :
    (∑ q : Idx a n, ∑ p : Idx m n,
      if (⟨p.1 ∘ ι, p.2.comp ι.injective⟩ : Idx a n) = q then
        G p (fun α ↦ v α (q.1 α))
      else 0) =
      ∑ p : Idx m n, G p (fun α ↦ v α (p.1 (ι α))) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hite (q : Idx a n) :
      (if (⟨p.1 ∘ ι, p.2.comp ι.injective⟩ : Idx a n) = q then
        G p (fun α ↦ v α (q.1 α))
      else 0) =
      if (⟨p.1 ∘ ι, p.2.comp ι.injective⟩ : Idx a n) = q then
        G p (fun α ↦ v α (p.1 (ι α)))
      else 0 := by
    split_ifs with h
    · subst h; rfl
    · rfl
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end ChaosIdentityAndUStatHelpers

section StrongInductionPi

private def sumComplFinEquiv {m : ℕ} (j : Fin m → Bool) :
    Fin (Finset.univ.filter fun r ↦ !j r).card ⊕
      Fin (Finset.univ.filter fun r ↦ j r).card ≃ Fin m :=
  let A : Finset (Fin m) := Finset.univ.filter fun r ↦ !j r
  let B : Finset (Fin m) := Finset.univ.filter fun r ↦ j r
  let eA : Fin A.card ≃ { r : Fin m // !j r = true } :=
    (A.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun r ↦ by simp [A])
  let eB : Fin B.card ≃ { r : Fin m // ¬(!j r = true) } :=
    (B.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun r ↦ by simp [B])
  (Equiv.sumCongr eA eB).trans (Equiv.sumCompl fun r ↦ !j r = true)

private lemma sumComplFinEquiv_apply_inl {m : ℕ} (j : Fin m → Bool)
    (α : Fin (Finset.univ.filter fun r ↦ !j r).card) :
    j (sumComplFinEquiv j (Sum.inl α)) = false := by
  have h := ((Finset.univ.filter fun r ↦ !j r).orderIsoOfFin rfl α).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at h
  simpa [sumComplFinEquiv, Equiv.sumCompl_apply_inl] using h

private lemma sumComplFinEquiv_apply_inr {m : ℕ} (j : Fin m → Bool)
    (β : Fin (Finset.univ.filter fun r ↦ j r).card) :
    j (sumComplFinEquiv j (Sum.inr β)) = true := by
  have h := ((Finset.univ.filter fun r ↦ j r).orderIsoOfFin rfl β).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  simpa [sumComplFinEquiv, Equiv.sumCompl_apply_inr] using h

private lemma measurePreserving_splitPi {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {m : ℕ} (j : Fin m → Bool) :
    MeasurePreserving
      (fun w : (Fin (Finset.univ.filter fun r ↦ !j r).card → E) ×
          (Fin (Finset.univ.filter fun r ↦ j r).card → E) ↦
        fun r : Fin m ↦ Sum.elim w.1 w.2 ((sumComplFinEquiv j).symm r))
      ((Measure.pi (fun _ ↦ ν)).prod (Measure.pi (fun _ ↦ ν)))
      (Measure.pi (fun _ : Fin m ↦ ν)) := by
  let e := sumComplFinEquiv j
  let a := (Finset.univ.filter fun r ↦ !j r).card
  let b := (Finset.univ.filter fun r ↦ j r).card
  have mp₁ : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ E)).symm
      ((Measure.pi fun _ : Fin a ↦ ν).prod (Measure.pi fun _ : Fin b ↦ ν))
      (Measure.pi fun _ : Fin a ⊕ Fin b ↦ ν) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b ↦ ν)
  have mp₂ := measurePreserving_piCongrLeft (fun _ : Fin m ↦ ν) e
  have hcomp :
      (fun w : (Fin a → E) × (Fin b → E) ↦
        fun r : Fin m ↦ Sum.elim w.1 w.2 (e.symm r)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ E) e) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ E)).symm := by
    ext w r
    obtain ⟨x, rfl⟩ := e.surjective r
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft_apply_apply,
      Equiv.sumPiEquivProdPi_symm_apply, e.symm_apply_apply]
    cases x <;> rfl
  rw [hcomp]
  exact mp₂.comp mp₁

private lemma uStat_diag_le_mixed_sum {M n m k : ℕ} {I : Fin M → ℕ}
    {μ : Fin n → Measure (EinsteinTensor I I ℂ)} [∀ i, IsProbabilityMeasure (μ i)]
    (hm2 : 2 ≤ m)
    (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hf : ∀ p, Measurable (f p)) {θ : ℝ} (hθ : 0 < θ) :
    let ν : Measure (Fin n → EinsteinTensor I I ℂ) := Measure.pi μ
    let Upick : (Fin m → Bool) →
        (Fin n → EinsteinTensor I I ℂ) × (Fin n → EinsteinTensor I I ℂ) →
        EinsteinTensor I I ℂ :=
      fun j q ↦ ∑ p : Idx m n, f p (fun r ↦ pickPair q.1 q.2 (j r) (p.1 r))
    let Mixed : Finset (Fin m → Bool) :=
      Finset.univ.filter fun j ↦ j ≠ (fun _ ↦ false) ∧ j ≠ (fun _ ↦ true)
    let t : ℝ := (2 * θ / 3) / ((2 : ℝ) ^ m - 1)
    Measure.pi (fun _ : Fin m ↦ ν)
        {w | θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))} ≤
      ENNReal.ofReal 3 * (ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
        ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}) := by
  intro ν Upick Mixed t
  let U₁ : (Fin n → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
    fun x ↦ ∑ p : Idx m n, f p (fun r ↦ x (p.1 r))
  let Ssum : (Fin n → EinsteinTensor I I ℂ) × (Fin n → EinsteinTensor I I ℂ) →
      EinsteinTensor I I ℂ :=
    fun q ↦ ∑ j : Fin m → Bool, Upick j q
  have hU₁_meas : Measurable U₁ :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦
      (hf p).comp (Measurable.of_eval fun r ↦ measurable_pi_apply (p.1 r))
  have hUpick_meas (j : Fin m → Bool) : Measurable (Upick j) :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦
      (hf p).comp (Measurable.of_eval fun r ↦
        (measurable_pi_apply (p.1 r)).comp (by cases j r <;>
          [exact measurable_fst; exact measurable_snd]))
  have hSsum_meas : Measurable Ssum :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun j _ ↦ hUpick_meas j
  have hLHS_eq :
      Measure.pi (fun _ : Fin m ↦ ν)
          {w | θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))} =
        (ν.prod ν) {q | θ < kyFanNorm k (U₁ q.1)} := by
    have hT : MeasurableSet {A : EinsteinTensor I I ℂ | θ < kyFanNorm k A} :=
      measurableSet_lt measurable_const (measurable_kyFanNorm k)
    have hU₁T : MeasurableSet {x | θ < kyFanNorm k (U₁ x)} := hU₁_meas hT
    have hm₁ : Measure.pi (fun _ : Fin m ↦ ν)
        ((fun w : Fin m → Fin n → EinsteinTensor I I ℂ ↦
          w ⟨0, by omega⟩) ⁻¹' {x | θ < kyFanNorm k (U₁ x)}) =
        ν {x | θ < kyFanNorm k (U₁ x)} :=
      (measurePreserving_eval (fun _ : Fin m ↦ ν) ⟨0, by omega⟩).measure_preimage
        hU₁T.nullMeasurableSet
    have hm₂ : (ν.prod ν) (Prod.fst ⁻¹' {x | θ < kyFanNorm k (U₁ x)}) =
        ν {x | θ < kyFanNorm k (U₁ x)} := by
      rw [← Measure.map_apply measurable_fst hU₁T, Measure.map_fst_prod, measure_univ, one_smul]
    exact hm₁.trans hm₂.symm
  have hLma1 : (ν.prod ν) {q | θ < kyFanNorm k (U₁ q.1)} ≤
      ENNReal.ofReal 3 * (ν.prod ν) {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)} := by
    have hX_meas : Measurable (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.1) := hU₁_meas.comp measurable_fst
    have hY_meas : Measurable (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.2) := hU₁_meas.comp measurable_snd
    have hmap_fst : (ν.prod ν).map (fun q ↦ U₁ q.1) = ν.map U₁ := by
      change (ν.prod ν).map (U₁ ∘ Prod.fst) = ν.map U₁
      rw [← Measure.map_map hU₁_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hmap_snd : (ν.prod ν).map (fun q ↦ U₁ q.2) = ν.map U₁ := by
      change (ν.prod ν).map (U₁ ∘ Prod.snd) = ν.map U₁
      rw [← Measure.map_map hU₁_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    have hXY_indep : IndepFun (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.1)
        (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.2) (ν.prod ν) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable]
      have hpair : (fun q : (Fin n → EinsteinTensor I I ℂ) ×
          (Fin n → EinsteinTensor I I ℂ) ↦ (U₁ q.1, U₁ q.2)) = Prod.map U₁ U₁ := rfl
      rw [hpair, ← Measure.map_prod_map _ _ hU₁_meas hU₁_meas, hmap_fst, hmap_snd]
    have hXY_ident : IdentDistrib (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.1)
        (fun q : (Fin n → EinsteinTensor I I ℂ) ×
        (Fin n → EinsteinTensor I I ℂ) ↦ U₁ q.2) (ν.prod ν) (ν.prod ν) :=
      ⟨hX_meas.aemeasurable, hY_meas.aemeasurable, hmap_fst.trans hmap_snd.symm⟩
    have hreal := prob_kyFanNorm_gt_le_three_mul_add k hX_meas hY_meas hXY_indep hXY_ident hθ
    have hconv := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hconv
    exact hconv
  let jF : Fin m → Bool := fun _ ↦ false
  let jT : Fin m → Bool := fun _ ↦ true
  have hjFT : jF ≠ jT := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    simp [jF, jT] at this
  have hMixed_split (q) : U₁ q.1 + U₁ q.2 = Ssum q - ∑ j ∈ Mixed, Upick j q := by
    have hmemT : jT ∈ Finset.univ.erase jF := Finset.mem_erase.mpr ⟨hjFT.symm, Finset.mem_univ _⟩
    have hS : Ssum q = Upick jF q + (Upick jT q + ∑ j ∈ Mixed, Upick j q) := by
      dsimp only [Ssum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jF), ← Finset.add_sum_erase _ _ hmemT]
      congr 1; congr 1
      refine Finset.sum_congr (by ext j; simp [Mixed, jF, jT, Finset.mem_erase, and_comm])
        fun _ _ ↦ rfl
    have hF_eq : Upick jF q = U₁ q.1 :=
      Finset.sum_congr rfl fun p _ ↦ congrArg (f p) (funext fun r ↦ by simp [pickPair, jF])
    have hT_eq : Upick jT q = U₁ q.2 :=
      Finset.sum_congr rfl fun p _ ↦ congrArg (f p) (funext fun r ↦ by simp [pickPair, jT])
    rw [hS, hF_eq, hT_eq]
    abel
  have hMixed_card : Mixed.card = 2 ^ m - 2 := by
    have hF_mem : jF ∈ (Finset.univ : Finset (Fin m → Bool)) := Finset.mem_univ _
    have hT_mem : jT ∈ (Finset.univ : Finset (Fin m → Bool)).erase jF :=
      Finset.mem_erase.mpr ⟨hjFT.symm, Finset.mem_univ _⟩
    have hsub : Mixed = ((Finset.univ : Finset (Fin m → Bool)).erase jF).erase jT := by
      ext j; simp [Mixed, jF, jT, Finset.mem_erase, and_comm]
    rw [hsub, Finset.card_erase_of_mem hT_mem, Finset.card_erase_of_mem hF_mem,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.sub_sub]
  have h2m_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hpow : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right (by norm_num) hm2
    exact_mod_cast hpow
  have hdenom_pos : 0 < (2 : ℝ) ^ m - 1 := by linarith
  have ht_pos : 0 < t := div_pos (by positivity) hdenom_pos
  have hS_set_meas : MeasurableSet {q | t < kyFanNorm k (Ssum q)} :=
    measurableSet_lt measurable_const ((measurable_kyFanNorm k).comp hSsum_meas)
  have hunion : (ν.prod ν) {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)} ≤
      (ν.prod ν) {q | t < kyFanNorm k (Ssum q)} +
        ∑ j ∈ Mixed, (ν.prod ν) {q | t < kyFanNorm k (Upick j q)} := by
    have hsub : {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)} ⊆
        {q | t < kyFanNorm k (Ssum q)} ∪ ⋃ j ∈ Mixed, {q | t < kyFanNorm k (Upick j q)} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hq ⊢
      by_contra! hnot
      have hsum_le : kyFanNorm k (∑ j ∈ Mixed, Upick j q) ≤ (Mixed.card : ℝ) * t :=
        (kyFanNorm_sum_le Mixed _ k).trans
          ((Finset.sum_le_sum hnot.2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
      have htri : kyFanNorm k (U₁ q.1 + U₁ q.2) ≤
          kyFanNorm k (Ssum q) + kyFanNorm k (∑ j ∈ Mixed, Upick j q) :=
        hMixed_split q ▸ kyFanNorm_sub_le k _ _
      have hcard_real : (1 : ℝ) + (Mixed.card : ℝ) = (2 : ℝ) ^ m - 1 := by
        have h2le : 2 ≤ 2 ^ m :=
          (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hm2)
        rw [hMixed_card, Nat.cast_sub h2le]
        push_cast
        ring
      have hcomb : kyFanNorm k (U₁ q.1 + U₁ q.2) ≤ ((2 : ℝ) ^ m - 1) * t := by nlinarith [hnot.1]
      have hdt : ((2 : ℝ) ^ m - 1) * t = 2 * θ / 3 := mul_div_cancel₀ _ hdenom_pos.ne'
      linarith
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _))
  let l₀ : Fin m → Bool := fun r ↦ decide (r.1 ≠ 0)
  have hl₀_mem : l₀ ∈ Mixed := by
    simp only [Mixed, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrFun h ⟨1, by omega⟩; simp [l₀] at h1
    · have h0 := congrFun h ⟨0, by omega⟩; simp [l₀] at h0
  have hS_bound : (ν.prod ν) {q | t < kyFanNorm k (Ssum q)} ≤
      ENNReal.ofReal (4 * (9 : ℝ) ^ m) *
        (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} := by
    let Eset : Set (((Fin n → EinsteinTensor I I ℂ) × (Fin n → EinsteinTensor I I ℂ)) ×
        (Fin n → Bool)) :=
      {z | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ (swapPair z.2 z.1))}
    have hEset_meas : MeasurableSet Eset :=
      measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_kyFanNorm k).comp
          ((hUpick_meas l₀).comp measurable_swapPair_joint)))
    let _ : IsProbabilityMeasure (radCube n) := radCube_isProbabilityMeasure n
    have hpt (q) (hq : t < kyFanNorm k (Ssum q)) :
        ENNReal.ofReal (1 / (4 * (9 : ℝ) ^ m)) ≤ (radCube n) (Prod.mk q ⁻¹' Eset) := by
      have hexp (ρ : Fin n → Bool) :
          ((2 : ℝ) ^ m) • Upick l₀ (swapPair ρ q) =
            Ssum q + ∑ d : Fin m, ∑ p' : Idx (d.1 + 1) n,
              (∏ a : Fin (d.1 + 1), radSign (ρ (p'.1 a))) • chaosCoeff l₀ q.1 q.2 f d p' := by
        have hU_eq : Upick l₀ (swapPair ρ q) =
            ∑ p : Idx m n, f p (fun r ↦ zPair q.1 q.2 ρ (l₀ r) (p.1 r)) :=
          Finset.sum_congr rfl fun p _ ↦ congrArg (f p) (funext fun r ↦ by
            cases l₀ r <;> rfl)
        rw [hU_eq]
        exact eq4_rademacher_chaos_expansion l₀ q.1 q.2 ρ f
      have hset_eq : Prod.mk q ⁻¹' Eset =
          {ρ | t < kyFanNorm k (Ssum q + ∑ d : Fin m, ∑ p' : Idx (d.1 + 1) n,
            (∏ a : Fin (d.1 + 1), radSign (ρ (p'.1 a))) • chaosCoeff l₀ q.1 q.2 f d p')} := by
        ext ρ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Eset]
        rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m), ← kyFanNorm_real_smul,
          hexp ρ]
      rw [hset_eq]
      have hL2 := rademacherChaos_kyFanNorm_add_gt_of_lt k (radCube_map_eval n)
        (radCube_iIndepFun n) (Ssum q) (chaosCoeff l₀ q.1 q.2 f) hq
      exact (ENNReal.ofReal_le_ofReal hL2).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
    have hLHS_int : ENNReal.ofReal (1 / (4 * (9 : ℝ) ^ m)) *
        (ν.prod ν) {q | t < kyFanNorm k (Ssum q)} ≤ ((ν.prod ν).prod (radCube n)) Eset := by
      rw [← setLIntegral_const, ← lintegral_indicator hS_set_meas]
      refine (lintegral_mono fun q ↦ ?_).trans_eq (Measure.prod_apply hEset_meas).symm
      by_cases hq : t < kyFanNorm k (Ssum q)
      · simpa [Set.indicator_of_mem (show q ∈ {q | t < kyFanNorm k (Ssum q)} from hq)] using
          hpt q hq
      · simp [Set.indicator_of_notMem (show q ∉ {q | t < kyFanNorm k (Ssum q)} from hq)]
    have hRHS_int : ((ν.prod ν).prod (radCube n)) Eset =
        (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} := by
      rw [Measure.prod_apply_symm hEset_meas]
      have hfiber (ρ : Fin n → Bool) :
          (ν.prod ν) ((fun q ↦ (q, ρ)) ⁻¹' Eset) =
            (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} :=
        (measurePreserving_swapPair μ ρ).measure_preimage
          (measurableSet_lt measurable_const (measurable_const.mul
            ((measurable_kyFanNorm k).comp (hUpick_meas l₀)))).nullMeasurableSet
      simp_rw [hfiber, lintegral_const, measure_univ, mul_one]
    have hcomb := hLHS_int.trans_eq hRHS_int
    have hmul_inv :
        ENNReal.ofReal (4 * (9 : ℝ) ^ m) * ENNReal.ofReal (1 / (4 * (9 : ℝ) ^ m)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
        ENNReal.ofReal_one]
    calc (ν.prod ν) {q | t < kyFanNorm k (Ssum q)}
        = (ENNReal.ofReal (4 * (9 : ℝ) ^ m) * ENNReal.ofReal (1 / (4 * (9 : ℝ) ^ m))) *
            (ν.prod ν) {q | t < kyFanNorm k (Ssum q)} := by rw [hmul_inv, one_mul]
      _ = ENNReal.ofReal (4 * (9 : ℝ) ^ m) *
            (ENNReal.ofReal (1 / (4 * (9 : ℝ) ^ m)) *
              (ν.prod ν) {q | t < kyFanNorm k (Ssum q)}) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (4 * (9 : ℝ) ^ m) *
            (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} :=
          mul_le_mul_right hcomb _
  have hMixed_mono (j : Fin m → Bool) :
      (ν.prod ν) {q | t < kyFanNorm k (Upick j q)} ≤
        (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} :=
    measure_mono fun q hq ↦ (show t < kyFanNorm k (Upick j q) from hq).trans_le
      (le_mul_of_one_le_left (kyFanNorm_nonneg k _) (one_le_pow₀ (by norm_num)))
  have hsum_step :
      (ν.prod ν) {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)} ≤
        ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
          ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} := by
    have hl₀_le : (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} ≤
        ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} :=
      Finset.single_le_sum (f := fun j ↦ (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)})
        (fun _ _ ↦ zero_le) hl₀_mem
    have hsum_le : ∑ j ∈ Mixed, (ν.prod ν) {q | t < kyFanNorm k (Upick j q)} ≤
        ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} :=
      Finset.sum_le_sum fun j _ ↦ hMixed_mono j
    calc (ν.prod ν) {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)}
        ≤ (ν.prod ν) {q | t < kyFanNorm k (Ssum q)} +
            ∑ j ∈ Mixed, (ν.prod ν) {q | t < kyFanNorm k (Upick j q)} := hunion
      _ ≤ ENNReal.ofReal (4 * (9 : ℝ) ^ m) *
            (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick l₀ q)} +
            ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} :=
          add_le_add hS_bound hsum_le
      _ ≤ ENNReal.ofReal (4 * (9 : ℝ) ^ m) *
            (∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}) +
            1 * (∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}) :=
          add_le_add (mul_le_mul_right hl₀_le _) (one_mul _).ge
      _ = ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
            ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} := by
          rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  calc Measure.pi (fun _ : Fin m ↦ ν)
          {w | θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))}
      = (ν.prod ν) {q | θ < kyFanNorm k (U₁ q.1)} := hLHS_eq
    _ ≤ ENNReal.ofReal 3 * (ν.prod ν) {q | 2 * θ / 3 < kyFanNorm k (U₁ q.1 + U₁ q.2)} := hLma1
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
          ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}) :=
        mul_le_mul_right hsum_step _

private lemma uStat_decouple_along {M n k m c : ℕ} {I : Fin M → ℕ}
    {μ : Fin n → Measure (EinsteinTensor I I ℂ)} [∀ i, IsProbabilityMeasure (μ i)]
    (hc : 1 ≤ c)
    (ih_c : ∀ (g : Idx c n → (Fin c → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ),
      (∀ q, Measurable (g q)) → ∀ {τ : ℝ}, 0 < τ →
        Measure.pi (fun _ : Fin c ↦ Measure.pi μ)
            {w | τ < kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w ⟨0, by omega⟩ (q.1 γ)))} ≤
          ENNReal.ofReal (decouplingConst c) *
            Measure.pi (fun _ : Fin c ↦ Measure.pi μ)
              {w | τ < decouplingConst c *
                kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w γ (q.1 γ)))})
    (ι : Fin c ↪ Fin m)
    (G : Idx m n → (Fin c → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hG : ∀ p, Measurable (G p))
    {C₀ τ : ℝ} (hC₀ : 0 < C₀) (hτ : 0 < τ) :
    let ν : Measure (Fin n → EinsteinTensor I I ℂ) := Measure.pi μ
    ν {x | τ < C₀ * kyFanNorm k (∑ p : Idx m n, G p (fun γ ↦ x (p.1 (ι γ))))} ≤
      ENNReal.ofReal (decouplingConst c) *
        Measure.pi (fun _ : Fin c ↦ ν)
          {w | τ < C₀ * decouplingConst c *
            kyFanNorm k (∑ p : Idx m n, G p (fun γ ↦ w γ (p.1 (ι γ))))} := by
  intro ν
  let g : Idx c n → (Fin c → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
    fun q y ↦ ∑ p : Idx m n,
      if (⟨p.1 ∘ ι, p.2.comp ι.injective⟩ : Idx c n) = q then G p y else 0
  have hg_meas (q : Idx c n) : Measurable (g q) :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦ by
      split_ifs
      · exact hG p
      · exact measurable_const
  have hg_diag (x : Fin n → EinsteinTensor I I ℂ) :
      (∑ q : Idx c n, g q (fun γ ↦ x (q.1 γ))) =
        ∑ p : Idx m n, G p (fun γ ↦ x (p.1 (ι γ))) :=
    sum_fiberwise_eval ι G (fun _ ↦ x)
  have hg_dec (w : Fin c → Fin n → EinsteinTensor I I ℂ) :
      (∑ q : Idx c n, g q (fun γ ↦ w γ (q.1 γ))) =
        ∑ p : Idx m n, G p (fun γ ↦ w γ (p.1 (ι γ))) :=
    sum_fiberwise_eval ι G w
  have hih := ih_c g hg_meas (div_pos hτ hC₀)
  have hX_meas : Measurable (fun x : Fin n → EinsteinTensor I I ℂ ↦
      ∑ p : Idx m n, G p (fun γ ↦ x (p.1 (ι γ)))) :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦
      (hG p).comp (Measurable.of_eval fun γ ↦ measurable_pi_apply (p.1 (ι γ)))
  have hm_lhs : Measure.pi (fun _ : Fin c ↦ ν)
      {w | τ / C₀ < kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w ⟨0, by omega⟩ (q.1 γ)))} =
      ν {x | τ < C₀ * kyFanNorm k (∑ p : Idx m n, G p (fun γ ↦ x (p.1 (ι γ))))} := by
    have heq1 : {w : Fin c → Fin n → EinsteinTensor I I ℂ | τ / C₀ < kyFanNorm k
        (∑ q : Idx c n, g q (fun γ ↦ w ⟨0, by omega⟩ (q.1 γ)))} =
        (fun w ↦ w ⟨0, by omega⟩) ⁻¹'
          {x | τ < C₀ * kyFanNorm k (∑ p : Idx m n, G p (fun γ ↦ x (p.1 (ι γ))))} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg_diag]
      exact div_lt_iff₀' hC₀
    rw [heq1]
    exact (measurePreserving_eval (fun _ : Fin c ↦ ν) ⟨0, by omega⟩).measure_preimage
      (measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_kyFanNorm k).comp hX_meas))).nullMeasurableSet
  have hm_rhs : {w : Fin c → Fin n → EinsteinTensor I I ℂ |
      τ / C₀ < decouplingConst c * kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w γ (q.1 γ)))} =
      {w | τ < C₀ * decouplingConst c *
        kyFanNorm k (∑ p : Idx m n, G p (fun γ ↦ w γ (p.1 (ι γ))))} := by
    ext w
    simp only [Set.mem_ofPred_eq, hg_dec]
    rw [div_lt_iff₀' hC₀, mul_assoc]
  rw [hm_lhs, hm_rhs] at hih
  exact hih

private lemma uStat_mixed_term_le {M n m k : ℕ} {I : Fin M → ℕ}
    {μ : Fin n → Measure (EinsteinTensor I I ℂ)} [∀ i, IsProbabilityMeasure (μ i)]
    (hm2 : 2 ≤ m)
    (ih : ∀ c < m, ∀ (hc : 1 ≤ c),
      ∀ (g : Idx c n → (Fin c → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ),
        (∀ q, Measurable (g q)) → ∀ {τ : ℝ}, 0 < τ →
          Measure.pi (fun _ : Fin c ↦ Measure.pi μ)
              {w | τ < kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w ⟨0, by omega⟩ (q.1 γ)))} ≤
            ENNReal.ofReal (decouplingConst c) *
              Measure.pi (fun _ : Fin c ↦ Measure.pi μ)
                {w | τ < decouplingConst c *
                  kyFanNorm k (∑ q : Idx c n, g q (fun γ ↦ w γ (q.1 γ)))})
    (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hf : ∀ p, Measurable (f p)) {θ : ℝ} (hθ : 0 < θ)
    (j : Fin m → Bool) (hjF : j ≠ fun _ ↦ false) (hjT : j ≠ fun _ ↦ true) :
    let ν : Measure (Fin n → EinsteinTensor I I ℂ) := Measure.pi μ
    let t : ℝ := (2 * θ / 3) / ((2 : ℝ) ^ m - 1)
    (ν.prod ν) {q | t < (2 : ℝ) ^ m *
        kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ pickPair q.1 q.2 (j r) (p.1 r)))} ≤
      ENNReal.ofReal (∑ r : Fin (m - 1),
          decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
        Measure.pi (fun _ : Fin m ↦ ν)
          {w | θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
  intro ν t
  let Aset : Finset (Fin m) := Finset.univ.filter fun r ↦ !j r
  let Bset : Finset (Fin m) := Finset.univ.filter fun r ↦ j r
  let a : ℕ := Aset.card
  let b : ℕ := Bset.card
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    have hnone : ∀ r : Fin m, r ∉ Aset := fun r hr ↦ by
      have := Finset.card_pos.mpr ⟨r, hr⟩
      omega
    exact hjT (funext fun r ↦ by
      cases h : j r
      · exact (hnone r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)).elim
      · rfl)
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hnone : ∀ r : Fin m, r ∉ Bset := fun r hr ↦ by
      have := Finset.card_pos.mpr ⟨r, hr⟩
      omega
    exact hjF (funext fun r ↦ by
      cases h : j r
      · rfl
      · exact (hnone r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim)
  have hab : a + b = m := by
    have hdisj : Disjoint Aset Bset :=
      Finset.disjoint_filter.mpr fun r _ h1 h2 ↦ by simp [h2] at h1
    have hun : Aset ∪ Bset = Finset.univ := by
      ext r; simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases j r <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have ha_lt : a < m := by omega
  have hb_lt : b < m := by omega
  let e : Fin a ⊕ Fin b ≃ Fin m := sumComplFinEquiv j
  let pa : Measure (Fin a → Fin n → EinsteinTensor I I ℂ) := Measure.pi (fun _ ↦ ν)
  let pb : Measure (Fin b → Fin n → EinsteinTensor I I ℂ) := Measure.pi (fun _ ↦ ν)
  let ιA : Fin a ↪ Fin m := ⟨fun α ↦ e (Sum.inl α), e.injective.comp Sum.inl_injective⟩
  let ιB : Fin b ↪ Fin m := ⟨fun β ↦ e (Sum.inr β), e.injective.comp Sum.inr_injective⟩
  let Upick : (Fin n → EinsteinTensor I I ℂ) × (Fin n → EinsteinTensor I I ℂ) →
      EinsteinTensor I I ℂ :=
    fun q ↦ ∑ p : Idx m n, f p (fun r ↦ pickPair q.1 q.2 (j r) (p.1 r))
  let midVal : (Fin a → Fin n → EinsteinTensor I I ℂ) →
      (Fin n → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
    fun wA x₂ ↦ ∑ p : Idx m n,
      f p (fun r ↦ Sum.elim (fun α ↦ wA α (p.1 (ιA α))) (fun β ↦ x₂ (p.1 (ιB β))) (e.symm r))
  let finVal : (Fin a → Fin n → EinsteinTensor I I ℂ) →
      (Fin b → Fin n → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
    fun wA wB ↦ ∑ p : Idx m n,
      f p (fun r ↦ Sum.elim (fun α ↦ wA α (p.1 (ιA α))) (fun β ↦ wB β (p.1 (ιB β))) (e.symm r))
  have hUpick_meas : Measurable Upick :=
    measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦
      (hf p).comp (Measurable.of_eval fun r ↦
        (measurable_pi_apply (p.1 r)).comp (by cases j r <;>
          [exact measurable_fst; exact measurable_snd]))
  have hmid_meas : Measurable (fun p : (Fin a → Fin n → EinsteinTensor I I ℂ) ×
      (Fin n → EinsteinTensor I I ℂ) ↦ midVal p.1 p.2) := by
    refine measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦ (hf p).comp ?_
    refine Measurable.of_eval fun r ↦ ?_
    rcases e.symm r with α | β
    · exact (measurable_pi_apply (p.1 (ιA α))).comp ((measurable_pi_apply α).comp measurable_fst)
    · exact (measurable_pi_apply (p.1 (ιB β))).comp measurable_snd
  have hfin_meas : Measurable (fun p : (Fin a → Fin n → EinsteinTensor I I ℂ) ×
      (Fin b → Fin n → EinsteinTensor I I ℂ) ↦ finVal p.1 p.2) := by
    refine measurable_finset_sum_einsteinTensor Finset.univ _ fun p _ ↦ (hf p).comp ?_
    refine Measurable.of_eval fun r ↦ ?_
    rcases e.symm r with α | β
    · exact (measurable_pi_apply (p.1 (ιA α))).comp ((measurable_pi_apply α).comp measurable_fst)
    · exact (measurable_pi_apply (p.1 (ιB β))).comp ((measurable_pi_apply β).comp measurable_snd)
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hpow : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right (by norm_num) hm2
    exact_mod_cast hpow
  have hdenom_pos : 0 < (2 : ℝ) ^ m - 1 := by linarith
  let t' : ℝ := t / (2 : ℝ) ^ m
  have ht'_pos : 0 < t' := div_pos (div_pos (by positivity) hdenom_pos) (by positivity)
  have hset_rescaled : {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick q)} =
      {q | t' < kyFanNorm k (Upick q)} := by
    ext q; simp only [Set.mem_ofPred_eq, t']; exact (div_lt_iff₀' (by positivity)).symm
  rw [hset_rescaled]
  have hstep1 (x₂ : Fin n → EinsteinTensor I I ℂ) :
      ν {x₁ | t' < kyFanNorm k (Upick (x₁, x₂))} ≤
        ENNReal.ofReal (decouplingConst a) *
          pa {wA | t' < decouplingConst a * kyFanNorm k (midVal wA x₂)} := by
    let G₁ : Idx m n → (Fin a → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
      fun p y ↦ f p (fun r ↦ Sum.elim y (fun β ↦ x₂ (p.1 (ιB β))) (e.symm r))
    have hG₁_meas (p : Idx m n) : Measurable (G₁ p) := by
      refine (hf p).comp (Measurable.of_eval fun r ↦ ?_)
      rcases e.symm r with α | _
      · exact measurable_pi_apply α
      · exact measurable_const
    have hG₁_diag (x₁ : Fin n → EinsteinTensor I I ℂ) :
        (∑ p : Idx m n, G₁ p (fun α ↦ x₁ (p.1 (ιA α)))) = Upick (x₁, x₂) := by
      refine Finset.sum_congr rfl fun p _ ↦ congrArg (f p) (funext fun r ↦ ?_)
      rcases hsr : e.symm r with α | β
      · have hr : r = ιA α := (hsr ▸ e.apply_symm_apply r).symm
        have hjr : j (e (Sum.inl α)) = false := sumComplFinEquiv_apply_inl j α
        rw [hr]
        simp [pickPair, ιA, hjr]
      · have hr : r = ιB β := (hsr ▸ e.apply_symm_apply r).symm
        have hjr : j (e (Sum.inr β)) = true := sumComplFinEquiv_apply_inr j β
        rw [hr]
        simp [pickPair, ιB, hjr]
    have hdec1 := uStat_decouple_along ha_pos (ih a ha_lt ha_pos) ιA G₁ hG₁_meas
      (by norm_num : (0 : ℝ) < 1) ht'_pos
    simpa only [one_mul, hG₁_diag] using hdec1
  have hstep2 (wA : Fin a → Fin n → EinsteinTensor I I ℂ) :
      ν {x₂ | t' < decouplingConst a * kyFanNorm k (midVal wA x₂)} ≤
        ENNReal.ofReal (decouplingConst b) *
          pb {wB | t' < decouplingConst a * decouplingConst b * kyFanNorm k (finVal wA wB)} := by
    let G₂ : Idx m n → (Fin b → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ :=
      fun p z ↦ f p (fun r ↦ Sum.elim (fun α ↦ wA α (p.1 (ιA α))) z (e.symm r))
    have hG₂_meas (p : Idx m n) : Measurable (G₂ p) := by
      refine (hf p).comp (Measurable.of_eval fun r ↦ ?_)
      rcases e.symm r with _ | β
      · exact measurable_const
      · exact measurable_pi_apply β
    exact uStat_decouple_along hb_pos (ih b hb_lt hb_pos) ιB G₂ hG₂_meas
      (decouplingConst_pos a) ht'_pos
  have hm_U : (ν.prod ν) {q | t' < kyFanNorm k (Upick q)} =
      ∫⁻ x₂, ν {x₁ | t' < kyFanNorm k (Upick (x₁, x₂))} ∂ν :=
    Measure.prod_apply_symm
      (measurableSet_lt measurable_const ((measurable_kyFanNorm k).comp hUpick_meas))
  have hm_mid : (pa.prod ν) {p | t' < decouplingConst a * kyFanNorm k (midVal p.1 p.2)} =
      ∫⁻ x₂, pa {wA | t' < decouplingConst a * kyFanNorm k (midVal wA x₂)} ∂ν :=
    Measure.prod_apply_symm (measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_kyFanNorm k).comp hmid_meas)))
  have hm_mid' : (pa.prod ν) {p | t' < decouplingConst a * kyFanNorm k (midVal p.1 p.2)} =
      ∫⁻ wA, ν {x₂ | t' < decouplingConst a * kyFanNorm k (midVal wA x₂)} ∂pa :=
    Measure.prod_apply (measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_kyFanNorm k).comp hmid_meas)))
  have hm_fin : (pa.prod pb)
      {p | t' < decouplingConst a * decouplingConst b * kyFanNorm k (finVal p.1 p.2)} =
      ∫⁻ wA, pb {wB | t' < decouplingConst a * decouplingConst b *
        kyFanNorm k (finVal wA wB)} ∂pa :=
    Measure.prod_apply (measurableSet_lt measurable_const
      (measurable_const.mul ((measurable_kyFanNorm k).comp hfin_meas)))
  have hchain1 : (ν.prod ν) {q | t' < kyFanNorm k (Upick q)} ≤
      ENNReal.ofReal (decouplingConst a) *
        (pa.prod ν) {p | t' < decouplingConst a * kyFanNorm k (midVal p.1 p.2)} := by
    rw [hm_U, hm_mid, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hstep1
  have hchain2 : (pa.prod ν) {p | t' < decouplingConst a * kyFanNorm k (midVal p.1 p.2)} ≤
      ENNReal.ofReal (decouplingConst b) *
        (pa.prod pb) {p | t' < decouplingConst a * decouplingConst b *
          kyFanNorm k (finVal p.1 p.2)} := by
    rw [hm_mid', hm_fin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hstep2
  have hfin_split : (pa.prod pb)
      {p | t' < decouplingConst a * decouplingConst b * kyFanNorm k (finVal p.1 p.2)} ≤
      Measure.pi (fun _ : Fin m ↦ ν)
        {w | θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
    let split : (Fin a → Fin n → EinsteinTensor I I ℂ) ×
        (Fin b → Fin n → EinsteinTensor I I ℂ) → Fin m → Fin n → EinsteinTensor I I ℂ :=
      fun p r ↦ Sum.elim p.1 p.2 (e.symm r)
    have hfin_eq (p : (Fin a → Fin n → EinsteinTensor I I ℂ) ×
        (Fin b → Fin n → EinsteinTensor I I ℂ)) :
        finVal p.1 p.2 = ∑ q : Idx m n, f q (fun r ↦ split p r (q.1 r)) := by
      refine Finset.sum_congr rfl fun q _ ↦ congrArg (f q) (funext fun r ↦ ?_)
      rcases hsr : e.symm r with α | β
      · have hr : r = ιA α := (hsr ▸ e.apply_symm_apply r).symm
        rw [hr]
        simp [split, ιA]
      · have hr : r = ιB β := (hsr ▸ e.apply_symm_apply r).symm
        rw [hr]
        simp [split, ιB]
    have hsub_ev :
        {p | t' < decouplingConst a * decouplingConst b * kyFanNorm k (finVal p.1 p.2)} ⊆
          split ⁻¹' {w | θ < decouplingConst m *
            kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
      intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfin_eq p] at hp ⊢
      have ht_eq : θ = (3 / 2 : ℝ) * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m * t' := by
        dsimp only [t', t]; field_simp [hdenom_pos.ne']
      have hstep : θ < ((3 / 2 : ℝ) * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m *
          (decouplingConst a * decouplingConst b)) *
          kyFanNorm k (∑ q : Idx m n, f q (fun r ↦ split p r (q.1 r))) := by
        calc θ = (3 / 2 : ℝ) * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m * t' := ht_eq
          _ < (3 / 2 : ℝ) * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ m *
                (decouplingConst a * decouplingConst b *
                  kyFanNorm k (∑ q : Idx m n, f q (fun r ↦ split p r (q.1 r)))) :=
              mul_lt_mul_of_pos_left hp (by positivity)
          _ = _ := by ring
      exact hstep.trans_le (mul_le_mul_of_nonneg_right
        (decouplingConst_step_le hm2 ha_pos hb_pos hab) (kyFanNorm_nonneg k _))
    have hTarget_meas : MeasurableSet {w : Fin m → Fin n → EinsteinTensor I I ℂ |
        θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} :=
      measurableSet_lt measurable_const
        (measurable_const.mul ((measurable_kyFanNorm k).comp
          (measurable_uStat_eval id (fun w ↦ w) measurable_id f hf)))
    exact (measure_mono hsub_ev).trans_eq
      ((measurePreserving_splitPi ν j).measure_preimage hTarget_meas.nullMeasurableSet)
  have hab_le_sum : decouplingConst a * decouplingConst b ≤
      ∑ r : Fin (m - 1), decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1) := by
    rcases m with _ | _ | m₀
    · omega
    · omega
    · simpa using decouplingConst_mul_le a b m₀ ha_pos hb_pos hab
  calc (ν.prod ν) {q | t' < kyFanNorm k (Upick q)}
      ≤ ENNReal.ofReal (decouplingConst a) *
          (ENNReal.ofReal (decouplingConst b) *
            (pa.prod pb) {p | t' < decouplingConst a * decouplingConst b *
              kyFanNorm k (finVal p.1 p.2)}) :=
        hchain1.trans (mul_le_mul_right hchain2 _)
    _ = ENNReal.ofReal (decouplingConst a * decouplingConst b) *
          (pa.prod pb) {p | t' < decouplingConst a * decouplingConst b *
            kyFanNorm k (finVal p.1 p.2)} := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (decouplingConst_pos a).le]
    _ ≤ ENNReal.ofReal (∑ r : Fin (m - 1),
            decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
          Measure.pi (fun _ : Fin m ↦ ν)
            {w | θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hab_le_sum) hfin_split zero_le zero_le

private lemma uStat_decoupling_pi :
    ∀ m : ℕ, ∀ (hm : 1 ≤ m), ∀ {M n k : ℕ} {I : Fin M → ℕ}
      {μ : Fin n → Measure (EinsteinTensor I I ℂ)} [∀ i, IsProbabilityMeasure (μ i)]
      (f : Idx m n → (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ),
      (∀ p, Measurable (f p)) → ∀ {θ : ℝ}, 0 < θ →
      Measure.pi (fun _ : Fin m ↦ Measure.pi μ)
          {w | θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))} ≤
        ENNReal.ofReal (decouplingConst m) *
          Measure.pi (fun _ : Fin m ↦ Measure.pi μ)
            {w | θ < decouplingConst m * kyFanNorm k
              (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm M n k I μ _ f hf θ hθ
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · simp only [decouplingConst, ENNReal.ofReal_one, one_mul]
      refine le_of_eq (congrArg _ (Set.ext fun w ↦ ?_))
      simp only [Set.mem_ofPred_eq]
      have heq : (∑ p : Idx 1 n, f p fun r ↦ w ⟨0, by omega⟩ (p.1 r)) =
          ∑ p : Idx 1 n, f p fun r ↦ w r (p.1 r) :=
        Finset.sum_congr rfl fun p _ ↦ congrArg (f p) (funext fun r ↦ by
          rw [Subsingleton.elim (⟨0, by omega⟩ : Fin 1) r])
      rw [heq]
    · let ν : Measure (Fin n → EinsteinTensor I I ℂ) := Measure.pi μ
      let Upick : (Fin m → Bool) →
          (Fin n → EinsteinTensor I I ℂ) × (Fin n → EinsteinTensor I I ℂ) →
          EinsteinTensor I I ℂ :=
        fun j q ↦ ∑ p : Idx m n, f p (fun r ↦ pickPair q.1 q.2 (j r) (p.1 r))
      let Mixed : Finset (Fin m → Bool) :=
        Finset.univ.filter fun j ↦ j ≠ (fun _ ↦ false) ∧ j ≠ (fun _ ↦ true)
      let t : ℝ := (2 * θ / 3) / ((2 : ℝ) ^ m - 1)
      have hdiag := uStat_diag_le_mixed_sum hm2 f hf hθ (μ := μ) (k := k)
      have hMixed_term (j : Fin m → Bool) (hj : j ∈ Mixed) :
          (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} ≤
            ENNReal.ofReal (∑ r : Fin (m - 1),
                decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
              Measure.pi (fun _ : Fin m ↦ ν)
                {w | θ < decouplingConst m * kyFanNorm k
                  (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} :=
        have hj' := (Finset.mem_filter.mp hj).2
        uStat_mixed_term_le hm2 (fun c hc_lt hc g hg {τ} hτ ↦ ih c hc_lt hc g hg hτ)
          f hf hθ j hj'.1 hj'.2
      have hMixed_sum :
          ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} ≤
            ENNReal.ofReal ((2 : ℝ) ^ m *
                ∑ r : Fin (m - 1), decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
              Measure.pi (fun _ : Fin m ↦ ν)
                {w | θ < decouplingConst m * kyFanNorm k
                  (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
        have hsum_le :
            ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)} ≤
              (Mixed.card : ℝ≥0∞) *
                (ENNReal.ofReal (∑ r : Fin (m - 1),
                    decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
                  Measure.pi (fun _ : Fin m ↦ ν)
                    {w | θ < decouplingConst m * kyFanNorm k
                      (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))}) :=
          (Finset.sum_le_sum hMixed_term).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
        have hcard_le : (Mixed.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ m) := by
          have hc : Mixed.card ≤ 2 ^ m :=
            (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_bool])
          rw [show ENNReal.ofReal ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ≥0∞) by norm_cast]
          exact Nat.cast_le.mpr hc
        calc ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}
            ≤ ENNReal.ofReal ((2 : ℝ) ^ m) *
                (ENNReal.ofReal (∑ r : Fin (m - 1),
                    decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
                  Measure.pi (fun _ : Fin m ↦ ν)
                    {w | θ < decouplingConst m * kyFanNorm k
                      (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))}) :=
              hsum_le.trans (mul_le_mul_left hcard_le _)
          _ = ENNReal.ofReal ((2 : ℝ) ^ m *
                  ∑ r : Fin (m - 1), decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
                Measure.pi (fun _ : Fin m ↦ ν)
                  {w | θ < decouplingConst m * kyFanNorm k
                    (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have hconst_eq :
          ENNReal.ofReal 3 * (ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
            ENNReal.ofReal ((2 : ℝ) ^ m *
              ∑ r : Fin (m - 1), decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1))) =
            ENNReal.ofReal (decouplingConst m) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rcases m with _ | _ | m₀
        · omega
        · omega
        · have hsum_eq :
              (∑ r : Fin (m₀ + 2 - 1),
                  decouplingConst (r.1 + 1) * decouplingConst (m₀ + 2 - 1 - r.1)) =
                ∑ j : Fin (m₀ + 1),
                  decouplingConst (j.1 + 1) * decouplingConst (m₀ + 1 - j.1) := rfl
          rw [decouplingConst, hsum_eq]
          ring
      calc Measure.pi (fun _ : Fin m ↦ ν)
              {w | θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))}
          ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
              ∑ j ∈ Mixed, (ν.prod ν) {q | t < (2 : ℝ) ^ m * kyFanNorm k (Upick j q)}) := hdiag
        _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (4 * (9 : ℝ) ^ m + 1) *
              (ENNReal.ofReal ((2 : ℝ) ^ m *
                  ∑ r : Fin (m - 1), decouplingConst (r.1 + 1) * decouplingConst (m - 1 - r.1)) *
                Measure.pi (fun _ : Fin m ↦ ν)
                  {w | θ < decouplingConst m * kyFanNorm k
                    (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))})) :=
            mul_le_mul_right (mul_le_mul_right hMixed_sum _) _
        _ = ENNReal.ofReal (decouplingConst m) *
              Measure.pi (fun _ : Fin m ↦ ν)
                {w | θ < decouplingConst m * kyFanNorm k
                  (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} := by
            rw [← mul_assoc, ← mul_assoc, mul_assoc (ENNReal.ofReal 3), hconst_eq]

end StrongInductionPi

section PublicDecouplingTheorems

private lemma map_copies_eq_pi_pi {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {m n : ℕ} (X : Fin n → Ω → E) (hX_meas : ∀ i, Measurable (X i))
    (Xcopy : Fin m → Fin n → Ω' → E)
    (hXcopy_indep : iIndepFun (Function.uncurry Xcopy) P')
    (hXcopy_law : ∀ j i, P'.map (Xcopy j i) = P.map (X i))
    (hXcopy_meas : ∀ j i, Measurable (Xcopy j i)) :
    P'.map (fun ω' j i ↦ Xcopy j i ω') =
      Measure.pi (fun _ : Fin m ↦ Measure.pi (fun i ↦ P.map (X i))) := by
  let μ : Fin n → Measure E := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas i).aemeasurable).mpr inferInstance
  have hunc : P'.map (fun ω' (p : Fin m × Fin n) ↦ Function.uncurry Xcopy p ω') =
      Measure.pi (fun p : Fin m × Fin n ↦ μ p.2) :=
    (hXcopy_indep.map_fun_eq_pi_map
      (fun p : Fin m × Fin n ↦ (hXcopy_meas p.1 p.2).aemeasurable)).trans
        (congrArg Measure.pi (funext fun p ↦ hXcopy_law p.1 p.2))
  let c := MeasurableEquiv.curry (Fin m) (Fin n) E
  have hpi_eq : (Measure.pi (fun _ : Fin m ↦ Measure.pi μ)).map c.symm =
      Measure.pi (fun p : Fin m × Fin n ↦ μ p.2) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply c.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : c.symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun j ↦ Set.pi Set.univ (fun i ↦ s (j, i))) := by
      ext w
      simp [c, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin m × Fin n ↦ μ p.2 (s p))).symm
  have hmap_c : P'.map (fun ω' j i ↦ Xcopy j i ω') =
      (P'.map (fun ω' (p : Fin m × Fin n) ↦ Function.uncurry Xcopy p ω')).map c :=
    (Measure.map_map c.measurable (Measurable.of_eval fun p ↦ hXcopy_meas p.1 p.2)).symm
  rw [hmap_c, hunc, ← hpi_eq, Measure.map_map c.measurable c.symm.measurable]
  simp [c, μ]

/-- Theorem `\ref{thm:decoupling}` (`Gen_HW_E_Prod_v2.tex`, lines 705–822):
decoupling inequality for the Ky Fan `k`-norm tail probability of order-`m` random tensor
U-statistics (`2 ≤ m`, `m ≤ n`, `0 < θ`). Stated without requiring `f` to take Hermitian values,
hence holding in particular for Hermitian tensor-valued kernels. -/
theorem prob_uStat_kyFanNorm_gt_le_decoupled {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {M n m k : ℕ} {I : Fin M → ℕ} (hm : 2 ≤ m) (_hmn : m ≤ n)
    (X : Fin n → Ω → EinsteinTensor I I ℂ)
    (_hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (Xcopy : Fin m → Fin n → Ω' → EinsteinTensor I I ℂ)
    (hXcopy_indep : iIndepFun (Function.uncurry Xcopy) P')
    (hXcopy_law : ∀ j i, P'.map (Xcopy j i) = P.map (X i))
    (hXcopy_meas : ∀ j i, Measurable (Xcopy j i))
    (f : { p : Fin m → Fin n // Function.Injective p } →
      (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hf : ∀ p, Measurable (f p))
    {θ : ℝ} (hθ : 0 < θ) :
    (P' {ω | θ < kyFanNorm k
        (∑ p : { p : Fin m → Fin n // Function.Injective p },
          f p (fun r ↦ Xcopy ⟨0, by omega⟩ (p.1 r) ω))}).toReal ≤
      decouplingConst m * (P' {ω | θ < decouplingConst m * kyFanNorm k
        (∑ p : { p : Fin m → Fin n // Function.Injective p },
          f p (fun r ↦ Xcopy r (p.1 r) ω))}).toReal := by
  let μ : Fin n → Measure (EinsteinTensor I I ℂ) := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas i).aemeasurable).mpr inferInstance
  have hdec := uStat_decoupling_pi m (by omega) f hf hθ (μ := μ) (k := k)
  let Φ : Ω' → Fin m → Fin n → EinsteinTensor I I ℂ := fun ω' j i ↦ Xcopy j i ω'
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ hXcopy_meas j i
  have hΦ_map : P'.map Φ = Measure.pi (fun _ : Fin m ↦ Measure.pi μ) :=
    map_copies_eq_pi_pi X hX_meas Xcopy hXcopy_indep hXcopy_law hXcopy_meas
  have hL_meas : MeasurableSet
      {w : Fin m → Fin n → EinsteinTensor I I ℂ |
        θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))} :=
    measurableSet_lt measurable_const ((measurable_kyFanNorm k).comp
      (measurable_uStat_eval (fun _ ↦ ⟨0, by omega⟩) (fun w ↦ w) measurable_id f hf))
  have hR_meas : MeasurableSet
      {w : Fin m → Fin n → EinsteinTensor I I ℂ |
        θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} :=
    measurableSet_lt measurable_const (measurable_const.mul ((measurable_kyFanNorm k).comp
      (measurable_uStat_eval id (fun w ↦ w) measurable_id f hf)))
  rw [← hΦ_map, Measure.map_apply hΦ_meas hL_meas, Measure.map_apply hΦ_meas hR_meas] at hdec
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P' _))
    hdec
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (decouplingConst_pos m).le] at hreal
  exact hreal

/-- Canonical product-space specialization of Theorem `\ref{thm:decoupling}` to
`(Fin m → Ω, Measure.pi (fun _ ↦ P))` with `Xcopy j i ω := X i (ω j)` for arbitrary `n`. -/
theorem prob_uStat_kyFanNorm_gt_le_decoupled_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M n m k : ℕ} {I : Fin M → ℕ} (hm : 2 ≤ m)
    (X : Fin n → Ω → EinsteinTensor I I ℂ)
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (f : { p : Fin m → Fin n // Function.Injective p } →
      (Fin m → EinsteinTensor I I ℂ) → EinsteinTensor I I ℂ)
    (hf : ∀ p, Measurable (f p))
    {θ : ℝ} (hθ : 0 < θ) :
    (Measure.pi (fun _ : Fin m ↦ P) {ω | θ < kyFanNorm k
        (∑ p : { p : Fin m → Fin n // Function.Injective p },
          f p (fun r ↦ X (p.1 r) (ω ⟨0, by omega⟩)))}).toReal ≤
      decouplingConst m * (Measure.pi (fun _ : Fin m ↦ P) {ω | θ < decouplingConst m * kyFanNorm k
        (∑ p : { p : Fin m → Fin n // Function.Injective p },
          f p (fun r ↦ X (p.1 r) (ω r)))}).toReal := by
  let μ : Fin n → Measure (EinsteinTensor I I ℂ) := fun i ↦ P.map (X i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas i).aemeasurable).mpr inferInstance
  let Ψ : Ω → Fin n → EinsteinTensor I I ℂ := fun ω i ↦ X i ω
  have hΨ_meas : Measurable Ψ := Measurable.of_eval fun i ↦ hX_meas i
  have hΨ_map : P.map Ψ = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable
  have mp_Ψ : MeasurePreserving Ψ P (Measure.pi μ) := ⟨hΨ_meas, hΨ_map⟩
  have mp_pi : MeasurePreserving (fun (ω : Fin m → Ω) (j : Fin m) ↦ Ψ (ω j))
      (Measure.pi (fun _ : Fin m ↦ P)) (Measure.pi (fun _ : Fin m ↦ Measure.pi μ)) :=
    measurePreserving_pi _ _ fun _ ↦ mp_Ψ
  have hdec := uStat_decoupling_pi m (by omega) f hf hθ (μ := μ) (k := k)
  have hL_meas : MeasurableSet
      {w : Fin m → Fin n → EinsteinTensor I I ℂ |
        θ < kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w ⟨0, by omega⟩ (p.1 r)))} :=
    measurableSet_lt measurable_const ((measurable_kyFanNorm k).comp
      (measurable_uStat_eval (fun _ ↦ ⟨0, by omega⟩) (fun w ↦ w) measurable_id f hf))
  have hR_meas : MeasurableSet
      {w : Fin m → Fin n → EinsteinTensor I I ℂ |
        θ < decouplingConst m * kyFanNorm k (∑ p : Idx m n, f p (fun r ↦ w r (p.1 r)))} :=
    measurableSet_lt measurable_const (measurable_const.mul ((measurable_kyFanNorm k).comp
      (measurable_uStat_eval id (fun w ↦ w) measurable_id f hf)))
  rw [← mp_pi.measure_preimage hL_meas.nullMeasurableSet,
    ← mp_pi.measure_preimage hR_meas.nullMeasurableSet] at hdec
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hdec
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (decouplingConst_pos m).le] at hreal
  exact hreal

end PublicDecouplingTheorems

end Papers.arxiv_2203_00659
