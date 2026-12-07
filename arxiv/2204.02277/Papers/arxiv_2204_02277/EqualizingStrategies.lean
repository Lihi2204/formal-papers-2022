module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v2), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.SecurityLevels
import Papers.arxiv_2204_02277.StrategyPolytope

/-!
# Section 7: Equalizing Complex Strategies (`arXiv:2204.02277v2`)

This module formalizes Section 7 (*Equalizing complex strategies*) of Nick Dimou, *An Introduction
to Complex Game Theory* (`arXiv:2204.02277v2`), under standard Lean axioms:

1. **Constancy on mixed strategies (Lemma 7.2)**: any equalizing strategy of player $I$ (resp.
   player $II$) attains its equalizing constant $c$ against all mixed strategies
   $w \in S^n_\beta$ (resp. $z \in S^m_\alpha$).
2. **Optimality and Nash equilibrium (Theorem 7.3)**: a pair $(z_0, w_0)$ of equalizing
   strategies forms a mixed complex Nash equilibrium of $G_{\mathcal{C}}(A)$ consisting of optimal
   strategies with $c_1 = c_2 = v_A$.
3. **Linear feasibility characterizations (Proposition 7.4)**: existence of an equalizing strategy
   is equivalent to feasibility of the linear system or.
4. **Complex linear systems (Theorem 7.5)**: using extreme pair strategies $d^j = \eta_{k,l}$,
   the systems and require constant imaginary parts and are equivalent to the complex linear
   systems and, whose solutions form a mixed complex Nash equilibrium with
   $\mathrm{Re}(\eta) = \mathrm{Re}(\theta) = v_A$.
5. **Elimination conditions and smallest equalizing argument (Remark 7.6 & nonexistence)**:
   solutions of and on the full matrix $A$ automatically
   satisfy all single and pair column/row elimination conditions, while a smallest equalizing
   argument (`IsSmallestEqualizingArgument`) need not exist in general.

## Main declarations

- `Papers.arxiv_2204_02277.complexPayoff_eq_of_isEqualizingStrategyI`
- `Papers.arxiv_2204_02277.complexPayoff_eq_of_isEqualizingStrategyII`
- `Papers.arxiv_2204_02277.isComplexNashEquilibrium_and_gameValue_eq_of_isEqualizingStrategy`
- `Papers.arxiv_2204_02277.exists_isEqualizingStrategyI_iff`
- `Papers.arxiv_2204_02277.exists_isEqualizingStrategyII_iff`
- `Papers.arxiv_2204_02277.im_sum_conj_mul_eq`
- `Papers.arxiv_2204_02277.im_sum_mul_eq`
- `Papers.arxiv_2204_02277.isEqualizingStrategyI_iff_solvesComplexSystemI`
- `Papers.arxiv_2204_02277.isEqualizingStrategyII_iff_solvesComplexSystemII`
- `Papers.arxiv_2204_02277.exists_equalizing_isComplexNashEquilibrium_iff_solvesComplexSystems`
- `Papers.arxiv_2204_02277.re_eq_gameValue_of_solvesComplexSystems`
- `Papers.arxiv_2204_02277.col_elimination_cond_of_solvesComplexSystemI`
- `Papers.arxiv_2204_02277.col_pair_elimination_cond_of_solvesComplexSystemI`
- `Papers.arxiv_2204_02277.row_elimination_cond_of_solvesComplexSystemII`
- `Papers.arxiv_2204_02277.row_pair_elimination_cond_of_solvesComplexSystemII`
- `Papers.arxiv_2204_02277.exists_not_exists_isSmallestEqualizingArgument`

## Source correspondence

- `main.tex` lines 975–994: Definition 7.1 and Lemma 7.2.
- `main.tex` lines 996–1012: Theorem 7.3.
- `main.tex` lines 1015–1037: Proposition 7.4 (,
  systems  and ).
- `main.tex` lines 1038–1104: Theorem 7.5 (,
  systems , , and imaginary-part constancy ).
- `main.tex` lines 1105–1112: Remark 7.6 (elimination conditions)
  and Definition 7.7 / nonexistence of smallest equalizing argument.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Internal bilinearity and pair-strategy payoff helpers -/

private theorem realInner_sum_left {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin m → ℂ) (w : Fin m → ℂ) :
    realInner (∑ i ∈ s, f i) w = ∑ i ∈ s, realInner (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, realInner_add_left, ih]

private theorem realInner_sum_right {m : ℕ} {ι : Type*} (z : Fin m → ℂ)
    (s : Finset ι) (f : ι → Fin m → ℂ) :
    realInner z (∑ i ∈ s, f i) = ∑ i ∈ s, realInner z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, realInner_add_right, ih]

private theorem complexPayoff_sum_left {m n : ℕ} {ι : Type*} (A : Matrix (Fin m) (Fin n) ℂ)
    (s : Finset ι) (r : ι → ℝ) (z : ι → Fin m → ℂ) (w : Fin n → ℂ) :
    complexPayoff A (∑ i ∈ s, r i • z i) w = ∑ i ∈ s, r i * complexPayoff A (z i) w := by
  simp_rw [complexPayoff_eq_realInner, realInner_sum_left, realInner_smul_left]

private theorem complexPayoff_sum_right {m n : ℕ} {ι : Type*} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (s : Finset ι) (r : ι → ℝ) (w : ι → Fin n → ℂ) :
    complexPayoff A z (∑ i ∈ s, r i • w i) = ∑ i ∈ s, r i * complexPayoff A z (w i) := by
  simp_rw [complexPayoff_eq_realInner_conjTranspose, realInner_sum_right, realInner_smul_right]

private theorem star_dotProduct_mulVec_eq_sum_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    star z ⬝ᵥ (A *ᵥ w) = ∑ j : Fin n, (∑ i : Fin m, conj (z i) * A i j) * w j := by
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem star_dotProduct_mulVec_eq_sum_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (w : Fin n → ℂ) :
    star z ⬝ᵥ (A *ᵥ w) = ∑ i : Fin m, conj (z i) * ∑ j : Fin n, A i j * w j := by
  simp [dotProduct, Matrix.mulVec]

private theorem sum_mul_single {n : ℕ} (s : Fin n → ℂ) (k : Fin n) :
    ∑ j : Fin n, s j * (Pi.single k (1 : ℂ) : Fin n → ℂ) j = s k := by
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun hk ↦ by simp at hk)]
  simp

private theorem sum_single_mul {m : ℕ} (k : Fin m) (t : Fin m → ℂ) :
    ∑ i : Fin m, (Pi.single k (1 : ℂ) : Fin m → ℂ) i * t i = t k := by
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
    (fun hk ↦ by simp at hk)]
  simp

private theorem star_dotProduct_mulVec_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) (k : Fin n) :
    star z ⬝ᵥ (A *ᵥ Pi.single k (1 : ℂ)) = ∑ i : Fin m, conj (z i) * A i k := by
  rw [star_dotProduct_mulVec_eq_sum_col]
  exact sum_mul_single (fun j ↦ ∑ i : Fin m, conj (z i) * A i j) k

private theorem star_single_dotProduct_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (k : Fin m) (w : Fin n → ℂ) :
    star (Pi.single k (1 : ℂ)) ⬝ᵥ (A *ᵥ w) = ∑ j : Fin n, A k j * w j := by
  rw [star_dotProduct_mulVec_eq_sum_row]
  have hconj (i : Fin m) :
      conj ((Pi.single k (1 : ℂ) : Fin m → ℂ) i) = (Pi.single k (1 : ℂ) : Fin m → ℂ) i := by
    by_cases hik : i = k <;> simp [hik]
  simp_rw [hconj]
  exact sum_single_mul k fun i ↦ ∑ j : Fin n, A i j * w j

private theorem complexPayoff_purePairStrategy_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (β : ℝ) (z : Fin m → ℂ) (k l : Fin n) :
    complexPayoff A z (purePairStrategy β k l) =
      (1 / 2) * (∑ i : Fin m, conj (z i) * A i k).re +
        (1 / 2) * (∑ i : Fin m, conj (z i) * A i l).re +
        argParam β *
          ((∑ i : Fin m, conj (z i) * A i l).im - (∑ i : Fin m, conj (z i) * A i k).im) := by
  let s : Fin n → ℂ := fun j ↦ ∑ i : Fin m, conj (z i) * A i j
  have hdot : star z ⬝ᵥ (A *ᵥ purePairStrategy β k l) =
      ((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I) * s k +
        ((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I) * s l := by
    rw [star_dotProduct_mulVec_eq_sum_col]
    calc ∑ j : Fin n, s j * purePairStrategy β k l j
        = ∑ j : Fin n, (s j * (((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I) *
              (Pi.single k (1 : ℂ) : Fin n → ℂ) j) +
            s j * (((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I) *
              (Pi.single l (1 : ℂ) : Fin n → ℂ) j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [purePairStrategy_apply, mul_add]
      _ = ((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I) *
              (∑ j : Fin n, s j * (Pi.single k (1 : ℂ) : Fin n → ℂ) j) +
            ((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I) *
              (∑ j : Fin n, s j * (Pi.single l (1 : ℂ) : Fin n → ℂ) j) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I) * s k +
            ((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I) * s l := by
          rw [sum_mul_single s k, sum_mul_single s l]
  rw [complexPayoff_def, hdot]
  have hre_add : ((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him_add : ((1 / 2 : ℂ) + (argParam β : ℂ) * Complex.I).im = argParam β := by simp
  have hre_sub : ((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him_sub : ((1 / 2 : ℂ) - (argParam β : ℂ) * Complex.I).im = -argParam β := by simp
  simp only [s, Complex.add_re, Complex.mul_re, hre_add, him_add, hre_sub, him_sub]
  ring

private theorem complexPayoff_purePairStrategy_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α : ℝ) (k l : Fin m) (w : Fin n → ℂ) :
    complexPayoff A (purePairStrategy α k l) w =
      (1 / 2) * (∑ j : Fin n, A k j * w j).re +
        (1 / 2) * (∑ j : Fin n, A l j * w j).re +
        argParam α *
          ((∑ j : Fin n, A k j * w j).im - (∑ j : Fin n, A l j * w j).im) := by
  let t : Fin m → ℂ := fun i ↦ ∑ j : Fin n, A i j * w j
  have hdot : star (purePairStrategy α k l) ⬝ᵥ (A *ᵥ w) =
      ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * t k +
        ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) * t l := by
    rw [star_dotProduct_mulVec_eq_sum_row]
    have hconj (i : Fin m) : conj (purePairStrategy α k l i) =
        ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * (Pi.single k (1 : ℂ) : Fin m → ℂ) i +
          ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) *
            (Pi.single l (1 : ℂ) : Fin m → ℂ) i := by
      rw [purePairStrategy_apply, map_add, map_mul, map_mul, map_add, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      have hhalf : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        apply Complex.ext <;> simp
      have hsingle (p : Fin m) :
          conj ((Pi.single p (1 : ℂ) : Fin m → ℂ) i) = (Pi.single p (1 : ℂ) : Fin m → ℂ) i := by
        by_cases hip : i = p <;> simp [hip]
      rw [hhalf, hsingle k, hsingle l]
      ring
    calc ∑ i : Fin m, conj (purePairStrategy α k l i) * t i
        = ∑ i : Fin m, ((((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) *
              (Pi.single k (1 : ℂ) : Fin m → ℂ) i) * t i +
            (((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) *
              (Pi.single l (1 : ℂ) : Fin m → ℂ) i) * t i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hconj i, add_mul]
      _ = ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) *
              (∑ i : Fin m, (Pi.single k (1 : ℂ) : Fin m → ℂ) i * t i) +
            ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) *
              (∑ i : Fin m, (Pi.single l (1 : ℂ) : Fin m → ℂ) i * t i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I) * t k +
            ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I) * t l := by
          rw [sum_single_mul k t, sum_single_mul l t]
  rw [complexPayoff_def, hdot]
  have hre_add : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him_add : ((1 / 2 : ℂ) + (argParam α : ℂ) * Complex.I).im = argParam α := by simp
  have hre_sub : ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him_sub : ((1 / 2 : ℂ) - (argParam α : ℂ) * Complex.I).im = -argParam α := by simp
  simp only [t, Complex.add_re, Complex.mul_re, hre_add, him_add, hre_sub, him_sub]
  ring

private theorem sum_conj_eq_one_iff {m : ℕ} (z : Fin m → ℂ) :
    ∑ i : Fin m, conj (z i) = 1 ↔ ∑ i : Fin m, z i = 1 := by
  rw [← map_sum]
  constructor
  · intro h; simpa using congr_arg conj h
  · intro h; simp [h]

private theorem neZero_of_sum_eq_one {m : ℕ} {f : Fin m → ℂ} (h : ∑ i, f i = 1) :
    NeZero m := by
  refine ⟨fun hm ↦ ?_⟩
  subst hm
  simp at h

/-! ### Lemma 7.2 and Theorem 7.3 -/

/-- Lemma 7.2: if $z_0 \in S^m_\alpha$ is an equalizing strategy of player $I$
with equalizing constant $c$, then $\mathrm{Re}(z_0^* A w) = c$ for every $w \in S^n_\beta$. -/
theorem complexPayoff_eq_of_isEqualizingStrategyI {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₀ : Fin m → ℂ} {c : ℝ}
    (hz₀ : IsEqualizingStrategyI A α β z₀ c) {w : Fin n → ℂ}
    (hw : w ∈ mixedStrategySet n β) :
    complexPayoff A z₀ w = c := by
  rw [mixedStrategySet_eq_convexHull_range_pureStrategyVec n hβ₀ hβ₁,
    mem_convexHull_iff_exists_fintype] at hw
  obtain ⟨ι, _, lam, p, _, hsum, hp, rfl⟩ := hw
  have hpay := (isEqualizingStrategyI_iff.mp hz₀).2
  have hp_pay : ∀ i : ι, complexPayoff A z₀ (p i) = c := fun i ↦ by
    obtain ⟨j, hj⟩ := hp i
    rw [← hj]
    exact hpay j
  rw [complexPayoff_sum_right]
  simp_rw [hp_pay, ← Finset.sum_mul, hsum, one_mul]

/-- Lemma 7.2: if $w_0 \in S^n_\beta$ is an equalizing strategy of player $II$
with equalizing constant $c$, then $\mathrm{Re}(z^* A w_0) = c$ for every $z \in S^m_\alpha$. -/
theorem complexPayoff_eq_of_isEqualizingStrategyII {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {w₀ : Fin n → ℂ} {c : ℝ}
    (hw₀ : IsEqualizingStrategyII A α β w₀ c) {z : Fin m → ℂ}
    (hz : z ∈ mixedStrategySet m α) :
    complexPayoff A z w₀ = c := by
  rw [mixedStrategySet_eq_convexHull_range_pureStrategyVec m hα₀ hα₁,
    mem_convexHull_iff_exists_fintype] at hz
  obtain ⟨ι, _, lam, p, _, hsum, hp, rfl⟩ := hz
  have hpay := (isEqualizingStrategyII_iff.mp hw₀).2
  have hp_pay : ∀ i : ι, complexPayoff A (p i) w₀ = c := fun i ↦ by
    obtain ⟨j, hj⟩ := hp i
    rw [← hj]
    exact hpay j
  rw [complexPayoff_sum_left]
  simp_rw [hp_pay, ← Finset.sum_mul, hsum, one_mul]

/-- Theorem 7.3: if $z_0 \in S^m_\alpha$ is an equalizing strategy of player
$I$ with constant $c_1$ and $w_0 \in S^n_\beta$ is an equalizing strategy of player $II$ with
constant $c_2$, then $(z_0, w_0)$ is a complex Nash equilibrium of $G_{\mathcal{C}}(A)$, both
strategies are optimal, and $c_1 = c_2 = v_A$. -/
theorem isComplexNashEquilibrium_and_gameValue_eq_of_isEqualizingStrategy {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} {c₁ c₂ : ℝ}
    (hz₀ : IsEqualizingStrategyI A α β z₀ c₁) (hw₀ : IsEqualizingStrategyII A α β w₀ c₂) :
    IsComplexNashEquilibrium A α β z₀ w₀ ∧ IsOptimalStrategyI A α β z₀ ∧
      IsOptimalStrategyII A α β w₀ ∧ c₁ = c₂ ∧ c₂ = gameValue A α β := by
  have hz₀_mem : z₀ ∈ mixedStrategySet m α := (isEqualizingStrategyI_iff.mp hz₀).1
  have hw₀_mem : w₀ ∈ mixedStrategySet n β := (isEqualizingStrategyII_iff.mp hw₀).1
  have hI : ∀ w ∈ mixedStrategySet n β, complexPayoff A z₀ w = c₁ :=
    fun _ hw ↦ complexPayoff_eq_of_isEqualizingStrategyI hβ₀ hβ₁ hz₀ hw
  have hII : ∀ z ∈ mixedStrategySet m α, complexPayoff A z w₀ = c₂ :=
    fun _ hz ↦ complexPayoff_eq_of_isEqualizingStrategyII hα₀ hα₁ hw₀ hz
  have hc₁ : complexPayoff A z₀ w₀ = c₁ := hI w₀ hw₀_mem
  have hc₂ : complexPayoff A z₀ w₀ = c₂ := hII z₀ hz₀_mem
  have hc_eq : c₁ = c₂ := hc₁.symm.trans hc₂
  have hnash : IsComplexNashEquilibrium A α β z₀ w₀ :=
    isComplexNashEquilibrium_iff.mpr ⟨hz₀_mem, hw₀_mem, fun z hz w hw ↦
      ⟨(hII z hz).trans hc₂.symm |>.le, hc₁.trans (hI w hw).symm |>.le⟩⟩
  obtain ⟨hlow, hhigh⟩ :=
    mixedLowerValue_eq_and_mixedUpperValue_eq_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash
  obtain ⟨hoptI, hoptII⟩ :=
    (isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hβ₀ hβ₁ (hlow.trans hhigh.symm)).mp
      hnash
  have hval : gameValue A α β = complexPayoff A z₀ w₀ :=
    gameValue_eq_complexPayoff_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash
  exact ⟨hnash, hoptI, hoptII, hc_eq, hc₂.symm.trans hval.symm⟩

/-! ### Proposition 7.4 and Theorem 7.5 -/

/-- Proposition 7.4 (, player $I$): player $I$ has an equalizing strategy if and
only if the linear system is feasible. -/
theorem exists_isEqualizingStrategyI_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (∃ z c₁, IsEqualizingStrategyI A α β z c₁) ↔
      ∃ (z : Fin m → ℂ) (c₁ : ℝ),
        (∀ j : Fin (n ^ 2), complexPayoff A z (pureStrategyVec β j) = c₁) ∧
          ∑ i, z i = 1 ∧ ∀ i, |(z i).arg| ≤ α := by
  simp only [isEqualizingStrategyI_iff, mem_mixedStrategySet_iff]
  exact ⟨fun ⟨z, c₁, ⟨harg, hsum⟩, hpay⟩ ↦ ⟨z, c₁, hpay, hsum, harg⟩,
    fun ⟨z, c₁, hpay, hsum, harg⟩ ↦ ⟨z, c₁, ⟨harg, hsum⟩, hpay⟩⟩

/-- Proposition 7.4 (, player $II$): player $II$ has an equalizing strategy if and
only if the linear system is feasible. -/
theorem exists_isEqualizingStrategyII_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    (∃ w c₂, IsEqualizingStrategyII A α β w c₂) ↔
      ∃ (w : Fin n → ℂ) (c₂ : ℝ),
        (∀ i : Fin (m ^ 2), complexPayoff A (pureStrategyVec α i) w = c₂) ∧
          ∑ j, w j = 1 ∧ ∀ j, |(w j).arg| ≤ β := by
  simp only [isEqualizingStrategyII_iff, mem_mixedStrategySet_iff]
  exact ⟨fun ⟨w, c₂, ⟨harg, hsum⟩, hpay⟩ ↦ ⟨w, c₂, hpay, hsum, harg⟩,
    fun ⟨w, c₂, hpay, hsum, harg⟩ ↦ ⟨w, c₂, ⟨harg, hsum⟩, hpay⟩⟩

/-- Equation for player $I$: equality of $\mathrm{Re}(z^* A d^j) = c_1$ across
all pure strategies $d^j$ with $\beta \in (0, \frac{\pi}{2})$ forces all column sums
$\sum_{i=1}^m \overline{z_i} a_{ij}$ to share the same imaginary part. -/
theorem im_sum_conj_mul_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z : Fin m → ℂ} {c₁ : ℝ}
    (hpay : ∀ j : Fin (n ^ 2), complexPayoff A z (pureStrategyVec β j) = c₁)
    (k l : Fin n) :
    (∑ i : Fin m, conj (z i) * A i k).im = (∑ i : Fin m, conj (z i) * A i l).im := by
  have hre : ∀ r : Fin n, (∑ i : Fin m, conj (z i) * A i r).re = c₁ := fun r ↦ by
    obtain ⟨j, hj⟩ := exists_pureStrategyVec_eq_purePairStrategy β r r
    have h := hpay j
    rw [hj, complexPayoff_purePairStrategy_right] at h
    linarith
  obtain ⟨j, hj⟩ := exists_pureStrategyVec_eq_purePairStrategy β k l
  have h := hpay j
  rw [hj, complexPayoff_purePairStrategy_right, hre k, hre l] at h
  have hmul : argParam β *
      ((∑ i : Fin m, conj (z i) * A i l).im - (∑ i : Fin m, conj (z i) * A i k).im) = 0 := by
    linarith
  have hdiff := (mul_eq_zero.mp hmul).resolve_left (argParam_pos hβ₀ hβ₁).ne'
  linarith

/-- Player $II$ counterpart to: equality of $\mathrm{Re}((d^i)^* A w) = c_2$
across all pure strategies $d^i$ with $\alpha \in (0, \frac{\pi}{2})$ forces all row sums
$\sum_{j=1}^n a_{ij} w_j$ to share the same imaginary part. -/
theorem im_sum_mul_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) {w : Fin n → ℂ} {c₂ : ℝ}
    (hpay : ∀ i : Fin (m ^ 2), complexPayoff A (pureStrategyVec α i) w = c₂)
    (k l : Fin m) :
    (∑ j : Fin n, A k j * w j).im = (∑ j : Fin n, A l j * w j).im := by
  have hre : ∀ r : Fin m, (∑ j : Fin n, A r j * w j).re = c₂ := fun r ↦ by
    obtain ⟨i, hi⟩ := exists_pureStrategyVec_eq_purePairStrategy α r r
    have h := hpay i
    rw [hi, complexPayoff_purePairStrategy_left] at h
    linarith
  obtain ⟨i, hi⟩ := exists_pureStrategyVec_eq_purePairStrategy α k l
  have h := hpay i
  rw [hi, complexPayoff_purePairStrategy_left, hre k, hre l] at h
  have hmul : argParam α *
      ((∑ j : Fin n, A k j * w j).im - (∑ j : Fin n, A l j * w j).im) = 0 := by
    linarith
  have hdiff := (mul_eq_zero.mp hmul).resolve_left (argParam_pos hα₀ hα₁).ne'
  linarith

/-- Equivalence of systems and for player $I$: when
$n \ge 1$ and $\beta \in (0, \frac{\pi}{2})$, $z$ is equalizing with constant $c_1$ if and only if
$z$ solves `SolvesComplexSystemI A α z η` for some $\eta \in \mathbb{C}$ with
$\mathrm{Re}(\eta) = c_1$. -/
theorem isEqualizingStrategyI_iff_solvesComplexSystemI {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    (z : Fin m → ℂ) (c₁ : ℝ) :
    IsEqualizingStrategyI A α β z c₁ ↔
      ∃ η : ℂ, η.re = c₁ ∧ SolvesComplexSystemI A α z η := by
  rw [isEqualizingStrategyI_iff, mem_mixedStrategySet_iff]
  constructor
  · rintro ⟨⟨harg, hsum⟩, hpay⟩
    refine ⟨⟨c₁, (∑ i : Fin m, conj (z i) * A i 0).im⟩, rfl, solvesComplexSystemI_iff.mpr
      ⟨fun j ↦ ?_, (sum_conj_eq_one_iff z).mpr hsum, fun i ↦ (abs_arg_conj (z i)).symm ▸ harg i⟩⟩
    obtain ⟨k, hk⟩ := exists_pureStrategyVec_eq_purePairStrategy β j j
    have hjk := hpay k
    rw [hk, complexPayoff_purePairStrategy_right] at hjk
    exact Complex.ext (by linarith) (im_sum_conj_mul_eq hβ₀ hβ₁ hpay j 0)
  · rintro ⟨η, hη, hsys⟩
    obtain ⟨hcol, hsum, harg⟩ := solvesComplexSystemI_iff.mp hsys
    refine ⟨⟨fun i ↦ (abs_arg_conj (z i)) ▸ harg i, (sum_conj_eq_one_iff z).mp hsum⟩, fun j ↦ ?_⟩
    obtain ⟨k, l, hkl⟩ := pureStrategyVec_eq_purePairStrategy β j
    rw [hkl, complexPayoff_purePairStrategy_right, hcol k, hcol l, hη]
    ring

/-- Equivalence of systems and for player $II$: when
$m \ge 1$ and $\alpha \in (0, \frac{\pi}{2})$, $w$ is equalizing with constant $c_2$ if and only
if $w$ solves `SolvesComplexSystemII A β w θ` for some $\theta \in \mathbb{C}$ with
$\mathrm{Re}(\theta) = c_2$. -/
theorem isEqualizingStrategyII_iff_solvesComplexSystemII {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (w : Fin n → ℂ) (c₂ : ℝ) :
    IsEqualizingStrategyII A α β w c₂ ↔
      ∃ θ : ℂ, θ.re = c₂ ∧ SolvesComplexSystemII A β w θ := by
  rw [isEqualizingStrategyII_iff, mem_mixedStrategySet_iff]
  constructor
  · rintro ⟨⟨harg, hsum⟩, hpay⟩
    refine ⟨⟨c₂, (∑ j : Fin n, A 0 j * w j).im⟩, rfl, solvesComplexSystemII_iff.mpr
      ⟨fun i ↦ ?_, hsum, harg⟩⟩
    obtain ⟨k, hk⟩ := exists_pureStrategyVec_eq_purePairStrategy α i i
    have hik := hpay k
    rw [hk, complexPayoff_purePairStrategy_left] at hik
    exact Complex.ext (by linarith) (im_sum_mul_eq hα₀ hα₁ hpay i 0)
  · rintro ⟨θ, hθ, hsys⟩
    obtain ⟨hrow, hsum, harg⟩ := solvesComplexSystemII_iff.mp hsys
    refine ⟨⟨harg, hsum⟩, fun i ↦ ?_⟩
    obtain ⟨k, l, hkl⟩ := pureStrategyVec_eq_purePairStrategy α i
    rw [hkl, complexPayoff_purePairStrategy_left, hrow k, hrow l, hθ]
    ring

/-- Theorem 7.5 (, value equality): whenever $z_0, \eta$ solve and $w_0, \theta$ solve, $(z_0,
w_0)$ is a mixed complex Nash
equilibrium and $\mathrm{Re}(\eta) = \mathrm{Re}(\theta) = v_A$. -/
theorem re_eq_gameValue_of_solvesComplexSystems {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    {z₀ : Fin m → ℂ} {η : ℂ} {w₀ : Fin n → ℂ} {θ : ℂ}
    (hz₀ : SolvesComplexSystemI A α z₀ η) (hw₀ : SolvesComplexSystemII A β w₀ θ) :
    IsComplexNashEquilibrium A α β z₀ w₀ ∧ η.re = θ.re ∧ θ.re = gameValue A α β := by
  have hm : NeZero m := neZero_of_sum_eq_one (solvesComplexSystemI_iff.mp hz₀).2.1
  have hn : NeZero n := neZero_of_sum_eq_one (solvesComplexSystemII_iff.mp hw₀).2.1
  have hz₀_eq : IsEqualizingStrategyI A α β z₀ η.re :=
    (isEqualizingStrategyI_iff_solvesComplexSystemI A hβ₀ hβ₁ z₀ η.re).mpr ⟨η, rfl, hz₀⟩
  have hw₀_eq : IsEqualizingStrategyII A α β w₀ θ.re :=
    (isEqualizingStrategyII_iff_solvesComplexSystemII A hα₀ hα₁ w₀ θ.re).mpr ⟨θ, rfl, hw₀⟩
  obtain ⟨hnash, _, _, hc, hval⟩ :=
    isComplexNashEquilibrium_and_gameValue_eq_of_isEqualizingStrategy hα₀ hα₁ hβ₀ hβ₁ hz₀_eq hw₀_eq
  exact ⟨hnash, hc, hval⟩

/-- Theorem 7.5 (, equivalence): $G_{\mathcal{C}}(A)$ has a complex Nash
equilibrium in equalizing strategies if and only if both linear systems and admit at least one
solution. -/
theorem exists_equalizing_isComplexNashEquilibrium_iff_solvesComplexSystems {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    (∃ z₀ w₀ c₁ c₂,
        IsEqualizingStrategyI A α β z₀ c₁ ∧ IsEqualizingStrategyII A α β w₀ c₂ ∧
          IsComplexNashEquilibrium A α β z₀ w₀) ↔
      (∃ z₀ η, SolvesComplexSystemI A α z₀ η) ∧ (∃ w₀ θ, SolvesComplexSystemII A β w₀ θ) := by
  constructor
  · rintro ⟨z₀, w₀, c₁, c₂, hz₀, hw₀, _⟩
    have hm : NeZero m := neZero_of_sum_eq_one
      (mem_mixedStrategySet_iff.mp (isEqualizingStrategyI_iff.mp hz₀).1).2
    have hn : NeZero n := neZero_of_sum_eq_one
      (mem_mixedStrategySet_iff.mp (isEqualizingStrategyII_iff.mp hw₀).1).2
    obtain ⟨η, _, hη⟩ := (isEqualizingStrategyI_iff_solvesComplexSystemI A hβ₀ hβ₁ z₀ c₁).mp hz₀
    obtain ⟨θ, _, hθ⟩ := (isEqualizingStrategyII_iff_solvesComplexSystemII A hα₀ hα₁ w₀ c₂).mp hw₀
    exact ⟨⟨z₀, η, hη⟩, ⟨w₀, θ, hθ⟩⟩
  · rintro ⟨⟨z₀, η, hz₀⟩, ⟨w₀, θ, hw₀⟩⟩
    have hm : NeZero m := neZero_of_sum_eq_one (solvesComplexSystemI_iff.mp hz₀).2.1
    have hn : NeZero n := neZero_of_sum_eq_one (solvesComplexSystemII_iff.mp hw₀).2.1
    have hz₀_eq : IsEqualizingStrategyI A α β z₀ η.re :=
      (isEqualizingStrategyI_iff_solvesComplexSystemI A hβ₀ hβ₁ z₀ η.re).mpr ⟨η, rfl, hz₀⟩
    have hw₀_eq : IsEqualizingStrategyII A α β w₀ θ.re :=
      (isEqualizingStrategyII_iff_solvesComplexSystemII A hα₀ hα₁ w₀ θ.re).mpr ⟨θ, rfl, hw₀⟩
    obtain ⟨hnash, _⟩ := re_eq_gameValue_of_solvesComplexSystems hα₀ hα₁ hβ₀ hβ₁ hz₀ hw₀
    exact ⟨z₀, w₀, η.re, θ.re, hz₀_eq, hw₀_eq, hnash⟩

/-! ### Remark 7.6 and nonexistence of smallest equalizing argument -/

/-- Remark 7.6 (single-column elimination condition): any solution $z$ of on
$A$ satisfies $\mathrm{Im}(z^* A e^{j_0}) = \mathrm{Im}(z^* A e^{j_1})$ for all columns
$j_0, j_1$. -/
theorem col_elimination_cond_of_solvesComplexSystemI {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α : ℝ} {z : Fin m → ℂ} {η : ℂ} (hz : SolvesComplexSystemI A α z η) (j₀ j₁ : Fin n) :
    (star z ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im = (star z ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im := by
  have hcol := (solvesComplexSystemI_iff.mp hz).1
  rw [star_dotProduct_mulVec_single, star_dotProduct_mulVec_single, hcol j₀, hcol j₁]

/-- Remark 7.6 (pair-column elimination condition): any solution $z$ of on $A$
satisfies $\mathrm{Im}(z^* A e^{j_0}) = t\, \mathrm{Im}(z^* A e^{j_1}) + (1 - t)\,
\mathrm{Im}(z^* A e^{j_2})$ for all columns $j_0, j_1, j_2$ and $t \in \mathbb{R}$. -/
theorem col_pair_elimination_cond_of_solvesComplexSystemI {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α : ℝ} {z : Fin m → ℂ} {η : ℂ} (hz : SolvesComplexSystemI A α z η) (j₀ j₁ j₂ : Fin n)
    (t : ℝ) :
    (star z ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      t * (star z ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im +
        (1 - t) * (star z ⬝ᵥ (A *ᵥ Pi.single j₂ 1)).im := by
  have hcol := (solvesComplexSystemI_iff.mp hz).1
  rw [star_dotProduct_mulVec_single, star_dotProduct_mulVec_single, star_dotProduct_mulVec_single,
    hcol j₀, hcol j₁, hcol j₂]
  ring

/-- Remark 7.6 (single-row elimination condition): any solution $w$ of on $A$
satisfies $\mathrm{Im}((e^{i_0})^* A w) = \mathrm{Im}((e^{i_1})^* A w)$ for all rows $i_0, i_1$. -/
theorem row_elimination_cond_of_solvesComplexSystemII {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {β : ℝ} {w : Fin n → ℂ} {θ : ℂ} (hw : SolvesComplexSystemII A β w θ) (i₀ i₁ : Fin m) :
    (star (Pi.single i₀ 1) ⬝ᵥ (A *ᵥ w)).im = (star (Pi.single i₁ 1) ⬝ᵥ (A *ᵥ w)).im := by
  have hrow := (solvesComplexSystemII_iff.mp hw).1
  rw [star_single_dotProduct_mulVec, star_single_dotProduct_mulVec, hrow i₀, hrow i₁]

/-- Remark 7.6 (pair-row elimination condition): any solution $w$ of on $A$
satisfies $\mathrm{Im}((e^{i_0})^* A w) = t\, \mathrm{Im}((e^{i_1})^* A w) + (1 - t)\,
\mathrm{Im}((e^{i_2})^* A w)$ for all rows $i_0, i_1, i_2$ and $t \in \mathbb{R}$. -/
theorem row_pair_elimination_cond_of_solvesComplexSystemII {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {β : ℝ} {w : Fin n → ℂ} {θ : ℂ} (hw : SolvesComplexSystemII A β w θ) (i₀ i₁ i₂ : Fin m)
    (t : ℝ) :
    (star (Pi.single i₀ 1) ⬝ᵥ (A *ᵥ w)).im =
      t * (star (Pi.single i₁ 1) ⬝ᵥ (A *ᵥ w)).im +
        (1 - t) * (star (Pi.single i₂ 1) ⬝ᵥ (A *ᵥ w)).im := by
  have hrow := (solvesComplexSystemII_iff.mp hw).1
  rw [star_single_dotProduct_mulVec, star_single_dotProduct_mulVec, star_single_dotProduct_mulVec,
    hrow i₀, hrow i₁, hrow i₂]
  ring

/-- Nonexistence of smallest equalizing argument (`main.tex` line 1112): there exists a payoff
matrix $A$ for which no $\gamma$ satisfies `IsSmallestEqualizingArgument A γ`. -/
theorem exists_not_exists_isSmallestEqualizingArgument :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ¬ ∃ γ : ℝ, IsSmallestEqualizingArgument A γ := by
  refine ⟨0, fun ⟨γ, hγ⟩ ↦ ?_⟩
  rw [isSmallestEqualizingArgument_def] at hγ
  obtain ⟨⟨_, _, hlt, _⟩, _⟩ := hγ
  have h0 : ∀ i j : Fin (2 ^ 2),
      complexPayoff (0 : Matrix (Fin 2) (Fin 2) ℂ) (pureStrategyVec γ i)
        (pureStrategyVec γ j) = 0 := fun i j ↦ by
    simp [complexPayoff_def]
  rw [pureLowerValue_def, pureUpperValue_def] at hlt
  simp_rw [h0, Finset.inf'_const, Finset.sup'_const] at hlt
  exact lt_irrefl 0 hlt

end Papers.arxiv_2204_02277
