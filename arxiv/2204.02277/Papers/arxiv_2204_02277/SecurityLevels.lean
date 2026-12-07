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

public import Papers.arxiv_2204_02277.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.GeometricPreliminaries
import Papers.arxiv_2204_02277.StrategyPolytope

/-!
# Section 4: Complex Strategies, Security Levels, and Nash Equilibria (`arXiv:2204.02277v2`)

This module formalizes Section 4 of Nick Dimou, *An Introduction to Complex Game Theory*
(`arXiv:2204.02277v2`), under standard Lean axioms: pure and mixed security levels, saddle-point
characterizations of pure and mixed Nash equilibria, payoff uniqueness and rectangularity,
extreme-point reductions of inner extrema, the $2 \times 2$ pure duality-gap witness, Weierstrass
attainment, negated Player-$II$ security identities and display counterexamples, and the ordering
$\underline{h} \le \underline{v} \le \overline{v} \le \overline{h}$.

## Main declarations

- `pureLowerValue_le_pureUpperValue`, `isPureComplexNashEquilibrium_iff`,
  `isPureComplexNashEquilibrium_pureStrategyVec_iff`,
  `complexPayoff_eq_of_isPureComplexNashEquilibrium`, `pureLowerValue_eq_pureUpperValue_iff`
- `pureGapExampleMatrix`, `pureLowerValue_lt_pureUpperValue_pureGapExampleMatrix`,
  `not_exists_isPureComplexNashEquilibrium_pureGapExampleMatrix`
- `sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec`,
  `sSup_complexPayoff_mixedStrategySet_eq_sup'_pureStrategyVec`,
  `mixedLowerValue_eq_sSup_inf'_pureStrategyVec`, `mixedUpperValue_eq_sInf_sup'_pureStrategyVec`
- `exists_mem_mixedStrategySet_eq_mixedLowerValue`,
  `exists_mem_mixedStrategySet_eq_mixedUpperValue`, `pureUpperValue_eq_neg_sup_inf_neg`,
  `mixedUpperValue_eq_neg_maximinValue_neg`, `exists_pureUpperValue_ne_sup_inf_neg`,
  `exists_mixedUpperValue_ne_sSup_sInf_neg`
- `mixedLowerValue_le_mixedUpperValue`, `isComplexNashEquilibrium_iff`,
  `complexPayoff_eq_of_isComplexNashEquilibrium`, `isComplexNashEquilibrium_of_cross`
- `pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue`,
  `mixedLowerValue_eq_mixedUpperValue_iff_exists_isComplexNashEquilibrium`,
  `gameValue_eq_complexPayoff_of_isComplexNashEquilibrium`,
  `isComplexNashEquilibrium_iff_isOptimalStrategy`

## Source correspondence

- `main.tex` lines 361–410: Definition 4.3,
  Propositions 4.4–4.5, Corollary 4.6, Proposition 4.7, and the $2 \times 2$ pure gap matrix.
- `main.tex` lines 411–493: Definition 4.8, Propositions 4.9–4.10,
  Corollary 4.11, Lemma 4.12, Theorem 4.13, and Proposition 4.14.

## Formalization Notes

- In `main.tex` lines 368 and 422, the intermediate displays omit an outer
  minus sign and keep Player $I$'s outer maximization order; on `onesMatrix 2 2` they equal $-1$
  while $\overline{h} = \overline{v} = 1$ (`exists_pureUpperValue_ne_sup_inf_neg`,
  `exists_mixedUpperValue_ne_sSup_sInf_neg`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Continuity and lattice helpers for `complexPayoff` -/

/-- For fixed $w \in \mathbb{C}^n$, $z \mapsto \mathrm{Re}(z^* A w)$ is continuous. -/
theorem continuous_complexPayoff_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (w : Fin n → ℂ) : Continuous fun z ↦ complexPayoff A z w := by
  simpa only [complexPayoff_eq_realInner] using continuous_realInner_left (A *ᵥ w)

/-- For fixed $z \in \mathbb{C}^m$, $w \mapsto \mathrm{Re}(z^* A w)$ is continuous. -/
theorem continuous_complexPayoff_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (z : Fin m → ℂ) : Continuous fun w ↦ complexPayoff A z w := by
  simpa only [complexPayoff_eq_realInner_conjTranspose] using
    continuous_realInner_right (Aᴴ *ᵥ z)

private theorem continuous_sum_univ {X : Type*} [TopologicalSpace X] :
    ∀ {k : ℕ} (f : Fin k → X → ℝ), (∀ i, Continuous (f i)) → Continuous fun x ↦ ∑ i, f i x
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, f, hf => by
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (continuous_sum_univ (fun i ↦ f i.succ) fun i ↦ hf i.succ)

/-- Joint continuity of $(z, w) \mapsto \mathrm{Re}(z^* A w)$. -/
theorem continuous_uncurry_complexPayoff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Continuous (Function.uncurry (complexPayoff A)) := by
  have h_eq : Function.uncurry (complexPayoff A) = fun p : (Fin m → ℂ) × (Fin n → ℂ) ↦
      ∑ i, ∑ j, (conj (p.1 i) * (A i j * p.2 j)).re := by
    ext ⟨z, w⟩
    simp [Function.uncurry, complexPayoff_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h_eq]; refine continuous_sum_univ _ fun i ↦ continuous_sum_univ _ fun j ↦ ?_
  exact Complex.continuous_re.comp ((continuous_star.comp ((continuous_apply i).comp
    continuous_fst)).mul (continuous_const.mul ((continuous_apply j).comp continuous_snd)))

private theorem isSaddlePointOn_neg_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {z₀ : E₁} {w₀ : E₂} (hz₀ : z₀ ∈ X) (hw₀ : w₀ ∈ Y) :
    IsSaddlePointOn X Y (fun z w ↦ -f z w) z₀ w₀ ↔
      ∀ z ∈ X, ∀ w ∈ Y, f z w₀ ≤ f z₀ w₀ ∧ f z₀ w₀ ≤ f z₀ w :=
  ⟨fun hs z hz w hw ↦ ⟨neg_le_neg_iff.mp (hs z hz w₀ hw₀), neg_le_neg_iff.mp (hs z₀ hz₀ w hw)⟩,
    fun h z hz w hw ↦ neg_le_neg ((h z hz w hw).1.trans (h z hz w hw).2)⟩

private theorem sSup_image_eq_of_forall_le {ι : Type*} {S : Set ι} {f : ι → ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ S) (hle : ∀ x ∈ S, f x ≤ f x₀) : sSup (f '' S) = f x₀ :=
  le_antisymm (csSup_le ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))
    (le_csSup ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨x₀, hx₀, rfl⟩)

private theorem sInf_image_eq_of_forall_ge {ι : Type*} {S : Set ι} {f : ι → ℝ} {x₀ : ι}
    (hx₀ : x₀ ∈ S) (hge : ∀ x ∈ S, f x₀ ≤ f x) : sInf (f '' S) = f x₀ :=
  le_antisymm (csInf_le ⟨f x₀, by rintro _ ⟨x, hx, rfl⟩; exact hge x hx⟩ ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx))

private theorem finset_inf'_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (s.inf' hs fun i ↦ -f i) = -s.sup' hs f :=
  le_antisymm
    (le_neg.mpr (Finset.sup'_le hs f fun _ hi ↦ le_neg.mpr (Finset.inf'_le (fun j ↦ -f j) hi)))
    (Finset.le_inf' hs (fun j ↦ -f j) fun _ hi ↦ neg_le_neg (Finset.le_sup' f hi))

private theorem finset_sup'_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    (s.sup' hs fun i ↦ -f i) = -s.inf' hs f := by
  simpa [neg_eq_iff_eq_neg] using (finset_inf'_neg hs (fun i ↦ -f i)).symm

private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs fun i ↦ f i x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a _ _ hne ih =>
    simp_rw [Finset.inf'_cons hne]
    exact (hf a (Finset.mem_cons.mpr (Or.inl rfl))).inf
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs fun i ↦ f i x :=
  (funext fun _ ↦ by rw [finset_inf'_neg, neg_neg] :
    (fun x ↦ s.sup' hs fun i ↦ f i x) = fun x ↦ -(s.inf' hs fun i ↦ -f i x)) ▸
    (continuous_finset_inf' hs fun i hi ↦ (hf i hi).neg).neg

/-! ### Pure-strategy security levels and Nash equilibria (`main.tex` lines 361–410) -/

/-- Weak duality in pure complex strategies: $\underline{h} \le \overline{h}$. -/
theorem pureLowerValue_le_pureUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    pureLowerValue A α β ≤ pureUpperValue A α β := by
  rw [pureLowerValue_def, pureUpperValue_def]
  exact Finset.sup'_le _ _ fun i _ ↦ Finset.le_inf' _ _ fun j _ ↦
    (Finset.inf'_le _ (Finset.mem_univ j)).trans (Finset.le_sup' (fun i' : Fin (m ^ 2) ↦
      complexPayoff A (pureStrategyVec α i') (pureStrategyVec β j)) (Finset.mem_univ i))

/-- Saddle-point characterization of pure complex Nash equilibria on
$T^m_\alpha \times T^n_\beta$. -/
theorem isPureComplexNashEquilibrium_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} :
    IsPureComplexNashEquilibrium A α β z₀ w₀ ↔
      z₀ ∈ pureStrategySet m α ∧ w₀ ∈ pureStrategySet n β ∧
        ∀ z ∈ pureStrategySet m α, ∀ w ∈ pureStrategySet n β,
          complexPayoff A z w₀ ≤ complexPayoff A z₀ w₀ ∧
            complexPayoff A z₀ w₀ ≤ complexPayoff A z₀ w := by
  rw [isPureComplexNashEquilibrium_def, complexGamePayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  exact and_congr_right fun hz₀ ↦ and_congr_right fun hw₀ ↦ isSaddlePointOn_neg_iff hz₀ hw₀

/-- Indexed saddle-point characterization of pure complex Nash equilibria at
$(d^{i_0}(\alpha), d^{j_0}(\beta))$ for $\alpha, \beta \in (0, \frac{\pi}{2})$. -/
theorem isPureComplexNashEquilibrium_pureStrategyVec_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (i₀ : Fin (m ^ 2)) (j₀ : Fin (n ^ 2)) :
    IsPureComplexNashEquilibrium A α β (pureStrategyVec α i₀) (pureStrategyVec β j₀) ↔
      ∀ (i : Fin (m ^ 2)) (j : Fin (n ^ 2)),
        complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j₀) ≤
          complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) ∧
        complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) ≤
          complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j) := by
  rw [isPureComplexNashEquilibrium_iff, pureStrategySet_eq_range_pureStrategyVec m hα₀ hα₁,
    pureStrategySet_eq_range_pureStrategyVec n hβ₀ hβ₁]
  exact ⟨fun ⟨_, _, h⟩ i j ↦ h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩,
    fun h ↦ ⟨⟨i₀, rfl⟩, ⟨j₀, rfl⟩, by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j⟩⟩

/-- Any two pure complex Nash equilibria yield the same payoff value. -/
theorem complexPayoff_eq_of_isPureComplexNashEquilibrium {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {z₀ z₁ : Fin m → ℂ} {w₀ w₁ : Fin n → ℂ}
    (h₀ : IsPureComplexNashEquilibrium A α β z₀ w₀)
    (h₁ : IsPureComplexNashEquilibrium A α β z₁ w₁) :
    complexPayoff A z₀ w₀ = complexPayoff A z₁ w₁ := by
  obtain ⟨hz₀, hw₀, hs₀⟩ := isPureComplexNashEquilibrium_iff.mp h₀
  obtain ⟨hz₁, hw₁, hs₁⟩ := isPureComplexNashEquilibrium_iff.mp h₁
  exact le_antisymm ((hs₀ z₀ hz₀ w₁ hw₁).2.trans (hs₁ z₀ hz₀ w₁ hw₁).1)
    ((hs₁ z₁ hz₁ w₀ hw₀).2.trans (hs₀ z₁ hz₁ w₀ hw₀).1)

/-- At any pure complex Nash equilibrium $(z_0, w_0)$ with
$\alpha, \beta \in (0, \frac{\pi}{2})$, both pure security levels $\underline{h}$ and
$\overline{h}$ equal $\mathrm{Re}(z_0^* A w_0)$. -/
theorem pureLowerValue_eq_complexPayoff_of_isPureComplexNashEquilibrium {m n : ℕ}
    [NeZero m] [NeZero n] {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} (h : IsPureComplexNashEquilibrium A α β z₀ w₀) :
    pureLowerValue A α β = complexPayoff A z₀ w₀ ∧
      pureUpperValue A α β = complexPayoff A z₀ w₀ := by
  obtain ⟨hz₀, hw₀, _⟩ := isPureComplexNashEquilibrium_iff.mp h
  rw [pureStrategySet_eq_range_pureStrategyVec m hα₀ hα₁] at hz₀
  rw [pureStrategySet_eq_range_pureStrategyVec n hβ₀ hβ₁] at hw₀
  obtain ⟨i₀, rfl⟩ := hz₀; obtain ⟨j₀, rfl⟩ := hw₀
  have hs := (isPureComplexNashEquilibrium_pureStrategyVec_iff A hα₀ hα₁ hβ₀ hβ₁ i₀ j₀).mp h
  have hlow : complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) ≤
      pureLowerValue A α β :=
    pureLowerValue_def A α β ▸ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ (hs i₀ j).2).trans
      (Finset.le_sup' (fun i : Fin (m ^ 2) ↦ Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin (n ^ 2) ↦ complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j))
        (Finset.mem_univ i₀))
  have hhigh : pureUpperValue A α β ≤
      complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) :=
    pureUpperValue_def A α β ▸ (Finset.inf'_le (fun j : Fin (n ^ 2) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)) (Finset.mem_univ j₀)).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hs i j₀).1)
  have hle := pureLowerValue_le_pureUpperValue A α β; exact ⟨by linarith, by linarith⟩

/-- Equality of pure security levels $\underline{h} = \overline{h}$ holds if and only if there
exists a pure complex Nash equilibrium $(d^{i_0}(\alpha), d^{j_0}(\beta))$ with
$\underline{h} = \mathrm{Re}((d^{i_0}(\alpha))^* A d^{j_0}(\beta))$. -/
theorem pureLowerValue_eq_pureUpperValue_iff_with_value {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    pureLowerValue A α β = pureUpperValue A α β ↔
      ∃ (i₀ : Fin (m ^ 2)) (j₀ : Fin (n ^ 2)),
        IsPureComplexNashEquilibrium A α β (pureStrategyVec α i₀) (pureStrategyVec β j₀) ∧
          pureLowerValue A α β =
            complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) := by
  constructor
  · intro heq
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (m ^ 2) ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j))
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin (n ^ 2) ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j))
    have hlow := (pureLowerValue_def A α β).trans hi₀
    have hhigh := (pureUpperValue_def A α β).trans hj₀
    have hge := hlow ▸ Finset.inf'_le (fun j : Fin (n ^ 2) ↦
      complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j)) (Finset.mem_univ j₀)
    have hle := hhigh ▸ Finset.le_sup' (fun i : Fin (m ^ 2) ↦
      complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j₀)) (Finset.mem_univ i₀)
    have hval : pureLowerValue A α β =
        complexPayoff A (pureStrategyVec α i₀) (pureStrategyVec β j₀) := by linarith
    refine ⟨i₀, j₀, (isPureComplexNashEquilibrium_pureStrategyVec_iff A hα₀ hα₁ hβ₀ hβ₁ i₀ j₀).mpr
      fun i j ↦ ⟨(Finset.le_sup' (fun i' : Fin (m ^ 2) ↦ complexPayoff A (pureStrategyVec α i')
        (pureStrategyVec β j₀)) (Finset.mem_univ i)).trans_eq (hhigh.symm.trans (heq.symm.trans
          hval)), (hval.symm.trans hlow).trans_le (Finset.inf'_le _ (Finset.mem_univ j))⟩, hval⟩
  · rintro ⟨i₀, j₀, hnash, -⟩
    have h := pureLowerValue_eq_complexPayoff_of_isPureComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash
    exact h.1.trans h.2.symm

/-- Equality of pure security levels $\underline{h} = \overline{h}$ holds if and only if there
exists a pure complex Nash equilibrium $(d^{i_0}(\alpha), d^{j_0}(\beta))$. -/
theorem pureLowerValue_eq_pureUpperValue_iff {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    pureLowerValue A α β = pureUpperValue A α β ↔
      ∃ (i₀ : Fin (m ^ 2)) (j₀ : Fin (n ^ 2)),
        IsPureComplexNashEquilibrium A α β (pureStrategyVec α i₀) (pureStrategyVec β j₀) :=
  (pureLowerValue_eq_pureUpperValue_iff_with_value A hα₀ hα₁ hβ₀ hβ₁).trans
    ⟨fun ⟨i₀, j₀, h, _⟩ ↦ ⟨i₀, j₀, h⟩, fun ⟨i₀, j₀, h⟩ ↦ ⟨i₀, j₀, h,
      (pureLowerValue_eq_complexPayoff_of_isPureComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ h).1⟩⟩

/-! ### Explicit $2 \times 2$ pure-strategy duality-gap example (`main.tex` lines 406–410) -/

/-- The $2 \times 2$ payoff matrix $\begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix}$ exhibiting a
strict pure-strategy security-level gap $\underline{h} < \overline{h}$. -/
def pureGapExampleMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![1, 0]]

/-- Definitional formula for `pureGapExampleMatrix`. -/
theorem pureGapExampleMatrix_def :
    pureGapExampleMatrix = Matrix.of ![![0, 2], ![1, 0]] := by rfl

/-- Entrywise evaluation of `pureGapExampleMatrix`. -/
@[simp, grind =]
theorem pureGapExampleMatrix_apply (i j : Fin 2) :
    pureGapExampleMatrix i j = ![![0, 2], ![1, 0]] i j := by rfl

private theorem complexPayoff_pureGapExampleMatrix (z w : Fin 2 → ℂ) :
    complexPayoff pureGapExampleMatrix z w =
      2 * ((z 0).re * (w 1).re + (z 0).im * (w 1).im) +
        ((z 1).re * (w 0).re + (z 1).im * (w 0).im) := by
  rw [complexPayoff_def]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re]; ring

/-- Strict pure-strategy duality gap $\underline{h} < \overline{h}$ on `pureGapExampleMatrix` for
every $\alpha, \beta \in (0, \frac{\pi}{2})$. -/
theorem pureLowerValue_lt_pureUpperValue_pureGapExampleMatrix {α β : ℝ}
    (_hα₀ : 0 < α) (_hα₁ : α < Real.pi / 2) (_hβ₀ : 0 < β) (_hβ₁ : β < Real.pi / 2) :
    pureLowerValue pureGapExampleMatrix α β < pureUpperValue pureGapExampleMatrix α β := by
  have hz0 : ∀ γ, pureStrategyVec (m := 2) γ 0 = Pi.single 0 1 := pureStrategyVec_fin2_zero
  have hz1 : ∀ γ, pureStrategyVec (m := 2) γ 1 = Pi.single 1 1 := pureStrategyVec_fin2_one
  have hz2 : ∀ γ, pureStrategyVec (m := 2) γ 2 = purePairStrategy γ 0 1 :=
    pureStrategyVec_fin2_two
  have hz3 : ∀ γ, pureStrategyVec (m := 2) γ 3 = purePairStrategy γ 1 0 :=
    pureStrategyVec_fin2_three
  have hle : ∀ i j : Fin 4, complexPayoff pureGapExampleMatrix
      (pureStrategyVec α i) (pureStrategyVec β j) ≤ 1 / 2 →
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 4 ↦
        complexPayoff pureGapExampleMatrix (pureStrategyVec α i) (pureStrategyVec β k)) ≤ 1 / 2 :=
    fun _ j h ↦ (Finset.inf'_le _ (Finset.mem_univ j)).trans h
  have hge : ∀ i j : Fin 4, 1 ≤ complexPayoff pureGapExampleMatrix
      (pureStrategyVec α i) (pureStrategyVec β j) →
      1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 4 ↦
        complexPayoff pureGapExampleMatrix (pureStrategyVec α k) (pureStrategyVec β j)) :=
    fun i _ h ↦ h.trans (Finset.le_sup' (fun k : Fin 4 ↦
      complexPayoff pureGapExampleMatrix (pureStrategyVec α k) (pureStrategyVec β _))
      (Finset.mem_univ i))
  have hlow : pureLowerValue pureGapExampleMatrix α β ≤ 1 / 2 := by
    rw [pureLowerValue_def]; refine Finset.sup'_le _ _ fun i _ ↦ ?_; fin_cases i
    · exact hle 0 0 (by simp [hz0, complexPayoff_pureGapExampleMatrix])
    · exact hle 1 1 (by simp [hz1, complexPayoff_pureGapExampleMatrix])
    · exact hle 2 0 (by
        simp [hz2, hz0, complexPayoff_pureGapExampleMatrix, purePairStrategy_apply])
    · exact hle 3 0 (by
        simp [hz3, hz0, complexPayoff_pureGapExampleMatrix, purePairStrategy_apply])
  have hhigh : 1 ≤ pureUpperValue pureGapExampleMatrix α β := by
    rw [pureUpperValue_def]; refine Finset.le_inf' _ _ fun j _ ↦ ?_; fin_cases j
    · exact hge 1 0 (by simp [hz1, hz0, complexPayoff_pureGapExampleMatrix])
    · exact hge 0 1 (by simp [hz0, hz1, complexPayoff_pureGapExampleMatrix])
    · exact hge 0 2 (by
        simp [hz0, hz2, complexPayoff_pureGapExampleMatrix, purePairStrategy_apply])
    · exact hge 0 3 (by
        simp [hz0, hz3, complexPayoff_pureGapExampleMatrix, purePairStrategy_apply])
  linarith

/-- `pureGapExampleMatrix` admits no complex Nash equilibrium in pure strategies for any
$\alpha, \beta \in (0, \frac{\pi}{2})$. -/
theorem not_exists_isPureComplexNashEquilibrium_pureGapExampleMatrix {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ¬ ∃ z₀ w₀, IsPureComplexNashEquilibrium pureGapExampleMatrix α β z₀ w₀ := by
  rintro ⟨z₀, w₀, h⟩
  obtain ⟨h1, h2⟩ :=
    pureLowerValue_eq_complexPayoff_of_isPureComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ h
  exact (pureLowerValue_lt_pureUpperValue_pureGapExampleMatrix hα₀ hα₁ hβ₀ hβ₁).ne
    (h1.trans h2.symm)

/-! ### Extreme-point reduction, Weierstrass attainment, and negated security levels -/

/-- For every $z \in \mathbb{C}^m$ and $\beta \in (0, \frac{\pi}{2})$, $\inf_{w \in S^n_\beta}
\mathrm{Re}(z^* A w) = \min_{j \in \mathcal{J}} \mathrm{Re}(z^* A d^j)$. -/
theorem sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    (z : Fin m → ℂ) :
    sInf ((fun w ↦ complexPayoff A z w) '' mixedStrategySet n β) =
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j) := by
  obtain ⟨w₀, hw₀_ext, hw₀_min⟩ :=
    exists_extremePoint_isMinLPOptimal_of_isPolytope (isPolytope_mixedStrategySet n hβ₀ hβ₁)
      (nonempty_mixedStrategySet n hβ₀.le) (Aᴴ *ᵥ z)
  rw [← pureStrategySet_def, pureStrategySet_eq_range_pureStrategyVec n hβ₀ hβ₁] at hw₀_ext
  obtain ⟨j₀, rfl⟩ := hw₀_ext
  obtain ⟨hw₀_mem, hw₀_le⟩ := isMinLPOptimal_iff.mp hw₀_min
  have hge : ∀ w ∈ mixedStrategySet n β,
      complexPayoff A z (pureStrategyVec β j₀) ≤ complexPayoff A z w := fun w hw ↦ by
    simpa only [complexPayoff_eq_realInner_conjTranspose] using hw₀_le w hw
  rw [sInf_image_eq_of_forall_ge hw₀_mem hge]
  exact le_antisymm
    (Finset.le_inf' _ _ fun j _ ↦ hge _ (pureStrategyVec_mem_mixedStrategySet hβ₀ hβ₁ j))
    (Finset.inf'_le _ (Finset.mem_univ j₀))

/-- For every $w \in \mathbb{C}^n$ and $\alpha \in (0, \frac{\pi}{2})$,
$\sup_{z \in S^m_\alpha} \mathrm{Re}(z^* A w) =
\max_{i \in \mathcal{I}} \mathrm{Re}((d^i)^* A w)$. -/
theorem sSup_complexPayoff_mixedStrategySet_eq_sup'_pureStrategyVec {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℂ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (w : Fin n → ℂ) :
    sSup ((fun z ↦ complexPayoff A z w) '' mixedStrategySet m α) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w := by
  obtain ⟨z₀, hz₀_ext, hz₀_max⟩ :=
    exists_extremePoint_isMaxLPOptimal_of_isPolytope (isPolytope_mixedStrategySet m hα₀ hα₁)
      (nonempty_mixedStrategySet m hα₀.le) (A *ᵥ w)
  rw [← pureStrategySet_def, pureStrategySet_eq_range_pureStrategyVec m hα₀ hα₁] at hz₀_ext
  obtain ⟨i₀, rfl⟩ := hz₀_ext
  obtain ⟨hz₀_mem, hz₀_ge⟩ := isMaxLPOptimal_iff.mp hz₀_max
  have hle : ∀ z ∈ mixedStrategySet m α,
      complexPayoff A z w ≤ complexPayoff A (pureStrategyVec α i₀) w := fun z hz ↦ by
    simpa only [complexPayoff_eq_realInner, realInner_comm] using hz₀_ge z hz
  rw [sSup_image_eq_of_forall_le (f := fun z ↦ complexPayoff A z w) hz₀_mem hle]
  exact le_antisymm
    (Finset.le_sup' (fun i : Fin (m ^ 2) ↦ complexPayoff A (pureStrategyVec α i) w)
      (Finset.mem_univ i₀))
    (Finset.sup'_le _ _ fun i _ ↦ hle _ (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i))

/-- Reduction of Player $I$'s mixed security level $\underline{v}$ to maximization over
$z \in S^m_\alpha$ of $\min_{j \in \mathcal{J}} \mathrm{Re}(z^* A d^j)$. -/
theorem mixedLowerValue_eq_sSup_inf'_pureStrategyVec {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    mixedLowerValue A α β =
      sSup ((fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) '' mixedStrategySet m α) := by
  rw [mixedLowerValue_def, GameTheory.maximinValue_def]
  simp_rw [sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec A hβ₀ hβ₁]

/-- Reduction of Player $II$'s mixed security level $\overline{v}$ to minimization over
$w \in S^n_\beta$ of $\max_{i \in \mathcal{I}} \mathrm{Re}((d^i)^* A w)$. -/
theorem mixedUpperValue_eq_sInf_sup'_pureStrategyVec {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℂ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (β : ℝ) :
    mixedUpperValue A α β =
      sInf ((fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) '' mixedStrategySet n β) := by
  rw [mixedUpperValue_def, GameTheory.minimaxValue_def]
  simp_rw [sSup_complexPayoff_mixedStrategySet_eq_sup'_pureStrategyVec A hα₀ hα₁]

/-- Every feasible mixed strategy $z \in S^m_\alpha$ yields a pure-column minimum bounded above by
$\underline{v}$. -/
theorem inf'_pureStrategyVec_le_mixedLowerValue {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ mixedStrategySet m α) :
    (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
      complexPayoff A z (pureStrategyVec β j)) ≤ mixedLowerValue A α β := by
  rw [mixedLowerValue_eq_sSup_inf'_pureStrategyVec A α hβ₀ hβ₁]
  exact le_csSup ((isCompact_mixedStrategySet m hα₀ hα₁).image (continuous_finset_inf'
    Finset.univ_nonempty fun j _ ↦
      continuous_complexPayoff_left A (pureStrategyVec β j))).bddAbove
    ⟨z, hz, rfl⟩

/-- Every feasible mixed strategy $w \in S^n_\beta$ yields a pure-row maximum bounded below by
$\overline{v}$. -/
theorem mixedUpperValue_le_sup'_pureStrategyVec {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {w : Fin n → ℂ} (hw : w ∈ mixedStrategySet n β) :
    mixedUpperValue A α β ≤
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w := by
  rw [mixedUpperValue_eq_sInf_sup'_pureStrategyVec A hα₀ hα₁ β]
  exact csInf_le ((isCompact_mixedStrategySet n hβ₀ hβ₁).image (continuous_finset_sup'
    Finset.univ_nonempty fun i _ ↦
      continuous_complexPayoff_right A (pureStrategyVec α i))).bddBelow
    ⟨w, hw, rfl⟩

/-- Weierstrass attainment of Player $I$'s mixed security level $\underline{v}$ on
$S^m_\alpha$. -/
theorem exists_mem_mixedStrategySet_eq_mixedLowerValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ z₀ ∈ mixedStrategySet m α,
      sInf ((fun w ↦ complexPayoff A z₀ w) '' mixedStrategySet n β) =
        mixedLowerValue A α β := by
  let g : (Fin m → ℂ) → ℝ := fun z ↦ sInf ((fun w ↦ complexPayoff A z w) '' mixedStrategySet n β)
  have hg_cont : Continuous g :=
    (funext (sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec A hβ₀ hβ₁) :
      g = fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z (pureStrategyVec β j)) ▸
      continuous_finset_inf' Finset.univ_nonempty fun j _ ↦
        continuous_complexPayoff_left A (pureStrategyVec β j)
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_mixedStrategySet m hα₀ hα₁).exists_isMaxOn
    (nonempty_mixedStrategySet m hα₀.le) hg_cont.continuousOn
  rw [mixedLowerValue_def, GameTheory.maximinValue_def]
  exact ⟨z₀, hz₀, (sSup_image_eq_of_forall_le hz₀ (isMaxOn_iff.mp hmax)).symm⟩

/-- Weierstrass attainment of Player $II$'s mixed security level $\overline{v}$ on $S^n_\beta$. -/
theorem exists_mem_mixedStrategySet_eq_mixedUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ w₀ ∈ mixedStrategySet n β,
      sSup ((fun z ↦ complexPayoff A z w₀) '' mixedStrategySet m α) =
        mixedUpperValue A α β := by
  let g : (Fin n → ℂ) → ℝ := fun w ↦ sSup ((fun z ↦ complexPayoff A z w) '' mixedStrategySet m α)
  have hg_cont : Continuous g :=
    (funext (sSup_complexPayoff_mixedStrategySet_eq_sup'_pureStrategyVec A hα₀ hα₁) :
      g = fun w ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w) ▸
      continuous_finset_sup' Finset.univ_nonempty fun i _ ↦
        continuous_complexPayoff_right A (pureStrategyVec α i)
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_mixedStrategySet n hβ₀ hβ₁).exists_isMinOn
    (nonempty_mixedStrategySet n hβ₀.le) hg_cont.continuousOn
  rw [mixedUpperValue_def, GameTheory.minimaxValue_def]
  exact ⟨w₀, hw₀, (sInf_image_eq_of_forall_ge hw₀ (isMinOn_iff.mp hmin)).symm⟩

/-- Attainment form of Player $I$'s pure-column security reduction on $S^m_\alpha$. -/
theorem exists_mem_mixedStrategySet_mixedLowerValue_eq_inf'_pureStrategyVec
    {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ z₀ ∈ mixedStrategySet m α,
      mixedLowerValue A α β = Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
        complexPayoff A z₀ (pureStrategyVec β j) := by
  obtain ⟨z₀, hz₀, heq⟩ := exists_mem_mixedStrategySet_eq_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
  exact ⟨z₀, hz₀, sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec A hβ₀ hβ₁ z₀ ▸
    heq.symm⟩

/-- Attainment form of Player $II$'s pure-row security reduction on $S^n_\beta$. -/
theorem exists_mem_mixedStrategySet_mixedUpperValue_eq_sup'_pureStrategyVec
    {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ w₀ ∈ mixedStrategySet n β,
      mixedUpperValue A α β = Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
        complexPayoff A (pureStrategyVec α i) w₀ := by
  obtain ⟨w₀, hw₀, heq⟩ := exists_mem_mixedStrategySet_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  exact ⟨w₀, hw₀, sSup_complexPayoff_mixedStrategySet_eq_sup'_pureStrategyVec A hα₀ hα₁ w₀ ▸
    heq.symm⟩

/-- Existence of an optimal mixed strategy for Player $I$ guaranteeing at least
$\underline{v}$. -/
theorem exists_isOptimalStrategyI {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ z₀, IsOptimalStrategyI A α β z₀ := by
  obtain ⟨z₀, hz₀, heq⟩ := exists_mem_mixedStrategySet_eq_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
  exact ⟨z₀, isOptimalStrategyI_iff.mpr ⟨hz₀, fun w hw ↦ heq ▸ csInf_le
    ((isCompact_mixedStrategySet n hβ₀ hβ₁).image (continuous_complexPayoff_right A z₀)).bddBelow
    ⟨w, hw, rfl⟩⟩⟩

/-- Existence of an optimal mixed strategy for Player $II$ capping Player $I$'s payoff at most at
$\overline{v}$. -/
theorem exists_isOptimalStrategyII {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ w₀, IsOptimalStrategyII A α β w₀ := by
  obtain ⟨w₀, hw₀, heq⟩ := exists_mem_mixedStrategySet_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  exact ⟨w₀, isOptimalStrategyII_iff.mpr ⟨hw₀, fun z hz ↦ heq ▸ le_csSup
    ((isCompact_mixedStrategySet m hα₀ hα₁).image (continuous_complexPayoff_left A w₀)).bddAbove
    ⟨z, hz, rfl⟩⟩⟩

/-- True negated Player-$II$ security identity in pure strategies:
$\overline{h} = -\max_{j \in \mathcal{J}} \min_{i \in \mathcal{I}}
(-\mathrm{Re}((d^i)^* A d^j))$. -/
theorem pureUpperValue_eq_neg_sup_inf_neg {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) :
    pureUpperValue A α β =
      -(Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n ^ 2) ↦
          Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m ^ 2) ↦
            -complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j)) := by
  rw [pureUpperValue_def]; simp_rw [finset_inf'_neg, finset_sup'_neg, neg_neg]

private theorem sInf_image_neg_eq_neg_sSup {ι : Type*} {S : Set ι} {f : ι → ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove (f '' S)) :
    sInf ((fun x ↦ -f x) '' S) = -sSup (f '' S) := by
  have hbdd_neg : BddBelow ((fun x ↦ -f x) '' S) :=
    ⟨-sSup (f '' S), by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (le_csSup hbdd ⟨x, hx, rfl⟩)⟩
  refine le_antisymm (le_neg.mpr (csSup_le (hS.image f) ?_)) (le_csInf (hS.image _) ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact le_neg.mp (csInf_le hbdd_neg ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- True negated Player-$II$ security identity in mixed strategies:
$\overline{v} = -\sup_{w \in S^n_\beta} \inf_{z \in S^m_\alpha} (-\mathrm{Re}(z^* A w))$. -/
theorem mixedUpperValue_eq_neg_maximinValue_neg {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    mixedUpperValue A α β =
      -GameTheory.maximinValue (mixedStrategySet m α) (mixedStrategySet n β)
        (fun z w ↦ -complexPayoff A z w) := by
  rw [mixedUpperValue_def, GameTheory.minimaxValue_def, GameTheory.maximinValue_def]
  have hinner : ∀ w : Fin n → ℂ,
      sInf ((fun z ↦ -complexPayoff A z w) '' mixedStrategySet m α) =
        -sSup ((fun z ↦ complexPayoff A z w) '' mixedStrategySet m α) := fun w ↦
    sInf_image_neg_eq_neg_sSup (nonempty_mixedStrategySet m hα₀.le)
      ((isCompact_mixedStrategySet m hα₀ hα₁).image (continuous_complexPayoff_left A w)).bddAbove
  simp_rw [hinner]
  obtain ⟨z₀, hz₀⟩ := nonempty_mixedStrategySet m hα₀.le
  obtain ⟨M, hM⟩ := ((isCompact_mixedStrategySet n hβ₀ hβ₁).image
    (continuous_complexPayoff_right A z₀)).bddBelow
  have hbdd_sup : BddBelow
      ((fun w ↦ sSup ((fun z ↦ complexPayoff A z w) '' mixedStrategySet m α)) ''
        mixedStrategySet n β) :=
    ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact (hM ⟨w, hw, rfl⟩).trans (le_csSup
      ((isCompact_mixedStrategySet m hα₀ hα₁).image (continuous_complexPayoff_left A w)).bddAbove
      ⟨z₀, hz₀, rfl⟩)⟩
  obtain ⟨M', hM'⟩ := hbdd_sup
  have hsup := sInf_image_neg_eq_neg_sSup (S := mixedStrategySet n β)
    (f := fun w ↦ -sSup ((fun z ↦ complexPayoff A z w) '' mixedStrategySet m α))
    (nonempty_mixedStrategySet n hβ₀.le)
    ⟨-M', by rintro _ ⟨w, hw, rfl⟩; exact neg_le_neg (hM' ⟨w, hw, rfl⟩)⟩
  simpa [neg_eq_iff_eq_neg] using hsup

private theorem complexPayoff_onesMatrix_eq_one {m n : ℕ} {α β : ℝ} {z : Fin m → ℂ}
    {w : Fin n → ℂ} (hz : z ∈ mixedStrategySet m α) (hw : w ∈ mixedStrategySet n β) :
    complexPayoff (onesMatrix m n) z w = 1 := by
  have hAw : onesMatrix m n *ᵥ w = fun _ ↦ 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, (mem_mixedStrategySet_iff.mp hw).2]
  rw [complexPayoff_def, hAw]
  have hdot : star z ⬝ᵥ (fun _ : Fin m ↦ (1 : ℂ)) = star (∑ i, z i) := by simp [dotProduct]
  rw [hdot, (mem_mixedStrategySet_iff.mp hz).2, star_one, Complex.one_re]

/-- Genuine $2 \times 2$ counterexample to the intermediate pure upper-value display
$\max_{i \in \mathcal{I}} \min_{j \in \mathcal{J}} (-\mathrm{Re}((d^i)^* A d^j))$. -/
theorem exists_pureUpperValue_ne_sup_inf_neg :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℝ),
      0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2 ∧
      pureUpperValue A α β ≠
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 ^ 2) ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin (2 ^ 2) ↦
            -complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hα₀ : 0 < Real.pi / 4 := by linarith
  have hα₁ : Real.pi / 4 < Real.pi / 2 := by linarith
  refine ⟨onesMatrix 2 2, Real.pi / 4, Real.pi / 4, hα₀, hα₁, hα₀, hα₁, ?_⟩
  have hpay : ∀ i j : Fin (2 ^ 2), complexPayoff (onesMatrix 2 2)
      (pureStrategyVec (Real.pi / 4) i) (pureStrategyVec (Real.pi / 4) j) = 1 := fun i j ↦
    complexPayoff_onesMatrix_eq_one (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i)
      (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ j)
  rw [pureUpperValue_def]; simp_rw [hpay, Finset.inf'_const, Finset.sup'_const]; norm_num

/-- Genuine $2 \times 2$ counterexample to the intermediate mixed upper-value display
$\sup_{z \in S^m_\alpha} \inf_{w \in S^n_\beta} (-\mathrm{Re}(z^* A w))$. -/
theorem exists_mixedUpperValue_ne_sSup_sInf_neg :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℝ),
      0 < α ∧ α < Real.pi / 2 ∧ 0 < β ∧ β < Real.pi / 2 ∧
      mixedUpperValue A α β ≠
        sSup ((fun z ↦ sInf ((fun w ↦ -complexPayoff A z w) '' mixedStrategySet 2 β)) ''
          mixedStrategySet 2 α) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hα₀ : 0 < Real.pi / 4 := by linarith
  have hα₁ : Real.pi / 4 < Real.pi / 2 := by linarith
  refine ⟨onesMatrix 2 2, Real.pi / 4, Real.pi / 4, hα₀, hα₁, hα₀, hα₁, ?_⟩
  obtain ⟨z₀, hz₀⟩ := nonempty_mixedStrategySet 2 hα₀.le
  obtain ⟨w₀, hw₀⟩ := nonempty_mixedStrategySet 2 hα₀.le
  have hupper : mixedUpperValue (onesMatrix 2 2) (Real.pi / 4) (Real.pi / 4) = 1 := by
    rw [mixedUpperValue_eq_sInf_sup'_pureStrategyVec _ hα₀ hα₁]
    have h1 : ∀ w ∈ mixedStrategySet 2 (Real.pi / 4),
        (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (2 ^ 2) ↦
          complexPayoff (onesMatrix 2 2) (pureStrategyVec (Real.pi / 4) i) w) = 1 := fun w hw ↦ by
      simp_rw [show ∀ i : Fin (2 ^ 2), complexPayoff (onesMatrix 2 2)
          (pureStrategyVec (Real.pi / 4) i) w = 1 from fun i ↦
        complexPayoff_onesMatrix_eq_one (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i) hw,
        Finset.sup'_const]
    rw [sInf_image_eq_of_forall_ge hw₀ fun w hw ↦ by rw [h1 w₀ hw₀, h1 w hw], h1 w₀ hw₀]
  have htypo : sSup ((fun z ↦ sInf ((fun w ↦ -complexPayoff (onesMatrix 2 2) z w) ''
      mixedStrategySet 2 (Real.pi / 4))) '' mixedStrategySet 2 (Real.pi / 4)) = -1 := by
    have h1 : ∀ z ∈ mixedStrategySet 2 (Real.pi / 4),
        sInf ((fun w ↦ -complexPayoff (onesMatrix 2 2) z w) ''
          mixedStrategySet 2 (Real.pi / 4)) = -1 := fun z hz ↦ by
      rw [sInf_image_eq_of_forall_ge hw₀ fun w hw ↦ by
        rw [complexPayoff_onesMatrix_eq_one hz hw, complexPayoff_onesMatrix_eq_one hz hw₀],
        complexPayoff_onesMatrix_eq_one hz hw₀]
    rw [sSup_image_eq_of_forall_le hz₀ fun z hz ↦ by rw [h1 z hz, h1 z₀ hz₀], h1 z₀ hz₀]
  rw [hupper, htypo]; norm_num

/-! ### Mixed-strategy security levels, Nash equilibria, and ordering (`main.tex` 429–493) -/

/-- Weak duality in mixed complex strategies: $\underline{v} \le \overline{v}$. -/
theorem mixedLowerValue_le_mixedUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    mixedLowerValue A α β ≤ mixedUpperValue A α β :=
  (mixedLowerValue_def A α β).symm ▸ (mixedUpperValue_def A α β).symm ▸
    GameTheory.maximinValue_le_minimaxValue (nonempty_mixedStrategySet n hβ₀.le)
      (nonempty_mixedStrategySet m hα₀.le)
      (fun z _ ↦ ((isCompact_mixedStrategySet n hβ₀ hβ₁).image
        (continuous_complexPayoff_right A z)).bddBelow)
      (fun w _ ↦ ((isCompact_mixedStrategySet m hα₀ hα₁).image
        (continuous_complexPayoff_left A w)).bddAbove)

/-- Saddle-point characterization of mixed complex Nash equilibria on
$S^m_\alpha \times S^n_\beta$. -/
theorem isComplexNashEquilibrium_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} :
    IsComplexNashEquilibrium A α β z₀ w₀ ↔
      z₀ ∈ mixedStrategySet m α ∧ w₀ ∈ mixedStrategySet n β ∧
        ∀ z ∈ mixedStrategySet m α, ∀ w ∈ mixedStrategySet n β,
          complexPayoff A z w₀ ≤ complexPayoff A z₀ w₀ ∧
            complexPayoff A z₀ w₀ ≤ complexPayoff A z₀ w := by
  rw [isComplexNashEquilibrium_def, complexGamePayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
  exact and_congr_right fun hz₀ ↦ and_congr_right fun hw₀ ↦ isSaddlePointOn_neg_iff hz₀ hw₀

/-- Any two mixed complex Nash equilibria yield the same payoff value. -/
theorem complexPayoff_eq_of_isComplexNashEquilibrium {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {z₀ z₁ : Fin m → ℂ} {w₀ w₁ : Fin n → ℂ}
    (h₀ : IsComplexNashEquilibrium A α β z₀ w₀)
    (h₁ : IsComplexNashEquilibrium A α β z₁ w₁) :
    complexPayoff A z₀ w₀ = complexPayoff A z₁ w₁ := by
  obtain ⟨hz₀, hw₀, hs₀⟩ := isComplexNashEquilibrium_iff.mp h₀
  obtain ⟨hz₁, hw₁, hs₁⟩ := isComplexNashEquilibrium_iff.mp h₁
  exact le_antisymm ((hs₀ z₀ hz₀ w₁ hw₁).2.trans (hs₁ z₀ hz₀ w₁ hw₁).1)
    ((hs₁ z₁ hz₁ w₀ hw₀).2.trans (hs₀ z₁ hz₁ w₀ hw₀).1)

/-- Rectangularity and 4-way value equality of mixed complex Nash equilibria: if $(z_0, w_0)$ and
$(z_1, w_1)$ are complex Nash equilibria, then $(z_0, w_1)$ and $(z_1, w_0)$ are also complex Nash
equilibria with the same payoff value. -/
theorem isComplexNashEquilibrium_of_cross {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} {z₀ z₁ : Fin m → ℂ} {w₀ w₁ : Fin n → ℂ}
    (h₀ : IsComplexNashEquilibrium A α β z₀ w₀)
    (h₁ : IsComplexNashEquilibrium A α β z₁ w₁) :
    IsComplexNashEquilibrium A α β z₀ w₁ ∧ IsComplexNashEquilibrium A α β z₁ w₀ ∧
      complexPayoff A z₀ w₁ = complexPayoff A z₀ w₀ ∧
      complexPayoff A z₁ w₀ = complexPayoff A z₀ w₀ := by
  rw [isComplexNashEquilibrium_def, complexGamePayoff_def,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn] at h₀ h₁
  obtain ⟨hs₀₁, hs₁₀, hv₁, hv₂, -⟩ :=
    GameTheory.isSaddlePointOn_rectangular_value h₀.1 h₀.2.1 h₁.1 h₁.2.1 h₀.2.2 h₁.2.2
  have hk : ∀ {z w}, IsSaddlePointOn (mixedStrategySet m α) (mixedStrategySet n β)
      (fun z w ↦ -complexPayoff A z w) z w → z ∈ mixedStrategySet m α →
      w ∈ mixedStrategySet n β → IsComplexNashEquilibrium A α β z w := by
    intro z w hs hz hw
    rw [isComplexNashEquilibrium_def, complexGamePayoff_def,
      GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]
    exact ⟨hz, hw, hs⟩
  exact ⟨hk hs₀₁ h₀.1 h₁.2.1, hk hs₁₀ h₁.1 h₀.2.1,
    neg_inj.mp hv₁.symm, neg_inj.mp (hv₁.trans hv₂).symm⟩

/-- Cross-equilibrium swap projection: if $(z_0, w_0)$ and $(z_1, w_1)$ are complex Nash
equilibria, then $(z_0, w_1)$ is a complex Nash equilibrium. -/
theorem isComplexNashEquilibrium_swap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    {α β : ℝ} {z₀ z₁ : Fin m → ℂ} {w₀ w₁ : Fin n → ℂ}
    (h₀ : IsComplexNashEquilibrium A α β z₀ w₀)
    (h₁ : IsComplexNashEquilibrium A α β z₁ w₁) :
    IsComplexNashEquilibrium A α β z₀ w₁ :=
  (isComplexNashEquilibrium_of_cross h₀ h₁).1

/-- Complete ordering of pure and mixed complex security levels:
$\underline{h} \le \underline{v} \le \overline{v} \le \overline{h}$. -/
theorem pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue
    {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    pureLowerValue A α β ≤ mixedLowerValue A α β ∧
      mixedLowerValue A α β ≤ mixedUpperValue A α β ∧
      mixedUpperValue A α β ≤ pureUpperValue A α β :=
  ⟨pureLowerValue_def A α β ▸ Finset.sup'_le _ _ fun i _ ↦
      inf'_pureStrategyVec_le_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
        (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i),
    mixedLowerValue_le_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁,
    pureUpperValue_def A α β ▸ Finset.le_inf' _ _ fun j _ ↦
      mixedUpperValue_le_sup'_pureStrategyVec A hα₀ hα₁ hβ₀ hβ₁
        (pureStrategyVec_mem_mixedStrategySet hβ₀ hβ₁ j)⟩

/-- At any mixed complex Nash equilibrium $(z_0, w_0)$ with
$\alpha, \beta \in (0, \frac{\pi}{2})$, both mixed security levels $\underline{v}$ and
$\overline{v}$ equal $\mathrm{Re}(z_0^* A w_0)$. -/
theorem mixedLowerValue_eq_and_mixedUpperValue_eq_of_isComplexNashEquilibrium {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (h : IsComplexNashEquilibrium A α β z₀ w₀) :
    mixedLowerValue A α β = complexPayoff A z₀ w₀ ∧
      mixedUpperValue A α β = complexPayoff A z₀ w₀ := by
  obtain ⟨hz₀, hw₀, hs⟩ := isComplexNashEquilibrium_iff.mp h
  have hcont : Continuous (Function.uncurry (fun w z ↦ complexPayoff A z w)) :=
    (continuous_uncurry_complexPayoff A).comp continuous_swap
  obtain ⟨h1, h2⟩ := GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    (isCompact_mixedStrategySet n hβ₀ hβ₁) (isCompact_mixedStrategySet m hα₀ hα₁)
    hcont.continuousOn hw₀ hz₀ fun w hw z hz ↦ (hs z hz w hw).1.trans (hs z hz w hw).2
  rw [mixedLowerValue_def, mixedUpperValue_def]; exact ⟨h1, h2.symm⟩

/-- At any mixed complex Nash equilibrium $(z_0, w_0)$ with
$\alpha, \beta \in (0, \frac{\pi}{2})$, the game value $v_A$ equals
$\mathrm{Re}(z_0^* A w_0)$. -/
theorem gameValue_eq_complexPayoff_of_isComplexNashEquilibrium {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ}
    (h : IsComplexNashEquilibrium A α β z₀ w₀) :
    gameValue A α β = complexPayoff A z₀ w₀ :=
  gameValue_def A α β ▸
    (mixedLowerValue_eq_and_mixedUpperValue_eq_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ h).1

/-- When $\underline{v} = \overline{v}$ and $\alpha, \beta \in (0, \frac{\pi}{2})$, $(z_0, w_0)$
is a mixed complex Nash equilibrium if and only if $z_0$ and $w_0$ are optimal strategies. -/
theorem isComplexNashEquilibrium_iff_isOptimalStrategy {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (heq : mixedLowerValue A α β = mixedUpperValue A α β)
    {z₀ : Fin m → ℂ} {w₀ : Fin n → ℂ} :
    IsComplexNashEquilibrium A α β z₀ w₀ ↔
      IsOptimalStrategyI A α β z₀ ∧ IsOptimalStrategyII A α β w₀ := by
  constructor
  · intro h; obtain ⟨hz₀, hw₀, hs⟩ := isComplexNashEquilibrium_iff.mp h
    have hv :=
      mixedLowerValue_eq_and_mixedUpperValue_eq_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ h
    exact ⟨isOptimalStrategyI_iff.mpr ⟨hz₀, fun w hw ↦ hv.1.trans_le (hs z₀ hz₀ w hw).2⟩,
      isOptimalStrategyII_iff.mpr ⟨hw₀, fun z hz ↦ (hs z hz w₀ hw₀).1.trans_eq hv.2.symm⟩⟩
  · rintro ⟨hI, hII⟩
    obtain ⟨hz₀, hlow⟩ := isOptimalStrategyI_iff.mp hI
    obtain ⟨hw₀, hhigh⟩ := isOptimalStrategyII_iff.mp hII
    have hval : complexPayoff A z₀ w₀ = mixedLowerValue A α β :=
      le_antisymm ((hhigh z₀ hz₀).trans_eq heq.symm) (hlow w₀ hw₀)
    exact isComplexNashEquilibrium_iff.mpr ⟨hz₀, hw₀, fun z hz w hw ↦
      ⟨(hhigh z hz).trans_eq (heq.symm.trans hval.symm), hval.trans_le (hlow w hw)⟩⟩

/-- Equality of mixed security levels $\underline{v} = \overline{v}$ holds if and only if there
exists a mixed complex Nash equilibrium $(z_0, w_0)$ with $v_A = \mathrm{Re}(z_0^* A w_0)$. -/
theorem mixedLowerValue_eq_mixedUpperValue_iff_exists_isComplexNashEquilibrium
    {m n : ℕ} [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    mixedLowerValue A α β = mixedUpperValue A α β ↔
      ∃ z₀ w₀, IsComplexNashEquilibrium A α β z₀ w₀ := by
  constructor
  · intro heq
    obtain ⟨z₀, hz₀⟩ := exists_isOptimalStrategyI A hα₀ hα₁ hβ₀ hβ₁
    obtain ⟨w₀, hw₀⟩ := exists_isOptimalStrategyII A hα₀ hα₁ hβ₀ hβ₁
    exact ⟨z₀, w₀,
      (isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hβ₀ hβ₁ heq).mpr ⟨hz₀, hw₀⟩⟩
  · rintro ⟨z₀, w₀, hnash⟩
    have h :=
      mixedLowerValue_eq_and_mixedUpperValue_eq_of_isComplexNashEquilibrium hα₀ hα₁ hβ₀ hβ₁ hnash
    exact h.1.trans h.2.symm

end Papers.arxiv_2204_02277
