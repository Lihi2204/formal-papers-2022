module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04426.BakerEscape
public import Papers.arxiv_2212_04426.CompleteInvariance
public import Papers.arxiv_2212_04426.PlurisubharmonicSeq

/-!
# Absorbing Domain Synthesis, Lemma 3, and Lemma 4

This module synthesizes the inclusions $U \subseteq A$ (`BakerEscape.lean`) and $A \subseteq U$
(`CompleteInvariance.lean`) to prove $U = A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$, establishing
Lemma 4 (`\label{l4}`: $L$ is an absorbing domain for the Baker domain $U$), Lemma 3 (`\label{l3}`:
$\limsup_{n \to \infty} u_n = 0$ on $U \setminus A = \emptyset$), the combined headline theorem
from Section 1, and a concrete counterexample to the algebraic deduction step in the paper's proof
of Lemma 3 (`main.tex`, line 146), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.bakerDomain_eq_absorbingUnion`: the equality
  $U = A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$.
* `Papers.arxiv_2212_04426.bakerDomain_sdiff_absorbingUnion_eq_empty`: $U \setminus A =
  \emptyset$.
* `Papers.arxiv_2212_04426.isAbsorbingDomain_invariantSet`: Lemma 4, proving that
  $L$ is an absorbing domain for the Baker domain $U$.
* `Papers.arxiv_2212_04426.exists_transcendentalSkewProduct_hasBakerDomain_with_absorbingDomain`:
  existence of a transcendental skew-product on $\mathbb{C}^2$ having a Baker domain $U$ with an
  absorbing domain $L$.
* `Papers.arxiv_2212_04426.limsup_uIter_eq_zero_on_sdiff`: Lemma 3, which holds
  since $U \setminus A = \emptyset$.
* `Papers.arxiv_2212_04426.exists_seq_uBase_lt_neg_alpha_not_mem_invariantSlice`: counterexample
  to the proof step on line 146 of `main.tex` claiming that $u_n < -\alpha_1$ (with $\alpha_1 > 0$)
  and $|z_n|, |w_n| \to \infty$ force $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n > \alpha_2 > 1$.

## Source correspondence

* `main.tex`, Section 1 (lines 63--71) and Section 2 (Lemma 3,
  lines 142--148, and Lemma 4, lines 149--154).

## Formalization notes

* In `arXiv:2212.04426v1`, Section 2, line 146 (proof of Lemma 3 `\label{l3}`), the paper assumes
  $u_n(z_0, w_0) < -\alpha_1$ for some $\alpha_1 > 0$ and all $n \ge N$, rewrites this as
  $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n \ge (\alpha_1 - 1)(|w_n| + |z_n|)$, and deduces from
  $|z_n|, |w_n| \to \infty$ that $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n > \alpha_2 > 1$ for large
  $n$. When $0 < \alpha_1 \le 1$, the factor $\alpha_1 - 1$ is non-positive, so the right-hand side
  diverges to $-\infty$ (or stays $0$) rather than $+\infty$;
  `exists_seq_uBase_lt_neg_alpha_not_mem_invariantSlice` exhibits an explicit counterexample
  sequence $(z_n, w_n) = (n + 1, n + 1)$ with $\alpha_1 = 1/2$. Nevertheless, $U = A$ holds by
  `bakerDomain_eq_absorbingUnion`, so both Lemma 4 (`\label{l4}`) and Lemma 3 (`\label{l3}`, on
  the empty set $U \setminus A$) are true.
-/

public section
noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2212_04426

/-- The Baker domain $U$ coincides with the absorbing union
$A = \bigcup_{n \in \mathbb{N}} F^{-n}(L)$. -/
theorem bakerDomain_eq_absorbingUnion : bakerDomain = absorbingUnion :=
  Subset.antisymm bakerDomain_subset_absorbingUnion absorbingUnion_subset_bakerDomain

/-- The complement $U \setminus A$ is empty. -/
theorem bakerDomain_sdiff_absorbingUnion_eq_empty : bakerDomain \ absorbingUnion = ∅ := by
  rw [bakerDomain_eq_absorbingUnion, sdiff_self]

/-- Lemma 4 (`\label{l4}`): the forward-invariant domain $L = \bigcup_{\alpha > 1} L_\alpha$ is an
absorbing domain for the Baker domain $U$ of `skewMap`. -/
theorem isAbsorbingDomain_invariantSet :
    IsAbsorbingDomain skewMap bakerDomain invariantSet :=
  isAbsorbingDomain_iff.mpr
    ⟨isOpen_invariantSet, isConnected_invariantSet, invariantSet_subset_bakerDomain,
      mapsTo_skewMap_invariantSet, bakerDomain_eq_absorbingUnion.trans absorbingUnion_def⟩

/-- Combined headline result of `arXiv:2212.04426v1`: there exists a transcendental skew-product
$F : \mathbb{C}^2 \to \mathbb{C}^2$ having a Baker domain $U$ together with an absorbing domain
$L \subseteq U$. -/
theorem exists_transcendentalSkewProduct_hasBakerDomain_with_absorbingDomain :
    ∃ (F : ℂ × ℂ → ℂ × ℂ) (U L : Set (ℂ × ℂ)),
      IsTranscendentalSkewProduct F ∧ IsBakerDomain F U ∧ IsAbsorbingDomain F U L :=
  ⟨skewMap, bakerDomain, invariantSet, isTranscendentalSkewProduct_skewMap,
    isBakerDomain_bakerDomain, isAbsorbingDomain_invariantSet⟩

/-- Lemma 3 (`\label{l3}`): on $U \setminus A$, $\limsup_{n \to \infty} u_n = 0$. Since $U = A$
(`bakerDomain_eq_absorbingUnion`), the set $U \setminus A$ is empty and the statement holds. -/
theorem limsup_uIter_eq_zero_on_sdiff :
    ∀ p ∈ bakerDomain \ absorbingUnion,
      Filter.limsup (fun n : ℕ ↦ uIter n p) Filter.atTop = 0 := by
  intro p hp
  rw [bakerDomain_sdiff_absorbingUnion_eq_empty] at hp
  exact hp.elim

/-- Counterexample to the algebraic deduction step in the proof of Lemma 3 (`\label{l3}`, line 146
of `main.tex`): taking $\alpha_1 = 1 / 2 > 0$ and $(z_n, w_n) = (n + 1, n + 1)$, we have
$u_{\mathrm{base}}(z_n, w_n) < -\alpha_1$, $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n \ge
(\alpha_1 - 1)(\|w_n\| + \|z_n\|)$, and $\|z_n\|, \|w_n\| \to \infty$, yet
$(z_n, w_n) \notin L_{\alpha_2}$ (indeed $\mathrm{Re}\,w_n - \mathrm{Re}\,z_n = 0 \le \alpha_2$)
for every $\alpha_2 > 1$ and every $n \in \mathbb{N}$. -/
theorem exists_seq_uBase_lt_neg_alpha_not_mem_invariantSlice :
    ∃ (α₁ : ℝ) (seq : ℕ → ℂ × ℂ),
      0 < α₁ ∧
      (∀ n : ℕ, uBase (seq n) < -α₁) ∧
      (∀ n : ℕ, (α₁ - 1) * (‖(seq n).2‖ + ‖(seq n).1‖) ≤ (seq n).2.re - (seq n).1.re) ∧
      Tendsto (fun n : ℕ ↦ ‖(seq n).1‖) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ‖(seq n).2‖) atTop atTop ∧
      ∀ α₂ : ℝ, 1 < α₂ → ∀ n : ℕ, ¬ (α₂ < (seq n).2.re - (seq n).1.re) ∧
        seq n ∉ invariantSlice α₂ := by
  refine ⟨1 / 2, fun n ↦ (((n : ℝ) + 1 : ℝ), ((n : ℝ) + 1 : ℝ)), by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [uBase_apply]
    simp only [Complex.ofReal_re, sub_self, neg_zero, zero_div, zero_sub]
    norm_num
  · intro n
    simp only [Complex.ofReal_re, sub_self]
    have hnn : 0 ≤ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ + ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ := by positivity
    nlinarith
  · have hnorm : (fun n : ℕ ↦ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      funext n
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · have hnorm : (fun n : ℕ ↦ ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      funext n
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · intro α₂ hα₂ n
    refine ⟨?_, ?_⟩
    · simp only [Complex.ofReal_re, sub_self]
      linarith
    · rw [mem_invariantSlice_iff]
      simp only [Complex.ofReal_re]
      intro h
      linarith [h.1]

end Papers.arxiv_2212_04426
