module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.ShiftInduction

/-!
# Convergence of Iterative Layer Shifting and Proof of Theorem 1

This module formalizes Claims 5.1, 5.3, and 5.6 (repaired with an empty separator layer
$L_{l(n), n} = \emptyset$), Lemma 5 (`\label{grandefinale}`), and **Theorem 1**
(`\label{theoremone}`) of the paper, proving under standard Lean axioms that every compression-rate
vector in the composite rate region $\hat{\mathcal{R}}_d$ lies in the layering rate region
$\hat{\mathcal{R}}(\mathbf{L}_d)$ for some layering $\mathbf{L}_d$.

## Main declarations

- `Papers.arxiv_2209_10017.violatingSeq_ne_relayNodes`: the maximum-cardinality violating set
  is never all of `relayNodes d` when $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$.
- `Papers.arxiv_2209_10017.liminfFinset_violatingSeq_nonempty`: Claim 5.1, nonemptiness of
  $U^* = \liminf_n U_n$ if the shift sequence never enters `layerRateRegion`.
- `Papers.arxiv_2209_10017.liminfFinset_violatingSeq_ssubset_relay`: strict containment
  $U^* \subset \mathcal{S}(d)$ when $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$.
- `Papers.arxiv_2209_10017.liminfFinset_violatingSeq_sdiff_eq_empty`: Claim 5.3,
  $\liminf_n (U_n \setminus U^*) = \emptyset$.
- `Papers.arxiv_2209_10017.exists_separator_layer`: Claim 5.6 (repaired), existence of a
  threshold $K$ and empty separator layer index $l(n)$ strictly separating `relayNodes d \ U*`
  (layers $\le l(n) - 1$) from $U^*$ (layers $\ge l(n) + 1$) for all $n \ge K$.
- `Papers.arxiv_2209_10017.exists_shiftLayeringSeq_mem_layerRateRegion`: Lemma 5
  (`\label{grandefinale}`).
- `Papers.arxiv_2209_10017.exists_layering_mem_layerRateRegion`: **Theorem 1**
  (`\label{theoremone}`).

## Source correspondence

In `arXiv:2209.10017`:
- `lemma7.tex:11-24`: `liminfFinset_violatingSeq_nonempty` (Claim 5.1) and
  `liminfFinset_violatingSeq_sdiff_eq_empty` (Claim 5.3).
- `lemma7.tex:25-98` (`\label{FDU}`, `\label{FDU2}`): `exists_separator_layer` (Claim 5.6).
- `lemma7.tex:1-4`, `99-178` (`\label{grandefinale}`):
  `exists_shiftLayeringSeq_mem_layerRateRegion` (Lemma 5).
- `mainresult.tex:11-14` (`\label{theoremone}`): `exists_layering_mem_layerRateRegion`
  (Theorem 1).

## Formalization notes

- In `lemma7.tex:28-30` (`\label{FDU}`–`\label{FDU2}`), both inclusions share the boundary index
  `l(n)`, which could mix relays of `relayNodes d \ U*` and `U*` at layer `l(n)`. Since the
  layer separation between `U*` and `relayNodes d \ U*` diverges, there is an empty separator layer
  `L_{l(n), n} = ∅` separating `relayNodes d \ U*` (layers `≤ l(n) - 1`) from `U*` (layers
  `≥ l(n) + 1`), formalized in `exists_separator_layer`.
- In `lemma7.tex:125, 136`, the subtracted entropy sums are printed with `+` instead of `-` and
  the upper limit of summation is `|L_{d,n}| - 1` rather than `|L_{d,n}|`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section ConvergenceClaims

variable {d : ℕ} {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

/-- When $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$, no term of `violatingSeq` can equal
all of `relayNodes d`, since `layerRateBound` and `compositeRateBound` agree at `relayNodes d`. -/
theorem violatingSeq_ne_relayNodes
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} {L₀ : Layering d}
    (hRhat : Rhat ∈ compositeRateRegion L₀.three_le P) (n : ℕ) :
    violatingSeq P Rhat L₀ n ≠ relayNodes d := by
  intro heq
  by_cases hmem : Rhat ∈ layerRateRegion P (shiftLayeringSeq P Rhat L₀ n)
  · have hU := maxViolatingSet_eq_empty_of_mem P (shiftLayeringSeq P Rhat L₀ n) Rhat hmem
    rw [violatingSeq_def, hU] at heq
    exact (relayNodes_nonempty d L₀.three_le).ne_empty heq.symm
  · have hviol := isViolatingSet_iff.mp (isMaximalViolatingSet_iff.mp
      (isMaximalViolatingSet_maxViolatingSet P (shiftLayeringSeq P Rhat L₀ n) Rhat hmem)).1
    rw [← violatingSeq_def, heq] at hviol
    have hcomp := (mem_compositeRateRegion_iff.mp hRhat) (relayNodes d) Finset.Subset.rfl
      (relayNodes_nonempty d L₀.three_le)
    rw [layerRateBound_full_eq_compositeRateBound P (shiftLayeringSeq P Rhat L₀ n)] at hviol
    linarith [hviol.2.2, hcomp]

/-- **Claim 5.1** (`lemma7.tex:11-14`): if $\hat{\mathbf{R}}$ never enters
`layerRateRegion P (shiftLayeringSeq P Rhat L₀ n)`, then `liminfFinset (violatingSeq P Rhat L₀)`
is nonempty. -/
theorem liminfFinset_violatingSeq_nonempty
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} {L₀ : Layering d}
    (hnot : ∀ n : ℕ, Rhat ∉ layerRateRegion P (shiftLayeringSeq P Rhat L₀ n)) :
    (liminfFinset (violatingSeq P Rhat L₀)).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hex : ∀ i ∈ relayNodes d, ∃ n : ℕ, i ∉ violatingSeq P Rhat L₀ n := by
    intro i hi
    have hnot_lim : i ∉ liminfFinset (violatingSeq P Rhat L₀) := hemp ▸ Finset.notMem_empty i
    rw [mem_liminfFinset_iff_atTop] at hnot_lim
    push Not at hnot_lim
    obtain ⟨n, _, hn⟩ := hnot_lim 0
    exact ⟨n, hn⟩
  let N : ℕ := (relayNodes d).attach.sup fun j ↦ Classical.choose (hex j.1 j.2) + 1
  have hsub : relayNodes d ⊆ validSeq P Rhat L₀ N := by
    intro i hi
    have hspec : i ∉ violatingSeq P Rhat L₀ (Classical.choose (hex i hi)) :=
      Classical.choose_spec (hex i hi)
    have hi_succ : i ∈ validSeq P Rhat L₀ (Classical.choose (hex i hi) + 1) := by
      rw [validSeq_succ]
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hspec⟩)
    have hle : Classical.choose (hex i hi) + 1 ≤ N :=
      Finset.le_sup (f := fun j : ↥(relayNodes d) ↦ Classical.choose (hex j.1 j.2) + 1)
        (Finset.mem_attach _ ⟨i, hi⟩)
    exact validSeq_mono P Rhat L₀ hle hi_succ
  have heq_rel : validSeq P Rhat L₀ N = relayNodes d :=
    Finset.Subset.antisymm (validSeq_subset_relay P Rhat L₀ N) hsub
  have hvalid := isValidSubset_validSeq P Rhat L₀ N
  rw [heq_rel] at hvalid
  exact hnot N (mem_layerRateRegion_of_isValidSubset_relayNodes P _ Rhat hvalid)

/-- `liminfFinset (violatingSeq P Rhat L₀)` is always contained in `relayNodes d`. -/
theorem liminfFinset_violatingSeq_subset_relay
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) :
    liminfFinset (violatingSeq P Rhat L₀) ⊆ relayNodes d :=
  liminfFinset_subset fun n _ ↦ violatingSeq_subset_relay P Rhat L₀ n

/-- When $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$, `liminfFinset (violatingSeq P Rhat L₀)` is
a strict subset of `relayNodes d`. -/
theorem liminfFinset_violatingSeq_ssubset_relay
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} {L₀ : Layering d}
    (hRhat : Rhat ∈ compositeRateRegion L₀.three_le P) :
    liminfFinset (violatingSeq P Rhat L₀) ⊂ relayNodes d := by
  classical
  refine Finset.ssubset_iff_subset_ne.mpr ⟨liminfFinset_violatingSeq_subset_relay P Rhat L₀, ?_⟩
  intro heq
  have hex : ∀ i ∈ liminfFinset (violatingSeq P Rhat L₀),
      ∃ N : ℕ, ∀ q ≥ N, i ∈ violatingSeq P Rhat L₀ q :=
    fun _ hi ↦ mem_liminfFinset_iff_atTop.mp hi
  let K : ℕ :=
    (liminfFinset (violatingSeq P Rhat L₀)).attach.sup fun j ↦ Classical.choose (hex j.1 j.2)
  have hK : liminfFinset (violatingSeq P Rhat L₀) ⊆ violatingSeq P Rhat L₀ K := by
    intro i hi
    have hspec := Classical.choose_spec (hex i hi)
    have hle : Classical.choose (hex i hi) ≤ K :=
      Finset.le_sup (f := fun j : ↥(liminfFinset (violatingSeq P Rhat L₀)) ↦
        Classical.choose (hex j.1 j.2)) (Finset.mem_attach _ ⟨i, hi⟩)
    exact hspec K hle
  rw [heq] at hK
  exact violatingSeq_ne_relayNodes P hRhat K
    (Finset.Subset.antisymm (violatingSeq_subset_relay P Rhat L₀ K) hK)

/-- **Claim 5.3** (`lemma7.tex:21-24`): $\liminf_n (U_n \setminus U^*) = \emptyset$. -/
theorem liminfFinset_violatingSeq_sdiff_eq_empty
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) :
    liminfFinset (fun n ↦
      violatingSeq P Rhat L₀ n \ liminfFinset (violatingSeq P Rhat L₀)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_liminfFinset_iff] at hi
  obtain ⟨n, hn1, hnq⟩ := hi
  have hiU : i ∈ liminfFinset (violatingSeq P Rhat L₀) :=
    mem_liminfFinset_iff.mpr ⟨n, hn1, fun q hq ↦ (Finset.mem_sdiff.mp (hnq q hq)).1⟩
  exact (Finset.mem_sdiff.mp (hnq n le_rfl)).2 hiU

private lemma exists_threshold_subset_violatingSeq
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) :
    ∃ K₁ : ℕ, ∀ n ≥ K₁, liminfFinset (violatingSeq P Rhat L₀) ⊆ violatingSeq P Rhat L₀ n := by
  classical
  have hex : ∀ i ∈ liminfFinset (violatingSeq P Rhat L₀),
      ∃ N : ℕ, ∀ q ≥ N, i ∈ violatingSeq P Rhat L₀ q :=
    fun _ hi ↦ mem_liminfFinset_iff_atTop.mp hi
  let K₁ : ℕ :=
    (liminfFinset (violatingSeq P Rhat L₀)).attach.sup fun j ↦ Classical.choose (hex j.1 j.2)
  refine ⟨K₁, fun n hn i hi ↦ ?_⟩
  have hle : Classical.choose (hex i hi) ≤ K₁ :=
    Finset.le_sup (f := fun j : ↥(liminfFinset (violatingSeq P Rhat L₀)) ↦
      Classical.choose (hex j.1 j.2)) (Finset.mem_attach _ ⟨i, hi⟩)
  exact Classical.choose_spec (hex i hi) n (hle.trans hn)

private lemma exists_threshold_sdiff_subset_validSeq
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) :
    ∃ K₂ : ℕ, ∀ n ≥ K₂,
      relayNodes d \ liminfFinset (violatingSeq P Rhat L₀) ⊆ validSeq P Rhat L₀ n := by
  classical
  let Ustar := liminfFinset (violatingSeq P Rhat L₀)
  have hex : ∀ i ∈ relayNodes d \ Ustar, ∃ n : ℕ, i ∉ violatingSeq P Rhat L₀ n := by
    intro i hi
    have hnot : i ∉ Ustar := (Finset.mem_sdiff.mp hi).2
    rw [mem_liminfFinset_iff_atTop] at hnot
    push Not at hnot
    obtain ⟨n, _, hn⟩ := hnot 0
    exact ⟨n, hn⟩
  let K₂ : ℕ :=
    (relayNodes d \ Ustar).attach.sup fun j ↦ Classical.choose (hex j.1 j.2) + 1
  refine ⟨K₂, fun n hn i hi ↦ ?_⟩
  have hspec := Classical.choose_spec (hex i hi)
  have hi_succ : i ∈ validSeq P Rhat L₀ (Classical.choose (hex i hi) + 1) := by
    rw [validSeq_succ]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hspec⟩)
  have hle : Classical.choose (hex i hi) + 1 ≤ K₂ :=
    Finset.le_sup (f := fun j : ↥(relayNodes d \ Ustar) ↦
      Classical.choose (hex j.1 j.2) + 1) (Finset.mem_attach _ ⟨i, hi⟩)
  exact validSeq_mono P Rhat L₀ (hle.trans hn) hi_succ

private lemma layerDiff_step_eq {L : Layering d} {U : Finset (Fin d)}
    {i j : Fin d} (hi_rel : i ∈ relayNodes d) (hj_rel : j ∈ relayNodes d) (hiU : i ∈ U) :
    ((shiftLayering L U).layerIndex i : ℤ) - ((shiftLayering L U).layerIndex j : ℤ) =
      if j ∈ U then (L.layerIndex i : ℤ) - (L.layerIndex j : ℤ)
      else ((L.layerIndex i : ℤ) - (L.layerIndex j : ℤ)) + 1 := by
  rw [layerIndex_shiftLayering L U hi_rel, layerIndex_shiftLayering L U hj_rel,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hiU))]
  split_ifs <;> push_cast <;> ring

private lemma exists_pair_layerDiff_ge
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) {K₁ : ℕ}
    (hK₁ : ∀ n ≥ K₁, liminfFinset (violatingSeq P Rhat L₀) ⊆ violatingSeq P Rhat L₀ n)
    {i j : Fin d} (hi : i ∈ liminfFinset (violatingSeq P Rhat L₀))
    (hj : j ∈ relayNodes d \ liminfFinset (violatingSeq P Rhat L₀)) :
    ∃ N ≥ K₁, ∀ n ≥ N,
      (2 : ℤ) ≤ ((shiftLayeringSeq P Rhat L₀ n).layerIndex i : ℤ) -
        ((shiftLayeringSeq P Rhat L₀ n).layerIndex j : ℤ) := by
  let Lseq := shiftLayeringSeq P Rhat L₀
  let U := violatingSeq P Rhat L₀
  let e : ℕ → ℤ := fun n ↦ ((Lseq n).layerIndex i : ℤ) - ((Lseq n).layerIndex j : ℤ)
  have hi_rel : i ∈ relayNodes d := liminfFinset_violatingSeq_subset_relay P Rhat L₀ hi
  have hj_rel : j ∈ relayNodes d := (Finset.mem_sdiff.mp hj).1
  have hj_not : j ∉ liminfFinset U := (Finset.mem_sdiff.mp hj).2
  have hstep_le : ∀ n ≥ K₁, e n ≤ e (n + 1) := fun n hn ↦ by
    dsimp only [e, Lseq]
    rw [shiftLayeringSeq_succ, ← violatingSeq_def,
      layerDiff_step_eq hi_rel hj_rel (hK₁ n hn hi)]
    split_ifs <;> omega
  have hmono : ∀ {m n}, K₁ ≤ m → m ≤ n → e m ≤ e n := by
    intro m n hm hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : m ≤ m + k := Nat.le_add_right m k
      exact (ih hk).trans (hstep_le (m + k) (hm.trans hk))
  have hgrow : ∀ k : ℕ, ∃ N ≥ K₁, e K₁ + (k : ℤ) ≤ e N := by
    intro k
    induction k with
    | zero => exact ⟨K₁, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨N, hNK, hNk⟩ := ih
      have hnot_atTop := hj_not
      rw [mem_liminfFinset_iff_atTop] at hnot_atTop
      push Not at hnot_atTop
      obtain ⟨q, hqN, hqj⟩ := hnot_atTop N
      have hqK : K₁ ≤ q := hNK.trans hqN
      have hinc : e (q + 1) = e q + 1 := by
        dsimp only [e, Lseq]
        rw [shiftLayeringSeq_succ, ← violatingSeq_def,
          layerDiff_step_eq hi_rel hj_rel (hK₁ q hqK hi),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hqj h))]
      refine ⟨q + 1, hqK.trans (Nat.le_succ q), ?_⟩
      have hNq := hmono hNK hqN
      push_cast
      omega
  let k : ℕ := (2 - e K₁).toNat
  obtain ⟨N, hNK, hNk⟩ := hgrow k
  have hk : (2 : ℤ) ≤ e K₁ + (k : ℤ) := by dsimp only [k]; omega
  refine ⟨N, hNK, fun n hn ↦ ?_⟩
  have hNn := hmono hNK hn
  exact hk.trans (hNk.trans hNn)

/-- **Claim 5.6 (repaired with empty separator layer)** (`lemma7.tex:25-98`):
when $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$ and never enters `layerRateRegion`, there exists
`K : ℕ` and an integer layer index `l : ℕ → ℤ` such that for all `n ≥ K`:
1. $U^* \subseteq U_n$ and $\mathcal{S}(d) \setminus U^* \subseteq Z_n$,
2. $1 \le l(n)$ and $l(n) + 1 < |\mathbf{L}_{d,n}|$,
3. the separator layer $L_{l(n), n}$ is empty,
4. every relay in $\mathcal{S}(d) \setminus U^*$ lies in layer $\le l(n) - 1$, and
5. every relay in $U^*$ lies in layer $\ge l(n) + 1$. -/
theorem exists_separator_layer
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} {L₀ : Layering d}
    (hRhat : Rhat ∈ compositeRateRegion L₀.three_le P)
    (hnot : ∀ n : ℕ, Rhat ∉ layerRateRegion P (shiftLayeringSeq P Rhat L₀ n)) :
    ∃ (K : ℕ) (l : ℕ → ℤ), ∀ n ≥ K,
      liminfFinset (violatingSeq P Rhat L₀) ⊆ violatingSeq P Rhat L₀ n ∧
      relayNodes d \ liminfFinset (violatingSeq P Rhat L₀) ⊆ validSeq P Rhat L₀ n ∧
      1 ≤ l n ∧ l n + 1 < ((shiftLayeringSeq P Rhat L₀ n).numLayers : ℤ) ∧
      (shiftLayeringSeq P Rhat L₀ n).layerSet (l n) = ∅ ∧
      (∀ j ∈ relayNodes d \ liminfFinset (violatingSeq P Rhat L₀),
        ((shiftLayeringSeq P Rhat L₀ n).layerIndex j : ℤ) ≤ l n - 1) ∧
      (∀ i ∈ liminfFinset (violatingSeq P Rhat L₀),
        l n + 1 ≤ ((shiftLayeringSeq P Rhat L₀ n).layerIndex i : ℤ)) := by
  classical
  let Ustar := liminfFinset (violatingSeq P Rhat L₀)
  have hUstar_ne : Ustar.Nonempty := liminfFinset_violatingSeq_nonempty P hnot
  have hUstar_ssub : Ustar ⊂ relayNodes d := liminfFinset_violatingSeq_ssubset_relay P hRhat
  have hsdiff_ne : (relayNodes d \ Ustar).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦
    (Finset.ssubset_iff_subset_ne.mp hUstar_ssub).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hUstar_ssub).1 h)
  obtain ⟨K₁, hK₁⟩ := exists_threshold_subset_violatingSeq P Rhat L₀
  obtain ⟨K₂, hK₂⟩ := exists_threshold_sdiff_subset_validSeq P Rhat L₀
  have hpair : ∀ p ∈ Ustar ×ˢ (relayNodes d \ Ustar),
      ∃ N ≥ K₁, ∀ n ≥ N,
        (2 : ℤ) ≤ ((shiftLayeringSeq P Rhat L₀ n).layerIndex p.1 : ℤ) -
          ((shiftLayeringSeq P Rhat L₀ n).layerIndex p.2 : ℤ) := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact exists_pair_layerDiff_ge P Rhat L₀ hK₁ hp.1 hp.2
  let K₃ : ℕ :=
    (Ustar ×ˢ (relayNodes d \ Ustar)).attach.sup fun p ↦ Classical.choose (hpair p.1 p.2)
  let K : ℕ := max K₁ (max K₂ K₃)
  let l : ℕ → ℤ := fun n ↦
    (((relayNodes d \ Ustar).sup' hsdiff_ne
      (fun j ↦ (shiftLayeringSeq P Rhat L₀ n).layerIndex j) : ℕ) : ℤ) + 1
  refine ⟨K, l, fun n hn ↦ ?_⟩
  have hn1 : K₁ ≤ n := (le_max_left K₁ (max K₂ K₃)).trans hn
  have hn2 : K₂ ≤ n := ((le_max_left K₂ K₃).trans (le_max_right K₁ (max K₂ K₃))).trans hn
  have hn3 : K₃ ≤ n := ((le_max_right K₂ K₃).trans (le_max_right K₁ (max K₂ K₃))).trans hn
  have hj_le : ∀ j ∈ relayNodes d \ Ustar,
      ((shiftLayeringSeq P Rhat L₀ n).layerIndex j : ℤ) ≤ l n - 1 := by
    intro j hj
    have hsup := Finset.le_sup' (fun k ↦ (shiftLayeringSeq P Rhat L₀ n).layerIndex k) hj
    dsimp only [l]
    omega
  have hi_ge : ∀ i ∈ Ustar,
      l n + 1 ≤ ((shiftLayeringSeq P Rhat L₀ n).layerIndex i : ℤ) := by
    intro i hi
    obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hsdiff_ne
      (fun j ↦ (shiftLayeringSeq P Rhat L₀ n).layerIndex j)
    have hp : (i, j₀) ∈ Ustar ×ˢ (relayNodes d \ Ustar) := Finset.mem_product.mpr ⟨hi, hj₀_mem⟩
    have hspec := Classical.choose_spec (hpair (i, j₀) hp)
    have hle_K₃ : Classical.choose (hpair (i, j₀) hp) ≤ K₃ :=
      Finset.le_sup (f := fun p : ↥(Ustar ×ˢ (relayNodes d \ Ustar)) ↦
        Classical.choose (hpair p.1 p.2)) (Finset.mem_attach _ ⟨(i, j₀), hp⟩)
    have hdiff := hspec.2 n (hle_K₃.trans hn3)
    dsimp only [l]
    rw [hj₀_eq]
    dsimp only at hdiff
    omega
  have hl_ge1 : 1 ≤ l n := by
    dsimp only [l]
    omega
  have hl_lt : l n + 1 < ((shiftLayeringSeq P Rhat L₀ n).numLayers : ℤ) := by
    obtain ⟨i₀, hi₀⟩ := hUstar_ne
    have hi₀_lt := (shiftLayeringSeq P Rhat L₀ n).layerIndex_lt
      ((Finset.ssubset_iff_subset_ne.mp hUstar_ssub).1 hi₀)
    have hi₀_ge := hi_ge i₀ hi₀
    omega
  have hsep_empty : (shiftLayeringSeq P Rhat L₀ n).layerSet (l n) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [(shiftLayeringSeq P Rhat L₀ n).mem_layerSet_iff] at hx
    by_cases hxU : x ∈ Ustar
    · have := hi_ge x hxU; omega
    · have := hj_le x (Finset.mem_sdiff.mpr ⟨hx.1, hxU⟩); omega
  exact ⟨hK₁ n hn1, hK₂ n hn2, hl_ge1, hl_lt, hsep_empty, hj_le, hi_ge⟩

/-- **Lemma 5** (`lemma7.tex:1-4`, `99-178`, `\label{grandefinale}`): starting from any initial
layering `L₀`, if $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$, then $\hat{\mathbf{R}} \in
\hat{\mathcal{R}}(\mathbf{L}_{d,n^*})$ for some `n* : ℕ`. -/
theorem exists_shiftLayeringSeq_mem_layerRateRegion
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} (L₀ : Layering d)
    (hRhat : Rhat ∈ compositeRateRegion L₀.three_le P) :
    ∃ n : ℕ, Rhat ∈ layerRateRegion P (shiftLayeringSeq P Rhat L₀ n) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨K, l, hsep⟩ := exists_separator_layer P hRhat hnot
  obtain ⟨hUstar_sub, hsdiff_valid, hl_ge1, hl_lt, hsep_empty, hj_le, hi_ge⟩ := hsep K le_rfl
  let Ustar := liminfFinset (violatingSeq P Rhat L₀)
  let L := shiftLayeringSeq P Rhat L₀ K
  let Un := violatingSeq P Rhat L₀ K
  let k₀ := l K
  have hk₀_ge1 : 1 ≤ k₀ := hl_ge1
  have hk₀_lt : k₀ + 1 < (L.numLayers : ℤ) := hl_lt
  have hj_le' : ∀ j ∈ relayNodes d \ Ustar, (L.layerIndex j : ℤ) ≤ k₀ - 1 := hj_le
  have hi_ge' : ∀ i ∈ Ustar, k₀ + 1 ≤ (L.layerIndex i : ℤ) := hi_ge
  have hUstar_ne : Ustar.Nonempty := liminfFinset_violatingSeq_nonempty P hnot
  have hUstar_rel : Ustar ⊆ relayNodes d := liminfFinset_violatingSeq_subset_relay P Rhat L₀
  have hUn_eq : Un = maxViolatingSet P L Rhat := violatingSeq_def P Rhat L₀ K
  have hUn_viol := isViolatingSet_iff.mp
    ((isMaximalViolatingSet_iff.mp (isMaximalViolatingSet_maxViolatingSet P L Rhat (hnot K))).1)
  rw [← hUn_eq] at hUn_viol
  have hdiff_le : rateSum Rhat (Un \ Ustar) ≤ layerRateBound P L (Un \ Ustar) := by
    by_cases hne : (Un \ Ustar).Nonempty
    · have hsub_valid : Un \ Ustar ⊆ validSeq P Rhat L₀ K :=
        (Finset.sdiff_subset_sdiff hUn_viol.1 Finset.Subset.rfl).trans hsdiff_valid
      exact ((isValidSubset_iff.mp (isValidSubset_validSeq P Rhat L₀ K)).2
        (Un \ Ustar) hsub_valid hne).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, rateSum_empty, layerRateBound_empty]
  have hA_Ustar_zero : ∀ k ≤ k₀, L.activeSet Ustar k = ∅ := fun k hk ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [L.mem_activeSet_iff] at hi
    have := hi_ge' i hi.1
    omega
  have hA_sdiff_zero : ∀ k ≥ k₀, L.activeSet (Un \ Ustar) k = ∅ := fun k hk ↦ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [L.mem_activeSet_iff] at hi
    have hi_sdiff : i ∈ relayNodes d \ Ustar :=
      Finset.mem_sdiff.mpr ⟨hi.2.1, (Finset.mem_sdiff.mp hi.1).2⟩
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have hi_sep : i ∈ L.layerSet k₀ := L.mem_layerSet_iff.mpr ⟨hi.2.1, hi.2.2⟩
      rw [hsep_empty] at hi_sep
      exact Finset.notMem_empty i hi_sep
    · have := hj_le' i hi_sdiff
      omega
  have hUn_eq_union : Un = (Un \ Ustar) ∪ Ustar := (Finset.sdiff_union_of_subset hUstar_sub).symm
  have hUn_disj : Disjoint (Un \ Ustar) Ustar := Finset.sdiff_disjoint
  have hsum_low : ∑ q ∈ Finset.Icc (0 : ℤ) k₀,
        layerCondEntropy L.three_le P (L.activeSet Un) (L.condSet Un) q =
      ∑ q ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (Un \ Ustar)) (L.condSet (Un \ Ustar)) q := by
    have hlow_eq : ∑ q ∈ Finset.Icc (0 : ℤ) k₀,
          layerCondEntropy L.three_le P (L.activeSet Un) (L.condSet Un) q =
        ∑ q ∈ Finset.Icc (0 : ℤ) k₀,
          layerCondEntropy L.three_le P (L.activeSet (Un \ Ustar)) (L.condSet (Un \ Ustar)) q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : q ≤ k₀ := (Finset.mem_Icc.mp hq).2
      have hA : ∀ k ≤ k₀, L.activeSet Un k = L.activeSet (Un \ Ustar) k := fun k hk ↦ by
        conv_lhs => rw [hUn_eq_union, L.activeSet_union, hA_Ustar_zero k hk, Finset.union_empty]
      have hCt : ∀ k ≤ k₀, L.condSet Un k = L.condSet (Un \ Ustar) k := fun k hk ↦ by
        rw [L.condSet_def, L.condSet_def, hA k hk]
      exact layerCondEntropy_congr L.three_le P
        (hA q hq_le) (hA (q - 1) (by omega)) (hCt q hq_le) (hCt (q - 1) (by omega))
    have hsplit : Finset.Icc (0 : ℤ) (L.numLayers : ℤ) =
        Finset.Icc (0 : ℤ) k₀ ∪ Finset.Icc (k₀ + 1) (L.numLayers : ℤ) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc (0 : ℤ) k₀) (Finset.Icc (k₀ + 1) (L.numLayers : ℤ)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hhigh_zero : ∑ q ∈ Finset.Icc (k₀ + 1) (L.numLayers : ℤ),
          layerCondEntropy L.three_le P (L.activeSet (Un \ Ustar)) (L.condSet (Un \ Ustar)) q =
        0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hq_ge : k₀ + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      exact layerCondEntropy_eq_zero_of_empty L.three_le P _ _ q
        (hA_sdiff_zero q (by omega)) (hA_sdiff_zero (q - 1) (by omega))
    rw [hsplit, Finset.sum_union hdisj_Icc, hhigh_zero, add_zero, hlow_eq]
  have hlayer_sub_Ustar : ∀ k : ℤ, k₀ ≤ k → L.layerSet k ⊆ Ustar := fun k hk i hi ↦ by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · rw [hsep_empty] at hi; exact False.elim (Finset.notMem_empty i hi)
    · rw [L.mem_layerSet_iff] at hi
      by_contra hiU
      have := hj_le' i (Finset.mem_sdiff.mpr ⟨hi.1, hiU⟩)
      omega
  have hpref_k₀ : L.prefixLayers k₀ = relayNodes d \ Ustar := by
    ext i
    simp only [L.mem_prefixLayers_iff, Finset.mem_sdiff]
    refine ⟨fun ⟨hrel, hle⟩ ↦ ⟨hrel, fun hiU ↦ ?_⟩, fun ⟨hrel, hiU⟩ ↦ ?_⟩
    · have := hi_ge' i hiU; omega
    · have := hj_le' i (Finset.mem_sdiff.mpr ⟨hrel, hiU⟩); exact ⟨hrel, by omega⟩
  have hpref_k₀_m1 : L.prefixLayers (k₀ - 1) = relayNodes d \ Ustar := by
    ext i
    simp only [L.mem_prefixLayers_iff, Finset.mem_sdiff]
    refine ⟨fun ⟨hrel, hle⟩ ↦ ⟨hrel, fun hiU ↦ ?_⟩, fun ⟨hrel, hiU⟩ ↦ ?_⟩
    · have := hi_ge' i hiU; omega
    · exact ⟨hrel, hj_le' i (Finset.mem_sdiff.mpr ⟨hrel, hiU⟩)⟩
  have hsum_high : ∑ q ∈ Finset.Icc (k₀ + 1) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet Un) (L.condSet Un) q =
      condEntropyRVBits P (xySubRV Ustar)
        (fun ω ↦ (xySubRV (relayNodes d \ Ustar) ω, yDestRV L₀.three_le ω)) := by
    have hhigh_eq : ∑ q ∈ Finset.Icc (k₀ + 1) (L.numLayers : ℤ),
          layerCondEntropy L.three_le P (L.activeSet Un) (L.condSet Un) q =
        ∑ q ∈ Finset.Icc (k₀ + 1) (L.numLayers : ℤ),
          layerCondEntropy L.three_le P
            (fun k ↦ L.prefixLayers k \ L.prefixLayers (k - 1))
            (fun k ↦ L.prefixLayers (k - 1)) q := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_ge : k₀ + 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hA : ∀ k : ℤ, k₀ ≤ k → L.activeSet Un k = L.prefixLayers k \ L.prefixLayers (k - 1) :=
        fun k hk ↦ by
        rw [← L.layerSet_eq_prefixLayers_sdiff, L.activeSet_def]
        exact Finset.inter_eq_right.mpr ((hlayer_sub_Ustar k hk).trans hUstar_sub)
      have hCt : ∀ k : ℤ, k₀ ≤ k → L.condSet Un k = L.prefixLayers (k - 1) := fun k hk ↦ by
        rw [L.condSet_def, hA k hk]
        ext i; simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨h1, hnot⟩ ↦ by by_contra h2; exact hnot ⟨h1, h2⟩,
          fun h1 ↦ ⟨L.prefixLayers_mono (by omega) h1, fun h2 ↦ h2.2 h1⟩⟩
      exact layerCondEntropy_congr L.three_le P
        (hA q (by omega)) (hA (q - 1) (by omega)) (hCt q (by omega)) (hCt (q - 1) (by omega))
    let m : ℕ := (L.numLayers : ℤ).toNat - k₀.toNat
    have hm_eq : k₀ + (m : ℤ) = (L.numLayers : ℤ) := by
      dsimp only [m]
      omega
    have hC_mono : ∀ k : ℤ, k₀ - 1 ≤ k → k < k₀ + (m : ℤ) →
        L.prefixLayers k ⊆ L.prefixLayers (k + 1) :=
      fun k _ _ ↦ L.prefixLayers_mono (by omega)
    rw [hhigh_eq, ← hm_eq, sum_layerCondEntropy_telescope L.three_le P k₀ m L.prefixLayers hC_mono]
    have hX_eq : L.prefixLayers (k₀ + (m : ℤ)) \ L.prefixLayers k₀ = Ustar := by
      rw [hm_eq, L.prefixLayers_of_ge_numLayers_sub_one (by omega), hpref_k₀,
        Finset.sdiff_sdiff_eq_self hUstar_rel]
    have hY_eq : L.prefixLayers (k₀ + (m : ℤ) - 1) \ L.prefixLayers (k₀ - 1) = Ustar := by
      rw [hm_eq, L.prefixLayers_of_ge_numLayers_sub_one le_rfl, hpref_k₀_m1,
        Finset.sdiff_sdiff_eq_self hUstar_rel]
    let eL := (piFinsetCongr (α := X) hX_eq).prodCongr (yhatSubCongr (Yhat := Yhat) hY_eq)
    let eR := (piFinsetCongr (α := X) hpref_k₀).prodCongr
      ((yhatSubCongr (Yhat := Yhat) hpref_k₀_m1).prodCongr
        (Equiv.refl (Y (destNode d L₀.three_le))))
    have h1 := condEntropyRVBits_equiv_left P eL
      (fun ω ↦ (xSubRV (L.prefixLayers (k₀ + (m : ℤ)) \ L.prefixLayers k₀) ω,
        yhatSubRV (L.prefixLayers (k₀ + (m : ℤ) - 1) \ L.prefixLayers (k₀ - 1)) ω))
      (fun ω ↦ (xSubRV Ustar ω, yhatSubRV Ustar ω))
      (fun ω ↦ Prod.ext (by ext i; simp [eL]) (by ext i; simp [eL]))
      (fun ω ↦ (xSubRV (L.prefixLayers k₀) ω, yhatSubRV (L.prefixLayers (k₀ - 1)) ω,
        yDestRV L.three_le ω))
    have h2 := condEntropyRVBits_equiv_right P eR
      (fun ω ↦ (xSubRV Ustar ω, yhatSubRV Ustar ω))
      (fun ω ↦ (xSubRV (L.prefixLayers k₀) ω, yhatSubRV (L.prefixLayers (k₀ - 1)) ω,
        yDestRV L.three_le ω))
      (fun ω ↦ (xSubRV (relayNodes d \ Ustar) ω, yhatSubRV (relayNodes d \ Ustar) ω,
        yDestRV L₀.three_le ω))
      (fun ω ↦ Prod.ext (by ext i; simp [eR]) (Prod.ext (by ext i; simp [eR]) rfl))
    have hxyL : (fun ω ↦ (xSubRV Ustar ω, yhatSubRV Ustar ω)) =
        xySubRV (X := X) (Y := Y) (Yhat := Yhat) Ustar := by
      funext ω; exact (xySubRV_apply Ustar ω).symm
    let eR' : ((∀ i : ↥(relayNodes d \ Ustar), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ Ustar}, Yhat i.1.1) ×
          Y (destNode d L₀.three_le)) ≃
        ((∀ i : ↥(relayNodes d \ Ustar), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ Ustar}, Yhat i.1.1)) ×
          Y (destNode d L₀.three_le) :=
      (Equiv.prodAssoc _ _ _).symm
    have h3 := condEntropyRVBits_equiv_right P eR'
      (xySubRV Ustar)
      (fun ω ↦ (xSubRV (relayNodes d \ Ustar) ω, yhatSubRV (relayNodes d \ Ustar) ω,
        yDestRV L₀.three_le ω))
      (fun ω ↦ (xySubRV (relayNodes d \ Ustar) ω, yDestRV L₀.three_le ω))
      (fun ω ↦ Prod.ext (xySubRV_apply (relayNodes d \ Ustar) ω).symm rfl)
    have h12 := h1.trans h2
    rw [hxyL] at h12
    exact h12.trans h3
  have hsplit_all : Finset.Icc (0 : ℤ) (L.numLayers : ℤ) =
      Finset.Icc (0 : ℤ) k₀ ∪ Finset.Icc (k₀ + 1) (L.numLayers : ℤ) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_all : Disjoint (Finset.Icc (0 : ℤ) k₀) (Finset.Icc (k₀ + 1) (L.numLayers : ℤ)) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_Un : ∑ q ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet Un) (L.condSet Un) q =
      (∑ q ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (Un \ Ustar)) (L.condSet (Un \ Ustar)) q) +
      condEntropyRVBits P (xySubRV Ustar)
        (fun ω ↦ (xySubRV (relayNodes d \ Ustar) ω, yDestRV L₀.three_le ω)) := by
    conv_lhs => rw [hsplit_all, Finset.sum_union hdisj_all, hsum_low, hsum_high]
  have hsum_node : sumNodeJointEntropyBits P Un =
      sumNodeJointEntropyBits P (Un \ Ustar) + sumNodeJointEntropyBits P Ustar := by
    conv_lhs => rw [hUn_eq_union]
    exact sumNodeJointEntropyBits_union_of_disjoint P hUn_disj
  have hbound_Un : layerRateBound P L Un =
      layerRateBound P L (Un \ Ustar) + compositeRateBound L₀.three_le P Ustar := by
    rw [layerRateBound_def, layerRateBound_def, compositeRateBound_def, hsum_node, hsum_Un]
    ring
  have hrate_Un : rateSum Rhat Un = rateSum Rhat (Un \ Ustar) + rateSum Rhat Ustar := by
    conv_lhs => rw [hUn_eq_union]
    exact rateSum_union_of_disjoint Rhat hUn_disj
  have hcomp_lt := (mem_compositeRateRegion_iff.mp hRhat) Ustar hUstar_rel hUstar_ne
  linarith [hUn_viol.2.2, hdiff_le]

/-- **Theorem 1** (`mainresult.tex:11-14`, `\label{theoremone}`):
if $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$, then $\hat{\mathbf{R}} \in
\hat{\mathcal{R}}(\mathbf{L}_d)$ for some layering $\mathbf{L}_d$ of `relayNodes d`. -/
theorem exists_layering_mem_layerRateRegion {hd : 3 ≤ d}
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {Rhat : relayNodes d → ℝ} (hRhat : Rhat ∈ compositeRateRegion hd P) :
    ∃ L : Layering d, Rhat ∈ layerRateRegion P L := by
  obtain ⟨n, hn⟩ := exists_shiftLayeringSeq_mem_layerRateRegion P (singleLayering d hd) hRhat
  exact ⟨shiftLayeringSeq P Rhat (singleLayering d hd) n, hn⟩

end ConvergenceClaims

end Papers.arxiv_2209_10017
