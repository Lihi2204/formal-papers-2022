module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena V. Konstantinova, Artem Kravchuk,
   "Spectrum of the Transposition graph", arXiv:2204.03153, https://arxiv.org/abs/2204.03153,
   DOI: https://doi.org/10.1016/j.laa.2022.08.033. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.NormalCayleyExt
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian

/-!
# Transposition Graph Definitions, Zieschang Spectrum, and Partition Eigenvalues

This module formalizes the core definitions and spectral preliminaries of Konstantinova and
Kravchuk, *"Spectrum of the Transposition graph"* (`arXiv:2204.03153v1`), under standard Lean
axioms:

1. **The Transposition graph $T_n$ (`transpositionSet`, `transpositionGraph`)**: defined as the
   undirected Cayley graph `SimpleGraph.mulCayley` of `Equiv.Perm (Fin n)` with connection set
   consisting of all transpositions `{σ | σ.IsSwap}`, together with normality, $\binom{n}{2}$
   regularity, connectedness, bipartiteness (`2`-colorability), and spectral symmetry around zero.
2. **Zieschang's Normal Cayley Graph Spectrum Theorem (Theorem 3, ,
   , )**: character-ratio eigenvalues and squared-degree
   multiplicities for normal Cayley graphs of finite groups.
3. **Partition correspondence, transposition character ratios, and eigenvalues**: the
closed-form transposition character ratio
   on complex Specht modules `TauCeti.spechtModuleℂ`, the partition eigenvalue
   $\lambda_{\mathbf{i}} = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2}$, and the complete spectral
   decomposition and integrality of $T_n$.

## Main declarations

- **Transposition graph**: `transpositionSet`, `transpositionGraph`,
  `isNormalCayleySet_transpositionSet`, `card_toFinset_transpositionSet`,
  `isRegularOfDegree_transpositionGraph`, `connected_transpositionGraph`,
  `colorable_two_transpositionGraph`, `isBipartite_transpositionGraph`,
  `eigenvalueMultiplicity_transpositionGraph_neg`,
  `neg_mem_spectrumMultiset_transpositionGraph_iff`.
- **Zieschang's theorem & partition eigenvalues**: `zieschang_normal_cayley_spectrum`,
  `partitionEigenvalueInt`, `partitionEigenvalue`, `character_spechtModuleℂ_swap_div_one`,
  `partitionEigenvalue_eq_sum_range`, `partitionEigenvalue_eq_sum_fin_card_parts`,
  `normalCayleyCharEigenvalue_spechtModuleℂ`, `spectrumMultiset_transpositionGraph`,
  `mem_spectrumMultiset_transpositionGraph_iff`, `eigenvalueMultiplicity_transpositionGraph`,
  `eigenvalueMultiplicity_transpositionGraph_of_unique`,
  `le_eigenvalueMultiplicity_transpositionGraph`, `isIntegral_transpositionGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03153v1`):
-  (`main.tex:90`): `transpositionSet`, `transpositionGraph`,
  `isRegularOfDegree_transpositionGraph`, `connected_transpositionGraph`,
  `isBipartite_transpositionGraph`, `neg_mem_spectrumMultiset_transpositionGraph_iff`,
  `isIntegral_transpositionGraph`.
- Theorem 3, ,  (`main.tex:108-118`):
  `zieschang_normal_cayley_spectrum`.
-  (`main.tex:123-125`): `character_spechtModuleℂ_swap_div_one`,
  `character_spechtModuleℂ_swap_div_one_fin`.
-  (`main.tex:128-130`): `partitionEigenvalue`,
  `partitionEigenvalue_eq_sum_range`, `partitionEigenvalue_eq_sum_fin_card_parts`,
  `normalCayleyCharEigenvalue_spechtModuleℂ`, `mem_spectrumMultiset_transpositionGraph_iff`,
  `eigenvalueMultiplicity_transpositionGraph`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 1 in `HookSpectrum.lean`).
-/

public section

namespace Papers.arxiv_2204_03153

open CategoryTheory Module SimpleGraph

/-! ### 1. The Transposition Graph $T_n$ and Its Basic Structural Properties -/

/-- The connection set of all transpositions (`Equiv.Perm.IsSwap`) in the symmetric group
`Equiv.Perm (Fin n)`. -/
def transpositionSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ : Equiv.Perm (Fin n) | σ.IsSwap}

/-- Definitional expansion of `transpositionSet`. -/
theorem transpositionSet_def (n : ℕ) :
    transpositionSet n = {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by rfl

/-- Membership in `transpositionSet n` is `Equiv.Perm.IsSwap`. -/
@[simp, grind =]
theorem mem_transpositionSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ transpositionSet n ↔ σ.IsSwap := by rfl

/-- Decidability of membership in `transpositionSet n`. -/
instance instDecidablePredMemTranspositionSet (n : ℕ) :
    DecidablePred (· ∈ transpositionSet n) :=
  fun σ ↦ decidable_of_iff (∃ x y : Fin n, x ≠ y ∧ σ = Equiv.swap x y)
    (mem_transpositionSet_iff (n := n) (σ := σ)).symm

/-- The set of all transpositions in `Equiv.Perm (Fin n)` is a normal Cayley connection set:
it excludes the identity, is closed under inversion, and is closed under conjugation. -/
theorem isNormalCayleySet_transpositionSet (n : ℕ) :
    IsNormalCayleySet (transpositionSet n) := by
  rw [isNormalCayleySet_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, hxy, h1⟩
    exact hxy.symm (by simpa [Equiv.swap_apply_left] using Equiv.congr_fun h1.symm x)
  · ext σ
    simp only [Set.mem_inv, mem_transpositionSet_iff]
    refine ⟨fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩, fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩⟩
    · rw [← inv_inv σ, h, Equiv.swap_inv]
    · rw [h, Equiv.swap_inv]
  · rintro g σ ⟨x, y, hxy, rfl⟩
    refine ⟨g x, g y, g.injective.ne hxy, ?_⟩
    ext z
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : g⁻¹ z = x
    · have hz : z = g x := by rw [← h1]; simp
      rw [h1, Equiv.swap_apply_left, hz, Equiv.swap_apply_left]
    · by_cases h2 : g⁻¹ z = y
      · have hz : z = g y := by rw [← h2]; simp
        rw [h2, Equiv.swap_apply_right, hz, Equiv.swap_apply_right]
      · have hz1 : z ≠ g x := fun h ↦ h1 (by rw [h]; simp)
        have hz2 : z ≠ g y := fun h ↦ h2 (by rw [h]; simp)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        simp

private lemma swap_injOn_transpositionPairs (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n ↦ Equiv.swap p.1 p.2)
      (Equiv.Perm.transpositionPairs n : Set (Fin n × Fin n)) := by
  intro p hp q hq heq
  have heq' : Equiv.swap p.1 p.2 = Equiv.swap q.1 q.2 := heq
  have hp' : p.1 < p.2 := Equiv.Perm.mem_transpositionPairs_iff.mp hp
  have hq' : q.1 < q.2 := Equiv.Perm.mem_transpositionPairs_iff.mp hq
  have hmove_p1 : Equiv.swap q.1 q.2 p.1 = p.2 := by
    rw [← heq', Equiv.swap_apply_left]
  have hp1_mem : p.1 = q.1 ∨ p.1 = q.2 := by
    by_contra hnot
    push Not at hnot
    have hfix := Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2
    rw [hmove_p1] at hfix
    exact hp'.ne' hfix
  rcases hp1_mem with hp1 | hp1
  · have hp2 : p.2 = q.2 := by
      rw [← hmove_p1, hp1, Equiv.swap_apply_left]
    exact Prod.ext hp1 hp2
  · have hp2 : p.2 = q.1 := by
      rw [← hmove_p1, hp1, Equiv.swap_apply_right]
    omega

/-- The finite set of transpositions in `Equiv.Perm (Fin n)` is the injective image of
`Equiv.Perm.transpositionPairs n` under `p ↦ Equiv.swap p.1 p.2`. -/
theorem toFinset_transpositionSet_eq_image (n : ℕ) :
    (transpositionSet n).toFinset =
      (Equiv.Perm.transpositionPairs n).image (fun p ↦ Equiv.swap p.1 p.2) := by
  ext σ
  simp only [Set.mem_toFinset, mem_transpositionSet_iff, Finset.mem_image,
    Equiv.Perm.mem_transpositionPairs_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), hlt, rfl⟩
    · exact ⟨(y, x), hgt, Equiv.swap_comm y x⟩
  · rintro ⟨⟨x, y⟩, hlt, rfl⟩
    exact ⟨x, y, hlt.ne, rfl⟩

/-- There are exactly $\binom{n}{2}$ transpositions in `Equiv.Perm (Fin n)`. -/
theorem card_toFinset_transpositionSet (n : ℕ) :
    (transpositionSet n).toFinset.card = n.choose 2 := by
  rw [toFinset_transpositionSet_eq_image,
    Finset.card_image_of_injOn (swap_injOn_transpositionPairs n),
    Equiv.Perm.card_transpositionPairs]

/-- The **Transposition graph** $T_n$, defined as the undirected Cayley graph of the symmetric
group `Equiv.Perm (Fin n)` generated by all transpositions. -/
@[expose] def transpositionGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.mulCayley (transpositionSet n)

/-- Definitional expansion of `transpositionGraph`. -/
theorem transpositionGraph_def (n : ℕ) :
    transpositionGraph n = SimpleGraph.mulCayley (transpositionSet n) := rfl

/-- Decidability of adjacency in `transpositionGraph n`. -/
instance instDecidableRelTranspositionGraphAdj (n : ℕ) :
    DecidableRel (transpositionGraph n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.mulCayley (transpositionSet n)).Adj)

/-- Two permutations `u, v : Equiv.Perm (Fin n)` are adjacent in `transpositionGraph n` if and only
if `u⁻¹ * v` is a transposition. -/
@[simp, grind =]
theorem transpositionGraph_adj_iff (n : ℕ) (u v : Equiv.Perm (Fin n)) :
    (transpositionGraph n).Adj u v ↔ (u⁻¹ * v).IsSwap := by
  rw [transpositionGraph_def, (isNormalCayleySet_transpositionSet n).adj_iff,
    mem_transpositionSet_iff]

/-- Every vertex of `transpositionGraph n` has degree `n.choose 2`. -/
@[simp]
theorem degree_transpositionGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (transpositionGraph n).degree σ = n.choose 2 := by
  change (mulCayley (transpositionSet n)).degree σ = n.choose 2
  rw [(isNormalCayleySet_transpositionSet n).degree_mulCayley, card_toFinset_transpositionSet]

/-- The Transposition graph $T_n$ is $\binom{n}{2}$-regular. -/
theorem isRegularOfDegree_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsRegularOfDegree (n.choose 2) :=
  fun σ ↦ degree_transpositionGraph n σ

/-- The spectrum multiset of `transpositionGraph n` has size $n!$ (counting multiplicities), equal
to the order of $T_n$. -/
theorem card_spectrumMultiset_transpositionGraph (n : ℕ) :
    (transpositionGraph n).spectrumMultiset.card = n.factorial := by
  rw [card_spectrumMultiset, Fintype.card_perm, Fintype.card_fin]

/-- The Transposition graph $T_n$ is connected. -/
theorem connected_transpositionGraph (n : ℕ) :
    (transpositionGraph n).Connected := by
  rw [transpositionGraph_def, connected_mulCayley_iff_closure_eq_top, transpositionSet_def]
  exact Equiv.Perm.closure_isSwap

/-- The Transposition graph $T_n$ is `2`-colorable via `Equiv.Perm.sign`. -/
theorem colorable_two_transpositionGraph (n : ℕ) :
    (transpositionGraph n).Colorable 2 := by
  rw [transpositionGraph_def]
  exact colorable_two_mulCayley_of_forall_mem_eq_neg_one Equiv.Perm.sign
    fun _ hs ↦ hs.sign_eq

/-- The Transposition graph $T_n$ is bipartite. -/
theorem isBipartite_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsBipartite :=
  colorable_two_transpositionGraph n

/-- Because $T_n$ is bipartite, its eigenvalue multiplicities are symmetric with respect to zero.
-/
theorem eigenvalueMultiplicity_transpositionGraph_neg (n : ℕ) (θ : ℝ) :
    (transpositionGraph n).eigenvalueMultiplicity (-θ) =
      (transpositionGraph n).eigenvalueMultiplicity θ :=
  (colorable_two_transpositionGraph n).eigenvalueMultiplicity_neg θ

/-- Because $T_n$ is bipartite, `-θ` lies in `Spec(T_n)` if and only if `θ` lies in `Spec(T_n)`. -/
theorem neg_mem_spectrumMultiset_transpositionGraph_iff (n : ℕ) (θ : ℝ) :
    -θ ∈ (transpositionGraph n).spectrumMultiset ↔
      θ ∈ (transpositionGraph n).spectrumMultiset :=
  (colorable_two_transpositionGraph n).neg_mem_spectrumMultiset_iff θ

/-! ### 2. Zieschang's Spectrum Theorem and Partition Eigenvalues -/

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem**: for any finite group `G` and normal
Cayley connection set `S`, the real adjacency eigenvalues of `SimpleGraph.mulCayley S` are given
over the `Nat.card (ConjClasses G)` irreducible complex characters `χ_i` of `G` by the character
ratios $\lambda_i = \sum_{g \in S} \frac{\chi_i(g)}{\chi_i(1_G)}$ (which have zero imaginary part),
and the multiplicity of every $\theta \in \mathbb{R}$ satisfies
$\mathrm{mul}(\theta) = \sum_{j : \lambda_j = \theta} \chi_j(1_G)^2$. -/
theorem zieschang_normal_cayley_spectrum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidablePred (· ∈ S)] [DecidableRel (mulCayley S).Adj]
    (hS : IsNormalCayleySet S) :
    (∀ i : Fin (Nat.card (ConjClasses G)),
      normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i) =
        ∑ g ∈ S.toFinset,
          TauCeti.irreducibleCharacter ℂ (G := G) i g /
            TauCeti.irreducibleCharacter ℂ (G := G) i 1) ∧
    (∀ i : Fin (Nat.card (ConjClasses G)),
      (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).im = 0) ∧
    (∀ θ : ℝ,
      θ ∈ (mulCayley S).spectrumMultiset ↔
        ∃ i : Fin (Nat.card (ConjClasses G)),
          (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).re = θ) ∧
    (∀ θ : ℝ,
      ((mulCayley S).eigenvalueMultiplicity θ : ℂ) =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (Nat.card (ConjClasses G)) ↦
              (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) j)).re = θ),
          (TauCeti.irreducibleCharacter ℂ (G := G) j 1) ^ 2) :=
  ⟨fun _ ↦ normalCayleyCharEigenvalue_def S _,
    hS.im_normalCayleyCharEigenvalue_irreducibleCharacter,
    hS.mem_spectrumMultiset_iff_exists_irreducibleCharacter,
    hS.coe_eigenvalueMultiplicity_eq_sum_irreducibleCharacter_one_sq⟩

/-- Integer-valued eigenvalue $\lambda_{\mathbf{i}} \in \mathbb{Z}$ of $T_n$ attached to a
partition $\mathbf{i} \vdash n$, equal to the content sum of its Young diagram. -/
def partitionEigenvalueInt {n : ℕ} (μ : n.Partition) : ℤ :=
  (YoungDiagram.ofPartition μ).contentSum

/-- Definitional expansion of `partitionEigenvalueInt`. -/
theorem partitionEigenvalueInt_def {n : ℕ} (μ : n.Partition) :
    partitionEigenvalueInt μ = (YoungDiagram.ofPartition μ).contentSum := by rfl

/-- Real-valued eigenvalue $\lambda_{\mathbf{i}} \in \mathbb{R}$ of $T_n$ attached to a partition
$\mathbf{i} \vdash n$. -/
def partitionEigenvalue {n : ℕ} (μ : n.Partition) : ℝ :=
  (partitionEigenvalueInt μ : ℝ)

/-- Definitional expansion of `partitionEigenvalue`. -/
theorem partitionEigenvalue_def {n : ℕ} (μ : n.Partition) :
    partitionEigenvalue μ = (partitionEigenvalueInt μ : ℝ) := by rfl

/-- Casting `partitionEigenvalueInt μ` to `ℝ` yields `partitionEigenvalue μ`. -/
@[simp, grind =]
theorem coe_partitionEigenvalueInt {n : ℕ} (μ : n.Partition) :
    (partitionEigenvalueInt μ : ℝ) = partitionEigenvalue μ := by rfl

/-- `partitionEigenvalue μ` is the real cast of `(YoungDiagram.ofPartition μ).contentSum`. -/
theorem partitionEigenvalue_eq_coe_contentSum {n : ℕ} (μ : n.Partition) :
    partitionEigenvalue μ = ((YoungDiagram.ofPartition μ).contentSum : ℝ) := by rfl

/-- Twice `partitionEigenvalueInt μ` equals $\sum_{i=0}^{k-1} n_{i+1}(n_{i+1} - 1 - 2i)$ for any
row bound `μ.parts.card ≤ k`. -/
theorem two_mul_partitionEigenvalueInt_eq_sum_range {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk : μ.parts.card ≤ k) :
    2 * partitionEigenvalueInt μ =
      ∑ i ∈ Finset.range k,
        ((YoungDiagram.ofPartition μ).rowLen i : ℤ) *
          (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [partitionEigenvalueInt_def]
  refine YoungDiagram.two_mul_contentSum_eq_sum_range ?_
  rwa [YoungDiagram.colLen_zero_ofPartition]

/-- **Row-sum formula for `partitionEigenvalue`**: for any partition $\mu \vdash n$ and any `k`
with `μ.parts.card ≤ k`,
$\lambda_\mu = \sum_{j=0}^{k-1} \frac{n_{j+1}(n_{j+1} - 2(j+1) + 1)}{2}$. -/
theorem partitionEigenvalue_eq_sum_range {n : ℕ} (μ : n.Partition) {k : ℕ}
    (hk : μ.parts.card ≤ k) :
    partitionEigenvalue μ =
      ∑ j ∈ Finset.range k,
        ((YoungDiagram.ofPartition μ).rowLen j : ℝ) *
          (((YoungDiagram.ofPartition μ).rowLen j : ℝ) - 2 * ((j : ℝ) + 1) + 1) / 2 := by
  have h2 := congrArg (Int.cast (R := ℝ)) (two_mul_partitionEigenvalueInt_eq_sum_range μ hk)
  push_cast at h2
  rw [coe_partitionEigenvalueInt] at h2
  have hsum :
      (∑ x ∈ Finset.range k,
        ((YoungDiagram.ofPartition μ).rowLen x : ℝ) *
          (((YoungDiagram.ofPartition μ).rowLen x : ℝ) - 1 - 2 * (x : ℝ))) / 2 =
      ∑ j ∈ Finset.range k,
        ((YoungDiagram.ofPartition μ).rowLen j : ℝ) *
          (((YoungDiagram.ofPartition μ).rowLen j : ℝ) - 2 * ((j : ℝ) + 1) + 1) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hsum]
  linarith

/-- **Sorted-parts formula for `partitionEigenvalue`**: writing $(n_1, \dots, n_k)$ for
`μ.parts.sort (· ≥ ·)` (`k = μ.parts.card`),
$\lambda_\mu = \sum_{j=0}^{k-1} \frac{n_{j+1}(n_{j+1} - 2(j+1) + 1)}{2}$. -/
theorem partitionEigenvalue_eq_sum_fin_card_parts {n : ℕ} (μ : n.Partition) :
    partitionEigenvalue μ =
      ∑ j : Fin μ.parts.card,
        (((μ.parts.sort (· ≥ ·)).getD (j : ℕ) 0 : ℝ) *
          (((μ.parts.sort (· ≥ ·)).getD (j : ℕ) 0 : ℝ) - 2 * ((j : ℝ) + 1) + 1)) / 2 := by
  rw [partitionEigenvalue_eq_sum_range μ le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [YoungDiagram.rowLen_ofPartition]

private lemma choose_two_mul_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) := by ring
    rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  · have hm : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [hm, Nat.mul_div_cancel_left _ (by omega)]

/-- **Kalpakis–Yesha / Frobenius transposition character ratio**: for any partition $\mu \vdash n$,
any transposition $\tau \in \mathrm{Sym}_n$, and any `k` with `μ.parts.card ≤ k`,
$\frac{\chi_\mu(\tau)}{\chi_\mu(1)} = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{n(n-1)}$. -/
theorem character_spechtModuleℂ_swap_div_one {n : ℕ} (μ : n.Partition)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) {k : ℕ} (hk : μ.parts.card ≤ k) :
    (TauCeti.spechtModuleℂ μ).character τ / (TauCeti.spechtModuleℂ μ).character 1 =
      ∑ j ∈ Finset.range k,
        (((YoungDiagram.ofPartition μ).rowLen j : ℂ) *
          (((YoungDiagram.ofPartition μ).rowLen j : ℂ) - 2 * ((j : ℂ) + 1) + 1)) /
          ((n : ℂ) * ((n : ℂ) - 1)) := by
  obtain ⟨u, v, huv, rfl⟩ := hτ
  have hn2 : 2 ≤ n := by
    have hu := u.isLt
    have hv := v.isLt
    have hne : (u : ℕ) ≠ (v : ℕ) := Fin.val_ne_of_ne huv
    omega
  have hchar1 :
      (TauCeti.spechtModuleℂ μ).character 1 =
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℂ) := by
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one, Int.cast_natCast]
  have hrat := congrArg (algebraMap ℚ ℂ)
    (TauCeti.spechtChar_swap_div_finrank_spechtModule μ huv)
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hrat
  rw [TauCeti.character_spechtModuleℂ_intCast, hchar1, hrat]
  have hchoose : (2 : ℂ) * (n.choose 2 : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
    have hcast := congrArg (Nat.cast (R := ℂ)) (choose_two_mul_two_eq n)
    have hn1 : 1 ≤ n := by omega
    push_cast [Nat.cast_sub hn1] at hcast
    exact hcast
  have hnn : (n : ℂ) * ((n : ℂ) - 1) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (by omega)
    · have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
  have hsum2 := congrArg (Int.cast (R := ℂ)) (two_mul_partitionEigenvalueInt_eq_sum_range μ hk)
  push_cast [partitionEigenvalueInt_def] at hsum2
  rw [← Finset.sum_div]
  have hsum_eq :
      ∑ j ∈ Finset.range k,
        ((YoungDiagram.ofPartition μ).rowLen j : ℂ) *
          (((YoungDiagram.ofPartition μ).rowLen j : ℂ) - 2 * ((j : ℂ) + 1) + 1) =
        2 * ((YoungDiagram.ofPartition μ).contentSum : ℂ) := by
    rw [hsum2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, ← hchoose]
  have hc2 : (n.choose 2 : ℂ) ≠ 0 := fun h0 ↦ hnn (by rw [← hchoose, h0, mul_zero])
  field_simp

/-- Sorted-parts form of the transposition character-ratio identity on `TauCeti.spechtModuleℂ μ`.
-/
theorem character_spechtModuleℂ_swap_div_one_fin {n : ℕ} (μ : n.Partition)
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) :
    (TauCeti.spechtModuleℂ μ).character τ / (TauCeti.spechtModuleℂ μ).character 1 =
      ∑ j : Fin μ.parts.card,
        (((μ.parts.sort (· ≥ ·)).getD (j : ℕ) 0 : ℂ) *
          (((μ.parts.sort (· ≥ ·)).getD (j : ℕ) 0 : ℂ) - 2 * ((j : ℂ) + 1) + 1)) /
          ((n : ℂ) * ((n : ℂ) - 1)) := by
  rw [character_spechtModuleℂ_swap_div_one μ hτ le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [YoungDiagram.rowLen_ofPartition]

/-- For every partition $\mu \vdash n$ (for all $n \ge 0$), the Zieschang character eigenvalue ratio
of `TauCeti.spechtModuleℂ μ` over `transpositionSet n` equals `(partitionEigenvalueInt μ : ℂ)`. -/
@[simp]
theorem normalCayleyCharEigenvalue_spechtModuleℂ {n : ℕ} (μ : n.Partition) :
    normalCayleyCharEigenvalue (transpositionSet n) (TauCeti.spechtModuleℂ μ).character =
      (partitionEigenvalueInt μ : ℂ) := by
  rcases lt_or_ge n 2 with hn | hn
  · have hemp : (transpositionSet n).toFinset = ∅ := by
      rw [← Finset.card_eq_zero, card_toFinset_transpositionSet]
      exact Nat.choose_eq_zero_of_lt hn
    rw [normalCayleyCharEigenvalue_def, hemp, Finset.sum_empty]
    have hrow0 : (YoungDiagram.ofPartition μ).rowLen 0 ≤ 1 := by
      have h1 := YoungDiagram.sum_range_rowLen_eq_card_filter_fst
        (YoungDiagram.ofPartition μ) 1
      rw [Finset.sum_range_one] at h1
      have h2 : ((YoungDiagram.ofPartition μ).cells.filter fun c ↦ c.1 < 1).card ≤
          (YoungDiagram.ofPartition μ).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [YoungDiagram.card_ofPartition] at h2
      omega
    have h2 := two_mul_partitionEigenvalueInt_eq_sum_range μ
      (show μ.parts.card ≤ 1 by exact μ.card_parts_le.trans (by omega))
    rw [Finset.sum_range_one] at h2
    have h0 : partitionEigenvalueInt μ = 0 := by
      have hr : (YoungDiagram.ofPartition μ).rowLen 0 = 0 ∨
          (YoungDiagram.ofPartition μ).rowLen 0 = 1 := by omega
      rcases hr with hr0 | hr1
      · rw [hr0] at h2; omega
      · rw [hr1] at h2; omega
    simp [h0]
  · rw [normalCayleyCharEigenvalue_def, toFinset_transpositionSet_eq_image,
      Finset.sum_image (fun p hp q hq h ↦ swap_injOn_transpositionPairs n hp hq h)]
    have hchar1 :
        (TauCeti.spechtModuleℂ μ).character 1 =
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℂ) := by
      rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_one, Int.cast_natCast]
    have hterm :
        ∀ p ∈ Equiv.Perm.transpositionPairs n,
          (TauCeti.spechtModuleℂ μ).character (Equiv.swap p.1 p.2) /
              (TauCeti.spechtModuleℂ μ).character 1 =
            (partitionEigenvalueInt μ : ℂ) / (n.choose 2 : ℂ) := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Equiv.Perm.mem_transpositionPairs_iff.mp hp).ne
      have hrat := congrArg (algebraMap ℚ ℂ)
        (TauCeti.spechtChar_swap_div_finrank_spechtModule μ hne)
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hrat
      rw [TauCeti.character_spechtModuleℂ_intCast, hchar1, hrat, partitionEigenvalueInt_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Equiv.Perm.card_transpositionPairs,
      nsmul_eq_mul]
    have hc2_pos : 0 < n.choose 2 := Nat.choose_pos hn
    have hc2_ne : (n.choose 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc2_pos.ne'
    exact mul_div_cancel₀ _ hc2_ne

/-- Real part of the Zieschang character eigenvalue ratio for `TauCeti.spechtModuleℂ μ` on
`transpositionSet n`. -/
theorem re_normalCayleyCharEigenvalue_spechtModuleℂ {n : ℕ} (μ : n.Partition) :
    (normalCayleyCharEigenvalue (transpositionSet n) (TauCeti.spechtModuleℂ μ).character).re =
      partitionEigenvalue μ := by
  rw [normalCayleyCharEigenvalue_spechtModuleℂ, Complex.intCast_re, coe_partitionEigenvalueInt]

private lemma pairwise_isEmpty_iso_spechtModuleℂ (n : ℕ) :
    Pairwise fun μ ν : n.Partition ↦
      IsEmpty (TauCeti.spechtModuleℂ μ ≅ TauCeti.spechtModuleℂ ν) := by
  intro μ ν hne
  rw [← not_nonempty_iff, TauCeti.spechtModuleℂ_iso_iff]
  exact hne

private lemma card_partition_eq_card_conjClasses (n : ℕ) :
    Fintype.card n.Partition = Nat.card (ConjClasses (Equiv.Perm (Fin n))) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (TauCeti.partitionEquivConjClasses n)

/-- Complete real spectrum multiset decomposition of `transpositionGraph n` indexed by partitions
$\mu \vdash n$. -/
theorem spectrumMultiset_transpositionGraph (n : ℕ) :
    (transpositionGraph n).spectrumMultiset =
      ∑ μ : n.Partition,
        Multiset.replicate (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) ^ 2)
          (partitionEigenvalue μ) := by
  change (mulCayley (transpositionSet n)).spectrumMultiset = _
  rw [(isNormalCayleySet_transpositionSet n).spectrumMultiset_eq_sum
      (TauCeti.spechtModuleℂ (n := n)) (pairwise_isEmpty_iso_spechtModuleℂ n)
      (card_partition_eq_card_conjClasses n)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [TauCeti.finrank_spechtModuleℂ, re_normalCayleyCharEigenvalue_spechtModuleℂ]

/-- A real number `θ` belongs to the spectrum of `transpositionGraph n` if and only if
`θ = partitionEigenvalue μ` for some partition `μ : n.Partition`. -/
theorem mem_spectrumMultiset_transpositionGraph_iff (n : ℕ) (θ : ℝ) :
    θ ∈ (transpositionGraph n).spectrumMultiset ↔
      ∃ μ : n.Partition, partitionEigenvalue μ = θ := by
  change θ ∈ (mulCayley (transpositionSet n)).spectrumMultiset ↔ _
  rw [(isNormalCayleySet_transpositionSet n).mem_spectrumMultiset_iff_exists
      (TauCeti.spechtModuleℂ (n := n)) (pairwise_isEmpty_iso_spechtModuleℂ n)
      (card_partition_eq_card_conjClasses n) θ]
  simp_rw [re_normalCayleyCharEigenvalue_spechtModuleℂ]

/-- For every partition `μ : n.Partition`, `partitionEigenvalue μ` is an eigenvalue of
`transpositionGraph n`. -/
theorem partitionEigenvalue_mem_spectrumMultiset {n : ℕ} (μ : n.Partition) :
    partitionEigenvalue μ ∈ (transpositionGraph n).spectrumMultiset :=
  (mem_spectrumMultiset_transpositionGraph_iff n _).mpr ⟨μ, rfl⟩

/-- Multiplicity of any $\theta \in \mathbb{R}$ in `transpositionGraph n` as the sum of squared
Specht module dimensions over all partitions $\mu \vdash n$ with $\lambda_\mu = \theta$. -/
theorem eigenvalueMultiplicity_transpositionGraph (n : ℕ) (θ : ℝ) :
    (transpositionGraph n).eigenvalueMultiplicity θ =
      ∑ μ ∈ Finset.univ.filter (fun μ : n.Partition ↦ partitionEigenvalue μ = θ),
        Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) ^ 2 := by
  change (mulCayley (transpositionSet n)).eigenvalueMultiplicity θ = _
  rw [(isNormalCayleySet_transpositionSet n).eigenvalueMultiplicity_eq_sum
      (TauCeti.spechtModuleℂ (n := n)) (pairwise_isEmpty_iso_spechtModuleℂ n)
      (card_partition_eq_card_conjClasses n) θ]
  simp_rw [re_normalCayleyCharEigenvalue_spechtModuleℂ, TauCeti.finrank_spechtModuleℂ]

/-- If `μ : n.Partition` is the unique partition of `n` with `partitionEigenvalue ν = θ`, then the
multiplicity of `θ` in `transpositionGraph n` equals `(dim S^μ)^2`. -/
theorem eigenvalueMultiplicity_transpositionGraph_of_unique {n : ℕ} (μ : n.Partition) {θ : ℝ}
    (hμ : partitionEigenvalue μ = θ)
    (huniq : ∀ ν : n.Partition, partitionEigenvalue ν = θ → ν = μ) :
    (transpositionGraph n).eigenvalueMultiplicity θ =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) ^ 2 := by
  rw [eigenvalueMultiplicity_transpositionGraph]
  have hfilt :
      Finset.univ.filter (fun ν : n.Partition ↦ partitionEigenvalue ν = θ) = {μ} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq ν, fun h ↦ h ▸ hμ⟩
  rw [hfilt, Finset.sum_singleton]

/-- Every partition `μ : n.Partition` contributes at least `(dim S^μ)^2` to the multiplicity of
`partitionEigenvalue μ` in `transpositionGraph n`. -/
theorem le_eigenvalueMultiplicity_transpositionGraph {n : ℕ} (μ : n.Partition) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) ^ 2 ≤
      (transpositionGraph n).eigenvalueMultiplicity (partitionEigenvalue μ) := by
  rw [eigenvalueMultiplicity_transpositionGraph]
  exact Finset.single_le_sum (f := fun ν : n.Partition ↦
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) ν) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, rfl⟩)

/-- The Transposition graph $T_n$ is an integral graph for every $n \in \mathbb{N}$. -/
theorem isIntegral_transpositionGraph (n : ℕ) :
    (transpositionGraph n).IsIntegral := by
  change (mulCayley (transpositionSet n)).IsIntegral
  exact (isNormalCayleySet_transpositionSet n).isIntegral_mulCayley_of_complete_family
    (TauCeti.spechtModuleℂ (n := n)) (pairwise_isEmpty_iso_spechtModuleℂ n)
    (card_partition_eq_card_conjClasses n)
    fun μ ↦ ⟨partitionEigenvalueInt μ, normalCayleyCharEigenvalue_spechtModuleℂ μ⟩

end Papers.arxiv_2204_03153
