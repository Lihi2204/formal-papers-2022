module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Alexeev and A. A. Khartov,
   "A criterion and a Cramér–Wold device for quasi-infinite divisibility for discrete
   multivariate probability laws", arXiv:2210.12313, https://arxiv.org/abs/2210.12313
   (Electronic Journal of Probability, 2023; DOI: 10.1214/23-ejp1032). Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Coordinatewise $\mathbb{Z}^d$-Modules, Kronecker Phase Approximation, and Cramér–Wold Selectors

Algebraic and Diophantine infrastructure for multivariate discrete probability laws and almost
periodic Fourier series in `arXiv:2210.12313`:

1. The coordinatewise $\mathbb{Z}^d$-module span `Papers.arxiv_2210_12313.coordZSpan`
   ($\langle Y \rangle \subseteq \mathbb{R}^d$), its coordinatewise Hadamard $\mathbb{Z}^d$-action
   `Papers.arxiv_2210_12313.coordZSmul`, closure properties, idempotence, lattice
   specialization $\langle \mathbb{Z}^d \rangle = \mathbb{Z}^d$, countability, and exact
   infinitude criterion.
2. Finite coordinate $\mathbb{Z}$-basis decomposition
   `Papers.arxiv_2210_12313.exists_coord_int_basis_of_finite` for finite supports $Y \subseteq
   \mathbb{R}^d$, coordinate basis synthesis `Papers.arxiv_2210_12313.coordBasisVec`, and index
   equivalences `Papers.arxiv_2210_12313.sigmaFinEquiv` and
   `Papers.arxiv_2210_12313.piFinIntAddEquiv`.
3. Simultaneous real phase approximation modulo $2\pi$ via Kronecker's theorem
   (`Papers.arxiv_2210_12313.exists_real_kronecker_approx`).
4. Countable $\mathbb{Q}$-span Cramér–Wold direction selection
   (`Papers.arxiv_2210_12313.exists_cramerWold_direction_of_countable`) with inner-product
   injectivity on $\langle X \rangle$ and $\mathbb{Z}$-linear independence of scaled coordinate
   bases.
5. Formalization witnesses documenting boundary cases and proof-step refinements for finite and
   countable coordinate generating sets
   (`Papers.arxiv_2210_12313.not_exists_zBasis_subset_two_three`,
   `Papers.arxiv_2210_12313.not_exists_zBasis_dyadic_support`).

## Main declarations

* `Papers.arxiv_2210_12313.coordZSpan`, `Papers.arxiv_2210_12313.coordZSpan_def`,
  `Papers.arxiv_2210_12313.mem_coordZSpan_iff`,
  `Papers.arxiv_2210_12313.mem_coordZSpan_iff_exists_finSum`,
  `Papers.arxiv_2210_12313.zero_mem_coordZSpan`, `Papers.arxiv_2210_12313.subset_coordZSpan`,
  `Papers.arxiv_2210_12313.add_mem_coordZSpan`, `Papers.arxiv_2210_12313.neg_mem_coordZSpan`,
  `Papers.arxiv_2210_12313.sub_mem_coordZSpan`, `Papers.arxiv_2210_12313.zsmul_mem_coordZSpan`,
  `Papers.arxiv_2210_12313.coordZSmul`, `Papers.arxiv_2210_12313.coordZSmul_def`,
  `Papers.arxiv_2210_12313.coordZSmul_apply`,
  `Papers.arxiv_2210_12313.coordZSmul_mem_coordZSpan`,
  `Papers.arxiv_2210_12313.coordZSpan_mono`,
  `Papers.arxiv_2210_12313.coordZSpan_idem`,
  `Papers.arxiv_2210_12313.coordZSpan_singleton_zero`,
  `Papers.arxiv_2210_12313.coordZSpan_range_intVec`,
  `Papers.arxiv_2210_12313.countable_coordZSpan`: coordinatewise $\mathbb{Z}^d$-module span API.
* `Papers.arxiv_2210_12313.not_infinite_coordZSpan_singleton_zero`,
  `Papers.arxiv_2210_12313.infinite_coordZSpan_iff_exists_ne_zero`: singleton-zero witness and
  sharp criterion for infinitude of $\langle Y \rangle$.
* `Papers.arxiv_2210_12313.exists_coord_int_basis_of_finite`,
  `Papers.arxiv_2210_12313.coordBasisVec`, `Papers.arxiv_2210_12313.coordBasisVec_def`,
  `Papers.arxiv_2210_12313.coordBasisVec_apply`,
  `Papers.arxiv_2210_12313.coordBasisVec_injective`,
  `Papers.arxiv_2210_12313.range_coordBasisVec_eq_coordZSpan`,
  `Papers.arxiv_2210_12313.sigmaFinEquiv`, `Papers.arxiv_2210_12313.piFinIntAddEquiv`: finite
  coordinate $\mathbb{Z}$-bases and index flattening equivalences.
* `Papers.arxiv_2210_12313.exists_real_kronecker_approx`: Kronecker simultaneous real phase
  approximation modulo $2\pi$.
* `Papers.arxiv_2210_12313.exists_cramerWold_direction_of_countable`,
  `Papers.arxiv_2210_12313.inner_ne_zero_of_mem_coordZSpan`,
  `Papers.arxiv_2210_12313.injOn_inner_coordZSpan`,
  `Papers.arxiv_2210_12313.linearIndependent_int_cramerWold_sigma`: countable $\mathbb{Q}$-span
  Cramér–Wold direction selector and its consequences.
* `Papers.arxiv_2210_12313.not_exists_zBasis_subset_two_three`,
  `Papers.arxiv_2210_12313.not_exists_zBasis_dyadic_support`: counterexample witnesses for
  subset $\mathbb{Z}$-bases of $\{0, 2, 3\}$ and global $\mathbb{Z}$-bases of dyadic supports.

## Source correspondence

* Section 2, Equation (4) (`\label{modulus}`, lines 159–165) and Section 4, Case 1 (line 258):
  `coordZSpan`, `mem_coordZSpan_iff_exists_finSum`, `coordZSmul`, `coordZSpan_range_intVec`,
  `countable_coordZSpan`, `not_infinite_coordZSpan_singleton_zero`,
  `infinite_coordZSpan_iff_exists_ne_zero`.
* Section 4, Case 2 (lines 260–265) and finite-truncation step (lines 579–587):
  `exists_coord_int_basis_of_finite`, `coordBasisVec`, `coordBasisVec_injective`,
  `range_coordBasisVec_eq_coordZSpan`, `sigmaFinEquiv`, `piFinIntAddEquiv`.
* Section 4, Kronecker phase approximation (lines 274–285 and `\label{Kroneckersystem}`,
  lines 583–587): `exists_real_kronecker_approx`.
* Section 4, Cramér–Wold direction construction (lines 529–556 and 641):
  `exists_cramerWold_direction_of_countable`, `injOn_inner_coordZSpan`,
  `linearIndependent_int_cramerWold_sigma`.

## Formalization Notes

Three minor statement and proof-step discrepancies in `arXiv:2210.12313` are recorded and resolved
here (see `README.md#formalization-notes`):
1. On p. 2, line 164, the remark that $\langle Y \rangle$ is infinite for every nonempty countable
   $Y$ omits the degenerate singleton $Y = \{\bar{0}\}$, where $\langle \{\bar{0}\} \rangle =
   \{\bar{0}\}$ (`not_infinite_coordZSpan_singleton_zero`); $\langle Y \rangle$ is infinite if and
   only if $Y$ contains a nonzero vector (`infinite_coordZSpan_iff_exists_ne_zero`).
2. On p. 4, line 260, a $\mathbb{Z}$-basis of $\mathrm{span}_{\mathbb{Z}}(Y^{(j)})$ for a finite
   set $Y^{(j)} \subseteq \mathbb{R}$ cannot in general be selected as a subset of $Y^{(j)}$ itself,
   as witnessed by $Y^{(j)} = \{0, 2, 3\}$ (`not_exists_zBasis_subset_two_three`); by the
   structure theorem over $\mathbb{Z}$, a finite $\mathbb{Z}$-basis exists inside
   $\mathrm{span}_{\mathbb{Z}}(Y^{(j)})$ (`exists_coord_int_basis_of_finite`).
3. On p. 8, lines 519–525, a nonzero countable support $X^{(j)} \subseteq \mathbb{R}$ need not
   generate a free $\mathbb{Z}$-module, as witnessed by the dyadic rationals
   $D = \{2^{-(k+1)} : k \in \mathbb{N}\}$ (`not_exists_zBasis_dyadic_support`); choosing the
   Cramér–Wold vector $c \in \mathbb{R}^d$ via the countable $\mathbb{Q}$-spans
   $\mathrm{span}_{\mathbb{Q}}(X^{(j)})$ (`exists_cramerWold_direction_of_countable`) furnishes
   both inner-product injectivity on $\langle X \rangle$ and $\mathbb{Z}$-linear independence of
   the finite-truncation coordinate bases without requiring a global countable $\mathbb{Z}$-basis.
-/

@[expose] public section
noncomputable section

open DiscreteConvolution Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2210_12313

/-! ### 1. Coordinatewise $\mathbb{Z}^d$-module span `coordZSpan` -/

section CoordZSpan

private lemma countable_span_of_countable {R M : Type*} [Semiring R] [Countable R]
    [AddCommMonoid M] [Module R M] {S : Set M} (hS : S.Countable) :
    (Submodule.span R S : Set M).Countable := by
  have : Countable S := hS.to_subtype
  let A : Set M := ⋃ n : ℕ,
    Set.range (fun p : (Fin n → R) × (Fin n → S) ↦ ∑ k : Fin n, p.1 k • (p.2 k : M))
  have hA : A.Countable := Set.countable_iUnion fun _ ↦ Set.countable_range _
  refine hA.mono fun x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Set.mem_iUnion.mpr ⟨1, (fun _ ↦ 1, fun _ ↦ ⟨y, hy⟩), by simp⟩
  | zero =>
    exact Set.mem_iUnion.mpr ⟨0, (Fin.elim0, Fin.elim0), by simp⟩
  | add y₁ y₂ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, ⟨r₁, s₁⟩, h₁⟩ := Set.mem_iUnion.mp ih₁
    obtain ⟨n₂, ⟨r₂, s₂⟩, h₂⟩ := Set.mem_iUnion.mp ih₂
    refine Set.mem_iUnion.mpr ⟨n₁ + n₂, (Fin.addCases r₁ r₂, Fin.addCases s₁ s₂), ?_⟩
    dsimp only at h₁ h₂ ⊢
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, h₁, h₂]
  | smul c y _ ih =>
    obtain ⟨n, ⟨r, s⟩, h⟩ := Set.mem_iUnion.mp ih
    refine Set.mem_iUnion.mpr ⟨n, (fun k ↦ c * r k, s), ?_⟩
    dsimp only at h ⊢
    rw [← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_smul c (r k) (s k : M)

variable {d : ℕ}

/-- The coordinatewise $\mathbb{Z}^d$-module span $\langle Y \rangle$ of a subset
`Y ⊆ EuclideanSpace ℝ (Fin d)`, consisting of all vectors `u` whose `j`-th coordinate lies in the
$\mathbb{Z}$-span of `{y j | y ∈ Y}` for every `j : Fin d`. -/
def coordZSpan (Y : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d, u j ∈ Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)}

/-- Definitional equation for `coordZSpan`. -/
theorem coordZSpan_def (Y : Set (EuclideanSpace ℝ (Fin d))) :
    coordZSpan Y =
      {u | ∀ j : Fin d,
        u j ∈ Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)} :=
  rfl

/-- Coordinatewise membership characterization for `coordZSpan`. -/
@[simp, grind =]
theorem mem_coordZSpan_iff {Y : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ coordZSpan Y ↔
      ∀ j : Fin d, u j ∈ Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y) :=
  Iff.rfl

/-- Explicit nonempty finite $\mathbb{Z}$-linear combination characterization of `coordZSpan Y` for
a nonempty generating set `Y`. -/
theorem mem_coordZSpan_iff_exists_finSum {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Y.Nonempty)
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ coordZSpan Y ↔
      ∀ j : Fin d, ∃ (n : ℕ) (z : Fin n → ℤ) (y : Fin n → EuclideanSpace ℝ (Fin d)),
        0 < n ∧ (∀ k, y k ∈ Y) ∧ u j = ∑ k : Fin n, (z k : ℝ) * (y k) j := by
  rw [mem_coordZSpan_iff]
  refine forall_congr' fun j ↦ ⟨fun hu ↦ ?_, ?_⟩
  · have hspan : ∀ x ∈ Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y),
        ∃ (n : ℕ) (z : Fin n → ℤ) (y : Fin n → EuclideanSpace ℝ (Fin d)),
          0 < n ∧ (∀ k, y k ∈ Y) ∧ x = ∑ k : Fin n, (z k : ℝ) * (y k) j := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y₀, hy₀, rfl⟩ := hx
        exact ⟨1, fun _ ↦ 1, fun _ ↦ y₀, Nat.one_pos, fun _ ↦ hy₀, by simp⟩
      | zero =>
        obtain ⟨y₀, hy₀⟩ := hY
        exact ⟨1, fun _ ↦ 0, fun _ ↦ y₀, Nat.one_pos, fun _ ↦ hy₀, by simp⟩
      | add x₁ x₂ _ _ ih₁ ih₂ =>
        obtain ⟨n₁, z₁, y₁, hn₁, hy₁, hx₁⟩ := ih₁
        obtain ⟨n₂, z₂, y₂, hn₂, hy₂, hx₂⟩ := ih₂
        refine ⟨n₁ + n₂, Fin.addCases z₁ z₂, Fin.addCases y₁ y₂, Nat.add_pos_left hn₁ n₂,
          fun k ↦ Fin.addCases (motive := fun k ↦ Fin.addCases y₁ y₂ k ∈ Y)
            (fun i ↦ by simpa using hy₁ i) (fun i ↦ by simpa using hy₂ i) k, ?_⟩
        rw [hx₁, hx₂, Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
      | smul c x _ ih =>
        obtain ⟨n, z, y, hn, hy, hx⟩ := ih
        refine ⟨n, fun k ↦ c * z k, y, hn, hy, ?_⟩
        rw [zsmul_eq_mul, hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
    exact hspan (u j) hu
  · rintro ⟨n, z, y, -, hy, huj⟩
    rw [huj]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← zsmul_eq_mul]
    exact Submodule.smul_mem _ (z k) (Submodule.subset_span ⟨y k, hy k, rfl⟩)

/-- The zero vector belongs to `coordZSpan Y` for every `Y`. -/
theorem zero_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))} :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ coordZSpan Y :=
  fun _ ↦ Submodule.zero_mem _

/-- Every set `Y` is contained in its coordinatewise $\mathbb{Z}^d$-span `coordZSpan Y`. -/
theorem subset_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))} : Y ⊆ coordZSpan Y :=
  fun _ hy j ↦
    Submodule.subset_span (Set.mem_image_of_mem (fun w : EuclideanSpace ℝ (Fin d) ↦ w j) hy)

/-- `coordZSpan Y` is closed under vector addition. -/
theorem add_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ coordZSpan Y) (hv : v ∈ coordZSpan Y) :
    u + v ∈ coordZSpan Y :=
  fun j ↦ Submodule.add_mem _ (hu j) (hv j)

/-- `coordZSpan Y` is closed under negation. -/
theorem neg_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ coordZSpan Y) :
    -u ∈ coordZSpan Y :=
  fun j ↦ Submodule.neg_mem _ (hu j)

/-- `coordZSpan Y` is closed under vector subtraction. -/
theorem sub_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ coordZSpan Y) (hv : v ∈ coordZSpan Y) :
    u - v ∈ coordZSpan Y :=
  fun j ↦ Submodule.sub_mem _ (hu j) (hv j)

/-- `coordZSpan Y` is closed under $\mathbb{Z}$-scalar multiplication. -/
theorem zsmul_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))} (n : ℤ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ coordZSpan Y) :
    n • u ∈ coordZSpan Y := fun j ↦ by
  rw [PiLp.smul_apply]
  exact Submodule.smul_mem _ n (hu j)

/-- Coordinatewise Hadamard action of an integer tuple `z : Fin d → ℤ` on
`y : EuclideanSpace ℝ (Fin d)`, sending coordinate `j` to `(z j : ℝ) * y j`. -/
def coordZSmul (z : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (z j : ℝ) * y j)

/-- Definitional equation for `coordZSmul`. -/
theorem coordZSmul_def (z : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    coordZSmul z y = WithLp.toLp 2 (fun j ↦ (z j : ℝ) * y j) :=
  rfl

/-- Coordinate evaluation of `coordZSmul z y` at `j : Fin d`. -/
@[simp, grind =]
theorem coordZSmul_apply (z : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordZSmul z y j = (z j : ℝ) * y j :=
  rfl

/-- `coordZSpan Y` is closed under the coordinatewise $\mathbb{Z}^d$-module action `coordZSmul`. -/
theorem coordZSmul_mem_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))} (z : Fin d → ℤ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ coordZSpan Y) :
    coordZSmul z y ∈ coordZSpan Y := fun j ↦ by
  rw [coordZSmul_apply, ← zsmul_eq_mul]
  exact Submodule.smul_mem _ (z j) (hy j)

/-- Monotonicity of `coordZSpan` with respect to set inclusion. -/
theorem coordZSpan_mono {Y₁ Y₂ : Set (EuclideanSpace ℝ (Fin d))} (h : Y₁ ⊆ Y₂) :
    coordZSpan Y₁ ⊆ coordZSpan Y₂ :=
  fun _ hu j ↦ Submodule.span_mono (Set.image_mono h) (hu j)

/-- Idempotence of `coordZSpan`: $\langle \langle Y \rangle \rangle = \langle Y \rangle$. -/
@[simp]
theorem coordZSpan_idem (Y : Set (EuclideanSpace ℝ (Fin d))) :
    coordZSpan (coordZSpan Y) = coordZSpan Y := by
  refine Set.Subset.antisymm (fun u hu j ↦ ?_) subset_coordZSpan
  refine Submodule.span_le.mpr ?_ (hu j)
  rintro _ ⟨v, hv, rfl⟩
  exact hv j

/-- The coordinatewise $\mathbb{Z}^d$-span of `{0}` is `{0}`. -/
@[simp]
theorem coordZSpan_singleton_zero :
    coordZSpan ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))) = {0} := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.singleton_subset_iff.mpr zero_mem_coordZSpan)
  rw [Set.mem_singleton_iff]
  ext j
  have hj := hu j
  rw [Set.image_singleton, PiLp.zero_apply, Submodule.span_singleton_eq_bot.mpr rfl,
    Submodule.mem_bot] at hj
  exact hj

/-- The coordinatewise $\mathbb{Z}^d$-span of the integer lattice `Set.range intVec` equals
`Set.range intVec` ($\langle \mathbb{Z}^d \rangle = \mathbb{Z}^d$). -/
@[simp]
theorem coordZSpan_range_intVec :
    coordZSpan (Set.range (intVec (d := d))) = Set.range (intVec (d := d)) := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) subset_coordZSpan
  have hint : ∀ j : Fin d, ∃ m : ℤ, u j = (m : ℝ) := by
    intro j
    have hspan :
        ∀ x ∈ Submodule.span ℤ
          ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Set.range (intVec (d := d))),
          ∃ m : ℤ, x = (m : ℝ) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hx
        exact ⟨k j, intVec_apply k j⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨m₁, rfl⟩ := ih₁
        obtain ⟨m₂, rfl⟩ := ih₂
        exact ⟨m₁ + m₂, by push_cast; rfl⟩
      | smul c _ _ ih =>
        obtain ⟨m, rfl⟩ := ih
        exact ⟨c * m, by rw [zsmul_eq_mul]; push_cast; rfl⟩
    exact hspan (u j) (hu j)
  choose k hk using hint
  refine ⟨k, ?_⟩
  ext j
  rw [intVec_apply, hk j]

/-- If `Y` is countable, then `coordZSpan Y` is countable. -/
theorem countable_coordZSpan {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Y.Countable) :
    (coordZSpan Y).Countable := by
  let M : Fin d → Submodule ℤ ℝ := fun j ↦
    Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)
  have : ∀ j : Fin d, Countable (M j) := fun j ↦
    (countable_span_of_countable (hY.image _)).to_subtype
  refine (Set.countable_range
    (fun f : (j : Fin d) → M j ↦ WithLp.toLp 2 (fun j ↦ (f j : ℝ)))).mono ?_
  intro u hu
  refine ⟨fun j ↦ ⟨u j, hu j⟩, ?_⟩
  ext j
  rfl

/-- Discrepancy witness for `Y = {0}`: `{0}` is nonempty and countable, yet `coordZSpan {0} = {0}`
is finite rather than infinite. -/
theorem not_infinite_coordZSpan_singleton_zero (d : ℕ) :
    ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
      ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d))).Countable ∧
      ¬ (coordZSpan ({(0 : EuclideanSpace ℝ (Fin d))} : Set (EuclideanSpace ℝ (Fin d)))).Infinite :=
  ⟨Set.singleton_nonempty _, Set.countable_singleton _,
    by rw [coordZSpan_singleton_zero]; exact (Set.finite_singleton _).not_infinite⟩

/-- Sharp characterization of when `coordZSpan Y` is infinite: `coordZSpan Y` is infinite if and
only if `Y` contains at least one nonzero vector. -/
theorem infinite_coordZSpan_iff_exists_ne_zero {Y : Set (EuclideanSpace ℝ (Fin d))} :
    (coordZSpan Y).Infinite ↔ ∃ y ∈ Y, y ≠ 0 := by
  constructor
  · intro hinf
    by_contra! hall
    have hsub : Y ⊆ {(0 : EuclideanSpace ℝ (Fin d))} :=
      fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
    have hfin : (coordZSpan Y).Finite :=
      (Set.finite_singleton (0 : EuclideanSpace ℝ (Fin d))).subset
        (coordZSpan_singleton_zero (d := d) ▸ coordZSpan_mono hsub)
    exact hfin.not_infinite hinf
  · rintro ⟨y, hyY, hy0⟩
    have hj_ex : ∃ j : Fin d, y j ≠ 0 := by
      by_contra! hall
      exact hy0 (by ext j; exact hall j)
    obtain ⟨j, hyj⟩ := hj_ex
    have hinj : Function.Injective (fun n : ℤ ↦ n • y) := by
      intro m n hmn
      have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hmn
      simp only [PiLp.smul_apply, zsmul_eq_mul, mul_eq_mul_right_iff, hyj, or_false,
        Int.cast_inj] at hcoord
      exact hcoord
    exact (Set.infinite_range_of_injective hinj).mono <| by
      rintro _ ⟨n, rfl⟩
      exact zsmul_mem_coordZSpan n (subset_coordZSpan hyY)

end CoordZSpan

/-! ### 2. Finite coordinate $\mathbb{Z}$-basis decomposition -/

section FiniteCoordBasis

variable {d : ℕ}

/-- Every finite subset `Y ⊆ EuclideanSpace ℝ (Fin d)` admits coordinatewise $\mathbb{Z}$-bases
`β j : Fin (m j) → ℝ` of `Submodule.span ℤ ((fun y ↦ y j) '' Y)` consisting of nonzero real
numbers over which every coordinate `y j` (`y ∈ Y`) expands as an integer linear combination. -/
theorem exists_coord_int_basis_of_finite {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : Y.Finite) :
    ∃ (m : Fin d → ℕ) (β : (j : Fin d) → Fin (m j) → ℝ),
      (∀ j : Fin d, LinearIndependent ℤ (β j)) ∧
      (∀ (j : Fin d) (l : Fin (m j)), β j l ≠ 0) ∧
      (∀ j : Fin d, Submodule.span ℤ (Set.range (β j)) =
        Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)) ∧
      (∀ y ∈ Y, ∀ j : Fin d, ∃ c : Fin (m j) → ℤ,
        y j = ∑ l : Fin (m j), (c l : ℝ) * β j l) := by
  let M : Fin d → Submodule ℤ ℝ := fun j ↦
    Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)
  have hfin : ∀ j : Fin d, Module.Finite ℤ (M j) := fun j ↦
    Module.Finite.span_of_finite ℤ (hY.image _)
  let pkg : (j : Fin d) → Σ n : ℕ, Module.Basis (Fin n) ℤ (M j) := fun j ↦
    let _ := hfin j
    Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M j)
  let m : Fin d → ℕ := fun j ↦ (pkg j).1
  let β : (j : Fin d) → Fin (m j) → ℝ := fun j l ↦ ((pkg j).2 l : ℝ)
  have hli : ∀ j : Fin d, LinearIndependent ℤ (β j) := fun j ↦
    ((pkg j).2.linearIndependent).map' (M j).subtype (M j).ker_subtype
  refine ⟨m, β, hli, fun j l ↦ (hli j).ne_zero l, fun j ↦ ?_, fun y hy j ↦ ?_⟩
  · have himg : Set.range (β j) = (M j).subtype '' Set.range (pkg j).2 :=
      Set.range_comp (M j).subtype (pkg j).2
    rw [himg, ← Submodule.map_span, (pkg j).2.span_eq, Submodule.map_top, Submodule.range_subtype]
  · let yM : M j := ⟨y j, Submodule.subset_span ⟨y, hy, rfl⟩⟩
    refine ⟨fun l ↦ (pkg j).2.repr yM l, ?_⟩
    have hsum := congrArg (M j).subtype ((pkg j).2.sum_repr yM)
    simp only [map_sum, map_zsmul, Submodule.coe_subtype, zsmul_eq_mul] at hsum
    exact hsum.symm

/-- Synthesize a vector in `EuclideanSpace ℝ (Fin d)` from coordinate $\mathbb{Z}$-bases
`β : (j : Fin d) → Fin (m j) → ℝ` and integer coefficient arrays
`z : (j : Fin d) → Fin (m j) → ℤ`. -/
def coordBasisVec {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z : (j : Fin d) → Fin (m j) → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ ∑ l : Fin (m j), (z j l : ℝ) * β j l)

/-- Definitional equation for `coordBasisVec`. -/
theorem coordBasisVec_def {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z : (j : Fin d) → Fin (m j) → ℤ) :
    coordBasisVec β z = WithLp.toLp 2 (fun j ↦ ∑ l : Fin (m j), (z j l : ℝ) * β j l) :=
  rfl

/-- Coordinate evaluation of `coordBasisVec β z` at `j : Fin d`. -/
@[simp, grind =]
theorem coordBasisVec_apply {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z : (j : Fin d) → Fin (m j) → ℤ) (j : Fin d) :
    coordBasisVec β z j = ∑ l : Fin (m j), (z j l : ℝ) * β j l :=
  rfl

/-- `coordBasisVec β` maps `0` to `0`. -/
@[simp]
theorem coordBasisVec_zero {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ) :
    coordBasisVec β 0 = 0 := by
  ext j
  simp

/-- `coordBasisVec β` preserves addition of integer coefficient arrays. -/
@[simp]
theorem coordBasisVec_add {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z₁ z₂ : (j : Fin d) → Fin (m j) → ℤ) :
    coordBasisVec β (z₁ + z₂) = coordBasisVec β z₁ + coordBasisVec β z₂ := by
  ext j
  simp [add_mul, Finset.sum_add_distrib]

/-- `coordBasisVec β` preserves negation of integer coefficient arrays. -/
@[simp]
theorem coordBasisVec_neg {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z : (j : Fin d) → Fin (m j) → ℤ) :
    coordBasisVec β (-z) = -coordBasisVec β z := by
  ext j
  simp [Finset.sum_neg_distrib]

/-- `coordBasisVec β` preserves subtraction of integer coefficient arrays. -/
@[simp]
theorem coordBasisVec_sub {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z₁ z₂ : (j : Fin d) → Fin (m j) → ℤ) :
    coordBasisVec β (z₁ - z₂) = coordBasisVec β z₁ - coordBasisVec β z₂ := by
  ext j
  simp [sub_mul, Finset.sum_sub_distrib]

/-- Euclidean inner product `⟪t, coordBasisVec β z⟫_ℝ` expanded over `(j, l)`. -/
theorem inner_coordBasisVec_right {m : Fin d → ℕ} (t : EuclideanSpace ℝ (Fin d))
    (β : (j : Fin d) → Fin (m j) → ℝ) (z : (j : Fin d) → Fin (m j) → ℤ) :
    ⟪t, coordBasisVec β z⟫_ℝ =
      ∑ j : Fin d, ∑ l : Fin (m j), (z j l : ℝ) * β j l * t j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordBasisVec_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]

/-- Euclidean inner product `⟪coordBasisVec β z, t⟫_ℝ` expanded over `(j, l)`. -/
theorem inner_coordBasisVec_left {m : Fin d → ℕ} (β : (j : Fin d) → Fin (m j) → ℝ)
    (z : (j : Fin d) → Fin (m j) → ℤ) (t : EuclideanSpace ℝ (Fin d)) :
    ⟪coordBasisVec β z, t⟫_ℝ =
      ∑ j : Fin d, ∑ l : Fin (m j), (z j l : ℝ) * β j l * t j := by
  rw [real_inner_comm, inner_coordBasisVec_right]

/-- When each coordinate family `β j` is $\mathbb{Z}$-linearly independent, `coordBasisVec β` is
injective. -/
theorem coordBasisVec_injective {m : Fin d → ℕ} {β : (j : Fin d) → Fin (m j) → ℝ}
    (hβ : ∀ j : Fin d, LinearIndependent ℤ (β j)) :
    Function.Injective (coordBasisVec β) := by
  intro z₁ z₂ h
  funext j l
  have hj := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) h
  simp only [coordBasisVec_apply] at hj
  have hdiff : ∑ k : Fin (m j), (z₁ j k - z₂ j k) • β j k = 0 := by
    simp_rw [zsmul_eq_mul, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hj, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (hβ j) (fun k ↦ z₁ j k - z₂ j k) hdiff l)

/-- When each `β j` is $\mathbb{Z}$-linearly independent, `coordBasisVec β z = 0` holds if and only
if `z = 0`. -/
theorem coordBasisVec_eq_zero_iff {m : Fin d → ℕ} {β : (j : Fin d) → Fin (m j) → ℝ}
    (hβ : ∀ j : Fin d, LinearIndependent ℤ (β j)) {z : (j : Fin d) → Fin (m j) → ℤ} :
    coordBasisVec β z = 0 ↔ z = 0 := by
  rw [← coordBasisVec_zero β]
  exact (coordBasisVec_injective hβ).eq_iff

/-- When the $\mathbb{Z}$-span of `Set.range (β j)` equals the $j$-th coordinate $\mathbb{Z}$-span
of `Y` for every `j`, the range of `coordBasisVec β` equals `coordZSpan Y`. -/
theorem range_coordBasisVec_eq_coordZSpan {m : Fin d → ℕ}
    {β : (j : Fin d) → Fin (m j) → ℝ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hspan : ∀ j : Fin d, Submodule.span ℤ (Set.range (β j)) =
      Submodule.span ℤ ((fun y : EuclideanSpace ℝ (Fin d) ↦ y j) '' Y)) :
    Set.range (coordBasisVec β) = coordZSpan Y := by
  ext u
  rw [Set.mem_range, mem_coordZSpan_iff]
  constructor
  · rintro ⟨z, rfl⟩ j
    rw [← hspan j, coordBasisVec_apply]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [← zsmul_eq_mul]
    exact Submodule.smul_mem _ (z j l) (Submodule.subset_span ⟨l, rfl⟩)
  · intro hu
    have hex : ∀ j : Fin d, ∃ c : Fin (m j) → ℤ, ∑ l : Fin (m j), (c l : ℝ) * β j l = u j := by
      intro j
      have hj : u j ∈ Submodule.span ℤ (Set.range (β j)) := (hspan j).symm ▸ hu j
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.mp hj
      exact ⟨c, by simpa only [zsmul_eq_mul] using hc⟩
    choose z hz using hex
    refine ⟨z, ?_⟩
    ext j
    exact hz j

/-- Canonical bijection between the dependent sigma index `(Σ j : Fin d, Fin (m j))` and the flat
index `Fin (∑ j : Fin d, m j)`. -/
def sigmaFinEquiv (m : Fin d → ℕ) : (Σ j : Fin d, Fin (m j)) ≃ Fin (∑ j : Fin d, m j) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Definitional equation for `sigmaFinEquiv`. -/
theorem sigmaFinEquiv_def (m : Fin d → ℕ) :
    sigmaFinEquiv m = Fintype.equivFinOfCardEq (by simp) :=
  rfl

/-- Reindexing a finite sum over `Fin (∑ j : Fin d, m j)` along `sigmaFinEquiv m` into a double sum
over `j : Fin d` and `l : Fin (m j)`. -/
theorem sum_sigmaFinEquiv {α : Type*} [AddCommMonoid α] (m : Fin d → ℕ)
    (f : Fin (∑ j : Fin d, m j) → α) :
    ∑ i : Fin (∑ j : Fin d, m j), f i =
      ∑ j : Fin d, ∑ l : Fin (m j), f (sigmaFinEquiv m ⟨j, l⟩) := by
  rw [← (sigmaFinEquiv m).sum_comp, Fintype.sum_sigma]

/-- Additive group equivalence flattening coordinatewise integer coefficient arrays
`(j : Fin d) → Fin (m j) → ℤ` into flat integer vectors `Fin (∑ j : Fin d, m j) → ℤ` via
`sigmaFinEquiv m`. -/
def piFinIntAddEquiv (m : Fin d → ℕ) :
    ((j : Fin d) → Fin (m j) → ℤ) ≃+ (Fin (∑ j : Fin d, m j) → ℤ) where
  toFun z i := z ((sigmaFinEquiv m).symm i).1 ((sigmaFinEquiv m).symm i).2
  invFun w j l := w (sigmaFinEquiv m ⟨j, l⟩)
  left_inv z := by
    funext j l
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv w := by
    funext i
    simp
  map_add' z₁ z₂ := by
    funext i
    rfl

/-- Evaluation of `piFinIntAddEquiv m z` at `i : Fin (∑ j : Fin d, m j)`. -/
@[simp, grind =]
theorem piFinIntAddEquiv_apply (m : Fin d → ℕ) (z : (j : Fin d) → Fin (m j) → ℤ)
    (i : Fin (∑ j : Fin d, m j)) :
    piFinIntAddEquiv m z i = z ((sigmaFinEquiv m).symm i).1 ((sigmaFinEquiv m).symm i).2 :=
  rfl

/-- Evaluation of `piFinIntAddEquiv m z` at `sigmaFinEquiv m ⟨j, l⟩`. -/
theorem piFinIntAddEquiv_apply_sigmaFinEquiv (m : Fin d → ℕ) (z : (j : Fin d) → Fin (m j) → ℤ)
    (j : Fin d) (l : Fin (m j)) :
    piFinIntAddEquiv m z (sigmaFinEquiv m ⟨j, l⟩) = z j l := by
  rw [piFinIntAddEquiv_apply, Equiv.symm_apply_apply]

/-- Evaluation of `(piFinIntAddEquiv m).symm w` at `j : Fin d` and `l : Fin (m j)`. -/
@[simp, grind =]
theorem piFinIntAddEquiv_symm_apply (m : Fin d → ℕ) (w : Fin (∑ j : Fin d, m j) → ℤ)
    (j : Fin d) (l : Fin (m j)) :
    (piFinIntAddEquiv m).symm w j l = w (sigmaFinEquiv m ⟨j, l⟩) :=
  rfl

end FiniteCoordBasis

/-! ### 3. Kronecker simultaneous phase approximation -/

section KroneckerApprox

/-- **Kronecker simultaneous real phase approximation modulo $2\pi$**: for any finite family
`ν : ι → ℝ` that is linearly independent over $\mathbb{Z}$, any target phases `θ : ι → ℝ`, and any
tolerance `δ > 0`, there exist `s : ℝ` and `n : ι → ℤ` such that
`|ν i * s - θ i - 2 * π * n i| < δ` simultaneously for all `i : ι`. -/
theorem exists_real_kronecker_approx {ι : Type*} [Finite ι] {ν : ι → ℝ}
    (hν : LinearIndependent ℤ ν) (θ : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : ℝ) (n : ι → ℤ), ∀ i : ι, |ν i * s - θ i - 2 * Real.pi * (n i : ℝ)| < δ := by
  cases nonempty_fintype ι
  let p : ℝ := 2 * Real.pi
  have hp : p ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hnonres : ∀ k : ι → ℤ, ∑ i : ι, (k i : ℝ) * ν i = 0 → k = 0 := by
    intro k hk
    funext i
    have hsmul : ∑ j : ι, k j • ν j = 0 := by
      simpa only [zsmul_eq_mul] using hk
    exact Fintype.linearIndependent_iff.mp hν k hsmul i
  have hdense₀ := (TauCeti.AddCircle.denseRange_coe_add_mul_iff hp (0 : ι → ℝ) ν).mpr hnonres
  have hdense : DenseRange (fun s : ℝ ↦ fun i : ι ↦ ((ν i * s : ℝ) : AddCircle p)) := by
    simpa only [Pi.zero_apply, zero_add] using hdense₀
  let U : ι → Set (AddCircle p) := fun i ↦
    ((↑) : ℝ → AddCircle p) '' Set.Ioo (θ i - δ) (θ i + δ)
  have hU_open : ∀ i : ι, IsOpen (U i) := fun i ↦
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hθ_mem : ∀ i : ι, (θ i : AddCircle p) ∈ U i := fun i ↦
    ⟨θ i, ⟨by linarith, by linarith⟩, rfl⟩
  let W : Set (ι → AddCircle p) := Set.univ.pi U
  have hW_open : IsOpen W := isOpen_set_pi Set.finite_univ fun i _ ↦ hU_open i
  have hW_ne : W.Nonempty := ⟨fun i ↦ (θ i : AddCircle p), fun i _ ↦ hθ_mem i⟩
  obtain ⟨s, hs⟩ := hdense.exists_mem_open hW_open hW_ne
  have hex : ∀ i : ι, ∃ m : ℤ, |ν i * s - θ i - 2 * Real.pi * (m : ℝ)| < δ := by
    intro i
    obtain ⟨x, hxIoo, hxeq⟩ := hs i (Set.mem_univ i)
    have hzero : ((ν i * s - x : ℝ) : AddCircle p) = 0 := by
      rw [AddCircle.coe_sub, hxeq, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).mp hzero
    rw [zsmul_eq_mul] at hm
    refine ⟨m, ?_⟩
    have hdiff : ν i * s - θ i - 2 * Real.pi * (m : ℝ) = x - θ i := by
      dsimp only [p] at hm
      linarith
    rw [hdiff, abs_lt]
    exact ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
  choose n hn using hex
  exact ⟨s, n, hn⟩

end KroneckerApprox

/-! ### 4. Countable $\mathbb{Q}$-span Cramér–Wold direction selector -/

section CramerWoldDirection

private lemma span_int_subset_span_rat {S : Set ℝ} :
    (Submodule.span ℤ S : Set ℝ) ⊆ (Submodule.span ℚ S : Set ℝ) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul z y _ ih =>
    have hcast : z • y = (z : ℚ) • y := by
      rw [zsmul_eq_mul, Rat.smul_def, Rat.cast_intCast]
    rw [hcast]
    exact Submodule.smul_mem _ (z : ℚ) ih

private lemma exists_cramerWold_tuple_of_countable_submodules :
    ∀ {d : ℕ} (V : Fin d → Submodule ℚ ℝ),
      (∀ j : Fin d, (V j : Set ℝ).Countable) →
      ∃ c : Fin d → ℝ, (∀ j : Fin d, c j ≠ 0) ∧
        ∀ v : Fin d → ℝ, (∀ j : Fin d, v j ∈ V j) → ∑ j : Fin d, c j * v j = 0 →
          ∀ j : Fin d, v j = 0
  | 0, _, _ => ⟨Fin.elim0, fun j ↦ j.elim0, fun _ _ _ j ↦ j.elim0⟩
  | d + 1, V, hV => by
    obtain ⟨c', hc'_ne, hc'_ind⟩ := exists_cramerWold_tuple_of_countable_submodules
      (fun i : Fin d ↦ V i.castSucc) (fun i ↦ hV i.castSucc)
    have : ∀ i : Fin d, Countable (V i.castSucc) := fun i ↦ (hV i.castSucc).to_subtype
    let W : Set ℝ :=
      Set.range (fun f : (i : Fin d) → V i.castSucc ↦ ∑ i : Fin d, c' i * (f i : ℝ))
    have hW : W.Countable := Set.countable_range _
    let Vlast : Set ℝ := {x ∈ (V (Fin.last d) : Set ℝ) | x ≠ 0}
    have hVlast : Vlast.Countable := (hV (Fin.last d)).mono fun _ hx ↦ hx.1
    have : Countable Vlast := hVlast.to_subtype
    let Bad : Set ℝ := {0} ∪ ⋃ x : Vlast, (fun w : ℝ ↦ -w / (x : ℝ)) '' W
    have hBad : Bad.Countable :=
      (Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦ hW.image _)
    have hex_r : ∃ r : ℝ, r ∉ Bad := by
      by_contra! hall
      exact Cardinal.not_countable_real (Set.eq_univ_of_forall hall ▸ hBad)
    obtain ⟨r, hr⟩ := hex_r
    have hr0 : r ≠ 0 := fun h0 ↦ hr (Set.mem_union_left _ (Set.mem_singleton_iff.mpr h0))
    refine ⟨Fin.snoc c' r, fun j ↦ ?_, fun v hv hsum ↦ ?_⟩
    · refine j.lastCases ?_ fun i ↦ ?_
      · simpa using hr0
      · simpa using hc'_ne i
    · rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hsum
      simp only [Fin.snoc_castSucc] at hsum
      have hlast : v (Fin.last d) = 0 := by
        by_contra hv_ne
        let x₀ : Vlast := ⟨v (Fin.last d), hv (Fin.last d), hv_ne⟩
        let w₀ : ℝ := ∑ i : Fin d, c' i * v i.castSucc
        have hw₀ : w₀ ∈ W := ⟨fun i ↦ ⟨v i.castSucc, hv i.castSucc⟩, rfl⟩
        have hr_eq : -w₀ / (x₀ : ℝ) = r := by
          change -w₀ / v (Fin.last d) = r
          refine (div_eq_iff hv_ne).mpr ?_
          linarith
        exact hr (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨x₀, w₀, hw₀, hr_eq⟩))
      rw [hlast, mul_zero, add_zero] at hsum
      have hprev := hc'_ind (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc) hsum
      intro j
      exact j.lastCases hlast hprev

variable {d : ℕ}

/-- **Countable $\mathbb{Q}$-span Cramér–Wold direction selector**: for any countable set
`X ⊆ EuclideanSpace ℝ (Fin d)`, there exists a direction `c : EuclideanSpace ℝ (Fin d)` with all
coordinates nonzero such that the linear form `v ↦ ∑ j, c j * v j` has trivial kernel on the
product of the coordinate $\mathbb{Q}$-spans `Submodule.span ℚ ((fun x ↦ x j) '' X)`. -/
theorem exists_cramerWold_direction_of_countable {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X.Countable) :
    ∃ c : EuclideanSpace ℝ (Fin d), (∀ j : Fin d, c j ≠ 0) ∧
      ∀ v : Fin d → ℝ,
        (∀ j : Fin d,
          v j ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)) →
        ∑ j : Fin d, c j * v j = 0 → ∀ j : Fin d, v j = 0 := by
  let V : Fin d → Submodule ℚ ℝ := fun j ↦
    Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)
  have hV : ∀ j : Fin d, (V j : Set ℝ).Countable := fun j ↦
    countable_span_of_countable (hX.image _)
  obtain ⟨c₀, hc₀_ne, hc₀_ind⟩ := exists_cramerWold_tuple_of_countable_submodules V hV
  exact ⟨WithLp.toLp 2 c₀, hc₀_ne, hc₀_ind⟩

/-- Any Cramér–Wold direction `c` trivializing $\mathbb{Q}$-span relations pairs to a nonzero real
inner product with every nonzero vector `u ∈ coordZSpan X`. -/
theorem inner_ne_zero_of_mem_coordZSpan {X : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : ∀ v : Fin d → ℝ,
      (∀ j : Fin d, v j ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)) →
      ∑ j : Fin d, c j * v j = 0 → ∀ j : Fin d, v j = 0)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ coordZSpan X) (hu0 : u ≠ 0) :
    ⟪c, u⟫_ℝ ≠ 0 := by
  intro hinner
  have hsum : ∑ j : Fin d, c j * u j = 0 := by
    rw [PiLp.inner_apply] at hinner
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
  have hv_zero := hc (fun j ↦ u j) (fun j ↦ span_int_subset_span_rat (hu j)) hsum
  exact hu0 (by ext j; exact hv_zero j)

/-- Any Cramér–Wold direction `c` trivializing $\mathbb{Q}$-span relations induces an injective
inner-product projection `u ↦ ⟪c, u⟫_ℝ` on `coordZSpan X`. -/
theorem injOn_inner_coordZSpan {X : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : ∀ v : Fin d → ℝ,
      (∀ j : Fin d, v j ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)) →
      ∑ j : Fin d, c j * v j = 0 → ∀ j : Fin d, v j = 0) :
    Set.InjOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪c, u⟫_ℝ) (coordZSpan X) := by
  intro u₁ hu₁ u₂ hu₂ hEq
  by_contra hne
  have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  dsimp only at hEq
  have hinner_sub : ⟪c, u₁ - u₂⟫_ℝ = 0 := by
    rw [inner_sub_right, hEq, sub_self]
  exact inner_ne_zero_of_mem_coordZSpan hc (sub_mem_coordZSpan hu₁ hu₂) hsub_ne hinner_sub

/-- Scaling coordinatewise $\mathbb{Z}$-linearly independent families `β j : Fin (m j) → ℝ` lying
in the coordinate $\mathbb{Q}$-spans of `X` by a Cramér–Wold direction `c` yields a combined family
`(j, l) ↦ c j * β j l` that is linearly independent over $\mathbb{Z}$. -/
theorem linearIndependent_int_cramerWold_sigma {X : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d)}
    (hc : ∀ v : Fin d → ℝ,
      (∀ j : Fin d, v j ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)) →
      ∑ j : Fin d, c j * v j = 0 → ∀ j : Fin d, v j = 0)
    {m : Fin d → ℕ} {β : (j : Fin d) → Fin (m j) → ℝ}
    (hβ_ind : ∀ j : Fin d, LinearIndependent ℤ (β j))
    (hβ_mem : ∀ (j : Fin d) (l : Fin (m j)),
      β j l ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X)) :
    LinearIndependent ℤ (fun p : Σ j : Fin d, Fin (m j) ↦ c p.1 * β p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  let v : Fin d → ℝ := fun j ↦ ∑ l : Fin (m j), (g ⟨j, l⟩ : ℝ) * β j l
  have hv_mem : ∀ j : Fin d,
      v j ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' X) := by
    intro j
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    have hsmul : ((g ⟨j, l⟩ : ℤ) : ℝ) * β j l = (g ⟨j, l⟩ : ℚ) • β j l := by
      rw [Rat.smul_def, Rat.cast_intCast]
    rw [hsmul]
    exact Submodule.smul_mem _ (g ⟨j, l⟩ : ℚ) (hβ_mem j l)
  have hv_sum : ∑ j : Fin d, c j * v j = 0 := by
    rw [Fintype.sum_sigma] at hg
    have hg' : ∑ j : Fin d, c j * v j =
        ∑ j : Fin d, ∑ l : Fin (m j), g ⟨j, l⟩ • (c j * β j l) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [zsmul_eq_mul]
      ring
    rw [hg', hg]
  have hv_zero := hc v hv_mem hv_sum p.1
  have hj_zero : ∑ l : Fin (m p.1), g ⟨p.1, l⟩ • β p.1 l = 0 := by
    simpa only [v, zsmul_eq_mul] using hv_zero
  exact Fintype.linearIndependent_iff.mp (hβ_ind p.1) (fun l ↦ g ⟨p.1, l⟩) hj_zero p.2

end CramerWoldDirection

/-! ### 5. Counterexample witnesses for subset and countable $\mathbb{Z}$-bases -/

section DiscrepancyWitnesses

/-- For `S = {0, 2, 3} ⊆ ℝ`, no subset `B ⊆ S` is simultaneously $\mathbb{Z}$-linearly independent
and spans `Submodule.span ℤ S` (`= ℤ`). -/
theorem not_exists_zBasis_subset_two_three :
    ¬ ∃ B ⊆ ({(0 : ℝ), 2, 3} : Set ℝ),
      LinearIndepOn ℤ id B ∧
        Submodule.span ℤ B = Submodule.span ℤ ({(0 : ℝ), 2, 3} : Set ℝ) := by
  rintro ⟨B, hBS, hInd, hSpan⟩
  have h0B : (0 : ℝ) ∉ B := fun h0 ↦ hInd.ne_zero h0 rfl
  have hnot23 : ¬ ((2 : ℝ) ∈ B ∧ (3 : ℝ) ∈ B) := by
    rintro ⟨h2, h3⟩
    let x₂ : B := ⟨2, h2⟩
    let x₃ : B := ⟨3, h3⟩
    have hne : x₂ ≠ x₃ := fun h ↦ by
      have hval : (2 : ℝ) = 3 := congrArg Subtype.val h
      norm_num at hval
    let f : B →₀ ℤ := Finsupp.single x₂ 3 - Finsupp.single x₃ 2
    have hf0 : Finsupp.linearCombination ℤ (fun x : B ↦ (x : ℝ)) f = 0 := by
      simp only [f, map_sub, Finsupp.linearCombination_single, x₂, x₃, zsmul_eq_mul]
      norm_num
    have hf_eq : f = 0 := hInd hf0
    have hfx₂ : f x₂ = 0 := by rw [hf_eq]; rfl
    classical
    dsimp only [f] at hfx₂
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right hne.symm, sub_zero] at hfx₂
    omega
  have h1_mem : (1 : ℝ) ∈ Submodule.span ℤ B := by
    rw [hSpan]
    have h2_mem : (2 : ℝ) ∈ Submodule.span ℤ ({(0 : ℝ), 2, 3} : Set ℝ) :=
      Submodule.subset_span (by simp)
    have h3_mem : (3 : ℝ) ∈ Submodule.span ℤ ({(0 : ℝ), 2, 3} : Set ℝ) :=
      Submodule.subset_span (by simp)
    have h1_eq : (1 : ℝ) = (3 : ℝ) - (2 : ℝ) := by norm_num
    rw [h1_eq]
    exact Submodule.sub_mem _ h3_mem h2_mem
  by_cases h3B : (3 : ℝ) ∈ B
  · have h2notB : (2 : ℝ) ∉ B := fun h2B ↦ hnot23 ⟨h2B, h3B⟩
    have hBsub3 : B ⊆ {(3 : ℝ)} := by
      intro x hx
      rcases hBS hx with rfl | rfl | rfl
      · exact (h0B hx).elim
      · exact (h2notB hx).elim
      · exact Set.mem_singleton 3
    have h1_span3 : (1 : ℝ) ∈ Submodule.span ℤ ({(3 : ℝ)} : Set ℝ) :=
      Submodule.span_mono hBsub3 h1_mem
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h1_span3
    rw [zsmul_eq_mul] at hz
    have hz_int : z * 3 = 1 := by exact_mod_cast hz
    omega
  · have hBsub2 : B ⊆ {(2 : ℝ)} := by
      intro x hx
      rcases hBS hx with rfl | rfl | rfl
      · exact (h0B hx).elim
      · exact Set.mem_singleton 2
      · exact (h3B hx).elim
    have h1_span2 : (1 : ℝ) ∈ Submodule.span ℤ ({(2 : ℝ)} : Set ℝ) :=
      Submodule.span_mono hBsub2 h1_mem
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp h1_span2
    rw [zsmul_eq_mul] at hz
    have hz_int : z * 2 = 1 := by exact_mod_cast hz
    omega

/-- The dyadic support `D = {2^{-(k+1)} | k ∈ ℕ} ⊆ ℝ` is countable and distinct from `{0}`, yet its
$\mathbb{Z}$-span `Submodule.span ℤ D` is not a free $\mathbb{Z}$-module and admits no
$\mathbb{Z}$-linearly independent generating family in `ℝ`. -/
theorem not_exists_zBasis_dyadic_support :
    let D : Set ℝ := Set.range (fun k : ℕ ↦ ((2 : ℝ) ^ (k + 1))⁻¹)
    D.Countable ∧ D ≠ {0} ∧ ¬ Module.Free ℤ (Submodule.span ℤ D) ∧
      ¬ ∃ (ι : Type) (b : ι → ℝ),
        LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = Submodule.span ℤ D := by
  intro D
  have hD_cnt : D.Countable := Set.countable_range _
  have hhalf_mem_D : ((2 : ℝ)⁻¹ : ℝ) ∈ D := ⟨0, by simp⟩
  have hD_ne_zero : D ≠ {0} := by
    intro hEq
    have h0 : ((2 : ℝ)⁻¹ : ℝ) = 0 := Set.mem_singleton_iff.mp (hEq ▸ hhalf_mem_D)
    norm_num at h0
  let M : Submodule ℤ ℝ := Submodule.span ℤ D
  have hhalf_closed : ∀ x ∈ M, (2 : ℝ)⁻¹ * x ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      have hpow : (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        rw [pow_succ' (2 : ℝ) (k + 1), mul_inv]
      rw [hpow]
      exact Submodule.subset_span ⟨k + 1, rfl⟩
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem M
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem M ih₁ ih₂
    | smul z y _ ih =>
      rw [zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul]
      exact Submodule.smul_mem M z ih
  let m₀ : M := ⟨(2 : ℝ)⁻¹, Submodule.subset_span hhalf_mem_D⟩
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    have hval : ((2 : ℝ)⁻¹ : ℝ) = 0 := congrArg Subtype.val h0
    norm_num at hval
  have hdiv_pow : ∀ n : ℕ, ∃ m : M, ((2 : ℤ) ^ n) • m = m₀ := by
    intro n
    induction n with
    | zero => exact ⟨m₀, by simp⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      let m' : M := ⟨(2 : ℝ)⁻¹ * (m : ℝ), hhalf_closed (m : ℝ) m.2⟩
      have h2m' : (2 : ℤ) • m' = m := by
        ext
        change (2 : ℤ) • ((2 : ℝ)⁻¹ * (m : ℝ)) = (m : ℝ)
        rw [zsmul_eq_mul]
        ring
      refine ⟨m', ?_⟩
      rw [pow_succ, mul_smul, h2m', hm]
  have hnot_free : ¬ Module.Free ℤ M := by
    intro hFree
    let B := Module.Free.chooseBasis ℤ M
    have hrepr_ne : B.repr m₀ ≠ 0 := fun h0 ↦ hm₀_ne (B.repr.map_eq_zero_iff.mp h0)
    have hex_i : ∃ i, B.repr m₀ i ≠ 0 := by
      by_contra! hall
      exact hrepr_ne (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex_i
    let k : ℕ := (B.repr m₀ i).natAbs
    have hk_pos : 0 < k := Int.natAbs_pos.mpr hi
    obtain ⟨m, hm⟩ := hdiv_pow k
    have hcoord : ((2 : ℤ) ^ k) * B.repr m i = B.repr m₀ i := by
      have hmap := congrArg (fun x ↦ B.repr x i) hm
      simpa only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hmap
    have hnat : 2 ^ k * (B.repr m i).natAbs = k := by
      have h := congrArg Int.natAbs hcoord
      rw [Int.natAbs_mul, Int.natAbs_pow] at h
      exact h
    rcases Nat.eq_zero_or_pos (B.repr m i).natAbs with h0 | hpos
    · rw [h0, mul_zero] at hnat
      omega
    · have hle : 2 ^ k ≤ k := by
        calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
          _ ≤ 2 ^ k * (B.repr m i).natAbs := Nat.mul_le_mul_left _ hpos
          _ = k := hnat
      exact absurd hle (not_le_of_gt k.lt_two_pow_self)
  refine ⟨hD_cnt, hD_ne_zero, hnot_free, ?_⟩
  rintro ⟨ι, b, hb_ind, hb_span⟩
  let bSpan : Module.Basis ι ℤ (Submodule.span ℤ (Set.range b)) := Module.Basis.span hb_ind
  let bM : Module.Basis ι ℤ M := bSpan.map (LinearEquiv.ofEq _ _ hb_span)
  exact hnot_free (Module.Free.of_basis bM)

end DiscrepancyWitnesses

end Papers.arxiv_2210_12313
