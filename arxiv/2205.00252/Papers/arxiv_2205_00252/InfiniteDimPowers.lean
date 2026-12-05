module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00252.InfiniteDimLattice
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Infinite-Dimensional Invariant Subspaces of $(T^\dagger)^2$

This module formalizes under standard Lean axioms the modular coordinate-decay extraction
machinery, Baire category infinite-support extraction, and the sharp classification of
infinite-dimensional invariant subspaces for $(T^\dagger)^2$ of forward weighted shifts $T$ with
Yadav–Chatterjee weights (`IsYadavChatterjeeWeight`) or Nikolskii weights (`IsNikolskiiWeight`)
from Section 3 (Theorems 3.9–3.10) of `arXiv:2205.00252v1`. Theorems 3.11–3.12 (powers
$(T^\dagger)^3$ and joint $(T^\dagger)^2, (T^\dagger)^3$) are formalized in
`Papers.arxiv_2205_00252.InfiniteDimCubeJoint`.

## Main declarations

- `Papers.arxiv_2205_00252.closedBasisSpan`,
  `Papers.arxiv_2205_00252.mem_closedBasisSpan_iff`,
  `Papers.arxiv_2205_00252.residueProj`,
  `Papers.arxiv_2205_00252.mem_closedBasisSpan_residue_iff_residueProj_eq`,
  `Papers.arxiv_2205_00252.residueProj_basis`: closed basis-subset spans and residue
  projections.
- `Papers.arxiv_2205_00252.closedBasisSpan_residue_le_of_eventually_invt`,
  `Papers.arxiv_2205_00252.closedBasisSpan_residue_le_of_invt_adjoint_pow`: unified
  coordinate-decay residue extraction for any period $l \ge 1$ under Yadav–Chatterjee or
  Nikolskii weights.
- `Papers.arxiv_2205_00252.exists_infinite_support_of_not_finiteDimensional`,
  `Papers.arxiv_2205_00252.exists_infDim_residue_of_invt_residueProj`,
  `Papers.arxiv_2205_00252.eq_bot_or_eq_span_or_eq_closedBasisSpan_of_le_residue`: Baire
  category infinite-support extraction and modular residue structure.
- `Papers.arxiv_2205_00252.infDim_invt_adjoint_sq_iff_of_yadavChatterjee`,
  `Papers.arxiv_2205_00252.infDim_invt_adjoint_sq_iff_of_nikolskii`: sharp repaired `iff`
  characterizations corresponding to Theorems 3.9–3.10 under residue-projection invariance.
- `Papers.arxiv_2205_00252.donoghuePairSubspace`,
  `Papers.arxiv_2205_00252.donoghue_adjoint_sq_counterexample`: explicit Donoghue-shift
  counterexample containing no basis vectors $e_k$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 3, lines 802–1010):
- Theorem 3.9 (`\label{thm 3.9}`, lines 805–932):
  `infDim_invt_adjoint_sq_iff_of_yadavChatterjee`, `donoghue_adjoint_sq_counterexample`.
- Theorem 3.10 (`\label{thm 3.10}`, lines 941–1010):
  `infDim_invt_adjoint_sq_iff_of_nikolskii`, `donoghue_adjoint_sq_counterexample`.

## Formalization Notes

In `main.tex` (arXiv:2205.00252v1), Theorems 3.9–3.10 omit
invariance of $M$ under the modular coordinate projection `residueProj e 2 0`. On Donoghue's
shift $w_n = 2^{-n}$ (which satisfies both (3.1) and (3.4)), the closed span of
$\{w_{2i} e_{2i} + e_{2i+1} : i \in \mathbb{N}\}$ is proper, infinite-dimensional, and
$(T^\dagger)^2$-invariant, yet contains no basis vector $e_k$
(`donoghue_adjoint_sq_counterexample`). In Theorem 3.9 (line 914),
$x_{2K} = \sup_{i \ge 2J+1} |x_i|$ maximizes $|x_i|$ only over even indices, invalidating
$|x_{i+2K+1}/x_{2K}| \le 1$ when odd coordinates dominate. Adding `residueProj` invariance
repairs Theorems 3.9–3.10 to sharp `iff`s.
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct BigOperators

namespace Papers.arxiv_2205_00252

/-! ### 1. Closed Basis Spans and Modular Residue Projections -/

section ClosedBasisSpanAndProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Closed linear span $\overline{\mathrm{span}}\{e_i : i \in S\}$ of a subset `S : Set ℕ` of an
orthonormal Hilbert basis `e : HilbertBasis ℕ ℂ H`. -/
noncomputable def closedBasisSpan (e : HilbertBasis ℕ ℂ H) (S : Set ℕ) : ClosedSubmodule ℂ H :=
  ⟨(Submodule.span ℂ (e '' S)).topologicalClosure, Submodule.isClosed_topologicalClosure _⟩

lemma closedBasisSpan_def (e : HilbertBasis ℕ ℂ H) (S : Set ℕ) :
    closedBasisSpan e S =
      ⟨(Submodule.span ℂ (e '' S)).topologicalClosure,
        Submodule.isClosed_topologicalClosure _⟩ := by rfl

theorem basis_mem_closedBasisSpan (e : HilbertBasis ℕ ℂ H) {S : Set ℕ} {k : ℕ} (hk : k ∈ S) :
    e k ∈ closedBasisSpan e S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

theorem closedBasisSpan_mono (e : HilbertBasis ℕ ℂ H) {S T : Set ℕ} (hST : S ⊆ T) :
    closedBasisSpan e S ≤ closedBasisSpan e T :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono hST))

private lemma basis_mem_orthogonal_closedBasisSpan (e : HilbertBasis ℕ ℂ H) {S : Set ℕ} {i : ℕ}
    (hi : i ∉ S) : e i ∈ (closedBasisSpan e S)ᗮ := by
  rw [ClosedSubmodule.mem_orthogonal]
  let Z : Set H := {y : H | ⟪y, e i⟫_ℂ = 0}
  have hZ : IsClosed Z := isClosed_singleton.preimage (continuous_id.inner continuous_const)
  have hsub : (Submodule.span ℂ (e '' S) : Set H) ⊆ Z := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨j, hjS, rfl⟩ := hz; exact e.orthonormal.2 fun hji ↦ hi (hji ▸ hjS)
    | zero => exact inner_zero_left _
    | add u v _ _ ihu ihv => change ⟪u + v, e i⟫_ℂ = 0; rw [inner_add_left, ihu, ihv, add_zero]
    | smul c u _ ihu => change ⟪c • u, e i⟫_ℂ = 0; rw [inner_smul_left, ihu, mul_zero]
  exact fun y hy ↦ closure_minimal hsub hZ hy

private lemma inner_eq_zero_of_mem_closedBasisSpan (e : HilbertBasis ℕ ℂ H) {S : Set ℕ} {i : ℕ}
    (hi : i ∉ S) {x : H} (hx : x ∈ closedBasisSpan e S) : ⟪e i, x⟫_ℂ = 0 := by
  rw [← inner_conj_symm,
    (ClosedSubmodule.mem_orthogonal _ _).mp (basis_mem_orthogonal_closedBasisSpan e hi) x hx,
    map_zero]

theorem closedBasisSpan_union (e : HilbertBasis ℕ ℂ H) (S T : Set ℕ) :
    closedBasisSpan e (S ∪ T) = closedBasisSpan e S ⊔ closedBasisSpan e T := by
  refine le_antisymm ?_
    (sup_le (closedBasisSpan_mono e Set.subset_union_left)
      (closedBasisSpan_mono e Set.subset_union_right))
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (closedBasisSpan e S ⊔ closedBasisSpan e T).isClosed
  rintro _ ⟨k, hk | hk, rfl⟩
  · exact le_sup_left (a := closedBasisSpan e S) (b := closedBasisSpan e T)
      (basis_mem_closedBasisSpan e hk)
  · exact le_sup_right (a := closedBasisSpan e S) (b := closedBasisSpan e T)
      (basis_mem_closedBasisSpan e hk)

theorem not_finiteDimensional_closedBasisSpan_of_infinite (e : HilbertBasis ℕ ℂ H) {S : Set ℕ}
    (hS : S.Infinite) : ¬ FiniteDimensional ℂ (closedBasisSpan e S) := by
  intro hfd
  obtain ⟨F, hFS, hcard⟩ := hS.exists_subset_card_eq (Module.finrank ℂ (closedBasisSpan e S) + 1)
  let v : F → closedBasisSpan e S := fun i ↦ ⟨e i.1, basis_mem_closedBasisSpan e (hFS i.2)⟩
  have hv_li : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (closedBasisSpan e S).toSubmodule.subtype
      (e.orthonormal.linearIndependent.comp (fun i : F ↦ (i : ℕ)) Subtype.coe_injective)
  have hle := hv_li.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at hle; omega

section CompleteSpan

variable [CompleteSpace H]

/-- Orthogonality characterization of `closedBasisSpan e S`: `x ∈ closedBasisSpan e S` iff
`⟪e i, x⟫_ℂ = 0` for all `i ∉ S`. -/
theorem mem_closedBasisSpan_iff (e : HilbertBasis ℕ ℂ H) (S : Set ℕ) (x : H) :
    x ∈ closedBasisSpan e S ↔ ∀ i : ℕ, i ∉ S → ⟪e i, x⟫_ℂ = 0 := by
  refine ⟨fun hx i hi ↦ inner_eq_zero_of_mem_closedBasisSpan e hi hx, fun hx ↦ ?_⟩
  let P := (closedBasisSpan e S).proj
  have hdiff : x - P x = 0 := by
    apply e.repr.injective; rw [map_zero]; ext i; rw [e.repr_apply_apply]
    change ⟪e i, x - P x⟫_ℂ = 0
    by_cases hi : i ∈ S
    · exact (ClosedSubmodule.mem_orthogonal _ _).mp
        ((closedBasisSpan e S).toSubmodule.sub_starProjection_mem_orthogonal x) (e i)
        (basis_mem_closedBasisSpan e hi)
    · have hPi : ⟪e i, P x⟫_ℂ = 0 := by
        rw [← inner_conj_symm,
          (ClosedSubmodule.mem_orthogonal _ _).mp (basis_mem_orthogonal_closedBasisSpan e hi)
            (P x) ((closedBasisSpan e S).proj_apply_mem x), map_zero]
      rw [inner_sub_right, hx i hi, hPi, sub_zero]
  rw [sub_eq_zero.mp hdiff]; exact (closedBasisSpan e S).proj_apply_mem x

@[simp, grind =] theorem basis_mem_closedBasisSpan_iff (e : HilbertBasis ℕ ℂ H) (S : Set ℕ)
    (k : ℕ) : e k ∈ closedBasisSpan e S ↔ k ∈ S := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ basis_mem_closedBasisSpan e hk⟩
  by_contra hnot
  exact e.orthonormal.ne_zero k
    (inner_self_eq_zero.mp ((mem_closedBasisSpan_iff e S (e k)).mp hk k hnot))

@[simp] theorem closedBasisSpan_empty (e : HilbertBasis ℕ ℂ H) :
    closedBasisSpan e ∅ = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [ClosedSubmodule.mem_bot]; apply e.repr.injective; rw [map_zero]; ext i
  rw [e.repr_apply_apply]; exact (mem_closedBasisSpan_iff e ∅ x).mp hx i (Set.notMem_empty i)

@[simp] theorem closedBasisSpan_univ (e : HilbertBasis ℕ ℂ H) :
    closedBasisSpan e Set.univ = ⊤ :=
  le_antisymm le_top fun x _ ↦
    (mem_closedBasisSpan_iff e Set.univ x).mpr fun i hi ↦ absurd (Set.mem_univ i) hi

theorem closedBasisSpan_eq_tailSubspace (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    closedBasisSpan e {i : ℕ | n ≤ i} = tailSubspace e n := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_closedBasisSpan_iff, mem_tailSubspace_iff]
  exact ⟨fun h i hi ↦ h i (not_le.mpr hi), fun h i hi ↦ h i (not_le.mp hi)⟩

theorem closedBasisSpan_eq_initialClosedSubspace (e : HilbertBasis ℕ ℂ H) (k : ℕ) :
    closedBasisSpan e {i : ℕ | i ≤ k} = initialClosedSubspace e k := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_closedBasisSpan_iff, mem_initialClosedSubspace_iff, mem_initialSubspace_iff]
  exact ⟨fun h n hkn ↦ h n (not_le.mpr hkn), fun h n hn ↦ h n (not_le.mp hn)⟩

theorem closedBasisSpan_ne_top_of_exists_notMem (e : HilbertBasis ℕ ℂ H) {S : Set ℕ}
    (h : ∃ k : ℕ, k ∉ S) : closedBasisSpan e S ≠ ⊤ := by
  obtain ⟨k, hk⟩ := h
  exact fun htop ↦ hk ((basis_mem_closedBasisSpan_iff e S k).mp (htop.symm ▸ trivial))

/-- Any `closedBasisSpan e S` whose index set `S` is backward-closed under subtracting `l` is
invariant under `((forwardWeightedShift e w hw)†) ^ l`. -/
theorem adjoint_pow_mem_closedBasisSpan_of_invariant (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsPosBoundedWeight w) {l : ℕ} {S : Set ℕ} (hS : ∀ k ∈ S, l ≤ k → k - l ∈ S)
    {x : H} (hx : x ∈ closedBasisSpan e S) :
    (((forwardWeightedShift e w hw)†) ^ l) x ∈ closedBasisSpan e S := by
  rw [mem_closedBasisSpan_iff] at hx ⊢
  intro i hi; rw [inner_basis_adjoint_forwardWeightedShift_pow]
  have hil : i + l ∉ S := fun hmem ↦ hi (by simpa using hS (i + l) hmem (Nat.le_add_left l i))
  rw [hx (i + l) hil, mul_zero]

/-- Orthogonal projection onto the closed span of basis vectors whose indices satisfy
`i % l = r`. -/
noncomputable def residueProj (e : HilbertBasis ℕ ℂ H) (l r : ℕ) : H →L[ℂ] H :=
  (closedBasisSpan e {i : ℕ | i % l = r}).proj

lemma residueProj_def (e : HilbertBasis ℕ ℂ H) (l r : ℕ) :
    residueProj e l r = (closedBasisSpan e {i : ℕ | i % l = r}).proj := by rfl

@[simp] theorem residueProj_mem (e : HilbertBasis ℕ ℂ H) (l r : ℕ) (x : H) :
    residueProj e l r x ∈ closedBasisSpan e {i : ℕ | i % l = r} :=
  (closedBasisSpan e {i : ℕ | i % l = r}).proj_apply_mem x

@[simp] theorem residueProj_apply_eq_self_iff (e : HilbertBasis ℕ ℂ H) (l r : ℕ)
    (x : H) : residueProj e l r x = x ↔ x ∈ closedBasisSpan e {i : ℕ | i % l = r} :=
  (closedBasisSpan e {i : ℕ | i % l = r}).proj_apply_eq_self_iff

theorem mem_closedBasisSpan_residue_iff_residueProj_eq (e : HilbertBasis ℕ ℂ H) (l r : ℕ)
    (x : H) : x ∈ closedBasisSpan e {i : ℕ | i % l = r} ↔ residueProj e l r x = x :=
  (residueProj_apply_eq_self_iff e l r x).symm

@[simp, grind =] theorem inner_basis_residueProj (e : HilbertBasis ℕ ℂ H) (l r i : ℕ) (x : H) :
    ⟪e i, residueProj e l r x⟫_ℂ = if i % l = r then ⟪e i, x⟫_ℂ else 0 := by
  split_ifs with hmod
  · rw [residueProj_def, ← ClosedSubmodule.inner_proj_left_eq_right,
      (ClosedSubmodule.proj_apply_eq_self_iff _).mpr (basis_mem_closedBasisSpan e hmod)]
  · exact (mem_closedBasisSpan_iff e {j : ℕ | j % l = r} _).mp (residueProj_mem e l r x) i hmod

@[simp, grind =] theorem residueProj_basis (e : HilbertBasis ℕ ℂ H) (l r i : ℕ) :
    residueProj e l r (e i) = if i % l = r then e i else 0 := by
  split_ifs with hmod
  · exact (residueProj_apply_eq_self_iff e l r (e i)).mpr (basis_mem_closedBasisSpan e hmod)
  · rw [residueProj_def, ClosedSubmodule.proj_apply_eq_zero_iff]
    exact basis_mem_orthogonal_closedBasisSpan e hmod

theorem residueProj_closedBasisSpan_mem (e : HilbertBasis ℕ ℂ H) (l r : ℕ) (S : Set ℕ)
    {x : H} (hx : x ∈ closedBasisSpan e S) :
    residueProj e l r x ∈ closedBasisSpan e S := by
  rw [mem_closedBasisSpan_iff] at hx ⊢
  intro i hi; rw [inner_basis_residueProj]
  split_ifs
  · exact hx i hi
  · rfl

theorem sum_residueProj (e : HilbertBasis ℕ ℂ H) {l : ℕ} (hl : 1 ≤ l) (x : H) :
    ∑ r ∈ Finset.range l, residueProj e l r x = x := by
  apply e.repr.injective; ext i
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_sum, Finset.sum_eq_single (i % l)]
  · rw [inner_basis_residueProj]; simp
  · intro r _ hne; rw [inner_basis_residueProj]; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt i hl)) hnot

end CompleteSpan

end ClosedBasisSpanAndProj

/-! ### 2. Unified Coordinate-Decay Residue Extraction -/

section CoordinateDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma range_mul_add_eq_mod {l t : ℕ} (ht : t < l) :
    (Set.range fun i : ℕ ↦ l * i + t) = {i : ℕ | i % l = t} := by
  ext i; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hi ↦ ⟨i / l, by have := Nat.div_add_mod i l; omega⟩⟩
  rintro ⟨j, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

private lemma infinite_mod_set {l r : ℕ} (hr : r < l) : {i : ℕ | i % l = r}.Infinite := by
  rw [← range_mul_add_eq_mod hr]
  exact Set.infinite_range_of_injective fun a b hab ↦
    mul_left_cancel₀ (by omega) (by omega : l * a = l * b)

private lemma finiteDimensional_closedBasisSpan_mod_le (e : HilbertBasis ℕ ℂ H) (l r n : ℕ) :
    FiniteDimensional ℂ (closedBasisSpan e {l * i + r | (i : ℕ) (_ : i ≤ n)}) := by
  have hle : (closedBasisSpan e {l * i + r | (i : ℕ) (_ : i ≤ n)}).toSubmodule ≤
      initialSubspace e (l * n + r) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_initialSubspace e (l * n + r))
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact basis_mem_initialSubspace e (by nlinarith)
  exact Submodule.finiteDimensional_of_le hle

private lemma prod_Ico_shift (f : ℕ → ℝ) (t a b : ℕ) :
    ∏ i ∈ Finset.Ico (t + a) (t + b), f i = ∏ j ∈ Finset.Ico a b, f (t + j) := by
  have himg : Finset.Ico (t + a) (t + b) = (Finset.Ico a b).image (t + ·) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - t, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨j, ⟨h1, h2⟩, hk⟩ ↦ by omega⟩
  rw [himg, Finset.prod_image (fun x _ y _ hxy ↦ by omega)]

private lemma weightProd_shift_eq (w : ℕ → ℝ) (t a b : ℕ) :
    weightProd (fun j ↦ w (t + j)) a b = weightProd w (t + a) (t + b) := by
  rw [weightProd_def, weightProd_def, prod_Ico_shift]

private lemma inner_basis_sub_residue_truncation (e : HilbertBasis ℕ ℂ H)
    {l r : ℕ} (d : ℕ) (hr : r < l) (y : H)
    (hy_res : ∀ j : ℕ, j % l ≠ r → ⟪e j, y⟫_ℂ = 0) (i : ℕ) :
    ⟪e i, y - ∑ j ∈ Finset.range d, ⟪e (l * j + r), y⟫_ℂ • e (l * j + r)⟫_ℂ =
      if i % l = r ∧ d ≤ i / l then ⟪e i, y⟫_ℂ else 0 := by
  have he_self : ∀ k : ℕ, ⟪e k, e k⟫_ℂ = 1 := fun k ↦ by
    rw [orthonormal_iff_ite.mp e.orthonormal k k]; simp
  have hsum_i : ⟪e i, ∑ j ∈ Finset.range d, ⟪e (l * j + r), y⟫_ℂ • e (l * j + r)⟫_ℂ =
      if i % l = r ∧ i / l < d then ⟪e i, y⟫_ℂ else 0 := by
    rw [inner_sum]; split_ifs with hcond
    · obtain ⟨himod, hid⟩ := hcond
      have hi_eq : i = l * (i / l) + r := by have := Nat.div_add_mod i l; omega
      rw [Finset.sum_eq_single (i / l)]
      · rw [inner_smul_right, ← hi_eq, he_self, mul_one]
      · intro k _ hki
        have hne : i ≠ l * k + r := fun h ↦
          hki (mul_left_cancel₀ (by omega) (by omega : l * (i / l) = l * k)).symm
        rw [inner_smul_right, e.orthonormal.2 hne, mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hid) hnot
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ l * j + r := fun heq ↦ by
        have hjmod : i % l = r := by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        have := Nat.div_add_mod i l
        have hjdiv : i / l = j := mul_left_cancel₀ (by omega) (by omega : l * (i / l) = l * j)
        exact hcond ⟨hjmod, hjdiv ▸ Finset.mem_range.mp hj⟩
      rw [inner_smul_right, e.orthonormal.2 hne, mul_zero]
  rw [inner_sub_right, hsum_i]
  by_cases himod : i % l = r
  · by_cases hid : d ≤ i / l
    · simp only [himod, hid, and_self, not_lt.mpr hid, and_false, ↓reduceIte, sub_zero]
    · simp only [himod, hid, not_le.mp hid, and_true, and_false, ↓reduceIte, sub_self]
  · simp only [himod, false_and, ↓reduceIte, hy_res i himod, sub_zero]

private lemma exists_max_norm_inner_ge (e : HilbertBasis ℕ ℂ H) {x : H} {f : ℕ → ℕ}
    (hf : StrictMono f) (hinf : {p : ℕ | ⟪e (f p), x⟫_ℂ ≠ 0}.Infinite) (J : ℕ) :
    ∃ P : ℕ, J ≤ P ∧ ⟪e (f P), x⟫_ℂ ≠ 0 ∧
      ∀ p : ℕ, P ≤ p → ‖⟪e (f p), x⟫_ℂ‖ ≤ ‖⟪e (f P), x⟫_ℂ‖ := by
  obtain ⟨p₀, hp₀_ne, hp₀_gt⟩ := hinf.exists_gt J
  set c : ℝ := ‖⟪e (f p₀), x⟫_ℂ‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hp₀_ne
  have hparseval : Summable (fun n : ℕ ↦ ‖⟪e n, x⟫_ℂ‖ ^ 2) :=
    ((InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 x).1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (hparseval.tendsto_atTop_zero.comp hf.tendsto_atTop) (c ^ 2) (sq_pos_of_pos hc_pos))
  let N : ℕ := max (p₀ + 1) N₀
  have hp₀_mem : p₀ ∈ Finset.Ico J N :=
    Finset.mem_Ico.mpr ⟨hp₀_gt.le, lt_of_lt_of_le (Nat.lt_succ_self p₀) (le_max_left _ _)⟩
  obtain ⟨P, hP_mem, hP_max⟩ :=
    Finset.exists_max_image (Finset.Ico J N) (fun p ↦ ‖⟪e (f p), x⟫_ℂ‖) ⟨p₀, hp₀_mem⟩
  have hJP : J ≤ P := (Finset.mem_Ico.mp hP_mem).1
  have hc_le : c ≤ ‖⟪e (f P), x⟫_ℂ‖ := hP_max p₀ hp₀_mem
  refine ⟨P, hJP, norm_pos_iff.mp (lt_of_lt_of_le hc_pos hc_le), fun p hpP ↦ ?_⟩
  by_cases hpN : p < N
  · exact hP_max p (Finset.mem_Ico.mpr ⟨hJP.trans hpP, hpN⟩)
  · have hdist := hN₀ p (le_trans (le_max_right _ _) (not_lt.mp hpN))
    simp only [Function.comp_apply] at hdist
    rw [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)] at hdist
    have hlt_c : ‖⟪e (f p), x⟫_ℂ‖ < c := by by_contra! hge; nlinarith
    exact hlt_c.le.trans hc_le

private lemma weightProd_shift_div_le_of_yc {w : ℕ → ℝ} (hw : IsYadavChatterjeeWeight w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      Summable (fun k ↦ (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2) ∧
      (∑' k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2) ≤ C * (w n) ^ 2 := by
  obtain ⟨_, δ, hδ⟩ := (isYadavChatterjeeWeight_iff w).mp hw
  obtain ⟨μ, _, hμ⟩ := hw.isPosBoundedWeight.exists_upperBound
  refine ⟨max δ 0 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2), by positivity, fun n hn ↦ ?_⟩
  have h1 := hδ 2 n le_rfl hn
  have h0n : weightProd w 0 n * w n = (w 0 * w 1) * weightProd w 2 (n + 1) := by
    rw [← weightProd_succ_right w (Nat.zero_le n), weightProd_succ_left w (by omega),
      weightProd_succ_left w (by omega), mul_assoc]
  have hbound : ∀ k, (weightProd w (k + 1) (k + 1 + n) / weightProd w 0 n) ^ 2 ≤
      ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
        (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 := fun k ↦ by
    have hk : weightProd w (k + 1) (k + 1 + n) * w (k + n + 1) =
        w (k + 1) * weightProd w (k + 2) (k + n + 1) * w (k + n + 1) := by
      rw [show k + 1 + n = k + n + 1 by omega, weightProd_succ_left w (by omega)]
    rw [mul_right_cancel₀ (hw.pos (k + n + 1)).ne' hk, eq_div_of_mul_eq (hw.pos n).ne' h0n]
    have hsq : (w (k + 1)) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (hw.pos _).le (hμ (k + 1)) 2
    have heq : ((w (k + 1) * weightProd w (k + 2) (k + n + 1)) /
        (w 0 * w 1 * weightProd w 2 (n + 1) / w n)) ^ 2 =
        ((w n) ^ 2 * (w (k + 1)) ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
          (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2 := by
      field_simp [(hw.pos 0).ne', (hw.pos 1).ne', (hw.pos n).ne',
        weightProd_ne_zero hw.pos 2 (n + 1)]
    rw [heq]; gcongr
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbound (h1.1.mul_left _)
  refine ⟨hsumm, (hsumm.tsum_le_tsum hbound (h1.1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  calc ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) *
          ∑' k, (weightProd w (k + 2) (k + n + 1) / weightProd w 2 (n + 1)) ^ 2
      ≤ ((w n) ^ 2 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) * max δ 0 := by
        gcongr; exact h1.2.trans (le_max_left δ 0)
    _ = (max δ 0 * μ ^ 2 / ((w 0) ^ 2 * (w 1) ^ 2)) * (w n) ^ 2 := by ring

private lemma weightProd_shift_div_le_of_nik {w : ℕ → ℝ} (hw : IsNikolskiiWeight w)
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (weightProd w (s + 1) (s + 1 + n) / weightProd w 0 n) ^ 2 ≤ (w (s + n) / w 0) ^ 2 := by
  have hsplit : weightProd w (s + 1) (s + 1 + n) =
      weightProd w (s + 1) (s + n) * w (s + n) := by
    rw [show s + 1 + n = (s + n) + 1 by omega]; exact weightProd_succ_right w (by omega)
  have hratio : weightProd w (s + 1) (s + n) / weightProd w 1 n ≤ 1 := by
    rw [weightProd_def, weightProd_def, prod_Ico_shift, ← Finset.prod_div_distrib]
    exact Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (hw.pos _).le (hw.pos _).le) fun i _ ↦
      div_le_one_of_le₀ (hw.antitone (Nat.le_add_left i s)) (hw.pos i).le
  refine pow_le_pow_left₀ (div_nonneg (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _)
    (weightProd_nonneg (fun j ↦ (hw.pos j).le) _ _)) ?_ 2
  rw [hsplit, weightProd_succ_left w hn, mul_comm (w 0), ← div_mul_div_comm]
  calc (weightProd w (s + 1) (s + n) / weightProd w 1 n) * (w (s + n) / w 0)
      ≤ 1 * (w (s + n) / w 0) := by gcongr; exact div_nonneg (hw.pos _).le (hw.pos _).le
    _ = w (s + n) / w 0 := one_mul _

private lemma mod_eq_iff_dvd_shift {l r q s : ℕ} (hr : r < l) :
    (l * q + r + (s + 1)) % l = r ↔ l ∣ (s + 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have hmod : (r + (s + 1) % l) % l = r := by
      calc (r + (s + 1) % l) % l = (r + (s + 1)) % l := by simp [Nat.add_mod]
        _ = (l * q + (r + (s + 1))) % l := by rw [Nat.mul_add_mod]
        _ = (l * q + r + (s + 1)) % l := by rw [Nat.add_assoc]
        _ = r := h
    have hlt : (s + 1) % l < l := Nat.mod_lt _ (by omega)
    by_cases hsum : r + (s + 1) % l < l
    · rw [Nat.mod_eq_of_lt hsum] at hmod; exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [Nat.mod_eq_sub_mod (not_lt.mp hsum), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [hk, show l * q + r + l * k = l * (q + k) + r by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hr

private lemma exists_residue_tail_bound {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    {l r q : ℕ} (hl : 1 ≤ l) (ε : ℝ) (hε : 0 < ε) :
    let target := l * q + r
    let w' : ℕ → ℝ := fun j ↦ w (target + j)
    ∃ J ≥ q + 2, ∀ P ≥ J,
      ∃ S : ℝ, Summable (fun s : ℕ ↦ (weightProd w' (s + 1) (s + 1 + l * (P - q)) /
        weightProd w' 0 (l * (P - q))) ^ 2) ∧
      (∑' s : ℕ, (weightProd w' (s + 1) (s + 1 + l * (P - q)) /
        weightProd w' 0 (l * (P - q))) ^ 2) ≤ S ∧ S < ε := by
  intro target w'
  have hsumm_w : Summable (fun j ↦ (w j) ^ 2) :=
    hw_class.elim (fun h ↦ h.summable_sq) (fun h ↦ h.summable_sq)
  have hNP_le : ∀ N P : ℕ, N ≤ P → N ≤ l * P + r := fun N P hNP ↦ by nlinarith
  rcases hw_class with hyc | hnik
  · obtain ⟨C, hC_nonneg, hC⟩ := weightProd_shift_div_le_of_yc (hyc.shift target)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
      (by simpa using (tendsto_const_nhds (x := C)).mul hsumm_w.tendsto_atTop_zero :
        Tendsto (fun n : ℕ ↦ C * (w n) ^ 2) atTop (𝓝 0)) ε hε)
    refine ⟨max (q + 2) N, le_max_left _ _, fun P hP ↦ ?_⟩
    have hPq : 2 ≤ P - q := by have := hP.trans' (le_max_left _ _); omega
    have hc := hC (l * (P - q)) (by nlinarith)
    have hidx_eq : target + l * (P - q) = l * P + r := by
      dsimp only [target]
      rw [show l * q + r + l * (P - q) = l * (q + (P - q)) + r by ring,
        Nat.add_sub_cancel' (by omega)]
    refine ⟨C * (w (l * P + r)) ^ 2, hc.1, by simpa only [w', hidx_eq] using hc.2, ?_⟩
    have hd := hN (l * P + r) (hNP_le N P (le_trans (le_max_right _ _) hP))
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hC_nonneg (sq_nonneg _))] at hd
  · have hnik' := hnik.shift target
    have htend_tail : Tendsto (fun M : ℕ ↦ ∑' s : ℕ, (w (M + s)) ^ 2 / (w target) ^ 2)
        atTop (𝓝 0) := by
      have hdiv := (tendsto_sum_nat_add (fun i ↦ (w i) ^ 2)).div_const ((w target) ^ 2)
      rw [zero_div] at hdiv; exact hdiv.congr fun M ↦ by simp only [add_comm M, tsum_div_const]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend_tail ε hε)
    refine ⟨max (q + 2) N, le_max_left _ _, fun P hP ↦ ?_⟩
    have hPq : 2 ≤ P - q := by have := hP.trans' (le_max_left _ _); omega
    have hterm : ∀ s : ℕ,
        (weightProd w' (s + 1) (s + 1 + l * (P - q)) / weightProd w' 0 (l * (P - q))) ^ 2 ≤
          (w (l * P + r + s)) ^ 2 / (w target) ^ 2 := fun s ↦ by
      have hle := weightProd_shift_div_le_of_nik hnik' (n := l * (P - q)) (by nlinarith) s
      have hidx : target + (s + l * (P - q)) = l * P + r + s := by
        dsimp only [target]
        rw [show l * q + r + (s + l * (P - q)) = l * (q + (P - q)) + r + s by ring,
          Nat.add_sub_cancel' (by omega)]
      simpa only [w', add_zero, hidx, div_pow] using hle
    have hsumm_rhs : Summable (fun s : ℕ ↦ (w (l * P + r + s)) ^ 2 / (w target) ^ 2) :=
      ((summable_nat_add_iff (l * P + r)).mpr hsumm_w).div_const ((w target) ^ 2) |>.congr
        fun s ↦ by rw [add_comm (l * P + r) s]
    have hsumm_lhs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm hsumm_rhs
    refine ⟨∑' s : ℕ, (w (l * P + r + s)) ^ 2 / (w target) ^ 2, hsumm_lhs,
      hsumm_lhs.tsum_le_tsum hterm hsumm_rhs, ?_⟩
    have hd := hN (l * P + r) (hNP_le N P (le_trans (le_max_right _ _) hP))
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd

section CompletePowerExtraction

variable [CompleteSpace H]

private lemma eventually_residue_norm_bound (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {l r q : ℕ} (hl : 1 ≤ l) (hr : r < l)
    {x : H} (hx_res : x ∈ closedBasisSpan e {i : ℕ | i % l = r})
    (hx_inf : {i : ℕ | ⟪e i, x⟫_ℂ ≠ 0}.Infinite) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℕ, q + 2 ≤ P ∧ ⟪e (l * P + r), x⟫_ℂ ≠ 0 ∧
      let T := forwardWeightedShift e w hw
      let target := l * q + r
      let m := l * (P - q)
      let z := ((T†) ^ m) x -
        ∑ j ∈ Finset.range q, ⟪e (l * j + r), ((T†) ^ m) x⟫_ℂ • e (l * j + r)
      let u := (⟪e (l * P + r), x⟫_ℂ * (weightProd w target (l * P + r) : ℂ))⁻¹ • z
      ‖u - e target‖ ^ 2 < ε := by
  let T := forwardWeightedShift e w hw
  let target : ℕ := l * q + r
  let w' : ℕ → ℝ := fun j ↦ w (target + j)
  obtain ⟨J, hJq, hJ⟩ := exists_residue_tail_bound hw_class (r := r) (q := q) hl ε hε
  have hinf_p : {p : ℕ | ⟪e (l * p + r), x⟫_ℂ ≠ 0}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a ↦ ?_
    obtain ⟨i, hi_ne, hi_gt⟩ := hx_inf.exists_gt (l * a + r)
    have himod : i % l = r := by
      by_contra hnot
      exact hi_ne ((mem_closedBasisSpan_iff e {j : ℕ | j % l = r} x).mp hx_res i hnot)
    have hidiv : i = l * (i / l) + r := by have := Nat.div_add_mod i l; omega
    refine ⟨i / l, ?_, by nlinarith⟩
    change ⟪e (l * (i / l) + r), x⟫_ℂ ≠ 0; rwa [← hidiv]
  obtain ⟨P, hPJ, hP_ne, hP_max⟩ := exists_max_norm_inner_ge e
    (fun a b hab ↦ by nlinarith) hinf_p J
  obtain ⟨S, hsumm_w', hsum_le_S, hS_lt⟩ := hJ P hPJ
  refine ⟨P, hJq.trans hPJ, hP_ne, ?_⟩; dsimp only
  set m : ℕ := l * (P - q)
  set z : H := ((T†) ^ m) x -
    ∑ j ∈ Finset.range q, ⟪e (l * j + r), ((T†) ^ m) x⟫_ℂ • e (l * j + r)
  set u : H := (⟪e (l * P + r), x⟫_ℂ * (weightProd w target (l * P + r) : ℂ))⁻¹ • z
  have htm_eq : target + m = l * P + r := by
    dsimp only [target, m]
    rw [show l * q + r + l * (P - q) = l * (q + (P - q)) + r by ring,
      Nat.add_sub_cancel' (by omega)]
  have he_self : ∀ k : ℕ, ⟪e k, e k⟫_ℂ = 1 := fun k ↦ by
    rw [orthonormal_iff_ite.mp e.orthonormal k k]; simp
  have hcoord : ∀ i : ℕ, ⟪e i, u - e target⟫_ℂ =
      if target < i ∧ i % l = r then
        ((weightProd w' (i - target) (i - target + m) / weightProd w' 0 m : ℝ) : ℂ) *
          (⟪e (i + m), x⟫_ℂ / ⟪e (l * P + r), x⟫_ℂ)
      else 0 := fun i ↦ by
    have hden_ne : ⟪e (l * P + r), x⟫_ℂ * (weightProd w target (l * P + r) : ℂ) ≠ 0 :=
      mul_ne_zero hP_ne (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos _ _))
    have hy_res : ∀ j : ℕ, j % l ≠ r → ⟪e j, ((T†) ^ m) x⟫_ℂ = 0 := fun j hne ↦ by
      dsimp only [T]; rw [inner_basis_adjoint_forwardWeightedShift_pow]
      have hnot_mem : j + m ∉ {k : ℕ | k % l = r} := fun hmem ↦ by
        change (j + m) % l = r at hmem; dsimp only [m] at hmem
        rw [add_comm, Nat.mul_add_mod] at hmem; exact hne hmem
      rw [(mem_closedBasisSpan_iff e {k : ℕ | k % l = r} x).mp hx_res (j + m) hnot_mem, mul_zero]
    have hzi := inner_basis_sub_residue_truncation e q hr (((T†) ^ m) x) hy_res i
    change ⟪e i, z⟫_ℂ = _ at hzi; rw [inner_sub_right, inner_smul_right, hzi]
    by_cases himod : i % l = r
    · have hidiv : i = l * (i / l) + r := by have := Nat.div_add_mod i l; omega
      rcases lt_trichotomy i target with hlt | rfl | hgt
      · have hq : ¬ q ≤ i / l := by dsimp only [target] at hlt; nlinarith
        simp only [himod, hq, and_false, not_lt.mpr hlt.le, false_and, ↓reduceIte,
          mul_zero, e.orthonormal.2 hlt.ne, sub_zero]
      · have hq : q ≤ target / l := by
          dsimp only [target]
          rw [Nat.mul_add_div (by omega : 0 < l), Nat.div_eq_of_lt hr, add_zero]
        simp only [himod, hq, and_self, lt_irrefl, false_and, ↓reduceIte]
        dsimp only [T]
        rw [inner_basis_adjoint_forwardWeightedShift_pow, htm_eq, he_self target]
        field_simp [hden_ne]
        rw [div_self (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos _ _)), sub_self]
      · have hq : q ≤ i / l := by dsimp only [target] at hgt; nlinarith
        have hidx_i : target + (i - target + m) = i + m := by omega
        simp only [himod, hq, hgt, and_self, ↓reduceIte, e.orthonormal.2 hgt.ne', sub_zero]
        dsimp only [T, w']
        rw [inner_basis_adjoint_forwardWeightedShift_pow,
          weightProd_shift_eq, weightProd_shift_eq, add_zero, htm_eq, hidx_i,
          Nat.add_sub_of_le hgt.le, Complex.ofReal_div]
        field_simp [hden_ne]
    · have hne_t : i ≠ target := fun heq ↦
        himod (by rw [heq]; dsimp only [target]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr])
      simp only [himod, false_and, and_false, ↓reduceIte, mul_zero,
        e.orthonormal.2 hne_t, sub_zero]
  have hp := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isParsevalFrame_iff.mp e.isParsevalFrame)).2.2 (u - e target)
  have hparseval : Summable (fun i ↦ ‖⟪e i, u - e target⟫_ℂ‖ ^ 2) ∧
      ∑' i, ‖⟪e i, u - e target⟫_ℂ‖ ^ 2 = ‖u - e target‖ ^ 2 :=
    ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
  have hsplit := hparseval.1.sum_add_tsum_nat_add (target + 1)
  have hzero_head : ∑ i ∈ Finset.range (target + 1), ‖⟪e i, u - e target⟫_ℂ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : ¬ target < i := by have := Finset.mem_range.mp hi; omega
      simp only [hcoord i, hi_le, false_and, ↓reduceIte, norm_zero, sq, mul_zero]
  rw [hzero_head, zero_add] at hsplit
  have hterm_le : ∀ s : ℕ, ‖⟪e (s + (target + 1)), u - e target⟫_ℂ‖ ^ 2 ≤
      (weightProd w' (s + 1) (s + 1 + m) / weightProd w' 0 m) ^ 2 := fun s ↦ by
    rw [hcoord (s + (target + 1))]
    have hgt : target < s + (target + 1) := by omega
    by_cases hmod : (s + (target + 1)) % l = r
    · simp only [hgt, hmod, and_self, ↓reduceIte]
      obtain ⟨k, hk⟩ := (mod_eq_iff_dvd_shift hr).mp
        (by rwa [show target + (s + 1) = s + (target + 1) by omega] :
          (target + (s + 1)) % l = r)
      have hk_pos : 0 < k := by
        by_contra! hk0; interval_cases k; simp at hk
      have hidx_m : s + (target + 1) + m = l * (P + k) + r := by
        dsimp only [target, m]
        calc s + (l * q + r + 1) + l * (P - q)
            = (l * q + r + (s + 1)) + l * (P - q) := by ring
          _ = l * (q + (P - q)) + r + l * k := by rw [hk]; ring
          _ = l * (P + k) + r := by rw [Nat.add_sub_cancel' (by omega)]; ring
      have hle_ratio : ‖⟪e (s + (target + 1) + m), x⟫_ℂ‖ / ‖⟪e (l * P + r), x⟫_ℂ‖ ≤ 1 := by
        rw [hidx_m]; exact div_le_one_of_le₀ (hP_max (P + k) (by omega)) (norm_nonneg _)
      rw [show s + (target + 1) - target = s + 1 by omega, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (weightProd_nonneg (fun _ ↦ (hw.pos _).le) _ _)
          (weightProd_nonneg (fun _ ↦ (hw.pos _).le) _ _)), mul_pow]
      have hsq_le : (‖⟪e (s + (target + 1) + m), x⟫_ℂ‖ / ‖⟪e (l * P + r), x⟫_ℂ‖) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg (norm_nonneg ⟪e (s + (target + 1) + m), x⟫_ℂ)
          (norm_nonneg ⟪e (l * P + r), x⟫_ℂ)]
      calc (weightProd w' (s + 1) (s + 1 + m) / weightProd w' 0 m) ^ 2 *
            (‖⟪e (s + (target + 1) + m), x⟫_ℂ‖ / ‖⟪e (l * P + r), x⟫_ℂ‖) ^ 2
          ≤ (weightProd w' (s + 1) (s + 1 + m) / weightProd w' 0 m) ^ 2 * 1 := by gcongr
        _ = (weightProd w' (s + 1) (s + 1 + m) / weightProd w' 0 m) ^ 2 := mul_one _
    · simp only [hmod, and_false, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  calc ‖u - e target‖ ^ 2
      = ∑' s : ℕ, ‖⟪e (s + (target + 1)), u - e target⟫_ℂ‖ ^ 2 := by rw [← hparseval.2, ← hsplit]
    _ ≤ ∑' s : ℕ, (weightProd w' (s + 1) (s + 1 + m) / weightProd w' 0 m) ^ 2 :=
        ((summable_nat_add_iff (target + 1)).mpr hparseval.1).tsum_le_tsum hterm_le hsumm_w'
    _ ≤ S := hsum_le_S
    _ < ε := hS_lt

/-- Unified coordinate-decay residue extraction theorem for any period `l ≥ 1` and residue
`r < l` under either `IsYadavChatterjeeWeight` or `IsNikolskiiWeight`. -/
theorem closedBasisSpan_residue_le_of_eventually_invt (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {l r : ℕ} (hl : 1 ≤ l) (hr : r < l)
    {M : ClosedSubmodule ℂ H}
    (hM_pow : ∀ m : ℕ, 2 ≤ m → ∀ y ∈ M, ((((forwardWeightedShift e w hw)†) ^ l) ^ m) y ∈ M)
    {x : H} (hxM : x ∈ M) (hx_res : x ∈ closedBasisSpan e {i : ℕ | i % l = r})
    (hx_inf : {i : ℕ | ⟪e i, x⟫_ℂ ≠ 0}.Infinite) :
    closedBasisSpan e {i : ℕ | i % l = r} ≤ M := by
  let T := forwardWeightedShift e w hw
  have hbasis : ∀ q : ℕ, e (l * q + r) ∈ M := fun q ↦ by
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      rw [← SetLike.mem_coe, ← M.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨P, hPq, _, hdist_sq⟩ := eventually_residue_norm_bound e hw_class hw hl hr
        hx_res hx_inf (ε ^ 2) (sq_pos_of_pos hε)
      dsimp only at hdist_sq
      set m : ℕ := l * (P - q)
      set target : ℕ := l * q + r
      set z : H := ((T†) ^ m) x -
        ∑ j ∈ Finset.range q, ⟪e (l * j + r), ((T†) ^ m) x⟫_ℂ • e (l * j + r)
      set u : H := (⟪e (l * P + r), x⟫_ℂ * (weightProd w target (l * P + r) : ℂ))⁻¹ • z
      have hm_pow : ((T†) ^ m) x ∈ M := by
        simpa only [m, ← pow_mul] using hM_pow (P - q) (by omega) x hxM
      have hsum_M : (∑ j ∈ Finset.range q, ⟪e (l * j + r), ((T†) ^ m) x⟫_ℂ • e (l * j + r)) ∈ M :=
        M.toSubmodule.sum_mem fun j hj ↦ M.smul_mem _ (ih j (Finset.mem_range.mp hj))
      refine ⟨u, M.smul_mem _ (M.sub_mem hm_pow hsum_M), ?_⟩
      rw [dist_comm, dist_eq_norm]
      by_contra! hge
      have : ε ^ 2 ≤ ‖u - e target‖ ^ 2 := by nlinarith [norm_nonneg (u - e target)]
      linarith
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) M.isClosed
  rintro _ ⟨i, himod, rfl⟩
  have himod' : i % l = r := himod
  have hi_eq : l * (i / l) + r = i := by have := Nat.div_add_mod i l; omega
  rw [← hi_eq]; exact hbasis (i / l)

/-- Specialization of `closedBasisSpan_residue_le_of_eventually_invt` to `(T†) ^ l`-invariant
closed subspaces. -/
theorem closedBasisSpan_residue_le_of_invt_adjoint_pow (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {l r : ℕ} (hl : 1 ≤ l) (hr : r < l)
    {M : ClosedSubmodule ℂ H}
    (hM : ∀ y ∈ M, (((forwardWeightedShift e w hw)†) ^ l) y ∈ M)
    {x : H} (hxM : x ∈ M) (hx_res : x ∈ closedBasisSpan e {i : ℕ | i % l = r})
    (hx_inf : {i : ℕ | ⟪e i, x⟫_ℂ ≠ 0}.Infinite) :
    closedBasisSpan e {i : ℕ | i % l = r} ≤ M := by
  refine closedBasisSpan_residue_le_of_eventually_invt e hw_class hw hl hr ?_ hxM hx_res hx_inf
  intro m hm y hy; clear hm
  induction m with
  | zero => simpa using hy
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hM _ ih

end CompletePowerExtraction

end CoordinateDecay

/-! ### 3. Baire Category Infinite-Support Extraction and Residue Structure -/

section BaireAndResidueStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- By the Baire Category theorem on `↥M`, any infinite-dimensional closed subspace `M` of `H`
contains a vector `x` with infinitely many nonzero basis coordinates `⟪e i, x⟫_ℂ ≠ 0`. -/
theorem exists_infinite_support_of_not_finiteDimensional (e : HilbertBasis ℕ ℂ H)
    {M : ClosedSubmodule ℂ H} (hinf : ¬ FiniteDimensional ℂ M) :
    ∃ x ∈ M, {i : ℕ | ⟪e i, x⟫_ℂ ≠ 0}.Infinite := by
  by_contra! hfin
  let f : ℕ → Set M := fun n ↦ {x : M | (x : H) ∈ initialSubspace e n}
  have hf_closed : ∀ n, IsClosed (f n) := fun n ↦
    (isClosed_initialSubspace e n).preimage continuous_subtype_val
  have hf_union : ⋃ n : ℕ, f n = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, f]
    have hfx := hfin (x : H) x.2
    rcases ({i : ℕ | ⟪e i, (x : H)⟫_ℂ ≠ 0}).eq_empty_or_nonempty with hemp | _
    · refine ⟨0, (mem_initialSubspace_iff e 0 x).mpr fun n _ ↦ ?_⟩
      by_contra hne0; exact Set.notMem_empty n (hemp ▸ hne0)
    · obtain ⟨n, hn⟩ := hfx.bddAbove
      refine ⟨n, (mem_initialSubspace_iff e n x).mpr fun m hm ↦ ?_⟩
      by_contra hne0; exact not_le_of_gt hm (hn hne0)
  have : CompleteSpace M := completeSpace_coe_iff_isComplete.mpr M.isClosed.isComplete
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hf_closed hf_union
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hle : M.toSubmodule ≤ initialSubspace e n := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact zero_mem _
    · set c : ℂ := ((ε / (2 * ‖y‖) : ℝ) : ℂ)
      have hc_pos : 0 < ε / (2 * ‖y‖) := div_pos hε_pos (by positivity)
      have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      let yM : M := ⟨y, hy⟩
      have hmem_ball : x₀ + c • yM ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        change ‖c • y‖ < ε
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        field_simp [norm_ne_zero_iff.mpr hy0]; linarith
      have hsmul : c • y ∈ initialSubspace e n := by
        simpa using (initialSubspace e n).sub_mem
          (hball hmem_ball) (hball (Metric.mem_ball_self hε_pos))
      have hinv := (initialSubspace e n).smul_mem c⁻¹ hsmul
      rwa [inv_smul_smul₀ hc_ne] at hinv
  exact hinf (Submodule.finiteDimensional_of_le hle)

/-- If an infinite-dimensional closed subspace `M` is invariant under the modular projections
`residueProj e l r` (`r < l`), then at least one residue `M ⊓ closedBasisSpan e {i | i % l = r}`
is infinite-dimensional. -/
theorem exists_infDim_residue_of_invt_residueProj (e : HilbertBasis ℕ ℂ H) {l : ℕ} (hl : 1 ≤ l)
    {M : ClosedSubmodule ℂ H} (hinf : ¬ FiniteDimensional ℂ M)
    (hres : ∀ r < l, ∀ x ∈ M, residueProj e l r x ∈ M) :
    ∃ r < l, ¬ FiniteDimensional ℂ ↥(M ⊓ closedBasisSpan e {i : ℕ | i % l = r}) := by
  by_contra! hfd
  let M_res : Fin l → ClosedSubmodule ℂ H := fun r ↦ M ⊓ closedBasisSpan e {i : ℕ | i % l = r}
  have : ∀ r : Fin l, FiniteDimensional ℂ (M_res r) := fun r ↦ hfd r.1 r.2
  let Φ : (Π r : Fin l, M_res r) →ₗ[ℂ] H :=
    { toFun := fun f ↦ ∑ r : Fin l, (f r : H)
      map_add' := fun f g ↦ Finset.sum_add_distrib
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, SetLike.val_smul, Finset.smul_sum, RingHom.id_apply] }
  have hle : M.toSubmodule ≤ LinearMap.range Φ := by
    intro x hx
    refine ⟨fun r ↦ ⟨residueProj e l r x, hres r.1 r.2 x hx, residueProj_mem e l r x⟩, ?_⟩
    change ∑ r : Fin l, residueProj e l r x = x
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ residueProj e l r x) l]
    exact sum_residueProj e hl x
  have : FiniteDimensional ℂ (LinearMap.range Φ) := LinearMap.finiteDimensional_range Φ
  exact hinf (Submodule.finiteDimensional_of_le hle)

/-- Every closed `(T†) ^ l`-invariant subspace `K ≤ closedBasisSpan e {i | i % l = r}` (`1 ≤ l`,
`r < l`) for a Yadav–Chatterjee or Nikolskii shift is either `⊥`, a finite modular initial span
`closedBasisSpan e {l * i + r | i ≤ n}`, or the full residue class
`closedBasisSpan e {i | i % l = r}`. -/
theorem eq_bot_or_eq_span_or_eq_closedBasisSpan_of_le_residue (e : HilbertBasis ℕ ℂ H)
    {w : ℕ → ℝ} (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {l r : ℕ} (hl : 1 ≤ l) (hr : r < l)
    {K : ClosedSubmodule ℂ H} (hKle : K ≤ closedBasisSpan e {i : ℕ | i % l = r})
    (hK : ∀ x ∈ K, (((forwardWeightedShift e w hw)†) ^ l) x ∈ K) :
    K = ⊥ ∨
      (∃ n : ℕ, K = closedBasisSpan e {l * i + r | (i : ℕ) (_ : i ≤ n)}) ∨
      K = closedBasisSpan e {i : ℕ | i % l = r} := by
  let T := forwardWeightedShift e w hw
  by_cases hinf : ¬ FiniteDimensional ℂ K
  · right; right
    obtain ⟨x, hxK, hx_inf⟩ := exists_infinite_support_of_not_finiteDimensional e hinf
    exact le_antisymm hKle (closedBasisSpan_residue_le_of_invt_adjoint_pow e hw_class hw hl hr
      hK hxK (hKle hxK) hx_inf)
  · rw [not_not] at hinf
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · right; left
      have huni : IsUnicellular T := hw_class.elim
        (isUnicellular_forwardWeightedShift_of_yadavChatterjee e)
        (isUnicellular_forwardWeightedShift_of_nikolskii e)
      have hK_fd : FiniteDimensional ℂ K.toSubmodule := hinf
      obtain ⟨k₀, hk₀⟩ := exists_le_initialSubspace_of_isUnicellular huni hl hK
      classical
      let S : Finset ℕ :=
        (Finset.range (k₀ + 1)).filter fun q ↦ ∃ y ∈ K, ⟪e (l * q + r), y⟫_ℂ ≠ 0
      have hSne : S.Nonempty := by
        obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := K.toSubmodule)
          (fun h ↦ hbot (ClosedSubmodule.toSubmodule_injective h))
        obtain ⟨j₀, hj₀_ne, _⟩ := exists_least_inner_basis_ne_zero e hy0
        have hj₀_mod : j₀ % l = r := by
          by_contra hnot
          exact hj₀_ne ((mem_closedBasisSpan_iff e {i : ℕ | i % l = r} y).mp (hKle hyK) j₀ hnot)
        have hj₀_le : j₀ ≤ k₀ := by
          by_contra! hgt
          exact hj₀_ne ((mem_initialSubspace_iff e k₀ y).mp (hk₀ hyK) j₀ hgt)
        have hq_eq : l * (j₀ / l) + r = j₀ := by have := Nat.div_add_mod j₀ l; omega
        have hq_le : j₀ / l ≤ k₀ := by nlinarith
        refine ⟨j₀ / l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), y, hyK, ?_⟩⟩
        rwa [hq_eq]
      let n : ℕ := S.max' hSne
      obtain ⟨y₀, hy₀K, hy₀_ne⟩ := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hn_max : ∀ q : ℕ, n < q → ∀ y ∈ K, ⟪e (l * q + r), y⟫_ℂ = 0 := by
        intro q hnq y hyK
        by_cases hqk₀ : q ≤ k₀
        · by_contra hne
          exact Nat.not_le.mpr hnq (S.le_max' q
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqk₀), y, hyK, hne⟩))
        · have hgt : k₀ < l * q + r := by have : k₀ < q := not_le.mp hqk₀; nlinarith
          exact (mem_initialSubspace_iff e k₀ y).mp (hk₀ hyK) (l * q + r) hgt
      have hbasis_le : ∀ d : ℕ, d ≤ n → e (l * d + r) ∈ K := fun d hd ↦ by
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          let z : H := (((T†) ^ l) ^ (n - d)) y₀ -
            ∑ j ∈ Finset.range d, ⟪e (l * j + r), (((T†) ^ l) ^ (n - d)) y₀⟫_ℂ • e (l * j + r)
          have hz_pow : (((T†) ^ l) ^ (n - d)) y₀ ∈ K := by
            induction n - d with
            | zero => simpa using hy₀K
            | succ a iha => rw [pow_succ', mul_apply_eq_comp]; exact hK _ iha
          have hzK : z ∈ K := K.sub_mem hz_pow (K.toSubmodule.sum_mem fun j hj ↦
            K.smul_mem _ (ih j (Finset.mem_range.mp hj)
              (le_trans (Nat.le_of_lt (Finset.mem_range.mp hj)) hd)))
          have hpow_eq : (((T†) ^ l) ^ (n - d)) y₀ = ((T†) ^ (l * (n - d))) y₀ := by
            rw [← pow_mul]
          let c : ℂ := (weightProd w (l * d + r) (l * n + r) : ℂ) * ⟪e (l * n + r), y₀⟫_ℂ
          have hc_ne : c ≠ 0 := mul_ne_zero
            (Complex.ofReal_ne_zero.mpr (weightProd_ne_zero hw.pos _ _)) hy₀_ne
          have hz_eq : z = c • e (l * d + r) := by
            apply e.repr.injective; ext i
            rw [e.repr_apply_apply, e.repr_apply_apply, inner_smul_right]
            have hy_res : ∀ j : ℕ, j % l ≠ r → ⟪e j, (((T†) ^ l) ^ (n - d)) y₀⟫_ℂ = 0 :=
              fun j hne ↦ by
                have himod_add : (j + l * (n - d)) % l ≠ r := by rwa [add_comm, Nat.mul_add_mod]
                rw [hpow_eq]; dsimp only [T]
                rw [inner_basis_adjoint_forwardWeightedShift_pow,
                  (mem_closedBasisSpan_iff e {a : ℕ | a % l = r} y₀).mp (hKle hy₀K) _ himod_add,
                  mul_zero]
            have hzi :=
              inner_basis_sub_residue_truncation e d hr ((((T†) ^ l) ^ (n - d)) y₀) hy_res i
            change ⟪e i, z⟫_ℂ = _ at hzi; rw [hzi]
            by_cases himod : i % l = r
            · have hi_div : i = l * (i / l) + r := by have := Nat.div_add_mod i l; omega
              rcases lt_trichotomy (i / l) d with hlt | heqd | hgt
              · have hne_d : i ≠ l * d + r := fun h ↦ by nlinarith
                simp only [himod, not_le.mpr hlt, and_false, ↓reduceIte,
                  e.orthonormal.2 hne_d, mul_zero]
              · have hi_eq : i = l * d + r := by rw [hi_div, heqd]
                have hadd_eq : l * d + r + l * (n - d) = l * n + r := by
                  rw [show l * d + r + l * (n - d) = l * (d + (n - d)) + r by ring,
                    Nat.add_sub_cancel' hd]
                simp only [himod, heqd.ge, and_self, ↓reduceIte, hpow_eq]
                dsimp only [T]
                rw [inner_basis_adjoint_forwardWeightedShift_pow, hi_eq, hadd_eq]
                simp [c, e.orthonormal.norm_eq_one]
              · have hne_d : i ≠ l * d + r := fun h ↦ by nlinarith
                have hi_sum : i + l * (n - d) = l * (i / l + (n - d)) + r := by
                  conv_lhs => rw [hi_div]
                  ring
                have hlt_n : n < i / l + (n - d) := by
                  have hlt_add := Nat.add_lt_add_left hgt (n - d)
                  rw [Nat.sub_add_cancel hd] at hlt_add; linarith
                simp only [himod, hgt.le, and_self, ↓reduceIte, hpow_eq, e.orthonormal.2 hne_d]
                dsimp only [T]
                rw [inner_basis_adjoint_forwardWeightedShift_pow, hi_sum,
                  hn_max _ hlt_n y₀ hy₀K, mul_zero, mul_zero]
            · have hne_d : i ≠ l * d + r := fun h ↦
                himod (by rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt hr])
              simp only [himod, false_and, ↓reduceIte, e.orthonormal.2 hne_d, mul_zero]
          have hinv := K.smul_mem c⁻¹ hzK
          rwa [hz_eq, inv_smul_smul₀ hc_ne] at hinv
      refine ⟨n, ClosedSubmodule.toSubmodule_injective (le_antisymm ?_ ?_)⟩
      · intro y hyK; change y ∈ closedBasisSpan e _; rw [mem_closedBasisSpan_iff]
        intro i hi_not
        by_cases himod : i % l = r
        · have hi_div : i = l * (i / l) + r := by have := Nat.div_add_mod i l; omega
          have hgt : n < i / l := by by_contra! hle; exact hi_not ⟨i / l, hle, hi_div.symm⟩
          rw [hi_div]; exact hn_max (i / l) hgt y hyK
        · exact (mem_closedBasisSpan_iff e {a : ℕ | a % l = r} y).mp (hKle hyK) i himod
      · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) K.isClosed
        rintro _ ⟨i, ⟨j, hj_le, rfl⟩, rfl⟩; exact hbasis_le j hj_le

end BaireAndResidueStructure

/-! ### 4. Repaired Characterizations of $(T^\dagger)^2$- and $(T^\dagger)^3$-Invariant Subspaces
-/

section RepairedPowerClassifications

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma invt_closedBasisSpan_two_forms {w : ℕ → ℝ} (hw : IsPosBoundedWeight w)
    (e : HilbertBasis ℕ ℂ H) {M : ClosedSubmodule ℂ H}
    (hform : (∃ t : ℕ, (t = 0 ∨ t = 1) ∧
        M = closedBasisSpan e (Set.range fun i : ℕ ↦ 2 * i + t)) ∨
      (∃ n t : ℕ, (t = 0 ∨ t = 1) ∧
        M = initialClosedSubspace e (2 * n + 1 + t) ⊔
          closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)})) :
    M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
      (∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M) ∧
      ∀ x ∈ M, residueProj e 2 0 x ∈ M := by
  rcases hform with ⟨t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
  · have ht2 : t < 2 := by omega
    rw [range_mul_add_eq_mod ht2]
    refine ⟨?_, not_finiteDimensional_closedBasisSpan_of_infinite e (infinite_mod_set ht2), ?_,
      fun x hx ↦ residueProj_closedBasisSpan_mem e 2 0 _ hx⟩
    · refine closedBasisSpan_ne_top_of_exists_notMem e ⟨1 - t, ?_⟩
      simp only [Set.mem_ofPred_eq]; rcases ht with rfl | rfl <;> decide
    · refine fun x hx ↦ adjoint_pow_mem_closedBasisSpan_of_invariant e hw ?_ hx
      intro k hk hk2; change k % 2 = t at hk; change (k - 2) % 2 = t; omega
  · let S : Set ℕ :=
      {i : ℕ | i ≤ 2 * n + 1 + t} ∪ {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)}
    have hM_eq : initialClosedSubspace e (2 * n + 1 + t) ⊔
        closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)} =
        closedBasisSpan e S := by
      rw [← closedBasisSpan_eq_initialClosedSubspace e (2 * n + 1 + t), ← closedBasisSpan_union]
    rw [hM_eq]
    refine ⟨?_, ?_, ?_, fun x hx ↦ residueProj_closedBasisSpan_mem e 2 0 _ hx⟩
    · refine closedBasisSpan_ne_top_of_exists_notMem e ⟨2 * (n + 1 + t) + t, ?_⟩
      rintro (hle | ⟨i, _, hi⟩)
      · change 2 * (n + 1 + t) + t ≤ 2 * n + 1 + t at hle; rcases ht with rfl | rfl <;> omega
      · rcases ht with rfl | rfl <;> omega
    · refine not_finiteDimensional_closedBasisSpan_of_infinite e
        (Set.infinite_of_forall_exists_gt fun a ↦
          ⟨2 * (a + n + 1 + t) + (1 - t), Or.inr ⟨a + n + 1 + t, by omega, rfl⟩, by omega⟩)
    · refine fun x hx ↦ adjoint_pow_mem_closedBasisSpan_of_invariant e hw ?_ hx
      rintro k (hk_le | ⟨i, hi_le, rfl⟩) hk2
      · change k ≤ 2 * n + 1 + t at hk_le
        exact Or.inl (by change k - 2 ≤ 2 * n + 1 + t; omega)
      · by_cases hlt : i = n + 1 + t
        · rw [hlt]
          exact Or.inl (by
            change 2 * (n + 1 + t) + (1 - t) - 2 ≤ 2 * n + 1 + t
            rcases ht with rfl | rfl <;> omega)
        · have : 1 ≤ i := by omega
          exact Or.inr ⟨i - 1, by omega, by
            rw [Nat.mul_sub]; rcases ht with rfl | rfl <;> omega⟩

private lemma infDim_invt_adjoint_sq_iff_of_class (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) (M : ClosedSubmodule ℂ H) :
    (M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
        (∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 2) x ∈ M) ∧
        ∀ x ∈ M, residueProj e 2 0 x ∈ M) ↔
      (∃ t : ℕ, (t = 0 ∨ t = 1) ∧
        M = closedBasisSpan e (Set.range fun i : ℕ ↦ 2 * i + t)) ∨
      (∃ n t : ℕ, (t = 0 ∨ t = 1) ∧
        M = initialClosedSubspace e (2 * n + 1 + t) ⊔
          closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)}) := by
  refine ⟨fun ⟨hM_top, hM_inf, hM_inv, hres0⟩ ↦ ?_, invt_closedBasisSpan_two_forms hw e⟩
  have hres1 : ∀ x ∈ M, residueProj e 2 1 x ∈ M := fun x hx ↦ by
    have hsum := sum_residueProj e (l := 2) (by decide) x
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    rw [eq_sub_of_add_eq' hsum]; exact M.sub_mem hx (hres0 x hx)
  set M₀ : ClosedSubmodule ℂ H := M ⊓ closedBasisSpan e {i : ℕ | i % 2 = 0}
  set M₁ : ClosedSubmodule ℂ H := M ⊓ closedBasisSpan e {i : ℕ | i % 2 = 1}
  have hM_split : M = M₀ ⊔ M₁ := by
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    intro x hx
    have hsum := sum_residueProj e (l := 2) (by decide) x
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum; rw [← hsum]
    exact (M₀ ⊔ M₁).add_mem
      (le_sup_left (a := M₀) (b := M₁) ⟨hres0 x hx, residueProj_mem e 2 0 x⟩)
      (le_sup_right (a := M₀) (b := M₁) ⟨hres1 x hx, residueProj_mem e 2 1 x⟩)
  have h0_class : M₀ = ⊥ ∨ (∃ n, M₀ = closedBasisSpan e {2 * i + 0 | (i : ℕ) (_ : i ≤ n)}) ∨
      M₀ = closedBasisSpan e {i : ℕ | i % 2 = 0} :=
    eq_bot_or_eq_span_or_eq_closedBasisSpan_of_le_residue e hw_class hw
      (l := 2) (r := 0) (by decide) (by decide) inf_le_right
      fun x ⟨hxM, hx0⟩ ↦ ⟨hM_inv x hxM, adjoint_pow_mem_closedBasisSpan_of_invariant e hw
        (fun k hk hk2 ↦ by change k % 2 = 0 at hk; change (k - 2) % 2 = 0; omega) hx0⟩
  have h1_class : M₁ = ⊥ ∨ (∃ n, M₁ = closedBasisSpan e {2 * i + 1 | (i : ℕ) (_ : i ≤ n)}) ∨
      M₁ = closedBasisSpan e {i : ℕ | i % 2 = 1} :=
    eq_bot_or_eq_span_or_eq_closedBasisSpan_of_le_residue e hw_class hw
      (l := 2) (r := 1) (by decide) (by decide) inf_le_right
      fun x ⟨hxM, hx1⟩ ↦ ⟨hM_inv x hxM, adjoint_pow_mem_closedBasisSpan_of_invariant e hw
        (fun k hk hk2 ↦ by change k % 2 = 1 at hk; change (k - 2) % 2 = 1; omega) hx1⟩
  have h_not_both_fd : ¬ (FiniteDimensional ℂ M₀ ∧ FiniteDimensional ℂ M₁) := by
    rintro ⟨hfd0, hfd1⟩
    obtain ⟨r, hr, hnot⟩ := exists_infDim_residue_of_invt_residueProj e (l := 2) (by decide) hM_inf
      fun r hr x hx ↦ by
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · exact hres0 x hx
        · exact hres1 x hx
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> contradiction
  have hfd_bot : FiniteDimensional ℂ (⊥ : ClosedSubmodule ℂ H) := by
    change FiniteDimensional ℂ (⊥ : Submodule ℂ H); infer_instance
  have h_fin_full : ∀ (n t : ℕ), (t = 0 ∨ t = 1) →
      closedBasisSpan e {2 * i + t | (i : ℕ) (_ : i ≤ n)} ⊔
        closedBasisSpan e {i : ℕ | i % 2 = 1 - t} =
      initialClosedSubspace e (2 * n + 1 + t) ⊔
        closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)} := by
    intro n t ht
    rw [← closedBasisSpan_union, ← closedBasisSpan_eq_initialClosedSubspace e (2 * n + 1 + t),
      ← closedBasisSpan_union]
    congr 1; ext k; simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, rfl⟩ | hk)
      · exact Or.inl (by rcases ht with rfl | rfl <;> omega)
      · by_cases hlt : k ≤ 2 * n + 1 + t
        · exact Or.inl hlt
        · exact Or.inr ⟨k / 2, by rcases ht with rfl | rfl <;> omega, by omega⟩
    · rintro (hk | ⟨i, hi, rfl⟩)
      · by_cases hmod : k % 2 = t
        · exact Or.inl ⟨k / 2, by rcases ht with rfl | rfl <;> omega, by omega⟩
        · exact Or.inr (by rcases ht with rfl | rfl <;> omega)
      · exact Or.inr (by rcases ht with rfl | rfl <;> omega)
  rcases h0_class with h0_bot | ⟨n₀, hn₀⟩ | h0_full
  · rcases h1_class with h1_bot | ⟨n₁, hn₁⟩ | h1_full
    · exfalso; apply hM_inf; rw [hM_split, h0_bot, h1_bot, bot_sup_eq]; exact hfd_bot
    · exfalso; apply h_not_both_fd
      have hfd1 : FiniteDimensional ℂ M₁ := by
        have := finiteDimensional_closedBasisSpan_mod_le e 2 1 n₁; rwa [← hn₁] at this
      exact ⟨by rw [h0_bot]; exact hfd_bot, hfd1⟩
    · left; refine ⟨1, Or.inr rfl, ?_⟩
      rw [hM_split, h0_bot, bot_sup_eq, h1_full, range_mul_add_eq_mod (by decide)]
  · have hfd0 : FiniteDimensional ℂ M₀ := by
      have := finiteDimensional_closedBasisSpan_mod_le e 2 0 n₀; rwa [← hn₀] at this
    rcases h1_class with h1_bot | ⟨n₁, hn₁⟩ | h1_full
    · exfalso; exact h_not_both_fd ⟨hfd0, by rw [h1_bot]; exact hfd_bot⟩
    · exfalso; apply h_not_both_fd
      have hfd1 : FiniteDimensional ℂ M₁ := by
        have := finiteDimensional_closedBasisSpan_mod_le e 2 1 n₁; rwa [← hn₁] at this
      exact ⟨hfd0, hfd1⟩
    · right; refine ⟨n₀, 0, Or.inl rfl, ?_⟩
      rw [hM_split, hn₀, h1_full]; exact h_fin_full n₀ 0 (Or.inl rfl)
  · rcases h1_class with h1_bot | ⟨n₁, hn₁⟩ | h1_full
    · left; refine ⟨0, Or.inl rfl, ?_⟩
      rw [hM_split, h1_bot, sup_bot_eq, h0_full, range_mul_add_eq_mod (by decide)]
    · right; refine ⟨n₁, 1, Or.inr rfl, ?_⟩
      rw [hM_split, h0_full, hn₁, sup_comm]; exact h_fin_full n₁ 1 (Or.inr rfl)
    · exfalso; apply hM_top
      rw [hM_split, h0_full, h1_full, ← closedBasisSpan_union]
      have huniv : {i : ℕ | i % 2 = 0} ∪ {i : ℕ | i % 2 = 1} = Set.univ := by
        ext i; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      rw [huniv, closedBasisSpan_univ]

/-- Classification of proper infinite-dimensional closed subspaces invariant under $(T^\dagger)^2$
and `residueProj e 2 0` for `IsYadavChatterjeeWeight` weights. -/
theorem infDim_invt_adjoint_sq_iff_of_yadavChatterjee (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsYadavChatterjeeWeight w) (M : ClosedSubmodule ℂ H) :
    (M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
        (∀ x ∈ M, (((forwardWeightedShift e w hw.isPosBoundedWeight)†) ^ 2) x ∈ M) ∧
        ∀ x ∈ M, residueProj e 2 0 x ∈ M) ↔
      (∃ t : ℕ, (t = 0 ∨ t = 1) ∧
        M = closedBasisSpan e (Set.range fun i : ℕ ↦ 2 * i + t)) ∨
      (∃ n t : ℕ, (t = 0 ∨ t = 1) ∧
        M = initialClosedSubspace e (2 * n + 1 + t) ⊔
          closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)}) :=
  infDim_invt_adjoint_sq_iff_of_class e (Or.inl hw) hw.isPosBoundedWeight M

/-- Classification of proper infinite-dimensional closed subspaces invariant under $(T^\dagger)^2$
and `residueProj e 2 0` for `IsNikolskiiWeight` weights. -/
theorem infDim_invt_adjoint_sq_iff_of_nikolskii (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw : IsNikolskiiWeight w) (M : ClosedSubmodule ℂ H) :
    (M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
        (∀ x ∈ M, (((forwardWeightedShift e w hw.isPosBoundedWeight)†) ^ 2) x ∈ M) ∧
        ∀ x ∈ M, residueProj e 2 0 x ∈ M) ↔
      (∃ t : ℕ, (t = 0 ∨ t = 1) ∧
        M = closedBasisSpan e (Set.range fun i : ℕ ↦ 2 * i + t)) ∨
      (∃ n t : ℕ, (t = 0 ∨ t = 1) ∧
        M = initialClosedSubspace e (2 * n + 1 + t) ⊔
          closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)}) :=
  infDim_invt_adjoint_sq_iff_of_class e (Or.inr hw) hw.isPosBoundedWeight M

end RepairedPowerClassifications

/-! ### 5. Explicit Donoghue-Shift Counterexample to Theorems 3.9–3.10 -/

section DonoghueCounterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Paired basis vector `w (l * i) • e (l * i) + e (l * i + 1)` used to construct closed
`(T†) ^ l`-invariant subspaces without basis vectors on Donoghue's shift (`donoghueWeight`). -/
@[expose] noncomputable def donoghuePairVec (e : HilbertBasis ℕ ℂ H) (l i : ℕ) : H :=
  (donoghueWeight (l * i) : ℂ) • e (l * i) + e (l * i + 1)

omit [CompleteSpace H] in
theorem donoghuePairVec_def (e : HilbertBasis ℕ ℂ H) (l i : ℕ) :
    donoghuePairVec e l i = (donoghueWeight (l * i) : ℂ) • e (l * i) + e (l * i + 1) :=
  rfl

/-- Closed linear span of `{donoghuePairVec e l i | i : ℕ}` in `H`. -/
@[expose] noncomputable def donoghuePairSubspace (e : HilbertBasis ℕ ℂ H) (l : ℕ) :
    ClosedSubmodule ℂ H :=
  ⟨(Submodule.span ℂ (Set.range (donoghuePairVec e l))).topologicalClosure,
    Submodule.isClosed_topologicalClosure _⟩

omit [CompleteSpace H] in
theorem donoghuePairSubspace_def (e : HilbertBasis ℕ ℂ H) (l : ℕ) :
    donoghuePairSubspace e l =
      ⟨(Submodule.span ℂ (Set.range (donoghuePairVec e l))).topologicalClosure,
        Submodule.isClosed_topologicalClosure _⟩ :=
  rfl

/-- For every `l ≥ 2`, `donoghuePairSubspace e l` is a proper infinite-dimensional closed
subspace invariant under `(T†) ^ l` for Donoghue's shift (`donoghueWeight`), yet contains no
basis vector `e k` and is not invariant under `residueProj e l 0`. -/
theorem donoghuePairSubspace_properties (e : HilbertBasis ℕ ℂ H) {l : ℕ} (hl : 2 ≤ l) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    let M := donoghuePairSubspace e l
    M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
      (∀ x ∈ M, ((T†) ^ l) x ∈ M) ∧
      (∀ k : ℕ, e k ∉ M) ∧
      (∃ x ∈ M, residueProj e l 0 x ∉ M) := by
  intro T M
  let u : ℕ → H := donoghuePairVec e l
  let v : ℕ → H := fun i ↦ e (l * i) - (donoghueWeight (l * i) : ℂ) • e (l * i + 1)
  have hinner_mod : ∀ i j a b : ℕ, a < l → b < l →
      ⟪e (l * i + a), e (l * j + b)⟫_ℂ = if i = j ∧ a = b then 1 else 0 := by
    intro i j a b ha hb
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases h : i = j ∧ a = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have hne : l * i + a ≠ l * j + b := fun heq ↦ by
        have hij : i = j := by
          rcases lt_trichotomy i j with hlt | heq' | hgt
          · exfalso; have : l * (i + 1) ≤ l * j := Nat.mul_le_mul_left l hlt; nlinarith
          · exact heq'
          · exfalso; have : l * (j + 1) ≤ l * i := Nat.mul_le_mul_left l hgt; nlinarith
        subst hij; exact h ⟨rfl, by omega⟩
      simp [h, hne]
  have hinner_00 : ∀ i j : ℕ, ⟪e (l * i), e (l * j)⟫_ℂ = if i = j then 1 else 0 :=
    fun i j ↦ by simpa using hinner_mod i j 0 0 (by omega) (by omega)
  have hinner_01 : ∀ i j : ℕ, ⟪e (l * i), e (l * j + 1)⟫_ℂ = 0 :=
    fun i j ↦ by simpa using hinner_mod i j 0 1 (by omega) (by omega)
  have hinner_10 : ∀ i j : ℕ, ⟪e (l * i + 1), e (l * j)⟫_ℂ = 0 :=
    fun i j ↦ by simpa using hinner_mod i j 1 0 (by omega) (by omega)
  have hinner_11 : ∀ i j : ℕ, ⟪e (l * i + 1), e (l * j + 1)⟫_ℂ = if i = j then 1 else 0 :=
    fun i j ↦ by simpa using hinner_mod i j 1 1 (by omega) (by omega)
  have hspan_mem : ∀ (P : H → Prop), IsClosed {y : H | P y} → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ (c : ℂ) a, P a → P (c • a)) →
      (∀ i, P (u i)) → ∀ x ∈ M, P x := fun P hcl h0 hadd hsmul hu x hx ↦ by
    let Psub : Submodule ℂ H :=
      { carrier := {y : H | P y}
        zero_mem' := h0
        add_mem' := fun ha hb ↦ hadd _ _ ha hb
        smul_mem' := fun c _ ha ↦ hsmul c _ ha }
    exact Submodule.topologicalClosure_minimal (t := Psub) _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)) hcl hx
  have hinner_orth_M : ∀ w₀ : H, (∀ j, ⟪w₀, u j⟫_ℂ = 0) → ∀ x ∈ M, ⟪w₀, x⟫_ℂ = 0 :=
    fun w₀ hw₀ ↦ hspan_mem (fun x ↦ ⟪w₀, x⟫_ℂ = 0)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      (inner_zero_right _) (fun a b ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun c a ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw₀
  have hv_orth_M : ∀ i : ℕ, ∀ x ∈ M, ⟪v i, x⟫_ℂ = 0 := fun i ↦
    hinner_orth_M (v i) fun j ↦ by
      dsimp only [v, u, donoghuePairVec]
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        hinner_00, hinner_01, hinner_10, hinner_11]
      by_cases hij : i = j <;> simp [hij]
  have he_not_mem : ∀ k : ℕ, e k ∉ M := fun k hkM ↦ by
    set q := k / l
    set r := k % l
    have hk_div : k = l * q + r := (Nat.div_add_mod k l).symm
    rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with h0 | h1 | h2
    · have h00 := hv_orth_M q (e k) hkM
      have hval : ⟪v q, e k⟫_ℂ = 1 := by
        calc ⟪v q, e k⟫_ℂ = ⟪v q, e (l * q)⟫_ℂ := by rw [hk_div, h0, add_zero]
          _ = 1 := by
            dsimp only [v]; rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
              hinner_00, hinner_10]; simp
      exact one_ne_zero (hval.symm.trans h00)
    · have h00 := hv_orth_M q (e k) hkM
      have hval : ⟪v q, e k⟫_ℂ = -(donoghueWeight (l * q) : ℂ) := by
        calc ⟪v q, e k⟫_ℂ = ⟪v q, e (l * q + 1)⟫_ℂ := by rw [hk_div, h1]
          _ = -(donoghueWeight (l * q) : ℂ) := by
            dsimp only [v]; rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal,
              hinner_01, hinner_11]; simp
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (isPosBoundedWeight_donoghueWeight.ne_zero _)) (hval.symm.trans h00)
    · have hr_lt : r < l := Nat.mod_lt k (by omega)
      have hself := hinner_orth_M (e k) (fun j ↦ by
          calc ⟪e k, u j⟫_ℂ = ⟪e (l * q + r), u j⟫_ℂ := by rw [hk_div]
            _ = 0 := by
              dsimp only [u, donoghuePairVec]; rw [inner_add_right, inner_smul_right,
                show ⟪e (l * q + r), e (l * j)⟫_ℂ = ⟪e (l * q + r), e (l * j + 0)⟫_ℂ by simp,
                hinner_mod q j r 0 hr_lt (by omega), hinner_mod q j r 1 hr_lt (by omega)]
              simp [show r ≠ 0 by omega, show r ≠ 1 by omega]) (e k) hkM
      exact e.orthonormal.ne_zero k (inner_self_eq_zero.mp hself)
  have hu_orth : ∀ i j : ℕ, i ≠ j → ⟪u i, u j⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only [u, donoghuePairVec]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hinner_00, hinner_01, hinner_10, hinner_11]
    simp [hij]
  have hu_ne : ∀ i : ℕ, u i ≠ 0 := fun i hi ↦ by
    have hinner : ⟪e (l * i + 1), u i⟫_ℂ = 0 := by rw [hi, inner_zero_right]
    dsimp only [u, donoghuePairVec] at hinner
    rw [inner_add_right, inner_smul_right, hinner_10, hinner_11] at hinner
    simp at hinner
  have hu_mem : ∀ i : ℕ, u i ∈ M := fun i ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hM_inf : ¬ FiniteDimensional ℂ M := fun hfd ↦ by
    let d := Module.finrank ℂ M
    let f : Fin (d + 1) → M := fun i ↦ ⟨u i.1, hu_mem i.1⟩
    have hf_li : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hzero : ⟪u i.1, ∑ j : Fin (d + 1), c j • u j.1⟫_ℂ = 0 := by
        have hcoe : (∑ j : Fin (d + 1), c j • u j.1) = (0 : H) := by
          simpa [f] using congrArg (Subtype.val : M → H) hc
        rw [hcoe, inner_zero_right]
      rw [inner_sum, Finset.sum_eq_single i] at hzero
      · rw [inner_smul_right] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right (inner_self_ne_zero.mpr (hu_ne i.1))
      · intro j _ hji
        rw [inner_smul_right, hu_orth i.1 j.1 (Fin.val_injective.ne hji.symm), mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hcard := hf_li.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
  have hM_inv : ∀ x ∈ M, ((T†) ^ l) x ∈ M :=
    hspan_mem (fun y ↦ ((T†) ^ l) y ∈ M)
      (M.isClosed.preimage ((T†) ^ l).continuous)
      (by rw [map_zero]; exact M.zero_mem)
      (fun a b ha hb ↦ by rw [map_add]; exact M.add_mem ha hb)
      (fun c a ha ↦ by rw [map_smul]; exact M.smul_mem c ha) fun i ↦ by
        rcases i with _ | k
        · dsimp only [u, donoghuePairVec]
          rw [mul_zero, zero_add, map_add, map_smul,
            adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
              (by omega),
            adjoint_forwardWeightedShift_pow_basis_of_lt e isPosBoundedWeight_donoghueWeight
              (by omega), smul_zero, add_zero]
          exact M.zero_mem
        · dsimp only [u, donoghuePairVec]
          rw [map_add, map_smul,
            adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
              (by nlinarith),
            adjoint_forwardWeightedShift_pow_basis_of_le e isPosBoundedWeight_donoghueWeight
              (by nlinarith),
            show l * (k + 1) - l = l * k by rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel],
            show l * (k + 1) + 1 - l = l * k + 1 by rw [Nat.mul_add, Nat.mul_one]; omega,
            smul_smul, ← Complex.ofReal_mul]
          have hid :
              donoghueWeight (l * (k + 1)) * weightProd donoghueWeight (l * k) (l * (k + 1)) =
                weightProd donoghueWeight (l * k + 1) (l * (k + 1) + 1) *
                  donoghueWeight (l * k) := by
            rw [mul_comm (donoghueWeight (l * (k + 1))),
              ← weightProd_succ_right donoghueWeight (by nlinarith),
              mul_comm _ (donoghueWeight (l * k)),
              ← weightProd_succ_left donoghueWeight (by nlinarith)]
          rw [hid, Complex.ofReal_mul, ← smul_smul, ← smul_add]; exact M.smul_mem _ (hu_mem k)
  have hnot_res : ∃ x ∈ M, residueProj e l 0 x ∉ M := by
    refine ⟨u 0, hu_mem 0, ?_⟩
    dsimp only [u, donoghuePairVec]
    rw [mul_zero, zero_add, donoghueWeight_apply, pow_zero, Complex.ofReal_one, one_smul,
      map_add, residueProj_basis, residueProj_basis, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [↓reduceIte, one_ne_zero, add_zero]; exact he_not_mem 0
  exact ⟨fun htop ↦ he_not_mem 0 (htop.symm ▸ trivial), hM_inf, hM_inv, he_not_mem, hnot_res⟩

/-- Explicit counterexample on Donoghue's shift (`donoghueWeight`, which satisfies both
`IsYadavChatterjeeWeight` and `IsNikolskiiWeight`): `donoghuePairSubspace e 2` is proper,
infinite-dimensional, and `(T†) ^ 2`-invariant, yet contains no basis vector `e k` and hence does
not have any of the coordinate-aligned spanning forms. -/
theorem donoghue_adjoint_sq_counterexample (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    ∃ M : ClosedSubmodule ℂ H, M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
      (∀ x ∈ M, ((T†) ^ 2) x ∈ M) ∧
      (∀ k : ℕ, e k ∉ M) ∧
      (∃ x ∈ M, residueProj e 2 0 x ∉ M) ∧
      ¬ ((∃ t : ℕ, (t = 0 ∨ t = 1) ∧
          M = closedBasisSpan e (Set.range fun i : ℕ ↦ 2 * i + t)) ∨
        (∃ n t : ℕ, (t = 0 ∨ t = 1) ∧
          M = initialClosedSubspace e (2 * n + 1 + t) ⊔
            closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)})) := by
  intro T
  obtain ⟨hM_top, hM_inf, hM_inv, hno_e, hnot_res⟩ :=
    donoghuePairSubspace_properties e (l := 2) (by decide)
  refine ⟨donoghuePairSubspace e 2, hM_top, hM_inf, hM_inv, hno_e, hnot_res, ?_⟩
  rintro (⟨t, _, hM⟩ | ⟨n, t, _, hM⟩)
  · exact hno_e t (hM ▸ basis_mem_closedBasisSpan e ⟨0, by simp⟩)
  · exact hno_e 0 (hM ▸ le_sup_left (a := initialClosedSubspace e (2 * n + 1 + t))
      (b := closedBasisSpan e {2 * i + (1 - t) | (i : ℕ) (_ : n + 1 + t ≤ i)})
      ((mem_initialClosedSubspace_iff e _ (e 0)).mpr (basis_mem_initialSubspace e (Nat.zero_le _))))

end DonoghueCounterexample

end Papers.arxiv_2205_00252
