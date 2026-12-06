module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Sang T. Truong, Jeffrey
   Uhlmann, "A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint
   for Recommendation System", arXiv:2206.13355 (v1), https://arxiv.org/abs/2206.13355v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for Latent-Invariant Tensor Completion

Core carriers, subtensor indexing, multiplicative and log-space latent scaling operators,
learning latent invariance (LLI) equilibrium constraints, and full-support structures for
multi-dimensional rectangular real tensors.

## Main declarations

- `RTensor`: real-valued `D`-dimensional rectangular tensor `((d : Fin D) → Fin (I d)) → ℝ`.
- `obsIndices`, `unobsIndices`: observed (`A i ≠ 0`) and unobserved (`A i = 0`) multi-indices.
- `SubtensorIdx`: partial multi-indices for `k`-dimensional subtensors fixing `D - k` modes
  (`some`) and leaving `k` modes free (`none`).
- `latentScale`: multiplicative latent scaling `Z *_k A` across `k`-dimensional subtensors.
- `logLatentShift`: additive log-space latent shift `a[i] + ∑_{p : i ∈ A[p]} z_p`.
- `IsLLISolution`: equilibrium condition `A' = Z *_k A`, `Z > 0`, and unit observed subtensor
  products.
- `IsLogLLISolution`: equivalent additive log-space LLI equilibrium condition on observed entries.
- `IsFullySupported`: full-support condition requiring `2^D - 1` observed hypercube-corner
  neighbors around every unobserved entry.

## Source correspondence

- `RTensor`, `obsIndices`, `unobsIndices`, `SubtensorIdx`, `latentScale`, `logLatentShift`,
  `IsLLISolution`, `IsLogLLISolution`: `main.tex` Section 3.1
  (Eq. (5) at `main.tex:138–144` and log-space Eq. (6) at `main.tex:148–150`).
- `IsFullySupported`: `main.tex` Section 3.3.1, Definition 1 (`main.tex:233–236`).

## Source notes

In `main.tex`, Section 3.1 line 123 sentence 1 and line 272
accidentally write "`k` non-null" components, whereas line 123 sentence 2 ("A `k`-dimensional
subtensor ... spans all the `k` null components"), Eq. (4) (`main.tex:130–135`, `D = 3, k = 1`),
Theorem 4 (`k = D - 1`), Definition 3 (`k = D - 1`), Corollaries 1 & 3 (`D = 3, k = 2`), and
Section 5.2 (`D = 3, k = 2`) consistently treat `k` as the number of free (`none`) modes (the
subtensor dimension). `SubtensorIdx I k` follows this primary convention of `k` free (`none`)
modes and `D - k` fixed (`some`) modes.
-/

namespace Papers.arxiv_2206_13355

public section

/-- A `D`-dimensional real-valued tensor with mode dimensions `I : Fin D → ℕ`. -/
abbrev RTensor {D : ℕ} (I : Fin D → ℕ) : Type :=
  ((d : Fin D) → Fin (I d)) → ℝ

/-- A tensor has strictly positive observed entries when `A i ≠ 0` implies `0 < A i`. -/
def IsPosOnObs {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) : Prop :=
  ∀ i, A i ≠ 0 → 0 < A i

theorem isPosOnObs_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    IsPosOnObs A = ∀ i, A i ≠ 0 → 0 < A i := by
  rfl

theorem isPosOnObs_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} :
    IsPosOnObs A ↔ ∀ i, A i ≠ 0 → 0 < A i := by
  exact Iff.rfl

theorem IsPosOnObs.pos_of_ne_zero {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    (hA : IsPosOnObs A) {i : (d : Fin D) → Fin (I d)} (hi : A i ≠ 0) : 0 < A i :=
  hA i hi

theorem IsPosOnObs.nonneg {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    (hA : IsPosOnObs A) (i : (d : Fin D) → Fin (I d)) : 0 ≤ A i := by
  by_cases hi : A i = 0
  · simp [hi]
  · exact le_of_lt (hA i hi)

/-- The finite set of observed multi-indices `A^{obs} = {i | A[i] ≠ 0}`. -/
noncomputable def obsIndices {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    Finset ((d : Fin D) → Fin (I d)) :=
  by classical exact Finset.univ.filter fun i ↦ A i ≠ 0

theorem obsIndices_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    obsIndices A = by classical exact Finset.univ.filter fun i ↦ A i ≠ 0 := by
  rfl

@[simp]
theorem mem_obsIndices {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    {i : (d : Fin D) → Fin (I d)} :
    i ∈ obsIndices A ↔ A i ≠ 0 := by
  classical
  simp [obsIndices]

/-- The finite set of unobserved multi-indices `A^{unobs} = {i | A[i] = 0}`. -/
noncomputable def unobsIndices {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    Finset ((d : Fin D) → Fin (I d)) :=
  by classical exact Finset.univ.filter fun i ↦ A i = 0

theorem unobsIndices_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    unobsIndices A = by classical exact Finset.univ.filter fun i ↦ A i = 0 := by
  rfl

@[simp]
theorem mem_unobsIndices {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    {i : (d : Fin D) → Fin (I d)} :
    i ∈ unobsIndices A ↔ A i = 0 := by
  classical
  simp [unobsIndices]

theorem not_mem_obsIndices_iff_mem_unobsIndices {D : ℕ} {I : Fin D → ℕ}
    {A : RTensor I} {i : (d : Fin D) → Fin (I d)} :
    i ∉ obsIndices A ↔ i ∈ unobsIndices A := by
  simp

/-- A partial multi-index of length `D` with `k` free (`none`) coordinates and `D - k` fixed
(`some`) coordinates, indexing a `k`-dimensional subtensor slice. -/
@[ext]
structure SubtensorIdx {D : ℕ} (I : Fin D → ℕ) (k : ℕ) : Type where
  /-- Coordinate assignment (`some v` for fixed modes, `none` for free modes). -/
  coords : (d : Fin D) → Option (Fin (I d))
  /-- Exactly `k` coordinates are free (`none`). -/
  card_eq : (Finset.univ.filter fun d ↦ (coords d).isNone).card = k

noncomputable instance instFintypeSubtensorIdx {D : ℕ} (I : Fin D → ℕ) (k : ℕ) :
    Fintype (SubtensorIdx I k) :=
  Fintype.ofEquiv
    { p : (d : Fin D) → Option (Fin (I d)) //
        (Finset.univ.filter fun d ↦ (p d).isNone).card = k }
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun p ↦ ⟨p.coords, p.card_eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

noncomputable instance instDecidableEqSubtensorIdx {D : ℕ} (I : Fin D → ℕ) (k : ℕ) :
    DecidableEq (SubtensorIdx I k) :=
  Classical.decEq _

/-- Every positive-dimensional subtensor has at least one free (`none`) coordinate. -/
theorem SubtensorIdx.exists_coords_eq_none {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (hk : 0 < k) (p : SubtensorIdx I k) :
    ∃ d : Fin D, p.coords d = none := by
  have hpos : 0 < (Finset.univ.filter fun d ↦ (p.coords d).isNone).card := by
    rw [p.card_eq]
    exact hk
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  exact ⟨d, Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hd).2⟩

/-- Membership `i ∈ A[p]` of a full multi-index `i` in the subtensor indexed by `p`. -/
def memSubtensor {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (i : (d : Fin D) → Fin (I d)) (p : SubtensorIdx I k) : Prop :=
  ∀ d v, p.coords d = some v → i d = v

theorem memSubtensor_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (i : (d : Fin D) → Fin (I d)) (p : SubtensorIdx I k) :
    memSubtensor i p = ∀ d v, p.coords d = some v → i d = v := by rfl

@[simp]
theorem memSubtensor_iff {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {i : (d : Fin D) → Fin (I d)} {p : SubtensorIdx I k} :
    memSubtensor i p ↔ ∀ d v, p.coords d = some v → i d = v := by
  exact Iff.rfl

/-- The observed multi-indices lying inside subtensor `A[p]`. -/
noncomputable def subtensorObsIndices {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) :
    Finset ((d : Fin D) → Fin (I d)) :=
  by classical exact (obsIndices A).filter fun i ↦ memSubtensor i p

theorem subtensorObsIndices_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (A : RTensor I) (p : SubtensorIdx I k) :
    subtensorObsIndices A p =
      by classical exact (obsIndices A).filter fun i ↦ memSubtensor i p := by rfl

@[simp]
theorem mem_subtensorObsIndices {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {A : RTensor I} {p : SubtensorIdx I k} {i : (d : Fin D) → Fin (I d)} :
    i ∈ subtensorObsIndices A p ↔ i ∈ obsIndices A ∧ memSubtensor i p := by
  classical
  simp [subtensorObsIndices]

/-- The finite set of `k`-dimensional subtensors containing multi-index `i`. -/
noncomputable def containingSubtensors {D : ℕ} {I : Fin D → ℕ} (k : ℕ)
    (i : (d : Fin D) → Fin (I d)) : Finset (SubtensorIdx I k) :=
  by classical exact Finset.univ.filter fun p ↦ memSubtensor i p

theorem containingSubtensors_def {D : ℕ} {I : Fin D → ℕ} (k : ℕ)
    (i : (d : Fin D) → Fin (I d)) :
    containingSubtensors k i =
      by classical exact Finset.univ.filter fun p ↦ memSubtensor i p := by
  rfl

@[simp]
theorem mem_containingSubtensors {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {i : (d : Fin D) → Fin (I d)} {p : SubtensorIdx I k} :
    p ∈ containingSubtensors k i ↔ memSubtensor i p := by
  classical
  simp [containingSubtensors]

/-- The latent scaling action `Z *_k A` multiplying each entry `A[i]` by the product of
scaling factors `Z[p]` over all subtensors `p` containing `i`. -/
noncomputable def latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (Z : SubtensorIdx I k → ℝ) (A : RTensor I) : RTensor I :=
  fun i ↦ (∏ p ∈ containingSubtensors k i, Z p) * A i

theorem latentScale_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (Z : SubtensorIdx I k → ℝ) (A : RTensor I) :
    latentScale Z A = fun i ↦ (∏ p ∈ containingSubtensors k i, Z p) * A i := by rfl

@[simp]
theorem latentScale_apply {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (Z : SubtensorIdx I k → ℝ) (A : RTensor I) (i : (d : Fin D) → Fin (I d)) :
    latentScale Z A i = (∏ p ∈ containingSubtensors k i, Z p) * A i := by rfl

@[simp]
theorem latentScale_one {D : ℕ} {I : Fin D → ℕ} {k : ℕ} (A : RTensor I) :
    latentScale (fun _ : SubtensorIdx I k ↦ (1 : ℝ)) A = A := by
  ext i
  simp

theorem latentScale_mul {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (Z₁ Z₂ : SubtensorIdx I k → ℝ) (A : RTensor I) :
    latentScale (fun p ↦ Z₁ p * Z₂ p) A = latentScale Z₁ (latentScale Z₂ A) := by
  ext i
  simp [Finset.prod_mul_distrib, mul_assoc]

theorem latentScale_hadamard {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (Z₁ Z₂ : SubtensorIdx I k → ℝ) (A : RTensor I) :
    latentScale (fun p ↦ Z₁ p * Z₂ p) A = latentScale Z₁ (latentScale Z₂ A) :=
  latentScale_mul Z₁ Z₂ A

theorem latentScale_pos_of_pos {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, 0 < Z p)
    {A : RTensor I} {i : (d : Fin D) → Fin (I d)} (hi : 0 < A i) :
    0 < latentScale Z A i := by
  rw [latentScale_apply]
  exact mul_pos (Finset.prod_pos fun p _ ↦ hZ p) hi

theorem latentScale_ne_zero_iff {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, Z p ≠ 0)
    (A : RTensor I) (i : (d : Fin D) → Fin (I d)) :
    latentScale Z A i ≠ 0 ↔ A i ≠ 0 := by
  rw [latentScale_apply, mul_ne_zero_iff]
  refine ⟨fun h ↦ h.2, fun hi ↦ ⟨?_, hi⟩⟩
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ hZ p

theorem isPosOnObs_latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {A : RTensor I} (hA : IsPosOnObs A)
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, 0 < Z p) :
    IsPosOnObs (latentScale Z A) := by
  intro i hi
  have hAi : A i ≠ 0 := (latentScale_ne_zero_iff (fun p ↦ ne_of_gt (hZ p)) A i).mp hi
  exact latentScale_pos_of_pos hZ (hA i hAi)

theorem obsIndices_latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, Z p ≠ 0) (A : RTensor I) :
    obsIndices (latentScale Z A) = obsIndices A := by
  ext i
  simp only [mem_obsIndices, latentScale_ne_zero_iff hZ]

theorem unobsIndices_latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, Z p ≠ 0) (A : RTensor I) :
    unobsIndices (latentScale Z A) = unobsIndices A := by
  ext i
  simp only [mem_unobsIndices, ← not_iff_not, ← ne_eq, latentScale_ne_zero_iff hZ]

theorem subtensorObsIndices_latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {Z : SubtensorIdx I k → ℝ} (hZ : ∀ p, Z p ≠ 0)
    (A : RTensor I) (q : SubtensorIdx I k) :
    subtensorObsIndices (latentScale Z A) q = subtensorObsIndices A q := by
  rw [subtensorObsIndices_def _ q, subtensorObsIndices_def A q, obsIndices_latentScale hZ]

/-- The additive log-space latent shift `a[i] + ∑_{p : i ∈ A[p]} z[p]`. -/
noncomputable def logLatentShift {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (z : SubtensorIdx I k → ℝ) (a : RTensor I) : RTensor I :=
  fun i ↦ a i + ∑ p ∈ containingSubtensors k i, z p

theorem logLatentShift_def {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (z : SubtensorIdx I k → ℝ) (a : RTensor I) :
    logLatentShift z a = fun i ↦ a i + ∑ p ∈ containingSubtensors k i, z p := by rfl

@[simp]
theorem logLatentShift_apply {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    (z : SubtensorIdx I k → ℝ) (a : RTensor I) (i : (d : Fin D) → Fin (I d)) :
    logLatentShift z a i = a i + ∑ p ∈ containingSubtensors k i, z p := by rfl

theorem exp_logLatentShift_eq_latentScale {D : ℕ} {I : Fin D → ℕ} {k : ℕ}
    {A : RTensor I} (hA : IsPosOnObs A) (z : SubtensorIdx I k → ℝ)
    {i : (d : Fin D) → Fin (I d)} (hi : i ∈ obsIndices A) :
    Real.exp (logLatentShift z (fun j ↦ Real.log (A j)) i) =
      latentScale (fun p ↦ Real.exp (z p)) A i := by
  have hpos : 0 < A i := hA i (mem_obsIndices.mp hi)
  rw [logLatentShift_apply z, Real.exp_add, Real.exp_log hpos, Real.exp_sum,
    latentScale_apply, mul_comm]

/-- A pair `(A', Z)` solves the Learning Latent Invariance (LLI) constraint system for `(A, k)`
when `A' = Z *_k A`, `Z` is strictly positive, and the product of observed entries of `A'` on
every subtensor `p` equals `1`. -/
def IsLLISolution {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (A' : RTensor I) (Z : SubtensorIdx I k → ℝ) : Prop :=
  A' = latentScale Z A ∧ (∀ p, 0 < Z p) ∧
    ∀ p : SubtensorIdx I k, ∏ i ∈ subtensorObsIndices A p, A' i = 1

theorem isLLISolution_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (A' : RTensor I) (Z : SubtensorIdx I k → ℝ) :
    IsLLISolution A k A' Z =
      (A' = latentScale Z A ∧ (∀ p, 0 < Z p) ∧
        ∀ p : SubtensorIdx I k, ∏ i ∈ subtensorObsIndices A p, A' i = 1) := by rfl

theorem isLLISolution_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} :
    IsLLISolution A k A' Z ↔
      A' = latentScale Z A ∧ (∀ p, 0 < Z p) ∧
        ∀ p : SubtensorIdx I k, ∏ i ∈ subtensorObsIndices A p, A' i = 1 := by
  exact Iff.rfl

theorem IsLLISolution.eq_latentScale {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (h : IsLLISolution A k A' Z) :
    A' = latentScale Z A :=
  h.1

theorem IsLLISolution.scale_pos {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ}
    (h : IsLLISolution A k A' Z) (p : SubtensorIdx I k) :
    0 < Z p :=
  h.2.1 p

theorem IsLLISolution.subtensor_prod_eq_one {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ}
    (h : IsLLISolution A k A' Z) (p : SubtensorIdx I k) :
    ∏ i ∈ subtensorObsIndices A p, A' i = 1 :=
  h.2.2 p

theorem IsLLISolution.obsIndices_eq {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (h : IsLLISolution A k A' Z) :
    obsIndices A' = obsIndices A := by
  rw [h.eq_latentScale]
  exact obsIndices_latentScale (fun p ↦ (h.scale_pos p).ne') A

theorem IsLLISolution.isPosOnObs {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {A' : RTensor I} {Z : SubtensorIdx I k → ℝ} (h : IsLLISolution A k A' Z) (hA : IsPosOnObs A) :
    IsPosOnObs A' := by
  rw [h.eq_latentScale]
  exact isPosOnObs_latentScale hA h.scale_pos

/-- A pair `(a', z)` solves the additive log-space Learning Latent Invariance (LLI) constraint
system for `(A, k)` when `a'[i] = log(A[i]) + ∑_{p : i ∈ A[p]} z[p]` on observed indices and the
sum of `a'` over observed entries of every `k`-dimensional subtensor `p` equals `0`. -/
def IsLogLLISolution {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (a' : RTensor I) (z : SubtensorIdx I k → ℝ) : Prop :=
  (∀ i ∈ obsIndices A, a' i = logLatentShift z (fun j ↦ Real.log (A j)) i) ∧
    ∀ p : SubtensorIdx I k, ∑ i ∈ subtensorObsIndices A p, a' i = 0

theorem isLogLLISolution_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (a' : RTensor I) (z : SubtensorIdx I k → ℝ) :
    IsLogLLISolution A k a' z =
      ((∀ i ∈ obsIndices A, a' i = logLatentShift z (fun j ↦ Real.log (A j)) i) ∧
        ∀ p : SubtensorIdx I k, ∑ i ∈ subtensorObsIndices A p, a' i = 0) := by rfl

theorem isLogLLISolution_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {a' : RTensor I} {z : SubtensorIdx I k → ℝ} :
    IsLogLLISolution A k a' z ↔
      (∀ i ∈ obsIndices A, a' i = logLatentShift z (fun j ↦ Real.log (A j)) i) ∧
        ∀ p : SubtensorIdx I k, ∑ i ∈ subtensorObsIndices A p, a' i = 0 := by
  exact Iff.rfl

/-- For a tensor with positive observed entries, solving the additive log-space LLI constraints
is equivalent to solving the multiplicative LLI constraints via exponentiation. -/
theorem isLogLLISolution_iff_isLLISolution {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    (hA : IsPosOnObs A) {k : ℕ} {a' : RTensor I} {z : SubtensorIdx I k → ℝ} :
    IsLogLLISolution A k a' z ↔
      IsLLISolution A k
        (fun i ↦ if i ∈ obsIndices A then Real.exp (a' i) else 0)
        (fun p ↦ Real.exp (z p)) := by
  constructor
  · rintro ⟨hshift, hsum⟩
    refine ⟨?_, fun p ↦ Real.exp_pos (z p), ?_⟩
    · ext i
      by_cases hi : i ∈ obsIndices A
      · simp only [hi, ↓reduceIte]
        rw [hshift i hi, exp_logLatentShift_eq_latentScale hA z hi]
      · have hAi : A i = 0 := not_not.mp (mt mem_obsIndices.mpr hi)
        simp only [hi, ↓reduceIte, latentScale_apply, hAi, mul_zero]
    · intro p
      have hprod :
          ∏ i ∈ subtensorObsIndices A p,
              (if i ∈ obsIndices A then Real.exp (a' i) else 0) =
            ∏ i ∈ subtensorObsIndices A p, Real.exp (a' i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hobs := (mem_subtensorObsIndices.mp hi).1
          simp only [hobs, ↓reduceIte]
      rw [hprod, ← Real.exp_sum, hsum p, Real.exp_zero]
  · rintro ⟨hscale, -, hprod⟩
    constructor
    · intro i hi
      have hfi := congr_fun hscale i
      simp only [hi, ↓reduceIte] at hfi
      rw [← exp_logLatentShift_eq_latentScale hA z hi] at hfi
      exact Real.exp_injective hfi
    · intro p
      have hp := hprod p
      have hcongr :
          ∏ i ∈ subtensorObsIndices A p,
              (if i ∈ obsIndices A then Real.exp (a' i) else 0) =
            ∏ i ∈ subtensorObsIndices A p, Real.exp (a' i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hobs := (mem_subtensorObsIndices.mp hi).1
          simp only [hobs, ↓reduceIte]
      rw [hcongr, ← Real.exp_sum, ← Real.exp_zero] at hp
      exact Real.exp_injective hp

/-- A strictly positive subtensor scaling vector `T` belongs to the gauge kernel of `(A, k)`
when the product of `T[p]` over all subtensors `p` containing `i` equals `1` for every
observed index `i ∈ A^{obs}`. -/
def IsKernelScaling {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (T : SubtensorIdx I k → ℝ) : Prop :=
  (∀ p, 0 < T p) ∧ ∀ i ∈ obsIndices A, ∏ p ∈ containingSubtensors k i, T p = 1

theorem isKernelScaling_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) (k : ℕ)
    (T : SubtensorIdx I k → ℝ) :
    IsKernelScaling A k T =
      ((∀ p, 0 < T p) ∧ ∀ i ∈ obsIndices A, ∏ p ∈ containingSubtensors k i, T p = 1) := by rfl

theorem isKernelScaling_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} {k : ℕ}
    {T : SubtensorIdx I k → ℝ} :
    IsKernelScaling A k T ↔
      (∀ p, 0 < T p) ∧ ∀ i ∈ obsIndices A, ∏ p ∈ containingSubtensors k i, T p = 1 := by
  exact Iff.rfl

/-- The hypercube-corner multi-index obtained from `i` by shifting each coordinate `d` where
`Δ d = true` by `s d > 0`. -/
def cornerIdx {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) (s : Fin D → ℕ)
    (hs : ∀ d, (i d).1 + s d < I d) (Δ : Fin D → Bool) :
    (d : Fin D) → Fin (I d) :=
  fun d ↦ if Δ d then ⟨(i d).1 + s d, hs d⟩ else i d

theorem cornerIdx_def {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) (s : Fin D → ℕ)
    (hs : ∀ d, (i d).1 + s d < I d) (Δ : Fin D → Bool) :
    cornerIdx i s hs Δ = fun d ↦ if Δ d then ⟨(i d).1 + s d, hs d⟩ else i d := by
  rfl

@[simp]
theorem cornerIdx_apply {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) (s : Fin D → ℕ)
    (hs : ∀ d, (i d).1 + s d < I d) (Δ : Fin D → Bool) (d : Fin D) :
    cornerIdx i s hs Δ d = if Δ d then ⟨(i d).1 + s d, hs d⟩ else i d := by
  rfl

@[simp]
theorem cornerIdx_false {D : ℕ} {I : Fin D → ℕ}
    (i : (d : Fin D) → Fin (I d)) (s : Fin D → ℕ)
    (hs : ∀ d, (i d).1 + s d < I d) :
    cornerIdx i s hs (fun _ ↦ false) = i := by
  ext d
  simp

/-- A tensor `A` is fully supported when every unobserved entry `i ∈ A^{unobs}` is accompanied
by `2^D - 1` observed entries forming a positive stride box `i + Δ ⊙ s` (`Δ ≠ 0`, `s_d > 0`). -/
def IsFullySupported {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) : Prop :=
  ∀ i ∈ unobsIndices A,
    ∃ (s : Fin D → ℕ) (hs : ∀ d, 0 < s d ∧ (i d).1 + s d < I d),
      ∀ Δ : Fin D → Bool, Δ ≠ (fun _ ↦ false) →
        cornerIdx i s (fun d ↦ (hs d).2) Δ ∈ obsIndices A

theorem isFullySupported_def {D : ℕ} {I : Fin D → ℕ} (A : RTensor I) :
    IsFullySupported A =
      ∀ i ∈ unobsIndices A,
        ∃ (s : Fin D → ℕ) (hs : ∀ d, 0 < s d ∧ (i d).1 + s d < I d),
          ∀ Δ : Fin D → Bool, Δ ≠ (fun _ ↦ false) →
            cornerIdx i s (fun d ↦ (hs d).2) Δ ∈ obsIndices A := by
  rfl

theorem isFullySupported_iff {D : ℕ} {I : Fin D → ℕ} {A : RTensor I} :
    IsFullySupported A ↔
      ∀ i ∈ unobsIndices A,
        ∃ (s : Fin D → ℕ) (hs : ∀ d, 0 < s d ∧ (i d).1 + s d < I d),
          ∀ Δ : Fin D → Bool, Δ ≠ (fun _ ↦ false) →
            cornerIdx i s (fun d ↦ (hs d).2) Δ ∈ obsIndices A := by
  exact Iff.rfl

theorem isFullySupported_of_ne_zero {D : ℕ} {I : Fin D → ℕ} {A : RTensor I}
    (hA : ∀ i, A i ≠ 0) : IsFullySupported A := by
  intro i hi
  exact absurd (mem_unobsIndices.mp hi) (hA i)

end

end Papers.arxiv_2206_13355
