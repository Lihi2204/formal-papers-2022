module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Multi-Affine Functions and Block Updates on `PiLp 2`

This module develops block-update operations and multi-affine function infrastructure on finite
product spaces `PiLp 2 E`, supporting the formalization of Hu--Liu (`arXiv:2206.04844`), *The
Exactness of the $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
Complementarity Constraints*:

- **Block updates on `PiLp 2`**: coordinatewise block replacement
  `Papers.arxiv_2206_04844.blockUpdate` with its evaluation, membership, and continuity API
  (`Papers.arxiv_2206_04844.continuous_blockUpdate`).
- **Multi-affine functions**: `Papers.arxiv_2206_04844.IsMultiAffine` on dependent Pi types and
  `Papers.arxiv_2206_04844.IsMultiAffineLp` on `PiLp 2 E`, constructive affine block restrictions
  (`IsMultiAffine.affineMap`, `IsMultiAffineLp.affineMap`), closure under constants, linear
  combinations, finite sums, coordinatewise affine functionals, and off-diagonal bilinear/inner
  product pairings, plus continuity in finite dimensions (`IsMultiAffine.continuous`,
  `IsMultiAffineLp.continuous`).

## Main declarations

- `Papers.arxiv_2206_04844.blockUpdate`, `Papers.arxiv_2206_04844.continuous_blockUpdate`
- `Papers.arxiv_2206_04844.IsMultiAffine`,
  `Papers.arxiv_2206_04844.IsMultiAffine.affineMap`,
  `Papers.arxiv_2206_04844.IsMultiAffine.continuous`
- `Papers.arxiv_2206_04844.IsMultiAffineLp`,
  `Papers.arxiv_2206_04844.IsMultiAffineLp.affineMap`,
  `Papers.arxiv_2206_04844.IsMultiAffineLp.continuous`

## Source correspondence

Source: `L1EP-submit.tex` (`arXiv:2206.04844v1`):
- Section 1 (`L1EP-submit.tex:150`), Section 3 (`L1EP-submit.tex:327–345`): `blockUpdate`,
  `IsMultiAffine`, `IsMultiAffineLp`.
- Eq. (3.1) (`L1EP-submit.tex:334–337`), Eq. (3.3) (`L1EP-submit.tex:394–397`):
  `IsMultiAffineLp.affineMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_04844

open Optimization Set Finset Function
open scoped RealInnerProductSpace

/-! ### Block updates on `PiLp 2` -/

section BlockUpdate

variable {ι : Type*} {E : ι → Type*} [DecidableEq ι]

/-- Replaces the `i`-th block of `z : PiLp 2 E` with `u : E i`, keeping all other blocks
unchanged. -/
@[expose, nolint defsWithUnderscore]
def blockUpdate (z : PiLp 2 E) (i : ι) (u : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update z.ofLp i u)

/-- Definitional unfolding of `Papers.arxiv_2206_04844.blockUpdate`. -/
theorem blockUpdate_def (z : PiLp 2 E) (i : ι) (u : E i) :
    blockUpdate z i u = WithLp.toLp 2 (Function.update z.ofLp i u) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2206_04844.blockUpdate`. -/
theorem blockUpdate_apply (z : PiLp 2 E) (i : ι) (u : E i) (j : ι) :
    blockUpdate z i u j = Function.update z.ofLp i u j :=
  rfl

/-- Evaluating `blockUpdate z i u` at the updated index `i` returns `u`. -/
@[simp]
theorem blockUpdate_self (z : PiLp 2 E) (i : ι) (u : E i) :
    blockUpdate z i u i = u :=
  Function.update_self i u z.ofLp

/-- Evaluating `blockUpdate z i u` at an index `j ≠ i` returns `z j`. -/
@[simp]
theorem blockUpdate_of_ne (z : PiLp 2 E) {i j : ι} (h : j ≠ i) (u : E i) :
    blockUpdate z i u j = z j :=
  Function.update_of_ne h u z.ofLp

/-- Updating block `i` of `z` with its existing value `z i` returns `z`. -/
@[simp]
theorem blockUpdate_self_eq (z : PiLp 2 E) (i : ι) :
    blockUpdate z i (z i) = z :=
  PiLp.ext fun j ↦ by
    rcases eq_or_ne j i with rfl | h
    · exact blockUpdate_self z j (z j)
    · exact blockUpdate_of_ne z h (z i)

/-- Updating the same block `i` twice overwrites the first update. -/
@[simp]
theorem blockUpdate_idem (z : PiLp 2 E) (i : ι) (u v : E i) :
    blockUpdate (blockUpdate z i u) i v = blockUpdate z i v :=
  PiLp.ext fun j ↦ by
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]

/-- Block updates at distinct indices `i ≠ j` commute. -/
theorem blockUpdate_comm (z : PiLp 2 E) {i j : ι} (hij : i ≠ j) (u : E i) (v : E j) :
    blockUpdate (blockUpdate z i u) j v = blockUpdate (blockUpdate z j v) i u :=
  PiLp.ext fun k ↦ by
    rcases eq_or_ne k j with rfl | hkj <;> rcases eq_or_ne k i with rfl | hki
    · exact (hij rfl).elim
    · simp [hij.symm]
    · simp [hij]
    · simp [hkj, hki]

/-- Unconditional membership characterization for `blockUpdate` in `Optimization.productSet`. -/
theorem mem_productSet_blockUpdate_iff {Ω : ∀ k, Set (E k)} {z : PiLp 2 E} {i : ι} {u : E i} :
    blockUpdate z i u ∈ productSet Ω ↔ u ∈ Ω i ∧ ∀ j ≠ i, z j ∈ Ω j := by
  simp only [mem_productSet_iff]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩,
    fun ⟨hu, hz⟩ j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using hu
  · simpa [hj] using hz j hj

/-- Membership of `blockUpdate z i u` in `Optimization.productSet Ω` when `z ∈ productSet Ω`. -/
theorem mem_productSet_blockUpdate {Ω : ∀ k, Set (E k)} {z : PiLp 2 E} (hz : z ∈ productSet Ω)
    (i : ι) (u : E i) : blockUpdate z i u ∈ productSet Ω ↔ u ∈ Ω i := by
  rw [mem_productSet_blockUpdate_iff]
  exact and_iff_left fun j _ ↦ mem_productSet_iff.mp hz j

/-- Updating a single coordinate block `u ↦ blockUpdate z i u` is continuous. -/
theorem continuous_blockUpdate [∀ k, TopologicalSpace (E k)] (z : PiLp 2 E) (i : ι) :
    Continuous (fun u : E i ↦ blockUpdate z i u) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne hji]
    exact continuous_const

end BlockUpdate

/-! ### Multi-affine functions -/

section MultiAffine

variable {ι : Type*} {E : ι → Type*} [DecidableEq ι]
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- A real-valued function on `∀ i, E i` is **multi-affine** if it preserves every affine
combination `a • u + b • v` (`a + b = 1`) in each coordinate block `i` with all other blocks
fixed. -/
@[expose, nolint defsWithUnderscore]
def IsMultiAffine (f : (∀ i, E i) → ℝ) : Prop :=
  ∀ (z : ∀ i, E i) (i : ι) (u v : E i) (a b : ℝ), a + b = 1 →
    f (Function.update z i (a • u + b • v)) =
      a * f (Function.update z i u) + b * f (Function.update z i v)

/-- Definitional unfolding of `Papers.arxiv_2206_04844.IsMultiAffine`. -/
theorem isMultiAffine_def (f : (∀ i, E i) → ℝ) :
    IsMultiAffine f =
      (∀ (z : ∀ i, E i) (i : ι) (u v : E i) (a b : ℝ), a + b = 1 →
        f (Function.update z i (a • u + b • v)) =
          a * f (Function.update z i u) + b * f (Function.update z i v)) :=
  rfl

/-- Characterization of `Papers.arxiv_2206_04844.IsMultiAffine`. -/
theorem isMultiAffine_iff {f : (∀ i, E i) → ℝ} :
    IsMultiAffine f ↔
      ∀ (z : ∀ i, E i) (i : ι) (u v : E i) (a b : ℝ), a + b = 1 →
        f (Function.update z i (a • u + b • v)) =
          a * f (Function.update z i u) + b * f (Function.update z i v) :=
  Iff.rfl

/-- Constructive `ℝ`-affine restriction `u ↦ f (Function.update z i u)` of a multi-affine
function `f` along coordinate block `i` with the remaining blocks fixed at `z`. -/
@[expose, nolint defsWithUnderscore]
def IsMultiAffine.affineMap {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f)
    (z : ∀ i, E i) (i : ι) : E i →ᵃ[ℝ] ℝ :=
  have hsmul : ∀ (c : ℝ) (u : E i),
      f (Function.update z i (c • u)) - f (Function.update z i 0) =
        c * (f (Function.update z i u) - f (Function.update z i 0)) := fun c u ↦ by
    have h1 : c + (1 - c) = 1 := by ring
    have h := hf z i u 0 c (1 - c) h1
    rw [smul_zero, add_zero] at h
    rw [h]
    ring
  have hadd : ∀ (u v : E i),
      f (Function.update z i (u + v)) - f (Function.update z i 0) =
        (f (Function.update z i u) - f (Function.update z i 0)) +
          (f (Function.update z i v) - f (Function.update z i 0)) := fun u v ↦ by
    have huv : u + v = (2 : ℝ) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [huv, hsmul 2, hf z i u v (1 / 2) (1 / 2) (by norm_num)]
    ring
  { toFun := fun u ↦ f (Function.update z i u)
    linear :=
      { toFun := fun u ↦ f (Function.update z i u) - f (Function.update z i 0)
        map_add' := hadd
        map_smul' := hsmul }
    map_vadd' := fun p v ↦ by
      have hpv := hadd v p
      simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
      linarith }

/-- Evaluation of `IsMultiAffine.affineMap` at `u : E i`. -/
@[simp]
theorem IsMultiAffine.affineMap_apply {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f)
    (z : ∀ i, E i) (i : ι) (u : E i) :
    hf.affineMap z i u = f (Function.update z i u) :=
  rfl

/-- Every constant function is multi-affine. -/
theorem isMultiAffine_const (c : ℝ) : IsMultiAffine (fun _ : ∀ i, E i ↦ c) := by
  intro _ _ _ _ a b hab
  calc
    c = (a + b) * c := by rw [hab, one_mul]
    _ = a * c + b * c := add_mul a b c

/-- The pointwise sum of two multi-affine functions is multi-affine. -/
theorem IsMultiAffine.add {f g : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) (hg : IsMultiAffine g) :
    IsMultiAffine (fun z ↦ f z + g z) := by
  intro z i u v a b hab
  dsimp only
  rw [hf z i u v a b hab, hg z i u v a b hab]
  ring

/-- The pointwise negation of a multi-affine function is multi-affine. -/
theorem IsMultiAffine.neg {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) :
    IsMultiAffine (fun z ↦ -f z) := by
  intro z i u v a b hab
  dsimp only
  rw [hf z i u v a b hab]
  ring

/-- The pointwise difference of two multi-affine functions is multi-affine. -/
theorem IsMultiAffine.sub {f g : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) (hg : IsMultiAffine g) :
    IsMultiAffine (fun z ↦ f z - g z) := by
  intro z i u v a b hab
  dsimp only
  rw [hf z i u v a b hab, hg z i u v a b hab]
  ring

/-- Scaling a multi-affine function by a real constant preserves multi-affinity. -/
theorem IsMultiAffine.smul (c : ℝ) {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) :
    IsMultiAffine (fun z ↦ c * f z) := by
  intro z i u v a b hab
  dsimp only
  rw [hf z i u v a b hab]
  ring

/-- A finite sum of multi-affine functions is multi-affine. -/
theorem isMultiAffine_finset_sum {κ : Type*} (s : Finset κ) {f : κ → (∀ i, E i) → ℝ}
    (hf : ∀ k ∈ s, IsMultiAffine (f k)) :
    IsMultiAffine (fun z ↦ ∑ k ∈ s, f k z) := by
  intro z i u v a b hab
  dsimp only
  have hsum : ∀ k ∈ s,
      f k (Function.update z i (a • u + b • v)) =
        a * f k (Function.update z i u) + b * f k (Function.update z i v) :=
    fun k hk ↦ hf k hk z i u v a b hab
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Evaluating an `ℝ`-linear functional on block `k` defines a multi-affine function. -/
theorem isMultiAffine_linearMap_apply (k : ι) (l : E k →ₗ[ℝ] ℝ) :
    IsMultiAffine (fun z : ∀ i, E i ↦ l (z k)) := by
  intro z i u v a b hab
  rcases eq_or_ne k i with rfl | hki
  · simp [Function.update_self, map_add, map_smul, smul_eq_mul]
  · simp [Function.update_of_ne hki, ← add_mul, hab]

/-- Evaluating an `ℝ`-affine functional on block `k` defines a multi-affine function. -/
theorem isMultiAffine_affineMap_apply (k : ι) (φ : E k →ᵃ[ℝ] ℝ) :
    IsMultiAffine (fun z : ∀ i, E i ↦ φ (z k)) := by
  intro z i u v a b hab
  dsimp only
  rcases eq_or_ne k i with rfl | hki
  · have hline : a • u + b • v = AffineMap.lineMap u v b := by
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    rw [Function.update_self, Function.update_self, Function.update_self, hline,
      AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      show 1 - b = a by linarith, smul_eq_mul, smul_eq_mul]
  · simp [Function.update_of_ne hki, ← add_mul, hab]

/-- Pairing two distinct coordinate blocks `i ≠ j` through a bilinear map `B` defines a
multi-affine function. -/
theorem isMultiAffine_bilinear_blocks {i j : ι} (hij : i ≠ j) (B : E i →ₗ[ℝ] E j →ₗ[ℝ] ℝ) :
    IsMultiAffine (fun z : ∀ k, E k ↦ B (z i) (z j)) := by
  intro z k u v a b hab
  rcases eq_or_ne i k with rfl | hik
  · simp [Function.update_self, Function.update_of_ne hij.symm, map_add, map_smul, smul_eq_mul]
  · rcases eq_or_ne j k with rfl | hjk
    · simp [Function.update_of_ne hik, Function.update_self, map_add, map_smul, smul_eq_mul]
    · simp [Function.update_of_ne hik, Function.update_of_ne hjk, ← add_mul, hab]

/-- Pairing two distinct blocks `i ≠ j` via the real inner product defines a multi-affine
function. -/
theorem isMultiAffine_inner_blocks {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {i j : ι} (hij : i ≠ j) :
    IsMultiAffine (fun z : ι → F ↦ ⟪z i, z j⟫) := by
  intro z k u v a b hab
  dsimp only
  rcases eq_or_ne i k with rfl | hik
  · simp [Function.update_self, Function.update_of_ne hij.symm, inner_add_left,
      real_inner_smul_left]
  · rcases eq_or_ne j k with rfl | hjk
    · simp [Function.update_of_ne hik, Function.update_self, inner_add_right,
        real_inner_smul_right]
    · simp [Function.update_of_ne hik, Function.update_of_ne hjk, ← add_mul, hab]

private lemma isMultiAffine_continuous_fin : ∀ (n : ℕ) {E : Fin n → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {f : (∀ i, E i) → ℝ},
    IsMultiAffine f → Continuous f
  | 0, E, _, _, _, f, _ => by
    have : Inhabited (∀ i : Fin 0, E i) := ⟨finZeroElim⟩
    rw [show f = fun _ ↦ f default from funext fun x ↦ congrArg f (Subsingleton.elim x default)]
    exact continuous_const
  | n + 1, E, _, _, _, f, hf => by
    have ih := fun w : E 0 ↦ isMultiAffine_continuous_fin n (E := fun i : Fin n ↦ E i.succ)
      (f := fun x' ↦ f (Fin.cons w x')) fun x' i u v a b hab ↦ by
        simpa only [Fin.cons_update] using hf (Fin.cons w x') i.succ u v a b hab
    let b := Module.finBasis ℝ (E 0)
    have htail : Continuous (fun x : ∀ i : Fin (n + 1), E i ↦ Fin.tail x) :=
      continuous_pi fun i ↦ continuous_apply i.succ
    have hcoord : ∀ k, Continuous (fun x : ∀ i : Fin (n + 1), E i ↦ b.repr (x 0) k) := fun k ↦
      (b.coord k).continuous_of_finiteDimensional.comp (continuous_apply 0)
    have hexpand : ∀ x : ∀ i : Fin (n + 1), E i,
        f x = f (Fin.cons 0 (Fin.tail x)) +
          ∑ k, b.repr (x 0) k *
            (f (Fin.cons (b k) (Fin.tail x)) - f (Fin.cons 0 (Fin.tail x))) := by
      intro x
      let g : E 0 →ᵃ[ℝ] ℝ := hf.affineMap (Fin.cons 0 (Fin.tail x)) 0
      have hg_eval : ∀ u : E 0, g u = f (Fin.cons u (Fin.tail x)) := fun u ↦ by
        rw [IsMultiAffine.affineMap_apply, Fin.update_cons_zero]
      have hfx : f x = g (x 0) := by
        rw [hg_eval, Fin.cons_self_tail]
      have hgvadd : ∀ u : E 0, g u = g.linear u + g 0 := fun u ↦ by
        simpa [vadd_eq_add] using g.map_vadd 0 u
      have hlin : g.linear (x 0) = ∑ k, b.repr (x 0) k * (g (b k) - g 0) := by
        conv_lhs => rw [← b.sum_repr (x 0)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, hgvadd (b k)]
        ring
      rw [hfx, hgvadd (x 0), hlin]
      simp only [hg_eval]
      ring
    rw [funext hexpand]
    refine ((ih 0).comp htail).add (continuous_finsetSum _ fun k _ ↦ ?_)
    exact (hcoord k).mul (((ih (b k)).comp htail).sub ((ih 0).comp htail))

/-- Every multi-affine real-valued function on a finite product of finite-dimensional real normed
spaces is continuous. -/
theorem IsMultiAffine.continuous [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) :
    Continuous f := by
  let _ := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (∀ i, E i) → (∀ k : Fin (Fintype.card ι), E (e.symm k)) := Equiv.piCongrLeft' E e
  let g : (∀ k : Fin (Fintype.card ι), E (e.symm k)) → ℝ :=
    fun y ↦ f ((Equiv.piCongrLeft' E e).symm y)
  have hg : IsMultiAffine g := by
    intro y k u v a b hab
    simp only [g, piCongrLeft'_symm_update]
    exact hf ((Equiv.piCongrLeft' E e).symm y) (e.symm k) u v a b hab
  have hgcont : Continuous g := isMultiAffine_continuous_fin (Fintype.card ι) hg
  have hΦcont : Continuous Φ := continuous_pi fun k ↦ continuous_apply (e.symm k)
  rw [show f = g ∘ Φ from funext fun x ↦ by
    simp only [Function.comp_apply, g, Φ, Equiv.symm_apply_apply]]
  exact hgcont.comp hΦcont

/-- A function `f : PiLp 2 E → ℝ` is **multi-affine** if its pullback along `WithLp.toLp 2` is
multi-affine. -/
@[expose, nolint defsWithUnderscore]
def IsMultiAffineLp (f : PiLp 2 E → ℝ) : Prop :=
  IsMultiAffine (fun z : ∀ i, E i ↦ f (WithLp.toLp 2 z))

/-- Definitional unfolding of `Papers.arxiv_2206_04844.IsMultiAffineLp`. -/
theorem isMultiAffineLp_def (f : PiLp 2 E → ℝ) :
    IsMultiAffineLp f = IsMultiAffine (fun z : ∀ i, E i ↦ f (WithLp.toLp 2 z)) :=
  rfl

/-- Characterization of `Papers.arxiv_2206_04844.IsMultiAffineLp` via `blockUpdate`. -/
theorem isMultiAffineLp_iff {f : PiLp 2 E → ℝ} :
    IsMultiAffineLp f ↔
      ∀ (z : PiLp 2 E) (i : ι) (u v : E i) (a b : ℝ), a + b = 1 →
        f (blockUpdate z i (a • u + b • v)) =
          a * f (blockUpdate z i u) + b * f (blockUpdate z i v) := by
  refine ⟨fun hf z i u v a b hab ↦ ?_, fun h z i u v a b hab ↦ ?_⟩
  · simpa only [blockUpdate_def] using hf z.ofLp i u v a b hab
  · simpa only [blockUpdate_def, WithLp.ofLp_toLp] using h (WithLp.toLp 2 z) i u v a b hab

/-- Transfer of multi-affinity from `(∀ i, E i) → ℝ` to `PiLp 2 E → ℝ` via `WithLp.ofLp`. -/
theorem IsMultiAffineLp.of_ofLp {f : (∀ i, E i) → ℝ} (hf : IsMultiAffine f) :
    IsMultiAffineLp (fun z : PiLp 2 E ↦ f z.ofLp) :=
  hf

/-- Constructive `ℝ`-affine restriction `u ↦ f (blockUpdate z i u)` of a multi-affine function
`f : PiLp 2 E → ℝ` along coordinate block `i` with the remaining blocks fixed at `z`. -/
@[expose, nolint defsWithUnderscore]
def IsMultiAffineLp.affineMap {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f)
    (z : PiLp 2 E) (i : ι) : E i →ᵃ[ℝ] ℝ :=
  IsMultiAffine.affineMap hf z.ofLp i

/-- Evaluation of `IsMultiAffineLp.affineMap` at `u : E i`. -/
@[simp]
theorem IsMultiAffineLp.affineMap_apply {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f)
    (z : PiLp 2 E) (i : ι) (u : E i) :
    hf.affineMap z i u = f (blockUpdate z i u) :=
  rfl

/-- Every constant function on `PiLp 2 E` is multi-affine. -/
theorem isMultiAffineLp_const (c : ℝ) : IsMultiAffineLp (fun _ : PiLp 2 E ↦ c) :=
  isMultiAffine_const c

/-- The pointwise sum of two multi-affine functions on `PiLp 2 E` is multi-affine. -/
theorem IsMultiAffineLp.add {f g : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f)
    (hg : IsMultiAffineLp g) : IsMultiAffineLp (fun z ↦ f z + g z) :=
  IsMultiAffine.add hf hg

/-- The pointwise negation of a multi-affine function on `PiLp 2 E` is multi-affine. -/
theorem IsMultiAffineLp.neg {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) :
    IsMultiAffineLp (fun z ↦ -f z) :=
  IsMultiAffine.neg hf

/-- The pointwise difference of two multi-affine functions on `PiLp 2 E` is multi-affine. -/
theorem IsMultiAffineLp.sub {f g : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f)
    (hg : IsMultiAffineLp g) : IsMultiAffineLp (fun z ↦ f z - g z) :=
  IsMultiAffine.sub hf hg

/-- Scaling a multi-affine function on `PiLp 2 E` by a real constant preserves multi-affinity. -/
theorem IsMultiAffineLp.smul (c : ℝ) {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) :
    IsMultiAffineLp (fun z ↦ c * f z) :=
  IsMultiAffine.smul c hf

/-- A finite sum of multi-affine functions on `PiLp 2 E` is multi-affine. -/
theorem isMultiAffineLp_finset_sum {κ : Type*} (s : Finset κ) {f : κ → PiLp 2 E → ℝ}
    (hf : ∀ k ∈ s, IsMultiAffineLp (f k)) :
    IsMultiAffineLp (fun z ↦ ∑ k ∈ s, f k z) :=
  isMultiAffine_finset_sum s hf

/-- Evaluating an `ℝ`-linear functional on block `k` of `PiLp 2 E` defines a multi-affine
function. -/
theorem isMultiAffineLp_linearMap_apply (k : ι) (l : E k →ₗ[ℝ] ℝ) :
    IsMultiAffineLp (fun z : PiLp 2 E ↦ l (z k)) :=
  isMultiAffine_linearMap_apply k l

/-- Evaluating an `ℝ`-affine functional on block `k` of `PiLp 2 E` defines a multi-affine
function. -/
theorem isMultiAffineLp_affineMap_apply (k : ι) (φ : E k →ᵃ[ℝ] ℝ) :
    IsMultiAffineLp (fun z : PiLp 2 E ↦ φ (z k)) :=
  isMultiAffine_affineMap_apply k φ

/-- Pairing two distinct coordinate blocks `i ≠ j` of `PiLp 2 E` through a bilinear map `B`
defines a multi-affine function. -/
theorem isMultiAffineLp_bilinear_blocks {i j : ι} (hij : i ≠ j)
    (B : E i →ₗ[ℝ] E j →ₗ[ℝ] ℝ) :
    IsMultiAffineLp (fun z : PiLp 2 E ↦ B (z i) (z j)) :=
  isMultiAffine_bilinear_blocks hij B

/-- Pairing two distinct blocks `i ≠ j` of `PiLp 2 (fun _ : ι ↦ F)` via the real inner product
defines a multi-affine function. -/
theorem isMultiAffineLp_inner_blocks {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {i j : ι} (hij : i ≠ j) :
    IsMultiAffineLp (fun z : PiLp 2 (fun _ : ι ↦ F) ↦ ⟪z i, z j⟫) :=
  isMultiAffine_inner_blocks hij

/-- Every multi-affine real-valued function on a finite `L²` product of finite-dimensional real
normed spaces is continuous. -/
theorem IsMultiAffineLp.continuous [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {f : PiLp 2 E → ℝ} (hf : IsMultiAffineLp f) :
    Continuous f := by
  have hgcont : Continuous (fun z : ∀ i, E i ↦ f (WithLp.toLp 2 z)) :=
    IsMultiAffine.continuous hf
  rw [show f = (fun z : ∀ i, E i ↦ f (WithLp.toLp 2 z)) ∘ WithLp.ofLp from
    funext fun x ↦ by simp only [Function.comp_apply, WithLp.toLp_ofLp]]
  exact hgcont.comp (PiLp.continuous_ofLp 2 E)

end MultiAffine

/-! ### Concrete witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete multi-affine continuous witness on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))`:
`(z 0, z 1) ↦ ⟪z 0, z 1⟫ + (z 0 0)`. -/
theorem isMultiAffineLp_and_continuous_fin2_witness :
    let f : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun z ↦ ⟪z 0, z 1⟫ + (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) (z 0);
    IsMultiAffineLp f ∧ Continuous f := by
  intro f
  have hlin : IsMultiAffineLp
      (fun z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ↦
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) (z 0)) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      isMultiAffineLp_linearMap_apply (E := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) 0
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap
  have hf : IsMultiAffineLp f :=
    (isMultiAffineLp_inner_blocks (i := (0 : Fin 2)) (j := 1) (by decide)).add hlin
  exact ⟨hf, hf.continuous⟩

end Witnesses

end Papers.arxiv_2206_04844
