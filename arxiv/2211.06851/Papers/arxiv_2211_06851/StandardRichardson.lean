module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.CompositeLines

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Standard Richardson Element and Annihilator Codimension Bound

Constructs the standard horizontal Richardson element `stdRichardson c R` of the parabolic
nilradical associated to a composition `c`, together with the opposite nilradical trace pairing
and the annihilator codimension bound `finrank_annihilatorSubspace_stdRichardson_le` used to prove
surjectivity of the parabolic orbit-slice submersion in `WeierstrassReconstruction`.

## Main declarations

- `nextBox?`, `prevBox?`, `nextBox?_eq_some_iff`, `prevBox?_eq_some_iff`,
  `nextBox?_eq_none_iff`, `prevBox?_eq_none_iff`, `nextBox?_eq_some_iff_prevBox?`.
- `stdRichardson`, `stdRichardson_apply`, `stdRichardson_apply_of_le`,
  `stdRichardson_mul_apply`, `mul_stdRichardson_apply`.
- `oppNilMatrix`, `oppNilMatrix_apply`, `trace_nilradical_mul_oppNil`,
  `annihilatorSubspace`, `mem_annihilatorSubspace_iff`, `single_mem_derivedParabolicLie`,
  `diagDiff_mem_derivedParabolicLie`, `finrank_annihilatorSubspace_stdRichardson_le`.

## Source correspondence (`main.tex`)

- §5.9 (L1009–1018): Richardson regular-orbit codimension bound for the parabolic nilradical.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear
  (NilradicalIdx nilradicalToMatrix nilradicalToMatrix_apply
   derivedParabolicLie mem_derivedParabolicLie_iff)

/-! ### Standard Richardson Element and Annihilator Codimension Bound -/

section StandardRichardson

variable {n : ℕ}

/-- The nearest box strictly to the right of `x` in the same row, if one exists. -/
noncomputable def nextBox? (c : Composition n) (x : Fin n) : Option (Fin n) :=
  let S := Finset.univ.filter fun j : Fin c.length ↦ colOf c x < j ∧ rowOf c x < c.blocksFun j
  if h : S.Nonempty then
    some (c.embedding (S.min' h) ⟨rowOf c x, (Finset.mem_filter.mp (Finset.min'_mem S h)).2.2⟩)
  else none

/-- The nearest box strictly to the left of `y` in the same row, if one exists. -/
noncomputable def prevBox? (c : Composition n) (y : Fin n) : Option (Fin n) :=
  let S := Finset.univ.filter fun j : Fin c.length ↦ j < colOf c y ∧ rowOf c y < c.blocksFun j
  if h : S.Nonempty then
    some (c.embedding (S.max' h) ⟨rowOf c y, (Finset.mem_filter.mp (Finset.max'_mem S h)).2.2⟩)
  else none

/-- `nextBox? c x = some x'` iff `x` and `x'` are horizontally adjacent with `x` left of `x'`. -/
lemma nextBox?_eq_some_iff (c : Composition n) (x x' : Fin n) :
    nextBox? c x = some x' ↔ AreAdjacent c x x' ∧ colOf c x < colOf c x' := by
  let S := Finset.univ.filter fun j : Fin c.length ↦ colOf c x < j ∧ rowOf c x < c.blocksFun j
  constructor
  · intro h; dsimp only [nextBox?] at h; split_ifs at h with hne
    cases Option.some.inj h
    have hm := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    refine ⟨⟨by rw [rowOf_embedding], Or.inl ⟨by rw [colOf_embedding]; exact hm.1,
      fun j hj₁ hj₂ ↦ by_contra fun hlt ↦ absurd (Finset.min'_le S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁, not_le.mp hlt⟩))
        (not_le.mpr (by rwa [colOf_embedding] at hj₂))⟩⟩, by rw [colOf_embedding]; exact hm.1⟩
  · rintro ⟨⟨hrow, ⟨hlt, hmid⟩ | ⟨hlt', _⟩⟩, hlt2⟩
    · have hmem : colOf c x' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, hrow ▸ rowOf_lt_blocksFun c x'⟩
      have hne : S.Nonempty := ⟨colOf c x', hmem⟩
      have hmin : S.min' hne = colOf c x' := le_antisymm (Finset.min'_le S _ hmem)
        (by_contra fun h3 ↦ let hm := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2;
          absurd (hmid _ hm.1 (not_le.mp h3)) (not_le.mpr hm.2))
      dsimp only [nextBox?]; rw [dite_eq_left hne]; congr 1
      exact eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, hmin])
        (by rw [rowOf_embedding]; exact hrow)
    · exact absurd (lt_trans hlt' hlt2) (lt_irrefl _)

/-- `prevBox? c y = some y'` iff `y'` and `y` are horizontally adjacent with `y'` left of `y`. -/
lemma prevBox?_eq_some_iff (c : Composition n) (y y' : Fin n) :
    prevBox? c y = some y' ↔ AreAdjacent c y' y ∧ colOf c y' < colOf c y := by
  let S := Finset.univ.filter fun j : Fin c.length ↦ j < colOf c y ∧ rowOf c y < c.blocksFun j
  constructor
  · intro h; dsimp only [prevBox?] at h; split_ifs at h with hne
    cases Option.some.inj h
    have hm := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    refine ⟨⟨by rw [rowOf_embedding], Or.inl ⟨by rw [colOf_embedding]; exact hm.1,
      fun j hj₁ hj₂ ↦ by_contra fun hlt ↦ absurd (Finset.le_max' S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂, by
          rw [rowOf_embedding] at hlt; exact not_le.mp hlt⟩))
        (not_le.mpr (by rwa [colOf_embedding] at hj₁))⟩⟩, by rw [colOf_embedding]; exact hm.1⟩
  · rintro ⟨⟨hrow, ⟨hlt, hmid⟩ | ⟨hlt', _⟩⟩, hlt2⟩
    · have hmem : colOf c y' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, hrow.symm ▸ rowOf_lt_blocksFun c y'⟩
      have hne : S.Nonempty := ⟨colOf c y', hmem⟩
      have hmax : S.max' hne = colOf c y' := le_antisymm
        (by_contra fun h3 ↦ let hm := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2;
          absurd (hmid _ (not_le.mp h3) hm.1) (not_le.mpr (hrow ▸ hm.2)))
        (Finset.le_max' S _ hmem)
      dsimp only [prevBox?]; rw [dite_eq_left hne]; congr 1
      exact eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, hmax])
        (by rw [rowOf_embedding]; exact hrow.symm)
    · exact absurd (lt_trans hlt' hlt2) (lt_irrefl _)

/-- `nextBox?` and `prevBox?` are partial inverses. -/
lemma nextBox?_eq_some_iff_prevBox? (c : Composition n) (x y : Fin n) :
    nextBox? c x = some y ↔ prevBox? c y = some x := by
  rw [nextBox?_eq_some_iff, prevBox?_eq_some_iff]

/-- Standard Richardson nilpotent matrix for `c`: entry `(i, j)` is `1` on horizontal right
adjacent pairs (`nextBox? c i = some j`) and `0` elsewhere. -/
noncomputable def stdRichardson (c : Composition n) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if nextBox? c i = some j then 1 else 0

/-- Entrywise formula for `stdRichardson c R`. -/
lemma stdRichardson_apply (c : Composition n) (R : Type*) [CommRing R] (i j : Fin n) :
    stdRichardson c R i j = if nextBox? c i = some j then 1 else 0 := by
  rfl

/-- `stdRichardson c R` vanishes on and below the block diagonal. -/
lemma stdRichardson_apply_of_le (c : Composition n) (R : Type*) [CommRing R]
    {i j : Fin n} (hij : c.index j ≤ c.index i) : stdRichardson c R i j = 0 := by
  rw [stdRichardson_apply]; split_ifs with h
  · exact absurd ((nextBox?_eq_some_iff c i j).mp h).2 (not_lt.mpr hij)
  · rfl

/-- Left multiplication by `stdRichardson c R` shifts rows along `nextBox?`. -/
lemma stdRichardson_mul_apply (c : Composition n) (R : Type*) [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) (x y : Fin n) :
    (stdRichardson c R * Y) x y = match nextBox? c x with | some x' => Y x' y | none => 0 := by
  rw [Matrix.mul_apply]; cases h : nextBox? c x with
  | none =>
    refine Finset.sum_eq_zero fun k _ ↦ by
      rw [stdRichardson_apply, h]; simp
  | some x' =>
    rw [Finset.sum_eq_single x']
    · rw [stdRichardson_apply, h]; simp
    · intro k _ hne; rw [stdRichardson_apply, h]; simp [Ne.symm hne]
    · intro hx'; exact absurd (Finset.mem_univ x') hx'

/-- Right multiplication by `stdRichardson c R` shifts columns along `prevBox?`. -/
lemma mul_stdRichardson_apply (c : Composition n) (R : Type*) [CommRing R]
    (Y : Matrix (Fin n) (Fin n) R) (x y : Fin n) :
    (Y * stdRichardson c R) x y = match prevBox? c y with | some y' => Y x y' | none => 0 := by
  rw [Matrix.mul_apply]; cases h : prevBox? c y with
  | none =>
    refine Finset.sum_eq_zero fun k _ ↦ by
      simp [stdRichardson_apply, nextBox?_eq_some_iff_prevBox?, h]
  | some y' =>
    rw [Finset.sum_eq_single y']
    · simp [stdRichardson_apply, nextBox?_eq_some_iff_prevBox?, h]
    · intro k _ hne
      simp [stdRichardson_apply, nextBox?_eq_some_iff_prevBox?, h, Ne.symm hne]
    · intro hy'; exact absurd (Finset.mem_univ y') hy'

/-- Transpose embedding of nilradical coordinates into the opposite parabolic nilradical. -/
def oppNilMatrix (c : Composition n) (R : Type*) [CommRing R] :
    (NilradicalIdx c → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun y := Matrix.transpose (nilradicalToMatrix c R y)
  map_add' x y := by rw [map_add, Matrix.transpose_add]
  map_smul' r x := by rw [map_smul, Matrix.transpose_smul]; rfl

/-- Entrywise formula for `oppNilMatrix c R`. -/
lemma oppNilMatrix_apply (c : Composition n) (R : Type*) [CommRing R]
    (y : NilradicalIdx c → R) (i j : Fin n) :
    oppNilMatrix c R y i j = if h : c.index j < c.index i then y ⟨(j, i), h⟩ else 0 := by
  change nilradicalToMatrix c R y j i = _; rw [nilradicalToMatrix_apply]

/-- Trace pairing between `nilradicalToMatrix` and `oppNilMatrix`. -/
lemma trace_nilradical_mul_oppNil (c : Composition n) (R : Type*) [CommRing R]
    (x y : NilradicalIdx c → R) :
    Matrix.trace (nilradicalToMatrix c R x * oppNilMatrix c R y) =
      ∑ p : NilradicalIdx c, x p * y p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, nilradicalToMatrix_apply,
    oppNilMatrix_apply]
  rw [← Fintype.sum_prod_type']
  have h1 : (∑ ij : Fin n × Fin n,
      (if h : c.index ij.1 < c.index ij.2 then x ⟨(ij.1, ij.2), h⟩ else 0) *
      (if h : c.index ij.1 < c.index ij.2 then y ⟨(ij.1, ij.2), h⟩ else 0)) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ c.index ij.1 < c.index ij.2),
        if h : c.index ij.1 < c.index ij.2 then x ⟨ij, h⟩ * y ⟨ij, h⟩ else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : c.index ij.1 < c.index ij.2 <;> simp [h]
  rw [h1]
  refine Finset.sum_bij (fun ij hij ↦ ⟨ij, (Finset.mem_filter.mp hij).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩) fun ij hij ↦ ?_
  have h : c.index ij.1 < c.index ij.2 := (Finset.mem_filter.mp hij).2; simp [h]

/-- Trace annihilator of `[p', Z]` in the opposite nilradical coordinates. -/
def annihilatorSubspace (c : Composition n) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (NilradicalIdx c → ℂ) where
  carrier := {y | ∀ X : derivedParabolicLie c ℂ,
    Matrix.trace (X.1.1 * (Z * oppNilMatrix c ℂ y - oppNilMatrix c ℂ y * Z)) = 0}
  zero_mem' X := by simp
  add_mem' hy₁ hy₂ X := by
    rw [map_add, mul_add, add_mul, add_sub_add_comm, mul_add, Matrix.trace_add, hy₁ X, hy₂ X,
      add_zero]
  smul_mem' a y hy X := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul,
      Matrix.trace_smul, hy X, smul_zero]

private lemma trace_single_mul (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (Matrix.single i j (1 : ℂ) * M) = M j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hki.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Every off-diagonal block-upper-triangular matrix unit lies in `derivedParabolicLie c ℂ`. -/
lemma single_mem_derivedParabolicLie (c : Composition n) {i j : Fin n} (hij : i ≠ j)
    (hle : c.index i ≤ c.index j) :
    (⟨Matrix.single i j (1 : ℂ), by
      change Matrix.trace (Matrix.single i j (1 : ℂ)) = 0
      exact Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij⟩ :
      LieAlgebra.SpecialLinear.sl (Fin n) ℂ) ∈ derivedParabolicLie c ℂ := by
  rw [mem_derivedParabolicLie_iff]
  refine ⟨fun a b hab ↦ ?_, fun b ↦ Finset.sum_eq_zero fun r _ ↦ ?_⟩
  · simp only [Matrix.single_apply]; split_ifs with h
    · exact absurd (h.1 ▸ h.2 ▸ hle) (not_le.mpr hab)
    · rfl
  · simp only [Matrix.single_apply]; split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hij
    · rfl

/-- Every intra-block diagonal difference lies in `derivedParabolicLie c ℂ`. -/
lemma diagDiff_mem_derivedParabolicLie (c : Composition n) (b : Fin c.length)
    (r₁ r₂ : Fin (c.blocksFun b)) :
    (⟨Matrix.single (c.embedding b r₁) (c.embedding b r₁) (1 : ℂ) -
        Matrix.single (c.embedding b r₂) (c.embedding b r₂) (1 : ℂ), by
      change Matrix.trace (Matrix.single (c.embedding b r₁) (c.embedding b r₁) (1 : ℂ) -
        Matrix.single (c.embedding b r₂) (c.embedding b r₂) (1 : ℂ)) = 0
      rw [Matrix.trace_sub, Matrix.trace_single_eq_same (c.embedding b r₁) (1 : ℂ),
        Matrix.trace_single_eq_same (c.embedding b r₂) (1 : ℂ), sub_self]⟩ :
      LieAlgebra.SpecialLinear.sl (Fin n) ℂ) ∈ derivedParabolicLie c ℂ := by
  rw [mem_derivedParabolicLie_iff]
  refine ⟨fun i j hij ↦ ?_, fun b' ↦ ?_⟩
  · have hne : i ≠ j := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    simp [show ∀ x, ¬ (x = i ∧ x = j) from fun x ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)]
  · simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.single_apply]
    by_cases hbb' : b' = b
    · subst hbb'
      simp only [(c.embedding b').injective.eq_iff, and_self, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_self]
    · have hne : ∀ (r : Fin (c.blocksFun b')) (s : Fin (c.blocksFun b)),
          c.embedding b s ≠ c.embedding b' r := fun r s h ↦
        hbb' (by simpa [c.index_embedding] using congrArg c.index h.symm)
      simp [hne]

private lemma annihilatorSubspace_entries {c : Composition n} {Z : Matrix (Fin n) (Fin n) ℂ}
    {y : NilradicalIdx c → ℂ} (hy : y ∈ annihilatorSubspace c Z) :
    let M := Z * oppNilMatrix c ℂ y - oppNilMatrix c ℂ y * Z
    (∀ i j : Fin n, c.index j < c.index i → M i j = 0) ∧
    (∀ (b : Fin c.length) (r s : Fin (c.blocksFun b)),
      M (c.embedding b r) (c.embedding b s) =
        if r = s then
          M (c.embedding b ⟨0, c.one_le_blocksFun b⟩) (c.embedding b ⟨0, c.one_le_blocksFun b⟩)
        else 0) := by
  intro M; refine ⟨fun i j hij ↦ ?_, fun b r s ↦ ?_⟩
  · have hne : j ≠ i := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    have htr := hy ⟨_, single_mem_derivedParabolicLie c hne (le_of_lt hij)⟩
    rwa [trace_single_mul] at htr
  · by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]
      have htr := hy ⟨_, diagDiff_mem_derivedParabolicLie c b r ⟨0, c.one_le_blocksFun b⟩⟩
      change Matrix.trace ((Matrix.single _ _ (1 : ℂ) - Matrix.single _ _ (1 : ℂ)) * M) = 0 at htr
      rw [sub_mul, Matrix.trace_sub, trace_single_mul, trace_single_mul, sub_eq_zero] at htr
      exact htr
    · simp only [hrs, ↓reduceIte]
      have hne : c.embedding b s ≠ c.embedding b r := fun h ↦ hrs ((c.embedding b).injective h).symm
      have htr := hy ⟨_, single_mem_derivedParabolicLie c hne (by simp [c.index_embedding])⟩
      rwa [trace_single_mul] at htr

/-- The trace annihilator of `[p', stdRichardson c ℂ]` has dimension at most `|StarIdx c|`. -/
lemma finrank_annihilatorSubspace_stdRichardson_le (c : Composition n) :
    Module.finrank ℂ (annihilatorSubspace c (stdRichardson c ℂ)) ≤ Fintype.card (StarIdx c) := by
  classical
  let Z := stdRichardson c ℂ
  let lamMap : annihilatorSubspace c Z →ₗ[ℂ] (StarIdx c → ℂ) :=
    { toFun := fun y s ↦
        let b0 := c.embedding s.1 ⟨0, c.one_le_blocksFun s.1⟩
        (Z * oppNilMatrix c ℂ y.1 - oppNilMatrix c ℂ y.1 * Z) b0 b0
      map_add' := fun y₁ y₂ ↦ funext fun s ↦ by
        simp only [Submodule.coe_add, map_add, mul_add, add_mul, Matrix.sub_apply,
          Matrix.add_apply, Pi.add_apply]; ring
      map_smul' := fun a y ↦ funext fun s ↦ by
        simp only [SetLike.val_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]; ring }
  have hinj : Function.Injective lamMap := by
    rw [injective_iff_map_eq_zero]; intro ⟨y, hy⟩ hlam; apply Subtype.ext
    let Y := oppNilMatrix c ℂ y; let M := Z * Y - Y * Z
    obtain ⟨hM_lt, hM_blk⟩ := annihilatorSubspace_entries hy
    let lam : Fin c.length → ℂ := fun b ↦
      M (c.embedding b ⟨0, c.one_le_blocksFun b⟩) (c.embedding b ⟨0, c.one_le_blocksFun b⟩)
    have hlam_row : ∀ (r : ℕ),
        ∑ b ∈ Finset.univ.filter (fun b : Fin c.length ↦ r < c.blocksFun b), lam b = 0 := by
      intro r
      let B := Finset.univ.filter (fun b : Fin c.length ↦ r < c.blocksFun b)
      let term : Fin c.length → Fin c.length → ℂ := fun b b' ↦
        if hb : r < c.blocksFun b then if hb' : r < c.blocksFun b' then
          if AreAdjacent c (c.embedding b ⟨r, hb⟩) (c.embedding b' ⟨r, hb'⟩) ∧ b < b' then
            Y (c.embedding b' ⟨r, hb'⟩) (c.embedding b ⟨r, hb⟩) else 0 else 0 else 0
      have hterm : ∀ b ∈ B, lam b = (∑ b' ∈ B, term b b') - (∑ b' ∈ B, term b' b) := by
        intro b hb; have hrb : r < c.blocksFun b := (Finset.mem_filter.mp hb).2
        let x := c.embedding b ⟨r, hrb⟩
        have hdiag : lam b = M x x := by
          have h := hM_blk b ⟨r, hrb⟩ ⟨r, hrb⟩; simp only [↓reduceIte] at h; exact h.symm
        rw [hdiag]; dsimp only [M]
        rw [Matrix.sub_apply, stdRichardson_mul_apply, mul_stdRichardson_apply]; congr 1
        · cases hnx : nextBox? c x with
          | none =>
            symm; refine Finset.sum_eq_zero fun b' _ ↦ ?_
            dsimp only [term]; simp only [hrb, ↓reduceDIte]; split_ifs with hb' hadj
            · have := (nextBox?_eq_some_iff c x (c.embedding b' ⟨r, hb'⟩)).mpr
                ⟨hadj.1, by simpa [x] using hadj.2⟩; rw [hnx] at this; cases this
            · rfl
            · rfl
          | some x' =>
            obtain ⟨hadj, hlt⟩ := (nextBox?_eq_some_iff c x x').mp hnx
            have hrow' : rowOf c x' = r := hadj.1.symm.trans (rowOf_embedding c b ⟨r, hrb⟩)
            have hrb' : r < c.blocksFun (colOf c x') := hrow' ▸ rowOf_lt_blocksFun c x'
            have hx'_eq : c.embedding (colOf c x') ⟨r, hrb'⟩ = x' :=
              eq_of_colOf_eq_of_rowOf_eq c (colOf_embedding c _ _)
                ((rowOf_embedding c _ _).trans hrow'.symm)
            symm; rw [Finset.sum_eq_single (colOf c x')]
            · dsimp only [term]; simp only [hrb, hrb', ↓reduceDIte, hx'_eq]
              split_ifs with h2
              · rfl
              · exact absurd ⟨hadj, by simpa [x] using hlt⟩ h2
            · intro b' _ hne; dsimp only [term]; simp only [hrb, ↓reduceDIte]
              split_ifs with hb' h2
              · have heq := Option.some.inj (((nextBox?_eq_some_iff c x
                  (c.embedding b' ⟨r, hb'⟩)).mpr ⟨h2.1, by simpa [x] using h2.2⟩).symm.trans hnx)
                exact absurd (by rw [← colOf_embedding c b' ⟨r, hb'⟩, heq]) hne
              · rfl
              · rfl
            · intro hnot
              exact absurd
                (show colOf c x' ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb'⟩) hnot
        · cases hpr : prevBox? c x with
          | none =>
            symm; refine Finset.sum_eq_zero fun b' _ ↦ ?_
            dsimp only [term]; simp only [hrb, ↓reduceDIte]; split_ifs with hb' hadj
            · have := (prevBox?_eq_some_iff c x (c.embedding b' ⟨r, hb'⟩)).mpr
                ⟨hadj.1, by simpa [x] using hadj.2⟩; rw [hpr] at this; cases this
            · rfl
            · rfl
          | some y' =>
            obtain ⟨hadj, hlt⟩ := (prevBox?_eq_some_iff c x y').mp hpr
            have hrow' : rowOf c y' = r := hadj.1.trans (rowOf_embedding c b ⟨r, hrb⟩)
            have hrb' : r < c.blocksFun (colOf c y') := hrow' ▸ rowOf_lt_blocksFun c y'
            have hy'_eq : c.embedding (colOf c y') ⟨r, hrb'⟩ = y' :=
              eq_of_colOf_eq_of_rowOf_eq c (colOf_embedding c _ _)
                ((rowOf_embedding c _ _).trans hrow'.symm)
            symm; rw [Finset.sum_eq_single (colOf c y')]
            · dsimp only [term]; simp only [hrb', hrb, ↓reduceDIte, hy'_eq]
              split_ifs with h2
              · rfl
              · exact absurd ⟨hadj, by simpa [x] using hlt⟩ h2
            · intro b' _ hne; dsimp only [term]; simp only [hrb, ↓reduceDIte]
              split_ifs with hb' h2
              · have heq := Option.some.inj (((prevBox?_eq_some_iff c x
                  (c.embedding b' ⟨r, hb'⟩)).mpr ⟨h2.1, by simpa [x] using h2.2⟩).symm.trans hpr)
                exact absurd (by rw [← colOf_embedding c b' ⟨r, hb'⟩, heq]) hne
              · rfl
              · rfl
            · intro hnot
              exact absurd
                (show colOf c y' ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb'⟩) hnot
      calc
        ∑ b ∈ B, lam b = ∑ b ∈ B, ((∑ b' ∈ B, term b b') - (∑ b' ∈ B, term b' b)) :=
          Finset.sum_congr rfl hterm
        _ = (∑ b ∈ B, ∑ b' ∈ B, term b b') - (∑ b ∈ B, ∑ b' ∈ B, term b' b) :=
          Finset.sum_sub_distrib _ _
        _ = 0 := by rw [Finset.sum_comm (s := B) (t := B), sub_self]
    have hlam_eq : ∀ b : Fin c.length, lam b = 0 := fun b₀ ↦ by
      by_cases hln : HasLeftNeighbour c b₀
      · exact congrFun hlam ⟨b₀, hln⟩
      · let h := c.blocksFun b₀; have hh := c.one_le_blocksFun b₀
        have hdisj : Disjoint (Finset.univ.filter fun b : Fin c.length ↦ h < c.blocksFun b)
            (Finset.univ.filter fun b : Fin c.length ↦ c.blocksFun b = h) := by
          rw [Finset.disjoint_filter]; intro b _ h1 h2; omega
        have hunion : (Finset.univ.filter fun b : Fin c.length ↦ h - 1 < c.blocksFun b) =
            (Finset.univ.filter fun b : Fin c.length ↦ h < c.blocksFun b) ∪
            (Finset.univ.filter fun b : Fin c.length ↦ c.blocksFun b = h) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        have hsum_h : ∑ b ∈ Finset.univ.filter (fun b : Fin c.length ↦ c.blocksFun b = h),
            lam b = 0 := by
          have h1 := hlam_row (h - 1)
          rw [hunion, Finset.sum_union hdisj, hlam_row h, zero_add] at h1
          exact h1
        rw [Finset.sum_eq_single b₀] at hsum_h
        · exact hsum_h
        · intro b hb hne; have hbh : c.blocksFun b = h := (Finset.mem_filter.mp hb).2
          have hlt : b₀ < b := lt_of_le_of_ne (not_lt.mp fun hlt' ↦ hln ⟨b, hlt', hbh⟩) hne.symm
          exact congrFun hlam ⟨b, ⟨b₀, hlt, hbh.symm⟩⟩
        · intro hnot; exact absurd (show b₀ ∈ Finset.univ.filter
            (fun b : Fin c.length ↦ c.blocksFun b = h) from
            Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, rfl⟩) hnot
    have hcomm : ∀ a b : Fin n, colOf c b ≤ colOf c a →
        (match nextBox? c a with | some a' => Y a' b | none => 0) =
        (match prevBox? c b with | some b' => Y a b' | none => 0) := fun a b hab ↦ by
      have h0 : M a b = 0 := by
        rcases lt_or_eq_of_le hab with hlt | heq
        · exact hM_lt a b hlt
        · have ha : a = c.embedding (colOf c a) ⟨rowOf c a, rowOf_lt_blocksFun c a⟩ :=
            eq_of_colOf_eq_of_rowOf_eq c (colOf_embedding c _ _).symm (by rw [rowOf_embedding])
          have hb : b = c.embedding (colOf c a) ⟨rowOf c b, heq ▸ rowOf_lt_blocksFun c b⟩ :=
            eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, heq]) (by rw [rowOf_embedding])
          rw [ha, hb]
          have hblk := hM_blk (colOf c a) ⟨rowOf c a, rowOf_lt_blocksFun c a⟩
            ⟨rowOf c b, heq ▸ rowOf_lt_blocksFun c b⟩
          change M _ _ = _ at hblk; rw [hblk]; split_ifs
          · exact hlam_eq (colOf c a)
          · rfl
      dsimp only [M] at h0
      rwa [Matrix.sub_apply, stdRichardson_mul_apply, mul_stdRichardson_apply, sub_eq_zero] at h0
    have hY1 : ∀ k (x y : Fin n), (colOf c x).val = k → colOf c y < colOf c x →
        rowOf c x ≤ rowOf c y → Y x y = 0 := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        rintro x y rfl hcol hrow
        let S := Finset.univ.filter fun j : Fin c.length ↦ j < colOf c x ∧ rowOf c x < c.blocksFun j
        have hmem_y : colOf c y ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hcol, lt_of_le_of_lt hrow (rowOf_lt_blocksFun c y)⟩
        have hne : S.Nonempty := ⟨colOf c y, hmem_y⟩
        let x' := c.embedding (S.max' hne)
          ⟨rowOf c x, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2⟩
        have hpr : prevBox? c x = some x' := by dsimp only [prevBox?]; rw [dite_eq_left hne]
        have hcol_le : colOf c y ≤ colOf c x' := by
          rw [colOf_embedding]; exact Finset.le_max' S _ hmem_y
        have hcol_lt : (colOf c x').val < (colOf c x).val := by
          rw [colOf_embedding]; exact (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
        have heq := hcomm x' y hcol_le
        rw [(nextBox?_eq_some_iff_prevBox? c x' x).mpr hpr] at heq; dsimp only at heq; rw [heq]
        cases hpry : prevBox? c y with
        | none => rfl
        | some y' =>
          obtain ⟨hadj, hlt'⟩ := (prevBox?_eq_some_iff c y y').mp hpry
          exact ih (colOf c x').val hcol_lt x' y' rfl (lt_of_lt_of_le hlt' hcol_le)
            (by rw [rowOf_embedding, hadj.1]; exact hrow)
    have hY2 : ∀ d (x y : Fin n), c.length - (colOf c x).val = d → colOf c y < colOf c x →
        rowOf c y < rowOf c x → Y x y = 0 := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        rintro x y rfl hcol hrow
        let S := Finset.univ.filter fun j : Fin c.length ↦ colOf c y < j ∧ rowOf c y < c.blocksFun j
        have hmem_x : colOf c x ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hcol, lt_trans hrow (rowOf_lt_blocksFun c x)⟩
        have hne : S.Nonempty := ⟨colOf c x, hmem_x⟩
        let y' := c.embedding (S.min' hne)
          ⟨rowOf c y, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.2⟩
        have hnx : nextBox? c y = some y' := by dsimp only [nextBox?]; rw [dite_eq_left hne]
        have hcol_le : colOf c y' ≤ colOf c x := by
          rw [colOf_embedding]; exact Finset.min'_le S _ hmem_x
        have heq := hcomm x y' hcol_le
        rw [(nextBox?_eq_some_iff_prevBox? c y y').mp hnx] at heq; dsimp only at heq; rw [← heq]
        cases hnxx : nextBox? c x with
        | none => rfl
        | some x' =>
          obtain ⟨hadj, hlt'⟩ := (nextBox?_eq_some_iff c x x').mp hnxx
          have hdec : c.length - (colOf c x').val < c.length - (colOf c x).val := by
            have h1 : (colOf c x).val < (colOf c x').val := hlt'
            have h2 : (colOf c x').val < c.length := (colOf c x').isLt; omega
          exact ih (c.length - (colOf c x').val) hdec x' y' rfl (lt_of_le_of_lt hcol_le hlt')
            (by rw [rowOf_embedding, ← hadj.1]; exact hrow)
    ext p
    have hY0 : Y p.1.2 p.1.1 = 0 := by
      by_cases hrow : rowOf c p.1.2 ≤ rowOf c p.1.1
      · exact hY1 _ p.1.2 p.1.1 rfl p.2 hrow
      · exact hY2 _ p.1.2 p.1.1 rfl p.2 (not_le.mp hrow)
    simpa [Y, oppNilMatrix_apply, p.2] using hY0
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj


/-- `nextBox? c x = none` iff no column strictly to the right of `x` reaches `rowOf c x`. -/
lemma nextBox?_eq_none_iff (c : Composition n) (x : Fin n) :
    nextBox? c x = none ↔ ∀ j : Fin c.length, colOf c x < j → c.blocksFun j ≤ rowOf c x := by
  let S := Finset.univ.filter fun j : Fin c.length ↦ colOf c x < j ∧ rowOf c x < c.blocksFun j
  constructor
  · intro h j hj; by_contra hlt
    have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, not_le.mp hlt⟩⟩
    dsimp only [nextBox?] at h; rw [dite_eq_left hne] at h; cases h
  · intro hall; dsimp only [nextBox?]; split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      have hj' := (Finset.mem_filter.mp hj).2
      exact absurd hj'.2 (not_lt.mpr (hall j hj'.1))
    · rfl

/-- `prevBox? c y = none` iff no column strictly to the left of `y` reaches `rowOf c y`. -/
lemma prevBox?_eq_none_iff (c : Composition n) (y : Fin n) :
    prevBox? c y = none ↔ ∀ j : Fin c.length, j < colOf c y → c.blocksFun j ≤ rowOf c y := by
  let S := Finset.univ.filter fun j : Fin c.length ↦ j < colOf c y ∧ rowOf c y < c.blocksFun j
  constructor
  · intro h j hj; by_contra hlt
    have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, not_le.mp hlt⟩⟩
    dsimp only [prevBox?] at h; rw [dite_eq_left hne] at h; cases h
  · intro hall; dsimp only [prevBox?]; split_ifs with hne
    · obtain ⟨j, hj⟩ := hne
      have hj' := (Finset.mem_filter.mp hj).2
      exact absurd hj'.2 (not_lt.mpr (hall j hj'.1))
    · rfl

/-- Membership characterization for `annihilatorSubspace c Z`. -/
@[simp] lemma mem_annihilatorSubspace_iff (c : Composition n) (Z : Matrix (Fin n) (Fin n) ℂ)
    (y : NilradicalIdx c → ℂ) :
    y ∈ annihilatorSubspace c Z ↔
      ∀ X : derivedParabolicLie c ℂ,
        Matrix.trace (X.1.1 * (Z * oppNilMatrix c ℂ y - oppNilMatrix c ℂ y * Z)) = 0 :=
  by rfl

end StandardRichardson

end Papers.arxiv_2211_06851
