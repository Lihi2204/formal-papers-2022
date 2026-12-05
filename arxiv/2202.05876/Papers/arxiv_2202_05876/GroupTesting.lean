module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Greferath, Cornelia Roessing, "Group
   testing via residuation and partial geometries", arXiv:2202.05876 (v1),
   https://arxiv.org/abs/2202.05876. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05876.Residuation

/-!
# Group Testing Schemes, Decoders, and Optimality

Formalizes Section 3 ("Group Testing") of Greferath–Rössing (`arXiv:2202.05876v1`):

1. `(n, k)`-group testing schemes `GroupTestingScheme n k` as residuated mappings
   `(Fin n → BoolSemifield) → (Fin k → BoolSemifield)`, their testing matrices
   `GroupTestingScheme.testingMatrix`, computable/explicit residual decoders
   `GroupTestingScheme.residual`, constructors `GroupTestingScheme.ofMatrix`, and the 4-way TFAE
   characterization.
2. Decision schemes / decoders `IsDecoder`, `(n, k, d)`-group testing schemes
   `DecodingGroupTestingScheme n k d`, optimal schemes `IsOptimalScheme`, and existence of optimal
   schemes (`exists_optimal_scheme`) whenever `d ≤ n`.
3. Theorem 3.3 (`DecodingGroupTestingScheme.isDecoder_residual_of_isDRev` and the stronger
   `GroupTestingScheme.isDecoder_residual_of_isDRev`): if the testing matrix satisfies `d--Rev`,
   then the residual mapping `f.residual` is a `d`-decoder.
4. Sharpness witnesses: optimality of the `(2, 2, 1)`-scheme (`isOptimalScheme_two_two_one`),
   existence of an `(n, n, d)`-scheme from the identity matrix, and a `(3, 2, 1)`-scheme that is
   `1`-separable and decodable by a non-residual map while failing `1--Rev`, `1--Dis`, and
   residual decoding.

## Main declarations

- `Papers.arxiv_2202_05876.GroupTestingScheme`: `(n, k)`-group testing scheme.
- `Papers.arxiv_2202_05876.GroupTestingScheme.testingMatrix`,
  `Papers.arxiv_2202_05876.GroupTestingScheme.residual`,
  `Papers.arxiv_2202_05876.GroupTestingScheme.ofMatrix`: testing matrix, residual decoder, and
  matrix constructor.
- `Papers.arxiv_2202_05876.IsDecoder`,
  `Papers.arxiv_2202_05876.DecodingGroupTestingScheme`,
  `Papers.arxiv_2202_05876.IsOptimalScheme`: decoders, `(n, k, d)`-group testing schemes, and
  optimality.
- `Papers.arxiv_2202_05876.GroupTestingScheme.isDecoder_residual_of_isDRev`,
  `Papers.arxiv_2202_05876.DecodingGroupTestingScheme.isDecoder_residual_of_isDRev`: residual
  decoding under `d--Rev`.
- `Papers.arxiv_2202_05876.exists_optimal_scheme`: existence of optimal `(n, k, d)`-schemes
  for `d ≤ n`.

## Source correspondence

- `gref-roessing.tex` (`arXiv:2202.05876v1`, Section 3):
  - Definition 3.1 (lines 250–252): `GroupTestingScheme`, `GroupTestingScheme.testingMatrix`,
    `GroupTestingScheme.vecMul_testingMatrix`.
  - Definition 3.2 (lines 264–266): `IsDecoder`, `DecodingGroupTestingScheme`.
  - Optimality definition (lines 270–271): `DecodingGroupTestingScheme.IsOptimal`,
    `IsOptimalScheme`, `exists_optimal_scheme`.
  - Theorem 3.3 (lines 278–280): `DecodingGroupTestingScheme.isDecoder_residual_of_isDRev`,
    `GroupTestingScheme.isDecoder_residual_of_isDRev`,
    `GroupTestingScheme.isDecoder_residual_iff_isDRev`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_05876

/-! ### `(n, k)`-Group Testing Schemes -/

/-- An `(n, k)`-group testing scheme: a residuated mapping
`f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield)`. -/
structure GroupTestingScheme (n k : ℕ) where
  /-- Underlying testing map from sample vectors to syndrome vectors. -/
  toFun : (Fin n → BoolSemifield) → (Fin k → BoolSemifield)
  /-- Proof that `toFun` is residuated. -/
  isResiduated' : IsResiduated toFun

namespace GroupTestingScheme

instance instFunLike (n k : ℕ) :
    FunLike (GroupTestingScheme n k) (Fin n → BoolSemifield) (Fin k → BoolSemifield) where
  coe f := f.toFun
  coe_injective := by
    intro f g h
    cases f
    cases g
    cases h
    rfl

/-- Extensionality for `(n, k)`-group testing schemes via pointwise equality. -/
@[ext (iff := false)]
theorem ext {n k : ℕ} {f g : GroupTestingScheme n k} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Two `(n, k)`-group testing schemes are equal iff they agree on all sample vectors. -/
theorem ext_iff {n k : ℕ} {f g : GroupTestingScheme n k} : f = g ↔ ∀ x, f x = g x :=
  DFunLike.ext_iff

/-- Evaluation of a coerced `GroupTestingScheme` matches `toFun`. -/
@[simp, grind =]
theorem coe_mk {n k : ℕ} (f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield))
    (hf : IsResiduated f) : ((⟨f, hf⟩ : GroupTestingScheme n k) :
      (Fin n → BoolSemifield) → (Fin k → BoolSemifield)) = f := rfl

/-- Every `GroupTestingScheme n k` is a residuated mapping. -/
theorem isResiduated {n k : ℕ} (f : GroupTestingScheme n k) : IsResiduated (f : _ → _) :=
  f.isResiduated'

/-- The testing matrix representing `f : GroupTestingScheme n k`, given by `repMatrix f`. -/
def testingMatrix {n k : ℕ} (f : GroupTestingScheme n k) : Matrix (Fin n) (Fin k) BoolSemifield :=
  repMatrix f

/-- Definitional unfolding of `testingMatrix`. -/
theorem testingMatrix_def {n k : ℕ} (f : GroupTestingScheme n k) :
    f.testingMatrix = repMatrix f := rfl

/-- Entry `(i, j)` of `f.testingMatrix` is `f (Pi.single i 1) j`. -/
@[simp, grind =]
theorem testingMatrix_apply {n k : ℕ} (f : GroupTestingScheme n k) (i : Fin n) (j : Fin k) :
    f.testingMatrix i j = f (Pi.single i (1 : BoolSemifield)) j := rfl

/-- Matrix representation identity: `x ᵥ* f.testingMatrix = f x`. -/
theorem vecMul_testingMatrix {n k : ℕ} (f : GroupTestingScheme n k)
    (x : Fin n → BoolSemifield) : x ᵥ* f.testingMatrix = f x :=
  vecMul_repMatrix_eq f.isResiduated x

/-- Uniqueness of the testing matrix: if `∀ x, x ᵥ* H = f x`, then `H = f.testingMatrix`. -/
theorem testingMatrix_unique {n k : ℕ} (f : GroupTestingScheme n k)
    {H : Matrix (Fin n) (Fin k) BoolSemifield} (hrep : ∀ x, x ᵥ* H = f x) :
    H = f.testingMatrix :=
  repMatrix_unique hrep

/-- The residual mapping `g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)` of a group
testing scheme `f`, defined explicitly as `y ↦ (yᶜ ᵥ* f.testingMatrixᵀ)ᶜ`. -/
noncomputable def residual {n k : ℕ} (f : GroupTestingScheme n k) (y : Fin k → BoolSemifield) :
    Fin n → BoolSemifield :=
  (yᶜ ᵥ* f.testingMatrixᵀ)ᶜ

/-- Definitional unfolding of `GroupTestingScheme.residual`. -/
theorem residual_def {n k : ℕ} (f : GroupTestingScheme n k) (y : Fin k → BoolSemifield) :
    f.residual y = (yᶜ ᵥ* f.testingMatrixᵀ)ᶜ := rfl

/-- `(f, f.residual)` is a residuated pair (`GaloisConnection`). -/
theorem galoisConnection_residual {n k : ℕ} (f : GroupTestingScheme n k) :
    GaloisConnection f f.residual := by
  intro x y
  dsimp only [residual]
  rw [← f.vecMul_testingMatrix x]
  exact galoisConnection_vecMul_compl_transpose f.testingMatrix x y

/-- `f.residual` agrees with the canonical noncomputable `residualFun f.isResiduated`. -/
theorem residual_eq_residualFun {n k : ℕ} (f : GroupTestingScheme n k) :
    f.residual = residualFun f.isResiduated :=
  (residualFun_eq f.isResiduated f.galoisConnection_residual).symm

/-- Uniqueness of the residual map: any `g` forming a Galois connection `(f, g)` equals
`f.residual`. -/
theorem residual_unique {n k : ℕ} (f : GroupTestingScheme n k)
    {g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)}
    (hgc : GaloisConnection f g) : g = f.residual := by
  funext y
  exact hgc.u_unique f.galoisConnection_residual fun _ ↦ rfl

/-- Construct an `(n, k)`-group testing scheme directly from a testing matrix `H`. -/
def ofMatrix {n k : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) : GroupTestingScheme n k where
  toFun x := x ᵥ* H
  isResiduated' := isResiduated_vecMul H

/-- Definitional unfolding of `GroupTestingScheme.ofMatrix`. -/
theorem ofMatrix_def {n k : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) :
    ofMatrix H = ⟨fun x ↦ x ᵥ* H, isResiduated_vecMul H⟩ := rfl

/-- Evaluation of `ofMatrix H` at `x` is `x ᵥ* H`. -/
@[simp, grind =]
theorem ofMatrix_apply {n k : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield)
    (x : Fin n → BoolSemifield) : ofMatrix H x = x ᵥ* H := rfl

/-- The testing matrix of `ofMatrix H` is `H`. -/
@[simp, grind =]
theorem testingMatrix_ofMatrix {n k : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) :
    (ofMatrix H).testingMatrix = H :=
  (repMatrix_unique (fun _ ↦ rfl)).symm

/-- Every `GroupTestingScheme n k` is reconstructed from its testing matrix via `ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_testingMatrix {n k : ℕ} (f : GroupTestingScheme n k) :
    ofMatrix f.testingMatrix = f :=
  DFunLike.ext _ _ fun x ↦ f.vecMul_testingMatrix x

/-- Evaluation of `(ofMatrix H).residual y` is `(yᶜ ᵥ* Hᵀ)ᶜ`. -/
theorem residual_ofMatrix {n k : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield)
    (y : Fin k → BoolSemifield) : (ofMatrix H).residual y = (yᶜ ᵥ* Hᵀ)ᶜ := by
  rw [residual_def, testingMatrix_ofMatrix]

/-- 4-way TFAE characterization specialized to `f : GroupTestingScheme n k`. -/
theorem dRev_tfae {n k : ℕ} (f : GroupTestingScheme n k) (d : ℕ) :
    List.TFAE
      [ IsDRev f.testingMatrix d,
        ∀ x ∈ hammingBall (0 : Fin n → BoolSemifield) d, f.residual (f x) = x,
        hammingBall (0 : Fin n → BoolSemifield) d ⊆ Set.range f.residual,
        hammingBall (1 : Fin n → BoolSemifield) d ⊆ colSpace f.testingMatrix ] :=
  dRev_tfae_of_galoisConnection f.testingMatrix
    (fun x ↦ (f.vecMul_testingMatrix x).symm) f.galoisConnection_residual d

end GroupTestingScheme

/-! ### Decoders, `(n, k, d)`-Schemes, and Optimality -/

/-- A map `g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)` is a `d`-decoder
(decision scheme) for `f` if `g (f x) = x` for all `x ∈ B_δ(0, d)`. -/
def IsDecoder {n k : ℕ} (f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield))
    (g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)) (d : ℕ) : Prop :=
  ∀ x ∈ hammingBall (0 : Fin n → BoolSemifield) d, g (f x) = x

/-- Definitional unfolding of `IsDecoder`. -/
theorem isDecoder_def {n k : ℕ}
    (f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield))
    (g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)) (d : ℕ) :
    IsDecoder f g d ↔ ∀ x ∈ hammingBall (0 : Fin n → BoolSemifield) d, g (f x) = x := Iff.rfl

/-- Characterization of `IsDecoder`. -/
@[simp, grind =]
theorem isDecoder_iff {n k : ℕ}
    (f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield))
    (g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)) (d : ℕ) :
    IsDecoder f g d ↔ ∀ x ∈ hammingBall (0 : Fin n → BoolSemifield) d, g (f x) = x := Iff.rfl

/-- Monotonicity of `IsDecoder` in `d`: a `d₂`-decoder is also a `d₁`-decoder for `d₁ ≤ d₂`. -/
theorem IsDecoder.mono {n k d₁ d₂ : ℕ}
    {f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield)}
    {g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)}
    (hd : d₁ ≤ d₂) (hg : IsDecoder f g d₂) : IsDecoder f g d₁ :=
  fun x hx ↦ hg x (hammingBall_mono hd hx)

/-- Any decodable map `f` is injective on `B_δ(0, d)`. -/
theorem IsDecoder.injOn {n k d : ℕ}
    {f : (Fin n → BoolSemifield) → (Fin k → BoolSemifield)}
    {g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)}
    (hg : IsDecoder f g d) : Set.InjOn f (hammingBall (0 : Fin n → BoolSemifield) d) := by
  intro x hx y hy hxy
  calc x = g (f x) := (hg x hx).symm
    _ = g (f y) := by rw [hxy]
    _ = y := hg y hy

/-- Existence of a `d`-decoder for `f : GroupTestingScheme n k` implies `d`-separability of
`f.testingMatrix`. -/
theorem IsDecoder.isDSeparable {n k d : ℕ} (f : GroupTestingScheme n k)
    {g : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)} (hg : IsDecoder f g d) :
    IsDSeparable f.testingMatrix d := by
  intro x hx y hy hxy
  refine hg.injOn hx hy ?_
  dsimp only at hxy
  rw [← f.vecMul_testingMatrix x, ← f.vecMul_testingMatrix y, hxy]

/-- An `(n, k, d)`-group testing scheme: an `(n, k)`-group testing scheme `scheme` equipped with
a `d`-decoder `decoder`. -/
structure DecodingGroupTestingScheme (n k d : ℕ) where
  /-- Underlying `(n, k)`-group testing scheme. -/
  scheme : GroupTestingScheme n k
  /-- Decision scheme (decoder) for up to `d` infected samples. -/
  decoder : (Fin k → BoolSemifield) → (Fin n → BoolSemifield)
  /-- Verification that `decoder` decodes `scheme` on `B_δ(0, d)`. -/
  isDecoder' : IsDecoder scheme decoder d

namespace DecodingGroupTestingScheme

/-- Extensionality for `(n, k, d)`-group testing schemes. -/
@[ext (iff := false)]
theorem ext {n k d : ℕ} {S₁ S₂ : DecodingGroupTestingScheme n k d}
    (hs : S₁.scheme = S₂.scheme) (hd : S₁.decoder = S₂.decoder) : S₁ = S₂ := by
  cases S₁
  cases S₂
  cases hs
  cases hd
  rfl

/-- Two `(n, k, d)`-group testing schemes are equal iff their schemes and decoders agree. -/
theorem ext_iff {n k d : ℕ} {S₁ S₂ : DecodingGroupTestingScheme n k d} :
    S₁ = S₂ ↔ S₁.scheme = S₂.scheme ∧ S₁.decoder = S₂.decoder :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hs, hd⟩ ↦ ext hs hd⟩

/-- Decoding property of `S.decoder` for `S.scheme`. -/
theorem isDecoder {n k d : ℕ} (S : DecodingGroupTestingScheme n k d) :
    IsDecoder S.scheme S.decoder d :=
  S.isDecoder'

/-- The testing matrix of any `(n, k, d)`-group testing scheme is `d`-separable. -/
theorem isDSeparable {n k d : ℕ} (S : DecodingGroupTestingScheme n k d) :
    IsDSeparable S.scheme.testingMatrix d :=
  S.isDecoder.isDSeparable S.scheme

/-- A scheme `S : DecodingGroupTestingScheme n k d` is optimal if `d ≤ n` and every
`(n, k', d)`-group testing scheme satisfies `k ≤ k'`. -/
def IsOptimal {n k d : ℕ} (_S : DecodingGroupTestingScheme n k d) : Prop :=
  d ≤ n ∧ ∀ k' : ℕ, Nonempty (DecodingGroupTestingScheme n k' d) → k ≤ k'

/-- Definitional unfolding of `DecodingGroupTestingScheme.IsOptimal`. -/
theorem isOptimal_def {n k d : ℕ} (S : DecodingGroupTestingScheme n k d) :
    S.IsOptimal ↔ d ≤ n ∧ ∀ k' : ℕ, Nonempty (DecodingGroupTestingScheme n k' d) → k ≤ k' :=
  Iff.rfl

end DecodingGroupTestingScheme

/-- Parameter-level optimality: `(n, k, d)` admits an optimal `(n, k, d)`-group testing scheme. -/
def IsOptimalScheme (n k d : ℕ) : Prop :=
  d ≤ n ∧ Nonempty (DecodingGroupTestingScheme n k d) ∧
    ∀ k' : ℕ, Nonempty (DecodingGroupTestingScheme n k' d) → k ≤ k'

/-- Definitional unfolding of `IsOptimalScheme`. -/
theorem isOptimalScheme_def (n k d : ℕ) :
    IsOptimalScheme n k d ↔
      d ≤ n ∧ Nonempty (DecodingGroupTestingScheme n k d) ∧
        ∀ k' : ℕ, Nonempty (DecodingGroupTestingScheme n k' d) → k ≤ k' :=
  Iff.rfl

/-- Parameter-level optimality holds iff there exists an optimal `DecodingGroupTestingScheme n k d`.
-/
theorem isOptimalScheme_iff (n k d : ℕ) :
    IsOptimalScheme n k d ↔ ∃ S : DecodingGroupTestingScheme n k d, S.IsOptimal :=
  ⟨fun ⟨hd, ⟨S⟩, hk⟩ ↦ ⟨S, hd, hk⟩, fun ⟨S, hd, hk⟩ ↦ ⟨hd, ⟨S⟩, hk⟩⟩

/-! ### Residual Decoding Under `d--Rev` -/

namespace GroupTestingScheme

/-- If the testing matrix `f.testingMatrix` of an `(n, k)`-group testing scheme `f` satisfies
`d--Rev`, then the residual mapping `f.residual` is a `d`-decoder for `f`. -/
theorem isDecoder_residual_of_isDRev {n k d : ℕ} (f : GroupTestingScheme n k)
    (hrev : IsDRev f.testingMatrix d) :
    IsDecoder f f.residual d :=
  ((f.dRev_tfae d).out 1 2).mp hrev

/-- Equivalence for residual decoding: `f.residual` is a `d`-decoder for `f` iff `f.testingMatrix`
satisfies `d--Rev`. -/
theorem isDecoder_residual_iff_isDRev {n k d : ℕ} (f : GroupTestingScheme n k) :
    IsDecoder f f.residual d ↔ IsDRev f.testingMatrix d :=
  (((f.dRev_tfae d).out 1 2) : _).symm

end GroupTestingScheme

namespace DecodingGroupTestingScheme

/-- Let `S` be an `(n, k, d)`-group testing scheme whose testing matrix satisfies `d--Rev`. Then
the residual mapping `S.scheme.residual` is a `d`-decoder for `S.scheme`. -/
theorem isDecoder_residual_of_isDRev {n k d : ℕ} (S : DecodingGroupTestingScheme n k d)
    (hrev : IsDRev S.scheme.testingMatrix d) :
    IsDecoder S.scheme S.scheme.residual d :=
  S.scheme.isDecoder_residual_of_isDRev hrev

/-- Construct an `(n, k, d)`-group testing scheme from any `d--Rev` matrix `H`, using the residual
map `(ofMatrix H).residual` as decoder. -/
noncomputable def ofDRev {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield)
    (hrev : IsDRev H d) :
    DecodingGroupTestingScheme n k d where
  scheme := GroupTestingScheme.ofMatrix H
  decoder := (GroupTestingScheme.ofMatrix H).residual
  isDecoder' := (GroupTestingScheme.ofMatrix H).isDecoder_residual_of_isDRev (by simpa using hrev)

@[simp, grind =]
theorem ofDRev_scheme {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) (hrev : IsDRev H d) :
    (ofDRev H hrev).scheme = GroupTestingScheme.ofMatrix H := rfl

@[simp, grind =]
theorem ofDRev_decoder {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) (hrev : IsDRev H d) :
    (ofDRev H hrev).decoder = (GroupTestingScheme.ofMatrix H).residual := rfl

/-- Construct an `(n, k, d)`-group testing scheme from any `d`-disjunct matrix `H`. -/
noncomputable def ofDDis {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield)
    (hdis : IsDDis H d) :
    DecodingGroupTestingScheme n k d :=
  ofDRev H hdis.isDRev

@[simp, grind =]
theorem ofDDis_scheme {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) (hdis : IsDDis H d) :
    (ofDDis H hdis).scheme = GroupTestingScheme.ofMatrix H := rfl

@[simp, grind =]
theorem ofDDis_decoder {n k d : ℕ} (H : Matrix (Fin n) (Fin k) BoolSemifield) (hdis : IsDDis H d) :
    (ofDDis H hdis).decoder = (GroupTestingScheme.ofMatrix H).residual := rfl

end DecodingGroupTestingScheme

/-! ### Existence of Optimal Schemes and Concrete Separation Witnesses -/

/-- The `n × n` identity matrix over `BoolSemifield` is `d`-disjunct for every `d : ℕ`. -/
theorem isDDis_one (n d : ℕ) : IsDDis (1 : Matrix (Fin n) (Fin n) BoolSemifield) d := by
  intro T _ i hi hle
  have h0 : (1 : Matrix (Fin n) (Fin n) BoolSemifield).row i i = 1 := by
    simp [Matrix.row]
  have hsum : (∑ j ∈ T, (1 : Matrix (Fin n) (Fin n) BoolSemifield).row j) i = 0 := by
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Matrix.row, hji]
  have hle_i := hle i
  rw [h0, hsum] at hle_i
  exact one_ne_zero (le_antisymm hle_i zero_le)

/-- Non-vacuity witness: for any `n` and `d`, the identity matrix yields an `(n, n, d)`-group
testing scheme. -/
noncomputable def identityDecodingScheme (n d : ℕ) : DecodingGroupTestingScheme n n d :=
  DecodingGroupTestingScheme.ofDDis 1 (isDDis_one n d)

/-- For every `n` and `d ≤ n`, there exists an optimal `(n, k, d)`-group testing scheme
(with `k ≤ n`). -/
theorem exists_optimal_scheme (n d : ℕ) (hd : d ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ IsOptimalScheme n k d := by
  classical
  have hex : ∃ k' : ℕ, Nonempty (DecodingGroupTestingScheme n k' d) :=
    ⟨n, ⟨identityDecodingScheme n d⟩⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨identityDecodingScheme n d⟩, hd, Nat.find_spec hex,
    fun k' hk' ↦ Nat.find_min' hex hk'⟩

/-- Concrete optimality benchmark: `(2, 2, 1)` is optimal (`IsOptimalScheme 2 2 1`), because
`Fin 1 → BoolSemifield` has cardinality `2` while `B_δ(0, 1)` in `Fin 2 → BoolSemifield` has
at least `3` distinct elements. -/
theorem isOptimalScheme_two_two_one : IsOptimalScheme 2 2 1 := by
  refine ⟨by omega, ⟨identityDecodingScheme 2 1⟩, fun k' ⟨S⟩ ↦ ?_⟩
  by_contra hk
  have hk01 : k' = 0 ∨ k' = 1 := by omega
  have hinj := S.isDecoder.injOn
  have hv0 : (0 : Fin 2 → BoolSemifield) ∈ hammingBall (0 : Fin 2 → BoolSemifield) 1 := by
    rw [mem_hammingBall_zero_iff]; simp
  have hv1 : Pi.single 0 (1 : BoolSemifield) ∈ hammingBall (0 : Fin 2 → BoolSemifield) 1 := by
    rw [mem_hammingBall_zero_iff, hammingNorm_single]
  have hv2 : Pi.single 1 (1 : BoolSemifield) ∈ hammingBall (0 : Fin 2 → BoolSemifield) 1 := by
    rw [mem_hammingBall_zero_iff, hammingNorm_single]
  let f : (Fin 2 → BoolSemifield) → (Fin k' → BoolSemifield) := S.scheme
  have hne01 : f 0 ≠ f (Pi.single 0 1) := by
    intro heq
    have := hinj hv0 hv1 heq
    have := congrFun this 0
    simp at this
  have hne02 : f 0 ≠ f (Pi.single 1 1) := by
    intro heq
    have := hinj hv0 hv2 heq
    have := congrFun this 1
    simp at this
  have hne12 : f (Pi.single 0 1) ≠ f (Pi.single 1 1) := by
    intro heq
    have := hinj hv1 hv2 heq
    have := congrFun this 0
    simp at this
  rcases hk01 with rfl | rfl
  · exact hne01 (Subsingleton.elim _ _)
  · rcases BoolSemifield.eq_zero_or_eq_one (f 0 0) with h0 | h0 <;>
      rcases BoolSemifield.eq_zero_or_eq_one (f (Pi.single 0 1) 0) with h1 | h1 <;>
      rcases BoolSemifield.eq_zero_or_eq_one (f (Pi.single 1 1) 0) with h2 | h2
    · exact hne01 (funext fun j ↦ by fin_cases j; exact h0.trans h1.symm)
    · exact hne01 (funext fun j ↦ by fin_cases j; exact h0.trans h1.symm)
    · exact hne02 (funext fun j ↦ by fin_cases j; exact h0.trans h2.symm)
    · exact hne12 (funext fun j ↦ by fin_cases j; exact h1.trans h2.symm)
    · exact hne12 (funext fun j ↦ by fin_cases j; exact h1.trans h2.symm)
    · exact hne02 (funext fun j ↦ by fin_cases j; exact h0.trans h2.symm)
    · exact hne01 (funext fun j ↦ by fin_cases j; exact h0.trans h1.symm)
    · exact hne01 (funext fun j ↦ by fin_cases j; exact h0.trans h1.symm)

/-- Concrete `3 × 2` testing matrix with rows `[1, 0]`, `[0, 1]`, `[1, 1]`, witnessing that
`1`-separability and existence of a `(3, 2, 1)`-decoder are strictly weaker than `1--Dis`,
`1--Rev`, and residual decoding. -/
def sepNotDisMatrix : Matrix (Fin 3) (Fin 2) BoolSemifield :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => 1
    | 2, 1 => 1

/-- Explicit non-residual `1`-decoder for `sepNotDisMatrix`. -/
def sepNotDisDecoder (y : Fin 2 → BoolSemifield) : Fin 3 → BoolSemifield :=
  if y = 0 then 0
  else if y = Pi.single 0 1 then Pi.single 0 1
  else if y = Pi.single 1 1 then Pi.single 1 1
  else Pi.single 2 1

private lemma hammingBall_fin3_one_cases {x : Fin 3 → BoolSemifield}
    (hx : x ∈ hammingBall (0 : Fin 3 → BoolSemifield) 1) :
    x = 0 ∨ x = Pi.single 0 1 ∨ x = Pi.single 1 1 ∨ x = Pi.single 2 1 := by
  rw [mem_hammingBall_zero_iff, hammingNorm_eq_card_eq_one] at hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h0 | h1
  · left
    funext i
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    rcases BoolSemifield.eq_zero_or_eq_one (x i) with hxi | hxi
    · exact hxi
    · exact absurd hxi (h0 (Finset.mem_univ i))
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hxa : x a = 1 :=
      (Finset.mem_filter.mp ((Finset.ext_iff.mp ha a).mpr (Finset.mem_singleton_self a))).2
    have hsingle : x = Pi.single a 1 := by
      funext i
      rcases eq_or_ne i a with rfl | hia
      · simp [hxa]
      · simp only [Pi.single_apply, hia, ↓reduceIte]
        rcases BoolSemifield.eq_zero_or_eq_one (x i) with hxi | hxi
        · exact hxi
        · have him : i ∈ ({a} : Finset (Fin 3)) :=
            ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          exact absurd (Finset.mem_singleton.mp him) hia
    fin_cases a
    · exact Or.inr (Or.inl hsingle)
    · exact Or.inr (Or.inr (Or.inl hsingle))
    · exact Or.inr (Or.inr (Or.inr hsingle))

/-- `sepNotDisMatrix` admits a valid `(3, 2, 1)`-group testing scheme via `sepNotDisDecoder`. -/
def sepNotDisScheme : DecodingGroupTestingScheme 3 2 1 where
  scheme := GroupTestingScheme.ofMatrix sepNotDisMatrix
  decoder := sepNotDisDecoder
  isDecoder' := by
    intro x hx
    change sepNotDisDecoder (x ᵥ* sepNotDisMatrix) = x
    rcases hammingBall_fin3_one_cases hx with rfl | rfl | rfl | rfl
    · funext i; revert i; decide
    · funext i; revert i; decide
    · funext i; revert i; decide
    · funext i; revert i; decide

/-- `sepNotDisMatrix` is `1`-separable (`IsDSeparable`) yet fails `IsDDis _ 1`, `IsDRev _ 1`, and
decoding via the residual mapping. -/
theorem sepNotDisMatrix_separates_not_dRev :
    IsDSeparable sepNotDisMatrix 1 ∧
      ¬ IsDDis sepNotDisMatrix 1 ∧
      ¬ IsDRev sepNotDisMatrix 1 ∧
      ¬ IsDecoder (GroupTestingScheme.ofMatrix sepNotDisMatrix)
          (GroupTestingScheme.ofMatrix sepNotDisMatrix).residual 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sepNotDisScheme] using sepNotDisScheme.isDSeparable
  · intro hdis
    apply hdis {2} (by simp) 0 (by decide)
    intro j
    fin_cases j <;> decide
  · intro hrev
    rw [isDRev_iff_isDDis] at hrev
    apply hrev {2} (by simp) 0 (by decide)
    intro j
    fin_cases j <;> decide
  · intro hdec
    have he2 : Pi.single 2 (1 : BoolSemifield) ∈ hammingBall (0 : Fin 3 → BoolSemifield) 1 := by
      rw [mem_hammingBall_zero_iff, hammingNorm_single]
    have hres := congrFun (hdec (Pi.single 2 1) he2) 0
    revert hres
    decide

end Papers.arxiv_2202_05876
