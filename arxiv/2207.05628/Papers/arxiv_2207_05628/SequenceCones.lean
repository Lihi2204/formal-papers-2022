module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.GaussianWindow
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2207_05628.Lattices

/-!
# Non-Collinear and Hermitian Sequence Cones

This module formalizes the collinearity characterization of conjugate phase equivalence, the
sequence classes `c₀₀(Λ)`, `ℓ²_𝒪(Λ)`, and `ℓ²_ℋ(Λ)` in `ℓ²(Λ)`, positive and infinite-dimensional
cones in vector spaces, and the nonemptiness and infinite-dimensionality of the finitely supported
non-collinear and Hermitian sequence cones on Euclidean lattices for `0 < d` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2207.05628».phaseEquiv_conj_iff_exists_line`: characterization of
  `Gabor.PhaseEquiv f (fun y ↦ star (f y))` via collinearity along a line `e^{iα} ℝ`.
* `Papers.«arxiv-2207.05628».lpConj`, `Papers.«arxiv-2207.05628».finitelySupportedSeqSet`,
  `Papers.«arxiv-2207.05628».hasSum_of_mem_finitelySupportedSeqSet`: entrywise conjugation on
  `ℓ²(ι)` and finitely supported sequences `c₀₀(Λ) ⊆ ℓ²(Λ)`.
* `Papers.«arxiv-2207.05628».nonCollinearSeqSet`, `Papers.«arxiv-2207.05628».latticeNegEquiv`,
  `Papers.«arxiv-2207.05628».hermitianSeqSet`: non-collinear sequences `ℓ²_𝒪(Λ)`, lattice negation,
  and Hermitian sequences `ℓ²_ℋ(Λ)`.
* `Papers.«arxiv-2207.05628».IsPositiveCone`, `Papers.«arxiv-2207.05628».IsInfiniteDimCone`,
  `Papers.«arxiv-2207.05628».not_subset_finite_submodule_of_linearIndependent`,
  `Papers.«arxiv-2207.05628».IsInfiniteDimCone.image_of_injOn_span`,
  `Papers.«arxiv-2207.05628».IsInfiniteDimCone.image_of_injective`: positive cones,
  infinite-dimensional cones, and linear image transfer.
* Cone infinite-dimensionality (`0 < d`):
`Papers.«arxiv-2207.05628».nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear` and
`Papers.«arxiv-2207.05628».nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear_hermitian`.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`):
* Section 1.2 (lines 270–275): cones and infinite-dimensional cones (`IsPositiveCone`,
  `IsInfiniteDimCone`).
* Section 3.2 (`\label{lemma:funcion_values_lines}`, line 729): collinearity criterion for
  `f ~ conj f` and non-collinear sequence class `ℓ²_𝒪(Λ)`.
* Section 3.5 (lines 1083–1089, 1193–1195): Hermitian sequences `ℓ²_ℋ(Λ)` and
  infinite-dimensionality of non-collinear and Hermitian sequence cones.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

/-! ### 1. Conjugate phase equivalence and entrywise conjugation on `ℓ²` -/

section PhaseEquivAndConj

private lemma star_exp_I_mul_real (α : ℝ) :
    star (Complex.exp (Complex.I * (α : ℂ))) = Complex.exp (-Complex.I * (α : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [mul_comm]

/-- For any index type `Y` and `f : Y → ℂ`, `f` is phase-equivalent to `fun y ↦ star (f y)` if and
only if there exists `α : ℝ` such that every value `f y` lies on the line `e^{iα} ℝ`. -/
theorem phaseEquiv_conj_iff_exists_line {Y : Type*} (f : Y → ℂ) :
    Gabor.PhaseEquiv f (fun y ↦ star (f y)) ↔
      ∃ α : ℝ, ∀ y : Y, ∃ r : ℝ, f y = Complex.exp (Complex.I * α) * r := by
  rw [Gabor.phaseEquiv_iff]
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ / 2, fun y ↦ ?_⟩
    let z := Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) * f y
    have hconj : star z = z := by
      have hstar_exp : star (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) =
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
        have := star_exp_I_mul_real (-(θ / 2))
        simpa [neg_mul] using this
      calc star z
          = star (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) * star (f y) := by
              simp [z, mul_comm]
        _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * star (f y) := by
              rw [hstar_exp]
        _ = Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * (θ : ℂ)) * star (f y) := by
              congr 2
              push_cast
              ring
        _ = z := by
              dsimp only [z]
              rw [Complex.exp_add, mul_assoc, ← hθ y]
    have him : z.im = 0 := Complex.conj_eq_iff_im.mp hconj
    refine ⟨z.re, ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    calc f y
        = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * z := by
            dsimp only [z]
            rw [← mul_assoc, ← Complex.exp_add]
            have : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]
      _ = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (z.re : ℂ) := by
            rw [← hz_eq]
  · rintro ⟨α, hα⟩
    refine ⟨2 * α, fun y ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα y
    rw [hr, star_mul, star_exp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
    calc Complex.exp (Complex.I * (α : ℂ)) * (r : ℂ)
        = (Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) * Complex.exp (-Complex.I * (α : ℂ))) *
            (r : ℂ) := by
            congr 1
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
      _ = Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) *
            ((r : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) := by ring

/-- Entrywise complex conjugation on `lp (fun _ : ι ↦ ℂ) 2`. -/
def lpConj {ι : Type*} (c : lp (fun _ : ι ↦ ℂ) 2) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ star (c i), memℓp_gen (by
    simpa using (lp.memℓp c).summable (by norm_num))⟩

theorem lpConj_def {ι : Type*} (c : lp (fun _ : ι ↦ ℂ) 2) :
    (lpConj c : ι → ℂ) = fun i ↦ star (c i) := by rfl

@[simp, grind =] theorem lpConj_apply {ι : Type*} (c : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    lpConj c i = star (c i) := by rfl

@[simp] theorem lpConj_lpConj {ι : Type*} (c : lp (fun _ : ι ↦ ℂ) 2) :
    lpConj (lpConj c) = c := by
  ext i; simp

@[simp] theorem lpConj_zero {ι : Type*} :
    lpConj (0 : lp (fun _ : ι ↦ ℂ) 2) = 0 := by
  ext i; simp

@[simp] theorem lpConj_add {ι : Type*} (c₁ c₂ : lp (fun _ : ι ↦ ℂ) 2) :
    lpConj (c₁ + c₂) = lpConj c₁ + lpConj c₂ := by
  ext i; simp

@[simp] theorem lpConj_smul {ι : Type*} (z : ℂ) (c : lp (fun _ : ι ↦ ℂ) 2) :
    lpConj (z • c) = star z • lpConj c := by
  ext i; simp

end PhaseEquivAndConj

/-! ### 2. Sequence classes `c₀₀(Λ)`, `ℓ²_𝒪(Λ)`, and `ℓ²_ℋ(Λ)` -/

section SequenceClasses

variable {d : ℕ}

/-- Finitely supported sequences `c₀₀(Λ)` inside `ℓ²(Λ)`. -/
def finitelySupportedSeqSet (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (lp (fun _ : ↥Λ ↦ ℂ) 2) :=
  {c : lp (fun _ : ↥Λ ↦ ℂ) 2 | (Function.support (c : ↥Λ → ℂ)).Finite}

theorem finitelySupportedSeqSet_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    finitelySupportedSeqSet Λ =
      {c : lp (fun _ : ↥Λ ↦ ℂ) 2 | (Function.support (c : ↥Λ → ℂ)).Finite} := by rfl

@[simp, grind =] theorem mem_finitelySupportedSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    c ∈ finitelySupportedSeqSet Λ ↔ (Function.support (c : ↥Λ → ℂ)).Finite := by rfl

/-- The zero sequence belongs to `finitelySupportedSeqSet Λ`. -/
theorem zero_mem_finitelySupportedSeqSet (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : lp (fun _ : ↥Λ ↦ ℂ) 2) ∈ finitelySupportedSeqSet Λ := by
  rw [mem_finitelySupportedSeqSet_iff]
  have h0 : ((0 : lp (fun _ : ↥Λ ↦ ℂ) 2) : ↥Λ → ℂ) = 0 := lp.coeFn_zero (fun _ : ↥Λ ↦ ℂ) 2
  rw [h0, Function.support_zero]
  exact Set.finite_empty

/-- `finitelySupportedSeqSet Λ` is closed under addition. -/
theorem add_mem_finitelySupportedSeqSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {c₁ c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc₁ : c₁ ∈ finitelySupportedSeqSet Λ) (hc₂ : c₂ ∈ finitelySupportedSeqSet Λ) :
    c₁ + c₂ ∈ finitelySupportedSeqSet Λ :=
  (hc₁.union hc₂).subset (Function.support_add _ _)

/-- `finitelySupportedSeqSet Λ` is closed under complex scalar multiplication. -/
theorem smul_mem_finitelySupportedSeqSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (z : ℂ) {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) :
    z • c ∈ finitelySupportedSeqSet Λ := by
  rw [mem_finitelySupportedSeqSet_iff] at hc ⊢
  have hsmul : ((z • c : lp (fun _ : ↥Λ ↦ ℂ) 2) : ↥Λ → ℂ) = z • (c : ↥Λ → ℂ) :=
    lp.coeFn_smul z c
  rw [hsmul]
  refine hc.subset fun x hx ↦ ?_
  simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hx
  exact hx.2

/-- `finitelySupportedSeqSet Λ` is invariant under entrywise complex conjugation `lpConj`. -/
theorem lpConj_mem_finitelySupportedSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    lpConj c ∈ finitelySupportedSeqSet Λ ↔ c ∈ finitelySupportedSeqSet Λ := by
  simp only [mem_finitelySupportedSeqSet_iff, Function.support, lpConj_apply, ne_eq,
    star_eq_zero]

/-- For `c ∈ finitelySupportedSeqSet Λ`, the series `fun x : ↥Λ ↦ c x • v x` has `HasSum`
equal to its finite sum over `(mem_finitelySupportedSeqSet_iff.mp hc).toFinset`. -/
theorem hasSum_of_mem_finitelySupportedSeqSet
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {V : Type*} [AddCommMonoid V] [Module ℂ V]
    [TopologicalSpace V]
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ) (v : ↥Λ → V) :
    HasSum (fun x : ↥Λ ↦ c x • v x)
      (∑ x ∈ (mem_finitelySupportedSeqSet_iff.mp hc).toFinset, c x • v x) := by
  have hfin : (Function.support (c : ↥Λ → ℂ)).Finite := hc
  refine hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_
  have hx0 : c x = 0 := by
    by_contra hne
    exact hx (hfin.mem_toFinset.mpr hne)
  simp [hx0]

/-- Non-collinear sequences `ℓ²_𝒪(Λ)`: sequences in `ℓ²(Λ)` whose values do not all lie on a
single real line `e^{iα} ℝ` through the origin in `ℂ`. -/
def nonCollinearSeqSet (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (lp (fun _ : ↥Λ ↦ ℂ) 2) :=
  {c : lp (fun _ : ↥Λ ↦ ℂ) 2 |
    ¬ ∃ α : ℝ, ∀ x : ↥Λ, ∃ r : ℝ, c x = Complex.exp (Complex.I * α) * r}

theorem nonCollinearSeqSet_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    nonCollinearSeqSet Λ =
      {c : lp (fun _ : ↥Λ ↦ ℂ) 2 |
        ¬ ∃ α : ℝ, ∀ x : ↥Λ, ∃ r : ℝ, c x = Complex.exp (Complex.I * α) * r} := by rfl

@[simp, grind =] theorem mem_nonCollinearSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    c ∈ nonCollinearSeqSet Λ ↔
      ¬ ∃ α : ℝ, ∀ x : ↥Λ, ∃ r : ℝ, c x = Complex.exp (Complex.I * α) * r := by rfl

/-- Characterization of `nonCollinearSeqSet Λ` via failure of conjugate phase equivalence. -/
theorem mem_nonCollinearSeqSet_iff_not_phaseEquiv_conj
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    c ∈ nonCollinearSeqSet Λ ↔
      ¬ Gabor.PhaseEquiv (c : ↥Λ → ℂ) (fun x ↦ star (c x)) := by
  rw [mem_nonCollinearSeqSet_iff, phaseEquiv_conj_iff_exists_line]

/-- `nonCollinearSeqSet Λ` is invariant under entrywise complex conjugation `lpConj`. -/
theorem lpConj_mem_nonCollinearSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    lpConj c ∈ nonCollinearSeqSet Λ ↔ c ∈ nonCollinearSeqSet Λ := by
  rw [mem_nonCollinearSeqSet_iff, mem_nonCollinearSeqSet_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨α, hα⟩
    refine ⟨-α, fun x ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα x
    have h1 : star (lpConj c x) = c x := by simp
    rw [← h1, hr, star_mul, star_exp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
    refine ⟨r, ?_⟩
    have : (-Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) := by push_cast; ring
    rw [this, mul_comm]
  · rintro ⟨α, hα⟩
    refine ⟨-α, fun x ↦ ?_⟩
    obtain ⟨r, hr⟩ := hα x
    rw [lpConj_apply, hr, star_mul, star_exp_I_mul_real, Complex.star_def, Complex.conj_ofReal]
    refine ⟨r, ?_⟩
    have : (-Complex.I * (α : ℂ)) = Complex.I * ((-α : ℝ) : ℂ) := by push_cast; ring
    rw [this, mul_comm]

/-- `nonCollinearSeqSet Λ` is closed under positive real scaling. -/
theorem smul_mem_nonCollinearSeqSet_of_pos
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc : c ∈ nonCollinearSeqSet Λ) {κ : ℝ} (hκ : 0 < κ) :
    κ • c ∈ nonCollinearSeqSet Λ := by
  rw [mem_nonCollinearSeqSet_iff] at hc ⊢
  rintro ⟨α, hα⟩
  apply hc
  refine ⟨α, fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := hα x
  have h1 : (κ : ℂ) * c x = Complex.exp (Complex.I * α) * r := by
    simpa [lp.coeFn_smul, Complex.real_smul] using hr
  refine ⟨κ⁻¹ * r, ?_⟩
  calc c x = (κ : ℂ)⁻¹ * ((κ : ℂ) * c x) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hκ.ne'), one_mul]
    _ = (κ : ℂ)⁻¹ * (Complex.exp (Complex.I * α) * r) := by rw [h1]
    _ = Complex.exp (Complex.I * α) * ((κ⁻¹ * r : ℝ) : ℂ) := by
          push_cast; ring

/-- Negation involution on a Euclidean lattice `Λ`. -/
def latticeNegEquiv {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ) :
    ↥Λ ≃ ↥Λ where
  toFun x := ⟨-x.1, neg_mem_of_isEuclidLattice hΛ x.2⟩
  invFun x := ⟨-x.1, neg_mem_of_isEuclidLattice hΛ x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

@[simp] theorem coe_latticeNegEquiv {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) (x : ↥Λ) :
    ((latticeNegEquiv hΛ x : ↥Λ) : EuclideanSpace ℝ (Fin d)) = -x.1 := by rfl

/-- Hermitian sequences `ℓ²_ℋ(Λ)`: sequences `c ∈ ℓ²(Λ)` satisfying `c_{-λ} = star (c_λ)` for
all `λ ∈ Λ`. -/
def hermitianSeqSet (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (lp (fun _ : ↥Λ ↦ ℂ) 2) :=
  {c : lp (fun _ : ↥Λ ↦ ℂ) 2 | ∀ x y : ↥Λ, y.1 = -x.1 → c y = star (c x)}

theorem hermitianSeqSet_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    hermitianSeqSet Λ =
      {c : lp (fun _ : ↥Λ ↦ ℂ) 2 | ∀ x y : ↥Λ, y.1 = -x.1 → c y = star (c x)} := by rfl

@[simp, grind =] theorem mem_hermitianSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    c ∈ hermitianSeqSet Λ ↔ ∀ x y : ↥Λ, y.1 = -x.1 → c y = star (c x) := by rfl

/-- The zero sequence belongs to `hermitianSeqSet Λ`. -/
theorem zero_mem_hermitianSeqSet (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : lp (fun _ : ↥Λ ↦ ℂ) 2) ∈ hermitianSeqSet Λ := by
  simp [hermitianSeqSet]

/-- `hermitianSeqSet Λ` is closed under addition. -/
theorem add_mem_hermitianSeqSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {c₁ c₂ : lp (fun _ : ↥Λ ↦ ℂ) 2}
    (hc₁ : c₁ ∈ hermitianSeqSet Λ) (hc₂ : c₂ ∈ hermitianSeqSet Λ) :
    c₁ + c₂ ∈ hermitianSeqSet Λ := by
  intro x y hxy
  simp [hc₁ x y hxy, hc₂ x y hxy]

/-- `hermitianSeqSet Λ` is closed under real scalar multiplication. -/
theorem real_smul_mem_hermitianSeqSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ hermitianSeqSet Λ) :
    r • c ∈ hermitianSeqSet Λ := by
  intro x y hxy
  simp [Complex.real_smul, hc x y hxy]

/-- `hermitianSeqSet Λ` is invariant under entrywise complex conjugation `lpConj`. -/
theorem lpConj_mem_hermitianSeqSet_iff
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {c : lp (fun _ : ↥Λ ↦ ℂ) 2} :
    lpConj c ∈ hermitianSeqSet Λ ↔ c ∈ hermitianSeqSet Λ := by
  simp only [mem_hermitianSeqSet_iff, lpConj_apply]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ by rw [h x y hxy]⟩
  exact star_injective (h x y hxy)

end SequenceClasses

/-! ### 3. Positive and infinite-dimensional cones -/

section Cones

/-- A subset `C` of a real vector space `V` is a positive cone if `κ • v ∈ C` for every `v ∈ C`
and `κ > 0`. -/
def IsPositiveCone {V : Type*} [AddCommMonoid V] [Module ℝ V] (C : Set V) : Prop :=
  ∀ v ∈ C, ∀ κ : ℝ, 0 < κ → κ • v ∈ C

theorem isPositiveCone_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (C : Set V) :
    IsPositiveCone C = ∀ v ∈ C, ∀ κ : ℝ, 0 < κ → κ • v ∈ C := by rfl

@[simp, grind =] theorem isPositiveCone_iff {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {C : Set V} :
    IsPositiveCone C ↔ ∀ v ∈ C, ∀ κ : ℝ, 0 < κ → κ • v ∈ C := by rfl

/-- A subset `C` of a `𝕜`-vector space `V` (also carrying an `ℝ`-module structure) is an
infinite-dimensional cone if it is a positive cone not contained in any finite-dimensional
`𝕜`-subspace of `V`. -/
def IsInfiniteDimCone (𝕜 : Type*) {V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module ℝ V] [Module 𝕜 V] (C : Set V) : Prop :=
  IsPositiveCone C ∧ ∀ W : Submodule 𝕜 V, Module.Finite 𝕜 W → ¬ C ⊆ (W : Set V)

theorem isInfiniteDimCone_def (𝕜 : Type*) {V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module ℝ V] [Module 𝕜 V] (C : Set V) :
    IsInfiniteDimCone 𝕜 C =
      (IsPositiveCone C ∧ ∀ W : Submodule 𝕜 V, Module.Finite 𝕜 W → ¬ C ⊆ (W : Set V)) := by rfl

@[simp, grind =] theorem isInfiniteDimCone_iff (𝕜 : Type*) {V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module ℝ V] [Module 𝕜 V] {C : Set V} :
    IsInfiniteDimCone 𝕜 C ↔
      IsPositiveCone C ∧ ∀ W : Submodule 𝕜 V, Module.Finite 𝕜 W → ¬ C ⊆ (W : Set V) := by rfl

/-- If `C` contains an infinite `𝕜`-linearly independent family `{v_n : n ∈ ℕ}`, then `C` is not
contained in any finite-dimensional `𝕜`-subspace of `V`. -/
theorem not_subset_finite_submodule_of_linearIndependent (𝕜 : Type*) {V : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {C : Set V} {v : ℕ → V}
    (hv_mem : ∀ n : ℕ, v n ∈ C) (hv_ind : LinearIndependent 𝕜 v) :
    ∀ W : Submodule 𝕜 V, Module.Finite 𝕜 W → ¬ C ⊆ (W : Set V) := by
  intro W hW hsub
  let vW : ℕ → W := fun n ↦ ⟨v n, hsub (hv_mem n)⟩
  have hvW_ind : LinearIndependent 𝕜 vW := hv_ind.of_comp W.subtype
  have : Module.Finite 𝕜 W := hW
  exact Infinite.not_finite hvW_ind.finite

/-- Image transfer of `IsInfiniteDimCone` under a `𝕜`-linear map that commutes with `ℝ`-scaling
and is injective on `Submodule.span 𝕜 C`. -/
theorem IsInfiniteDimCone.image_of_injOn_span {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module ℝ V] [Module 𝕜 V]
    [AddCommGroup W] [Module ℝ W] [Module 𝕜 W]
    {C : Set V} (hC : IsInfiniteDimCone 𝕜 C) (L : V →ₗ[𝕜] W)
    (hL_real : ∀ (r : ℝ) (v : V), L (r • v) = r • L v)
    (hinj : Set.InjOn L (Submodule.span 𝕜 C : Set V)) :
    IsInfiniteDimCone 𝕜 (L '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ κ hκ
    exact ⟨κ • v, hC.1 v hv κ hκ, hL_real κ v⟩
  · intro U hU hsub
    let S := Submodule.span 𝕜 C
    have hS_le : S ≤ U.comap L := by
      rw [Submodule.span_le]
      rintro v hv
      exact hsub ⟨v, hv, rfl⟩
    let f : S →ₗ[𝕜] U :=
      { toFun := fun x ↦ ⟨L x.1, hS_le x.2⟩
        map_add' := fun x y ↦ Subtype.ext (L.map_add x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (L.map_smul r x.1) }
    have hf_inj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (hinj x.2 y.2 (Subtype.mk.inj hxy))
    have : Module.Finite 𝕜 U := hU
    have : Module.Finite 𝕜 S := Module.Finite.of_injective f hf_inj
    exact hC.2 S this Submodule.subset_span

/-- Image transfer of `IsInfiniteDimCone` under an injective `𝕜`-linear map commuting with
`ℝ`-scaling. -/
theorem IsInfiniteDimCone.image_of_injective {𝕜 V W : Type*} [Field 𝕜]
    [AddCommGroup V] [Module ℝ V] [Module 𝕜 V]
    [AddCommGroup W] [Module ℝ W] [Module 𝕜 W]
    {C : Set V} (hC : IsInfiniteDimCone 𝕜 C) (L : V →ₗ[𝕜] W)
    (hL_real : ∀ (r : ℝ) (v : V), L (r • v) = r • L v)
    (hinj : Function.Injective L) :
    IsInfiniteDimCone 𝕜 (L '' C) :=
  hC.image_of_injOn_span L hL_real hinj.injOn

variable {d : ℕ}

private lemma zsmul_mem_of_isEuclidLattice {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) (m : ℤ) :
    m • x ∈ Λ := by
  obtain ⟨A, rfl⟩ := hΛ
  exact Submodule.smul_mem (matrixLattice A) m hx

private lemma zsmul_ne_of_ne_zero {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ 0)
    {a b : ℤ} (hab : a ≠ b) : (a • x₀) ≠ (b • x₀) := by
  intro h
  have h1 : ((a - b : ℤ) : ℝ) • x₀ = 0 := by
    rw [Int.cast_sub, sub_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, h, sub_self]
  rcases smul_eq_zero.mp h1 with hcoeff | hx
  · rw [Int.cast_sub, sub_eq_zero] at hcoeff
    exact hab (Int.cast_injective hcoeff)
  · exact hx₀ hx

/-- Explicit 4-point Hermitian non-collinear witness sequence supported on
`{± x₀, ± ((n + 2 : ℤ) • x₀)}` for `x₀ ∈ Λ \ {0}` and `n : ℕ`. -/
private def fourPointWitness {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : x₀ ∈ Λ) (n : ℕ) :
    lp (fun _ : ↥Λ ↦ ℂ) 2 :=
  let m : ℤ := (n + 2 : ℕ)
  lp.single 2 (⟨x₀, hx₀⟩ : ↥Λ) (1 : ℂ) +
    lp.single 2 (⟨-x₀, neg_mem_of_isEuclidLattice hΛ hx₀⟩ : ↥Λ) (1 : ℂ) +
    lp.single 2 (⟨m • x₀, zsmul_mem_of_isEuclidLattice hΛ hx₀ m⟩ : ↥Λ) Complex.I +
    lp.single 2 (⟨-(m • x₀), neg_mem_of_isEuclidLattice hΛ
      (zsmul_mem_of_isEuclidLattice hΛ hx₀ m)⟩ : ↥Λ) (-Complex.I)

private lemma fourPointWitness_mem_finitelySupported
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Λ) (n : ℕ) :
    fourPointWitness hΛ x₀ hx₀ n ∈ finitelySupportedSeqSet Λ := by
  have hsingle : ∀ (p : ↥Λ) (z : ℂ), lp.single (p := 2) p z ∈ finitelySupportedSeqSet Λ := by
    intro p z
    refine (Set.finite_singleton p).subset ?_
    intro x hx
    simp only [Function.mem_support, lp.single_apply, Pi.single_apply] at hx
    by_contra hne
    exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  exact add_mem_finitelySupportedSeqSet
    (add_mem_finitelySupportedSeqSet
      (add_mem_finitelySupportedSeqSet (hsingle _ _) (hsingle _ _))
      (hsingle _ _))
    (hsingle _ _)

private lemma fourPointWitness_mem_hermitian
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Λ) (hx₀_ne : x₀ ≠ 0) (n : ℕ) :
    fourPointWitness hΛ x₀ hx₀ n ∈ hermitianSeqSet Λ := by
  intro x y hxy
  let m : ℤ := (n + 2 : ℕ)
  have hm2 : (2 : ℤ) ≤ m := by dsimp [m]; omega
  dsimp only [fourPointWitness]
  simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
  have h12 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ -x₀ := by
    simpa [one_zsmul, neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ -1)
  have h13 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ m • x₀ := by
    simpa [one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ m)
  have h14 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m • x₀) := by
    simpa [one_zsmul, neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ -m)
  have h23 : (-x₀ : EuclideanSpace ℝ (Fin d)) ≠ m • x₀ := by
    simpa [neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (-1 : ℤ) ≠ m)
  have h24 : (-x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m • x₀) := by
    simpa [neg_one_zsmul, neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (-1 : ℤ) ≠ -m)
  have h34 : (m • x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m • x₀) := by
    simpa [neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : m ≠ -m)
  have hiff1 : y = (⟨x₀, hx₀⟩ : ↥Λ) ↔
      x = (⟨-x₀, neg_mem_of_isEuclidLattice hΛ hx₀⟩ : ↥Λ) := by
    simp only [Subtype.ext_iff, hxy]
    exact ⟨fun h ↦ by rw [← neg_neg x.1, h], fun h ↦ by rw [h, neg_neg]⟩
  have hiff2 : y = (⟨-x₀, neg_mem_of_isEuclidLattice hΛ hx₀⟩ : ↥Λ) ↔
      x = (⟨x₀, hx₀⟩ : ↥Λ) := by
    simp only [Subtype.ext_iff, hxy]
    exact ⟨fun h ↦ neg_injective h, fun h ↦ by rw [h]⟩
  have hiff3 : y = (⟨m • x₀, zsmul_mem_of_isEuclidLattice hΛ hx₀ m⟩ : ↥Λ) ↔
      x = (⟨-(m • x₀), neg_mem_of_isEuclidLattice hΛ
        (zsmul_mem_of_isEuclidLattice hΛ hx₀ m)⟩ : ↥Λ) := by
    simp only [Subtype.ext_iff, hxy]
    exact ⟨fun h ↦ by rw [← neg_neg x.1, h], fun h ↦ by rw [h, neg_neg]⟩
  have hiff4 : y = (⟨-(m • x₀), neg_mem_of_isEuclidLattice hΛ
      (zsmul_mem_of_isEuclidLattice hΛ hx₀ m)⟩ : ↥Λ) ↔
      x = (⟨m • x₀, zsmul_mem_of_isEuclidLattice hΛ hx₀ m⟩ : ↥Λ) := by
    simp only [Subtype.ext_iff, hxy]
    exact ⟨fun h ↦ neg_injective h, fun h ↦ by rw [h]⟩
  rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl, if_congr hiff3 rfl rfl,
    if_congr hiff4 rfl rfl]
  split_ifs <;> simp_all [Subtype.ext_iff]

private lemma fourPointWitness_mem_nonCollinear
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Λ) (hx₀_ne : x₀ ≠ 0) (n : ℕ) :
    fourPointWitness hΛ x₀ hx₀ n ∈ nonCollinearSeqSet Λ := by
  rw [mem_nonCollinearSeqSet_iff]
  rintro ⟨α, hα⟩
  let m : ℤ := (n + 2 : ℕ)
  have hm2 : (2 : ℤ) ≤ m := by dsimp [m]; omega
  let p₁ : ↥Λ := ⟨x₀, hx₀⟩
  let p₃ : ↥Λ := ⟨m • x₀, zsmul_mem_of_isEuclidLattice hΛ hx₀ m⟩
  have h12 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ -x₀ := by
    simpa [one_zsmul, neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ -1)
  have h13 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ m • x₀ := by
    simpa [one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ m)
  have h14 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m • x₀) := by
    simpa [one_zsmul, neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ -m)
  have h23 : (-x₀ : EuclideanSpace ℝ (Fin d)) ≠ m • x₀ := by
    simpa [neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (-1 : ℤ) ≠ m)
  have h34 : (m • x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m • x₀) := by
    simpa [neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : m ≠ -m)
  have hval1 : fourPointWitness hΛ x₀ hx₀ n p₁ = 1 := by
    dsimp only [fourPointWitness, p₁]
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, ite_true]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h12),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h13),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h14)]
    ring
  have hval3 : fourPointWitness hΛ x₀ hx₀ n p₃ = Complex.I := by
    dsimp only [fourPointWitness, p₃, m]
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, ite_true]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h13.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h23.symm),
      ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h34)]
    ring
  obtain ⟨r₁, hr₁⟩ := hα p₁
  obtain ⟨r₃, hr₃⟩ := hα p₃
  rw [hval1] at hr₁
  rw [hval3] at hr₃
  have hexp_eq : Complex.exp (Complex.I * α) = (r₁ : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left hr₁.symm
  rw [hexp_eq] at hr₃
  have him := congrArg Complex.im hr₃
  simp at him

private lemma lp_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma linearIndependent_fourPointWitness
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Λ) (hx₀_ne : x₀ ≠ 0) :
    LinearIndependent ℂ (fun n : ℕ ↦ fourPointWitness hΛ x₀ hx₀ n) := by
  rw [linearIndependent_iff]
  intro l hl
  have hcard : ∀ (k : ℕ) (s : Finset ℕ), s.card ≤ k → l.support ⊆ s → l = 0 := by
    intro k
    induction k with
    | zero =>
        intro s hs hsub
        rw [Nat.le_zero, Finset.card_eq_zero] at hs
        subst hs
        rw [Finset.subset_empty] at hsub
        exact Finsupp.support_eq_empty.mp hsub
    | succ k ih =>
        intro s hs hsub
        by_cases hempty : s = ∅
        · subst hempty
          rw [Finset.subset_empty] at hsub
          exact Finsupp.support_eq_empty.mp hsub
        · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
          let n_max := s.max' hne
          let m_max : ℤ := (n_max + 2 : ℕ)
          let p_max : ↥Λ := ⟨m_max • x₀, zsmul_mem_of_isEuclidLattice hΛ hx₀ m_max⟩
          have hsum_lp : ∑ n ∈ s, l n • fourPointWitness hΛ x₀ hx₀ n = 0 := by
            have hlin := hl
            rw [Finsupp.linearCombination_apply,
              Finsupp.sum_of_support_subset l hsub (fun i a ↦ a • fourPointWitness hΛ x₀ hx₀ i)
                (fun _ _ ↦ zero_smul ℂ _)] at hlin
            exact hlin
          have hsum_eval : (∑ n ∈ s, (l n • fourPointWitness hΛ x₀ hx₀ n) p_max) = 0 := by
            rw [← lp_sum_apply, hsum_lp, lp.coeFn_zero, Pi.zero_apply]
          rw [Finset.sum_eq_single n_max] at hsum_eval
          · have hm2 : (2 : ℤ) ≤ m_max := by dsimp [m_max]; omega
            have hval_max : fourPointWitness hΛ x₀ hx₀ n_max p_max = Complex.I := by
              have h13 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ := by
                simpa [one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ m_max)
              have h23 : (-x₀ : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ := by
                simpa [neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (-1 : ℤ) ≠ m_max)
              have h34 : (m_max • x₀ : EuclideanSpace ℝ (Fin d)) ≠ -(m_max • x₀) := by
                simpa [neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : m_max ≠ -m_max)
              dsimp only [fourPointWitness, p_max, m_max]
              simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply, ite_true]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h13.symm),
                ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h23.symm),
                ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h34)]
              ring
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hval_max, mul_eq_zero,
              Complex.I_ne_zero, or_false] at hsum_eval
            refine ih (s.erase n_max) ?_ ?_
            · have hpos : 0 < s.card := hne.card_pos
              rw [Finset.card_erase_of_mem (Finset.max'_mem s hne)]
              omega
            · intro j hj
              rw [Finset.mem_erase]
              refine ⟨fun hjeq ↦ ?_, hsub hj⟩
              rw [hjeq] at hj
              exact Finsupp.mem_support_iff.mp hj hsum_eval
          · intro n hn hne_max
            have hn_lt : n < n_max := lt_of_le_of_ne (Finset.le_max' s n hn) hne_max
            let mn : ℤ := (n + 2 : ℕ)
            have hm2 : (2 : ℤ) ≤ m_max := by dsimp [m_max]; omega
            have hmn_lt : mn < m_max := by dsimp [mn, m_max]; omega
            have hmn2 : (2 : ℤ) ≤ mn := by dsimp [mn]; omega
            have h1 : (x₀ : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ := by
              simpa [one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (1 : ℤ) ≠ m_max)
            have h2 : (-x₀ : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ := by
              simpa [neg_one_zsmul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : (-1 : ℤ) ≠ m_max)
            have h3 : (mn • x₀ : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ :=
              zsmul_ne_of_ne_zero hx₀_ne hmn_lt.ne
            have h4 : (-(mn • x₀) : EuclideanSpace ℝ (Fin d)) ≠ m_max • x₀ := by
              simpa [neg_smul] using zsmul_ne_of_ne_zero hx₀_ne (by omega : -mn ≠ m_max)
            have hval0 : fourPointWitness hΛ x₀ hx₀ n p_max = 0 := by
              dsimp only [fourPointWitness, p_max]
              simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h1.symm),
                ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h2.symm),
                ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h3.symm),
                ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.mk.inj h) h4.symm)]
              ring
            simp [lp.coeFn_smul, hval0]
          · intro hnot; exact absurd (Finset.max'_mem s hne) hnot
  exact hcard l.support.card l.support le_rfl Finset.Subset.rfl

/-- Nonemptiness and infinite-dimensionality of the complex cone `c₀₀(Λ) ∩ ℓ²_𝒪(Λ)` whenever
`0 < d` and `Λ ⊆ ℝ^d` is a Euclidean lattice. -/
theorem nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear
    (hd : 0 < d) {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ) :
    (finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ).Nonempty ∧
      IsInfiniteDimCone ℂ (finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ) := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_mem_ne_zero_of_isEuclidLattice hd hΛ
  have hw_mem : ∀ n : ℕ, fourPointWitness hΛ x₀ hx₀ n ∈
      finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ := fun n ↦
    ⟨fourPointWitness_mem_finitelySupported hΛ hx₀ n,
      fourPointWitness_mem_nonCollinear hΛ hx₀ hx₀_ne n⟩
  refine ⟨⟨fourPointWitness hΛ x₀ hx₀ 0, hw_mem 0⟩, ?_, ?_⟩
  · rintro c ⟨hc_fin, hc_nc⟩ κ hκ
    refine ⟨?_, smul_mem_nonCollinearSeqSet_of_pos hc_nc hκ⟩
    rw [← algebraMap_smul ℂ κ c]
    exact smul_mem_finitelySupportedSeqSet (algebraMap ℝ ℂ κ) hc_fin
  · exact not_subset_finite_submodule_of_linearIndependent ℂ hw_mem
      (linearIndependent_fourPointWitness hΛ hx₀ hx₀_ne)

/-- Nonemptiness and infinite-dimensionality of the real cone `c₀₀(Λ) ∩ ℓ²_𝒪(Λ) ∩ ℓ²_ℋ(Λ)`
whenever `0 < d` and `Λ ⊆ ℝ^d` is a Euclidean lattice. -/
theorem nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear_hermitian
    (hd : 0 < d) {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ) :
    (finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ ∩ hermitianSeqSet Λ).Nonempty ∧
      IsInfiniteDimCone ℝ
        (finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ ∩ hermitianSeqSet Λ) := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_mem_ne_zero_of_isEuclidLattice hd hΛ
  have hw_mem : ∀ n : ℕ, fourPointWitness hΛ x₀ hx₀ n ∈
      finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ ∩ hermitianSeqSet Λ := fun n ↦
    ⟨⟨fourPointWitness_mem_finitelySupported hΛ hx₀ n,
      fourPointWitness_mem_nonCollinear hΛ hx₀ hx₀_ne n⟩,
      fourPointWitness_mem_hermitian hΛ hx₀ hx₀_ne n⟩
  refine ⟨⟨fourPointWitness hΛ x₀ hx₀ 0, hw_mem 0⟩, ?_, ?_⟩
  · rintro c ⟨⟨hc_fin, hc_nc⟩, hc_herm⟩ κ hκ
    refine ⟨⟨?_, smul_mem_nonCollinearSeqSet_of_pos hc_nc hκ⟩,
      real_smul_mem_hermitianSeqSet κ hc_herm⟩
    rw [← algebraMap_smul ℂ κ c]
    exact smul_mem_finitelySupportedSeqSet (algebraMap ℝ ℂ κ) hc_fin
  · exact not_subset_finite_submodule_of_linearIndependent ℝ hw_mem
      ((linearIndependent_fourPointWitness hΛ hx₀ hx₀_ne).restrict_scalars' ℝ)

end Cones

end Papers.arxiv_2207_05628
