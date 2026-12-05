module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2206_00986.BanachAlgebra
public import Papers.arxiv_2206_00986.Subalgebras
public import Papers.arxiv_2206_00986.VariationFactor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomials, Absolutely Continuous Functions `AC(σ)`, and Convex Joining

Theory of $\mathcal{P}_2(\sigma)$ and $AC(\sigma)$ (`arXiv:2206.00986v1`): conjugation,
restriction, and affine invariance, the alternating harmonic union counterexample, the
variation-join theorem, and counterexamples to infinite-line joining.

## Main declarations

* `polyEvalAlgHom`, `polyEvalAlgHom_apply`, `polyEvalAlgHom_range`, `mem_polySubalgebra_iff`:
  multivariate polynomial characterization $\mathcal{P}_2(\sigma) = \mathrm{range}(\mathrm{aeval})$.
* `MemPlanarAC`, `memPlanarAC_iff`, `isClosed_planarAC`, `instCompleteSpacePlanarAC`,
  `PlanarBV.continuous_of_mem_planarAC`, `planarACToContinuousMap`,
  `planarACToContinuousMap_injective`, `planarAC_ne_top_of_infinite_isCompact`:
  completeness, continuity, embedding into $C(\sigma, \mathbb{C})$, and properness of $AC(\sigma)$.
* `star_mem_polySubalgebra`, `star_mem_planarAC`, `mem_planarAC_iff_re_and_im`, `planarACRestrict`,
  `planarACAffineCongrLIE`, `planarACComplexAffineCongrLIE`:
  conjugation, real/imaginary decomposition, restriction, and affine invariance of $AC(\sigma)$.
* `harmonicOddSet`, `harmonicEvenSet`, `harmonicUnionSet`, `harmonicAltFun`,
  `not_memPlanarBV_harmonicAltFun`: alternating harmonic counterexample for non-convexly-joining
  unions.
* `JoinsConvexly.of_convex_union`, `ePlanarVar_union_ge`, `ePlanarVar_union_le`,
  `memPlanarBV_union`, `PlanarBV.variation_union_le`, `PlanarBV.norm_union_le`:
  variation-join bounds for sets joining convexly.
* `joinsConvexlyAffineLine_harmonic`, `errataDom₁`, `errataDom₂`, `errataFun`,
  `joinsConvexlyAffineLine_errataDom`, `errataFun_variation_and_norm_union_gt`:
  1D and 2D regular-domain counterexamples to infinite-line joining (`JoinsConvexlyAffineLine`).

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `p1-in-bv`, `AC(σ)`, `re-im`, `ac-restrict`, `ac-affine`: `polyEvalAlgHom`,
    `polyEvalAlgHom_range`, `isClosed_planarAC`, `PlanarBV.continuous_of_mem_planarAC`,
    `planarAC_ne_top_of_infinite_isCompact`, `mem_planarAC_iff_re_and_im`, `planarACRestrict`,
    `planarACAffineCongrLIE`, `planarACComplexAffineCongrLIE`.
  * Harmonic union example and `variation-join`: `harmonicAltFun`, `not_memPlanarBV_harmonicAltFun`,
    `JoinsConvexly.of_convex_union`, `ePlanarVar_union_ge`, `ePlanarVar_union_le`,
    `memPlanarBV_union`, `PlanarBV.variation_union_le`, `PlanarBV.norm_union_le`.

## Formalization Notes

* Section 3.1 (prose definition preceding `variation-join`): the source defines convex joining via
  $\boldsymbol{w} \in \sigma_1 \cap \sigma_2$ on the infinite line (`JoinsConvexlyAffineLine`),
  whereas the proof requires the closed segment $\overline{\boldsymbol{x}\boldsymbol{y}}$
  (`JoinsConvexly`); `harmonicAltFun` and `errataFun` refute the infinite-line formulation.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Two-variable polynomials `𝒫₂(σ)` -/

section PolynomialSubalgebra

/-- Canonical `ℂ`-algebra evaluation `ℂ[X₀, X₁] →ₐ[ℂ] PlanarBV σ` sending `X 0 ↦ coordRe σ hσ`
and `X 1 ↦ coordIm σ hσ`. -/
def polyEvalAlgHom (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] PlanarBV σ :=
  MvPolynomial.aeval ![coordRe σ hσ, coordIm σ hσ]

@[simp, grind =] theorem polyEvalAlgHom_X_zero (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    polyEvalAlgHom σ hσ (MvPolynomial.X 0) = coordRe σ hσ := by simp [polyEvalAlgHom]
@[simp, grind =] theorem polyEvalAlgHom_X_one (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    polyEvalAlgHom σ hσ (MvPolynomial.X 1) = coordIm σ hσ := by simp [polyEvalAlgHom]

@[simp, grind =]
theorem polyEvalAlgHom_apply (σ : Set ℂ) (hσ : Bornology.IsBounded σ)
    (P : MvPolynomial (Fin 2) ℂ) (z : σ) :
    (polyEvalAlgHom σ hσ P) z = MvPolynomial.eval ![((z : ℂ).re : ℂ), ((z : ℂ).im : ℂ)] P := by
  let evZ : PlanarBV σ →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f z, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hcomp : evZ.comp (polyEvalAlgHom σ hσ) =
      MvPolynomial.aeval ![((z : ℂ).re : ℂ), ((z : ℂ).im : ℂ)] := by
    ext i; fin_cases i
    · change (polyEvalAlgHom σ hσ (MvPolynomial.X 0)) z = _; rw [polyEvalAlgHom_X_zero]; simp
    · change (polyEvalAlgHom σ hσ (MvPolynomial.X 1)) z = _; rw [polyEvalAlgHom_X_one]; simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ ↦ φ P) hcomp

/-- The range of `polyEvalAlgHom σ hσ` coincides with `polySubalgebra σ hσ`. -/
theorem polyEvalAlgHom_range (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    (polyEvalAlgHom σ hσ).range = polySubalgebra σ hσ := by
  have hrange : Set.range ![coordRe σ hσ, coordIm σ hσ] = {coordRe σ hσ, coordIm σ hσ} := by
    ext f; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]; aesop
  change (MvPolynomial.aeval ![coordRe σ hσ, coordIm σ hσ]).range =
    Algebra.adjoin ℂ {coordRe σ hσ, coordIm σ hσ}
  rw [MvPolynomial.aeval_range, hrange]

/-- A function `f : PlanarBV σ` lies in `polySubalgebra σ hσ` iff it agrees pointwise on `σ` with
a complex polynomial in `z.re` and `z.im`. -/
theorem mem_polySubalgebra_iff {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : PlanarBV σ} :
    f ∈ polySubalgebra σ hσ ↔ ∃ P : MvPolynomial (Fin 2) ℂ, ∀ z : σ,
      f z = MvPolynomial.eval ![((z : ℂ).re : ℂ), ((z : ℂ).im : ℂ)] P := by
  rw [← polyEvalAlgHom_range σ hσ, AlgHom.mem_range]
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P, fun z ↦ hP ▸ polyEvalAlgHom_apply σ hσ P z⟩,
    fun ⟨P, hP⟩ ↦ ⟨P, PlanarBV.ext fun z ↦ (polyEvalAlgHom_apply σ hσ P z).trans (hP z).symm⟩⟩

theorem coordRe_mem_polySubalgebra (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    coordRe σ hσ ∈ polySubalgebra σ hσ :=
  polyEvalAlgHom_range σ hσ ▸ ⟨MvPolynomial.X 0, polyEvalAlgHom_X_zero σ hσ⟩
theorem coordIm_mem_polySubalgebra (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    coordIm σ hσ ∈ polySubalgebra σ hσ :=
  polyEvalAlgHom_range σ hσ ▸ ⟨MvPolynomial.X 1, polyEvalAlgHom_X_one σ hσ⟩
theorem coordId_mem_polySubalgebra (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    coordId σ hσ ∈ polySubalgebra σ hσ :=
  (polySubalgebra σ hσ).add_mem (coordRe_mem_polySubalgebra σ hσ)
    ((polySubalgebra σ hσ).smul_mem (coordIm_mem_polySubalgebra σ hσ) Complex.I)

end PolynomialSubalgebra

/-! ### Absolutely continuous functions `AC(σ)` -/

section PlanarACFoundation

/-- Unbundled membership predicate `f ∈ AC(σ)`: `f : σ → ℂ` belongs to `BV(σ)` and its bundled
representative lies in `planarAC σ hσ`. -/
def MemPlanarAC {σ : Set ℂ} (hσ : Bornology.IsBounded σ) (f : σ → ℂ) : Prop :=
  ∃ hf : MemPlanarBV f, (⟨f, hf⟩ : PlanarBV σ) ∈ planarAC σ hσ

@[simp, grind =]
theorem memPlanarAC_iff {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : σ → ℂ} :
    MemPlanarAC hσ f ↔ ∃ hf : MemPlanarBV f, (⟨f, hf⟩ : PlanarBV σ) ∈ planarAC σ hσ := Iff.rfl
theorem PlanarBV.memPlanarAC_iff {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : PlanarBV σ} :
    MemPlanarAC hσ (f : σ → ℂ) ↔ f ∈ planarAC σ hσ :=
  ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨f.memPlanarBV, hf⟩⟩
theorem polySubalgebra_le_planarAC (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    polySubalgebra σ hσ ≤ planarAC σ hσ := (polySubalgebra σ hσ).le_topologicalClosure

/-- `planarAC σ hσ` is closed in `PlanarBV σ`. -/
theorem isClosed_planarAC (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    IsClosed (planarAC σ hσ : Set (PlanarBV σ)) := (polySubalgebra σ hσ).isClosed_topologicalClosure
/-- `planarAC σ hσ` is complete, hence a commutative Banach `ℂ`-algebra. -/
instance instCompleteSpacePlanarAC (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    CompleteSpace (planarAC σ hσ) := (isClosed_planarAC σ hσ).completeSpace_coe

theorem memPlanarAC_const {σ : Set ℂ} (hσ : Bornology.IsBounded σ) (c : ℂ) :
    MemPlanarAC hσ (fun _ : σ ↦ c) :=
  ⟨(PlanarBV.const c).memPlanarBV, (planarAC σ hσ).algebraMap_mem c⟩
theorem memPlanarAC_coordRe {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    MemPlanarAC hσ (coordRe σ hσ) :=
  ⟨(coordRe σ hσ).memPlanarBV, polySubalgebra_le_planarAC σ hσ (coordRe_mem_polySubalgebra σ hσ)⟩
theorem memPlanarAC_coordIm {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    MemPlanarAC hσ (coordIm σ hσ) :=
  ⟨(coordIm σ hσ).memPlanarBV, polySubalgebra_le_planarAC σ hσ (coordIm_mem_polySubalgebra σ hσ)⟩
theorem memPlanarAC_coordId {σ : Set ℂ} (hσ : Bornology.IsBounded σ) :
    MemPlanarAC hσ (coordId σ hσ) :=
  ⟨(coordId σ hσ).memPlanarBV, polySubalgebra_le_planarAC σ hσ (coordId_mem_polySubalgebra σ hσ)⟩

theorem MemPlanarAC.add {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f g : σ → ℂ}
    (hf : MemPlanarAC hσ f) (hg : MemPlanarAC hσ g) : MemPlanarAC hσ (f + g) :=
  ⟨(⟨f, hf.1⟩ + ⟨g, hg.1⟩ : PlanarBV σ).memPlanarBV, (planarAC σ hσ).add_mem hf.2 hg.2⟩
theorem MemPlanarAC.neg {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : σ → ℂ}
    (hf : MemPlanarAC hσ f) : MemPlanarAC hσ (-f) :=
  ⟨(-⟨f, hf.1⟩ : PlanarBV σ).memPlanarBV, (planarAC σ hσ).neg_mem hf.2⟩
theorem MemPlanarAC.sub {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f g : σ → ℂ}
    (hf : MemPlanarAC hσ f) (hg : MemPlanarAC hσ g) : MemPlanarAC hσ (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem MemPlanarAC.mul {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f g : σ → ℂ}
    (hf : MemPlanarAC hσ f) (hg : MemPlanarAC hσ g) : MemPlanarAC hσ (f * g) :=
  ⟨(⟨f, hf.1⟩ * ⟨g, hg.1⟩ : PlanarBV σ).memPlanarBV, (planarAC σ hσ).mul_mem hf.2 hg.2⟩
theorem MemPlanarAC.smul {σ : Set ℂ} {hσ : Bornology.IsBounded σ} (α : ℂ) {f : σ → ℂ}
    (hf : MemPlanarAC hσ f) : MemPlanarAC hσ (α • f) :=
  ⟨(α • (⟨f, hf.1⟩ : PlanarBV σ)).memPlanarBV, (planarAC σ hσ).smul_mem hf.2 α⟩

private lemma continuous_of_mem_polySubalgebra {σ : Set ℂ} {hσ : Bornology.IsBounded σ}
    {p : PlanarBV σ} (hp : p ∈ polySubalgebra σ hσ) : Continuous (p : σ → ℂ) := by
  obtain ⟨P, hP⟩ := mem_polySubalgebra_iff.mp hp
  rw [show (p : σ → ℂ) = fun z : σ ↦ MvPolynomial.eval ![((z : ℂ).re : ℂ), ((z : ℂ).im : ℂ)] P
    from funext hP]
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_subtype_val)
  · exact Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_subtype_val)

/-- Every function in `planarAC σ hσ` is continuous on `σ` (since `BV(σ)` convergence implies
uniform convergence on `σ`). -/
theorem PlanarBV.continuous_of_mem_planarAC {σ : Set ℂ} {hσ : Bornology.IsBounded σ}
    {f : PlanarBV σ} (hf : f ∈ planarAC σ hσ) : Continuous (f : σ → ℂ) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp (hf : f ∈ closure _) ε hε
  refine ⟨p, continuous_of_mem_polySubalgebra hp, fun z ↦ hball ?_⟩
  rw [dist_eq_norm]
  exact (((f - p).norm_apply_le_supNorm z).trans
    (by rw [PlanarBV.norm_def]; linarith [(f - p).variation_nonneg])).trans_lt
    (dist_eq_norm f p ▸ hdist)

/-- Canonical injective `ℂ`-algebra homomorphism embedding `planarAC σ hσ` into `C(σ, ℂ)`. -/
def planarACToContinuousMap (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    planarAC σ hσ →ₐ[ℂ] C(σ, ℂ) where
  toFun f := ⟨f.1, PlanarBV.continuous_of_mem_planarAC f.2⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp, grind =] theorem planarACToContinuousMap_apply (σ : Set ℂ) (hσ : Bornology.IsBounded σ)
    (f : planarAC σ hσ) (z : σ) : planarACToContinuousMap σ hσ f z = f.1 z := rfl
/-- The embedding `planarACToContinuousMap σ hσ : AC(σ) →ₐ[ℂ] C(σ, ℂ)` is injective. -/
theorem planarACToContinuousMap_injective (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    Function.Injective (planarACToContinuousMap σ hσ) := fun _ _ hfg ↦
  Subtype.ext (PlanarBV.ext (ContinuousMap.congr_fun hfg))
/-- On any infinite compact planar set `σ`, `AC(σ)` is a proper subalgebra of `BV(σ)`. -/
theorem planarAC_ne_top_of_infinite_isCompact {σ : Set ℂ} (hσ_inf : σ.Infinite)
    (hσ_comp : IsCompact σ) : planarAC σ hσ_comp.isBounded ≠ ⊤ := fun htop ↦
  let ⟨_, hf_ncont⟩ := PlanarBV.exists_not_continuous_of_infinite_isCompact hσ_inf hσ_comp
  hf_ncont (PlanarBV.continuous_of_mem_planarAC (htop ▸ Algebra.mem_top))

end PlanarACFoundation

/-! ### Conjugation and real/imaginary part decomposition -/

section RealImaginaryAC

/-- The polynomial subalgebra `𝒫₂(σ)` is closed under pointwise complex conjugation `star`. -/
theorem star_mem_polySubalgebra {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : PlanarBV σ}
    (hf : f ∈ polySubalgebra σ hσ) : star f ∈ polySubalgebra σ hσ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [show star (coordRe σ hσ) = coordRe σ hσ by ext z; simp]
      exact coordRe_mem_polySubalgebra σ hσ
    · rw [show star (coordIm σ hσ) = coordIm σ hσ by ext z; simp]
      exact coordIm_mem_polySubalgebra σ hσ
  | algebraMap r =>
    rw [show star (algebraMap ℂ (PlanarBV σ) r) = algebraMap ℂ (PlanarBV σ) (star r) by
      ext z; rfl]
    exact (polySubalgebra σ hσ).algebraMap_mem (star r)
  | add x y _ _ hx hy => rw [star_add]; exact (polySubalgebra σ hσ).add_mem hx hy
  | mul x y _ _ hx hy => rw [star_mul, mul_comm]; exact (polySubalgebra σ hσ).mul_mem hx hy

/-- The subalgebra `AC(σ)` is closed under pointwise complex conjugation `star`. -/
theorem star_mem_planarAC {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : PlanarBV σ}
    (hf : f ∈ planarAC σ hσ) : star f ∈ planarAC σ hσ :=
  map_mem_closure continuous_star hf fun _ hp ↦ star_mem_polySubalgebra hp

private lemma reBV_eq_half_add_star {σ : Set ℂ} (f : PlanarBV σ) :
    f.reBV.toPlanarBV = (2 : ℂ)⁻¹ • (f + star f) := by
  ext z; change ((f z).re : ℂ) = (2 : ℂ)⁻¹ * (f z + starRingEnd ℂ (f z))
  rw [Complex.add_conj (f z), Complex.ofReal_mul]; push_cast; ring
private lemma imBV_eq_half_I_sub_star {σ : Set ℂ} (f : PlanarBV σ) :
    f.imBV.toPlanarBV = (2 * Complex.I)⁻¹ • (f - star f) := by
  ext z; change ((f z).im : ℂ) = (2 * Complex.I)⁻¹ * (f z - starRingEnd ℂ (f z))
  rw [Complex.sub_conj (f z), Complex.ofReal_mul]; push_cast; field_simp

/-- A function `f : PlanarBV σ` lies in `AC(σ)` iff both `Re f` and `Im f` lie in `AC(σ)`. -/
theorem mem_planarAC_iff_re_and_im {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : PlanarBV σ} :
    f ∈ planarAC σ hσ ↔
      f.reBV.toPlanarBV ∈ planarAC σ hσ ∧ f.imBV.toPlanarBV ∈ planarAC σ hσ := by
  refine ⟨fun hf ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · rw [reBV_eq_half_add_star]
    exact (planarAC σ hσ).smul_mem ((planarAC σ hσ).add_mem hf (star_mem_planarAC hf)) _
  · rw [imBV_eq_half_I_sub_star]
    exact (planarAC σ hσ).smul_mem ((planarAC σ hσ).sub_mem hf (star_mem_planarAC hf)) _
  · rw [← f.reBV_add_I_smul_imBV]
    exact (planarAC σ hσ).add_mem hre ((planarAC σ hσ).smul_mem him Complex.I)

/-- Unbundled real/imaginary part characterization of `MemPlanarAC`. -/
theorem memPlanarAC_iff_re_and_im {σ : Set ℂ} {hσ : Bornology.IsBounded σ} {f : σ → ℂ} :
    MemPlanarAC hσ f ↔
      MemPlanarAC hσ (fun z ↦ ((f z).re : ℂ)) ∧ MemPlanarAC hσ (fun z ↦ ((f z).im : ℂ)) :=
  ⟨fun ⟨hbv, hac⟩ ↦ let hp := (mem_planarAC_iff_re_and_im (hσ := hσ) (f := ⟨f, hbv⟩)).mp hac
    ⟨⟨(⟨f, hbv⟩ : PlanarBV σ).reBV.toPlanarBV.memPlanarBV, hp.1⟩,
      ⟨(⟨f, hbv⟩ : PlanarBV σ).imBV.toPlanarBV.memPlanarBV, hp.2⟩⟩,
   fun ⟨⟨hrb, hra⟩, ⟨hib, hia⟩⟩ ↦ let hbv := memPlanarBV_iff_re_and_im.mpr ⟨hrb, hib⟩
    ⟨hbv, (mem_planarAC_iff_re_and_im (hσ := hσ) (f := ⟨f, hbv⟩)).mpr ⟨hra, hia⟩⟩⟩

end RealImaginaryAC

/-! ### Restriction of `AC(σ)` to subsets -/

section PlanarACRestrict

/-- Restricting a polynomial in `𝒫₂(σ)` to `σ₁ ⊆ σ` yields a polynomial in `𝒫₂(σ₁)`. -/
theorem restrict_mem_polySubalgebra {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ)
    {f : PlanarBV σ} (hf : f ∈ polySubalgebra σ hσ) :
    PlanarBV.restrict hsub f ∈ polySubalgebra σ₁ (hσ.subset hsub) :=
  let ⟨P, hP⟩ := mem_polySubalgebra_iff.mp hf
  mem_polySubalgebra_iff.mpr
    ⟨P, fun z ↦ (PlanarBV.restrict_apply hsub f z).trans (hP ⟨z.1, hsub z.2⟩)⟩
/-- Restricting an element of `AC(σ)` to `σ₁ ⊆ σ` lies in `AC(σ₁)`. -/
theorem restrict_mem_planarAC {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ)
    {f : PlanarBV σ} (hf : f ∈ planarAC σ hσ) :
    PlanarBV.restrict hsub f ∈ planarAC σ₁ (hσ.subset hsub) := by
  refine closure_minimal ?_ (isClosed_planarAC σ₁ (hσ.subset hsub))
    (image_closure_subset_closure_image (PlanarBV.restrictCLM hsub).continuous ⟨f, hf, rfl⟩)
  rintro _ ⟨p, hp, rfl⟩
  exact polySubalgebra_le_planarAC σ₁ (hσ.subset hsub) (restrict_mem_polySubalgebra hsub hσ hp)

/-- Contractive `ℂ`-algebra restriction homomorphism `AC(σ) →ₐ[ℂ] AC(σ₁)` for `σ₁ ⊆ σ`. -/
def planarACRestrict {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ) :
    planarAC σ hσ →ₐ[ℂ] planarAC σ₁ (hσ.subset hsub) where
  toFun f := ⟨PlanarBV.restrict hsub f.1, restrict_mem_planarAC hsub hσ f.2⟩
  map_one' := by ext z; rfl
  map_mul' _ _ := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  commutes' _ := by ext z; rfl

@[simp, grind =]
theorem planarACRestrict_apply {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ)
    (f : planarAC σ hσ) (z : σ₁) : (planarACRestrict hsub hσ f).1 z = f.1 ⟨z.1, hsub z.2⟩ := rfl
/-- Restriction of `AC(σ)` is norm-nonexpansive. -/
theorem norm_planarACRestrict_le {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ)
    (f : planarAC σ hσ) : ‖planarACRestrict hsub hσ f‖ ≤ ‖f‖ := PlanarBV.norm_restrict_le hsub f.1

/-- Continuous `ℂ`-linear restriction operator `AC(σ) →L[ℂ] AC(σ₁)` for `σ₁ ⊆ σ`. -/
def planarACRestrictCLM {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ) :
    planarAC σ hσ →L[ℂ] planarAC σ₁ (hσ.subset hsub) :=
  LinearMap.mkContinuous (planarACRestrict hsub hσ).toLinearMap 1 fun f ↦ by
    rw [one_mul]; exact norm_planarACRestrict_le hsub hσ f

@[simp, grind =]
theorem planarACRestrictCLM_apply {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) (hσ : Bornology.IsBounded σ)
    (f : planarAC σ hσ) : planarACRestrictCLM hsub hσ f = planarACRestrict hsub hσ f := rfl
/-- Unbundled restriction membership for `AC(σ)`. -/
theorem MemPlanarAC.restrict {σ₁ σ : Set ℂ} (hsub : σ₁ ⊆ σ) {hσ : Bornology.IsBounded σ}
    {f : σ → ℂ} (hf : MemPlanarAC hσ f) :
    MemPlanarAC (hσ.subset hsub) (fun z : σ₁ ↦ f ⟨z.1, hsub z.2⟩) :=
  ⟨hf.1.restrict hsub, restrict_mem_planarAC hsub hσ hf.2⟩

end PlanarACRestrict

/-! ### Real- and complex-affine invariance of `AC(σ)` -/

section PlanarACAffine

/-- An invertible real-affine map `ϕ : ℂ ≃ᵃ[ℝ] ℂ` preserves boundedness of subsets of `ℂ`. -/
theorem isBounded_image_affineEquiv (ϕ : ℂ ≃ᵃ[ℝ] ℂ) {σ : Set ℂ}
    (hσ : Bornology.IsBounded σ) : Bornology.IsBounded (ϕ '' σ) :=
  let ⟨_, hK⟩ := ϕ.toAffineMap.lipschitzWith_of_finiteDimensional; hK.isBounded_image hσ

private lemma affineMap_coord_eq_linear_comb (ψ : ℂ →ᵃ[ℝ] ℂ) (w : ℂ) :
    ((ψ w).re : ℂ) = ((ψ 0).re : ℂ) + ((ψ.linear 1).re : ℂ) * (w.re : ℂ) +
      ((ψ.linear Complex.I).re : ℂ) * (w.im : ℂ) ∧
    ((ψ w).im : ℂ) = ((ψ 0).im : ℂ) + ((ψ.linear 1).im : ℂ) * (w.re : ℂ) +
      ((ψ.linear Complex.I).im : ℂ) * (w.im : ℂ) := by
  have hw_decomp : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  have hψw : ψ w = ψ 0 + ψ.linear w := by
    have h := ψ.map_vadd 0 w; rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at h; exact h
  have hlin : ψ.linear w = w.re • ψ.linear 1 + w.im • ψ.linear Complex.I := by
    conv_lhs => rw [hw_decomp]; rw [map_add, map_smul, map_smul]
  rw [hψw, hlin]; constructor <;> [simp [Complex.add_re]; simp [Complex.add_im]] <;> ring

private lemma affineCongr_mem_polySubalgebra_dir (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) {f : PlanarBV σ} (hf : f ∈ polySubalgebra σ hσ) :
    PlanarBV.affineCongr ϕ σ f ∈ polySubalgebra (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) := by
  let himg := isBounded_image_affineEquiv ϕ hσ
  let P_re : PlanarBV (ϕ '' σ) := PlanarBV.const ((ϕ.symm 0).re : ℂ) +
    ((ϕ.symm.linear 1).re : ℂ) • coordRe (ϕ '' σ) himg +
    ((ϕ.symm.linear Complex.I).re : ℂ) • coordIm (ϕ '' σ) himg
  let P_im : PlanarBV (ϕ '' σ) := PlanarBV.const ((ϕ.symm 0).im : ℂ) +
    ((ϕ.symm.linear 1).im : ℂ) • coordRe (ϕ '' σ) himg +
    ((ϕ.symm.linear Complex.I).im : ℂ) • coordIm (ϕ '' σ) himg
  have hP_re : P_re ∈ polySubalgebra (ϕ '' σ) himg :=
    (polySubalgebra _ himg).add_mem ((polySubalgebra _ himg).add_mem
      ((polySubalgebra _ himg).algebraMap_mem _)
      ((polySubalgebra _ himg).smul_mem (coordRe_mem_polySubalgebra _ himg) _))
      ((polySubalgebra _ himg).smul_mem (coordIm_mem_polySubalgebra _ himg) _)
  have hP_im : P_im ∈ polySubalgebra (ϕ '' σ) himg :=
    (polySubalgebra _ himg).add_mem ((polySubalgebra _ himg).add_mem
      ((polySubalgebra _ himg).algebraMap_mem _)
      ((polySubalgebra _ himg).smul_mem (coordRe_mem_polySubalgebra _ himg) _))
      ((polySubalgebra _ himg).smul_mem (coordIm_mem_polySubalgebra _ himg) _)
  have h_eq_re : PlanarBV.affineCongr ϕ σ (coordRe σ hσ) = P_re := by
    ext w; rw [PlanarBV.affineCongr_apply, coordRe_apply]
    simpa [P_re, add_assoc] using (affineMap_coord_eq_linear_comb ϕ.symm.toAffineMap w.1).1
  have h_eq_im : PlanarBV.affineCongr ϕ σ (coordIm σ hσ) = P_im := by
    ext w; rw [PlanarBV.affineCongr_apply, coordIm_apply]
    simpa [P_im, add_assoc] using (affineMap_coord_eq_linear_comb ϕ.symm.toAffineMap w.1).2
  induction hf using Algebra.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl <;> [exact h_eq_re ▸ hP_re; exact h_eq_im ▸ hP_im]
  | algebraMap r => exact (PlanarBV.affineCongr ϕ σ).commutes r ▸
      (polySubalgebra _ himg).algebraMap_mem r
  | add x y _ _ hx hy => exact map_add (PlanarBV.affineCongr ϕ σ) x y ▸
      (polySubalgebra _ himg).add_mem hx hy
  | mul x y _ _ hx hy => exact map_mul (PlanarBV.affineCongr ϕ σ) x y ▸
      (polySubalgebra _ himg).mul_mem hx hy

private lemma affineCongr_mem_polySubalgebra_iff (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) (f : PlanarBV σ) :
    PlanarBV.affineCongr ϕ σ f ∈
        polySubalgebra (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) ↔ f ∈ polySubalgebra σ hσ := by
  refine ⟨fun hf ↦ ?_, affineCongr_mem_polySubalgebra_dir ϕ σ hσ⟩
  have himg_eq : ϕ.symm '' (ϕ '' σ) = σ := by
    ext z; simp only [Set.mem_image, exists_exists_and_eq_and, ϕ.symm_apply_apply, exists_eq_right]
  obtain ⟨P, hP⟩ := mem_polySubalgebra_iff.mp
    (affineCongr_mem_polySubalgebra_dir ϕ.symm (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) hf)
  refine mem_polySubalgebra_iff.mpr ⟨P, fun z ↦ ?_⟩
  let z' : ϕ.symm '' (ϕ '' σ) := ⟨z.1, himg_eq.symm ▸ z.2⟩
  have hPz := hP z'; rw [PlanarBV.affineCongr_apply, PlanarBV.affineCongr_apply] at hPz
  have hz_eq : (⟨ϕ.symm (ϕ.symm.symm z'.1), by
      have : ϕ z.1 ∈ ϕ '' σ := ⟨z.1, z.2, rfl⟩; simp [z']⟩ : σ) = z :=
    Subtype.ext (ϕ.symm_apply_apply z.1)
  rwa [hz_eq] at hPz

/-- `PlanarBV.affineCongr ϕ σ` maps `polySubalgebra σ hσ` onto `polySubalgebra (ϕ '' σ) _`. -/
theorem polySubalgebra_map_affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    (polySubalgebra σ hσ).map (PlanarBV.affineCongr ϕ σ).toAlgHom =
      polySubalgebra (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) := by
  ext g; rw [Subalgebra.mem_map]
  refine ⟨fun ⟨f, hf, hfg⟩ ↦ hfg ▸ (affineCongr_mem_polySubalgebra_iff ϕ σ hσ f).mpr hf,
    fun hg ↦ ⟨(PlanarBV.affineCongr ϕ σ).symm g,
      (affineCongr_mem_polySubalgebra_iff ϕ σ hσ _).mp (by simpa using hg),
      (PlanarBV.affineCongr ϕ σ).apply_symm_apply g⟩⟩

/-- `PlanarBV.affineCongr ϕ σ` maps `planarAC σ hσ` onto `planarAC (ϕ '' σ) _`. -/
theorem planarAC_map_affineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    (planarAC σ hσ).map (PlanarBV.affineCongr ϕ σ).toAlgHom =
      planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) := by
  let e := PlanarBV.affineCongrLIE ϕ σ
  let fCA : PlanarBV σ →A[ℂ] PlanarBV (ϕ '' σ) :=
    ⟨(PlanarBV.affineCongr ϕ σ).toAlgHom, e.continuous⟩
  have htop :=
    Subalgebra.topologicalClosure_map fCA e.toHomeomorph.isClosedMap (polySubalgebra σ hσ)
  rw [show planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) =
      ((polySubalgebra σ hσ).map fCA.toAlgHom).topologicalClosure from by
    change _ = ((polySubalgebra σ hσ).map (PlanarBV.affineCongr ϕ σ).toAlgHom).topologicalClosure
    rw [polySubalgebra_map_affineCongr ϕ σ hσ]; rfl, htop]; rfl

/-- Isometric `ℂ`-algebra isomorphism `AC(σ) ≃ₐ[ℂ] AC(ϕ '' σ)` induced by an invertible real-affine
transformation `ϕ : ℂ ≃ᵃ[ℝ] ℂ`. -/
def planarACAffineCongr (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    planarAC σ hσ ≃ₐ[ℂ] planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) :=
  (Subalgebra.equivMapOfInjective (planarAC σ hσ) (PlanarBV.affineCongr ϕ σ).toAlgHom
    (PlanarBV.affineCongr ϕ σ).injective).trans
      (Subalgebra.equivOfEq _ _ (planarAC_map_affineCongr ϕ σ hσ))

@[simp, grind =] theorem planarACAffineCongr_apply (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) (f : planarAC σ hσ) (w : ϕ '' σ) :
    (planarACAffineCongr ϕ σ hσ f).1 w = PlanarBV.affineCongr ϕ σ f.1 w := rfl
@[simp, grind =]
theorem planarACAffineCongr_symm_apply (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (hσ : Bornology.IsBounded σ)
    (g : planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ)) (z : σ) :
    ((planarACAffineCongr ϕ σ hσ).symm g).1 z = g.1 ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩ := by
  have hval := congrArg (fun x : planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) ↦
    x.1 ⟨ϕ z.1, ⟨z.1, z.2, rfl⟩⟩) ((planarACAffineCongr ϕ σ hσ).apply_symm_apply g)
  rw [planarACAffineCongr_apply, PlanarBV.affineCongr_apply] at hval
  rwa [show (⟨ϕ.symm (ϕ z.1), by rw [ϕ.symm_apply_apply]; exact z.2⟩ : σ) = z from
    Subtype.ext (ϕ.symm_apply_apply z.1)] at hval

/-- Linear isometry equivalence `AC(σ) ≃ₗᵢ[ℂ] AC(ϕ '' σ)` induced by an invertible real-affine
transformation `ϕ : ℂ ≃ᵃ[ℝ] ℂ`. -/
def planarACAffineCongrLIE (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ) (hσ : Bornology.IsBounded σ) :
    planarAC σ hσ ≃ₗᵢ[ℂ] planarAC (ϕ '' σ) (isBounded_image_affineEquiv ϕ hσ) where
  __ := (planarACAffineCongr ϕ σ hσ).toLinearEquiv
  norm_map' f := PlanarBV.norm_affineCongr ϕ σ f.1

@[simp, grind =] theorem coe_planarACAffineCongrLIE (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) (f : planarAC σ hσ) :
    planarACAffineCongrLIE ϕ σ hσ f = planarACAffineCongr ϕ σ hσ f := rfl
/-- Nondegenerate complex-affine invariance `AC(σ) ≃ₐ[ℂ] AC((z ↦ α z + β) '' σ)` (`α ≠ 0`). -/
def planarACComplexAffineCongr {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) : planarAC σ hσ ≃ₐ[ℂ] planarAC ((fun z ↦ α * z + β) '' σ)
      (isBounded_image_affineEquiv (complexAffineEquiv hα β) hσ) :=
  planarACAffineCongr (complexAffineEquiv hα β) σ hσ
/-- Isometric complex-affine equivalence `AC(σ) ≃ₗᵢ[ℂ] AC((z ↦ α z + β) '' σ)` (`α ≠ 0`). -/
def planarACComplexAffineCongrLIE {α : ℂ} (hα : α ≠ 0) (β : ℂ) (σ : Set ℂ)
    (hσ : Bornology.IsBounded σ) : planarAC σ hσ ≃ₗᵢ[ℂ] planarAC ((fun z ↦ α * z + β) '' σ)
      (isBounded_image_affineEquiv (complexAffineEquiv hα β) hσ) :=
  planarACAffineCongrLIE (complexAffineEquiv hα β) σ hσ

end PlanarACAffine

/-! ### Alternating harmonic counterexample (`L938`) -/

section HarmonicExample

/-- Odd reciprocal harmonic set `σ₁ = {0} ∪ {1 / (2k + 1) | k : ℕ}` in `ℂ`. -/
def harmonicOddSet : Set ℂ :=
  {(0 : ℂ)} ∪ Set.range (fun k : ℕ ↦ ((1 / (2 * (k : ℝ) + 1) : ℝ) : ℂ))

/-- Even reciprocal harmonic set `σ₂ = {0} ∪ {1 / (2k + 2) | k : ℕ}` in `ℂ`. -/
def harmonicEvenSet : Set ℂ :=
  {(0 : ℂ)} ∪ Set.range (fun k : ℕ ↦ ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ))

/-- Union `σ = σ₁ ∪ σ₂` of the odd and even reciprocal harmonic sets. -/
def harmonicUnionSet : Set ℂ := harmonicOddSet ∪ harmonicEvenSet

theorem harmonicOddSet_def :
    harmonicOddSet = {(0 : ℂ)} ∪ Set.range (fun k : ℕ ↦ ((1 / (2 * (k : ℝ) + 1) : ℝ) : ℂ)) := rfl
theorem harmonicEvenSet_def :
    harmonicEvenSet = {(0 : ℂ)} ∪ Set.range (fun k : ℕ ↦ ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ)) :=
  rfl
theorem harmonicUnionSet_def : harmonicUnionSet = harmonicOddSet ∪ harmonicEvenSet := rfl
theorem zero_mem_harmonicOddSet : (0 : ℂ) ∈ harmonicOddSet := Or.inl rfl
theorem zero_mem_harmonicEvenSet : (0 : ℂ) ∈ harmonicEvenSet := Or.inl rfl

theorem harmonicOddSet_inter_harmonicEvenSet : harmonicOddSet ∩ harmonicEvenSet = {(0 : ℂ)} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, harmonicOddSet_def,
    harmonicEvenSet_def, Set.mem_union, Set.mem_range]
  refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
  rintro ⟨h1 | ⟨k, hk⟩, h2 | ⟨m, hm⟩⟩
  · exact h1
  · exact h1
  · exact h2
  · have hre : (1 / (2 * ((m : ℝ) + 1)) : ℝ) = 1 / (2 * (k : ℝ) + 1) := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re (hm.trans hk.symm)
    rw [one_div, one_div, inv_inj] at hre
    have hnat : 2 * (m + 1) = 2 * k + 1 := by exact_mod_cast hre
    omega

/-- `harmonicOddSet` is compact. -/
theorem isCompact_harmonicOddSet : IsCompact harmonicOddSet := by
  have htend : Tendsto (fun k : ℕ ↦ ((1 / (2 * (k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
        tendsto_const_nhds)).congr fun k ↦ (one_div _).symm)
  simpa only [harmonicOddSet_def, Set.singleton_union] using htend.isCompact_insert_range
/-- `harmonicEvenSet` is compact. -/
theorem isCompact_harmonicEvenSet : IsCompact harmonicEvenSet := by
  have htend : Tendsto (fun k : ℕ ↦ ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        zero_lt_two)).congr fun k ↦ (one_div _).symm)
  simpa only [harmonicEvenSet_def, Set.singleton_union] using htend.isCompact_insert_range
/-- `harmonicUnionSet` is compact. -/
theorem isCompact_harmonicUnionSet : IsCompact harmonicUnionSet :=
  isCompact_harmonicOddSet.union isCompact_harmonicEvenSet

/-- Alternating harmonic function on `harmonicUnionSet`: equals `-z.re` on `harmonicOddSet` and
`+z.re` on `harmonicEvenSet` (which agree at `0`). -/
def harmonicAltFun (z : harmonicUnionSet) : ℂ :=
  by classical exact if (z : ℂ) ∈ harmonicOddSet then -((z : ℂ).re : ℂ) else ((z : ℂ).re : ℂ)

theorem harmonicAltFun_apply_of_odd {z : harmonicUnionSet} (hz : (z : ℂ) ∈ harmonicOddSet) :
    harmonicAltFun z = -((z : ℂ).re : ℂ) := by classical simp [harmonicAltFun, hz]
theorem harmonicAltFun_apply_of_even {z : harmonicUnionSet} (hz : (z : ℂ) ∈ harmonicEvenSet) :
    harmonicAltFun z = ((z : ℂ).re : ℂ) := by
  classical
  by_cases hodd : (z : ℂ) ∈ harmonicOddSet
  · have h0 : (z : ℂ) = 0 := by
      have hinter : (z : ℂ) ∈ harmonicOddSet ∩ harmonicEvenSet := ⟨hodd, hz⟩
      rwa [harmonicOddSet_inter_harmonicEvenSet, Set.mem_singleton_iff] at hinter
    simp [harmonicAltFun, h0]
  · simp [harmonicAltFun, hodd]

theorem harmonicOddSet_subset_union : harmonicOddSet ⊆ harmonicUnionSet := Set.subset_union_left
theorem harmonicEvenSet_subset_union : harmonicEvenSet ⊆ harmonicUnionSet := Set.subset_union_right
/-- `harmonicAltFun` restricted to `harmonicOddSet` is a polynomial (hence in `AC(σ₁)`). -/
theorem harmonicAltFun_memPlanarAC_odd : MemPlanarAC isCompact_harmonicOddSet.isBounded
    (fun z : harmonicOddSet ↦ harmonicAltFun ⟨z.1, harmonicOddSet_subset_union z.2⟩) := by
  rw [show (fun z : harmonicOddSet ↦ harmonicAltFun ⟨z.1, harmonicOddSet_subset_union z.2⟩) =
      ⇑(-coordRe harmonicOddSet isCompact_harmonicOddSet.isBounded) from
    funext fun z ↦ harmonicAltFun_apply_of_odd z.2]
  exact (memPlanarAC_coordRe isCompact_harmonicOddSet.isBounded).neg
/-- `harmonicAltFun` restricted to `harmonicEvenSet` is a polynomial (hence in `AC(σ₂)`). -/
theorem harmonicAltFun_memPlanarAC_even : MemPlanarAC isCompact_harmonicEvenSet.isBounded
    (fun z : harmonicEvenSet ↦ harmonicAltFun ⟨z.1, harmonicEvenSet_subset_union z.2⟩) := by
  rw [show (fun z : harmonicEvenSet ↦ harmonicAltFun ⟨z.1, harmonicEvenSet_subset_union z.2⟩) =
      ⇑(coordRe harmonicEvenSet isCompact_harmonicEvenSet.isBounded) from
    funext fun z ↦ harmonicAltFun_apply_of_even z.2]
  exact memPlanarAC_coordRe isCompact_harmonicEvenSet.isBounded

private lemma vf_eq_one_of_strictMono_real {S : List ℂ} (hS : 2 ≤ S.length)
    (him : ∀ z ∈ S, z.im = 0)
    (hmono : ∀ j : Fin (S.length - 1), (S[j.val]'(by omega)).re < (S[j.val + 1]'(by omega)).re) :
    vf S = 1 := by
  have hne : S ≠ [] := fun h ↦ by rw [h] at hS; simp at hS
  obtain ⟨r, hr⟩ := exists_vertical_vfLine_eq_vf_of_im_eq_zero hne him; rw [← hr]
  have hstrict : ∀ ⦃i j : ℕ⦄ (hi : i < S.length) (hj : j < S.length), i < j →
      (S[i]'hi).re < (S[j]'hj).re := by
    intro i j hi hj hij; induction j with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hmono ⟨i, by omega⟩
      · exact (ih (by omega) hlt).trans (hmono ⟨k, by omega⟩)
  classical
  have hcard : (Finset.univ.filter fun j : Fin (S.length - 1) ↦
      IsCrossingSegment S (PlanarLine.vertical r) j.val).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    rw [Finset.mem_filter] at hj₁ hj₂; by_contra hne_j
    suffices hlt : ∀ a b : Fin (S.length - 1), a < b → IsCrossingSegment S (PlanarLine.vertical r)
        a.val → IsCrossingSegment S (PlanarLine.vertical r) b.val → False by
      rcases lt_or_gt_of_ne hne_j with h | h <;>
        [exact hlt j₁ j₂ h hj₁.2 hj₂.2; exact hlt j₂ j₁ h hj₂.2 hj₁.2]
    intro a b hab ha hb
    obtain ⟨ha_lt, ha_c⟩ := (isCrossingSegment_iff _ _ _).mp ha
    obtain ⟨hb_lt, hb_c⟩ := (isCrossingSegment_iff _ _ _).mp hb
    simp only [PlanarLine.vertical_sOppSide_iff, PlanarLine.mem_vertical] at ha_c hb_c
    have hr_le : r ≤ (S[a.val + 1]'ha_lt).re := by
      rcases ha_c with _ | ⟨_, ha0⟩ | ⟨_, ha1⟩ <;>
        [nlinarith [hmono a]; exact ha0 ▸ (hmono a).le; exact ha1.ge]
    have hr_ge : (S[b.val]'(by omega)).re ≤ r := by
      rcases hb_c with _ | _ | _
      · nlinarith [hmono b]
      · have : (a.val : ℕ) < b.val := Fin.lt_def.mp hab; omega
      · linarith [hmono b]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fin.lt_def.mp hab)) with heq | hlt
    · have hget : S[b.val]'(by omega) = S[a.val + 1]'ha_lt := getElem_congr_idx heq.symm
      rw [hget] at hr_ge; have hreq : (S[a.val + 1]'ha_lt).re = r := le_antisymm hr_ge hr_le
      rcases hb_c with hopp | _ | ⟨hnb, _⟩
      · rw [hget, hreq, sub_self, zero_mul] at hopp; exact lt_irrefl 0 hopp
      · have : (a.val : ℕ) < b.val := Fin.lt_def.mp hab; omega
      · exact hnb (hget.symm ▸ hreq)
    · exact absurd (hstrict ha_lt (by omega : b.val < S.length) hlt) (by linarith)
  have h1_le : 1 ≤ vfLine S (PlanarLine.vertical r) := hr.symm ▸ one_le_vf_of_ne_nil hne
  rw [vfLine_eq_card_filter hS] at h1_le ⊢; exact le_antisymm hcard h1_le

private lemma cvar_ofFn {σ : Set ℂ} (f : σ → ℂ) {n : ℕ} (g : Fin (n + 1) → σ) :
    cvar f (List.ofFn g) = ∑ i : Fin n, ‖f (g i.succ) - f (g i.castSucc)‖ := by
  rw [cvar_def]; have hlen : (List.ofFn g).length - 1 = n := by simp
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
  simp only [List.getElem_ofFn, Fin.succ_mk, Fin.castSucc_mk]

private def harmonicPt (m : ℕ) : harmonicUnionSet :=
  ⟨((1 / (m + 1 : ℝ) : ℝ) : ℂ), by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact harmonicOddSet_subset_union (Or.inr ⟨k, congrArg (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ))
        (by push_cast; ring)⟩)
    · exact harmonicEvenSet_subset_union (Or.inr ⟨k, congrArg (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ))
        (by push_cast; ring)⟩)⟩

private lemma harmonicPt_re (m : ℕ) :
    ((harmonicPt m : harmonicUnionSet) : ℂ).re = 1 / (m + 1 : ℝ) := rfl
private lemma harmonicPt_im (m : ℕ) : ((harmonicPt m : harmonicUnionSet) : ℂ).im = 0 := rfl

private lemma harmonicAltFun_harmonicPt (m : ℕ) :
    harmonicAltFun (harmonicPt m) = ((-1 : ℂ) ^ (m + 1)) * ((1 / (m + 1 : ℝ) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [harmonicAltFun_apply_of_odd (Or.inr ⟨k, congrArg (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ))
      (by push_cast; ring)⟩), harmonicPt_re, show (-1 : ℂ) ^ (k + k + 1) = -1 by
      rw [show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num, neg_one_mul]
  · rw [harmonicAltFun_apply_of_even (Or.inr ⟨k, congrArg (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ))
      (by push_cast; ring)⟩), harmonicPt_re, show (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num, one_mul]

/-- The extended planar variation of `harmonicAltFun` on `harmonicUnionSet` is `⊤`. -/
theorem ePlanarVar_harmonicAltFun_eq_top : ePlanarVar harmonicAltFun = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun M hM ↦ ?_
  rcases eq_or_ne M ⊤ with rfl | hMtop
  · exact absurd hM (lt_irrefl _)
  · obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
      Real.tendsto_sum_range_one_div_nat_succ_atTop (M.toReal + 1)
    let n := max N 2; let g : Fin (n + 1) → harmonicUnionSet := fun i ↦ harmonicPt (n - i.val)
    let S := List.ofFn g; have hS_ne : S ≠ [] := by simp [S]
    have hS_len : (S.map Subtype.val).length = n + 1 := by simp [S]
    have hvf : vf (S.map Subtype.val) = 1 := by
      refine vf_eq_one_of_strictMono_real (by omega) (fun z hz ↦ ?_) (fun j ↦ ?_)
      · rw [List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
        rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw; exact harmonicPt_im _
      · have hj : j.val < n := by omega
        simp only [S, List.getElem_map, List.getElem_ofFn, g]; rw [harmonicPt_re, harmonicPt_re]
        exact one_div_lt_one_div_of_lt (by positivity)
          (by exact_mod_cast Nat.add_lt_add_right (show n - (j.val + 1) < n - j.val by omega) 1)
    have hterm : ∀ i : Fin n, (1 / ((n - (i.val + 1) : ℕ) + 1 : ℝ)) ≤
        ‖harmonicAltFun (g i.succ) - harmonicAltFun (g i.castSucc)‖ := fun i ↦ by
      dsimp only [g]
      rw [Fin.val_succ, Fin.val_castSucc, harmonicAltFun_harmonicPt, harmonicAltFun_harmonicPt,
        show n - i.val = (n - (i.val + 1)) + 1 by omega]
      set m := n - (i.val + 1); set a : ℝ := 1 / ((m : ℝ) + 1)
      set b : ℝ := 1 / (((m + 1 : ℕ) : ℝ) + 1)
      have hsign : ((-1 : ℂ) ^ (m + 1)) * (a : ℂ) - ((-1 : ℂ) ^ (m + 1 + 1)) * (b : ℂ) =
          ((-1 : ℂ) ^ (m + 1)) * ((a + b : ℝ) : ℂ) := by rw [pow_succ]; push_cast; ring
      have hnorm : ‖((-1 : ℂ) ^ (m + 1)) * (a : ℂ) - ((-1 : ℂ) ^ (m + 1 + 1)) * (b : ℂ)‖ =
          a + b := by
        rw [hsign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb_pos : 0 < b := by positivity
      change a ≤ ‖(-1 : ℂ) ^ (m + 1) * (a : ℂ) - (-1 : ℂ) ^ (m + 1 + 1) * (b : ℂ)‖; linarith
    let revEquiv : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩, invFun := fun j ↦ ⟨n - 1 - j.val, by omega⟩,
        left_inv := fun i ↦ Fin.ext (by dsimp; omega),
        right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
    have hcvar : ∑ i ∈ Finset.range n, (1 / (i + 1 : ℝ) : ℝ) ≤ cvar harmonicAltFun S := by
      rw [cvar_ofFn]
      calc ∑ i ∈ Finset.range n, (1 / (i + 1 : ℝ) : ℝ)
          = ∑ k : Fin n, (1 / ((k.val : ℝ) + 1) : ℝ) := (Fin.sum_univ_eq_sum_range _ n).symm
        _ = ∑ i : Fin n, (1 / ((n - (i.val + 1) : ℕ) + 1 : ℝ)) := by
            refine Fintype.sum_equiv revEquiv _ _ fun i ↦ ?_
            have hidx : n - ((n - 1 - i.val) + 1) = i.val := by omega
            dsimp [revEquiv]; rw [hidx]
        _ ≤ ∑ i : Fin n, ‖harmonicAltFun (g i.succ) - harmonicAltFun (g i.castSucc)‖ :=
            Finset.sum_le_sum fun i _ ↦ hterm i
    have hsum_ge : M.toReal < cvar harmonicAltFun S := by linarith [hN n (le_max_left N 2)]
    have hle := ofReal_cvar_div_vf_le_ePlanarVar harmonicAltFun hS_ne
    rw [hvf, Nat.cast_one, div_one] at hle; rw [← ENNReal.ofReal_toReal hMtop]
    exact ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hsum_ge)).mpr
      hsum_ge).trans_le hle

/-- `harmonicAltFun` does not belong to `BV(harmonicUnionSet)` (`L938`). -/
theorem not_memPlanarBV_harmonicAltFun : ¬ MemPlanarBV harmonicAltFun := fun hmem ↦ by
  have hlt := (memPlanarBV_iff_lt_top.mp hmem).2
  rw [ePlanarVar_harmonicAltFun_eq_top] at hlt; exact lt_irrefl ⊤ hlt

end HarmonicExample

/-! ### Variation-join theorem -/

section VariationJoin

/-- If `σ₁, σ₂` are closed subsets of `ℂ` whose union `σ₁ ∪ σ₂` is convex, then `σ₁` and `σ₂`
join convexly (`JoinsConvexly σ₁ σ₂`). -/
theorem JoinsConvexly.of_convex_union {σ₁ σ₂ : Set ℂ} (h₁ : IsClosed σ₁) (h₂ : IsClosed σ₂)
    (hconv : Convex ℝ (σ₁ ∪ σ₂)) : JoinsConvexly σ₁ σ₂ := by
  intro x hx y hy
  have hseg : segment ℝ x y ⊆ σ₁ ∪ σ₂ := hconv.segment_subset (Or.inl hx.1) (Or.inr hy.1)
  have hpre : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  by_contra! hdisj
  have hinter : segment ℝ x y ∩ (σ₁ ∩ σ₂) = ∅ := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hw1 hw2 hw3; exact hdisj w hw1 ⟨hw2, hw3⟩
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hpre) σ₁ σ₂ h₁ h₂ hseg hinter with
    hsub1 | hsub2
  · exact hy.2 (hsub1 (right_mem_segment ℝ x y))
  · exact hx.2 (hsub2 (left_mem_segment ℝ x y))

private lemma exists_bridge_in_union {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (x y : (σ₁ ∪ σ₂ : Set ℂ)) :
    (((x : ℂ) ∈ σ₁ ∧ (y : ℂ) ∈ σ₁) ∨ ((x : ℂ) ∈ σ₂ ∧ (y : ℂ) ∈ σ₂)) ∨
      ∃ w : (σ₁ ∪ σ₂ : Set ℂ), (w : ℂ) ∈ segment ℝ (x : ℂ) (y : ℂ) ∧
        (w : ℂ) ∈ σ₁ ∧ (w : ℂ) ∈ σ₂ := by
  by_cases hx1 : (x : ℂ) ∈ σ₁ <;> by_cases hy1 : (y : ℂ) ∈ σ₁
  · exact Or.inl (Or.inl ⟨hx1, hy1⟩)
  · have hy2 : (y : ℂ) ∈ σ₂ := y.2.resolve_left hy1
    by_cases hx2 : (x : ℂ) ∈ σ₂
    · exact Or.inl (Or.inr ⟨hx2, hy2⟩)
    · obtain ⟨w, hw_seg, hw_inter⟩ := hjoin x.1 ⟨hx1, hx2⟩ y.1 ⟨hy2, hy1⟩
      exact Or.inr ⟨⟨w, Or.inl hw_inter.1⟩, hw_seg, hw_inter.1, hw_inter.2⟩
  · have hx2 : (x : ℂ) ∈ σ₂ := x.2.resolve_left hx1
    by_cases hy2 : (y : ℂ) ∈ σ₂
    · exact Or.inl (Or.inr ⟨hx2, hy2⟩)
    · obtain ⟨w, hw_seg, hw_inter⟩ := hjoin y.1 ⟨hy1, hy2⟩ x.1 ⟨hx2, hx1⟩
      rw [segment_symm] at hw_seg
      exact Or.inr ⟨⟨w, Or.inl hw_inter.1⟩, hw_seg, hw_inter.1, hw_inter.2⟩
  · exact Or.inl (Or.inr ⟨x.2.resolve_left hx1, y.2.resolve_left hy1⟩)

private lemma exists_refined_join_tail {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (L : List (σ₁ ∪ σ₂ : Set ℂ)) (x : (σ₁ ∪ σ₂ : Set ℂ)) (rest : List (σ₁ ∪ σ₂ : Set ℂ)) :
    ∃ tail' : List (σ₁ ∪ σ₂ : Set ℂ),
      (∀ f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ, cvar f (x :: rest) ≤ cvar f (x :: tail')) ∧
      vf ((L ++ x :: tail').map Subtype.val) = vf ((L ++ x :: rest).map Subtype.val) ∧
      (∀ i : Fin ((x :: tail').length - 1),
        (((x :: tail')[i.val]'(by omega) : ℂ) ∈ σ₁ ∧
          ((x :: tail')[i.val + 1]'(by omega) : ℂ) ∈ σ₁) ∨
        (((x :: tail')[i.val]'(by omega) : ℂ) ∈ σ₂ ∧
          ((x :: tail')[i.val + 1]'(by omega) : ℂ) ∈ σ₂)) := by
  induction rest generalizing L x with
  | nil => exact ⟨[], fun _ ↦ le_rfl, rfl, fun i ↦ Fin.elim0 (Fin.cast (by simp) i)⟩
  | cons y ys ih =>
    rcases exists_bridge_in_union hjoin x y with hsame | ⟨w, hw_seg, hw1, hw2⟩
    · obtain ⟨tail', hcvar_ih, hvf_ih, hpair_ih⟩ := ih (L ++ [x]) y
      refine ⟨y :: tail', fun f ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [cvar_cons_cons, cvar_cons_cons]; exact add_le_add_right (hcvar_ih f) _
      · simpa [List.append_assoc] using hvf_ih
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simpa [hi0] using hsame
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
          have hm_lt : m < (y :: tail').length - 1 := by
            have := i.isLt; simp only [List.length_cons, Nat.add_one_sub_one] at this ⊢; omega
          simpa [hm] using hpair_ih ⟨m, hm_lt⟩
    · obtain ⟨tail', hcvar_ih, hvf_ih, hpair_ih⟩ := ih (L ++ [x, w]) y
      refine ⟨w :: y :: tail', fun f ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [cvar_cons_cons, cvar_cons_cons, cvar_cons_cons]
        have htri : ‖f y - f x‖ ≤ ‖f w - f x‖ + ‖f y - f w‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (f w - f x) (f y - f w)
        linarith [hcvar_ih f]
      · have h1 : vf ((L ++ x :: w :: y :: tail').map Subtype.val) =
            vf ((L ++ x :: w :: y :: ys).map Subtype.val) := by
          simpa [List.append_assoc] using hvf_ih
        have h2 : vf ((L ++ x :: w :: y :: ys).map Subtype.val) =
            vf ((L ++ x :: y :: ys).map Subtype.val) := by
          simp only [List.map_append, List.map_cons]
          exact vf_insert_of_mem_segment (L.map Subtype.val) (ys.map Subtype.val) hw_seg
        exact h1.trans h2
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simpa [hi0] using x.2.elim (fun hx1 ↦ Or.inl ⟨hx1, hw1⟩) (fun hx2 ↦ Or.inr ⟨hx2, hw2⟩)
        · rcases Nat.eq_or_lt_of_le hipos with hi1 | hi_gt
          · simpa [← hi1] using y.2.elim (fun hy1 ↦ Or.inl ⟨hw1, hy1⟩) (fun hy2 ↦ Or.inr ⟨hw2, hy2⟩)
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val - 1 ≠ 0 by omega)
            have hm_lt : m < (y :: tail').length - 1 := by
              have := i.isLt; simp only [List.length_cons, Nat.add_one_sub_one] at this ⊢; omega
            simpa [show i.val = m + 2 by omega] using hpair_ih ⟨m, hm_lt⟩

private lemma filter_sublist_of_list {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter p).Sublist L := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.filter_cons]; split_ifs; exacts [ih.cons_cons a, ih.cons a]

private def pickJoin {σ₁ σ₂ : Set ℂ} (τ : Set ℂ) [DecidablePred (· ∈ τ)] :
    List (σ₁ ∪ σ₂ : Set ℂ) → List τ
  | [] => []
  | z :: zs => if hz : (z : ℂ) ∈ τ then ⟨z.1, hz⟩ :: pickJoin τ zs else pickJoin τ zs

private lemma pickJoin_cons_pos {σ₁ σ₂ : Set ℂ} (τ : Set ℂ) [DecidablePred (· ∈ τ)]
    {z : (σ₁ ∪ σ₂ : Set ℂ)} (hz : (z : ℂ) ∈ τ) (zs : List (σ₁ ∪ σ₂ : Set ℂ)) :
    pickJoin τ (z :: zs) = ⟨z.1, hz⟩ :: pickJoin τ zs := by simp [pickJoin, hz]
private lemma pickJoin_cons_neg {σ₁ σ₂ : Set ℂ} (τ : Set ℂ) [DecidablePred (· ∈ τ)]
    {z : (σ₁ ∪ σ₂ : Set ℂ)} (hz : (z : ℂ) ∉ τ) (zs : List (σ₁ ∪ σ₂ : Set ℂ)) :
    pickJoin τ (z :: zs) = pickJoin τ zs := by simp [pickJoin, hz]

private lemma cvar_union_split {σ₁ σ₂ : Set ℂ} (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ)
    (S : List (σ₁ ∪ σ₂ : Set ℂ))
    (hpair : ∀ i : Fin (S.length - 1),
      ((S[i.val]'(by omega) : ℂ) ∈ σ₁ ∧ (S[i.val + 1]'(by omega) : ℂ) ∈ σ₁) ∨
      ((S[i.val]'(by omega) : ℂ) ∈ σ₂ ∧ (S[i.val + 1]'(by omega) : ℂ) ∈ σ₂)) :
    ∃ (S₁ : List σ₁) (S₂ : List σ₂),
      List.Sublist (S₁.map Subtype.val) (S.map Subtype.val) ∧
      List.Sublist (S₂.map Subtype.val) (S.map Subtype.val) ∧
      cvar f S ≤ cvar (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) S₁ +
        cvar (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩) S₂ := by
  classical
  let f₁ : σ₁ → ℂ := fun z ↦ f ⟨z.1, Or.inl z.2⟩
  let f₂ : σ₂ → ℂ := fun z ↦ f ⟨z.1, Or.inr z.2⟩
  have hS_map : ∀ (τ : Set ℂ) [DecidablePred (· ∈ τ)] (T : List (σ₁ ∪ σ₂ : Set ℂ)),
      (pickJoin τ T).map Subtype.val = (T.map Subtype.val).filter (fun z : ℂ ↦ decide (z ∈ τ)) := by
    intro τ _ T; induction T with
    | nil => simp [pickJoin]
    | cons z zs ih =>
      rw [List.map_cons, List.filter_cons]; by_cases hz : (z : ℂ) ∈ τ
      · rw [pickJoin_cons_pos τ hz zs, List.map_cons, decide_eq_true hz]; simp [ih]
      · rw [pickJoin_cons_neg τ hz zs, decide_eq_false hz]; simp [ih]
  have hcvar_tail_le : ∀ {τ : Set ℂ} (g : τ → ℂ) (x : τ) (L : List τ),
      cvar g L ≤ cvar g (x :: L) := fun g x L ↦ by
    rcases L with _ | ⟨y, ys⟩; · simp
    · rw [cvar_cons_cons]; linarith [norm_nonneg (g y - g x)]
  have hcvar_split : ∀ (T : List (σ₁ ∪ σ₂ : Set ℂ)),
      (∀ i : Fin (T.length - 1),
        ((T[i.val]'(by omega) : ℂ) ∈ σ₁ ∧ (T[i.val + 1]'(by omega) : ℂ) ∈ σ₁) ∨
        ((T[i.val]'(by omega) : ℂ) ∈ σ₂ ∧ (T[i.val + 1]'(by omega) : ℂ) ∈ σ₂)) →
      cvar f T ≤ cvar f₁ (pickJoin σ₁ T) + cvar f₂ (pickJoin σ₂ T) := by
    intro T; induction T with
    | nil => intro _; simp only [cvar_nil]; exact add_nonneg (cvar_nonneg _ _) (cvar_nonneg _ _)
    | cons a rest ih =>
      intro hT; rcases rest with _ | ⟨b, tail⟩
      · simp only [cvar_singleton]; exact add_nonneg (cvar_nonneg _ _) (cvar_nonneg _ _)
      · have ih' := ih fun i ↦ by
          have hi : i.val + 1 < (a :: b :: tail).length - 1 := by
            simp only [List.length_cons, Nat.add_one_sub_one] at i ⊢; omega
          simpa using hT ⟨i.val + 1, hi⟩
        have hab := hT ⟨0, by simp⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab; rw [cvar_cons_cons]
        have hstep : ∀ (τ : Set ℂ) [DecidablePred (· ∈ τ)] (g : τ → ℂ) (ha : (a : ℂ) ∈ τ)
            (hb : (b : ℂ) ∈ τ), cvar g (pickJoin τ (a :: b :: tail)) =
              ‖g ⟨b.1, hb⟩ - g ⟨a.1, ha⟩‖ + cvar g (pickJoin τ (b :: tail)) := fun τ _ g ha hb ↦ by
          rw [pickJoin_cons_pos τ ha, pickJoin_cons_pos τ hb, cvar_cons_cons]
        have hskip : ∀ (τ : Set ℂ) [DecidablePred (· ∈ τ)] (g : τ → ℂ),
            cvar g (pickJoin τ (b :: tail)) ≤ cvar g (pickJoin τ (a :: b :: tail)) := fun τ _ g ↦ by
          by_cases ha : (a : ℂ) ∈ τ
          · rw [pickJoin_cons_pos τ ha]; exact hcvar_tail_le g _ _
          · rw [pickJoin_cons_neg τ ha]
        rcases hab with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
        · have h1 : cvar f₁ (pickJoin σ₁ (a :: b :: tail)) = ‖f b - f a‖ +
              cvar f₁ (pickJoin σ₁ (b :: tail)) := hstep σ₁ f₁ ha1 hb1
          linarith [hskip σ₂ f₂]
        · have h2 : cvar f₂ (pickJoin σ₂ (a :: b :: tail)) = ‖f b - f a‖ +
              cvar f₂ (pickJoin σ₂ (b :: tail)) := hstep σ₂ f₂ ha2 hb2
          linarith [hskip σ₁ f₁]
  exact ⟨pickJoin σ₁ S, pickJoin σ₂ S, hS_map σ₁ S ▸ filter_sublist_of_list _ _,
    hS_map σ₂ S ▸ filter_sublist_of_list _ _, hcvar_split S hpair⟩

/-- Restriction lower bound on the extended variation of a function on `σ₁ ∪ σ₂`
(, left inequality). -/
theorem ePlanarVar_union_ge {σ₁ σ₂ : Set ℂ} (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ) :
    max (ePlanarVar (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
        (ePlanarVar (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) ≤ ePlanarVar f :=
  max_le (ePlanarVar_restrict_le Set.subset_union_left f)
    (ePlanarVar_restrict_le Set.subset_union_right f)

/-- Subadditive upper bound on the extended planar variation over a convexly joining union
`σ₁ ∪ σ₂` (, right inequality). -/
theorem ePlanarVar_union_le {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ) :
    ePlanarVar f ≤
      ePlanarVar (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) +
        ePlanarVar (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩) := by
  let f₁ : σ₁ → ℂ := fun z ↦ f ⟨z.1, Or.inl z.2⟩
  let f₂ : σ₂ → ℂ := fun z ↦ f ⟨z.1, Or.inr z.2⟩
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  rcases S with _ | ⟨x, rest⟩
  · exact absurd rfl hS
  · obtain ⟨tail', hcvar_ref, hvf_ref, hpair⟩ := exists_refined_join_tail hjoin [] x rest
    set S' := x :: tail'
    have hvf_eq : vf (S'.map Subtype.val) = vf ((x :: rest).map Subtype.val) := by
      simpa using hvf_ref
    obtain ⟨S₁, S₂, hsub₁, hsub₂, hcvar_split⟩ := cvar_union_split f S' hpair
    have hbound : ∀ {τ : Set ℂ} (g : τ → ℂ) (T : List τ),
        List.Sublist (T.map Subtype.val) (S'.map Subtype.val) →
        ENNReal.ofReal (cvar g T / (vf (S'.map Subtype.val) : ℝ)) ≤ ePlanarVar g := by
      intro τ g T hsubT; rcases eq_or_ne T [] with rfl | hneT
      · simp
      · have hne_map : T.map Subtype.val ≠ [] := by
          rcases List.exists_cons_of_ne_nil hneT with ⟨a, as, rfl⟩; simp
        exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (cvar_nonneg g T)
          (by exact_mod_cast vf_pos_of_ne_nil hne_map)
          (by exact_mod_cast vf_mono_sublist hsubT))).trans
          (ofReal_cvar_div_vf_le_ePlanarVar g hneT)
    have hvf_nn : 0 ≤ (vf (S'.map Subtype.val) : ℝ) := Nat.cast_nonneg _
    calc ENNReal.ofReal (cvar f (x :: rest) / (vf ((x :: rest).map Subtype.val) : ℝ))
        ≤ ENNReal.ofReal (cvar f₁ S₁ / (vf (S'.map Subtype.val) : ℝ) +
            cvar f₂ S₂ / (vf (S'.map Subtype.val) : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by
            rw [← hvf_eq, ← add_div]
            exact div_le_div_of_nonneg_right ((hcvar_ref f).trans hcvar_split) hvf_nn)
      _ = ENNReal.ofReal (cvar f₁ S₁ / (vf (S'.map Subtype.val) : ℝ)) +
            ENNReal.ofReal (cvar f₂ S₂ / (vf (S'.map Subtype.val) : ℝ)) :=
          ENNReal.ofReal_add (div_nonneg (cvar_nonneg _ _) hvf_nn)
            (div_nonneg (cvar_nonneg _ _) hvf_nn)
      _ ≤ ePlanarVar f₁ + ePlanarVar f₂ := add_le_add (hbound f₁ S₁ hsub₁) (hbound f₂ S₂ hsub₂)

/-- Restriction lower bound on the extended BV norm of a function on `σ₁ ∪ σ₂`. -/
theorem eBVNorm_union_ge {σ₁ σ₂ : Set ℂ} (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ) :
    max (eBVNorm (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
        (eBVNorm (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) ≤ eBVNorm f :=
  max_le (eBVNorm_restrict_le Set.subset_union_left f)
    (eBVNorm_restrict_le Set.subset_union_right f)

/-- Extended supremum norm on `σ₁ ∪ σ₂` is `max` of the extended supremum norms on `σ₁` and `σ₂`. -/
theorem eSupNorm_union_eq {σ₁ σ₂ : Set ℂ} (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ) :
    eSupNorm f = max (eSupNorm (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
      (eSupNorm (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) := by
  refine le_antisymm (eSupNorm_le_iff.mpr fun z ↦ z.2.elim
    (fun h ↦ (coe_nnnorm_le_eSupNorm (fun w : σ₁ ↦ f ⟨w.1, Or.inl w.2⟩) ⟨z.1, h⟩).trans
      (le_max_left _ _))
    (fun h ↦ (coe_nnnorm_le_eSupNorm (fun w : σ₂ ↦ f ⟨w.1, Or.inr w.2⟩) ⟨z.1, h⟩).trans
      (le_max_right _ _)))
    (max_le (eSupNorm_restrict_le Set.subset_union_left f)
      (eSupNorm_restrict_le Set.subset_union_right f))

/-- Subadditive upper bound on the extended BV norm over a convexly joining union `σ₁ ∪ σ₂`. -/
theorem eBVNorm_union_le {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ) :
    eBVNorm f ≤
      eBVNorm (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) +
        eBVNorm (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩) := by
  rw [eBVNorm_def, eBVNorm_def, eBVNorm_def, eSupNorm_union_eq]
  calc max (eSupNorm (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
        (eSupNorm (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) + ePlanarVar f
      ≤ (eSupNorm (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) +
          eSupNorm (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) +
          (ePlanarVar (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) +
            ePlanarVar (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) :=
        add_le_add (max_le le_self_add le_add_self) (ePlanarVar_union_le hjoin f)
    _ = _ := add_add_add_comm _ _ _ _

/-- If `σ₁` and `σ₂` join convexly and `f : σ₁ ∪ σ₂ → ℂ` restricts to `BV(σ₁)` and `BV(σ₂)`,
then `f ∈ BV(σ₁ ∪ σ₂)`. -/
theorem memPlanarBV_union {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    {f : (σ₁ ∪ σ₂ : Set ℂ) → ℂ}
    (hf₁ : MemPlanarBV (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
    (hf₂ : MemPlanarBV (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) : MemPlanarBV f :=
  (eBVNorm_union_le hjoin f).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁, hf₂⟩)

/-- Real-valued variation lower bound for `f : PlanarBV (σ₁ ∪ σ₂)`. -/
theorem PlanarBV.variation_union_ge {σ₁ σ₂ : Set ℂ} (f : PlanarBV (σ₁ ∪ σ₂ : Set ℂ)) :
    max (PlanarBV.restrict Set.subset_union_left f).variation
        (PlanarBV.restrict Set.subset_union_right f).variation ≤ f.variation :=
  max_le (PlanarBV.variation_restrict_le _ f) (PlanarBV.variation_restrict_le _ f)
/-- Real-valued variation upper bound for `f : PlanarBV (σ₁ ∪ σ₂)` when `σ₁, σ₂` join convexly. -/
theorem PlanarBV.variation_union_le {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (f : PlanarBV (σ₁ ∪ σ₂ : Set ℂ)) :
    f.variation ≤
      (PlanarBV.restrict Set.subset_union_left f).variation +
        (PlanarBV.restrict Set.subset_union_right f).variation := by
  let f₁ := PlanarBV.restrict Set.subset_union_left f
  let f₂ := PlanarBV.restrict Set.subset_union_right f
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg f₁.variation_nonneg f₂.variation_nonneg),
    ENNReal.ofReal_add f₁.variation_nonneg f₂.variation_nonneg,
    f.ofReal_variation, f₁.ofReal_variation, f₂.ofReal_variation]
  exact ePlanarVar_union_le hjoin f
/-- Real-valued BV norm lower bound for `f : PlanarBV (σ₁ ∪ σ₂)`. -/
theorem PlanarBV.norm_union_ge {σ₁ σ₂ : Set ℂ} (f : PlanarBV (σ₁ ∪ σ₂ : Set ℂ)) :
    max ‖PlanarBV.restrict Set.subset_union_left f‖
        ‖PlanarBV.restrict Set.subset_union_right f‖ ≤ ‖f‖ :=
  max_le (PlanarBV.norm_restrict_le _ f) (PlanarBV.norm_restrict_le _ f)
/-- Real-valued BV norm upper bound for `f : PlanarBV (σ₁ ∪ σ₂)` when `σ₁, σ₂` join convexly. -/
theorem PlanarBV.norm_union_le {σ₁ σ₂ : Set ℂ} (hjoin : JoinsConvexly σ₁ σ₂)
    (f : PlanarBV (σ₁ ∪ σ₂ : Set ℂ)) :
    ‖f‖ ≤
      ‖PlanarBV.restrict Set.subset_union_left f‖ +
        ‖PlanarBV.restrict Set.subset_union_right f‖ := by
  let f₁ := PlanarBV.restrict Set.subset_union_left f
  let f₂ := PlanarBV.restrict Set.subset_union_right f
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg f₁) (norm_nonneg f₂)),
    ENNReal.ofReal_add (norm_nonneg f₁) (norm_nonneg f₂),
    f.ofReal_norm, f₁.ofReal_norm, f₂.ofReal_norm]
  exact eBVNorm_union_le hjoin f

end VariationJoin

/-! ### Source discrepancy counterexamples for `JoinsConvexlyAffineLine` -/

section AffineLineErrata

/-- The alternating harmonic sets `harmonicOddSet` and `harmonicEvenSet` satisfy the literal
infinite-line predicate `JoinsConvexlyAffineLine` (via `0` on the real line), have empty
interiors, and admit `harmonicAltFun` with `AC` restrictions yet infinite union variation. -/
theorem joinsConvexlyAffineLine_harmonic : JoinsConvexlyAffineLine harmonicOddSet harmonicEvenSet ∧
    interior harmonicOddSet = ∅ ∧ interior harmonicEvenSet = ∅ ∧
    MemPlanarBV (fun z : harmonicOddSet ↦ harmonicAltFun ⟨z.1, harmonicOddSet_subset_union z.2⟩) ∧
    MemPlanarBV
      (fun z : harmonicEvenSet ↦ harmonicAltFun ⟨z.1, harmonicEvenSet_subset_union z.2⟩) ∧
    ¬ MemPlanarBV harmonicAltFun := by
  have hjoin : JoinsConvexlyAffineLine harmonicOddSet harmonicEvenSet := by
    intro x hx y hy; have hxy : x ≠ y := fun heq ↦ hx.2 (heq ▸ hy.1)
    have him : ∀ z : ℂ, z ∈ harmonicUnionSet → z.im = 0 := by
      rintro z (⟨rfl | ⟨k, rfl⟩⟩ | ⟨rfl | ⟨k, rfl⟩⟩) <;> simp
    have hx_im := him x (harmonicOddSet_subset_union hx.1)
    have hy_im := him y (harmonicEvenSet_subset_union hy.1)
    have hdx_ne : x.re - y.re ≠ 0 := fun h0 ↦ hxy (Complex.ext (by linarith) (by linarith))
    let t : ℝ := -y.re / (x.re - y.re)
    have hw_eq : AffineMap.lineMap y x t = 0 := by
      rw [AffineMap.lineMap_apply_module]; apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re]
        dsimp [t]; field_simp; ring
      · simp [hx_im, hy_im]
    refine ⟨0, ?_, zero_mem_harmonicOddSet, zero_mem_harmonicEvenSet⟩
    rw [← hw_eq, Set.pair_comm]
    exact AffineMap.lineMap_mem t (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))
  have hint_empty : ∀ (τ : Set ℂ), (∀ z ∈ τ, z.im = 0) → interior τ = ∅ := fun τ hτ ↦ by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    have hw : z + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ τ := interior_subset (hr_sub (by
      simp [Metric.mem_ball, dist_eq_norm, Complex.norm_real, abs_of_pos hr_pos]; linarith))
    have h1 := hτ _ hw; have h2 := hτ z (interior_subset hz); simp [h2] at h1; linarith
  exact ⟨hjoin, hint_empty _ (by rintro z (rfl | ⟨k, rfl⟩) <;> simp),
    hint_empty _ (by rintro z (rfl | ⟨k, rfl⟩) <;> simp),
    harmonicAltFun_memPlanarAC_odd.1, harmonicAltFun_memPlanarAC_even.1,
    not_memPlanarBV_harmonicAltFun⟩

/-- Seven collinear real-axis centers `-3/4, -1/2, -1/4, 0, 1/4, 1/2, 3/4` inside the unit disk. -/
def errataCenters (k : Fin 7) : ℂ := ((((k.val : ℝ) - 3) / 4 : ℝ) : ℂ)

/-- First 2D regular domain: the outer annulus `{1 ≤ ‖z‖ ≤ 2}` together with seven small closed
disks of radius `1/40` centered at `errataCenters k`. -/
def errataDom₁ : Set ℂ :=
  {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ∪ ⋃ k : Fin 7, Metric.closedBall (errataCenters k) (1 / 40)

/-- Second 2D regular domain: the closed unit disk `{‖z‖ ≤ 1}` punctured by the seven open disks
of radius `1/20` centered at `errataCenters k`. -/
def errataDom₂ : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ ∀ k : Fin 7, 1 / 20 ≤ ‖z - errataCenters k‖}

theorem errataCenters_norm_le (k : Fin 7) : ‖errataCenters k‖ ≤ 3 / 4 := by
  have hk : (k.val : ℝ) ≤ 6 := by exact_mod_cast (by omega : k.val ≤ 6)
  rw [errataCenters, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4), div_le_div_iff_of_pos_right (by positivity)]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) k.val], by linarith⟩
theorem errataDom₁_nonempty : errataDom₁.Nonempty := ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩
theorem errataDom₂_nonempty : errataDom₂.Nonempty := ⟨1, by norm_num, fun k ↦ by
  have h1 := norm_sub_norm_le (1 : ℂ) (errataCenters k); norm_num at h1
  linarith [errataCenters_norm_le k]⟩
theorem isCompact_errataDom₁ : IsCompact errataDom₁ :=
  ((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hz ↦ by simpa [Metric.mem_closedBall] using hz.2).union
    (isCompact_iUnion fun _ ↦ isCompact_closedBall _ _)
theorem isCompact_errataDom₂ : IsCompact errataDom₂ := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz ↦ by
    simp [Metric.mem_closedBall, hz.1]
  rw [show errataDom₂ =
      {z : ℂ | ‖z‖ ≤ 1} ∩ ⋂ k : Fin 7, {z : ℂ | 1 / 20 ≤ ‖z - errataCenters k‖} by
    ext z; simp [errataDom₂]]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
theorem errataDom₁_inter_errataDom₂ : errataDom₁ ∩ errataDom₂ = unitCircle := by
  ext z; simp only [Set.mem_inter_iff, errataDom₁, errataDom₂, Set.mem_union, Set.mem_iUnion,
    Set.mem_ofPred_eq, mem_unitCircle]
  refine ⟨?_, fun hz1 ↦ ⟨Or.inl ⟨hz1.ge, by linarith⟩, hz1.le, fun k ↦ by
    have htri := norm_add_le (errataCenters k) (z - errataCenters k); rw [add_sub_cancel] at htri
    linarith [errataCenters_norm_le k]⟩⟩
  rintro ⟨⟨h1, _⟩ | ⟨k, hk⟩, ⟨hz1, hz_far⟩⟩
  · exact le_antisymm hz1 h1
  · have := hz_far k; have : ‖z - errataCenters k‖ ≤ 1 / 40 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hk
    linarith

theorem errataDom_disjoint_interiors :
    (interior errataDom₁).Nonempty ∧ (interior errataDom₂).Nonempty ∧
      interior errataDom₁ ∩ errataDom₂ = ∅ ∧ errataDom₁ ∩ interior errataDom₂ = ∅ := by
  refine ⟨⟨3 / 2, mem_interior.mpr ⟨Metric.ball (3 / 2) (1 / 4), fun w hw ↦ ?_,
      Metric.isOpen_ball, by simp⟩⟩,
    ⟨(1 / 8 : ℂ), mem_interior.mpr ⟨Metric.ball (1 / 8 : ℂ) (1 / 40), fun w hw ↦ ?_,
      Metric.isOpen_ball, by simp⟩⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hw
    have hlo := norm_sub_norm_le (3 / 2 : ℂ) w
    have hhi := norm_add_le (3 / 2 : ℂ) (w - 3 / 2); rw [add_sub_cancel] at hhi
    norm_num [norm_sub_rev (3 / 2 : ℂ) w] at hlo hhi; exact Or.inl ⟨by linarith, by linarith⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hw
    have h := norm_add_le (1 / 8 : ℂ) (w - 1 / 8); rw [add_sub_cancel] at h; norm_num at h
    refine ⟨by linarith, fun k ↦ ?_⟩
    have h18c : 1 / 8 ≤ ‖(1 / 8 : ℂ) - errataCenters k‖ := by
      rw [show (1 / 8 : ℂ) - errataCenters k = (((1 / 8 - ((k.val : ℝ) - 3) / 4 : ℝ) : ℂ)) by
        simp only [errataCenters]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      fin_cases k <;> norm_num
    have htri := norm_add_le ((1 / 8 : ℂ) - w) (w - errataCenters k)
    rw [show (1 / 8 : ℂ) - w + (w - errataCenters k) = (1 / 8 : ℂ) - errataCenters k by ring,
      norm_sub_rev (1 / 8 : ℂ) w] at htri; linarith
  · ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨hz1, hz2⟩
    have hz_unit : z ∈ unitCircle := errataDom₁_inter_errataDom₂ ▸ ⟨interior_subset hz1, hz2⟩
    rw [mem_unitCircle] at hz_unit
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1
    set t := min (r / 2) (1 / 8); have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by positivity)
    have ht_le : t ≤ 1 / 8 := min_le_right _ _
    have hw_dom1 := interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, hz_unit, mul_one, abs_of_pos ht_pos]
      linarith [min_le_left (r / 2) (1 / 8)] : z - (t : ℂ) * z ∈ Metric.ball z r))
    have hw_norm : ‖z - (t : ℂ) * z‖ = 1 - t := by
      rw [show z - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hz_unit, mul_one]
    rcases (hw_dom1 : (z - (t : ℂ) * z ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) ∨
        (z - (t : ℂ) * z ∈ ⋃ k : Fin 7, Metric.closedBall (errataCenters k) (1 / 40))) with
      ⟨hlo, _⟩ | hU
    · linarith
    · rw [Set.mem_iUnion] at hU; obtain ⟨k, hk⟩ := hU
      have ha := norm_add_le (z - (z - (t : ℂ) * z)) ((z - (t : ℂ) * z) - errataCenters k)
      have hb := norm_add_le (z - errataCenters k) (errataCenters k)
      rw [show z - (z - (t : ℂ) * z) + ((z - (t : ℂ) * z) - errataCenters k) =
        z - errataCenters k by ring, sub_sub_cancel, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht_pos, hz_unit, mul_one] at ha; rw [sub_add_cancel] at hb
      have : ‖(z - (t : ℂ) * z) - errataCenters k‖ ≤ 1 / 40 := by simpa [dist_eq_norm] using hk
      linarith [errataCenters_norm_le k]
  · ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨hz1, hz2⟩
    have hz_unit : z ∈ unitCircle := errataDom₁_inter_errataDom₂ ▸ ⟨hz1, interior_subset hz2⟩
    rw [mem_unitCircle] at hz_unit
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z hz2
    have hw_dom2 := interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hz_unit, mul_one, abs_of_pos (half_pos hr_pos)]; linarith :
      z + ((r / 2 : ℝ) : ℂ) * z ∈ Metric.ball z r))
    have hle1 := hw_dom2.1
    rw [show z + ((r / 2 : ℝ) : ℂ) * z = ((1 + r / 2 : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hz_unit, mul_one] at hle1
    linarith

/-- `errataDom₁` and `errataDom₂` satisfy `JoinsConvexlyAffineLine` (via the unit circle on the
ray from any interior point of `errataDom₂`). -/
theorem joinsConvexlyAffineLine_errataDom : JoinsConvexlyAffineLine errataDom₁ errataDom₂ := by
  intro x hx y hy; have hxy : x ≠ y := fun heq ↦ hx.2 (heq ▸ hy.1)
  have hy_lt : ‖y‖ < 1 := lt_of_le_of_ne hy.1.1 fun heq ↦ hy.2 (Or.inl ⟨heq.ge, by linarith⟩)
  let g : ℝ → ℝ := fun t ↦ ‖AffineMap.lineMap y x t‖
  have hg_cont : Continuous g := (((continuous_id.smul continuous_const).add continuous_const).congr
    fun t ↦ (AffineMap.lineMap_apply_module' y x t).symm).norm
  have hdx_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let T : ℝ := (1 + ‖y‖) / ‖x - y‖; have hT_nonneg : 0 ≤ T := by positivity
  have hgT : 1 ≤ g T := by
    have htri := norm_sub_norm_le (T • (x - y)) (-y)
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT_nonneg] at htri
    have hTnorm : T * ‖x - y‖ = 1 + ‖y‖ := by dsimp [T]; rw [div_mul_cancel₀ _ hdx_pos.ne']
    simpa [g, AffineMap.lineMap_apply_module'] using show 1 ≤ ‖T • (x - y) + y‖ by linarith
  obtain ⟨t₀, _, ht₀_eq⟩ := intermediate_value_Icc hT_nonneg hg_cont.continuousOn
    ⟨(by simpa [g] using hy_lt : g 0 < 1).le, hgT⟩
  refine ⟨AffineMap.lineMap y x t₀, ?_,
    errataDom₁_inter_errataDom₂.symm ▸ mem_unitCircle.mpr ht₀_eq⟩
  rw [Set.pair_comm]
  exact AffineMap.lineMap_mem t₀ (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))

/-- Counterexample function on `errataDom₁ ∪ errataDom₂`: equals `1 - z.re^2 - z.im^2` on
`errataDom₂` and `0` on `errataDom₁` (which agree on `unitCircle`). -/
def errataFun (z : (errataDom₁ ∪ errataDom₂ : Set ℂ)) : ℂ := by
  classical exact if ‖(z : ℂ)‖ ≤ 1 ∧ ∀ k : Fin 7, 1 / 20 ≤ ‖(z : ℂ) - errataCenters k‖ then
    ((1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 : ℝ) : ℂ) else 0

theorem errataFun_apply_dom₁ {z : (errataDom₁ ∪ errataDom₂ : Set ℂ)} (hz : (z : ℂ) ∈ errataDom₁) :
    errataFun z = 0 := by
  classical
  by_cases h2 : ‖(z : ℂ)‖ ≤ 1 ∧ ∀ k : Fin 7, 1 / 20 ≤ ‖(z : ℂ) - errataCenters k‖
  · have hinter : (z : ℂ) ∈ errataDom₁ ∩ errataDom₂ := ⟨hz, h2⟩
    rw [errataDom₁_inter_errataDom₂, mem_unitCircle] at hinter
    have hns := Complex.normSq_eq_norm_sq (z : ℂ); rw [hinter, one_pow, Complex.normSq_apply] at hns
    change (if _ then ((1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 : ℝ) : ℂ) else 0) = 0
    rw [show 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 by linarith]; simp
  · change (if ‖(z : ℂ)‖ ≤ 1 ∧ ∀ k : Fin 7, 1 / 20 ≤ ‖(z : ℂ) - errataCenters k‖ then
      _ else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ absurd h h2
theorem errataFun_apply_dom₂ {z : (errataDom₁ ∪ errataDom₂ : Set ℂ)} (hz : (z : ℂ) ∈ errataDom₂) :
    errataFun z = ((1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 : ℝ) : ℂ) := by
  classical
  change (if ‖(z : ℂ)‖ ≤ 1 ∧ ∀ k : Fin 7, 1 / 20 ≤ ‖(z : ℂ) - errataCenters k‖ then
    ((1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 : ℝ) : ℂ) else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd (hz : ‖(z : ℂ)‖ ≤ 1 ∧ _) h

private lemma norm_errataPoly_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖((1 - u.re ^ 2 - u.im ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
  have hns := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply] at hns
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  nlinarith [sq_nonneg u.re, sq_nonneg u.im]

/-- `errataFun` belongs to `BV(errataDom₁ ∪ errataDom₂)`. -/
theorem memPlanarBV_errataFun : MemPlanarBV errataFun := by
  have hsub : errataDom₁ ∪ errataDom₂ ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rintro z ((⟨_, h2⟩ | hU) | ⟨hz1, _⟩)
    · simpa [Metric.mem_closedBall] using h2
    · rw [Set.mem_iUnion] at hU; obtain ⟨k, hk⟩ := hU
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := norm_add_le (errataCenters k) (z - errataCenters k); rw [add_sub_cancel] at h1
      have h2 : ‖z - errataCenters k‖ ≤ 1 / 40 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hk
      linarith [errataCenters_norm_le k]
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hlip : MemPlanarLip errataFun := by
    refine ⟨(eSupNorm_le_iff.mpr fun z ↦ by
      rcases z.2 with h | h
      · simp [errataFun_apply_dom₁ h]
      · rw [errataFun_apply_dom₂ h]; exact_mod_cast norm_errataPoly_le_one h.1).trans_lt
      ENNReal.one_lt_top, (ePlanarLipConst_le_iff.mpr fun z w ↦ ?_).trans_lt
      (by norm_num : (40 : ℝ≥0∞) < ⊤)⟩
    change edist (errataFun z) (errataFun w) ≤ (40 : ℝ≥0∞) * edist (z : ℂ) (w : ℂ)
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (40 : ℝ≥0∞) = ENNReal.ofReal 40 from by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpoly_lip : ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ‖((1 - u.re ^ 2 - u.im ^ 2 : ℝ) : ℂ) - ((1 - v.re ^ 2 - v.im ^ 2 : ℝ) : ℂ)‖ ≤
          4 * ‖u - v‖ := fun u v hu hv ↦ by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdre : |u.re - v.re| ≤ ‖u - v‖ := by simpa using Complex.abs_re_le_norm (u - v)
      have hdim : |u.im - v.im| ≤ ‖u - v‖ := by simpa using Complex.abs_im_le_norm (u - v)
      have hure := (Complex.abs_re_le_norm u).trans hu
      have huim := (Complex.abs_im_le_norm u).trans hu
      have hvre := (Complex.abs_re_le_norm v).trans hv
      have hvim := (Complex.abs_im_le_norm v).trans hv
      rw [show (1 - u.re ^ 2 - u.im ^ 2) - (1 - v.re ^ 2 - v.im ^ 2) =
        -(u.re + v.re) * (u.re - v.re) - (u.im + v.im) * (u.im - v.im) by ring]
      have h1 : |u.re + v.re| * |u.re - v.re| ≤ 2 * ‖u - v‖ :=
        mul_le_mul ((abs_add_le _ _).trans (by linarith)) hdre (abs_nonneg _) (by positivity)
      have h2 : |u.im + v.im| * |u.im - v.im| ≤ 2 * ‖u - v‖ :=
        mul_le_mul ((abs_add_le _ _).trans (by linarith)) hdim (abs_nonneg _) (by positivity)
      have habs := abs_sub (-(u.re + v.re) * (u.re - v.re)) ((u.im + v.im) * (u.im - v.im))
      rw [abs_mul, abs_neg, abs_mul] at habs; linarith
    have hcross_lip : ∀ a b : ℂ, a ∈ errataDom₁ → b ∈ errataDom₂ →
        ‖((1 - b.re ^ 2 - b.im ^ 2 : ℝ) : ℂ)‖ ≤ 40 * ‖a - b‖ := fun a b ha hb ↦ by
      rcases (ha : (a ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) ∨
          (a ∈ ⋃ k : Fin 7, Metric.closedBall (errataCenters k) (1 / 40))) with ⟨ha_ge, _⟩ | hU
      · have hns : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        have h1 : ‖((1 - b.re ^ 2 - b.im ^ 2 : ℝ) : ℂ)‖ ≤ 4 * (1 - ‖b‖) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hb.1, norm_nonneg b]),
            show 1 - b.re ^ 2 - b.im ^ 2 = (1 + ‖b‖) * (1 - ‖b‖) by linarith]
          nlinarith [hb.1, norm_nonneg b]
        linarith [norm_sub_norm_le a b, norm_nonneg (a - b)]
      · rw [Set.mem_iUnion] at hU; obtain ⟨k, hk⟩ := hU
        have hnear : ‖a - errataCenters k‖ ≤ 1 / 40 := by simpa [dist_eq_norm] using hk
        have h := norm_add_le (b - a) (a - errataCenters k)
        rw [show (b - a) + (a - errataCenters k) = b - errataCenters k by ring,
          norm_sub_rev b a] at h
        linarith [hb.2 k, norm_errataPoly_le_one hb.1]
    rcases z.2 with hz1 | hz2 <;> rcases w.2 with hw1 | hw2
    · rw [errataFun_apply_dom₁ hz1, errataFun_apply_dom₁ hw1, sub_zero, norm_zero]; positivity
    · rw [errataFun_apply_dom₁ hz1, errataFun_apply_dom₂ hw2, zero_sub, norm_neg]
      exact hcross_lip z.1 w.1 hz1 hw2
    · rw [errataFun_apply_dom₂ hz2, errataFun_apply_dom₁ hw1, sub_zero, norm_sub_rev z.1 w.1]
      exact hcross_lip w.1 z.1 hw1 hz2
    · rw [errataFun_apply_dom₂ hz2, errataFun_apply_dom₂ hw2]
      exact (hpoly_lip z.1 w.1 hz2.1 hw2.1).trans (by linarith [norm_nonneg (z.1 - w.1)])
  exact (PlanarLip.toPlanarBV
    (Metric.isBounded_closedBall.subset hsub) ⟨errataFun, hlip⟩).memPlanarBV

private lemma ePlanarVar_proj_le_two_of_subset_closedBall_one {σ : Set ℂ}
    (hsub : σ ⊆ Metric.closedBall (0 : ℂ) 1) (proj : ℂ → ℝ) (hproj_norm : ∀ z : ℂ, |proj z| ≤ ‖z‖)
    (hline : ∀ r : ℝ, ∃ ℓ : PlanarLine,
      ∀ w w' : ℂ, ℓ.SOppSide w w' ↔ (proj w - r) * (proj w' - r) < 0) :
    ePlanarVar (fun z : σ ↦ (proj z.1 : ℂ)) ≤ 2 := by
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  rcases S with _ | ⟨x₀, _ | ⟨x₁, tail⟩⟩
  · exact absurd rfl hS
  · simp
  · set S' := x₀ :: x₁ :: tail; let m : ℕ := S'.length - 1
    let x : Fin (m + 1) → ℝ := fun i ↦ proj (S'[i.val]'(by simp [S', m] at i ⊢; omega) : ℂ)
    have hx_bdd : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      have hz := hsub (S'[i.val]'(by simp [S', m] at i ⊢; omega)).2
      rw [Metric.mem_closedBall, dist_zero_right] at hz; exact abs_le.mp ((hproj_norm _).trans hz)
    let Ij : Fin m → Set ℝ := fun j ↦
      Set.Ioo (min (x j.castSucc) (x j.succ)) (max (x j.castSucc) (x j.succ))
    have hI_sub : ∀ j : Fin m, Ij j ⊆ Set.Ioo (-1 : ℝ) 1 := fun j r hr ↦
      ⟨lt_of_le_of_lt (le_min (hx_bdd j.castSucc).1 (hx_bdd j.succ).1) hr.1,
        lt_of_lt_of_le hr.2 (max_le (hx_bdd j.castSucc).2 (hx_bdd j.succ).2)⟩
    have hint_j : ∀ j : Fin m, MeasureTheory.IntegrableOn
        (fun r ↦ (Ij j).indicator (fun _ ↦ (1 : ℝ)) r) (Set.Ioo (-1 : ℝ) 1) MeasureTheory.volume :=
      fun j ↦ (MeasureTheory.integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet).mpr
        (MeasureTheory.integrableOn_const ((MeasureTheory.measure_mono
          Set.inter_subset_left).trans_lt (by simp [Real.volume_Ioo])).ne)
    have hpoint : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
        (∑ j : Fin m, (Ij j).indicator (fun _ ↦ (1 : ℝ)) r) ≤
          (vf (S'.map Subtype.val) : ℝ) := fun r _ ↦ by
      obtain ⟨ℓ, hℓ⟩ := hline r; classical
      have hinj : (Finset.univ.filter fun j : Fin m ↦ r ∈ Ij j).card ≤
          (Finset.univ.filter fun j : Fin ((S'.map Subtype.val).length - 1) ↦
            IsCrossingSegment (S'.map Subtype.val) ℓ j.val).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ (⟨j.val, by simp [S', m] at j ⊢; omega⟩ :
            Fin ((S'.map Subtype.val).length - 1))) ?_ fun _ _ _ _ hab ↦
            Fin.ext (Fin.mk.inj hab)
        intro j hj; rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ⟨by simp [S', m] at j ⊢; omega, Or.inl ?_⟩⟩
        rw [hℓ, List.getElem_map, List.getElem_map]; change (x j.castSucc - r) * (x j.succ - r) < 0
        rcases hj.2 with ⟨ha, hb⟩; rcases le_total (x j.castSucc) (x j.succ) with hle | hle
        · rw [min_eq_left hle] at ha; rw [max_eq_right hle] at hb
          exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
        · rw [min_eq_right hle] at ha; rw [max_eq_left hle] at hb
          exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      rw [← vfLine_eq_card_filter (by simp [S'])] at hinj
      simp_rw [Set.indicator_apply, Finset.sum_boole]
      exact (Nat.cast_le.mpr hinj).trans (by exact_mod_cast vfLine_le_vf _ ℓ)
    have hcvar_le : cvar (fun z : σ ↦ (proj z.1 : ℂ)) S' ≤ 2 * (vf (S'.map Subtype.val) : ℝ) := by
      have hcvar_eq : cvar (fun z : σ ↦ (proj z.1 : ℂ)) S' =
          ∫ r in Set.Ioo (-1 : ℝ) 1, ∑ j : Fin m, (Ij j).indicator (fun _ ↦ (1 : ℝ)) r := by
        rw [cvar_def, MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_one, Set.inter_eq_self_of_subset_right (hI_sub j),
          MeasureTheory.measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max), ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        change |x j.succ - x j.castSucc| = max (x j.castSucc) (x j.succ) - min _ _
        rcases le_total (x j.castSucc) (x j.succ) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right hle, min_eq_left hle]
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle, min_eq_right hle]
      rw [hcvar_eq, ← show ∫ _ in Set.Ioo (-1 : ℝ) 1, (vf (S'.map Subtype.val) : ℝ) =
          2 * (vf (S'.map Subtype.val) : ℝ) by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; ring]
      exact MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrable_finsetSum Finset.univ (fun j _ ↦ hint_j j))
        (MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo hpoint
    exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by
      exact_mod_cast vf_pos_of_ne_nil (by simp [S']))).mpr hcvar_le)).trans (by norm_num)

/-- Explicit 2D regular-domain counterexample showing `JoinsConvexlyAffineLine` does not imply
the variation-join inequality: `errataDom₁` and `errataDom₂` are compact, have nonempty disjoint
interiors (`errataDom_disjoint_interiors`), intersect in `unitCircle`, satisfy
`JoinsConvexlyAffineLine`, and `errataFun` satisfies both `‖errataFun‖ > ‖f|₁‖ + ‖f|₂‖` and
`errataFun.variation > (f|₁).variation + (f|₂).variation`. -/
theorem errataFun_variation_and_norm_union_gt :
    let f : PlanarBV (errataDom₁ ∪ errataDom₂ : Set ℂ) := ⟨errataFun, memPlanarBV_errataFun⟩
    let f₁ : PlanarBV errataDom₁ := PlanarBV.restrict Set.subset_union_left f
    let f₂ : PlanarBV errataDom₂ := PlanarBV.restrict Set.subset_union_right f
    f₁.variation + f₂.variation < f.variation ∧ ‖f₁‖ + ‖f₂‖ < ‖f‖ := by
  intro f f₁ f₂
  have hf₁_zero : f₁ = 0 := by ext z; exact errataFun_apply_dom₁ z.2
  have hf₁_var : f₁.variation = 0 := by rw [hf₁_zero, PlanarBV.variation_zero]
  have hf₁_norm : ‖f₁‖ = 0 := by rw [hf₁_zero, norm_zero]
  have hdom₂_sub : errataDom₂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hb₂ := isCompact_errataDom₂.isBounded
  have hsq_var : ∀ (c : PlanarBV errataDom₂), c.variation ≤ 2 → c.supNorm ≤ 1 →
      (c ^ 2).variation ≤ 4 := fun c hcv hcs ↦ by
    rw [sq]; have _ := PlanarBV.variation_mul_le c c
    nlinarith [c.variation_nonneg, c.supNorm_nonneg]
  have hre_var : (coordRe errataDom₂ hb₂).variation ≤ 2 := by
    rw [PlanarBV.variation_def]
    exact (ENNReal.toReal_mono (by norm_num) (ePlanarVar_proj_le_two_of_subset_closedBall_one
      hdom₂_sub Complex.re Complex.abs_re_le_norm
      (fun r ↦ ⟨PlanarLine.vertical r, PlanarLine.vertical_sOppSide_iff r⟩))).trans (by norm_num)
  have him_var : (coordIm errataDom₂ hb₂).variation ≤ 2 := by
    rw [PlanarBV.variation_def]
    exact (ENNReal.toReal_mono (by norm_num) (ePlanarVar_proj_le_two_of_subset_closedBall_one
      hdom₂_sub Complex.im Complex.abs_im_le_norm
      (fun r ↦ ⟨PlanarLine.horizontal r, PlanarLine.horizontal_sOppSide_iff r⟩))).trans
      (by norm_num)
  have hre_sup : (coordRe errataDom₂ hb₂).supNorm ≤ 1 := (PlanarBV.supNorm_le_iff zero_le_one).mpr
    fun z ↦ by simpa [coordRe_apply] using (Complex.abs_re_le_norm (z : ℂ)).trans z.2.1
  have him_sup : (coordIm errataDom₂ hb₂).supNorm ≤ 1 := (PlanarBV.supNorm_le_iff zero_le_one).mpr
    fun z ↦ by simpa [coordIm_apply] using (Complex.abs_im_le_norm (z : ℂ)).trans z.2.1
  have hf₂_eq : f₂ = 1 - coordRe errataDom₂ hb₂ ^ 2 - coordIm errataDom₂ hb₂ ^ 2 := by
    ext z; change errataFun ⟨z.1, Or.inr z.2⟩ =
      ((1 - coordRe errataDom₂ hb₂ ^ 2 - coordIm errataDom₂ hb₂ ^ 2 : PlanarBV errataDom₂)) z
    rw [errataFun_apply_dom₂ z.2, PlanarBV.sub_apply, PlanarBV.sub_apply, PlanarBV.one_apply,
      PlanarBV.pow_apply, PlanarBV.pow_apply, coordRe_apply, coordIm_apply]; push_cast; ring
  have hf₂_var : f₂.variation ≤ 8 := by
    rw [hf₂_eq, sub_eq_add_neg, sub_eq_add_neg]
    have h1 := PlanarBV.variation_add_le
      (1 + -(coordRe errataDom₂ hb₂ ^ 2)) (-(coordIm errataDom₂ hb₂ ^ 2))
    have h2 := PlanarBV.variation_add_le (1 : PlanarBV errataDom₂) (-(coordRe errataDom₂ hb₂ ^ 2))
    have h1v : (1 : PlanarBV errataDom₂).variation = 0 := PlanarBV.variation_const 1
    rw [PlanarBV.variation_neg] at h1 h2
    linarith [hsq_var _ hre_var hre_sup, hsq_var _ him_var him_sup]
  have hf₂_norm : ‖f₂‖ ≤ 9 := by
    have hsup : f₂.supNorm ≤ 1 := (PlanarBV.supNorm_le_iff zero_le_one).mpr fun z ↦ by
      change ‖errataFun ⟨z.1, Or.inr z.2⟩‖ ≤ 1
      rw [errataFun_apply_dom₂ z.2]; exact norm_errataPoly_le_one z.2.1
    rw [PlanarBV.norm_def]; linarith
  let pts : Fin 13 → ℝ := fun i ↦ -3 / 4 + (i.val : ℝ) / 8
  have hpts_dom1 : ∀ k : Fin 7, ((pts ⟨2 * k.val, by omega⟩ : ℝ) : ℂ) ∈ errataDom₁ := fun k ↦ by
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩)
    simp only [pts, errataCenters, Metric.mem_closedBall, dist_eq_norm]
    rw [show ((-3 / 4 + ((2 * k.val : ℕ) : ℝ) / 8 : ℝ) : ℂ) -
      ((((k.val : ℝ) - 3) / 4 : ℝ) : ℂ) = 0 by push_cast; ring, norm_zero]; norm_num
  have hpts_dom2 : ∀ k : Fin 6, ((pts ⟨2 * k.val + 1, by omega⟩ : ℝ) : ℂ) ∈ errataDom₂ := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hk5 : (k.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : k.val ≤ 5)
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; dsimp [pts]; push_cast
      constructor <;> linarith
    · simp only [pts, errataCenters]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show -3 / 4 + ((2 * k.val + 1 : ℕ) : ℝ) / 8 - ((j.val : ℝ) - 3) / 4 =
          ((2 * (k.val : ℝ) - 2 * (j.val : ℝ) + 1) : ℝ) / 8 by push_cast; ring,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8)]
      have hnum : (1 : ℝ) ≤ |2 * (k.val : ℝ) - 2 * (j.val : ℝ) + 1| := by
        exact_mod_cast Int.one_le_abs (show (2 * (k.val : ℤ) - 2 * (j.val : ℤ) + 1) ≠ 0 by omega)
      linarith
  let g : Fin 13 → (errataDom₁ ∪ errataDom₂ : Set ℂ) := fun i ↦
    ⟨((pts i : ℝ) : ℂ), by
      rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl (show ((pts i : ℝ) : ℂ) ∈ errataDom₁ by
          rw [show i = ⟨2 * k, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hpts_dom1 ⟨k, by omega⟩)
      · exact Or.inr (show ((pts i : ℝ) : ℂ) ∈ errataDom₂ by
          rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
          exact hpts_dom2 ⟨k, by omega⟩)⟩
  let S := List.ofFn g; have hS_ne : S ≠ [] := by simp [S]
  have hvf : vf (S.map Subtype.val) = 1 := by
    refine vf_eq_one_of_strictMono_real (by simp [S]) (fun z hz ↦ ?_) (fun j ↦ ?_)
    · rw [List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
      rw [List.mem_ofFn] at hw; obtain ⟨i, rfl⟩ := hw; simp [g]
    · simp only [S, List.getElem_map, List.getElem_ofFn, g, Complex.ofReal_re, pts]
      push_cast; linarith
  have hcvar_gt : 9 < cvar f S := by
    rw [show (f : (errataDom₁ ∪ errataDom₂ : Set ℂ) → ℂ) = errataFun from rfl, cvar_ofFn]
    have hval0 : ∀ (m : ℕ) (hm : 2 * m < 13), errataFun (g ⟨2 * m, hm⟩) = 0 := fun m hm ↦
      errataFun_apply_dom₁ (hpts_dom1 ⟨m, by omega⟩)
    have hpair : ∀ k : Fin 6,
        ‖errataFun (g ⟨2 * k.val + 1, by omega⟩) - errataFun (g ⟨2 * k.val, by omega⟩)‖ +
        ‖errataFun (g ⟨2 * k.val + 2, by omega⟩) - errataFun (g ⟨2 * k.val + 1, by omega⟩)‖ =
          2 * (1 - pts ⟨2 * k.val + 1, by omega⟩ ^ 2) := fun k ↦ by
      rw [show (⟨2 * k.val + 2, by omega⟩ : Fin 13) = ⟨2 * (k.val + 1), by omega⟩ from rfl,
        hval0 k.val (by omega), hval0 (k.val + 1) (by omega),
        errataFun_apply_dom₂ (hpts_dom2 k), sub_zero, zero_sub, norm_neg]
      have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have hk5 : (k.val : ℝ) ≤ 5 := by exact_mod_cast (by omega : k.val ≤ 5)
      simp only [g, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [pts]; push_cast; nlinarith)]; ring
    have hsplit : (∑ i : Fin 12, ‖errataFun (g i.succ) - errataFun (g i.castSucc)‖) =
        ∑ k : Fin 6,
          (‖errataFun (g ⟨2 * k.val + 1, by omega⟩) - errataFun (g ⟨2 * k.val, by omega⟩)‖ +
           ‖errataFun (g ⟨2 * k.val + 2, by omega⟩) -
             errataFun (g ⟨2 * k.val + 1, by omega⟩)‖) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      dsimp only [Fin.val_zero, Fin.val_succ, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]; ring
    rw [hsplit]; simp_rw [hpair, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; norm_num [pts]
  have hf_var_gt : 9 < f.variation := by
    have hle := f.cvar_div_vf_le_variation hS_ne; rw [hvf, Nat.cast_one, div_one] at hle
    exact hcvar_gt.trans_le hle
  have hf_norm_gt : 9 < ‖f‖ := by rw [PlanarBV.norm_def]; linarith [f.supNorm_nonneg]
  exact ⟨by linarith, by linarith⟩

end AffineLineErrata

end

end Papers.arxiv_2206_00986
