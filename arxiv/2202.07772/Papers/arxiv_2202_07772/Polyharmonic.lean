module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel M. Cohen, Mauro Pagliacci, Massimo A
   Picardello, "Universal properties of the isotropic Laplace operator on homogeneous trees",
   arXiv:2202.07772 (v2), https://arxiv.org/abs/2202.07772 (DOI:
   https://doi.org/10.1016/j.aim.2022.108311). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import Papers.arxiv_2202_07772.SpectralKernel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
/-!
# Generalized Poisson Transforms and Polyharmonic Functions on Homogeneous Trees

Formalizes Sections 2 and 3 (through Corollary 3.1) of `arxiv-2202.07772` on a homogeneous tree
`G : SimpleGraph V` of degree `q + 1` (`2 ≤ q`) rooted at `o : V`:
- Operators & polyharmonics: `isotropicTransition`, `isotropicLaplacian`,
  `IsPolyharmonicOfOrder`, `polyharmonicSubmodule`.
- Kernels & transforms (Remark 2.1, Eq. (2.2), (2.5), (2.8)):
  `poissonKernel`, `poissonKernelDeriv`, `TreeDistribution`, `ofComplexMeasureLM`,
  `distIntegral`, `poissonTransformDist`, `poissonTransformMeasure`.
- Representation & bounds (Section 2(i)–(ii), Eq. (2.6), (2.9), Corollary 2.2 & 3.1):
  `existsUnique_dist_of_eigenfunction`, `existsUnique_dist_of_isPolyharmonicOfOrder`,
  `horPoissonTransformDist`, `sigmaBar`, `sum_poissonTransformDist_eq_sum_hor`,
  `totalVariationNorm`, `norm_sigmaBar_le`, `norm_poissonKernelDeriv_le`,
  `surjective_transitionSub_polyharmonicSubmodule`, `surjective_laplacianSub_polyharmonicSubmodule`.
- Counterexamples & orientation checks: `horIndex_ne_dist_sub_vertexLength` (verifies
  `horIndex` orientation `|x ∧ ξ| - dist(x, x ∧ ξ)` against `dist - |·|`),
  `transitionSub_poissonKernelDeriv_one_ne_neg` (positive sign in Eq. (2.5) rather than `(-1)^r`),
  `exists_norm_poissonKernelDeriv_strict_lt` (strict `<` in Corollary 2.2(ii)).
-/
@[expose] public section
namespace Papers.«arxiv_2202_07772»
open MeasureTheory SimpleGraph
open scoped Matrix
/-! ### Isotropic Transition Operator, Laplacian, and Polyharmonic Space -/

section Operators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The isotropic nearest-neighbor transition operator `P` on a locally finite graph of degree
parameter `q`: `(P f) v = (q + 1)⁻¹ * ∑ w ∈ G.neighborFinset v, f w`. -/
noncomputable def isotropicTransition (q : ℕ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f v := ((q + 1 : ℂ))⁻¹ * ∑ w ∈ G.neighborFinset v, f w
  map_add' f g := by ext v; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by ext v; simp [← Finset.mul_sum]; ring

theorem isotropicTransition_def (q : ℕ) (f : V → ℂ) (v : V) :
    isotropicTransition G q f v = ((q + 1 : ℂ))⁻¹ * ∑ w ∈ G.neighborFinset v, f w := rfl

@[simp, grind =]
theorem isotropicTransition_apply (q : ℕ) (f : V → ℂ) (v : V) :
    isotropicTransition G q f v = ((q + 1 : ℂ))⁻¹ * ∑ w ∈ G.neighborFinset v, f w := rfl

/-- The isotropic graph Laplacian `Δ = P - I` on a locally finite graph of degree parameter `q`. -/
noncomputable def isotropicLaplacian (q : ℕ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  isotropicTransition G q - LinearMap.id

theorem isotropicLaplacian_def (q : ℕ) :
    isotropicLaplacian G q = isotropicTransition G q - LinearMap.id := rfl

@[simp, grind =]
theorem isotropicLaplacian_apply (q : ℕ) (f : V → ℂ) (v : V) :
    isotropicLaplacian G q f v =
      ((q + 1 : ℂ))⁻¹ * (∑ w ∈ G.neighborFinset v, f w) - f v := rfl

/-- Spectral shift identity `Δ - (λ - 1) I = P - λ I`. -/
theorem isotropicLaplacian_sub_smul_eq (q : ℕ) (lam : ℂ) :
    isotropicLaplacian G q - (lam - 1) • (LinearMap.id : Module.End ℂ (V → ℂ)) =
      isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)) := by
  ext f v; simp [isotropicLaplacian_apply, isotropicTransition_apply]; ring

/-- A function `f : V → ℂ` is `λ`-polyharmonic of order `m` if `(P - λ I)^m f = 0`. -/
def IsPolyharmonicOfOrder (q : ℕ) (lam : ℂ) (m : ℕ) (f : V → ℂ) : Prop :=
  ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) f = 0

theorem isPolyharmonicOfOrder_def (q : ℕ) (lam : ℂ) (m : ℕ) (f : V → ℂ) :
    IsPolyharmonicOfOrder G q lam m f ↔
      ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) f = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPolyharmonicOfOrder_iff (q : ℕ) (lam : ℂ) (m : ℕ) (f : V → ℂ) :
    IsPolyharmonicOfOrder G q lam m f ↔
      ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) f = 0 :=
  Iff.rfl

/-- A function `f` is `λ`-polyharmonic of order `m` iff `(Δ - (λ - 1) I)^m f = 0`. -/
theorem isPolyharmonicOfOrder_iff_laplacian (q : ℕ) (lam : ℂ) (m : ℕ) (f : V → ℂ) :
    IsPolyharmonicOfOrder G q lam m f ↔
      ((isotropicLaplacian G q -
        (lam - 1) • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) f = 0 := by
  rw [isPolyharmonicOfOrder_def, isotropicLaplacian_sub_smul_eq]

theorem isPolyharmonicOfOrder_zero (q : ℕ) (lam : ℂ) (f : V → ℂ) :
    IsPolyharmonicOfOrder G q lam 0 f ↔ f = 0 := by simp [isPolyharmonicOfOrder_def]

theorem isPolyharmonicOfOrder_one (q : ℕ) (lam : ℂ) (f : V → ℂ) :
    IsPolyharmonicOfOrder G q lam 1 f ↔
      (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) f = 0 := by
  simp [isPolyharmonicOfOrder_def]

theorem IsPolyharmonicOfOrder.mono {q : ℕ} {lam : ℂ} {m n : ℕ} {f : V → ℂ}
    (hmn : m ≤ n) (hf : IsPolyharmonicOfOrder G q lam m f) :
    IsPolyharmonicOfOrder G q lam n f := by
  rw [isPolyharmonicOfOrder_def] at hf ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_apply_eq_comp, hf, map_zero]

/-- The `ℂ`-submodule `H_λ` of all `λ`-polyharmonic functions on `V`. -/
noncomputable def polyharmonicSubmodule (q : ℕ) (lam : ℂ) : Submodule ℂ (V → ℂ) :=
  ⨆ m : ℕ, LinearMap.ker
    ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m)

theorem polyharmonicSubmodule_def (q : ℕ) (lam : ℂ) :
    polyharmonicSubmodule G q lam = ⨆ m : ℕ, LinearMap.ker
      ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) := rfl

/-- Membership in `polyharmonicSubmodule G q lam` means being `λ`-polyharmonic of some finite
order `m`. -/
@[simp, grind =]
theorem mem_polyharmonicSubmodule_iff {q : ℕ} {lam : ℂ} {f : V → ℂ} :
    f ∈ polyharmonicSubmodule G q lam ↔ ∃ m : ℕ, IsPolyharmonicOfOrder G q lam m f := by
  rw [polyharmonicSubmodule_def]
  have hmono : Monotone fun m : ℕ ↦ LinearMap.ker
      ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) :=
    fun m n hmn f hf ↦ IsPolyharmonicOfOrder.mono G hmn (LinearMap.mem_ker.mp hf)
  simpa [LinearMap.mem_ker, isPolyharmonicOfOrder_def] using
    Submodule.mem_iSup_of_directed _ hmono.directed_le

/-- Concrete non-vacuity witness on `SimpleGraph.hasse ℤ`: the constant function `1` is
`1`-polyharmonic of order `1`, whereas `1` is not `2`-polyharmonic of any order `m`. -/
theorem hasseInt_const_one_mem_and_notMem :
    (fun _ : ℤ ↦ (1 : ℂ)) ∈ polyharmonicSubmodule (SimpleGraph.hasse ℤ) 1 1 ∧
      (fun _ : ℤ ↦ (1 : ℂ)) ∉ polyharmonicSubmodule (SimpleGraph.hasse ℤ) 1 2 := by
  have hcard : ∀ v : ℤ, ((SimpleGraph.hasse ℤ).neighborFinset v).card = 2 := fun v ↦ by
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.isRegularOfDegree_hasse_int v]
  refine ⟨(mem_polyharmonicSubmodule_iff _).mpr ⟨1, by
    rw [isPolyharmonicOfOrder_one]; ext v
    simp [isotropicTransition_apply, hcard v]; norm_num⟩, fun hm ↦ ?_⟩
  obtain ⟨m, hm⟩ := (mem_polyharmonicSubmodule_iff _).mp hm
  have hpow : ∀ k : ℕ,
      ((isotropicTransition (SimpleGraph.hasse ℤ) 1 -
          (2 : ℂ) • (LinearMap.id : Module.End ℂ (ℤ → ℂ))) ^ k)
        (fun _ : ℤ ↦ (1 : ℂ)) = fun _ ↦ (-1 : ℂ) ^ k := fun k ↦ by
    induction k with
    | zero => ext; simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]; ext v
      simp [isotropicTransition_apply, hcard v, pow_succ']; ring
  rw [isPolyharmonicOfOrder_def, hpow m] at hm
  exact pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0) (congrFun hm 0)

end Operators

/-! ### Generalized Poisson Kernel and Derivatives -/

section PoissonKernel

variable {V : Type*} {G : SimpleGraph V}

/-- The generalized Poisson kernel `K(x, ξ | λ) = ζ(λ) ^ hor(x, ξ)` on `(G, o)`. -/
noncomputable def poissonKernel (hG : G.IsTree) (q : ℕ) (o x : V) (ξ : hG.GeodesicRay o)
    (lam : ℂ) : ℂ :=
  outerRoot q lam ^ hG.horIndex o x ξ

theorem poissonKernel_def (hG : G.IsTree) (q : ℕ) (o x : V) (ξ : hG.GeodesicRay o) (lam : ℂ) :
    poissonKernel hG q o x ξ lam = outerRoot q lam ^ hG.horIndex o x ξ := rfl

/-- The `r`-th `λ`-derivative `K^{(r)}(x, ξ | λ)` of the generalized Poisson kernel. -/
noncomputable def poissonKernelDeriv (hG : G.IsTree) (q r : ℕ) (o x : V)
    (ξ : hG.GeodesicRay o) (lam : ℂ) : ℂ :=
  kernelDerivPow q r (hG.horIndex o x ξ) lam

theorem poissonKernelDeriv_def (hG : G.IsTree) (q r : ℕ) (o x : V) (ξ : hG.GeodesicRay o)
    (lam : ℂ) :
    poissonKernelDeriv hG q r o x ξ lam = kernelDerivPow q r (hG.horIndex o x ξ) lam := rfl

@[simp, grind =]
theorem poissonKernel_root (hG : G.IsTree) (q : ℕ) (o : V) (ξ : hG.GeodesicRay o) (lam : ℂ) :
    poissonKernel hG q o o ξ lam = 1 := by simp [poissonKernel_def]

@[simp, grind =]
theorem poissonKernelDeriv_zero (hG : G.IsTree) (q : ℕ) (o x : V) (ξ : hG.GeodesicRay o)
    (lam : ℂ) :
    poissonKernelDeriv hG q 0 o x ξ lam = poissonKernel hG q o x ξ lam := by
  simp [poissonKernelDeriv_def, poissonKernel_def]

@[simp, grind =]
theorem poissonKernelDeriv_root_of_pos (hG : G.IsTree) (q : ℕ) {r : ℕ} (hr : 1 ≤ r) (o : V)
    (ξ : hG.GeodesicRay o) (lam : ℂ) :
    poissonKernelDeriv hG q r o o ξ lam = 0 := by
  have hr0 : r ≠ 0 := by omega
  simp [poissonKernelDeriv_def, hr0]

/-- Exponential parameterization `K(x, ξ | γ(z)) = q ^ (z * hor(x, ξ))` for `1 / 2 < Re z`. -/
theorem poissonKernel_eq_cpow (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o x : V)
    (ξ : hG.GeodesicRay o) {z lam : ℂ} (hz : 1 / 2 < z.re) (hlam : lam = eigenvalueMap q z) :
    poissonKernel hG q o x ξ lam = (q : ℂ) ^ (z * (hG.horIndex o x ξ : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [poissonKernel_def, outerRoot_eq_cpow hq hz hlam.symm,
    Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_int_mul]
  congr 1; ring

private lemma sum_neighborFinset_horIndex_step (hG : G.IsTree) [G.LocallyFinite] {q : ℕ}
    (hreg : G.IsRegularOfDegree (q + 1)) (o x : V) (ξ : hG.GeodesicRay o) (F : ℤ → ℂ) :
    ∑ y ∈ G.neighborFinset x, F (hG.horIndex o y ξ) =
      F (hG.horIndex o x ξ + 1) + (q : ℂ) * F (hG.horIndex o x ξ - 1) := by
  classical
  obtain ⟨y₀, ⟨hy₀_adj, hy₀_inc⟩, _⟩ := hG.existsUnique_adj_horIndex_add_one o x ξ
  have hy₀_mem : y₀ ∈ G.neighborFinset x :=
    (SimpleGraph.mem_neighborFinset G x y₀).mpr hy₀_adj
  have hcard : ((G.neighborFinset x).erase y₀).card = q := by
    rw [Finset.card_erase_of_mem hy₀_mem, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
    omega
  rw [← Finset.add_sum_erase (G.neighborFinset x) (fun y ↦ F (hG.horIndex o y ξ)) hy₀_mem,
    hy₀_inc]
  congr 1
  rw [Finset.sum_congr rfl (fun y hy ↦ by
      obtain ⟨hne, hy_mem⟩ := Finset.mem_erase.mp hy
      rw [hG.horIndex_adj_eq_sub_one_of_ne o x ξ hy₀_adj hy₀_inc
        ((SimpleGraph.mem_neighborFinset G x y).mp hy_mem) hne]),
    Finset.sum_const, hcard, nsmul_eq_mul]

/-- The generalized Poisson kernel `K(·, ξ | λ)` is a `λ`-eigenfunction of the isotropic transition
operator `P`. -/
theorem isotropicTransition_poissonKernel [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (ξ : hG.GeodesicRay o)
    (lam : ℂ) :
    isotropicTransition G q (fun x ↦ poissonKernel hG q o x ξ lam) =
      lam • (fun x ↦ poissonKernel hG q o x ξ lam) := by
  ext x
  simp only [isotropicTransition_apply, Pi.smul_apply, smul_eq_mul, poissonKernel_def]
  rw [sum_neighborFinset_horIndex_step hG hreg o x ξ (fun h ↦ outerRoot q lam ^ h)]
  have hζ0 : outerRoot q lam ≠ 0 := outerRoot_ne_zero hq lam
  rw [zpow_add₀ hζ0, zpow_one, zpow_sub₀ hζ0, zpow_one]
  calc ((q + 1 : ℂ))⁻¹ *
        (outerRoot q lam ^ hG.horIndex o x ξ * outerRoot q lam +
          (q : ℂ) * (outerRoot q lam ^ hG.horIndex o x ξ / outerRoot q lam))
      = ((outerRoot q lam + (q : ℂ) / outerRoot q lam) / (q + 1)) *
          outerRoot q lam ^ hG.horIndex o x ξ := by rw [div_eq_inv_mul]; ring
    _ = lam * outerRoot q lam ^ hG.horIndex o x ξ := by rw [outerRoot_add_div hq lam]

/-- Leibniz identity for the Poisson kernel:
`(P - λ I) K^{(r+1)}(·, ξ | λ) = (r + 1) K^{(r)}(·, ξ | λ)` for `λ ∉ l2Spectrum q`. -/
theorem transitionSub_poissonKernelDeriv [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (r : ℕ) (o : V)
    (ξ : hG.GeodesicRay o) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (fun x ↦ poissonKernelDeriv hG q (r + 1) o x ξ lam) =
      (r + 1 : ℂ) • (fun x ↦ poissonKernelDeriv hG q r o x ξ lam) := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, isotropicTransition_apply, poissonKernelDeriv_def]
  rw [sum_neighborFinset_horIndex_step hG hreg o x ξ (fun h ↦ kernelDerivPow q (r + 1) h lam),
    ← div_eq_inv_mul]
  exact kernelDerivPow_step hq hlam r (hG.horIndex o x ξ)

/-- Orientation verification: at any `x ≠ o` along `ξ`, `dist x (x ∧ ξ) - |x ∧ ξ|` is negative
whereas `horIndex hG o x ξ = |x ∧ ξ| - dist x (x ∧ ξ)` is positive. -/
theorem horIndex_ne_dist_sub_vertexLength (hG : G.IsTree) {o x : V} (hx : x ≠ o)
    {ξ : hG.GeodesicRay o} (hξ : ξ ∈ hG.boundarySector o x) :
    (G.dist x (hG.confluenceVertex o x ξ) : ℤ) -
        (G.vertexLength o (hG.confluenceVertex o x ξ) : ℤ) ≠
      hG.horIndex o x ξ := by
  have hhor := hG.horIndex_of_mem_boundarySector hξ
  have hsub := hG.horIndex_eq_sub_dist o x ξ
  have hpos : 0 < G.vertexLength o x := hG.vertexLength_pos_of_ne hx
  omega

/-- Counterexample refuting the alternating sign `(-1)^r` in Eq. (2.5) on the tree: at `r = 1`
and `x = o`, `(P - λ I) K^{(1)}(·, ξ | λ)` evaluates to `+1` rather than
`(-1)^1 * 1 * K^{(0)}(o, ξ | λ) = -1`. -/
theorem transitionSub_poissonKernelDeriv_one_ne_neg [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (ξ : hG.GeodesicRay o)
    {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (fun y ↦ poissonKernelDeriv hG q 1 o y ξ lam) o ≠
      (-1 : ℂ) ^ 1 * 1 * poissonKernelDeriv hG q 0 o o ξ lam := by
  have hstep := congrFun (transitionSub_poissonKernelDeriv hG hq hreg 0 o ξ hlam) o
  simp only [Nat.cast_zero, zero_add, Pi.smul_apply, smul_eq_mul, one_mul,
    poissonKernelDeriv_zero, poissonKernel_root] at hstep
  rw [hstep]; simp only [poissonKernelDeriv_zero, poissonKernel_root]; norm_num

/-- Horospherical polynomial expansion of `K^{(r)}(x, ξ | λ)` for `1 ≤ r`. -/
theorem poissonKernelDeriv_eq_sum (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (o x : V) (ξ : hG.GeodesicRay o) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    poissonKernelDeriv hG q r o x ξ lam =
      poissonKernel hG q o x ξ lam *
        ∑ k ∈ Finset.Icc 1 r, (hG.horIndex o x ξ : ℂ) ^ k * kernelCoeff q k r lam := by
  simpa [poissonKernelDeriv_def, poissonKernel_def] using
    kernelDerivPow_eq_sum hq hlam hr (hG.horIndex o x ξ)

/-- Parent-jump identity: `K(x, ξ | λ) - ζ(λ)⁻¹ K(x⁻, ξ | λ)` vanishes outside `S_x` and
equals `ζ(λ)^|x| - ζ(λ)^{|x|-2}` on `S_x`. -/
theorem poissonKernel_sub_inv_mul_treeParent (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) (o : V)
    {x : V} (hx : x ≠ o) (ξ : hG.GeodesicRay o) [Decidable (ξ ∈ hG.boundarySector o x)]
    (lam : ℂ) :
    poissonKernel hG q o x ξ lam -
        (outerRoot q lam)⁻¹ * poissonKernel hG q o (hG.treeParent o x) ξ lam =
      if ξ ∈ hG.boundarySector o x then
        outerRoot q lam ^ (G.vertexLength o x : ℤ) -
          outerRoot q lam ^ ((G.vertexLength o x : ℤ) - 2)
      else 0 := by
  have hζ0 : outerRoot q lam ≠ 0 := outerRoot_ne_zero hq lam
  simp only [poissonKernel_def]
  split_ifs with hmem
  · rw [hG.horIndex_of_mem_boundarySector hmem,
      hG.horIndex_treeParent_of_mem_boundarySector hx hmem]
    congr 1
    rw [show ((G.vertexLength o x : ℤ) - 2) = -1 + ((G.vertexLength o x : ℤ) - 1) by ring,
      zpow_add₀ hζ0, zpow_neg_one]
  · rw [hG.horIndex_eq_treeParent_sub_one_of_notMem_boundarySector hx hmem,
      sub_eq_add_neg _ (1 : ℤ), add_comm _ (-1 : ℤ), zpow_add₀ hζ0, zpow_neg_one, sub_self]

end PoissonKernel

/-! ### Finitely Additive Boundary Distributions and Generalized Poisson Transforms -/

section Distributions

variable {V : Type*} {G : SimpleGraph V}

/-- A finitely additive complex boundary distribution on `∂T`, represented by its values on
boundary sectors `S_u` satisfying finite additivity across children. -/
@[ext]
structure TreeDistribution (hG : G.IsTree) [G.LocallyFinite] (o : V) where
  /-- The distribution mass assigned to the sector `hG.boundarySector o u`. -/
  val : V → ℂ
  /-- Finite additivity: the sum over children of `u` equals the value at `u`. -/
  add_children : ∀ u : V, ∑ v ∈ hG.childrenFinset o u, val v = val u

namespace TreeDistribution

variable [G.LocallyFinite] {hG : G.IsTree} {o : V}

instance : Zero (TreeDistribution hG o) := ⟨⟨0, fun _ ↦ by simp⟩⟩
instance : Add (TreeDistribution hG o) :=
  ⟨fun σ τ ↦ ⟨σ.val + τ.val, fun u ↦ by
    simp [Finset.sum_add_distrib, σ.add_children, τ.add_children]⟩⟩
instance : Neg (TreeDistribution hG o) :=
  ⟨fun σ ↦ ⟨-σ.val, fun u ↦ by simp [Finset.sum_neg_distrib, σ.add_children]⟩⟩
instance : Sub (TreeDistribution hG o) :=
  ⟨fun σ τ ↦ ⟨σ.val - τ.val, fun u ↦ by
    simp [Finset.sum_sub_distrib, σ.add_children, τ.add_children]⟩⟩
instance : SMul ℂ (TreeDistribution hG o) :=
  ⟨fun c σ ↦ ⟨fun u ↦ c * σ.val u, fun u ↦ by
    simp [← Finset.mul_sum, σ.add_children]⟩⟩
instance : SMul ℕ (TreeDistribution hG o) :=
  ⟨fun n σ ↦ ⟨fun u ↦ (n : ℂ) * σ.val u, fun u ↦ by
    simp [← Finset.mul_sum, σ.add_children]⟩⟩
instance : SMul ℤ (TreeDistribution hG o) :=
  ⟨fun n σ ↦ ⟨fun u ↦ (n : ℂ) * σ.val u, fun u ↦ by
    simp [← Finset.mul_sum, σ.add_children]⟩⟩

theorem val_injective : Function.Injective (TreeDistribution.val (hG := hG) (o := o)) :=
  fun _ _ h ↦ TreeDistribution.ext h

instance : AddCommGroup (TreeDistribution hG o) :=
  val_injective.addCommGroup TreeDistribution.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ funext fun _ ↦ (nsmul_eq_mul _ _).symm)
    (fun _ _ ↦ funext fun _ ↦ (zsmul_eq_mul _ _).symm)

instance : Module ℂ (TreeDistribution hG o) :=
  val_injective.module ℂ
    { toFun := TreeDistribution.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem zero_val (u : V) : (0 : TreeDistribution hG o).val u = 0 := rfl
@[simp, grind =] theorem add_val (σ τ : TreeDistribution hG o) (u : V) :
    (σ + τ).val u = σ.val u + τ.val u := rfl
@[simp, grind =] theorem neg_val (σ : TreeDistribution hG o) (u : V) :
    (-σ).val u = -σ.val u := rfl
@[simp, grind =] theorem sub_val (σ τ : TreeDistribution hG o) (u : V) :
    (σ - τ).val u = σ.val u - τ.val u := rfl
@[simp, grind =] theorem smul_val (c : ℂ) (σ : TreeDistribution hG o) (u : V) :
    (c • σ).val u = c * σ.val u := rfl

@[simp]
theorem finsetSum_val {ι : Type*} (s : Finset ι) (σ : ι → TreeDistribution hG o) (u : V) :
    (∑ i ∈ s, σ i).val u = ∑ i ∈ s, (σ i).val u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]

end TreeDistribution

/-- Canonical finitely additive distribution induced by a complex Borel measure `μ` on `∂T`,
evaluating `u ↦ μ (hG.boundarySector o u)`. -/
noncomputable def ofComplexMeasure (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) : TreeDistribution hG o where
  val u := μ (hG.boundarySector o u)
  add_children u := by
    have hdisj : (hG.childrenFinset o u : Set V).PairwiseDisjoint (hG.boundarySector o) := by
      rw [hG.coe_childrenFinset]; exact hG.pairwiseDisjoint_boundarySector_children o u
    rw [← VectorMeasure.of_biUnion_finset hdisj fun c _ ↦ hG.measurableSet_boundarySector o c]
    congr 1; ext ξ
    simpa only [Set.mem_iUnion, exists_prop, IsTree.mem_childrenFinset_iff,
      IsTree.mem_children_iff] using
      (Set.ext_iff.mp (hG.boundarySector_eq_biUnion_children o u) ξ).symm

theorem ofComplexMeasure_def (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) :
    (ofComplexMeasure hG o μ).val = fun u ↦ μ (hG.boundarySector o u) := rfl

@[simp, grind =]
theorem ofComplexMeasure_val (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) (u : V) :
    (ofComplexMeasure hG o μ).val u = μ (hG.boundarySector o u) := rfl

/-- The `ℂ`-linear embedding of complex Borel measures on `∂T` into `TreeDistribution hG o`. -/
noncomputable def ofComplexMeasureLM (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    MeasureTheory.ComplexMeasure (hG.GeodesicRay o) →ₗ[ℂ] TreeDistribution hG o where
  toFun := ofComplexMeasure hG o
  map_add' _ _ := by ext u; simp
  map_smul' _ _ := by ext u; simp

@[simp, grind =]
theorem ofComplexMeasureLM_apply (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) :
    ofComplexMeasureLM hG o μ = ofComplexMeasure hG o μ := rfl

/-- `ofComplexMeasure hG o` is injective on complex Borel measures on `∂T`. -/
theorem injective_ofComplexMeasure (hG : G.IsTree) [G.LocallyFinite] (o : V) :
    Function.Injective (ofComplexMeasure hG o) := fun _ _ h ↦
  MeasureTheory.VectorMeasure.ext_of_boundarySector fun u ↦ by
    simpa using congrArg (fun σ : TreeDistribution hG o ↦ σ.val u) h

/-- Canonical representative evaluation of a boundary function `g` on the sector `S_u`. -/
noncomputable def sectorEval (hG : G.IsTree) (o u : V) (g : hG.GeodesicRay o → ℂ) : ℂ := by
  classical exact if h : (hG.boundarySector o u).Nonempty then g h.some else 0

private lemma sectorEval_eq_of_const {hG : G.IsTree} {o u : V} {g : hG.GeodesicRay o → ℂ}
    {ξ : hG.GeodesicRay o} (hξ : ξ ∈ hG.boundarySector o u)
    (hg : ∀ ξ₁ ∈ hG.boundarySector o u,
      ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    sectorEval hG o u g = g ξ := by
  classical
  have hne : (hG.boundarySector o u).Nonempty := ⟨ξ, hξ⟩
  dsimp only [sectorEval]; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact hg _ hne.some_mem ξ hξ

/-- Integration of a depth-`n` locally constant boundary function `g : hG.GeodesicRay o → ℂ`
against a finitely additive distribution `σ : TreeDistribution hG o`. -/
noncomputable def distIntegral [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ : TreeDistribution hG o) (n : ℕ) (g : hG.GeodesicRay o → ℂ) : ℂ :=
  ∑ u ∈ hG.sphereFinset o n, sectorEval hG o u g * σ.val u

theorem distIntegral_def [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ : TreeDistribution hG o) (n : ℕ) (g : hG.GeodesicRay o → ℂ)
    [∀ u, Decidable (hG.boundarySector o u).Nonempty] : distIntegral σ n g =
      ∑ u ∈ hG.sphereFinset o n,
        if h : (hG.boundarySector o u).Nonempty then g h.some * σ.val u else 0 := by
  classical
  exact Finset.sum_congr rfl fun u _ ↦ by dsimp only [sectorEval]; split_ifs <;> simp

private lemma distIntegral_add_dist [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ τ : TreeDistribution hG o) (n : ℕ) (g : hG.GeodesicRay o → ℂ) :
    distIntegral (σ + τ) n g = distIntegral σ n g + distIntegral τ n g := by
  simp [distIntegral, mul_add, Finset.sum_add_distrib]

private lemma distIntegral_smul_dist [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (c : ℂ) (σ : TreeDistribution hG o) (n : ℕ) (g : hG.GeodesicRay o → ℂ) :
    distIntegral (c • σ) n g = c * distIntegral σ n g := by
  simp only [distIntegral, TreeDistribution.smul_val, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma distIntegral_add_fun [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ : TreeDistribution hG o) (n : ℕ) (g₁ g₂ : hG.GeodesicRay o → ℂ) :
    distIntegral σ n (fun ξ ↦ g₁ ξ + g₂ ξ) =
      distIntegral σ n g₁ + distIntegral σ n g₂ := by
  classical
  simp only [distIntegral, sectorEval, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_mul]

private lemma distIntegral_smul_fun [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ : TreeDistribution hG o) (n : ℕ) (c : ℂ) (g : hG.GeodesicRay o → ℂ) :
    distIntegral σ n (fun ξ ↦ c * g ξ) = c * distIntegral σ n g := by
  classical
  simp only [distIntegral, sectorEval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma distIntegral_sub_fun [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (σ : TreeDistribution hG o) (n : ℕ) (g₁ g₂ : hG.GeodesicRay o → ℂ) :
    distIntegral σ n (fun ξ ↦ g₁ ξ - g₂ ξ) =
      distIntegral σ n g₁ - distIntegral σ n g₂ := by
  have h : (fun ξ ↦ g₁ ξ - g₂ ξ) = fun ξ ↦ g₁ ξ + (-1 : ℂ) * g₂ ξ := by
    ext ξ; ring
  rw [h, distIntegral_add_fun, distIntegral_smul_fun]; ring

private lemma distIntegral_finsetSum_fun [G.LocallyFinite] {hG : G.IsTree} {o : V} {ι : Type*}
    (σ : TreeDistribution hG o) (n : ℕ) (s : Finset ι) (g : ι → hG.GeodesicRay o → ℂ) :
    distIntegral σ n (fun ξ ↦ ∑ i ∈ s, g i ξ) = ∑ i ∈ s, distIntegral σ n (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distIntegral, sectorEval]
  | insert i s his ih => simp [Finset.sum_insert his, distIntegral_add_fun, ih]

private lemma boundarySector_nonempty_of_regular [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o u : V) :
    (hG.boundarySector o u).Nonempty := by
  have hnt : G.HasNoTerminalVertices := fun v ⟨w, _, huniq⟩ ↦ by
    have hcard : G.degree v ≤ 1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr
        (huniq z ((SimpleGraph.mem_neighborFinset G v z).mp hz))).trans (by simp)
    rw [hreg v] at hcard; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg o]; omega)
  have : Nontrivial V := ⟨⟨o, w, ((SimpleGraph.mem_neighborFinset G o w).mp hw).ne⟩⟩
  exact hG.boundarySector_nonempty_of_hasNoTerminalVertices o hnt u

private lemma distIntegral_succ_eq [G.LocallyFinite] {hG : G.IsTree} {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) {o : V} (σ : TreeDistribution hG o) (n : ℕ)
    {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    distIntegral σ (n + 1) g = distIntegral σ n g := by
  have hdisj : Set.PairwiseDisjoint (hG.sphereFinset o n : Set V) (hG.childrenFinset o) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <|
      ((IsTree.mem_childrenFinset_iff hG).mp hv₁).unique_parent
        ((IsTree.mem_childrenFinset_iff hG).mp hv₂)
  have hsphere : hG.sphereFinset o (n + 1) =
      (hG.sphereFinset o n).disjiUnion (hG.childrenFinset o) hdisj := by
    ext v
    simp only [IsTree.mem_sphereFinset_iff, Finset.mem_disjiUnion, IsTree.mem_childrenFinset_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨_, hu, hcu⟩ ↦ by rw [hcu.vertexLength_eq, hu]⟩
    have hvne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv; omega
    have := hG.vertexLength_treeParent_add_one hvne
    exact ⟨hG.treeParent o v, by omega, hG.isChild_treeParent hvne⟩
  rw [distIntegral, hsphere, Finset.sum_disjiUnion, distIntegral]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← σ.add_children u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hne_v := boundarySector_nonempty_of_regular hG hq hreg o v
  have hanc := ((IsTree.mem_childrenFinset_iff hG).mp hv).isAncestor
  rw [sectorEval_eq_of_const hne_v.some_mem (fun ξ₁ h₁ ξ₂ h₂ ↦ hg u hu ξ₁
      (hG.boundarySector_subset_of_isAncestor hanc h₁) ξ₂
      (hG.boundarySector_subset_of_isAncestor hanc h₂)),
    sectorEval_eq_of_const (hG.boundarySector_subset_of_isAncestor hanc hne_v.some_mem) (hg u hu)]

private lemma distIntegral_eq_of_le [G.LocallyFinite] {hG : G.IsTree} {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) {o : V} (σ : TreeDistribution hG o) {n m : ℕ}
    (hnm : n ≤ m) {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    distIntegral σ m g = distIntegral σ n g := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [distIntegral_succ_eq hq hreg σ k, ih]
    intro v hv ξ₁ hξ₁ ξ₂ hξ₂
    have hξ_k : ξ₁ k = ξ₂ k := by
      rw [← (hG.mem_sphereFinset_iff).mp hv]
      exact (hG.mem_boundarySector_iff.mp hξ₁).trans (hG.mem_boundarySector_iff.mp hξ₂).symm
    exact hg (ξ₁ n) ((hG.mem_sphereFinset_iff).mpr (ξ₁.vertexLength_apply n)) ξ₁ (by simp)
      ξ₂ (by
        rw [hG.mem_boundarySector_iff, ξ₁.vertexLength_apply,
          ξ₁.eq_of_apply_eq ξ₂ hk hξ_k])

private lemma poissonKernelDeriv_eq_of_mem_boundarySector (hG : G.IsTree) (q r : ℕ) {o x u : V}
    (lam : ℂ) {ξ₁ ξ₂ : hG.GeodesicRay o} (hle : G.vertexLength o x ≤ G.vertexLength o u)
    (h₁ : ξ₁ ∈ hG.boundarySector o u) (h₂ : ξ₂ ∈ hG.boundarySector o u) :
    poissonKernelDeriv hG q r o x ξ₁ lam = poissonKernelDeriv hG q r o x ξ₂ lam := by
  simp only [poissonKernelDeriv_def]
  exact congrArg (fun k ↦ kernelDerivPow q r k lam) <|
    hG.horIndex_eq_of_eq_on_le o x fun k hk ↦ ξ₁.eq_of_apply_eq ξ₂ (hk.trans hle)
      ((hG.mem_boundarySector_iff.mp h₁).trans (hG.mem_boundarySector_iff.mp h₂).symm)

private lemma eq_finsetSum_indicator_of_sector_const [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (n : ℕ) {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    g = ∑ u ∈ hG.sphereFinset o n,
      (hG.boundarySector o u).indicator (fun _ ↦ sectorEval hG o u g) := by
  ext ξ
  have hu₀ : ξ n ∈ hG.sphereFinset o n :=
    (hG.mem_sphereFinset_iff).mpr (ξ.vertexLength_apply n)
  have hξu₀ : ξ ∈ hG.boundarySector o (ξ n) := by simp
  simp only [Finset.sum_apply]; symm
  rw [Finset.sum_eq_single (ξ n)]
  · rw [Set.indicator_of_mem hξu₀, sectorEval_eq_of_const hξu₀ (hg (ξ n) hu₀)]
  · intro u hu hne; rw [Set.indicator_of_notMem]
    exact fun hm ↦ hne <| by
      rw [← hG.mem_boundarySector_iff.mp hm, (hG.mem_sphereFinset_iff).mp hu]
  · exact fun hnot ↦ (hnot hu₀).elim

private lemma distIntegral_ofComplexMeasure_eq_integral [G.LocallyFinite] {hG : G.IsTree}
    {o : V} (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) (n : ℕ)
    {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    distIntegral (ofComplexMeasure hG o μ) n g =
      ∫ᵛ ξ, g ξ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hint : ∀ u ∈ hG.sphereFinset o n,
      μ.Integrable ((hG.boundarySector o u).indicator (fun _ ↦ sectorEval hG o u g)) :=
    fun u _ ↦ (VectorMeasure.integrable_indicator_iff
      (hG.measurableSet_boundarySector o u)).mpr (integrable_const _)
  conv_rhs => rw [eq_finsetSum_indicator_of_sector_const n hg]
  simp only [Finset.sum_apply]
  rw [VectorMeasure.integral_finsetSum (hG.sphereFinset o n) hint, distIntegral]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [VectorMeasure.integral_indicator_const _ (hG.measurableSet_boundarySector o u)]
  simp only [ContinuousLinearMap.mul_apply', ofComplexMeasure_val]

private lemma integrable_of_sector_const [G.LocallyFinite] {hG : G.IsTree} {o : V}
    (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) (n : ℕ) {g : hG.GeodesicRay o → ℂ}
    (hg : ∀ u ∈ hG.sphereFinset o n,
      ∀ ξ₁ ∈ hG.boundarySector o u, ∀ ξ₂ ∈ hG.boundarySector o u, g ξ₁ = g ξ₂) :
    μ.Integrable g := by
  rw [eq_finsetSum_indicator_of_sector_const n hg]
  exact VectorMeasure.Integrable.finsetSum (hG.sphereFinset o n) fun u _ ↦
    (VectorMeasure.integrable_indicator_iff (hG.measurableSet_boundarySector o u)).mpr
      (integrable_const _)

/-- The generalized Poisson transform `K_λ^{(r)}(σ)(x) = ∫ K^{(r)}(x, ξ | λ) dσ(ξ)` mapping
finitely additive boundary distributions `TreeDistribution hG o` to functions `V → ℂ`. -/
noncomputable def poissonTransformDist (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) : TreeDistribution hG o →ₗ[ℂ] (V → ℂ) where
  toFun σ x :=
    distIntegral σ (G.vertexLength o x) (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam)
  map_add' σ τ := by ext x; exact distIntegral_add_dist σ τ _ _
  map_smul' c σ := by ext x; exact distIntegral_smul_dist c σ _ _

theorem poissonTransformDist_def (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V) (lam : ℂ)
    (σ : TreeDistribution hG o) (x : V) :
    poissonTransformDist hG q r o lam σ x =
      distIntegral σ (G.vertexLength o x) (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam) := rfl

@[simp, grind =]
theorem poissonTransformDist_apply (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) (σ : TreeDistribution hG o) (x : V) :
    poissonTransformDist hG q r o lam σ x =
      distIntegral σ (G.vertexLength o x) (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam) := rfl

/-- The generalized Poisson transform of a complex Borel measure `μ` on `∂T`, defined via
`MeasureTheory.VectorMeasure.integral` with the complex multiplication pairing. -/
noncomputable def poissonTransformMeasure (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) : MeasureTheory.ComplexMeasure (hG.GeodesicRay o) →ₗ[ℂ] (V → ℂ) where
  toFun μ x :=
    ∫ᵛ ξ, poissonKernelDeriv hG q r o x ξ lam ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  map_add' μ ν := by
    ext x
    have hint : ∀ η : MeasureTheory.ComplexMeasure (hG.GeodesicRay o),
        η.Integrable (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam) := fun η ↦
      integrable_of_sector_const η (G.vertexLength o x) fun u hu _ h₁ _ h₂ ↦
        poissonKernelDeriv_eq_of_mem_boundarySector hG q r lam
          ((hG.mem_sphereFinset_iff).mp hu).ge h₁ h₂
    exact VectorMeasure.integral_add_vectorMeasure (hint μ) (hint ν)
  map_smul' c μ := by
    ext x
    exact VectorMeasure.integral_smul_vectorMeasure_mul μ c
      (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam)

theorem poissonTransformMeasure_def (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) (x : V) :
    poissonTransformMeasure hG q r o lam μ x =
      ∫ᵛ ξ, poissonKernelDeriv hG q r o x ξ lam
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

@[simp, grind =]
theorem poissonTransformMeasure_apply (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) (x : V) :
    poissonTransformMeasure hG q r o lam μ x =
      ∫ᵛ ξ, poissonKernelDeriv hG q r o x ξ lam
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

/-- For any complex Borel measure `μ` on `∂T`, `poissonTransformMeasure` agrees with
`poissonTransformDist` applied to `ofComplexMeasure hG o μ`. -/
theorem poissonTransformMeasure_eq_dist (hG : G.IsTree) [G.LocallyFinite] (q r : ℕ) (o : V)
    (lam : ℂ) (μ : MeasureTheory.ComplexMeasure (hG.GeodesicRay o)) :
    poissonTransformMeasure hG q r o lam μ =
      poissonTransformDist hG q r o lam (ofComplexMeasure hG o μ) := by
  ext x
  exact (distIntegral_ofComplexMeasure_eq_integral μ (G.vertexLength o x)
    fun _ hu _ h₁ _ h₂ ↦ poissonKernelDeriv_eq_of_mem_boundarySector hG q r lam
      ((hG.mem_sphereFinset_iff).mp hu).ge h₁ h₂).symm

end Distributions

/-! ### Section 2(i)–(ii): Poisson Representation Theorem for `λ`-Polyharmonic Functions -/

section PoissonRepresentation

variable {V : Type*} {G : SimpleGraph V}

private lemma vertexLength_le_add_one_of_adj (hG : G.IsTree) {o x y : V} (hadj : G.Adj x y) :
    G.vertexLength o y ≤ G.vertexLength o x + 1 := by
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
  · rw [hc.vertexLength_eq]
  · rw [hc.vertexLength_eq]; omega

private lemma poissonTransformDist_eq_distIntegral_of_le [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (r : ℕ) {o : V} (x : V) (lam : ℂ)
    (σ : TreeDistribution hG o) {N : ℕ} (hle : G.vertexLength o x ≤ N) :
    poissonTransformDist hG q r o lam σ x =
      distIntegral σ N (fun ξ ↦ poissonKernelDeriv hG q r o x ξ lam) :=
  (distIntegral_eq_of_le hq hreg σ hle fun _ hu _ h₁ _ h₂ ↦
    poissonKernelDeriv_eq_of_mem_boundarySector hG q r lam
      ((hG.mem_sphereFinset_iff).mp hu).ge h₁ h₂).symm

private lemma transitionSub_distIntegral_eq [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (r : ℕ) {o : V} (x : V) (lam : ℂ)
    (σ : TreeDistribution hG o) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (poissonTransformDist hG q r o lam σ) x =
      distIntegral σ (G.vertexLength o x + 1) (fun ξ ↦
        (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
          (fun y ↦ poissonKernelDeriv hG q r o y ξ lam) x) := by
  let N := G.vertexLength o x + 1
  have hx := poissonTransformDist_eq_distIntegral_of_le hG hq hreg r x lam σ (Nat.le_succ _)
  have hy : ∀ y ∈ G.neighborFinset x, poissonTransformDist hG q r o lam σ y =
      distIntegral σ N (fun ξ ↦ poissonKernelDeriv hG q r o y ξ lam) := fun y hy ↦
    poissonTransformDist_eq_distIntegral_of_le hG hq hreg r y lam σ
      (vertexLength_le_add_one_of_adj hG ((SimpleGraph.mem_neighborFinset G x y).mp hy))
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, isotropicTransition_apply]
  rw [Finset.sum_congr rfl hy, hx, ← distIntegral_finsetSum_fun, ← distIntegral_smul_fun,
    ← distIntegral_smul_fun, ← distIntegral_sub_fun]

/-- `(P - λ I) (K_λ^{(0)}(σ)) = 0` for every distribution `σ` and `λ : ℂ`. -/
theorem transitionSub_poissonTransformDist_zero [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (lam : ℂ)
    (σ : TreeDistribution hG o) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (poissonTransformDist hG q 0 o lam σ) = 0 := by
  ext x; rw [transitionSub_distIntegral_eq hG hq hreg 0 x lam σ]
  simp_rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    poissonKernelDeriv_zero, isotropicTransition_poissonKernel hG hq hreg, Pi.smul_apply, sub_self]
  simp [distIntegral, sectorEval]

/-- Leibniz step for generalized Poisson transforms:
`(P - λ I) (K_λ^{(r+1)}(σ)) = (r + 1) K_λ^{(r)}(σ)` for `λ ∉ l2Spectrum q`. -/
theorem transitionSub_poissonTransformDist [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (r : ℕ) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (σ : TreeDistribution hG o) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (poissonTransformDist hG q (r + 1) o lam σ) =
      (r + 1 : ℂ) • poissonTransformDist hG q r o lam σ := by
  ext x; rw [transitionSub_distIntegral_eq hG hq hreg (r + 1) x lam σ, Pi.smul_apply, smul_eq_mul,
    poissonTransformDist_eq_distIntegral_of_le hG hq hreg r x lam σ (Nat.le_succ _),
    ← distIntegral_smul_fun]
  congr 1; ext ξ
  rw [transitionSub_poissonKernelDeriv hG hq hreg r o ξ hlam, Pi.smul_apply, smul_eq_mul]

/-- Iterated action of `P - λ I` on `poissonTransformDist`: `((P - λ I)^m)(K_λ^{(r)}(σ))` equals
`(r.descFactorial m) K_λ^{(r-m)}(σ)` for `m ≤ r`, and `0` for `r < m`. -/
theorem transitionSub_pow_poissonTransformDist [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (m r : ℕ) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (σ : TreeDistribution hG o) :
    ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m)
        (poissonTransformDist hG q r o lam σ) =
      if m ≤ r then (Nat.descFactorial r m : ℂ) • poissonTransformDist hG q (r - m) o lam σ
      else 0 := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih r]
    by_cases hmr : m + 1 ≤ r
    · have hm : m ≤ r := by omega
      simp only [hm, hmr, ↓reduceIte, map_smul]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ r - m)
      have hrm : r - m = k + 1 := by omega
      have hcast : (k : ℂ) + 1 = ((r - m : ℕ) : ℂ) := by exact_mod_cast hrm.symm
      rw [hrm, transitionSub_poissonTransformDist hG hq hreg k o hlam σ, smul_smul,
        show r - (m + 1) = k by omega, hcast, mul_comm, ← Nat.cast_mul,
        ← Nat.descFactorial_succ]
    · simp only [hmr, ↓reduceIte]
      by_cases hm : m ≤ r
      · obtain rfl : r = m := by omega
        simp [transitionSub_poissonTransformDist_zero hG hq hreg o lam σ]
      · simp [hm]

private lemma poissonTransformDist_zero_eval_root [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (lam : ℂ)
    (σ : TreeDistribution hG o) : poissonTransformDist hG q 0 o lam σ o = σ.val o := by
  rw [poissonTransformDist_apply, distIntegral, vertexLength_self G o, hG.sphereFinset_zero,
    Finset.sum_singleton, sectorEval_eq_of_const
      (boundarySector_nonempty_of_regular hG hq hreg o o).some_mem (fun _ _ _ _ ↦ by simp)]
  simp

private lemma poissonTransformDist_zero_parent_jump [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (lam : ℂ)
    (σ : TreeDistribution hG o) {x : V} (hx : x ≠ o) :
    poissonTransformDist hG q 0 o lam σ x -
        (outerRoot q lam)⁻¹ * poissonTransformDist hG q 0 o lam σ (hG.treeParent o x) =
      (outerRoot q lam ^ (G.vertexLength o x : ℤ) -
        outerRoot q lam ^ ((G.vertexLength o x : ℤ) - 2)) * σ.val x := by
  classical
  have hp_eq : poissonTransformDist hG q 0 o lam σ (hG.treeParent o x) =
      distIntegral σ (G.vertexLength o x)
        (fun ξ ↦ poissonKernel hG q o (hG.treeParent o x) ξ lam) := by
    have := hG.vertexLength_treeParent_add_one hx
    simpa only [poissonKernelDeriv_zero] using poissonTransformDist_eq_distIntegral_of_le
      hG hq hreg 0 (hG.treeParent o x) lam σ (by omega)
  rw [poissonTransformDist_apply, hp_eq]
  simp only [poissonKernelDeriv_zero]
  rw [← distIntegral_smul_fun, ← distIntegral_sub_fun]
  simp_rw [poissonKernel_sub_inv_mul_treeParent hG hq o hx _ lam]
  rw [distIntegral, Finset.sum_eq_single x]
  · have hne := boundarySector_nonempty_of_regular hG hq hreg o x
    rw [sectorEval_eq_of_const hne.some_mem (fun _ h₁ _ h₂ ↦ by simp [h₁, h₂])]
    simp only [hne.some_mem, ↓reduceIte]
  · intro u hu hne
    have hne_u := boundarySector_nonempty_of_regular hG hq hreg o u
    have hnot : ∀ ξ ∈ hG.boundarySector o u, ξ ∉ hG.boundarySector o x :=
      fun ξ hm hxm ↦ hne (by
        rw [← hG.mem_boundarySector_iff.mp hm, (hG.mem_sphereFinset_iff).mp hu,
          hG.mem_boundarySector_iff.mp hxm])
    rw [sectorEval_eq_of_const hne_u.some_mem
      (fun _ h₁ _ h₂ ↦ by simp [hnot _ h₁, hnot _ h₂])]
    simp [hnot _ hne_u.some_mem]
  · exact fun hnot ↦ (hnot ((hG.mem_sphereFinset_iff).mpr rfl)).elim

private lemma outerRoot_jump_ne_zero {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (k : ℤ) :
    outerRoot q lam ^ k - outerRoot q lam ^ (k - 2) ≠ 0 := by
  have hζ0 : outerRoot q lam ≠ 0 := outerRoot_ne_zero hq lam
  have h2 : outerRoot q lam ^ (2 : ℤ) = outerRoot q lam ^ 2 := rfl
  rw [show outerRoot q lam ^ k - outerRoot q lam ^ (k - 2) =
      outerRoot q lam ^ (k - 2) * (outerRoot q lam ^ 2 - 1) by
    conv_lhs => lhs; rw [show k = (k - 2) + (2 : ℤ) by ring, zpow_add₀ hζ0, h2]
    rw [mul_sub, mul_one]]
  exact mul_ne_zero (zpow_ne_zero _ hζ0) (sub_ne_zero.mpr (outerRoot_sq_ne_one hq hlam))

/-- Order-1 (`λ`-eigenfunction) Poisson representation theorem: for `λ ∉ l2Spectrum q`, every
`λ`-eigenfunction `h` of `P` has a unique representation `h = K_λ^{(0)}(σ)` with
`σ : TreeDistribution hG o`. -/
theorem existsUnique_dist_of_eigenfunction [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {h : V → ℂ}
    (hh : (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) h = 0) :
    ∃! σ : TreeDistribution hG o, h = poissonTransformDist hG q 0 o lam σ := by
  classical
  let ζ := outerRoot q lam
  have hζ0 : ζ ≠ 0 := outerRoot_ne_zero hq lam
  let D : ℕ → ℂ := fun k ↦ ζ ^ (k : ℤ) - ζ ^ ((k : ℤ) - 2)
  have hD_ne : ∀ k : ℕ, D k ≠ 0 := fun k ↦ outerRoot_jump_ne_zero hq hlam k
  let val : V → ℂ := fun u ↦
    if u = o then h o else (h u - ζ⁻¹ * h (hG.treeParent o u)) / D (G.vertexLength o u)
  have hsum_eig : ∀ u : V,
      ∑ w ∈ G.neighborFinset u, h w = (ζ + (q : ℂ) * ζ⁻¹) * h u := fun u ↦ by
    have hu := congrFun hh u
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, isotropicTransition_apply, Pi.zero_apply] at hu
    have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
    rw [← one_mul (∑ w ∈ G.neighborFinset u, h w), ← mul_inv_cancel₀ hq1, mul_assoc,
      sub_eq_zero.mp hu, ← outerRoot_add_div hq lam, ← mul_assoc, mul_div_cancel₀ _ hq1,
      div_eq_mul_inv]
  have hadd_children : ∀ u : V, ∑ v ∈ hG.childrenFinset o u, val v = val u := fun u ↦ by
    have hcv : ∀ v ∈ hG.childrenFinset o u,
        val v = (h v - ζ⁻¹ * h u) / D (G.vertexLength o u + 1) := fun v hv ↦ by
      have hc := (IsTree.mem_childrenFinset_iff hG).mp hv
      simp [val, hc.ne_root, hG.isAncestor_treeParent_of_isChild hc, hc.vertexLength_eq]
    rw [Finset.sum_congr rfl hcv, ← Finset.sum_div, Finset.sum_sub_distrib]
    by_cases hu : u = o
    · rw [hu]
      have hch : hG.childrenFinset o o = G.neighborFinset o := by
        ext v; simp [IsTree.mem_childrenFinset_iff, IsTree.isChild_def]
      have hD1 : D 1 = ζ - ζ⁻¹ := by simp [D, show (1 : ℤ) - 2 = -1 by ring]
      rw [hch, hsum_eig o, ← hch, Finset.sum_const, hG.card_childrenFinset_root hreg o,
        nsmul_eq_mul, vertexLength_self G o, zero_add, hD1, show val o = h o by simp [val]]
      push_cast
      rw [show (ζ + (q : ℂ) * ζ⁻¹) * h o - ((q : ℂ) + 1) * (ζ⁻¹ * h o) =
          (ζ - ζ⁻¹) * h o by ring, mul_div_cancel_left₀ _ (by simpa [hD1] using hD_ne 1)]
    · have hp_not : hG.treeParent o u ∉ hG.childrenFinset o u := by
        rw [IsTree.mem_childrenFinset_iff]; intro hc
        have := hc.vertexLength_eq; have := hG.vertexLength_treeParent_add_one hu; omega
      have hnb : insert (hG.treeParent o u) (hG.childrenFinset o u) = G.neighborFinset u := by
        ext v; simp only [Finset.mem_insert, IsTree.mem_childrenFinset_iff,
          SimpleGraph.mem_neighborFinset, hG.adj_iff_isChild_or_isChild (o := o),
          ← hG.treeParent_eq_iff hu]; tauto
      have hsum_nb := hsum_eig u
      rw [← hnb, Finset.sum_insert hp_not] at hsum_nb
      have hD_step : D (G.vertexLength o u + 1) = ζ * D (G.vertexLength o u) := by
        dsimp only [D]
        rw [Nat.cast_add_one, add_comm (G.vertexLength o u : ℤ) 1, show (1 : ℤ) +
          (G.vertexLength o u : ℤ) - 2 = 1 + ((G.vertexLength o u : ℤ) - 2) by ring,
          zpow_add₀ hζ0, zpow_add₀ hζ0, zpow_one, mul_sub]
      rw [eq_sub_of_add_eq' hsum_nb, Finset.sum_const,
        hG.card_childrenFinset_ne_root hreg o hu, nsmul_eq_mul, hD_step,
        show val u = (h u - ζ⁻¹ * h (hG.treeParent o u)) / D (G.vertexLength o u) by
          simp [val, hu],
        show (ζ + (q : ℂ) * ζ⁻¹) * h u - h (hG.treeParent o u) -
          (q : ℂ) * (ζ⁻¹ * h u) = ζ * (h u - ζ⁻¹ * h (hG.treeParent o u)) by
          rw [mul_sub, mul_inv_cancel_left₀ hζ0]; ring,
        mul_div_mul_left _ _ hζ0]
  let σ₀ : TreeDistribution hG o := ⟨val, hadd_children⟩
  have hval_ne : ∀ u, u ≠ o →
      σ₀.val u = (h u - ζ⁻¹ * h (hG.treeParent o u)) / D (G.vertexLength o u) :=
    fun u hu ↦ by
      change (if u = o then _ else _) = _
      rw [ite_eq_right_iff]; exact fun h ↦ (hu h).elim
  refine ⟨σ₀, ?_, fun τ hτ ↦ ?_⟩
  · ext x
    induction hn : G.vertexLength o x using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      by_cases hx : x = o
      · rw [hx, poissonTransformDist_zero_eval_root hG hq hreg]; simp [σ₀, val]
      · have hjump := poissonTransformDist_zero_parent_jump hG hq hreg o lam σ₀ hx
        have hp := ih (G.vertexLength o (hG.treeParent o x))
          (by have := hG.vertexLength_treeParent_add_one hx; omega) (hG.treeParent o x) rfl
        change _ = D (G.vertexLength o x) * σ₀.val x at hjump
        rw [hval_ne x hx, mul_div_cancel₀ _ (hD_ne _), ← hp] at hjump
        exact (sub_left_inj.mp hjump).symm
  · ext u
    by_cases hu : u = o
    · rw [hu, ← poissonTransformDist_zero_eval_root hG hq hreg o lam τ, ← hτ]
      simp [σ₀, val]
    · have hjump := poissonTransformDist_zero_parent_jump hG hq hreg o lam τ hu
      rw [← hτ] at hjump; change _ = D (G.vertexLength o u) * τ.val u at hjump
      rw [hval_ne u hu]
      exact eq_div_of_mul_eq (hD_ne _) ((mul_comm _ _).trans hjump.symm)

/-- Uniqueness of the `(σ₀, ..., σ_{n-1})` tuple in the generalized Poisson representation of a
`λ`-polyharmonic function of order `n`. -/
theorem polyharmonic_dist_unique [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    {n : ℕ} {σ₁ σ₂ : Fin n → TreeDistribution hG o}
    (heq : ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ₁ r) =
      ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ₂ r)) :
    σ₁ = σ₂ := by
  suffices hzero : ∀ (m : ℕ) (σ : Fin m → TreeDistribution hG o),
      ∑ r : Fin m, poissonTransformDist hG q r.1 o lam (σ r) = 0 → σ = 0 by
    have hdiff : ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ₁ r - σ₂ r) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact heq
    ext r u; exact sub_eq_zero.mp (congrArg (fun f ↦ (f r).val u) (hzero n _ hdiff))
  intro m
  induction m with
  | zero => intro σ _; exact Subsingleton.elim _ _
  | succ m ih =>
    intro σ hsum
    have hpow := congrArg
      ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m) hsum
    rw [map_sum, map_zero] at hpow
    have hcollapse : ∀ r : Fin (m + 1),
        ((isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) ^ m)
          (poissonTransformDist hG q r.1 o lam (σ r)) =
        if r = Fin.last m then
          (m.factorial : ℂ) • poissonTransformDist hG q 0 o lam (σ (Fin.last m))
        else 0 := fun r ↦ by
      rw [transitionSub_pow_poissonTransformDist hG hq hreg m r.1 o hlam (σ r)]
      by_cases hlast : r = Fin.last m
      · subst hlast; simp [Nat.descFactorial_self]
      · have : r.1 ≠ m := fun h ↦ hlast (Fin.ext h)
        simp [show ¬ (m ≤ r.1) by have := r.2; omega, hlast]
    simp only [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpow
    have hlast_zero := smul_eq_zero.mp hpow |>.resolve_left
      (by exact_mod_cast (Nat.factorial_pos m).ne')
    have hσ_last : σ (Fin.last m) = 0 := by
      obtain ⟨_, _, huniq⟩ := existsUnique_dist_of_eigenfunction hG hq hreg o hlam
        (by simp : (isotropicTransition G q -
          lam • (LinearMap.id : Module.End ℂ (V → ℂ))) (0 : V → ℂ) = 0)
      exact (huniq (σ (Fin.last m)) hlast_zero.symm).trans (huniq 0 (by simp)).symm
    have hσ_init := ih (fun r ↦ σ r.castSucc) (by
      rw [Fin.sum_univ_castSucc, hσ_last, map_zero, add_zero] at hsum; exact hsum)
    ext r u
    induction r using Fin.lastCases with
    | cast j =>
      simpa using congrArg (fun f : Fin m → TreeDistribution hG o ↦ (f j).val u) hσ_init
    | last => simp [hσ_last]

private lemma transitionSub_rightInv_sum [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (m : ℕ) (τ : Fin m → TreeDistribution hG o) :
    (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ)))
        (∑ r : Fin m, ((r.1 + 1 : ℂ))⁻¹ •
          poissonTransformDist hG q (r.1 + 1) o lam (τ r)) =
      ∑ r : Fin m, poissonTransformDist hG q r.1 o lam (τ r) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, transitionSub_poissonTransformDist hG hq hreg r.1 o hlam (τ r), smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero r.1), one_smul]

/-- Characterization of `λ`-polyharmonic functions of order `n`: for `λ ∉ l2Spectrum q`, `h` is
`λ`-polyharmonic of order `n` iff it admits a (unique) generalized Poisson representation
`h = ∑ r : Fin n, K_λ^{(r)}(σ_r)`. -/
theorem isPolyharmonicOfOrder_iff_exists_poissonTransformDist [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (n : ℕ) (h : V → ℂ) :
    IsPolyharmonicOfOrder G q lam n h ↔
      ∃ σ : Fin n → TreeDistribution hG o,
        h = ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ r) := by
  constructor
  · induction n generalizing h with
    | zero => intro hh; rw [isPolyharmonicOfOrder_zero] at hh; exact ⟨Fin.elim0, by simp [hh]⟩
    | succ m ih =>
      intro hh
      let g := (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) h
      obtain ⟨τ, hτ⟩ := ih g (by
        rw [isPolyharmonicOfOrder_def, ← mul_apply_eq_comp, ← pow_succ]; exact hh)
      let h₀ :=
        ∑ r : Fin m, ((r.1 + 1 : ℂ))⁻¹ • poissonTransformDist hG q (r.1 + 1) o lam (τ r)
      have hh₀ : (isotropicTransition G q -
          lam • (LinearMap.id : Module.End ℂ (V → ℂ))) h₀ = g :=
        (transitionSub_rightInv_sum hG hq hreg o hlam m τ).trans hτ.symm
      obtain ⟨σ₀, hσ₀, _⟩ := existsUnique_dist_of_eigenfunction hG hq hreg o hlam
        (show (isotropicTransition G q -
          lam • (LinearMap.id : Module.End ℂ (V → ℂ))) (h - h₀) = 0 by
          rw [map_sub, hh₀, sub_self])
      refine ⟨Fin.cons σ₀ (fun r ↦ ((r.1 + 1 : ℂ))⁻¹ • τ r), ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, Fin.cons_succ, Fin.val_succ, map_smul, ← hσ₀]
      change h = (h - h₀) + h₀; abel
  · rintro ⟨σ, rfl⟩
    rw [isPolyharmonicOfOrder_def, map_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [transitionSub_pow_poissonTransformDist hG hq hreg n r.1 o hlam (σ r)]
      simp [show ¬ (n ≤ r.1) by omega]

/-- Existence and uniqueness of the order-`n` generalized Poisson representation for every
`λ`-polyharmonic function of order `n`. -/
theorem existsUnique_dist_of_isPolyharmonicOfOrder [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (n : ℕ) {h : V → ℂ}
    (hh : IsPolyharmonicOfOrder G q lam n h) :
    ∃! σ : Fin n → TreeDistribution hG o,
      h = ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ r) :=
  let ⟨σ, hσ⟩ :=
    (isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam n h).mp hh
  ⟨σ, hσ,
    fun _ hτ ↦ (polyharmonic_dist_unique hG hq hreg o hlam (hσ.symm.trans hτ)).symm⟩

/-- Exact-order converse: if `h = ∑ r : Fin (n + 1), K_λ^{(r)}(σ_r)` with `σ_n ≠ 0`, then `h` is
`λ`-polyharmonic of order `n + 1` and not of order `n`. -/
theorem isPolyharmonicOfOrder_succ_and_not_of_last_ne_zero [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {n : ℕ} {σ : Fin (n + 1) → TreeDistribution hG o}
    (hlast : σ (Fin.last n) ≠ 0) :
    IsPolyharmonicOfOrder G q lam (n + 1)
        (∑ r : Fin (n + 1), poissonTransformDist hG q r.1 o lam (σ r)) ∧
      ¬ IsPolyharmonicOfOrder G q lam n
        (∑ r : Fin (n + 1), poissonTransformDist hG q r.1 o lam (σ r)) := by
  refine ⟨(isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam (n + 1) _).mpr
    ⟨σ, rfl⟩, fun hn ↦ ?_⟩
  obtain ⟨τ, hτ⟩ :=
    (isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam n _).mp hn
  let τ' : Fin (n + 1) → TreeDistribution hG o := Fin.snoc τ 0
  have heq : ∑ r : Fin (n + 1), poissonTransformDist hG q r.1 o lam (σ r) =
      ∑ r : Fin (n + 1), poissonTransformDist hG q r.1 o lam (τ' r) := by
    rw [hτ, Fin.sum_univ_castSucc]; simp [τ']
  exact hlast (by
    simpa [τ'] using congrFun (polyharmonic_dist_unique hG hq hreg o hlam heq) (Fin.last n))

/-- Horospherical polynomial Poisson transform `∫ K(x, ξ | λ) hor(x, ξ)^k dσ(ξ)` of a boundary
distribution. -/
noncomputable def horPoissonTransformDist (hG : G.IsTree) [G.LocallyFinite] (q k : ℕ) (o : V)
    (lam : ℂ) : TreeDistribution hG o →ₗ[ℂ] (V → ℂ) where
  toFun σ x := distIntegral σ (G.vertexLength o x)
    (fun ξ ↦ poissonKernel hG q o x ξ lam * (hG.horIndex o x ξ : ℂ) ^ k)
  map_add' σ τ := by ext x; exact distIntegral_add_dist σ τ _ _
  map_smul' c σ := by ext x; exact distIntegral_smul_dist c σ _ _

theorem horPoissonTransformDist_def (hG : G.IsTree) [G.LocallyFinite] (q k : ℕ) (o : V)
    (lam : ℂ) (σ : TreeDistribution hG o) (x : V) :
    horPoissonTransformDist hG q k o lam σ x = distIntegral σ (G.vertexLength o x)
      (fun ξ ↦ poissonKernel hG q o x ξ lam * (hG.horIndex o x ξ : ℂ) ^ k) := rfl

@[simp, grind =]
theorem horPoissonTransformDist_apply (hG : G.IsTree) [G.LocallyFinite] (q k : ℕ) (o : V)
    (lam : ℂ) (σ : TreeDistribution hG o) (x : V) :
    horPoissonTransformDist hG q k o lam σ x = distIntegral σ (G.vertexLength o x)
      (fun ξ ↦ poissonKernel hG q o x ξ lam * (hG.horIndex o x ξ : ℂ) ^ k) := rfl

@[simp]
theorem horPoissonTransformDist_zero (hG : G.IsTree) [G.LocallyFinite] (q : ℕ) (o : V)
    (lam : ℂ) :
    horPoissonTransformDist hG q 0 o lam = poissonTransformDist hG q 0 o lam := by
  ext σ x; simp

/-- For `1 ≤ r` and `λ ∉ l2Spectrum q`, `K_λ^{(r)}(σ)` expands as a linear combination of
horospherical polynomial transforms `horPoissonTransformDist` with coefficients `kernelCoeff`. -/
theorem poissonTransformDist_eq_sum_hor [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q)
    {r : ℕ} (hr : 1 ≤ r) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (σ : TreeDistribution hG o) :
    poissonTransformDist hG q r o lam σ =
      ∑ k ∈ Finset.Icc 1 r,
        kernelCoeff q k r lam • horPoissonTransformDist hG q k o lam σ := by
  ext x
  simp only [poissonTransformDist_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    horPoissonTransformDist_apply, ← distIntegral_smul_fun, ← distIntegral_finsetSum_fun]
  congr 1; ext ξ
  rw [poissonKernelDeriv_eq_sum hG hq hr o x ξ hlam, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Upper-triangular transformed distributions `σ̄_k = ∑_{r=k}^{n-1} a_{k,r}(λ) σ_r` for
`1 ≤ k < n`, with `σ̄_0 = σ_0`. -/
noncomputable def sigmaBar [G.LocallyFinite] {hG : G.IsTree} {o : V} (q n : ℕ) (lam : ℂ)
    (σ : Fin n → TreeDistribution hG o) (k : Fin n) : TreeDistribution hG o :=
  if k.1 = 0 then σ k
  else ∑ r : Fin n, if k ≤ r then kernelCoeff q k.1 r.1 lam • σ r else 0

theorem sigmaBar_def [G.LocallyFinite] {hG : G.IsTree} {o : V} (q n : ℕ) (lam : ℂ)
    (σ : Fin n → TreeDistribution hG o) (k : Fin n) :
    sigmaBar q n lam σ k = if k.1 = 0 then σ k
      else ∑ r : Fin n, if k ≤ r then kernelCoeff q k.1 r.1 lam • σ r else 0 := rfl

@[simp]
theorem sigmaBar_zero [G.LocallyFinite] {hG : G.IsTree} {o : V} (q m : ℕ) (lam : ℂ)
    (σ : Fin (m + 1) → TreeDistribution hG o) :
    sigmaBar q (m + 1) lam σ 0 = σ 0 := by simp [sigmaBar_def]

theorem sigmaBar_of_pos [G.LocallyFinite] {hG : G.IsTree} {o : V} (q n : ℕ) (lam : ℂ)
    (σ : Fin n → TreeDistribution hG o) {k : Fin n} (hk : 1 ≤ k.1) :
    sigmaBar q n lam σ k =
      ∑ r : Fin n, if k ≤ r then kernelCoeff q k.1 r.1 lam • σ r else 0 := by
  simp [sigmaBar_def, show k.1 ≠ 0 by omega]

/-- Change of basis between the derivative Poisson representation and the horospherical
polynomial Poisson representation. -/
theorem sum_poissonTransformDist_eq_sum_hor [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (o : V) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) (n : ℕ)
    (σ : Fin n → TreeDistribution hG o) :
    ∑ r : Fin n, poissonTransformDist hG q r.1 o lam (σ r) =
      ∑ k : Fin n, horPoissonTransformDist hG q k.1 o lam (sigmaBar q n lam σ k) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, sigmaBar_zero, horPoissonTransformDist_zero, Fin.val_succ]
    congr 1
    have hexp : ∀ r : Fin m, poissonTransformDist hG q (r.1 + 1) o lam (σ r.succ) =
        ∑ k : Fin m, if k ≤ r then
          horPoissonTransformDist hG q (k.1 + 1) o lam
            (kernelCoeff q (k.1 + 1) (r.1 + 1) lam • σ r.succ) else 0 := fun r ↦ by
      rw [poissonTransformDist_eq_sum_hor hG hq (Nat.succ_pos r.1) o hlam]
      have hsub : Finset.Icc 1 (r.1 + 1) =
          (Finset.univ.filter (fun k : Fin m ↦ k ≤ r)).image (fun k : Fin m ↦ k.1 + 1) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have := r.2
        refine ⟨fun ⟨ha1, har⟩ ↦ ⟨⟨a - 1, by omega⟩,
            Fin.le_def.mpr (Nat.sub_le_of_le_add har), Nat.sub_add_cancel ha1⟩,
          fun ⟨k, hkr, hk⟩ ↦ ⟨by omega, hk ▸ Nat.succ_le_succ (Fin.le_def.mp hkr)⟩⟩
      rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega)), Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [map_smul]
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : ¬ (k.succ ≤ 0) := by change ¬ (k.1 + 1 ≤ 0); omega
    rw [sigmaBar_of_pos q (m + 1) lam σ (by simp), Fin.sum_univ_succ]
    simp only [hk0, ↓reduceIte, zero_add, Fin.succ_le_succ_iff, Fin.val_succ, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Uniqueness of the horospherical polynomial representation: for `λ ∉ l2Spectrum q`,
`∑ k, horPoissonTransformDist hG q k.1 o lam (τ k)` determines `τ` uniquely. -/
theorem horPoissonTransformDist_sum_injective [G.LocallyFinite] (hG : G.IsTree) {q : ℕ}
    (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (n : ℕ) {τ₁ τ₂ : Fin n → TreeDistribution hG o}
    (heq : ∑ k : Fin n, horPoissonTransformDist hG q k.1 o lam (τ₁ k) =
      ∑ k : Fin n, horPoissonTransformDist hG q k.1 o lam (τ₂ k)) :
    τ₁ = τ₂ := by
  suffices hzero : ∀ τ : Fin n → TreeDistribution hG o,
      ∑ k : Fin n, horPoissonTransformDist hG q k.1 o lam (τ k) = 0 → τ = 0 by
    have hdiff : ∑ k : Fin n, horPoissonTransformDist hG q k.1 o lam (τ₁ k - τ₂ k) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact heq
    ext k u; exact sub_eq_zero.mp (congrArg (fun f ↦ (f k).val u) (hzero _ hdiff))
  intro τ hsum
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    let A : Matrix (Fin m) (Fin m) ℂ := kernelCoeffMatrix q (m + 1) lam
    have hmul : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A (isUnit_det_kernelCoeffMatrix hq hlam (m + 1))
    let σ : Fin (m + 1) → TreeDistribution hG o :=
      Fin.cons (τ 0) fun j : Fin m ↦ ∑ i : Fin m, A⁻¹ j i • τ i.succ
    have hbar : sigmaBar q (m + 1) lam σ = τ := by
      ext k u
      induction k using Fin.cases with
      | zero => simp [σ]
      | succ i =>
        have hi0 : ¬ (i.succ ≤ 0) := by change ¬ (i.1 + 1 ≤ 0); omega
        rw [sigmaBar_of_pos q (m + 1) lam σ (by simp), Fin.sum_univ_succ]
        simp only [hi0, ↓reduceIte, zero_add, Fin.succ_le_succ_iff, Fin.val_succ,
          TreeDistribution.finsetSum_val]
        have hterm : ∀ j : Fin m,
            (if i ≤ j then kernelCoeff q (i.1 + 1) (j.1 + 1) lam • σ j.succ else 0).val u =
              ∑ l : Fin m, (A i j * A⁻¹ j l) * (τ l.succ).val u := fun j ↦ by
          by_cases hij : i ≤ j
          · simp only [hij, ↓reduceIte, TreeDistribution.smul_val,
              ← kernelCoeffMatrix_apply q (m + 1) lam i j, σ, Fin.cons_succ,
              TreeDistribution.finsetSum_val, Finset.mul_sum, mul_assoc]; rfl
          · simp only [hij, ↓reduceIte, TreeDistribution.zero_val]
            have hA0 : A i j = 0 := (kernelCoeffMatrix_apply q (m + 1) lam i j).trans
              (kernelCoeff_eq_zero_of_lt q (by omega) lam)
            simp [hA0]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
        simp_rw [← Finset.sum_mul,
          show ∀ l, ∑ j : Fin m, A i j * A⁻¹ j l = (1 : Matrix (Fin m) (Fin m) ℂ) i l from
            fun l ↦ congrFun (congrFun hmul i) l, Matrix.one_apply]
        simp
    have hσ0 : σ = 0 := polyharmonic_dist_unique hG hq hreg o hlam <| by
      rw [sum_poissonTransformDist_eq_sum_hor hG hq o hlam (m + 1) σ, hbar, hsum]; simp
    rw [← hbar, hσ0]; ext k u; dsimp only [sigmaBar]; split_ifs <;> simp

end PoissonRepresentation

/-! ### Corollary 2.2: Operator-Norm Estimates and Strict-Inequality Witness -/

section Corollary22

variable {V : Type*} {G : SimpleGraph V}

/-- The total-variation norm `‖μ‖ = |μ|(X)` of a complex Borel measure `μ` on `X`. -/
noncomputable def totalVariationNorm {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.ComplexMeasure X) : ℝ := μ.variation.real Set.univ

theorem totalVariationNorm_def {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.ComplexMeasure X) :
    totalVariationNorm μ = μ.variation.real Set.univ := rfl

theorem totalVariationNorm_nonneg {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.ComplexMeasure X) : 0 ≤ totalVariationNorm μ := measureReal_nonneg

theorem totalVariationNorm_add_le {X : Type*} [MeasurableSpace X]
    (μ ν : MeasureTheory.ComplexMeasure X) :
    totalVariationNorm (μ + ν) ≤ totalVariationNorm μ + totalVariationNorm ν := by
  simp only [totalVariationNorm_def, measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← add_apply]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (VectorMeasure.variation_add_le Set.univ)

theorem totalVariationNorm_smul {X : Type*} [MeasurableSpace X] (c : ℂ)
    (μ : MeasureTheory.ComplexMeasure X) :
    totalVariationNorm (c • μ) = ‖c‖ * totalVariationNorm μ := by
  rw [totalVariationNorm_def, VectorMeasure.variation_smul, measureReal_def, smul_apply,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, coe_nnNorm, ← measureReal_def,
    ← totalVariationNorm_def]

private lemma totalVariationNorm_sum_le {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → MeasureTheory.ComplexMeasure X) :
    totalVariationNorm (∑ i ∈ s, μ i) ≤ ∑ i ∈ s, totalVariationNorm (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalVariationNorm_def]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (totalVariationNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sqrt_sum_row_sq_le_opNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (i : Fin m)
    (S : Finset (Fin m)) :
    Real.sqrt (∑ j ∈ S, ‖M i j‖ ^ 2) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  set T := M.toEuclideanLin.toContinuousLinearMap
  set r : ℝ := Real.sqrt (∑ j ∈ S, ‖M i j‖ ^ 2)
  by_cases hr0 : r = 0
  · rw [hr0]; exact norm_nonneg T
  have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
  let v : EuclideanSpace ℂ (Fin m) :=
    (WithLp.equiv 2 (Fin m → ℂ)).symm fun j ↦ if j ∈ S then starRingEnd ℂ (M i j) else 0
  have hv_norm : ‖v‖ = r := by
    rw [EuclideanSpace.norm_eq]; congr 1
    simp_rw [show ∀ j : Fin m, ‖v j‖ ^ 2 = if j ∈ S then ‖M i j‖ ^ 2 else 0 from
      fun j ↦ by
        change ‖if j ∈ S then starRingEnd ℂ (M i j) else 0‖ ^ 2 = _
        by_cases hj : j ∈ S <;> simp [hj], Finset.sum_ite_mem, Finset.univ_inter]
  have hTi_val : (T v) i = ∑ j ∈ S, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    change (M.mulVec fun j ↦ if j ∈ S then starRingEnd ℂ (M i j) else 0) i = _
    rw [Matrix.mulVec, dotProduct]
    simp_rw [show ∀ j : Fin m, M i j * (if j ∈ S then starRingEnd ℂ (M i j) else 0) =
        if j ∈ S then ((‖M i j‖ ^ 2 : ℝ) : ℂ) else 0 from fun j ↦ by
      by_cases hj : j ∈ S <;> simp [hj, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      Finset.sum_ite_mem, Finset.univ_inter]
  have hTi_norm : r ^ 2 ≤ ‖T v‖ := by
    have h1 := PiLp.norm_apply_le (T v) i
    rwa [hTi_val, ← Complex.ofReal_sum, Complex.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  nlinarith [hv_norm ▸ T.le_opNorm v]

private lemma sqrt_sum_col_sq_le_opNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (j : Fin m)
    (S : Finset (Fin m)) :
    Real.sqrt (∑ i ∈ S, ‖M i j‖ ^ 2) ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  set T := M.toEuclideanLin.toContinuousLinearMap
  let e : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single j (1 : ℂ)
  have hTe : ∀ i : Fin m, (T e) i = M i j := fun i ↦ by
    change (M.mulVec (EuclideanSpace.single j (1 : ℂ))) i = M i j
    rw [Matrix.mulVec, dotProduct]
    simp_rw [show ∀ l : Fin m, M i l * (EuclideanSpace.single j (1 : ℂ) : Fin m → ℂ) l =
        if l = j then M i j else 0 from fun l ↦ by
      by_cases hl : l = j <;> simp [hl, PiLp.single_apply]]
    simp
  have hS_le : Real.sqrt (∑ i ∈ S, ‖M i j‖ ^ 2) ≤ ‖T e‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt <| (Finset.sum_congr rfl fun i _ ↦ by rw [hTe i]).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
  exact hS_le.trans ((T.le_opNorm e).trans_eq (by simp [e]))

/-- Operator-norm Cauchy–Schwarz bound on the transformed boundary measures:
`‖σ̄_k‖ ≤ ‖A_{n-1}(λ)‖ (∑_{r=k}^{n-1} ‖σ_r‖^2)^{1/2}` for `1 ≤ k < n`. -/
theorem norm_sigmaBar_le (hG : G.IsTree) (q n : ℕ) (o : V) (lam : ℂ)
    (σ : Fin n → MeasureTheory.ComplexMeasure (hG.GeodesicRay o))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    totalVariationNorm
        (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
          kernelCoeff q k r.1 lam • σ r) ≤
      ‖(kernelCoeffMatrix q n lam).toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
          totalVariationNorm (σ r) ^ 2) := by
  rcases n with _ | m; · omega
  let S := Finset.univ.filter (fun r : Fin (m + 1) ↦ k ≤ r.1)
  have htri : totalVariationNorm (∑ r ∈ S, kernelCoeff q k r.1 lam • σ r) ≤
      ∑ r ∈ S, ‖kernelCoeff q k r.1 lam‖ * totalVariationNorm (σ r) :=
    (totalVariationNorm_sum_le S _).trans
      (Finset.sum_le_sum fun r _ ↦ (totalVariationNorm_smul _ _).le)
  have hcs_sqrt : ∑ r ∈ S, ‖kernelCoeff q k r.1 lam‖ * totalVariationNorm (σ r) ≤
      Real.sqrt (∑ r ∈ S, ‖kernelCoeff q k r.1 lam‖ ^ 2) *
        Real.sqrt (∑ r ∈ S, totalVariationNorm (σ r) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
  let i₀ : Fin m := ⟨k - 1, by omega⟩
  let Tcols : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ k ≤ j.1 + 1
  have hsum_eq : ∑ r ∈ S, ‖kernelCoeff q k r.1 lam‖ ^ 2 =
      ∑ j ∈ Tcols, ‖kernelCoeffMatrix q (m + 1) lam i₀ j‖ ^ 2 := by
    simp only [S, Tcols, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
      show ¬(k ≤ 0) by omega, ↓reduceIte, zero_add, Fin.val_succ, kernelCoeffMatrix_apply,
      i₀, Nat.sub_add_cancel hk1]
  have hrow : Real.sqrt (∑ r ∈ S, ‖kernelCoeff q k r.1 lam‖ ^ 2) ≤
      ‖(kernelCoeffMatrix q (m + 1) lam).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hsum_eq]; exact sqrt_sum_row_sq_le_opNorm (kernelCoeffMatrix q (m + 1) lam) i₀ Tcols
  exact htri.trans (hcs_sqrt.trans (mul_le_mul_of_nonneg_right hrow (Real.sqrt_nonneg _)))

/-- Pointwise Cauchy–Schwarz bound for generalized Poisson kernel derivatives: for `λ = γ(z)`
(`1 / 2 < Re z`) and `1 ≤ r < n`,
`|K^{(r)}(x, ξ | λ)| ≤ q^{|x| Re z} ‖A_{n-1}(λ)‖ (∑_{k=1}^r |x|^{2k})^{1/2}`. -/
theorem norm_poissonKernelDeriv_le (hG : G.IsTree) {q : ℕ} (hq : 2 ≤ q) {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r < n) (o x : V) (ξ : hG.GeodesicRay o) {z lam : ℂ}
    (hz : 1 / 2 < z.re) (hlam : lam = eigenvalueMap q z) :
    ‖poissonKernelDeriv hG q r o x ξ lam‖ ≤
      (q : ℝ) ^ ((G.vertexLength o x : ℝ) * z.re) *
        ‖(kernelCoeffMatrix q n lam).toEuclideanLin.toContinuousLinearMap‖ *
        Real.sqrt (∑ k ∈ Finset.Icc 1 r, (G.vertexLength o x : ℝ) ^ (2 * k)) := by
  have hnot : lam ∉ l2Spectrum q :=
    hlam ▸ (eigenvalueMap_notMem_l2Spectrum_iff_of_le hq hz.le).mpr hz
  rw [poissonKernelDeriv_eq_sum hG hq hr o x ξ hnot, norm_mul, mul_assoc]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hK_norm :
      ‖poissonKernel hG q o x ξ lam‖ ≤ (q : ℝ) ^ ((G.vertexLength o x : ℝ) * z.re) := by
    rw [poissonKernel_def, norm_zpow, norm_outerRoot_eq_rpow hq hz hlam.symm]
    refine (zpow_le_zpow_right₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q))
      (by linarith)) (hG.horIndex_le_vertexLength o x ξ)).trans_eq ?_
    rw [← Real.rpow_intCast, Int.cast_natCast, ← Real.rpow_mul hqpos.le, mul_comm]
  have htri :
      ‖∑ k ∈ Finset.Icc 1 r, (hG.horIndex o x ξ : ℂ) ^ k * kernelCoeff q k r lam‖ ≤
      ∑ k ∈ Finset.Icc 1 r, (G.vertexLength o x : ℝ) ^ k * ‖kernelCoeff q k r lam‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hG.abs_horIndex_le o x ξ) k)
        (norm_nonneg _))
  have hcs_sqrt :
      ∑ k ∈ Finset.Icc 1 r, (G.vertexLength o x : ℝ) ^ k * ‖kernelCoeff q k r lam‖ ≤
      Real.sqrt (∑ k ∈ Finset.Icc 1 r, ‖kernelCoeff q k r lam‖ ^ 2) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 r, (G.vertexLength o x : ℝ) ^ (2 * k)) := by
    rw [mul_comm, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [show ∀ k : ℕ, ((G.vertexLength o x : ℝ) ^ k) ^ 2 =
        (G.vertexLength o x : ℝ) ^ (2 * k) from fun k ↦ by rw [← pow_mul, mul_comm k 2]] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 r)
        (fun k ↦ (G.vertexLength o x : ℝ) ^ k) (fun k ↦ ‖kernelCoeff q k r lam‖)
  rcases n with _ | m; · omega
  let j₀ : Fin m := ⟨r - 1, by omega⟩
  let Srows : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 + 1 ≤ r
  have hsum_eq : ∑ k ∈ Finset.Icc 1 r, ‖kernelCoeff q k r lam‖ ^ 2 =
      ∑ i ∈ Srows, ‖kernelCoeffMatrix q (m + 1) lam i j₀‖ ^ 2 := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have hflt : Finset.range r = (Finset.range m).filter (fun i ↦ i + 1 ≤ r) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun i ↦ if i + 1 ≤ r then ‖kernelCoeff q (1 + i) r lam‖ ^ 2 else 0) m]
    simp [Srows, Finset.sum_filter, kernelCoeffMatrix_apply, j₀, Nat.sub_add_cancel hr, add_comm]
  have hcol : Real.sqrt (∑ k ∈ Finset.Icc 1 r, ‖kernelCoeff q k r lam‖ ^ 2) ≤
      ‖(kernelCoeffMatrix q (m + 1) lam).toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hsum_eq]; exact sqrt_sum_col_sq_le_opNorm (kernelCoeffMatrix q (m + 1) lam) j₀ Srows
  exact mul_le_mul hK_norm
    (htri.trans (hcs_sqrt.trans (mul_le_mul_of_nonneg_right hcol (Real.sqrt_nonneg _))))
    (norm_nonneg _) (by positivity)

/-- Strict inequality witness for the pointwise kernel derivative bound: at `q = 2`, `λ = 2`,
`r = 2`, `n = 3`, and `|x| = 1`, strict inequality `<` holds for every `ξ : hG.GeodesicRay o`. -/
theorem exists_norm_poissonKernelDeriv_strict_lt [G.LocallyFinite] (hG : G.IsTree)
    (hreg : G.IsRegularOfDegree 3) (o : V) :
    ∃ x : V, G.vertexLength o x = 1 ∧ ∃ z : ℂ, 1 / 2 < z.re ∧ eigenvalueMap 2 z = 2 ∧
      ∀ ξ : hG.GeodesicRay o,
        ‖poissonKernelDeriv hG 2 2 o x ξ 2‖ <
          (2 : ℝ) ^ ((G.vertexLength o x : ℝ) * z.re) *
            ‖(kernelCoeffMatrix 2 3 2).toEuclideanLin.toContinuousLinearMap‖ *
            Real.sqrt (∑ k ∈ Finset.Icc 1 2, (G.vertexLength o x : ℝ) ^ (2 * k)) := by
  obtain ⟨x, hx_mem⟩ :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hreg o]; norm_num)
  have hx_len : G.vertexLength o x = 1 := by
    rw [vertexLength_def, SimpleGraph.dist_eq_one_iff_adj.mpr
      ((SimpleGraph.mem_neighborFinset G o x).mp hx_mem)]
  have hq2 : (2 : ℕ) ≤ 2 := le_rfl
  have h2_not : (2 : ℂ) ∉ l2Spectrum 2 := by
    rw [mem_l2Spectrum_iff]; rintro ⟨_, hre⟩
    linarith [spectralRadius_lt_one hq2, show (2 : ℝ) ≤ spectralRadius 2 by simpa using hre]
  obtain ⟨z, hz, heig⟩ := exists_eigenvalueMap_eq_of_notMem_l2Spectrum hq2 h2_not
  refine ⟨x, hx_len, z, hz, heig, fun ξ ↦ ?_⟩
  have hnorm_root : (2 : ℝ) ^ ((G.vertexLength o x : ℝ) * z.re) = ‖outerRoot 2 2‖ := by
    rw [hx_len, Nat.cast_one, one_mul, norm_outerRoot_eq_rpow hq2 hz heig, Nat.cast_ofNat]
  set C := Real.sqrt (‖kernelCoeff 2 1 2 2‖ ^ 2 + ‖kernelCoeff 2 2 2 2‖ ^ 2)
  have hcol : C ≤ ‖(kernelCoeffMatrix 2 3 2).toEuclideanLin.toContinuousLinearMap‖ := by
    simpa [C, Fin.sum_univ_two, kernelCoeffMatrix_apply] using
      sqrt_sum_col_sq_le_opNorm (kernelCoeffMatrix 2 3 2) ⟨1, by decide⟩ Finset.univ
  have hsqrt2 : Real.sqrt (∑ k ∈ Finset.Icc 1 2, (G.vertexLength o x : ℝ) ^ (2 * k)) =
      Real.sqrt 2 := by
    rw [hx_len, Nat.cast_one, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num
  rw [hnorm_root, hsqrt2]
  have h12 : hG.horIndex o x ξ = 1 ∨ hG.horIndex o x ξ = -1 := by
    have hle := hG.abs_horIndex_le o x ξ; rw [hx_len, Nat.cast_one, abs_le] at hle
    have : (hG.horIndex o x ξ) % 2 = 1 := by rw [hG.horIndex_def, hx_len, Nat.cast_one]; omega
    omega
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcol (norm_nonneg _)) (Real.sqrt_nonneg _))
  rcases h12 with h1 | hneg1
  · rw [poissonKernelDeriv_def, h1]; exact norm_kernelDerivPow_strict_lt_cauchy_schwarz_two
  · rw [poissonKernelDeriv_eq_sum hG hq2 (by omega : 1 ≤ 2) o x ξ h2_not, hneg1,
      poissonKernel_def, hneg1, norm_mul, norm_zpow, zpow_neg_one]
    have hroot1 : 1 < ‖outerRoot 2 2‖ := one_lt_norm_outerRoot hq2 h2_not
    have hsum_le :
        ‖∑ k ∈ Finset.Icc 1 2, ((-1 : ℤ) : ℂ) ^ k * kernelCoeff 2 k 2 2‖ ≤
          C * Real.sqrt 2 := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      have htri : ‖((-1 : ℤ) : ℂ) ^ 1 * kernelCoeff 2 1 2 2 +
            ((-1 : ℤ) : ℂ) ^ 2 * kernelCoeff 2 2 2 2‖ ≤
          ‖kernelCoeff 2 1 2 2‖ + ‖kernelCoeff 2 2 2 2‖ := by
        simpa [norm_neg] using norm_add_le (-kernelCoeff 2 1 2 2) (kernelCoeff 2 2 2 2)
      refine htri.trans ?_
      rw [← Real.sqrt_sq (by positivity : 0 ≤ C), ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      dsimp only [C]; rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖kernelCoeff 2 1 2 2‖ - ‖kernelCoeff 2 2 2 2‖)]
    have hcoeff_pos : 0 < C * Real.sqrt 2 := mul_pos (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_pos (norm_pos_iff.mpr (kernelCoeff_diag_ne_zero hq2 h2_not 2)))))
      (Real.sqrt_pos.mpr zero_lt_two)
    calc ‖outerRoot 2 2‖⁻¹ *
          ‖∑ k ∈ Finset.Icc 1 2, ((-1 : ℤ) : ℂ) ^ k * kernelCoeff 2 k 2 2‖
        ≤ ‖outerRoot 2 2‖⁻¹ * (C * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (norm_nonneg _))
      _ < ‖outerRoot 2 2‖ * (C * Real.sqrt 2) :=
          mul_lt_mul_of_pos_right ((inv_lt_one_of_one_lt₀ hroot1).trans hroot1) hcoeff_pos
      _ = ‖outerRoot 2 2‖ * C * Real.sqrt 2 := by ring

end Corollary22

/-! ### Surjectivity of `P - λ I = Δ - (λ - 1) I` on `H_λ` -/

section Corollary31

variable {V : Type*} {G : SimpleGraph V}

/-- For `λ ∉ l2Spectrum q`, `P - λ I` maps `polyharmonicSubmodule G q lam` onto itself via the
explicit right inverse `∑ r, (r + 1)⁻¹ K_λ^{(r+1)}(σ_r)`. -/
theorem surjective_transitionSub_polyharmonicSubmodule [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    ∀ f ∈ polyharmonicSubmodule G q lam,
      ∃ g ∈ polyharmonicSubmodule G q lam,
        (isotropicTransition G q - lam • (LinearMap.id : Module.End ℂ (V → ℂ))) g = f := by
  intro f hf; obtain ⟨n, hn⟩ := (mem_polyharmonicSubmodule_iff G).mp hf
  obtain ⟨σ, hσ⟩ :=
    (isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam n f).mp hn
  refine ⟨_, (mem_polyharmonicSubmodule_iff G).mpr ⟨n + 1,
    (isPolyharmonicOfOrder_iff_exists_poissonTransformDist hG hq hreg o hlam (n + 1) _).mpr
      ⟨Fin.cons 0 (fun r : Fin n ↦ ((r.1 + 1 : ℂ))⁻¹ • σ r),
        by rw [Fin.sum_univ_succ]; simp⟩⟩,
    (transitionSub_rightInv_sum hG hq hreg o hlam n σ).trans hσ.symm⟩

/-- For `λ ∉ l2Spectrum q`, the shifted isotropic Laplacian `Δ - (λ - 1) I` maps
`polyharmonicSubmodule G q lam` onto itself. -/
theorem surjective_laplacianSub_polyharmonicSubmodule [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 2 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (o : V) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    ∀ f ∈ polyharmonicSubmodule G q lam,
      ∃ g ∈ polyharmonicSubmodule G q lam,
        (isotropicLaplacian G q -
          (lam - 1) • (LinearMap.id : Module.End ℂ (V → ℂ))) g = f := by
  simpa only [isotropicLaplacian_sub_smul_eq] using
    surjective_transitionSub_polyharmonicSubmodule hG hq hreg o hlam

end Corollary31

end Papers.«arxiv_2202_07772»
