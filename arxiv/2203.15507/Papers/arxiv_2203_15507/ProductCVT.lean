module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhagyashri Telsang, Seddik Djouadi,
   "Computation of Centroidal Voronoi Tessellations in High Dimensional spaces",
   arXiv:2203.15507v1, https://arxiv.org/abs/2203.15507. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15507.Defs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-!
# High-Dimensional Centroidal Voronoi Tessellations from 1D CVTs

Formalization of the main theorem of Telsang and Djouadi, *Computation of Centroidal Voronoi
Tessellations in High Dimensional spaces* (`arXiv:2203.15507`, Section 3, Eqs. (6)–(7)), together
with its exact closed-cell, lexicographic-tessellation, and product-energy companions, under
standard Lean axioms.

## Main results

- `openVoronoiRegion_productGeneratorPi`, `openVoronoiRegion_productGenerator`: exact Cartesian
  product factorization of strict Voronoi regions (Eq. (7), `eq:TheoremVoronoiStatement`).
- `closedVoronoiRegion_productGeneratorPi`, `closedVoronoiRegion_productGenerator`: exact
  Cartesian product factorization of closed Voronoi regions (Section 3 proof, Eqs. (8)–(13)).
- `lexVoronoiRegion_productGenerator`: exact Cartesian product factorization of lexicographic
  Voronoi regions under the index-matrix ordering $I_{n \times N}$ (Eq. (5)).
- `setIntegral_productRegion_prod`, `isMassCentroid_productRegion`: Fubini factorization of
  product-density integrals and density-weighted mass centroids (Eq. (14)).
- `product_isCVT`, `product_isCVT_pi`, `product_isClosedCVT`, `product_isLexCVT`: **Main Theorem**
  (Section 3, Eqs. (6)–(7)): under independence $\rho(x) = \prod_i \rho_i(x_i)$, the product
  tessellation constructed from 1D CVTs is a high-dimensional CVT in $\Omega = \prod_i \Omega_i$.
- `energyK_productGenerator`, `energyK_productGenerator_of_probDensity`: exact product formula
  for the quantization energy $\mathcal{K}$ of the product tessellation.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2203_15507

/-! ### Part 1: Cartesian Product Factorization of Voronoi Regions (Eq. (7)) -/

section VoronoiFactorization

private lemma dist_sq_euclideanSpace {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ^ 2 = ∑ i : Fin n, (x i - y i) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private lemma dist_real_sq (a b : ℝ) : dist a b ^ 2 = (a - b) ^ 2 := by
  rw [Real.dist_eq, sq_abs]

private lemma finset_sum_update_lt_iff {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    (∑ r : Fin n, f r) < (∑ r : Fin n, Function.update f i a r) ↔ f i < a := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (Function.update f i a) (Finset.mem_univ i)]
  have herase :
      ∑ r ∈ Finset.univ.erase i, Function.update f i a r = ∑ r ∈ Finset.univ.erase i, f r :=
    Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) a f
  rw [Function.update_self, herase, add_lt_add_iff_right]

private lemma finset_sum_update_le_iff {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    (∑ r : Fin n, f r) ≤ (∑ r : Fin n, Function.update f i a r) ↔ f i ≤ a := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (Function.update f i a) (Finset.mem_univ i)]
  have herase :
      ∑ r ∈ Finset.univ.erase i, Function.update f i a r = ∑ r ∈ Finset.univ.erase i, f r :=
    Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.ne_of_mem_erase hr) a f
  rw [Function.update_self, herase, add_le_add_iff_right]

/-- **Eq. (7) (multi-indexed, strict Voronoi regions)**: the open Voronoi region of the product
generator `productGeneratorPi z k` in `productRegion Ω` equals the Cartesian product of the 1D
open Voronoi regions. -/
theorem openVoronoiRegion_productGeneratorPi {n : ℕ} {N : Fin n → ℕ} (Ω : Fin n → Set ℝ)
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : ∀ i : Fin n, Fin (N i)) :
    openVoronoiRegion (productRegion Ω) (productGeneratorPi z) k =
      productRegion (fun i ↦ openVoronoiRegion (Ω i) (z i) (k i)) := by
  classical
  ext x
  simp only [mem_openVoronoiRegion_iff, mem_productRegion_iff,
    ← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_sq_euclideanSpace, dist_real_sq,
    productGeneratorPi_apply]
  constructor
  · rintro ⟨hxΩ, hlt⟩ i
    refine ⟨hxΩ i, fun j_i hji ↦ ?_⟩
    let j : ∀ r : Fin n, Fin (N r) := Function.update k i j_i
    have hjk : j ≠ k := fun h ↦ hji (by simpa [j] using congrFun h i)
    have hjlt := hlt j hjk
    have hupd : (fun r : Fin n ↦ (x r - z r (j r)) ^ 2) =
        Function.update (fun r : Fin n ↦ (x r - z r (k r)) ^ 2) i ((x i - z i j_i) ^ 2) := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [j]
      · simp [j, Function.update_of_ne hri]
    rw [hupd, finset_sum_update_lt_iff] at hjlt
    exact hjlt
  · intro hx
    refine ⟨fun i ↦ (hx i).1, fun j hjk ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, j i ≠ k i := Function.ne_iff.mp hjk
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, (hx i₀).2 (j i₀) hi₀⟩
    by_cases h : j i = k i
    · rw [h]
    · exact ((hx i).2 (j i) h).le

/-- **Eq. (7) (linearly indexed via $I_{n \times N}$, strict Voronoi regions)**:
$V_{z^*_k} = V_{z^*_{1, k_1}} \times \dots \times V_{z^*_{n, k_n}}$ with
$k_i = I_{n \times N}(i, k)$ (`eq:TheoremVoronoiStatement`, `main.tex:268-270`). -/
theorem openVoronoiRegion_productGenerator {n : ℕ} {N : Fin n → ℕ} (Ω : Fin n → Set ℝ)
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : Fin (∏ i : Fin n, N i)) :
    openVoronoiRegion (productRegion Ω) (productGenerator z) k =
      productRegion (fun i ↦ openVoronoiRegion (Ω i) (z i) (indexMatrix N i k)) := by
  have heq : openVoronoiRegion (productRegion Ω) (productGenerator z) k =
      openVoronoiRegion (productRegion Ω) (productGeneratorPi z) (multiIndexEquiv N k) := by
    ext x
    simp only [mem_openVoronoiRegion_iff]
    refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h l hl ↦ ?_⟩
    · have hne : (multiIndexEquiv N).symm m ≠ k := fun heq' ↦
        hm (by rw [← heq', Equiv.apply_symm_apply])
      have := h ((multiIndexEquiv N).symm m) hne
      simpa only [productGenerator_eq_productGeneratorPi, Equiv.apply_symm_apply] using this
    · rw [productGenerator_eq_productGeneratorPi, productGenerator_eq_productGeneratorPi]
      exact h (multiIndexEquiv N l) (fun heq' ↦ hl ((multiIndexEquiv N).injective heq'))
  rw [heq, openVoronoiRegion_productGeneratorPi]
  simp only [indexMatrix_eq]

/-- **Eq. (7) (multi-indexed, closed Voronoi regions)**: exact Cartesian product factorization for
non-strict Voronoi cells (`main.tex:277-295`). -/
theorem closedVoronoiRegion_productGeneratorPi {n : ℕ} {N : Fin n → ℕ} (Ω : Fin n → Set ℝ)
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : ∀ i : Fin n, Fin (N i)) :
    closedVoronoiRegion (productRegion Ω) (productGeneratorPi z) k =
      productRegion (fun i ↦ closedVoronoiRegion (Ω i) (z i) (k i)) := by
  classical
  ext x
  simp only [mem_closedVoronoiRegion_iff, mem_productRegion_iff,
    ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_euclideanSpace, dist_real_sq,
    productGeneratorPi_apply]
  constructor
  · rintro ⟨hxΩ, hle⟩ i
    refine ⟨hxΩ i, fun j_i ↦ ?_⟩
    let j : ∀ r : Fin n, Fin (N r) := Function.update k i j_i
    have hjle := hle j
    have hupd : (fun r : Fin n ↦ (x r - z r (j r)) ^ 2) =
        Function.update (fun r : Fin n ↦ (x r - z r (k r)) ^ 2) i ((x i - z i j_i) ^ 2) := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [j]
      · simp [j, Function.update_of_ne hri]
    rw [hupd, finset_sum_update_le_iff] at hjle
    exact hjle
  · intro hx
    exact ⟨fun i ↦ (hx i).1, fun j ↦ Finset.sum_le_sum fun i _ ↦ (hx i).2 (j i)⟩

/-- **Eq. (7) (linearly indexed via $I_{n \times N}$, closed Voronoi regions)**:
exact Cartesian product factorization of closed Voronoi cells (`main.tex:277-295`). -/
theorem closedVoronoiRegion_productGenerator {n : ℕ} {N : Fin n → ℕ} (Ω : Fin n → Set ℝ)
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : Fin (∏ i : Fin n, N i)) :
    closedVoronoiRegion (productRegion Ω) (productGenerator z) k =
      productRegion (fun i ↦ closedVoronoiRegion (Ω i) (z i) (indexMatrix N i k)) := by
  have heq : closedVoronoiRegion (productRegion Ω) (productGenerator z) k =
      closedVoronoiRegion (productRegion Ω) (productGeneratorPi z) (multiIndexEquiv N k) := by
    ext x
    simp only [mem_closedVoronoiRegion_iff]
    refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h l ↦ ?_⟩
    · simpa only [productGenerator_eq_productGeneratorPi, Equiv.apply_symm_apply] using
        h ((multiIndexEquiv N).symm m)
    · rw [productGenerator_eq_productGeneratorPi, productGenerator_eq_productGeneratorPi]
      exact h (multiIndexEquiv N l)
  rw [heq, closedVoronoiRegion_productGeneratorPi]
  simp only [indexMatrix_eq]

/-- **Eq. (7) (lexicographic Voronoi tessellation under $I_{n \times N}$)**: the lexicographic
Voronoi cells of `productGenerator z` factor identically as Cartesian products of the 1D
lexicographic Voronoi cells, yielding a literal tessellation of `productRegion Ω`. -/
theorem lexVoronoiRegion_productGenerator {n : ℕ} {N : Fin n → ℕ} (Ω : Fin n → Set ℝ)
    (z : ∀ i : Fin n, Fin (N i) → ℝ) (k : Fin (∏ i : Fin n, N i)) :
    lexVoronoiRegion (productRegion Ω) (productGenerator z) k =
      productRegion (fun i ↦ lexVoronoiRegion (Ω i) (z i) (indexMatrix N i k)) := by
  classical
  ext x
  simp only [mem_lexVoronoiRegion_iff, mem_productRegion_iff,
    ← sq_le_sq₀ dist_nonneg dist_nonneg, ← sq_lt_sq₀ dist_nonneg dist_nonneg,
    dist_sq_euclideanSpace, dist_real_sq, productGenerator_apply]
  constructor
  · rintro ⟨hxΩ, hle, hlt⟩ i
    refine ⟨hxΩ i, fun j_i ↦ ?_, fun j_i hji ↦ ?_⟩
    · let l : Fin (∏ r : Fin n, N r) :=
        (multiIndexEquiv N).symm (Function.update (multiIndexEquiv N k) i j_i)
      have hll := hle l
      have hupd : (fun r : Fin n ↦ (x r - z r (indexMatrix N r l)) ^ 2) =
          Function.update (fun r : Fin n ↦ (x r - z r (indexMatrix N r k)) ^ 2) i
            ((x i - z i j_i) ^ 2) := by
        funext r
        simp only [indexMatrix_eq, l, Equiv.apply_symm_apply]
        by_cases hri : r = i
        · subst hri; simp
        · simp [Function.update_of_ne hri]
      rw [hupd, finset_sum_update_le_iff] at hll
      exact hll
    · let l : Fin (∏ r : Fin n, N r) :=
        (multiIndexEquiv N).symm (Function.update (multiIndexEquiv N k) i j_i)
      have hlk : l < k := by
        rw [multiIndexEquiv_lt_iff_lex]
        refine ⟨i, fun r hr ↦ ?_, ?_⟩
        · simp only [l, Equiv.apply_symm_apply, Function.update_of_ne hr.ne]
        · simpa only [l, Equiv.apply_symm_apply, Function.update_self, indexMatrix_eq] using hji
      have hll := hlt l hlk
      have hupd : (fun r : Fin n ↦ (x r - z r (indexMatrix N r l)) ^ 2) =
          Function.update (fun r : Fin n ↦ (x r - z r (indexMatrix N r k)) ^ 2) i
            ((x i - z i j_i) ^ 2) := by
        funext r
        simp only [indexMatrix_eq, l, Equiv.apply_symm_apply]
        by_cases hri : r = i
        · subst hri; simp
        · simp [Function.update_of_ne hri]
      rw [hupd, finset_sum_update_lt_iff] at hll
      exact hll
  · intro hx
    refine ⟨fun i ↦ (hx i).1, fun l ↦ Finset.sum_le_sum fun i _ ↦ (hx i).2.1 (indexMatrix N i l),
      fun l hlk ↦ ?_⟩
    obtain ⟨i₀, _, hi₀⟩ := (multiIndexEquiv_lt_iff_lex N l k).mp hlk
    have hi₀' : indexMatrix N i₀ l < indexMatrix N i₀ k := by
      simpa only [indexMatrix_eq] using hi₀
    refine Finset.sum_lt_sum (fun i _ ↦ (hx i).2.1 (indexMatrix N i l))
      ⟨i₀, Finset.mem_univ i₀, (hx i₀).2.2 (indexMatrix N i₀ l) hi₀'⟩

end VoronoiFactorization

/-! ### Part 2: Fubini Product Integration and Mass Centroid Factorization (Eq. (14)) -/

section ProductIntegration

/-- **Fubini factorization on `productRegion`**: the Lebesgue integral over `productRegion V`
in `EuclideanSpace ℝ (Fin n)` of a product of coordinate functions equals the product of the 1D
set integrals. -/
theorem setIntegral_productRegion_prod {n : ℕ} (V : Fin n → Set ℝ) (f : Fin n → ℝ → ℝ) :
    ∫ x in productRegion V, (∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∫ t in V i, f i t := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [productRegion_eq_preimage_univ_pi]
  have hpull : ∫ x in e ⁻¹' (Set.univ.pi V), (∏ i : Fin n, f i (e x i)) =
      ∫ y in Set.univ.pi V, (∏ i : Fin n, f i (y i)) :=
    he.setIntegral_preimage_emb e.measurableEmbedding (fun y : Fin n → ℝ ↦ ∏ i, f i (y i))
      (Set.univ.pi V)
  change ∫ x in e ⁻¹' (Set.univ.pi V), (∏ i : Fin n, f i (e x i)) = _
  rw [hpull]
  have hrest : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi V) =
      Measure.pi (fun i : Fin n ↦ (volume : Measure ℝ).restrict (V i)) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (fun i ↦ V i)
  rw [hrest, integral_fintype_prod_eq_prod]

/-- A product of 1D integrable functions on `V i` is integrable on `productRegion V` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrableOn_productRegion_prod {n : ℕ} {V : Fin n → Set ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (V i) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, f i (x i))
      (productRegion V) volume := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  rw [productRegion_eq_preimage_univ_pi]
  change IntegrableOn ((fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i (y i)) ∘ e)
    (e ⁻¹' Set.univ.pi V) volume
  rw [he.integrableOn_comp_preimage e.measurableEmbedding]
  have hrest : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi V) =
      Measure.pi (fun i : Fin n ↦ (volume : Measure ℝ).restrict (V i)) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (fun i ↦ V i)
  change Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i (y i))
    ((volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi V))
  rw [hrest]
  exact Integrable.fintype_prod hf

private lemma mul_coord_prod_eq_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (∏ r : Fin n, f r (x r)) * x i =
      ∏ r : Fin n, (if r = i then x r * f r (x r) else f r (x r)) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ f r (x r)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun r ↦ if r = i then x r * f r (x r) else f r (x r)) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase :
      ∏ r ∈ Finset.univ.erase i, (if r = i then x r * f r (x r) else f r (x r)) =
        ∏ r ∈ Finset.univ.erase i, f r (x r) :=
    Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
  rw [herase]
  ring

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- **Fubini factorization of the density-weighted mass centroid (Section 3, Eq. (14))**:
if `ρ` factors as `∏ i, ρ_i i (x i)` on the measurable product region `productRegion V`, and each
`z_i` is the well-defined 1D mass centroid of `V i` under `ρ_i i`, then `WithLp.toLp 2 z_i` is
the well-defined mass centroid of `productRegion V` under `ρ`. -/
theorem isMassCentroid_productRegion {n : ℕ} {V : Fin n → Set ℝ} {ρ_i : Fin n → ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {z_i : Fin n → ℝ}
    (hV : ∀ i, MeasurableSet (V i))
    (h_indep : ∀ x ∈ productRegion V, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hcent : ∀ i, IsMassCentroid (V i) (ρ_i i) (z_i i)) :
    IsMassCentroid (productRegion V) ρ (WithLp.toLp 2 z_i) := by
  classical
  have hρ_i : ∀ i, IntegrableOn (ρ_i i) (V i) volume := fun i ↦ (isMassCentroid_iff.mp (hcent i)).1
  have hρx_i : ∀ i, IntegrableOn (fun t : ℝ ↦ t * ρ_i i t) (V i) volume := fun i ↦ by
    have h := (isMassCentroid_iff.mp (hcent i)).2.1
    have heq : (fun t : ℝ ↦ ρ_i i t • t) = fun t ↦ t * ρ_i i t := by
      funext t; simp [mul_comm]
    exact heq ▸ h
  have hmass_i : ∀ i, (∫ t in V i, ρ_i i t) ≠ 0 := fun i ↦ (isMassCentroid_iff.mp (hcent i)).2.2.1
  have hV_meas : MeasurableSet (productRegion V) := measurableSet_productRegion hV
  -- Step 1: Integrability and factorization of the denominator `∫ x in productRegion V, ρ x`.
  have hρ_prod_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i, ρ_i i (x i))
      (productRegion V) volume := integrableOn_productRegion_prod hρ_i
  have hρ_int : IntegrableOn ρ (productRegion V) volume :=
    hρ_prod_int.congr_fun (fun x hx ↦ (h_indep x hx).symm) hV_meas
  have hmass_eq : (∫ x in productRegion V, ρ x) = ∏ i : Fin n, ∫ t in V i, ρ_i i t := by
    rw [setIntegral_congr_fun hV_meas h_indep, setIntegral_productRegion_prod]
  have hmass_ne : (∫ x in productRegion V, ρ x) ≠ 0 := by
    rw [hmass_eq]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hmass_i i
  -- Step 2: Coordinate integrability and factorization of `∫ x in productRegion V, ρ x • x`.
  have hcoord_int : ∀ i : Fin n,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ r, ρ_i r (x r)) * x i)
        (productRegion V) volume := by
    intro i
    let g : Fin n → ℝ → ℝ := fun r t ↦ if r = i then t * ρ_i r t else ρ_i r t
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ r, ρ_i r (x r)) * x i) =
        fun x ↦ ∏ r, g r (x r) :=
      funext fun x ↦ mul_coord_prod_eq_prod ρ_i x i
    rw [heq]
    refine integrableOn_productRegion_prod (f := g) fun r ↦ ?_
    by_cases hri : r = i
    · subst hri; simpa [g] using hρx_i r
    · simpa [g, hri] using hρ_i r
  have hvec_prod_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ r, ρ_i r (x r)) • x)
      (productRegion V) volume := by
    have hexpand : (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ r, ρ_i r (x r)) • x) =
        fun x ↦ ∑ i : Fin n, ((∏ r, ρ_i r (x r)) * x i) • EuclideanSpace.single i (1 : ℝ) := by
      funext x
      conv_lhs => rw [euclideanSpace_eq_sum_single ((∏ r, ρ_i r (x r)) • x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rfl
    rw [hexpand]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord_int i).smul_const _
  have hvec_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ρ x • x)
      (productRegion V) volume :=
    hvec_prod_int.congr_fun (fun x hx ↦ by rw [h_indep x hx]) hV_meas
  -- Step 3: Match every coordinate of `massCentroid (productRegion V) ρ` with `z_i i`.
  rw [isMassCentroid_iff]
  refine ⟨hρ_int, hvec_int, hmass_ne, ?_⟩
  ext i
  change z_i i = (massCentroid (productRegion V) ρ) i
  rw [massCentroid_eq_inv_smul]
  change z_i i = (∫ x in productRegion V, ρ x)⁻¹ *
    (EuclideanSpace.proj i) (∫ x in productRegion V, ρ x • x)
  rw [← (EuclideanSpace.proj i).integral_comp_comm hvec_int]
  have hproj_eq : (∫ x in productRegion V, (EuclideanSpace.proj i) (ρ x • x)) =
      (∫ t in V i, t * ρ_i i t) * ∏ r ∈ Finset.univ.erase i, (∫ t in V r, ρ_i r t) := by
    let g : Fin n → ℝ → ℝ := fun r t ↦ if r = i then t * ρ_i r t else ρ_i r t
    have hcongr : (∫ x in productRegion V, (EuclideanSpace.proj i) (ρ x • x)) =
        ∫ x in productRegion V, ∏ r : Fin n, g r (x r) := by
      refine setIntegral_congr_fun hV_meas fun x hx ↦ ?_
      change ρ x * x i = _
      rw [h_indep x hx, mul_coord_prod_eq_prod]
    rw [hcongr, setIntegral_productRegion_prod V g,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [g, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
  rw [hproj_eq, hmass_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase_ne : (∏ r ∈ Finset.univ.erase i, ∫ t in V r, ρ_i r t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ hmass_i r
  have hz_i : z_i i = (∫ t in V i, t * ρ_i i t) / (∫ t in V i, ρ_i i t) := by
    simpa [massCentroid_real_eq_div] using (isMassCentroid_iff.mp (hcent i)).2.2.2
  rw [hz_i]
  field_simp [hmass_i i, herase_ne]

end ProductIntegration

/-! ### Part 3: Main Theorem — High-Dimensional CVTs from 1D CVTs (Section 3, Eqs. (6)–(7)) -/

section MainTheorem

/-- **Main Theorem (multi-indexed form, Section 3, Eqs. (6)–(7))**:
under coordinatewise independence `ρ x = ∏ i, ρ_i i (x i)` on `productRegion Ω`, the product
generators `productGeneratorPi z` formed from 1D CVTs `z i` in `Ω i` under `ρ_i i` form a CVT
of `productRegion Ω` under `ρ`. -/
theorem product_isCVT_pi {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz : ∀ i, IsCVT (Ω i) (ρ_i i) (z i)) :
    IsCVT (productRegion Ω) ρ (productGeneratorPi z) := by
  rw [isCVT_iff]
  intro k
  rw [openVoronoiRegion_productGeneratorPi, productGeneratorPi_eq_toLp]
  refine isMassCentroid_productRegion
    (fun i ↦ measurableSet_openVoronoiRegion (hΩ i) (z i) (k i))
    (fun x hx ↦ h_indep x (mem_productRegion_iff.mpr fun i ↦
      openVoronoiRegion_subset (Ω i) (z i) (k i) (mem_productRegion_iff.mp hx i)))
    (fun i ↦ (isCVT_iff.mp (hz i)) (k i))

/-- **Main Theorem (Section 3, `main.tex:260-270`, Eqs. (6)–(7))**:
given measurable 1D regions `Ω i ⊆ ℝ`, marginal densities `ρ_i i`, an independent joint density
`ρ x = ∏ i, ρ_i i (x i)` on `Ω = Ω_1 × ⋯ × Ω_n`, and 1D CVTs `z i` of `Ω i` under `ρ_i i`
($i \in \mathrm{Fin}\,n$), the product tessellation constructed via $I_{n \times N}$ satisfies:
1. $z^*_k(i) = z^*_{i, I_{n \times N}(i, k)}$ (Eq. (6)),
2. $V_{z^*_k} = \prod_i V_{z^*_{i, I_{n \times N}(i, k)}}$ (Eq. (7)), and
3. `IsCVT (productRegion Ω) ρ (productGenerator z)` — the resulting tessellation is a CVT in `Ω`
   under `ρ`. -/
theorem product_isCVT {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz : ∀ i, IsCVT (Ω i) (ρ_i i) (z i)) :
    (∀ (k : Fin (∏ i : Fin n, N i)) (i : Fin n),
        productGenerator z k i = z i (indexMatrix N i k)) ∧
      (∀ k : Fin (∏ i : Fin n, N i),
        openVoronoiRegion (productRegion Ω) (productGenerator z) k =
          productRegion (fun i ↦ openVoronoiRegion (Ω i) (z i) (indexMatrix N i k))) ∧
      IsCVT (productRegion Ω) ρ (productGenerator z) := by
  refine ⟨fun k i ↦ productGenerator_apply z k i,
    fun k ↦ openVoronoiRegion_productGenerator Ω z k, ?_⟩
  rw [isCVT_iff]
  intro k
  rw [openVoronoiRegion_productGenerator, productGenerator_eq_toLp]
  exact isMassCentroid_productRegion
    (fun i ↦ measurableSet_openVoronoiRegion (hΩ i) (z i) (indexMatrix N i k))
    (fun x hx ↦ h_indep x (mem_productRegion_iff.mpr fun i ↦
      openVoronoiRegion_subset (Ω i) (z i) (indexMatrix N i k) (mem_productRegion_iff.mp hx i)))
    (fun i ↦ (isCVT_iff.mp (hz i)) (indexMatrix N i k))

/-- **Main Theorem (closed Voronoi region variant, Section 3 proof)**: if each `z i` is a closed
1D CVT of `Ω i` under `ρ_i i`, then `productGenerator z` is a closed CVT of `productRegion Ω`
under the independent joint density `ρ`, with closed Voronoi regions factoring as products. -/
theorem product_isClosedCVT {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz : ∀ i, IsClosedCVT (Ω i) (ρ_i i) (z i)) :
    (∀ k : Fin (∏ i : Fin n, N i),
        closedVoronoiRegion (productRegion Ω) (productGenerator z) k =
          productRegion (fun i ↦ closedVoronoiRegion (Ω i) (z i) (indexMatrix N i k))) ∧
      IsClosedCVT (productRegion Ω) ρ (productGenerator z) := by
  refine ⟨fun k ↦ closedVoronoiRegion_productGenerator Ω z k, ?_⟩
  rw [isClosedCVT_iff]
  intro k
  rw [closedVoronoiRegion_productGenerator, productGenerator_eq_toLp]
  exact isMassCentroid_productRegion
    (fun i ↦ measurableSet_closedVoronoiRegion (hΩ i) (z i) (indexMatrix N i k))
    (fun x hx ↦ h_indep x (mem_productRegion_iff.mpr fun i ↦
      closedVoronoiRegion_subset (Ω i) (z i) (indexMatrix N i k) (mem_productRegion_iff.mp hx i)))
    (fun i ↦ (isClosedCVT_iff.mp (hz i)) (indexMatrix N i k))

/-- **Main Theorem (lexicographic tessellation variant)**: when `N i > 0` for all `i`, the
lexicographic Voronoi regions of `productGenerator z` form an exact `IsTessellation` of
`productRegion Ω`, factor as products of 1D lexicographic cells, and form an `IsLexCVT`. -/
theorem product_isLexCVT {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hN : ∀ i, 0 < N i)
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz : ∀ i, IsLexCVT (Ω i) (ρ_i i) (z i)) :
    IsTessellation (productRegion Ω) (lexVoronoiRegion (productRegion Ω) (productGenerator z)) ∧
      (∀ k : Fin (∏ i : Fin n, N i),
        lexVoronoiRegion (productRegion Ω) (productGenerator z) k =
          productRegion (fun i ↦ lexVoronoiRegion (Ω i) (z i) (indexMatrix N i k))) ∧
      IsLexCVT (productRegion Ω) ρ (productGenerator z) := by
  have hprod_pos : 0 < ∏ i : Fin n, N i := Finset.prod_pos fun i _ ↦ hN i
  have : Nonempty (Fin (∏ i : Fin n, N i)) := ⟨⟨0, hprod_pos⟩⟩
  refine ⟨isTessellation_lexVoronoiRegion (productRegion Ω) (productGenerator z),
    fun k ↦ lexVoronoiRegion_productGenerator Ω z k, ?_⟩
  rw [isLexCVT_iff]
  intro k
  rw [lexVoronoiRegion_productGenerator, productGenerator_eq_toLp]
  exact isMassCentroid_productRegion
    (fun i ↦ measurableSet_lexVoronoiRegion (hΩ i) (z i) (indexMatrix N i k))
    (fun x hx ↦ h_indep x (mem_productRegion_iff.mpr fun i ↦
      lexVoronoiRegion_subset (Ω i) (z i) (indexMatrix N i k) (mem_productRegion_iff.mp hx i)))
    (fun i ↦ (isLexCVT_iff.mp (hz i)) (indexMatrix N i k))

end MainTheorem

/-! ### Part 4: Exact Product Quantization Energy Formula (Sections 2.1, 3, and 4) -/

section ProductEnergy

private lemma mul_sq_prod_eq_prod {n : ℕ} (f : Fin n → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin n))
    (r : Fin n) :
    (∏ s : Fin n, f s (x s)) * (x r - y r) ^ 2 =
      ∏ s : Fin n, (if s = r then f s (x s) * (x s - y s) ^ 2 else f s (x s)) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ f s (x s)) (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ
      (fun s ↦ if s = r then f s (x s) * (x s - y s) ^ 2 else f s (x s)) (Finset.mem_univ r)]
  simp only [↓reduceIte]
  have herase :
      ∏ s ∈ Finset.univ.erase r,
          (if s = r then f s (x s) * (x s - y s) ^ 2 else f s (x s)) =
        ∏ s ∈ Finset.univ.erase r, f s (x s) :=
    Finset.prod_congr rfl fun s hs ↦ by simp [Finset.ne_of_mem_erase hs]
  rw [herase]
  ring

/-- **Exact product quantization energy formula**: for independent densities
`ρ x = ∏ i, ρ_i i (x i)` on `productRegion Ω` and injective 1D generator families `z i` with
`N i > 0`, the $n$-dimensional Voronoi quantization energy `energyK` decomposes as
$\sum_r \mathcal{K}(\Omega_r, \rho_r, z_r) \prod_{s \ne r} \int_{\Omega_s} \rho_s(t)\,dt$. -/
theorem energyK_productGenerator {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hN : ∀ i, 0 < N i)
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz_inj : ∀ i, Function.Injective (z i))
    (hρ : ∀ i, IntegrableOn (ρ_i i) (Ω i) volume)
    (hρx : ∀ i, IntegrableOn (fun t : ℝ ↦ t * ρ_i i t) (Ω i) volume)
    (hρ2 : ∀ i, IntegrableOn (fun t : ℝ ↦ ρ_i i t * t ^ 2) (Ω i) volume) :
    energyK (productRegion Ω) ρ (productGenerator z) =
      ∑ r : Fin n,
        energyK (Ω r) (ρ_i r) (z r) *
          ∏ s ∈ Finset.univ.erase r, ∫ t in Ω s, ρ_i s t := by
  classical
  have : ∀ i : Fin n, Nonempty (Fin (N i)) := fun i ↦ ⟨⟨0, hN i⟩⟩
  rw [energyK_eq_energyF_lexVoronoiRegion (productGenerator_injective hz_inj), energyF_eq_sum]
  -- Step 1: Expand each cell integral via `lexVoronoiRegion_productGenerator` and Fubini.
  have hcell : ∀ k : Fin (∏ i : Fin n, N i),
      (∫ x in lexVoronoiRegion (productRegion Ω) (productGenerator z) k,
          ρ x * ‖x - productGenerator z k‖ ^ 2) =
        ∑ r : Fin n,
          (∫ t in lexVoronoiRegion (Ω r) (z r) (indexMatrix N r k),
              ρ_i r t * (t - z r (indexMatrix N r k)) ^ 2) *
            ∏ s ∈ Finset.univ.erase r,
              ∫ t in lexVoronoiRegion (Ω s) (z s) (indexMatrix N s k), ρ_i s t := by
    intro k
    rw [lexVoronoiRegion_productGenerator]
    set V : Fin n → Set ℝ := fun s ↦ lexVoronoiRegion (Ω s) (z s) (indexMatrix N s k)
    have hV_meas : MeasurableSet (productRegion V) :=
      measurableSet_productRegion fun s ↦ measurableSet_lexVoronoiRegion (hΩ s) (z s) _
    have hcongr :
        (∫ x in productRegion V, ρ x * ‖x - productGenerator z k‖ ^ 2) =
          ∫ x in productRegion V,
            ∑ r : Fin n, (∏ s : Fin n, ρ_i s (x s)) * (x r - z r (indexMatrix N r k)) ^ 2 := by
      refine setIntegral_congr_fun hV_meas fun x hx ↦ ?_
      rw [h_indep x (mem_productRegion_iff.mpr fun s ↦
          lexVoronoiRegion_subset (Ω s) (z s) _ (mem_productRegion_iff.mp hx s)),
        ← dist_eq_norm, dist_sq_euclideanSpace, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [productGenerator_apply]
    rw [hcongr]
    have hterm_int : ∀ r : Fin n,
        IntegrableOn
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            (∏ s : Fin n, ρ_i s (x s)) * (x r - z r (indexMatrix N r k)) ^ 2)
          (productRegion V) volume := by
      intro r
      let h : Fin n → ℝ → ℝ := fun s t ↦
        if s = r then ρ_i s t * (t - z s (indexMatrix N s k)) ^ 2 else ρ_i s t
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
            (∏ s : Fin n, ρ_i s (x s)) * (x r - z r (indexMatrix N r k)) ^ 2) =
          fun x ↦ ∏ s : Fin n, h s (x s) :=
        funext fun x ↦ by
          simpa [h, productGenerator_apply] using mul_sq_prod_eq_prod ρ_i x (productGenerator z k) r
      rw [heq]
      refine integrableOn_productRegion_prod (f := h) fun s ↦ ?_
      by_cases hsr : s = r
      · subst hsr
        simp only [h, ↓reduceIte]
        have hexp : (fun t : ℝ ↦ ρ_i s t * (t - z s (indexMatrix N s k)) ^ 2) =
            fun t ↦ (ρ_i s t * t ^ 2 - (2 * z s (indexMatrix N s k)) * (t * ρ_i s t)) +
              ρ_i s t * (z s (indexMatrix N s k)) ^ 2 := by
          funext t; ring
        rw [hexp]
        have hsub : V s ⊆ Ω s := lexVoronoiRegion_subset (Ω s) (z s) _
        exact (((hρ2 s).mono_set hsub).sub (((hρx s).mono_set hsub).const_mul _)).add
          (((hρ s).mono_set hsub).mul_const _)
      · simp only [h, hsr, ↓reduceIte]
        exact (hρ s).mono_set (lexVoronoiRegion_subset (Ω s) (z s) _)
    rw [integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let h : Fin n → ℝ → ℝ := fun s t ↦
      if s = r then ρ_i s t * (t - z s (indexMatrix N s k)) ^ 2 else ρ_i s t
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
          (∏ s : Fin n, ρ_i s (x s)) * (x r - z r (indexMatrix N r k)) ^ 2) =
        fun x ↦ ∏ s : Fin n, h s (x s) :=
      funext fun x ↦ by
        simpa [h, productGenerator_apply] using mul_sq_prod_eq_prod ρ_i x (productGenerator z k) r
    rw [heq, setIntegral_productRegion_prod V h,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [h, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun s hs ↦ by
      simp only [Finset.ne_of_mem_erase hs, ↓reduceIte]
      rfl
  simp_rw [hcell]
  rw [Finset.sum_comm]
  -- Step 2: Reindex `k : Fin (∏ i, N i)` to `m : ∀ i, Fin (N i)` and factor the sum of products.
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let g : ∀ s : Fin n, Fin (N s) → ℝ := fun s j ↦
    if s = r then ∫ t in lexVoronoiRegion (Ω s) (z s) j, ρ_i s t * (t - z s j) ^ 2
    else ∫ t in lexVoronoiRegion (Ω s) (z s) j, ρ_i s t
  have hprod_g : ∀ m : ∀ s : Fin n, Fin (N s),
      (∫ t in lexVoronoiRegion (Ω r) (z r) (m r), ρ_i r t * (t - z r (m r)) ^ 2) *
          ∏ s ∈ Finset.univ.erase r, ∫ t in lexVoronoiRegion (Ω s) (z s) (m s), ρ_i s t =
        ∏ s : Fin n, g s (m s) := by
    intro m
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ g s (m s)) (Finset.mem_univ r)]
    simp only [g, ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun s hs ↦ by simp [Finset.ne_of_mem_erase hs]
  have hreindex :
      (∑ k : Fin (∏ i : Fin n, N i),
          (∫ t in lexVoronoiRegion (Ω r) (z r) (indexMatrix N r k),
              ρ_i r t * (t - z r (indexMatrix N r k)) ^ 2) *
            ∏ s ∈ Finset.univ.erase r,
              ∫ t in lexVoronoiRegion (Ω s) (z s) (indexMatrix N s k), ρ_i s t) =
        ∑ m : ∀ s : Fin n, Fin (N s), ∏ s : Fin n, g s (m s) := by
    refine Fintype.sum_equiv (multiIndexEquiv N) _ _ fun k ↦ ?_
    simpa only [indexMatrix_eq] using hprod_g (multiIndexEquiv N k)
  rw [hreindex, ← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun s ↦ ∑ j : Fin (N s), g s j) (Finset.mem_univ r)]
  congr 1
  · simp only [g, ↓reduceIte, energyK_eq_energyF_lexVoronoiRegion (hz_inj r), energyF_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine setIntegral_congr_fun (measurableSet_lexVoronoiRegion (hΩ r) (z r) j) fun t _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  · refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [g, Finset.ne_of_mem_erase hs, ↓reduceIte]
    rw [← integral_iUnion_fintype (measurableSet_lexVoronoiRegion (hΩ s) (z s))
        (pairwise_disjoint_lexVoronoiRegion (Ω s) (z s))
        (fun j ↦ (hρ s).mono_set (lexVoronoiRegion_subset (Ω s) (z s) j)),
      iUnion_lexVoronoiRegion (Ω s) (z s)]

/-- **Additive product energy formula for probability densities**: when every marginal density
`ρ_i i` integrates to `1` on `Ω i`, the quantization energy of the product tessellation is the
sum of the 1D quantization energies. -/
theorem energyK_productGenerator_of_probDensity {n : ℕ} {N : Fin n → ℕ} {Ω : Fin n → Set ℝ}
    {ρ_i : Fin n → ℝ → ℝ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ∀ i : Fin n, Fin (N i) → ℝ}
    (hN : ∀ i, 0 < N i)
    (hΩ : ∀ i, MeasurableSet (Ω i))
    (h_indep : ∀ x ∈ productRegion Ω, ρ x = ∏ i : Fin n, ρ_i i (x i))
    (hz_inj : ∀ i, Function.Injective (z i))
    (hρ : ∀ i, IntegrableOn (ρ_i i) (Ω i) volume)
    (hρx : ∀ i, IntegrableOn (fun t : ℝ ↦ t * ρ_i i t) (Ω i) volume)
    (hρ2 : ∀ i, IntegrableOn (fun t : ℝ ↦ ρ_i i t * t ^ 2) (Ω i) volume)
    (hprob : ∀ i, ∫ t in Ω i, ρ_i i t = 1) :
    energyK (productRegion Ω) ρ (productGenerator z) =
      ∑ r : Fin n, energyK (Ω r) (ρ_i r) (z r) := by
  rw [energyK_productGenerator hN hΩ h_indep hz_inj hρ hρx hρ2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [hprob]

end ProductEnergy

end Papers.arxiv_2203_15507

end
