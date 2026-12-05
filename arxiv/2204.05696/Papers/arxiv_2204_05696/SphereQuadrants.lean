module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v1, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Spherical
public import Papers.arxiv_2204_05696.Defs

/-!
# Positive Definite Functions and Hemisphere Integration on Sphere Quadrants $\mathbb{S}^d_{k,+}$

Formalizes the sphere-quadrant geometry, sign-folding surface integration, double-integral
nonnegativity, sufficiency of nonnegative Fourier--Gegenbauer coefficients on $\mathbb{S}^d_{k,+}$,
and the repaired even-profile necessity on the closed upper hemisphere $\mathbb{S}^d_{d+1,+}$ from
Section 3 of Buhmann and Xu, *Positive definite functions on a regular domain*
(`arXiv:2204.05696v1`, `main.tex`, `\label{thm: PDF-Sk}`,
`\label{eq:intSS=intS}`), under standard Lean axioms.

Strict positive definiteness (`\label{thm: SPDF-Sk}`) and the compiling counterexamples for
Section 3 are proved in `Papers.«arxiv-2204.05696».QuadrantStrictPosDef`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `sphereQuadrant`, `openSphereQuadrant`, `sphereFold`: closed and open sphere quadrants
  $\mathbb{S}^d_{k,+}$, $\mathring{\mathbb{S}}^d_{k,+}$, and sign-folding map
  $\xi \mapsto \xi_{k,+}$, together with antipodal-pair geometry across `k = 1`, `k = 2`, and
  `3 ≤ k`.
* `toSphere_sphereEquator_last_eq_zero`, `integral_toSphere_inner_sphereFold`,
  `integral_toSphere_hemisphere_reflection`, `integral_toSphere_eq_four_mul_hemisphere_of_even`,
  `double_integral_sphereQuadrant_nonneg`: equator nullity, hemisphere reflection identity
  `\label{eq:intSS=intS}`, and double-integral nonnegativity on quadrants.
* `isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_openSphereQuadrant_of_gegenbauerCoeff_nonneg`,
  `gegenbauerCoeff_nonneg_of_isPosDefOnDomain_upperHemisphere_of_even`,
  `isPosDefOnDomain_upperHemisphere_iff_of_even`,
  `isPosDefOnDomain_upperHemisphere_iff_sphere_of_even`: sufficiency of nonnegative
  Fourier--Gegenbauer coefficients on $\mathbb{S}^d_{k,+}$ and repaired `iff` on
  $\mathbb{S}^d_{d+1,+}$ for even continuous profiles.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v1`), Section 3 (lines 452--530):
  - Sphere quadrants $\mathbb{S}^d_{k,+}$ (lines 455--464):
    `sphereQuadrant`, `openSphereQuadrant`.
  - Equation `\label{eq:intSS=intS}` (lines 480--515):
    `integral_toSphere_inner_sphereFold`, `integral_toSphere_hemisphere_reflection`,
    `integral_toSphere_eq_four_mul_hemisphere_of_even`.
  - Theorem `\label{thm: PDF-Sk}` (lines 470--530):
    `isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg`,
    `isPosDefOnDistDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg`,
    `gegenbauerCoeff_nonneg_of_isPosDefOnDomain_upperHemisphere_of_even`,
    `isPosDefOnDomain_upperHemisphere_iff_of_even`,
    `isPosDefOnDomain_upperHemisphere_iff_sphere_of_even`.

## Formalization notes

* **Theorem `\label{thm: PDF-Sk}` (`arXiv:2204.05696v1`, `main.tex`, lines 470--530)**: The
  converse claim $\Phi(\mathbb{S}^d_{d+1,+}) = \Phi(\mathbb{S}^d)$ for arbitrary continuous
  functions $f$ on $[-1, 1]$ fails even for $d = 2$ because splitting $f = f_e + f_o$ (lines
  524--528) does not preserve membership in $\Phi(\mathbb{S}^d_{d+1,+})$ (counterexample proved in
  `Papers.«arxiv-2204.05696».QuadrantStrictPosDef`). Here we prove the sharp repaired necessity and
  equivalence for all even continuous profiles (`isPosDefOnDomain_upperHemisphere_iff_of_even`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 1: Sphere quadrants, reflections, and antipodal geometry -/

section SphereQuadrantGeometry

/-- The closed sphere quadrant $\mathbb{S}^d_{k,+} \subseteq \mathbb{S}^d$, consisting of unit
vectors $\xi \in \mathbb{R}^{d+1}$ whose coordinates with 1-based index $\ge k$ (`k ≤ i.1 + 1`)
are nonnegative. In particular `k = 1` is the positive orthant and `k = d + 1` is the closed upper
hemisphere. -/
@[expose] def sphereQuadrant (d k : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {ξ | ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 ≤ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i}

/-- Definitional unfolding of `sphereQuadrant`. -/
theorem sphereQuadrant_def (d k : ℕ) :
    sphereQuadrant d k =
      {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 ≤ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i} := rfl

/-- Membership characterization for `sphereQuadrant`. -/
@[simp, grind =]
theorem mem_sphereQuadrant {d k : ℕ}
    {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    ξ ∈ sphereQuadrant d k ↔
      ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 ≤ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i := Iff.rfl

/-- The open sphere quadrant $\mathring{\mathbb{S}}^d_{k,+} \subseteq \mathbb{S}^d$, consisting of
unit vectors whose coordinates with 1-based index $\ge k$ are strictly positive. -/
@[expose] def openSphereQuadrant (d k : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {ξ | ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 < (ξ : EuclideanSpace ℝ (Fin (d + 1))) i}

/-- Definitional unfolding of `openSphereQuadrant`. -/
theorem openSphereQuadrant_def (d k : ℕ) :
    openSphereQuadrant d k =
      {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 < (ξ : EuclideanSpace ℝ (Fin (d + 1))) i} := rfl

/-- Membership characterization for `openSphereQuadrant`. -/
@[simp, grind =]
theorem mem_openSphereQuadrant {d k : ℕ}
    {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    ξ ∈ openSphereQuadrant d k ↔
      ∀ i : Fin (d + 1), k ≤ i.1 + 1 → 0 < (ξ : EuclideanSpace ℝ (Fin (d + 1))) i := Iff.rfl

/-- Every open sphere quadrant is contained in the corresponding closed sphere quadrant. -/
theorem openSphereQuadrant_subset_sphereQuadrant (d k : ℕ) :
    openSphereQuadrant d k ⊆ sphereQuadrant d k :=
  fun _ hξ i hi ↦ (hξ i hi).le

/-- Monotonicity of `sphereQuadrant d` in `k`. -/
theorem sphereQuadrant_mono (d : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    sphereQuadrant d k₁ ⊆ sphereQuadrant d k₂ :=
  fun _ hξ i hi ↦ hξ i (hk.trans hi)

/-- Monotonicity of `openSphereQuadrant d` in `k`. -/
theorem openSphereQuadrant_mono (d : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    openSphereQuadrant d k₁ ⊆ openSphereQuadrant d k₂ :=
  fun _ hξ i hi ↦ hξ i (hk.trans hi)

/-- Membership in `sphereQuadrant d 1` means all coordinates are nonnegative. -/
theorem sphereQuadrant_one_iff (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ξ ∈ sphereQuadrant d 1 ↔ ∀ i : Fin (d + 1), 0 ≤ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i := by
  simp

private lemma eq_fin_last_of_add_one_le {d : ℕ} {i : Fin (d + 1)} (hi : d + 1 ≤ i.1 + 1) :
    i = Fin.last d := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)

/-- The closed upper hemisphere `sphereQuadrant d (d + 1)` consists of unit vectors with
nonnegative inner product against `EuclideanSpace.single (Fin.last d) 1`. -/
theorem sphereQuadrant_add_one_eq_setOf_inner (d : ℕ) :
    sphereQuadrant d (d + 1) =
      {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        0 ≤ ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
          EuclideanSpace.single (Fin.last d) (1 : ℝ)⟫} := by
  ext ξ
  simp only [mem_sphereQuadrant, mem_ofPred_eq, EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun h ↦ h (Fin.last d) (by simp), fun h i hi ↦ (eq_fin_last_of_add_one_le hi) ▸ h⟩

/-- The open upper hemisphere `openSphereQuadrant d (d + 1)` consists of unit vectors with
strictly positive inner product against `EuclideanSpace.single (Fin.last d) 1`. -/
theorem openSphereQuadrant_add_one_eq_setOf_inner (d : ℕ) :
    openSphereQuadrant d (d + 1) =
      {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
        0 < ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
          EuclideanSpace.single (Fin.last d) (1 : ℝ)⟫} := by
  ext ξ
  simp only [mem_openSphereQuadrant, mem_ofPred_eq, EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun h ↦ h (Fin.last d) (by simp), fun h i hi ↦ (eq_fin_last_of_add_one_le hi) ▸ h⟩

/-- Every closed sphere quadrant `sphereQuadrant d k` is closed in the unit sphere. -/
theorem isClosed_sphereQuadrant (d k : ℕ) : IsClosed (sphereQuadrant d k) := by
  have hEq : sphereQuadrant d k =
      ⋂ i : {i : Fin (d + 1) // k ≤ i.1 + 1},
        {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
          0 ≤ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i.1} := by
    ext ξ; simp [mem_sphereQuadrant]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i.1).comp continuous_subtype_val

/-- Every closed sphere quadrant `sphereQuadrant d k` is compact. -/
theorem isCompact_sphereQuadrant (d k : ℕ) : IsCompact (sphereQuadrant d k) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ 1)
  exact (isClosed_sphereQuadrant d k).isCompact

/-- Every open sphere quadrant `openSphereQuadrant d k` is open in the unit sphere. -/
theorem isOpen_openSphereQuadrant (d k : ℕ) : IsOpen (openSphereQuadrant d k) := by
  have hEq : openSphereQuadrant d k =
      ⋂ i : {i : Fin (d + 1) // k ≤ i.1 + 1},
        {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
          0 < (ξ : EuclideanSpace ℝ (Fin (d + 1))) i.1} := by
    ext ξ; simp [mem_openSphereQuadrant]
  rw [hEq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i.1).comp continuous_subtype_val

private lemma sphere_inner_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ η : sphere (0 : E) 1) : ⟪(ξ : E), (η : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (ξ : E) (η : E)

/-- For `1 ≤ d` and any `k : ℕ`, the open sphere quadrant `openSphereQuadrant d k` is infinite. -/
theorem infinite_openSphereQuadrant {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (openSphereQuadrant d k).Infinite := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let v : ℝ → E := fun t ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ if i = 0 then t else 1
  have hv_pos (t : ℝ) (ht : 0 < t) (j : Fin (d + 1)) : 0 < v t j := by
    change 0 < if j = 0 then t else 1; split_ifs <;> linarith
  have hv_ne (t : ℝ) (ht : 0 < t) : v t ≠ 0 := fun h ↦ by
    have h0 := hv_pos t ht 0; rw [h] at h0; simp at h0
  let u : Ioi (0 : ℝ) → openSphereQuadrant d k := fun t ↦
    ⟨⟨‖v t.1‖⁻¹ • v t.1, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne t.1 t.2))]⟩,
      fun j _ ↦ mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hv_ne t.1 t.2))) (hv_pos t.1 t.2 j)⟩
  have hu_inj : Function.Injective u := fun t₁ t₂ h ↦ by
    have hcoe := congrArg (fun x : openSphereQuadrant d k ↦ (x.1 : E)) h
    have hv0 (t : Ioi (0 : ℝ)) : ((u t).1 : E) 0 = ‖v t.1‖⁻¹ * t.1 := by
      change ‖v t.1‖⁻¹ * (if (0 : Fin (d + 1)) = 0 then t.1 else 1) = _
      simp
    have hne10 : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := fun hc ↦ by
      have := congrArg Fin.val hc; simp at this
    have hv1 (t : Ioi (0 : ℝ)) : ((u t).1 : E) ⟨1, by omega⟩ = ‖v t.1‖⁻¹ := by
      change ‖v t.1‖⁻¹ * (if (⟨1, by omega⟩ : Fin (d + 1)) = 0 then t.1 else 1) = _
      rw [ite_eq_right (fun h ↦ absurd h hne10), mul_one]
    have h0 : ‖v t₁.1‖⁻¹ * t₁.1 = ‖v t₂.1‖⁻¹ * t₂.1 := by
      simpa only [hv0] using congrArg (fun z : E ↦ z 0) hcoe
    have h1 : ‖v t₁.1‖⁻¹ = ‖v t₂.1‖⁻¹ := by
      simpa only [hv1] using congrArg (fun z : E ↦ z ⟨1, by omega⟩) hcoe
    rw [h1] at h0
    exact Subtype.ext (mul_left_cancel₀
      (inv_ne_zero (norm_ne_zero_iff.mpr (hv_ne t₂.1 t₂.2))) h0)
  have : Infinite (Ioi (0 : ℝ)) := (Ioi_infinite (0 : ℝ)).to_subtype
  exact Set.infinite_coe_iff.mp (Infinite.of_injective u hu_inj)

/-- For `1 ≤ d` and any `k : ℕ`, the closed sphere quadrant `sphereQuadrant d k` is infinite. -/
theorem infinite_sphereQuadrant {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : (sphereQuadrant d k).Infinite :=
  (infinite_openSphereQuadrant hd k).mono (openSphereQuadrant_subset_sphereQuadrant d k)

/-- For `1 ≤ d` and any `k : ℕ`, `openSphereQuadrant d k` is nontrivial. -/
theorem nontrivial_openSphereQuadrant {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Nontrivial (openSphereQuadrant d k) := by
  have : Infinite (openSphereQuadrant d k) := (infinite_openSphereQuadrant hd k).to_subtype
  exact inferInstance

/-- For `1 ≤ d` and any `k : ℕ`, `sphereQuadrant d k` is nontrivial. -/
theorem nontrivial_sphereQuadrant {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Nontrivial (sphereQuadrant d k) := by
  have : Infinite (sphereQuadrant d k) := (infinite_sphereQuadrant hd k).to_subtype
  exact inferInstance

/-- Whenever `k ≤ d + 1`, `openSphereQuadrant d k` contains no antipodal pairs. -/
theorem antipodeFree_openSphereQuadrant {d k : ℕ} (hk : k ≤ d + 1)
    (ξ η : openSphereQuadrant d k) :
    (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ≠ -(η.1 : EuclideanSpace ℝ (Fin (d + 1))) := by
  intro h
  have hlast_ξ := ξ.2 (Fin.last d) (by simpa using hk)
  have hlast_η := η.2 (Fin.last d) (by simpa using hk)
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) h
  simp only [PiLp.neg_apply] at heq; linarith

/-- The closed positive orthant `sphereQuadrant d 1` contains no antipodal pairs. -/
theorem antipodeFree_sphereQuadrant_one (d : ℕ) (ξ η : sphereQuadrant d 1) :
    (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) ≠ -(η.1 : EuclideanSpace ℝ (Fin (d + 1))) := by
  intro h
  have hzero : (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
    ext i
    have hξ := (sphereQuadrant_one_iff d ξ.1).mp ξ.2 i
    have hη := (sphereQuadrant_one_iff d η.1).mp η.2 i
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v i) h
    simp only [PiLp.neg_apply] at heq
    simp only [PiLp.zero_apply]; linarith
  have hn := mem_sphere_zero_iff_norm.mp ξ.1.2
  rw [hzero, norm_zero] at hn; norm_num at hn

/-- On `sphereQuadrant d 2`, the only possible antipodal pair is `±e₀`
(`EuclideanSpace.single 0 1`). -/
theorem atMostOneAntipodalPair_sphereQuadrant_two {d : ℕ} (ξ η : sphereQuadrant d 2)
    (h : (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) = -(η.1 : EuclideanSpace ℝ (Fin (d + 1)))) :
    (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) = EuclideanSpace.single 0 (1 : ℝ) ∨
      (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) = -EuclideanSpace.single 0 (1 : ℝ) := by
  have htail (i : Fin (d + 1)) (hi : i ≠ 0) :
      (ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) i = 0 := by
    have h2 : 2 ≤ i.1 + 1 := by
      have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); omega
    have hξ := ξ.2 i h2; have hη := η.2 i h2
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v i) h
    simp only [PiLp.neg_apply] at heq; linarith
  have hsq_sum : ∑ i : Fin (d + 1), ((ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2 = 1 := by
    have hn := mem_sphere_zero_iff_norm.mp ξ.1.2
    rw [EuclideanSpace.norm_eq] at hn
    have hsq := congrArg (· ^ 2) hn
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have h0sq : ((ξ.1 : EuclideanSpace ℝ (Fin (d + 1))) 0) ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [htail i (Finset.ne_of_mem_erase hi), zero_pow (by omega)],
      add_zero] at hsq_sum
    exact hsq_sum
  rcases sq_eq_one_iff.mp h0sq with h1 | hm1
  · left; ext i; by_cases hi : i = 0
    · subst hi; simp [h1]
    · simp [htail i hi, hi]
  · right; ext i; by_cases hi : i = 0
    · subst hi; simp [hm1]
    · simp [htail i hi, hi]

/-- The standard basis vector `e₀ = EuclideanSpace.single 0 1` lies in `sphereQuadrant d k`
whenever `2 ≤ k`. -/
theorem single_zero_mem_sphereQuadrant_of_two_le {d k : ℕ} (hk : 2 ≤ k) :
    (⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∈
      sphereQuadrant d k := fun i hi ↦ by
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi; omega
  simp [hi0]

/-- The antipodal basis vector `-e₀ = -EuclideanSpace.single 0 1` lies in `sphereQuadrant d k`
whenever `2 ≤ k`. -/
theorem neg_single_zero_mem_sphereQuadrant_of_two_le {d k : ℕ} (hk : 2 ≤ k) :
    (⟨-EuclideanSpace.single 0 (1 : ℝ), by simp⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∈
      sphereQuadrant d k := fun i hi ↦ by
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi; omega
  simp [hi0]

/-- For `2 ≤ d` and `3 ≤ k`, the entire `(0, 1)`-equator circle `equatorCircle` lies inside
`sphereQuadrant d k`. -/
theorem equatorCircle_mem_sphereQuadrant {d k : ℕ} (hd : 2 ≤ d) (hk : 3 ≤ k) (θ : ℝ) :
    equatorCircle (by omega : 1 ≤ d) θ ∈ sphereQuadrant d k :=
  fun i hi ↦ by rw [equatorCircle_apply_of_two_le (by omega) θ (by omega)]

/-- The sign-folding map `ξ ↦ ξ_{k,+}` on $\mathbb{S}^d$, taking absolute values on coordinates
with 1-based index `≥ k` (`k ≤ i.1 + 1`). -/
def sphereFold (d k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  ⟨WithLp.toLp 2 (fun i : Fin (d + 1) ↦ if k ≤ i.1 + 1 then |(ξ : EuclideanSpace ℝ (Fin (d + 1))) i|
      else (ξ : EuclideanSpace ℝ (Fin (d + 1))) i), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hnorm := mem_sphere_zero_iff_norm.mp ξ.2
    rw [EuclideanSpace.norm_eq] at hnorm
    convert hnorm using 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |if k ≤ i.1 + 1 then |(ξ : EuclideanSpace ℝ (Fin (d + 1))) i| else
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) i| ^ 2 =
      |(ξ : EuclideanSpace ℝ (Fin (d + 1))) i| ^ 2
    split_ifs <;> simp⟩

/-- Definitional unfolding of `sphereFold`. -/
theorem sphereFold_def (d k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphereFold d k ξ : EuclideanSpace ℝ (Fin (d + 1))) =
      WithLp.toLp 2 (fun i : Fin (d + 1) ↦
        if k ≤ i.1 + 1 then |(ξ : EuclideanSpace ℝ (Fin (d + 1))) i|
        else (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) := by rfl

/-- Coordinate evaluation of `sphereFold`. -/
@[simp, grind =]
theorem coe_sphereFold_apply (d k : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (i : Fin (d + 1)) :
    (sphereFold d k ξ : EuclideanSpace ℝ (Fin (d + 1))) i =
      if k ≤ i.1 + 1 then |(ξ : EuclideanSpace ℝ (Fin (d + 1))) i|
      else (ξ : EuclideanSpace ℝ (Fin (d + 1))) i := by rfl

/-- `sphereFold d k ξ` always belongs to `sphereQuadrant d k`. -/
theorem sphereFold_mem_sphereQuadrant (d k : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphereFold d k ξ ∈ sphereQuadrant d k := fun i hi ↦ by
  rw [coe_sphereFold_apply, ite_eq_left hi]; exact abs_nonneg _

/-- `sphereFold d k` fixes every point of `sphereQuadrant d k`. -/
theorem sphereFold_eq_self {d k : ℕ} {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hξ : ξ ∈ sphereQuadrant d k) : sphereFold d k ξ = ξ := by
  ext i; rw [coe_sphereFold_apply]; split_ifs with hi
  · exact abs_of_nonneg (hξ i hi)
  · rfl

/-- `sphereFold d k` is continuous on the unit sphere. -/
theorem continuous_sphereFold (d k : ℕ) : Continuous (sphereFold d k) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  by_cases hi : k ≤ i.1 + 1
  · simp only [hi, ↓reduceIte]
    exact continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i).comp
      continuous_subtype_val)
  · simp only [hi, ↓reduceIte]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i).comp continuous_subtype_val

private def coordSignFlipEquiv (d : ℕ) (p : Fin (d + 1) → Prop) [DecidablePred p] :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (fun i ↦ if p i then -x i else x i)
  invFun x := WithLp.toLp 2 (fun i ↦ if p i then -x i else x i)
  left_inv x := by
    ext i
    change (if p i then -(if p i then -x i else x i) else (if p i then -x i else x i)) = x i
    split_ifs <;> ring
  right_inv x := by
    ext i
    change (if p i then -(if p i then -x i else x i) else (if p i then -x i else x i)) = x i
    split_ifs <;> ring
  map_add' x y := by
    ext i
    change (if p i then -(x i + y i) else x i + y i) =
      (if p i then -x i else x i) + (if p i then -y i else y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if p i then -(c * x i) else c * x i) = c * (if p i then -x i else x i)
    split_ifs <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |if p i then -x i else x i| ^ 2 = |x i| ^ 2
    split_ifs <;> simp

private lemma coordSignFlipEquiv_apply (d : ℕ) (p : Fin (d + 1) → Prop) [DecidablePred p]
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    coordSignFlipEquiv d p x i = if p i then -x i else x i := rfl

end SphereQuadrantGeometry

/-! ### Section 2: Hemisphere reflection integration and $\Phi(\mathbb{S}^d_{k,+})$ -/

section HemisphereIntegrationAndPDF

private lemma mem_sphere_of_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    U x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  simpa using hx

private def unitSphereMeasurableEquiv (d : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ᵐ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 where
  toFun := Subtype.map U fun _ hx ↦ mem_sphere_of_linearIsometryEquiv U hx
  invFun := Subtype.map U.symm fun _ hx ↦ mem_sphere_of_linearIsometryEquiv U.symm hx
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv x := Subtype.ext (U.apply_symm_apply x.1)
  measurable_toFun := U.continuous.measurable.subtype_map
    (fun _ hx ↦ mem_sphere_of_linearIsometryEquiv U hx)
  measurable_invFun := U.symm.continuous.measurable.subtype_map
    (fun _ hx ↦ mem_sphere_of_linearIsometryEquiv U.symm hx)

private lemma coe_unitSphereMeasurableEquiv (d : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (unitSphereMeasurableEquiv d U x : EuclideanSpace ℝ (Fin (d + 1))) = U x.1 := rfl

private lemma measurePreserving_unitSphereMeasurableEquiv (d : ℕ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    MeasurePreserving (unitSphereMeasurableEquiv d U)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  refine ⟨(unitSphereMeasurableEquiv d U).measurable, ?_⟩
  have hcoe : ⇑(unitSphereMeasurableEquiv d U) =
      Subtype.map U fun _ hx ↦ mem_sphere_of_linearIsometryEquiv U hx := rfl
  rw [hcoe, U.map_toSphere, U.measurePreserving.map_eq]

/-- On $\mathbb{S}^d$ ($1 \le d$), the equator `{ξ | ξ.1 (Fin.last d) = 0}` has zero `toSphere`
measure. -/
theorem toSphere_sphereEquator_last_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        {ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
          (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let eLast : S := ⟨EuclideanSpace.single (Fin.last d) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩
  have hmap := MvPolynomial.map_inner_toSphere_fin_succ hd eLast
  have hmeas : Measurable (fun η : S ↦ ⟪(eLast : E), (η : E)⟫) := by fun_prop
  have hpre : (fun η : S ↦ ⟪(eLast : E), (η : E)⟫) ⁻¹' ({0} : Set ℝ) =
      {η : S | (η : E) (Fin.last d) = 0} := by
    ext η; change ⟪EuclideanSpace.single (Fin.last d) (1 : ℝ), (η : E)⟫ = 0 ↔ _
    simp [EuclideanSpace.inner_single_left]
  rw [← hpre, ← Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ)), hmap,
    withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
  simp

/-- **Folded spherical double-integral identity**: for any `d k : ℕ`, any `g : ℝ → ℝ`, and any
pole `e ∈ 𝕊^d`,
`∫ η, ∫ ξ, g ⟪ξ, sphereFold d k η⟫ ∂toSphere ∂toSphere =
  roundSphereVolume d * ∫ ξ, g ⟪ξ, e⟫ ∂toSphere`. -/
theorem integral_toSphere_inner_sphereFold (d k : ℕ) (g : ℝ → ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
            (sphereFold d k η : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      TauCeti.roundSphereVolume d *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (e : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μS : Measure S := (volume : Measure E).toSphere
  have hinner_eq (η : S) :
      ∫ ξ : S, g ⟪(ξ : E), (sphereFold d k η : E)⟫ ∂μS =
        ∫ ξ : S, g ⟪(ξ : E), (e : E)⟫ ∂μS := by
    let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((sphereFold d k η : E) - (e : E)))ᗮ.reflection
    have hUcoe : U (sphereFold d k η : E) = (e : E) :=
      Submodule.reflection_sub
        ((norm_eq_of_mem_sphere (sphereFold d k η)).trans (norm_eq_of_mem_sphere e).symm)
    have hmp := measurePreserving_unitSphereMeasurableEquiv d U
    have hEq : ∀ ξ : S, g ⟪(ξ : E), (sphereFold d k η : E)⟫ =
        g ⟪(unitSphereMeasurableEquiv d U ξ : E), (e : E)⟫ := fun ξ ↦ by
      rw [coe_unitSphereMeasurableEquiv, ← hUcoe, U.inner_map_map]
    simp_rw [hEq]
    exact hmp.integral_comp (unitSphereMeasurableEquiv d U).measurableEmbedding
      (fun ξ : S ↦ g ⟪(ξ : E), (e : E)⟫)
  dsimp only [μS, S, E] at hinner_eq
  simp_rw [hinner_eq]
  rw [integral_const, smul_eq_mul]
  rw [MvPolynomial.toSphere_volume_fin_succ_real_univ d]

private abbrev sphereLtZeroHemisphere (d : ℕ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {ξ | (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) < 0}

private abbrev sphereGtZeroHemisphere (d : ℕ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {ξ | 0 < (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)}

private lemma hemisphere_union_partition (d : ℕ) :
    MeasurableSet (sphereQuadrant d (d + 1)) ∧
      MeasurableSet (sphereLtZeroHemisphere d) ∧
      Disjoint (sphereQuadrant d (d + 1)) (sphereLtZeroHemisphere d) ∧
      sphereQuadrant d (d + 1) ∪ sphereLtZeroHemisphere d = univ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  refine ⟨(isClosed_sphereQuadrant d (d + 1)).measurableSet,
    (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).comp
      continuous_subtype_val) continuous_const).measurableSet, ?_, ?_⟩
  · rw [disjoint_left]; intro ξ h1 h2
    exact not_lt_of_ge (h1 (Fin.last d) (by simp)) h2
  · ext ξ
    simp only [mem_union, mem_sphereQuadrant, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_or_ge ((ξ : E) (Fin.last d)) 0 with h | h
    · right; exact h
    · left; intro i hi; rw [eq_fin_last_of_add_one_le hi]; exact h

private lemma sphereGtZeroHemisphere_ae_eq_quadrant {d : ℕ} (hd : 1 ≤ d) :
    MeasurableSet (sphereGtZeroHemisphere d) ∧
      sphereGtZeroHemisphere d =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere]
        sphereQuadrant d (d + 1) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  refine ⟨(isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).comp
        continuous_subtype_val)).measurableSet, ?_⟩
  have hsdiff : sphereQuadrant d (d + 1) \ sphereGtZeroHemisphere d =
      {ξ : S | (ξ : E) (Fin.last d) = 0} := by
    ext ξ; simp only [Set.mem_sdiff, mem_sphereQuadrant, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (h1 (Fin.last d) (by simp)),
      fun h0 ↦ ⟨fun i hi ↦ (eq_fin_last_of_add_one_le hi) ▸ h0.ge, not_lt.mpr h0.le⟩⟩
  have hsub : sphereGtZeroHemisphere d ⊆ sphereQuadrant d (d + 1) :=
    fun ξ hξ i hi ↦ (eq_fin_last_of_add_one_le hi) ▸ le_of_lt hξ
  have hdiff_empty : sphereGtZeroHemisphere d \ sphereQuadrant d (d + 1) = ∅ := by
    ext ξ; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun h ↦ hsub h
  rw [ae_eq_set]
  exact ⟨by rw [hdiff_empty, measure_empty],
    by rw [hsdiff]; exact toSphere_sphereEquator_last_eq_zero hd⟩

private lemma integral_toSphere_split_last {d : ℕ} (hd : 1 ≤ d)
    (F : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (hF : Integrable F (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, F ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      (∫ ξ in sphereQuadrant d (d + 1), F ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) +
        ∫ ξ in sphereQuadrant d (d + 1), F (-ξ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μS := (volume : Measure E).toSphere
  obtain ⟨-, hQlt_meas, hdisj, hunion⟩ := hemisphere_union_partition d
  obtain ⟨hQgt_meas, hQgt_ae⟩ := sphereGtZeroHemisphere_ae_eq_quadrant hd
  have h1 : ∫ ξ, F ξ ∂μS =
      (∫ ξ in sphereQuadrant d (d + 1), F ξ ∂μS) +
        ∫ ξ in sphereLtZeroHemisphere d, F ξ ∂μS := by
    rw [← setIntegral_univ, ← hunion]
    exact setIntegral_union hdisj hQlt_meas hF.integrableOn hF.integrableOn
  let negL : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let negEq := unitSphereMeasurableEquiv d negL
  have hmp_neg := measurePreserving_unitSphereMeasurableEquiv d negL
  have hnegL (x : E) : negL x = -x := rfl
  have himg : negEq ⁻¹' sphereLtZeroHemisphere d = sphereGtZeroHemisphere d := by
    ext ξ
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, coe_unitSphereMeasurableEquiv,
      hnegL, PiLp.neg_apply, neg_lt_zero]
  have h2 : ∫ ξ in sphereLtZeroHemisphere d, F ξ ∂μS =
      ∫ ξ in sphereQuadrant d (d + 1), F (-ξ) ∂μS := by
    rw [← hmp_neg.setIntegral_preimage_emb negEq.measurableEmbedding F (sphereLtZeroHemisphere d),
      himg]
    refine (setIntegral_congr_fun hQgt_meas fun ξ _ ↦ ?_).trans
      (setIntegral_congr_set hQgt_ae)
    have hneg : negEq ξ = -ξ := Subtype.ext (by rw [coe_unitSphereMeasurableEquiv, hnegL]; rfl)
    rw [hneg]
  rw [h1, h2]

private lemma integral_toSphere_fold_last {d : ℕ} (hd : 1 ≤ d)
    (F : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (hF : Integrable (fun η ↦ F (sphereFold d (d + 1) η))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, F (sphereFold d (d + 1) η)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      2 * ∫ η in sphereQuadrant d (d + 1), F η
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μS := (volume : Measure E).toSphere
  obtain ⟨hQ_meas, hQlt_meas, hdisj, hunion⟩ := hemisphere_union_partition d
  obtain ⟨hQgt_meas, hQgt_ae⟩ := sphereGtZeroHemisphere_ae_eq_quadrant hd
  have h1 : ∫ η, F (sphereFold d (d + 1) η) ∂μS =
      (∫ η in sphereQuadrant d (d + 1), F (sphereFold d (d + 1) η) ∂μS) +
        ∫ η in sphereLtZeroHemisphere d, F (sphereFold d (d + 1) η) ∂μS := by
    rw [← setIntegral_univ, ← hunion]
    exact setIntegral_union hdisj hQlt_meas hF.integrableOn hF.integrableOn
  have hQ_eq : ∫ η in sphereQuadrant d (d + 1), F (sphereFold d (d + 1) η) ∂μS =
      ∫ η in sphereQuadrant d (d + 1), F η ∂μS :=
    setIntegral_congr_fun hQ_meas fun η hη ↦ by rw [sphereFold_eq_self hη]
  let flipLast := coordSignFlipEquiv d (fun i ↦ i = Fin.last d)
  let flipEq := unitSphereMeasurableEquiv d flipLast
  have hmp_last := measurePreserving_unitSphereMeasurableEquiv d flipLast
  have himg : flipEq ⁻¹' sphereLtZeroHemisphere d = sphereGtZeroHemisphere d := by
    ext η
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, coe_unitSphereMeasurableEquiv,
      coordSignFlipEquiv_apply, ite_eq_left rfl, neg_lt_zero]
  have hQlt_eq : ∫ η in sphereLtZeroHemisphere d, F (sphereFold d (d + 1) η) ∂μS =
      ∫ η in sphereQuadrant d (d + 1), F η ∂μS := by
    rw [← hmp_last.setIntegral_preimage_emb flipEq.measurableEmbedding
        (fun η ↦ F (sphereFold d (d + 1) η)) (sphereLtZeroHemisphere d), himg]
    refine (setIntegral_congr_fun hQgt_meas fun η hη ↦ ?_).trans
      (setIntegral_congr_set hQgt_ae)
    have hfold_flip : sphereFold d (d + 1) (flipEq η) = η := by
      ext i; rw [coe_sphereFold_apply]
      by_cases hi : d + 1 ≤ i.1 + 1
      · have hieq := eq_fin_last_of_add_one_le hi; subst hieq
        rw [ite_eq_left hi, coe_unitSphereMeasurableEquiv, coordSignFlipEquiv_apply,
          ite_eq_left rfl, abs_neg, abs_of_pos hη]
      · have hne : i ≠ Fin.last d := fun hc ↦ hi (by subst hc; simp)
        rw [ite_eq_right hi, coe_unitSphereMeasurableEquiv, coordSignFlipEquiv_apply,
          ite_eq_right hne]
    rw [hfold_flip]
  rw [h1, hQ_eq, hQlt_eq, two_mul]

/-- **General hemisphere reflection identity**: for `1 ≤ d`, continuous `g` on `[-1, 1]`, and any
pole `e ∈ 𝕊^d`,
$$\omega_d \int_{\mathbb{S}^d} g(\langle \xi, e \rangle)\,d\sigma(\xi)
  = 2 \int_{\mathbb{S}^d_{d+1,+}} \int_{\mathbb{S}^d_{d+1,+}}
    \bigl(g(\langle \xi, \eta \rangle) + g(-\langle \xi, \eta \rangle)\bigr)\,
    d\sigma(\eta)\,d\sigma(\xi).$$ -/
theorem integral_toSphere_hemisphere_reflection {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.roundSphereVolume d *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (e : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      2 * ∫ ξ in sphereQuadrant d (d + 1), ∫ η in sphereQuadrant d (d + 1),
        (g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
          g (-⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μS : Measure S := (volume : Measure E).toSphere
  have hfin : IsFiniteMeasure μS := by
    change IsFiniteMeasure (volume : Measure E).toSphere
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure d]
    exact ⟨by simp⟩
  let Q := sphereQuadrant d (d + 1)
  have hQ_meas : MeasurableSet Q := (isClosed_sphereQuadrant d (d + 1)).measurableSet
  have hcont_inner : Continuous (fun p : S × S ↦ ⟪(p.1 : E), (p.2 : E)⟫) :=
    continuous_inner.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hG_cont : Continuous (fun p : S × S ↦ g ⟪(p.1 : E), (p.2 : E)⟫) :=
    hg.comp_continuous hcont_inner fun p ↦ sphere_inner_mem_Icc p.1 p.2
  have hGneg_cont : Continuous (fun p : S × S ↦ g (-⟪(p.1 : E), (p.2 : E)⟫)) :=
    hg.comp_continuous hcont_inner.neg fun p ↦ by
      have h := sphere_inner_mem_Icc p.1 p.2; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hfold_prod_cont :
      Continuous (fun p : S × S ↦ g ⟪(p.2 : E), (sphereFold d (d + 1) p.1 : E)⟫) :=
    hg.comp_continuous
      (continuous_inner.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp ((continuous_sphereFold d (d + 1)).comp continuous_fst))))
      fun p ↦ sphere_inner_mem_Icc p.2 (sphereFold d (d + 1) p.1)
  have hswap := integral_integral_swap (μ := μS) (ν := μS)
    (f := fun η ξ : S ↦ g ⟪(ξ : E), (sphereFold d (d + 1) η : E)⟫)
    (hfold_prod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hfold_eta (ξ : S) :
      ∫ η : S, g ⟪(ξ : E), (sphereFold d (d + 1) η : E)⟫ ∂μS =
        2 * ∫ η in Q, g ⟪(ξ : E), (η : E)⟫ ∂μS :=
    integral_toSphere_fold_last hd (fun η : S ↦ g ⟪(ξ : E), (η : E)⟫)
      ((hfold_prod_cont.comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hQ_cont : Continuous (fun ξ : S ↦ ∫ η in Q, g ⟪(ξ : E), (η : E)⟫ ∂μS) := by
    refine continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ max B 0) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun ξ ↦
        ((hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
    · exact Eventually.of_forall fun ξ ↦ ae_of_all _ fun η ↦
        (hB (ξ, η) (mem_univ _)).trans (le_max_left _ _)
    · exact ae_of_all _ fun η ↦
        (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hsplit_ξ := integral_toSphere_split_last hd
    (fun ξ : S ↦ ∫ η in Q, g ⟪(ξ : E), (η : E)⟫ ∂μS)
    (hQ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have houter_Q :
      ∫ ξ : S, (∫ η in Q, g ⟪(ξ : E), (η : E)⟫ ∂μS) ∂μS =
        ∫ ξ in Q, ∫ η in Q, (g ⟪(ξ : E), (η : E)⟫ + g (-⟪(ξ : E), (η : E)⟫)) ∂μS ∂μS := by
    have hadd := integral_add
      ((hQ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
        (μ := μS) (s := Q))
      (((hQ_cont.comp continuous_neg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn (μ := μS) (s := Q))
    dsimp only [μS, Q, Function.comp_def] at hsplit_ξ hadd
    rw [hsplit_ξ]
    dsimp only [μS, Q]
    rw [← hadd]
    refine setIntegral_congr_fun hQ_meas fun ξ _ ↦ ?_
    have hi1 : IntegrableOn (fun η : S ↦ g ⟪(ξ : E), (η : E)⟫) Q μS :=
      ((hG_cont.comp ((continuous_const (y := ξ)).prodMk
        continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hi2 : IntegrableOn (fun η : S ↦ g (-⟪(ξ : E), (η : E)⟫)) Q μS :=
      ((hGneg_cont.comp ((continuous_const (y := ξ)).prodMk
        continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    dsimp only [μS, Q] at hi1 hi2
    have hneg_in (η : S) : ⟪((-ξ : S) : E), (η : E)⟫ = -⟪(ξ : E), (η : E)⟫ :=
      inner_neg_left (ξ : E) (η : E)
    simp_rw [hneg_in]
    rw [← integral_add hi1 hi2]
  rw [← integral_toSphere_inner_sphereFold d (d + 1) g e]
  dsimp only [μS, S, E] at hswap hfold_eta houter_Q ⊢
  rw [hswap]
  simp_rw [hfold_eta, integral_const_mul, houter_Q]
  dsimp only [Q]

/-- **Hemisphere reflection integration identity**: for `1 ≤ d`, any continuous **even** profile
`g` on `[-1, 1]`, and any pole `e ∈ 𝕊^d`,
$$\omega_d \int_{\mathbb{S}^d} g(\langle \xi, e \rangle)\,d\sigma(\xi)
  = 4 \int_{\mathbb{S}^d_{d+1,+}} \int_{\mathbb{S}^d_{d+1,+}}
    g(\langle \xi, \eta \rangle)\,d\sigma(\eta)\,d\sigma(\xi).$$ -/
theorem integral_toSphere_eq_four_mul_hemisphere_of_even {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, g (-t) = g t)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.roundSphereVolume d *
        ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (e : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      4 * ∫ ξ in sphereQuadrant d (d + 1), ∫ η in sphereQuadrant d (d + 1),
        g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  rw [integral_toSphere_hemisphere_reflection hd hg e]
  have hcongr :
      (∫ ξ in sphereQuadrant d (d + 1), ∫ η in sphereQuadrant d (d + 1),
        (g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
          g (-⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
      2 * ∫ ξ in sphereQuadrant d (d + 1), ∫ η in sphereQuadrant d (d + 1),
        g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_sphereQuadrant d (d + 1)).measurableSet fun ξ _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_sphereQuadrant d (d + 1)).measurableSet fun η _ ↦ ?_
    rw [heven _ (sphere_inner_mem_Icc ξ η), two_mul]
  rw [hcongr]; ring

/-- **Double-integral nonnegativity on a sphere quadrant**: for any continuous-on-`[-1, 1]`
profile `g` that is positive definite on `sphereQuadrant d k`,
`0 ≤ ∫ ξ in sphereQuadrant d k, ∫ η in sphereQuadrant d k, g ⟪ξ, η⟫ ∂toSphere ∂toSphere`. -/
theorem double_integral_sphereQuadrant_nonneg {d k : ℕ} {g : ℝ → ℝ}
    (hg : IsPosDefOnDomain
      (fun ξ η : sphereQuadrant d k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) g) :
    0 ≤ ∫ ξ in sphereQuadrant d k, ∫ η in sphereQuadrant d k,
      g ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μS : Measure S := (volume : Measure E).toSphere
  have hfin : IsFiniteMeasure μS := by
    change IsFiniteMeasure (volume : Measure E).toSphere
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure d]; exact ⟨by simp⟩
  let Q := sphereQuadrant d k
  have hQ_meas : MeasurableSet Q := (isClosed_sphereQuadrant d k).measurableSet
  let eLast : Q :=
    ⟨⟨EuclideanSpace.single (Fin.last d) (1 : ℝ), by simp⟩,
      fun i _ ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num⟩
  let K : S → S → ℝ := fun ξ η ↦
    Q.indicator (fun _ ↦ 1) ξ * g ⟪(ξ : E), (η : E)⟫ * Q.indicator (fun _ ↦ 1) η
  have hK_psd : Matrix.PosSemidef K := by
    refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun ξ η ↦ ?_, fun {ι} _ x c ↦ ?_⟩
    · simp only [K, star_trivial, real_inner_comm (η : E) (ξ : E)]; ring
    · classical
      let xQ : ι → Q := fun i ↦ if h : x i ∈ Q then ⟨x i, h⟩ else eLast
      let c' : ι → ℝ := fun i ↦ if x i ∈ Q then c i else 0
      refine ((TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hg.posSemidef).2 xQ c').trans_eq ?_
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : x i ∈ Q <;> by_cases hj : x j ∈ Q <;> simp [K, xQ, c', hi, hj]
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := ((isPosDefOnDomain_def _ _).mp hg).1
  have hG_cont : Continuous (fun p : S × S ↦ g ⟪(p.1 : E), (p.2 : E)⟫) :=
    hg_cont.comp_continuous (continuous_inner.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) fun p ↦ sphere_inner_mem_Icc p.1 p.2
  have hK_meas : Measurable (Function.uncurry K) := by
    have hind : Measurable (Q.indicator (fun _ : S ↦ (1 : ℝ))) := measurable_const.indicator hQ_meas
    exact ((hind.comp measurable_fst).mul hG_cont.measurable).mul (hind.comp measurable_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hdbl := hK_psd.double_integral_nonneg μS hK_meas ⟨max B 0, fun ξ η ↦ by
    have hG_le : |g ⟪(ξ : E), (η : E)⟫| ≤ max B 0 :=
      (Real.norm_eq_abs _).symm.trans_le ((hB (ξ, η) (mem_univ _)).trans (le_max_left _ _))
    by_cases hξ : ξ ∈ Q <;> by_cases hη : η ∈ Q <;> simp [K, hξ, hη, hG_le]⟩
  refine hdbl.trans_eq ?_
  have hinner_eq (ξ : S) :
      ∫ η : S, K ξ η ∂μS = Q.indicator (fun ξ ↦ ∫ η in Q, g ⟪(ξ : E), (η : E)⟫ ∂μS) ξ := by
    by_cases hξ : ξ ∈ Q
    · simp only [K, hξ, indicator_of_mem, one_mul]
      have hfun : (fun η : S ↦ g ⟪(ξ : E), (η : E)⟫ * Q.indicator (fun _ ↦ 1) η) =
          Q.indicator (fun η ↦ g ⟪(ξ : E), (η : E)⟫) := by
        ext η; by_cases hη : η ∈ Q <;> simp [hη]
      rw [hfun, integral_indicator hQ_meas]
    · simp [K, hξ]
  simp_rw [hinner_eq]
  exact integral_indicator hQ_meas

/-- **Sufficiency for positive definiteness on sphere quadrants**: for `2 ≤ d` and any `k : ℕ`,
if `f` is continuous on `[-1, 1]` and `0 ≤ gegenbauerCoeff ((d - 1) / 2) f n` for all `n`, then
`f` is positive definite on `sphereQuadrant d k` (`Φ(𝕊^d_{k,+})`). -/
theorem isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain
      (fun ξ η : sphereQuadrant d k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  ((isPosDefOnDomain_iff_posSemidef _ _).mpr
    ⟨hf, (posSemidef_zonal_sphere_iff hd hf).mpr hnn⟩).comp_map Subtype.val fun _ _ ↦ rfl

/-- **Geodesic-distance sufficiency on `sphereQuadrant d k`**: for `2 ≤ d`, `k : ℕ`, continuous
`f` on `[-1, 1]`, and `0 ≤ gegenbauerCoeff ((d - 1) / 2) f n` for all `n`, `f` belongs to
`IsPosDefOnDistDomain` on `sphereQuadrant d k` with geodesic distance `arccos ⟪ξ, η⟫`. -/
theorem isPosDefOnDistDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    (k : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDistDomain
      (fun ξ η : sphereQuadrant d k ↦
        Real.arccos ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      f := by
  rw [isPosDefOnDistDomain_arccos_iff (cosDist := fun ξ η : sphereQuadrant d k ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫)
    fun ξ η ↦ sphere_inner_mem_Icc ξ.1 η.1]
  exact isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd k hf hnn

/-- **Sufficiency on open sphere quadrants `openSphereQuadrant d k`** (`2 ≤ d`). -/
theorem isPosDefOnDomain_openSphereQuadrant_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 2 ≤ d)
    (k : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) :
    IsPosDefOnDomain
      (fun ξ η : openSphereQuadrant d k ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f :=
  (isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd k hf hnn).comp_map
    (fun ξ ↦ ⟨ξ.1, openSphereQuadrant_subset_sphereQuadrant d k ξ.2⟩) fun _ _ ↦ rfl

/-- **Repaired necessity on the upper hemisphere for even profiles**: for `2 ≤ d`, if `f` is
continuous and **even** on `[-1, 1]` and positive definite on `sphereQuadrant d (d + 1)`, then
`0 ≤ gegenbauerCoeff ((d - 1) / 2) f n` for every `n : ℕ`. -/
theorem gegenbauerCoeff_nonneg_of_isPosDefOnDomain_upperHemisphere_of_even {d : ℕ} (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : IsPosDefOnDomain
      (fun ξ η : sphereQuadrant d (d + 1) ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f)
    (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) (n : ℕ) :
    0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  have hf_cont : ContinuousOn f (Icc (-1 : ℝ) 1) := ((isPosDefOnDomain_def _ _).mp hf).1
  rcases Nat.even_or_odd n with hn_ev | hn_od
  · let P : ℝ → ℝ := fun t ↦ (Polynomial.gegenbauerPoly ℝ lam n).eval t
    have hP_pos : IsPosDefOnDomain
        (fun ξ η : sphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) P :=
      isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd (d + 1)
        (Polynomial.gegenbauerPoly ℝ lam n).continuous.continuousOn fun m ↦ by
          rw [Polynomial.gegenbauerCoeff_gegenbauerPoly hlam n m]; split_ifs <;> norm_num
    have hmul := hf.mul hP_pos
    have hg_cont : ContinuousOn (fun t ↦ f t * P t) (Icc (-1 : ℝ) 1) :=
      hf_cont.mul (Polynomial.gegenbauerPoly ℝ lam n).continuous.continuousOn
    have hg_even : ∀ t ∈ Icc (-1 : ℝ) 1, (fun t ↦ f t * P t) (-t) = f t * P t := fun t ht ↦ by
      dsimp only [P]
      rw [heven t ht, Polynomial.gegenbauerPoly_eval_neg, hn_ev.neg_one_pow, one_mul]
    let eLast : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      ⟨EuclideanSpace.single (Fin.last d) (1 : ℝ), by simp⟩
    have href := integral_toSphere_eq_four_mul_hemisphere_of_even (by omega : 1 ≤ d)
      hg_cont hg_even eLast
    have hdbl := double_integral_sphereQuadrant_nonneg hmul
    have hint_nn : 0 ≤ ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (fun t ↦ f t * P t) ⟪(eLast : EuclideanSpace ℝ (Fin (d + 1))),
          (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := by
      have hswap :
          (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (fun t ↦ f t * P t) ⟪(eLast : EuclideanSpace ℝ (Fin (d + 1))),
              (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
          ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            (fun t ↦ f t * P t) ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
              (eLast : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
        integral_congr_ae (ae_of_all _ fun ξ ↦ by
          dsimp only; rw [real_inner_comm (eLast : EuclideanSpace ℝ (Fin (d + 1)))])
      rw [hswap]
      exact nonneg_of_mul_nonneg_right (href.symm ▸ mul_nonneg (by norm_num) hdbl)
        (TauCeti.roundSphereVolume_pos d)
    have hf_int : IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))
        volume (-1) 1 := by
      rw [show ((d : ℝ) - 2) / 2 = lam - 1 / 2 by dsimp only [lam]; ring]
      exact (Polynomial.intervalIntegrable_gegenbauerWeight_mul_of_continuousOn hlam hf_cont).congr
        fun t _ ↦ mul_comm _ _
    rw [Polynomial.gegenbauerCoeff_eq_integral_toSphere (by omega : 1 ≤ d) eLast hf_int n]
    exact mul_nonneg (inv_nonneg.mpr (mul_pos (TauCeti.roundSphereVolume_pos (d - 1))
      (Polynomial.gegenbauerNormSq_pos hlam n)).le) hint_nn
  · rw [Polynomial.gegenbauerCoeff_eq_zero_of_even_odd lam heven hn_od]

/-- **Repaired characterization of even positive-definite functions on $\mathbb{S}^d_{d+1,+}$**:
for `2 ≤ d` and an even continuous profile `f` on `[-1, 1]`, `f ∈ Φ(𝕊^d_{d+1,+})` if and only if
`∀ n, 0 ≤ gegenbauerCoeff ((d - 1) / 2) f n`. -/
theorem isPosDefOnDomain_upperHemisphere_iff_of_even {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) :
    IsPosDefOnDomain
        (fun ξ η : sphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n :=
  ⟨fun h n ↦ gegenbauerCoeff_nonneg_of_isPosDefOnDomain_upperHemisphere_of_even hd h heven n,
   fun hnn ↦ isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg hd (d + 1) hf hnn⟩

/-- **Sphere equivalence on $\mathbb{S}^d_{d+1,+}$ for even continuous profiles**:
for `2 ≤ d` and an even continuous profile `f` on `[-1, 1]`, `f ∈ Φ(𝕊^d_{d+1,+}) ↔ f ∈ Φ(𝕊^d)`. -/
theorem isPosDefOnDomain_upperHemisphere_iff_sphere_of_even {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (heven : ∀ t ∈ Icc (-1 : ℝ) 1, f (-t) = f t) :
    IsPosDefOnDomain
        (fun ξ η : sphereQuadrant d (d + 1) ↦
          ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 1))), (η.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      IsPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f := by
  rw [isPosDefOnDomain_upperHemisphere_iff_of_even hd hf heven,
    isPosDefOnDomain_iff_posSemidef, ← posSemidef_zonal_sphere_iff hd hf]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

end HemisphereIntegrationAndPDF

end Papers.arxiv_2204_05696

end
