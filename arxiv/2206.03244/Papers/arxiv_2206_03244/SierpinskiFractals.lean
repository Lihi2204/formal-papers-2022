module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.FractalExamples

/-!
# Example 5.3: The Sierpiński Triangle and Sierpiński Carpet in `ℂ`, `OnePoint ℂ`, and `S²`

This module formalizes Example 5.3 (with the Remark 5.4 hole-retracted ALR-map construction) of
Magdalena Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v3`):

1. **Invariant subset criterion and retracted strict attractors**:
   - `subset_attractor_of_subset_ifsSetOp`: any subset `E ⊆ K` satisfying `E ⊆ ifsSetOp W E` lies
     inside the closed attractor `A` whenever `(ifsOp hW)^[n] K → A`.
   - `retracted_contractions_strict`: composing a contracting IFS `W` on `ℂ` with a continuous
     retraction `r` onto a forward-invariant set `D ⊇ A` preserves global strict attraction to `A`.
2. **The Sierpiński triangle $\mathcal{T} \subset \mathbb{C}$ (Example 5.3)**:
   - `sierpinskiTriangleIFS` (`{z ↦ z / 2, z ↦ (z + 1) / 2, z ↦ (z + Complex.I) / 2}`),
     `sierpinskiTriangleCompact`, `sierpinskiTriangle`, `isStrictAttractor_sierpinskiTriangleIFS`,
     and `exists_ifs_sierpinskiTriangle` (on `ℂ`, `OnePoint ℂ`, and `S²`).
3. **The Sierpiński carpet $\mathcal{S} \subset \mathbb{C}$ (Example 5.3)**:
   - `sierpinskiCarpetIFS` (the 8 contractions `z ↦ (z + a + b * Complex.I) / 3` for
     `(a, b) ∈ {0, 1, 2}² \ {(1, 1)}`), `sierpinskiCarpetCompact`, `sierpinskiCarpet`,
     `isStrictAttractor_sierpinskiCarpetIFS`, and `exists_ifs_sierpinskiCarpet` (on `ℂ`,
     `OnePoint ℂ`, and `S²`).

## Main declarations

- `Papers.arxiv_2206_03244.sierpinskiTriangleIFS`,
  `Papers.arxiv_2206_03244.sierpinskiTriangleCompact`,
  `Papers.arxiv_2206_03244.sierpinskiTriangle`,
  `Papers.arxiv_2206_03244.isStrictAttractor_sierpinskiTriangleIFS`,
  `Papers.arxiv_2206_03244.exists_ifs_sierpinskiTriangle`
- `Papers.arxiv_2206_03244.sierpinskiCarpetIFS`,
  `Papers.arxiv_2206_03244.sierpinskiCarpetCompact`,
  `Papers.arxiv_2206_03244.sierpinskiCarpet`,
  `Papers.arxiv_2206_03244.isStrictAttractor_sierpinskiCarpetIFS`,
  `Papers.arxiv_2206_03244.exists_ifs_sierpinskiCarpet`

## Source correspondence

- `arXiv:2206.03244v3`, Section 5, Example 5.3 & Remark 5.4:
  - Sierpiński triangle in `\C`, `\hat{\C}`, and `S^2`: `exists_ifs_sierpinskiTriangle`.
  - Sierpiński carpet in `\C`, `\hat{\C}`, and `S^2`: `exists_ifs_sierpinskiCarpet`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

/-! ### Part 1: Invariant Subset Criterion and Clamped Strict Attractor Helper -/

section InvariantSubsetHelper

lemma subset_attractor_of_subset_ifsSetOp {X : Type*} [MetricSpace X]
    {W : Finset C(X, X)} (hW : W.Nonempty) {A K : NonemptyCompacts X}
    (htend : Tendsto (fun n ↦ (ifsOp hW)^[n] K) atTop (𝓝 A))
    {E : Set X} (hEK : E ⊆ (K : Set X)) (hEW : E ⊆ ifsSetOp W E) :
    E ⊆ (A : Set X) := by
  have hsub_n : ∀ n : ℕ, E ⊆ ((ifsOp hW)^[n] K : Set X) := by
    intro n
    induction n with
    | zero => simpa using hEK
    | succ n ih =>
      rw [coe_ifsOp_iterate, ifsSetOp_iterate_succ]
      rw [coe_ifsOp_iterate] at ih
      exact hEW.trans (ifsSetOp_mono ih)
  intro x hxE
  have hx_cl : x ∈ closure (A : Set X) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let V : Set X := ⋃ a ∈ (A : Set X), Metric.ball a ε
    have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hAV : (A : Set X) ⊆ V := fun a ha ↦
      mem_biUnion ha (Metric.mem_ball_self hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_nonemptyCompacts_iff.mp htend).1 V hV_open hAV)
    have hxV : x ∈ V := hN N le_rfl (hsub_n N hxE)
    obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.mp hxV
    exact ⟨a, haA, by simpa [dist_comm] using hxa⟩
  rwa [A.isCompact.isClosed.closure_eq] at hx_cl

lemma retracted_contractions_strict {W : Finset C(ℂ, ℂ)} (hW : W.Nonempty)
    (hcontr : ∀ w ∈ W, ∃ r : ℝ≥0, ContractingWith r w)
    {A : NonemptyCompacts ℂ} (hWA : ifsSetOp W (A : Set ℂ) = (A : Set ℂ))
    {D : Set ℂ} (hAD : (A : Set ℂ) ⊆ D) (hWD : ∀ w ∈ W, ∀ z ∈ D, w z ∈ D)
    {r : C(ℂ, ℂ)} (hr : IsContinuousRetractionOnto r D) :
    let W_cl := by classical exact W.image (fun w ↦ w.comp r)
    ∃ hW_cl : W_cl.Nonempty,
      ifsSetOp W_cl (A : Set ℂ) = (A : Set ℂ) ∧
      ∀ S : NonemptyCompacts ℂ, Tendsto (fun n ↦ (ifsOp hW_cl)^[n] S) atTop (𝓝 A) := by
  classical
  intro W_cl
  have hW_cl : W_cl.Nonempty := hW.image _
  have hW_cl_D : ∀ u ∈ W_cl, ∀ z : ℂ, u z ∈ D := by
    intro u hu z
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    exact hWD w hw (r z) (hr.1 z)
  have hW_cl_eq_D : ∀ w ∈ W, ∀ z ∈ D, (w.comp r) z = w z := fun w _ z hz ↦ by
    simp [hr.2 z hz]
  have hW_cl_A : ifsSetOp W_cl (A : Set ℂ) = (A : Set ℂ) := by
    have heq : ifsSetOp W_cl (A : Set ℂ) = ifsSetOp W (A : Set ℂ) := by
      ext x
      simp only [W_cl, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, a, ha, rfl⟩
        exact ⟨w, hw, a, ha, (hW_cl_eq_D w hw a (hAD ha)).symm⟩
      · rintro ⟨w, hw, a, ha, rfl⟩
        exact ⟨w.comp r, ⟨w, hw, rfl⟩, a, ha, hW_cl_eq_D w hw a (hAD ha)⟩
    exact heq.trans hWA
  refine ⟨hW_cl, hW_cl_A, fun S ↦ ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hstep : ∀ n : ℕ, (ifsOp hW_cl)^[n + 1] S = (ifsOp hW)^[n] (ifsOp hW_cl S) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ih, iterate_succ_apply']
      clear ih
      apply NonemptyCompacts.ext
      rw [coe_ifsOp, coe_ifsOp]
      have hsub_D : ((ifsOp hW)^[n] (ifsOp hW_cl S) : Set ℂ) ⊆ D := by
        induction n with
        | zero =>
          intro z hz
          rw [iterate_zero, id_eq, coe_ifsOp, mem_ifsSetOp_iff] at hz
          obtain ⟨u, hu, y, _, rfl⟩ := hz
          exact hW_cl_D u hu y
        | succ m ihm =>
          intro z hz
          rw [coe_ifsOp_iterate, ifsSetOp_iterate_succ, mem_ifsSetOp_iff] at hz
          obtain ⟨w, hw, y, hy, rfl⟩ := hz
          exact hWD w hw y (ihm (by rwa [coe_ifsOp_iterate]))
      ext x
      simp only [W_cl, ifsSetOp_def, Finset.mem_image, mem_iUnion, exists_prop, mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, y, hy, rfl⟩
        exact ⟨w, hw, y, hy, (hW_cl_eq_D w hw y (hsub_D hy)).symm⟩
      · rintro ⟨w, hw, y, hy, rfl⟩
        exact ⟨w.comp r, ⟨w, hw, rfl⟩, y, hy, hW_cl_eq_D w hw y (hsub_D hy)⟩
  simp_rw [hstep]
  exact tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq hW hcontr hWA (ifsOp hW_cl S)

lemma hole_alr_of_homeomorph_closedBall {I₀ : Set ℂ}
    (h : ↥(closure I₀) ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (hfr : ∀ z : ↥(closure I₀),
      (z : ℂ) ∈ frontier I₀ ↔ ‖(h z : ℂ)‖ = 1) :
    ∃ φ₀ : C(↥(closure I₀), ↥(closure I₀)),
      IsALRMap (⇑φ₀) ∧
      fixedPoints (⇑φ₀) = {z : ↥(closure I₀) | (z : ℂ) ∈ frontier I₀} := by
  have halr := (isALRMap_conj_iff h.symm).mpr isALRMap_unitDiscALR
  refine ⟨⟨h.symm ∘ (⇑unitDiscALR) ∘ h, halr.continuous⟩, halr, ?_⟩
  have hconj := fixedPoints_conj h.symm (⇑unitDiscALR)
  rw [Homeomorph.symm_symm] at hconj
  change fixedPoints (h.symm ∘ (⇑unitDiscALR) ∘ h) = _
  rw [hconj, unitDiscALR_fixedPoints]
  ext z
  simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hfr, h.apply_symm_apply]
    exact hu
  · intro hz
    refine ⟨h z, (hfr z).mp hz, h.symm_apply_apply z⟩

end InvariantSubsetHelper

/-! ### Part 2: Example 5.3 — The Sierpiński Triangle in `ℂ`, `OnePoint ℂ`, and `S²` -/

section SierpinskiTriangle

/-- Contraction `z ↦ z / 2` toward vertex `0` of the Sierpiński triangle. -/
noncomputable def sierpinskiTriMap0 : C(ℂ, ℂ) := ⟨fun z ↦ z / 2, by fun_prop⟩

/-- Contraction `z ↦ (z + 1) / 2` toward vertex `1` of the Sierpiński triangle. -/
noncomputable def sierpinskiTriMap1 : C(ℂ, ℂ) := ⟨fun z ↦ (z + 1) / 2, by fun_prop⟩

/-- Contraction `z ↦ (z + i) / 2` toward vertex `i` of the Sierpiński triangle. -/
noncomputable def sierpinskiTriMapI : C(ℂ, ℂ) := ⟨fun z ↦ (z + Complex.I) / 2, by fun_prop⟩

private lemma contractingWith_half_shift_complex (c : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (fun z : ℂ ↦ (z + c) / 2) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
    show (z + c) / 2 - (w + c) / 2 = (z - w) / 2 by ring, norm_div, Complex.norm_ofNat]
  linarith

/-- Standard three-map contracting IFS `{z/2, (z+1)/2, (z+i)/2}` for the Sierpiński triangle. -/
noncomputable def sierpinskiTriangleIFS : Finset C(ℂ, ℂ) := by
  classical exact {sierpinskiTriMap0, sierpinskiTriMap1, sierpinskiTriMapI}

lemma sierpinskiTriangleIFS_nonempty : sierpinskiTriangleIFS.Nonempty := by
  classical exact Finset.insert_nonempty _ _

instance : Nonempty ↥sierpinskiTriangleIFS := sierpinskiTriangleIFS_nonempty.coe_sort

lemma sierpinskiTriangleIFS_contracting :
    ∀ f ∈ sierpinskiTriangleIFS, ∃ r : ℝ≥0, ContractingWith r f := by
  classical
  intro f hf
  simp only [sierpinskiTriangleIFS, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · exact ⟨1 / 2, by simpa [sierpinskiTriMap0] using contractingWith_half_shift_complex 0⟩
  · exact ⟨1 / 2, contractingWith_half_shift_complex 1⟩
  · exact ⟨1 / 2, contractingWith_half_shift_complex Complex.I⟩

lemma sierpinskiTriangleIFS_isHyperbolic :
    Dynamics.IsHyperbolicIFS (fun f : ↥sierpinskiTriangleIFS ↦ (f.1 : ℂ → ℂ)) := by
  have hw : Dynamics.IsHyperbolicIFSWith (1 / 2 : ℝ≥0)
      (fun f : ↥sierpinskiTriangleIFS ↦ (f.1 : ℂ → ℂ)) := by
    refine ⟨by norm_num, fun f ↦ ?_⟩
    dsimp only
    classical
    have hf := f.2
    simp only [sierpinskiTriangleIFS, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with h1 | h2 | h3
    · rw [h1]; simpa [sierpinskiTriMap0] using (contractingWith_half_shift_complex 0).2
    · rw [h2]; exact (contractingWith_half_shift_complex 1).2
    · rw [h3]; exact (contractingWith_half_shift_complex Complex.I).2
  exact hw.isHyperbolicIFS

/-- The Sierpiński triangle as a nonempty compact subset of `ℂ`. -/
noncomputable def sierpinskiTriangleCompact : NonemptyCompacts ℂ :=
  sierpinskiTriangleIFS_isHyperbolic.attractor

/-- The Sierpiński triangle `T ⊆ ℂ` as a set. -/
noncomputable def sierpinskiTriangle : Set ℂ :=
  (sierpinskiTriangleCompact : Set ℂ)

lemma ifsSetOp_sierpinskiTriangle :
    ifsSetOp sierpinskiTriangleIFS sierpinskiTriangle = sierpinskiTriangle := by
  have h := Dynamics.iUnion_image_attractor sierpinskiTriangleIFS_isHyperbolic
  have h_eq : (⋃ f : ↥sierpinskiTriangleIFS,
      (f.1 : ℂ → ℂ) '' (sierpinskiTriangleCompact : Set ℂ)) =
      ifsSetOp sierpinskiTriangleIFS sierpinskiTriangle := by
    rw [ifsSetOp_def]
    ext z
    simp [sierpinskiTriangle]
  exact h_eq.symm.trans h

theorem isStrictAttractor_sierpinskiTriangleIFS :
    IsStrictAttractor sierpinskiTriangleIFS sierpinskiTriangleCompact ∧
      strictBasin sierpinskiTriangleIFS sierpinskiTriangleCompact = Set.univ ∧
      pointwiseBasin sierpinskiTriangleIFS sierpinskiTriangleCompact = Set.univ ∧
      IsPointwiseAttractor sierpinskiTriangleIFS sierpinskiTriangleCompact :=
  isStrictAttractor_of_contracting_of_ifsSetOp_eq sierpinskiTriangleIFS_nonempty
    sierpinskiTriangleIFS_contracting ifsSetOp_sierpinskiTriangle

/-- Closed outer triangle `T_out = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}`. -/
def triOuterSet : Set ℂ :=
  {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma triOuterSet_subset_closedBall_two : triOuterSet ⊆ Metric.closedBall (0 : ℂ) 2 := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp
  have hre : |z.re| = z.re := abs_of_nonneg hz.1
  have him : |z.im| = z.im := abs_of_nonneg hz.2.1
  linarith [hz.2.2]

lemma sierpinskiTriangleIFS_mapsTo_triOuterSet :
    ∀ f ∈ sierpinskiTriangleIFS, ∀ z ∈ triOuterSet, f z ∈ triOuterSet := by
  classical
  intro f hf z hz
  simp only [triOuterSet, mem_ofPred_eq] at hz ⊢
  simp only [sierpinskiTriangleIFS, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl
  · simp only [sierpinskiTriMap0, ContinuousMap.coe_mk, Complex.div_ofNat_re, Complex.div_ofNat_im]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [sierpinskiTriMap1, ContinuousMap.coe_mk, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [sierpinskiTriMapI, ContinuousMap.coe_mk, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma sierpinskiTriangle_subset_triOuterSet : sierpinskiTriangle ⊆ triOuterSet := by
  have hcl : IsClosed triOuterSet := by
    have heq : triOuterSet = {z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | 0 ≤ z.im} ∩
        {z : ℂ | z.re + z.im ≤ 1}) := by ext z; simp [triOuterSet]
    rw [heq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  exact Dynamics.attractor_subset_of_mapsTo sierpinskiTriangleIFS_isHyperbolic hcl
    ⟨0, by simp [triOuterSet]⟩ fun f z hz ↦ sierpinskiTriangleIFS_mapsTo_triOuterSet f.1 f.2 z hz

/-- Minkowski gauge centered at `(1/3, 1/3)` whose unit sublevel set is `triOuterSet`. -/
noncomputable def triOuterGauge (w : ℂ) : ℝ :=
  max (-3 * w.re) (max (-3 * w.im) (3 * (w.re + w.im)))

private lemma continuous_triOuterGauge : Continuous triOuterGauge := by
  unfold triOuterGauge; fun_prop

private lemma triOuterGauge_hom {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    triOuterGauge (t • w) = t * triOuterGauge w := by
  simp only [triOuterGauge, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 : -3 * (t * w.re) = t * (-3 * w.re) := by ring
  have h2 : -3 * (t * w.im) = t * (-3 * w.im) := by ring
  have h3 : 3 * (t * w.re + t * w.im) = t * (3 * (w.re + w.im)) := by ring
  rw [h1, h2, h3, ← mul_max_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]

private lemma mem_triOuterSet_iff_gauge (z : ℂ) :
    z ∈ triOuterSet ↔ triOuterGauge (z - ⟨1 / 3, 1 / 3⟩) ≤ 1 := by
  simp only [triOuterSet, triOuterGauge, mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
    max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

/-- Central open inverted triangle hole `I₀` of the Sierpiński triangle. -/
def triangleHole : Set ℂ :=
  {z : ℂ | z.re < 1 / 2 ∧ z.im < 1 / 2 ∧ 1 / 2 < z.re + z.im}

/-- Minkowski gauge centered at `(1/3, 1/3)` whose unit ball is `triangleHole`. -/
noncomputable def triHoleGauge (w : ℂ) : ℝ :=
  max (6 * w.re) (max (6 * w.im) (-6 * (w.re + w.im)))

private lemma continuous_triHoleGauge : Continuous triHoleGauge := by
  unfold triHoleGauge; fun_prop

private lemma triHoleGauge_nn (w : ℂ) : 0 ≤ triHoleGauge w := by
  simp only [triHoleGauge, le_max_iff]
  by_cases h1 : 0 ≤ w.re
  · left; linarith
  · by_cases h2 : 0 ≤ w.im
    · right; left; linarith
    · right; right; linarith

private lemma triHoleGauge_pos (w : ℂ) (hw : w ≠ 0) : 0 < triHoleGauge w := by
  simp only [triHoleGauge, lt_max_iff]
  by_cases h1 : 0 < w.re
  · left; linarith
  · by_cases h2 : 0 < w.im
    · right; left; linarith
    · right; right
      have hre_le : w.re ≤ 0 := not_lt.mp h1
      have him_le : w.im ≤ 0 := not_lt.mp h2
      have hne : w.re ≠ 0 ∨ w.im ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hw (Complex.ext hboth.1 hboth.2)
      rcases hne with hre | him
      · have := lt_of_le_of_ne hre_le hre; linarith
      · have := lt_of_le_of_ne him_le him; linarith

private lemma triHoleGauge_hom {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    triHoleGauge (t • w) = t * triHoleGauge w := by
  simp only [triHoleGauge, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have h1 : 6 * (t * w.re) = t * (6 * w.re) := by ring
  have h2 : 6 * (t * w.im) = t * (6 * w.im) := by ring
  have h3 : -6 * (t * w.re + t * w.im) = t * (-6 * (w.re + w.im)) := by ring
  rw [h1, h2, h3, ← mul_max_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht]

private lemma mem_triangleHole_iff_gauge (z : ℂ) :
    z ∈ triangleHole ↔ triHoleGauge (z - ⟨1 / 3, 1 / 3⟩) < 1 := by
  simp only [triangleHole, triHoleGauge, mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
    max_lt_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩

private lemma closure_triangleHole_eq :
    closure triangleHole = {z : ℂ | triHoleGauge (z - ⟨1 / 3, 1 / 3⟩) ≤ 1} := by
  have hcl : IsClosed {z : ℂ | triHoleGauge (z - ⟨1 / 3, 1 / 3⟩) ≤ 1} :=
    isClosed_le (continuous_triHoleGauge.comp (continuous_id.sub continuous_const)) continuous_const
  refine Subset.antisymm (hcl.closure_subset_iff.mpr fun z hz ↦ ?_) fun z hz ↦ ?_
  · rw [mem_triangleHole_iff_gauge] at hz; exact hz.le
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let c₀ : ℂ := ⟨1 / 3, 1 / 3⟩
    have h_ex_t : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖z - c₀‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖z - c₀‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · calc min 1 (ε / (2 * (‖z - c₀‖ + 1))) * ‖z - c₀‖
            ≤ (ε / (2 * (‖z - c₀‖ + 1))) * ‖z - c₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < ε := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [norm_nonneg (z - c₀)]
    obtain ⟨t, ht_pos, ht_le1, ht_norm⟩ := h_ex_t
    let w : ℂ := z + t • (c₀ - z)
    refine ⟨w, ?_, ?_⟩
    · rw [mem_triangleHole_iff_gauge]
      have hsub : w - c₀ = (1 - t) • (z - c₀) := by
        simp only [w, smul_sub, sub_smul, one_smul]; abel_nf
      rw [hsub, triHoleGauge_hom (by linarith)]
      have hz_le : triHoleGauge (z - c₀) ≤ 1 := hz
      nlinarith
    · rw [dist_eq_norm, show z - w = t • (z - c₀) by simp only [w, smul_sub]; abel_nf,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact ht_norm

private lemma isOpen_triangleHole : IsOpen triangleHole := by
  have heq : triangleHole = {z : ℂ | z.re < 1 / 2} ∩
      ({z : ℂ | z.im < 1 / 2} ∩ {z : ℂ | 1 / 2 < z.re + z.im}) := by
    ext z; simp only [triangleHole, mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)))

private lemma frontier_triangleHole_subset_sierpinskiTriangle :
    frontier triangleHole ⊆ sierpinskiTriangle := by
  classical
  have htend := tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq
    sierpinskiTriangleIFS_nonempty sierpinskiTriangleIFS_contracting
    ifsSetOp_sierpinskiTriangle unitSquareCompact
  have hbot : {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiTriangle := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiTriangleIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨hz.2, ⟨by linarith [hz.1], by linarith [hz.1]⟩⟩
    rw [mem_ifsSetOp_iff]
    by_cases hre : z.re ≤ 1 / 2
    · refine ⟨sierpinskiTriMap0, Finset.mem_insert_self _ _, 2 * z, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · simp [sierpinskiTriMap0]
    · refine ⟨sierpinskiTriMap1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        2 * z - 1, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMap1]
  have hleft : {z : ℂ | z.re = 0 ∧ z.im ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiTriangle := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiTriangleIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨⟨by linarith [hz.1], by linarith [hz.1]⟩, hz.2⟩
    rw [mem_ifsSetOp_iff]
    by_cases him : z.im ≤ 1 / 2
    · refine ⟨sierpinskiTriMap0, Finset.mem_insert_self _ _, 2 * z, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · simp [sierpinskiTriMap0]
    · refine ⟨sierpinskiTriMapI,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        2 * z - Complex.I, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMapI]
  have hhyp : {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im = 1} ⊆ sierpinskiTriangle := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiTriangleIFS_nonempty htend
      (fun z hz ↦ by
        simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc]
        exact ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩, ⟨hz.2.1, by linarith [hz.1, hz.2.2]⟩⟩)
      fun z hz ↦ ?_
    rw [mem_ifsSetOp_iff]
    by_cases him : z.im ≤ 1 / 2
    · refine ⟨sierpinskiTriMap1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        2 * z - 1, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
        exact ⟨by linarith [hz.2.2], by linarith [hz.2.1], by linarith [hz.2.2]⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMap1]
    · refine ⟨sierpinskiTriMapI,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        2 * z - Complex.I, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
        exact ⟨by linarith [hz.1], by linarith, by linarith [hz.2.2]⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMapI]
  intro z hz
  rw [frontier, closure_triangleHole_eq, isOpen_triangleHole.interior_eq, Set.mem_sdiff,
    mem_ofPred_eq, mem_triangleHole_iff_gauge, not_lt] at hz
  have hgauge1 : triHoleGauge (z - ⟨1 / 3, 1 / 3⟩) = 1 := le_antisymm hz.1 hz.2
  simp only [triHoleGauge, Complex.sub_re, Complex.sub_im] at hgauge1
  have hle_re : z.re ≤ 1 / 2 := by
    have := (le_max_left _ _).trans_eq hgauge1; linarith
  have hle_im : z.im ≤ 1 / 2 := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq hgauge1; linarith
  have hge_sum : 1 / 2 ≤ z.re + z.im := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans_eq hgauge1; linarith
  rw [← ifsSetOp_sierpinskiTriangle, mem_ifsSetOp_iff]
  by_cases hre : z.re = 1 / 2
  · refine ⟨sierpinskiTriMap1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      2 * z - 1, hleft ?_, ?_⟩
    · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, mem_Icc]
      exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
    · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMap1]
  · by_cases him : z.im = 1 / 2
    · refine ⟨sierpinskiTriMapI,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        2 * z - Complex.I, hbot ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
        exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiTriMapI]
    · have hsum : z.re + z.im = 1 / 2 := by
        have hre_lt : z.re < 1 / 2 := lt_of_le_of_ne hle_re hre
        have him_lt : z.im < 1 / 2 := lt_of_le_of_ne hle_im him
        have h1 : 6 * (z.re - 1 / 3) < 1 := by linarith
        have h2 : 6 * (z.im - 1 / 3) < 1 := by linarith
        have hmax := hgauge1
        have h3_ge : 1 ≤ -6 * (z.re - 1 / 3 + (z.im - 1 / 3)) := by
          rcases le_total (6 * (z.re - 1 / 3))
              (max (6 * (z.im - 1 / 3)) (-6 * (z.re - 1 / 3 + (z.im - 1 / 3)))) with hle | hgt
          · rw [max_eq_right hle] at hmax
            rcases le_total (6 * (z.im - 1 / 3)) (-6 * (z.re - 1 / 3 + (z.im - 1 / 3)))
              with hle2 | hgt2
            · rw [max_eq_right hle2] at hmax; linarith
            · rw [max_eq_left hgt2] at hmax; linarith
          · rw [max_eq_left hgt] at hmax; linarith
        linarith
      refine ⟨sierpinskiTriMap0, Finset.mem_insert_self _ _, 2 * z, hhyp ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat]
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp [sierpinskiTriMap0]

/-- **Example 5.3 (Sierpiński triangle in `ℂ`, `OnePoint ℂ`, and `S²`)**: the Sierpiński triangle
is a pointwise, non-strict attractor with global basin for an IFS on `ℂ`, `OnePoint ℂ`, and `S²`. -/
theorem exists_ifs_sierpinskiTriangle :
    (∃ F : Finset C(ℂ, ℂ),
      pointwiseBasin F sierpinskiTriangleCompact = univ ∧
      IsPointwiseAttractor F sierpinskiTriangleCompact ∧
      ¬ IsStrictAttractor F sierpinskiTriangleCompact) ∧
    (let A_hat := sierpinskiTriangleCompact.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
     ∃ F_hat : Finset C(OnePoint ℂ, OnePoint ℂ),
      pointwiseBasin F_hat A_hat = univ ∧
      IsPointwiseAttractor F_hat A_hat ∧
      ¬ IsStrictAttractor F_hat A_hat) ∧
    (let A_sp := sierpinskiTriangleCompact.map
        (onePointComplexHomeoUnitSphere ∘ ((↑) : ℂ → OnePoint ℂ))
        (onePointComplexHomeoUnitSphere.continuous.comp OnePoint.continuous_coe)
     ∃ F_sp : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      pointwiseBasin F_sp A_sp = univ ∧
      IsPointwiseAttractor F_sp A_sp ∧
      ¬ IsStrictAttractor F_sp A_sp) := by
  classical
  let r_tri := gaugeRadialRetraction ⟨1 / 3, 1 / 3⟩ triOuterGauge continuous_triOuterGauge
  have hr_tri_set : {z : ℂ | triOuterGauge (z - ⟨1 / 3, 1 / 3⟩) ≤ 1} = triOuterSet := by
    ext z; exact (mem_triOuterSet_iff_gauge z).symm
  have hr_tri : IsContinuousRetractionOnto r_tri triOuterSet := by
    rw [← hr_tri_set]
    exact isContinuousRetractionOnto_gaugeRadialRetraction ⟨1 / 3, 1 / 3⟩ triOuterGauge
      continuous_triOuterGauge triOuterGauge_hom
  obtain ⟨hW_cl_ne, hW_cl_A, hW_cl_strict⟩ := retracted_contractions_strict
    sierpinskiTriangleIFS_nonempty sierpinskiTriangleIFS_contracting ifsSetOp_sierpinskiTriangle
    sierpinskiTriangle_subset_triOuterSet sierpinskiTriangleIFS_mapsTo_triOuterSet hr_tri
  let W_cl := sierpinskiTriangleIFS.image (fun w ↦ w.comp r_tri)
  have hI₀_open : IsOpen triangleHole :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)))
  have hI₀_ne : triangleHole.Nonempty := ⟨⟨1 / 3, 1 / 3⟩, by simp [triangleHole]; norm_num⟩
  have hI₀_cl_ball : closure triangleHole ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rw [closure_triangleHole_eq]
    intro z hz
    apply triOuterSet_subset_closedBall_two
    simp only [triOuterSet, triHoleGauge, mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
      max_le_iff] at hz ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  have hW_cl_miss : ∀ u ∈ W_cl, ∀ z ∈ Metric.closedBall (0 : ℂ) 2, u z ∉ triangleHole := by
    intro u hu z _
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    have hz_tri := hr_tri.1 z
    simp only [triOuterSet, mem_ofPred_eq] at hz_tri
    simp only [triangleHole, mem_ofPred_eq, not_and_or, not_lt]
    simp only [sierpinskiTriangleIFS, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · right; right
      simp only [ContinuousMap.comp_apply, sierpinskiTriMap0, ContinuousMap.coe_mk,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      linarith
    · left
      simp only [ContinuousMap.comp_apply, sierpinskiTriMap1, ContinuousMap.coe_mk,
        Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
      linarith
    · right; left
      simp only [ContinuousMap.comp_apply, sierpinskiTriMapI, ContinuousMap.coe_mk,
        Complex.div_ofNat_im, Complex.add_im, Complex.I_im]
      linarith
  have hI₀_disj : Disjoint triangleHole sierpinskiTriangle := by
    rw [Set.disjoint_left]
    intro z hzI hzT
    rw [← ifsSetOp_sierpinskiTriangle, mem_ifsSetOp_iff] at hzT
    obtain ⟨w, hw, y, hyT, rfl⟩ := hzT
    have hy_tri := sierpinskiTriangle_subset_triOuterSet hyT
    have hwy : (w.comp r_tri) y = w y := by simp [hr_tri.2 y hy_tri]
    rw [← hwy] at hzI
    exact hW_cl_miss (w.comp r_tri) (Finset.mem_image_of_mem _ hw) y
      (triOuterSet_subset_closedBall_two hy_tri) hzI
  let r₀ := gaugeRadialRetraction ⟨1 / 3, 1 / 3⟩ triHoleGauge continuous_triHoleGauge
  have hr₀ : IsContinuousRetractionOnto r₀ (closure triangleHole) := by
    rw [closure_triangleHole_eq]
    exact isContinuousRetractionOnto_gaugeRadialRetraction ⟨1 / 3, 1 / 3⟩ triHoleGauge
      continuous_triHoleGauge triHoleGauge_hom
  have hr₀_compl : ∀ z ∉ triangleHole, r₀ z ∈ frontier triangleHole := by
    intro z hz
    rw [mem_triangleHole_iff_gauge, not_lt] at hz
    rw [frontier, closure_triangleHole_eq, hI₀_open.interior_eq, Set.mem_sdiff, mem_ofPred_eq,
      mem_triangleHole_iff_gauge, not_lt]
    have h1 := gaugeRadialRetraction_eq_one_of_one_le ⟨1 / 3, 1 / 3⟩ triHoleGauge
      continuous_triHoleGauge triHoleGauge_hom hz
    exact ⟨h1.le, h1.ge⟩
  let h_disc : ↥(closure triangleHole) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (Homeomorph.setCongr closure_triangleHole_eq).trans
      (gaugeHomeomorphClosedBall ⟨1 / 3, 1 / 3⟩ triHoleGauge continuous_triHoleGauge
        triHoleGauge_nn triHoleGauge_pos triHoleGauge_hom)
  obtain ⟨φ₀, halr₀, hfix₀⟩ := hole_alr_of_homeomorph_closedBall h_disc fun z ↦ by
    have hcl : z.1 ∈ closure triangleHole ↔ triHoleGauge (z.1 - ⟨1 / 3, 1 / 3⟩) ≤ 1 :=
      Set.ext_iff.mp closure_triangleHole_eq z.1
    rw [frontier, hI₀_open.interior_eq, Set.mem_sdiff, hcl, mem_triangleHole_iff_gauge, not_lt]
    have hz_le : triHoleGauge (z.1 - ⟨1 / 3, 1 / 3⟩) ≤ 1 := hcl.mp z.2
    have hnorm : ‖(h_disc z : ℂ)‖ = triHoleGauge (z.1 - ⟨1 / 3, 1 / 3⟩) := by
      have hset : ((Homeomorph.setCongr closure_triangleHole_eq) z : ℂ) = z.1 := rfl
      simp only [h_disc, Homeomorph.trans_apply, gaugeHomeomorphClosedBall_apply, hset]
      split_ifs with hzc
      · rw [hzc, sub_self, norm_zero]
        simpa using (triHoleGauge_hom le_rfl (0 : ℂ)).symm
      · have hne : ‖z.1 - ⟨1 / 3, 1 / 3⟩‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzc)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (triHoleGauge_nn _) (norm_nonneg _)),
          div_mul_cancel₀ _ hne]
    rw [hnorm]
    exact ⟨fun h1 ↦ le_antisymm h1.1 h1.2, fun h1 ↦ ⟨hz_le, h1.ge⟩⟩
  exact exists_ifs_complex_onePoint_sphere2_hole hW_cl_ne hW_cl_strict hW_cl_A
    (sierpinskiTriangle_subset_triOuterSet.trans triOuterSet_subset_closedBall_two)
    (fun u hu z _ ↦ triOuterSet_subset_closedBall_two (by
      rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
      exact sierpinskiTriangleIFS_mapsTo_triOuterSet w hw _ (hr_tri.1 z)))
    hI₀_open hI₀_ne hI₀_cl_ball hI₀_disj frontier_triangleHole_subset_sierpinskiTriangle
    hr₀ hr₀_compl halr₀ hfix₀ hW_cl_miss

end SierpinskiTriangle

/-! ### Part 3: Example 5.3 — The Sierpiński Carpet in `ℂ`, `OnePoint ℂ`, and `S²` -/

section SierpinskiCarpet

/-- Contraction `z ↦ (z + a + b * i) / 3` for `(a, b) ∈ Fin 3 × Fin 3`. -/
noncomputable def sierpinskiCarpetMap (p : Fin 3 × Fin 3) : C(ℂ, ℂ) :=
  ⟨fun z ↦ (z + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 3, by fun_prop⟩

/-- The 8 outer subsquare indices `{0, 1, 2}² \ {(1, 1)}`. -/
def sierpinskiCarpetIndices : Finset (Fin 3 × Fin 3) :=
  Finset.univ.erase (1, 1)

/-- Standard 8-map contracting IFS for the Sierpiński carpet. -/
noncomputable def sierpinskiCarpetIFS : Finset C(ℂ, ℂ) := by
  classical exact sierpinskiCarpetIndices.image sierpinskiCarpetMap

lemma mem_sierpinskiCarpetIFS_iff {f : C(ℂ, ℂ)} :
    f ∈ sierpinskiCarpetIFS ↔ ∃ p ∈ sierpinskiCarpetIndices, sierpinskiCarpetMap p = f := by
  classical
  change f ∈ sierpinskiCarpetIndices.image sierpinskiCarpetMap ↔ _
  exact Finset.mem_image

lemma sierpinskiCarpetIFS_nonempty : sierpinskiCarpetIFS.Nonempty :=
  ⟨sierpinskiCarpetMap (0, 0), mem_sierpinskiCarpetIFS_iff.mpr ⟨(0, 0), by decide, rfl⟩⟩

instance : Nonempty ↥sierpinskiCarpetIFS := sierpinskiCarpetIFS_nonempty.coe_sort

private lemma contractingWith_sierpinskiCarpetMap (p : Fin 3 × Fin 3) :
    ContractingWith (1 / 3 : ℝ≥0) (sierpinskiCarpetMap p) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w ↦ ?_⟩
  dsimp only [sierpinskiCarpetMap, ContinuousMap.coe_mk]
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm,
    show (z + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 3 -
      (w + (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / 3 = (z - w) / 3 by ring,
    norm_div, Complex.norm_ofNat]
  linarith

lemma sierpinskiCarpetIFS_contracting :
    ∀ f ∈ sierpinskiCarpetIFS, ∃ r : ℝ≥0, ContractingWith r f := by
  intro f hf
  obtain ⟨p, _, rfl⟩ := mem_sierpinskiCarpetIFS_iff.mp hf
  exact ⟨1 / 3, contractingWith_sierpinskiCarpetMap p⟩

lemma sierpinskiCarpetIFS_isHyperbolic :
    Dynamics.IsHyperbolicIFS (fun f : ↥sierpinskiCarpetIFS ↦ (f.1 : ℂ → ℂ)) := by
  have hw : Dynamics.IsHyperbolicIFSWith (1 / 3 : ℝ≥0)
      (fun f : ↥sierpinskiCarpetIFS ↦ (f.1 : ℂ → ℂ)) := by
    refine ⟨by norm_num, fun f ↦ ?_⟩
    dsimp only
    obtain ⟨p, _, hp⟩ := mem_sierpinskiCarpetIFS_iff.mp f.2
    rw [← hp]
    exact (contractingWith_sierpinskiCarpetMap p).2
  exact hw.isHyperbolicIFS

/-- The Sierpiński carpet as a nonempty compact subset of `ℂ`. -/
noncomputable def sierpinskiCarpetCompact : NonemptyCompacts ℂ :=
  sierpinskiCarpetIFS_isHyperbolic.attractor

/-- The Sierpiński carpet `S ⊆ ℂ` as a set. -/
noncomputable def sierpinskiCarpet : Set ℂ :=
  (sierpinskiCarpetCompact : Set ℂ)

lemma ifsSetOp_sierpinskiCarpet :
    ifsSetOp sierpinskiCarpetIFS sierpinskiCarpet = sierpinskiCarpet := by
  have h := Dynamics.iUnion_image_attractor sierpinskiCarpetIFS_isHyperbolic
  have h_eq : (⋃ f : ↥sierpinskiCarpetIFS,
      (f.1 : ℂ → ℂ) '' (sierpinskiCarpetCompact : Set ℂ)) =
      ifsSetOp sierpinskiCarpetIFS sierpinskiCarpet := by
    rw [ifsSetOp_def]
    ext z
    simp [sierpinskiCarpet]
  exact h_eq.symm.trans h

theorem isStrictAttractor_sierpinskiCarpetIFS :
    IsStrictAttractor sierpinskiCarpetIFS sierpinskiCarpetCompact ∧
      strictBasin sierpinskiCarpetIFS sierpinskiCarpetCompact = Set.univ ∧
      pointwiseBasin sierpinskiCarpetIFS sierpinskiCarpetCompact = Set.univ ∧
      IsPointwiseAttractor sierpinskiCarpetIFS sierpinskiCarpetCompact :=
  isStrictAttractor_of_contracting_of_ifsSetOp_eq sierpinskiCarpetIFS_nonempty
    sierpinskiCarpetIFS_contracting ifsSetOp_sierpinskiCarpet

lemma unitSquare_subset_closedBall_two :
    (unitSquareCompact : Set ℂ) ⊆ Metric.closedBall (0 : ℂ) 2 := by
  intro z hz
  rw [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc, mem_Icc] at hz
  rw [mem_closedBall_zero_iff]
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp
  have hre : |z.re| = z.re := abs_of_nonneg hz.1.1
  have him : |z.im| = z.im := abs_of_nonneg hz.2.1
  linarith [hz.1.2, hz.2.2]

lemma sierpinskiCarpetIFS_mapsTo_unitSquare :
    ∀ f ∈ sierpinskiCarpetIFS, ∀ z ∈ (unitSquareCompact : Set ℂ),
      f z ∈ (unitSquareCompact : Set ℂ) := by
  intro f hf z hz
  obtain ⟨p, _, rfl⟩ := mem_sierpinskiCarpetIFS_iff.mp hf
  rw [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc, mem_Icc] at hz ⊢
  have hp1_nn : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
  have hp2_nn : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
  have hp1_le : ((p.1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ p.1.2
  have hp2_le : ((p.2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ p.2.2
  simp only [sierpinskiCarpetMap, ContinuousMap.coe_mk, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma sierpinskiCarpet_subset_unitSquare :
    sierpinskiCarpet ⊆ (unitSquareCompact : Set ℂ) :=
  Dynamics.attractor_subset_of_mapsTo sierpinskiCarpetIFS_isHyperbolic
    unitSquareCompact.isCompact.isClosed unitSquareCompact.nonempty fun f z hz ↦
      sierpinskiCarpetIFS_mapsTo_unitSquare f.1 f.2 z hz

/-- Clamping retraction `z ↦ max 0 (min 1 z.re) + max 0 (min 1 z.im) * I` onto `[0, 1]²`. -/
noncomputable def unitSquareRetraction : C(ℂ, ℂ) :=
  ⟨fun z ↦ ((max (0 : ℝ) (min 1 z.re) : ℝ) : ℂ) +
    ((max (0 : ℝ) (min 1 z.im) : ℝ) : ℂ) * Complex.I, by fun_prop⟩

lemma isContinuousRetractionOnto_unitSquareRetraction :
    IsContinuousRetractionOnto unitSquareRetraction (unitSquareCompact : Set ℂ) := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [coe_unitSquareCompact, unitSquareRetraction, ContinuousMap.coe_mk, mem_ofPred_eq,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, mem_Icc]
    exact ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz
    refine Complex.ext ?_ ?_ <;>
      simp [unitSquareRetraction, min_eq_right hz.1.2, max_eq_right hz.1.1,
        min_eq_right hz.2.2, max_eq_right hz.2.1]

/-- Central open square hole `I₀ = (1/3, 2/3)²` of the Sierpiński carpet. -/
def carpetHole : Set ℂ :=
  {z : ℂ | z.re ∈ Ioo (1 / 3) (2 / 3) ∧ z.im ∈ Ioo (1 / 3) (2 / 3)}

/-- `ℓ^∞` gauge centered at `(1/2, 1/2)` whose unit ball is `carpetHole`. -/
noncomputable def carpetHoleGauge (w : ℂ) : ℝ :=
  max (6 * |w.re|) (6 * |w.im|)

private lemma continuous_carpetHoleGauge : Continuous carpetHoleGauge := by
  unfold carpetHoleGauge; fun_prop

private lemma carpetHoleGauge_nn (w : ℂ) : 0 ≤ carpetHoleGauge w :=
  le_max_of_le_left (by positivity)

private lemma carpetHoleGauge_pos (w : ℂ) (hw : w ≠ 0) : 0 < carpetHoleGauge w := by
  simp only [carpetHoleGauge, lt_max_iff]
  have hne : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra hboth; push Not at hboth; exact hw (Complex.ext hboth.1 hboth.2)
  rcases hne with hre | him
  · left; exact mul_pos (by norm_num) (abs_pos.mpr hre)
  · right; exact mul_pos (by norm_num) (abs_pos.mpr him)

private lemma carpetHoleGauge_hom {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    carpetHoleGauge (t • w) = t * carpetHoleGauge w := by
  simp only [carpetHoleGauge, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul,
    abs_of_nonneg ht]
  have h1 : 6 * (t * |w.re|) = t * (6 * |w.re|) := by ring
  have h2 : 6 * (t * |w.im|) = t * (6 * |w.im|) := by ring
  rw [h1, h2, ← mul_max_of_nonneg _ _ ht]

private lemma mem_carpetHole_iff_gauge (z : ℂ) :
    z ∈ carpetHole ↔ carpetHoleGauge (z - ⟨1 / 2, 1 / 2⟩) < 1 := by
  simp only [carpetHole, carpetHoleGauge, mem_ofPred_eq, mem_Ioo, Complex.sub_re,
    Complex.sub_im, max_lt_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hre1 : |z.re - 1 / 2| < 1 / 6 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have him1 : |z.im - 1 / 2| < 1 / 6 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hre, him⟩
    have hre1 : |z.re - 1 / 2| < 1 / 6 := by linarith
    have him1 : |z.im - 1 / 2| < 1 / 6 := by linarith
    rw [abs_lt] at hre1 him1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma closure_carpetHole_eq :
    closure carpetHole = {z : ℂ | carpetHoleGauge (z - ⟨1 / 2, 1 / 2⟩) ≤ 1} := by
  have hcl : IsClosed {z : ℂ | carpetHoleGauge (z - ⟨1 / 2, 1 / 2⟩) ≤ 1} :=
    isClosed_le (continuous_carpetHoleGauge.comp (continuous_id.sub continuous_const))
      continuous_const
  refine Subset.antisymm (hcl.closure_subset_iff.mpr fun z hz ↦ ?_) fun z hz ↦ ?_
  · rw [mem_carpetHole_iff_gauge] at hz; exact hz.le
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let c₀ : ℂ := ⟨1 / 2, 1 / 2⟩
    have h_ex_t : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖z - c₀‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖z - c₀‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · calc min 1 (ε / (2 * (‖z - c₀‖ + 1))) * ‖z - c₀‖
            ≤ (ε / (2 * (‖z - c₀‖ + 1))) * ‖z - c₀‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < ε := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [norm_nonneg (z - c₀)]
    obtain ⟨t, ht_pos, ht_le1, ht_norm⟩ := h_ex_t
    let w : ℂ := z + t • (c₀ - z)
    refine ⟨w, ?_, ?_⟩
    · rw [mem_carpetHole_iff_gauge]
      have hsub : w - c₀ = (1 - t) • (z - c₀) := by
        simp only [w, smul_sub, sub_smul, one_smul]; abel_nf
      rw [hsub, carpetHoleGauge_hom (by linarith)]
      have hz_le : carpetHoleGauge (z - c₀) ≤ 1 := hz
      nlinarith
    · rw [dist_eq_norm, show z - w = t • (z - c₀) by simp only [w, smul_sub]; abel_nf,
        norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact ht_norm

private lemma isOpen_carpetHole : IsOpen carpetHole :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private lemma frontier_carpetHole_subset_sierpinskiCarpet :
    frontier carpetHole ⊆ sierpinskiCarpet := by
  classical
  have htend := tendsto_ifsOp_iterate_of_contracting_of_ifsSetOp_eq
    sierpinskiCarpetIFS_nonempty sierpinskiCarpetIFS_contracting
    ifsSetOp_sierpinskiCarpet unitSquareCompact
  have hmem_ifs : ∀ p : Fin 3 × Fin 3, p ≠ (1, 1) →
      sierpinskiCarpetMap p ∈ sierpinskiCarpetIFS := fun p hp ↦
    Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩)
  have hbot : {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiCarpet := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiCarpetIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨hz.2, ⟨by linarith [hz.1], by linarith [hz.1]⟩⟩
    rw [mem_ifsSetOp_iff]
    by_cases h1 : z.re ≤ 1 / 3
    · refine ⟨sierpinskiCarpetMap (0, 0), hmem_ifs _ (by decide), 3 * z, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
    · by_cases h2 : z.re ≤ 2 / 3
      · refine ⟨sierpinskiCarpetMap (1, 0), hmem_ifs _ (by decide), 3 * z - 1, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
      · refine ⟨sierpinskiCarpetMap (2, 0), hmem_ifs _ (by decide), 3 * z - 2, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
  have htop : {z : ℂ | z.im = 1 ∧ z.re ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiCarpet := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiCarpetIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨hz.2, ⟨by linarith [hz.1], by linarith [hz.1]⟩⟩
    rw [mem_ifsSetOp_iff]
    by_cases h1 : z.re ≤ 1 / 3
    · refine ⟨sierpinskiCarpetMap (0, 2), hmem_ifs _ (by decide), 3 * z - 2 * Complex.I, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
    · by_cases h2 : z.re ≤ 2 / 3
      · refine ⟨sierpinskiCarpetMap (1, 2), hmem_ifs _ (by decide),
          3 * z - 1 - 2 * Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.I_re,
            Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
      · refine ⟨sierpinskiCarpetMap (2, 2), hmem_ifs _ (by decide),
          3 * z - 2 - 2 * Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
  have hleft : {z : ℂ | z.re = 0 ∧ z.im ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiCarpet := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiCarpetIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨⟨by linarith [hz.1], by linarith [hz.1]⟩, hz.2⟩
    rw [mem_ifsSetOp_iff]
    by_cases h1 : z.im ≤ 1 / 3
    · refine ⟨sierpinskiCarpetMap (0, 0), hmem_ifs _ (by decide), 3 * z, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
    · by_cases h2 : z.im ≤ 2 / 3
      · refine ⟨sierpinskiCarpetMap (0, 1), hmem_ifs _ (by decide), 3 * z - Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
      · refine ⟨sierpinskiCarpetMap (0, 2), hmem_ifs _ (by decide), 3 * z - 2 * Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
  have hright : {z : ℂ | z.re = 1 ∧ z.im ∈ Icc (0 : ℝ) 1} ⊆ sierpinskiCarpet := by
    refine subset_attractor_of_subset_ifsSetOp sierpinskiCarpetIFS_nonempty htend
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simp only [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc] at hz ⊢
      exact ⟨⟨by linarith [hz.1], by linarith [hz.1]⟩, hz.2⟩
    rw [mem_ifsSetOp_iff]
    by_cases h1 : z.im ≤ 1 / 3
    · refine ⟨sierpinskiCarpetMap (2, 0), hmem_ifs _ (by decide), 3 * z - 2, ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, mem_Icc]
        exact ⟨by linarith [hz.1], ⟨by linarith [hz.2.1], by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
    · by_cases h2 : z.im ≤ 2 / 3
      · refine ⟨sierpinskiCarpetMap (2, 1), hmem_ifs _ (by decide),
          3 * z - 2 - Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
      · refine ⟨sierpinskiCarpetMap (2, 2), hmem_ifs _ (by decide),
          3 * z - 2 - 2 * Complex.I, ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith [hz.1], ⟨by linarith, by linarith [hz.2.2]⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
  intro z hz
  rw [frontier, closure_carpetHole_eq, isOpen_carpetHole.interior_eq, Set.mem_sdiff,
    mem_ofPred_eq, mem_carpetHole_iff_gauge, not_lt] at hz
  have hgauge1 : carpetHoleGauge (z - ⟨1 / 2, 1 / 2⟩) = 1 := le_antisymm hz.1 hz.2
  simp only [carpetHoleGauge, Complex.sub_re, Complex.sub_im] at hgauge1
  have hre_b : |z.re - 1 / 2| ≤ 1 / 6 := by
    have := (le_max_left _ _).trans_eq hgauge1; linarith
  have him_b : |z.im - 1 / 2| ≤ 1 / 6 := by
    have := (le_max_right _ _).trans_eq hgauge1; linarith
  rw [abs_le] at hre_b him_b
  rw [← ifsSetOp_sierpinskiCarpet, mem_ifsSetOp_iff]
  by_cases him_lo : z.im = 1 / 3
  · refine ⟨sierpinskiCarpetMap (1, 0), hmem_ifs _ (by decide), 3 * z - 1,
      htop ?_, ?_⟩
    · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, mem_Icc]
      exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
    · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
  · by_cases him_hi : z.im = 2 / 3
    · refine ⟨sierpinskiCarpetMap (1, 2), hmem_ifs _ (by decide),
        3 * z - 1 - 2 * Complex.I, hbot ?_, ?_⟩
      · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.I_re,
          Complex.I_im, mem_Icc]
        exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
      · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
    · have hre_eq : |z.re - 1 / 2| = 1 / 6 := by
        have him_gt : 1 / 3 < z.im := lt_of_le_of_ne (by linarith) (Ne.symm him_lo)
        have him_lt : z.im < 2 / 3 := lt_of_le_of_ne (by linarith) him_hi
        have hlt_im : 6 * |z.im - 1 / 2| < 1 := by
          have : |z.im - 1 / 2| < 1 / 6 := abs_lt.mpr ⟨by linarith, by linarith⟩
          linarith
        have hmax := hgauge1
        rcases le_total (6 * |z.re - 1 / 2|) (6 * |z.im - 1 / 2|) with hle | hgt
        · rw [max_eq_right hle] at hmax; linarith
        · rw [max_eq_left hgt] at hmax; linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 6) |>.mp hre_eq with hpos | hneg
      · refine ⟨sierpinskiCarpetMap (2, 1), hmem_ifs _ (by decide),
          3 * z - 2 - Complex.I, hleft ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]
      · refine ⟨sierpinskiCarpetMap (0, 1), hmem_ifs _ (by decide),
          3 * z - Complex.I, hright ?_, ?_⟩
        · simp only [mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mem_Icc]
          exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
        · refine Complex.ext ?_ ?_ <;> simp [sierpinskiCarpetMap]

/-- **Example 5.3 (Sierpiński carpet in `ℂ`, `OnePoint ℂ`, and `S²`)**: the Sierpiński carpet
is a pointwise, non-strict attractor with global basin for an IFS on `ℂ`, `OnePoint ℂ`, and `S²`. -/
theorem exists_ifs_sierpinskiCarpet :
    (∃ F : Finset C(ℂ, ℂ),
      pointwiseBasin F sierpinskiCarpetCompact = univ ∧
      IsPointwiseAttractor F sierpinskiCarpetCompact ∧
      ¬ IsStrictAttractor F sierpinskiCarpetCompact) ∧
    (let A_hat := sierpinskiCarpetCompact.map ((↑) : ℂ → OnePoint ℂ) OnePoint.continuous_coe
     ∃ F_hat : Finset C(OnePoint ℂ, OnePoint ℂ),
      pointwiseBasin F_hat A_hat = univ ∧
      IsPointwiseAttractor F_hat A_hat ∧
      ¬ IsStrictAttractor F_hat A_hat) ∧
    (let A_sp := sierpinskiCarpetCompact.map
        (onePointComplexHomeoUnitSphere ∘ ((↑) : ℂ → OnePoint ℂ))
        (onePointComplexHomeoUnitSphere.continuous.comp OnePoint.continuous_coe)
     ∃ F_sp : Finset C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      pointwiseBasin F_sp A_sp = univ ∧
      IsPointwiseAttractor F_sp A_sp ∧
      ¬ IsStrictAttractor F_sp A_sp) := by
  classical
  obtain ⟨hW_cl_ne, hW_cl_A, hW_cl_strict⟩ := retracted_contractions_strict
    sierpinskiCarpetIFS_nonempty sierpinskiCarpetIFS_contracting ifsSetOp_sierpinskiCarpet
    sierpinskiCarpet_subset_unitSquare sierpinskiCarpetIFS_mapsTo_unitSquare
    isContinuousRetractionOnto_unitSquareRetraction
  let W_cl := sierpinskiCarpetIFS.image (fun w ↦ w.comp unitSquareRetraction)
  have hI₀_open : IsOpen carpetHole := isOpen_carpetHole
  have hI₀_ne : carpetHole.Nonempty :=
    ⟨⟨1 / 2, 1 / 2⟩, by simp [carpetHole]; norm_num⟩
  have hI₀_cl_ball : closure carpetHole ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rw [closure_carpetHole_eq]
    intro z hz
    apply unitSquare_subset_closedBall_two
    simp only [coe_unitSquareCompact, carpetHoleGauge, mem_ofPred_eq, Complex.sub_re,
      Complex.sub_im, max_le_iff, mem_Icc] at hz ⊢
    rcases hz with ⟨hre, him⟩
    have hre1 : |z.re - 1 / 2| ≤ 1 / 6 := by linarith
    have him1 : |z.im - 1 / 2| ≤ 1 / 6 := by linarith
    rw [abs_le] at hre1 him1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hW_cl_miss : ∀ u ∈ W_cl, ∀ z ∈ Metric.closedBall (0 : ℂ) 2, u z ∉ carpetHole := by
    intro u hu z _
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨p, hp, rfl⟩ := mem_sierpinskiCarpetIFS_iff.mp hw
    have hp_ne : p ≠ (1, 1) := (Finset.mem_erase.mp hp).1
    have hz_sq := isContinuousRetractionOnto_unitSquareRetraction.1 z
    rw [coe_unitSquareCompact, mem_ofPred_eq, mem_Icc, mem_Icc] at hz_sq
    simp only [carpetHole, ContinuousMap.comp_apply, sierpinskiCarpetMap, ContinuousMap.coe_mk,
      mem_ofPred_eq, mem_Ioo, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, not_and_or, not_lt]
    have hp1_lt : p.1.1 < 3 := p.1.2
    have hp2_lt : p.2.1 < 3 := p.2.2
    have hp_cases : p.1.1 ≠ 1 ∨ p.2.1 ≠ 1 := by
      by_contra hboth
      push Not at hboth
      exact hp_ne (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
    rcases hp_cases with hp1 | hp2
    · left
      have h13 : p.1.1 = 0 ∨ p.1.1 = 2 := by omega
      rcases h13 with h0 | h2
      · left; simp [h0]; linarith [hz_sq.1.2]
      · right; simp [h2]; linarith [hz_sq.1.1]
    · right
      have h13 : p.2.1 = 0 ∨ p.2.1 = 2 := by omega
      rcases h13 with h0 | h2
      · left; simp [h0]; linarith [hz_sq.2.2]
      · right; simp [h2]; linarith [hz_sq.2.1]
  have hI₀_disj : Disjoint carpetHole sierpinskiCarpet := by
    rw [Set.disjoint_left]
    intro z hzI hzS
    rw [← ifsSetOp_sierpinskiCarpet, mem_ifsSetOp_iff] at hzS
    obtain ⟨w, hw, y, hyS, rfl⟩ := hzS
    have hy_sq := sierpinskiCarpet_subset_unitSquare hyS
    have hwy : (w.comp unitSquareRetraction) y = w y := by
      simp [isContinuousRetractionOnto_unitSquareRetraction.2 y hy_sq]
    rw [← hwy] at hzI
    exact hW_cl_miss (w.comp unitSquareRetraction) (Finset.mem_image_of_mem _ hw) y
      (unitSquare_subset_closedBall_two hy_sq) hzI
  let r₀ := gaugeRadialRetraction ⟨1 / 2, 1 / 2⟩ carpetHoleGauge continuous_carpetHoleGauge
  have hr₀ : IsContinuousRetractionOnto r₀ (closure carpetHole) := by
    rw [closure_carpetHole_eq]
    exact isContinuousRetractionOnto_gaugeRadialRetraction ⟨1 / 2, 1 / 2⟩ carpetHoleGauge
      continuous_carpetHoleGauge carpetHoleGauge_hom
  have hr₀_compl : ∀ z ∉ carpetHole, r₀ z ∈ frontier carpetHole := by
    intro z hz
    rw [mem_carpetHole_iff_gauge, not_lt] at hz
    rw [frontier, closure_carpetHole_eq, hI₀_open.interior_eq, Set.mem_sdiff, mem_ofPred_eq,
      mem_carpetHole_iff_gauge, not_lt]
    have h1 := gaugeRadialRetraction_eq_one_of_one_le ⟨1 / 2, 1 / 2⟩ carpetHoleGauge
      continuous_carpetHoleGauge carpetHoleGauge_hom hz
    exact ⟨h1.le, h1.ge⟩
  let h_disc : ↥(closure carpetHole) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    (Homeomorph.setCongr closure_carpetHole_eq).trans
      (gaugeHomeomorphClosedBall ⟨1 / 2, 1 / 2⟩ carpetHoleGauge continuous_carpetHoleGauge
        carpetHoleGauge_nn carpetHoleGauge_pos carpetHoleGauge_hom)
  obtain ⟨φ₀, halr₀, hfix₀⟩ := hole_alr_of_homeomorph_closedBall h_disc fun z ↦ by
    have hcl : z.1 ∈ closure carpetHole ↔ carpetHoleGauge (z.1 - ⟨1 / 2, 1 / 2⟩) ≤ 1 :=
      Set.ext_iff.mp closure_carpetHole_eq z.1
    rw [frontier, hI₀_open.interior_eq, Set.mem_sdiff, hcl, mem_carpetHole_iff_gauge, not_lt]
    have hz_le : carpetHoleGauge (z.1 - ⟨1 / 2, 1 / 2⟩) ≤ 1 := hcl.mp z.2
    have hnorm : ‖(h_disc z : ℂ)‖ = carpetHoleGauge (z.1 - ⟨1 / 2, 1 / 2⟩) := by
      have hset : ((Homeomorph.setCongr closure_carpetHole_eq) z : ℂ) = z.1 := rfl
      simp only [h_disc, Homeomorph.trans_apply, gaugeHomeomorphClosedBall_apply, hset]
      split_ifs with hzc
      · rw [hzc, sub_self, norm_zero]
        simpa using (carpetHoleGauge_hom le_rfl (0 : ℂ)).symm
      · have hne : ‖z.1 - ⟨1 / 2, 1 / 2⟩‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzc)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (carpetHoleGauge_nn _) (norm_nonneg _)),
          div_mul_cancel₀ _ hne]
    rw [hnorm]
    exact ⟨fun h1 ↦ le_antisymm h1.1 h1.2, fun h1 ↦ ⟨hz_le, h1.ge⟩⟩
  exact exists_ifs_complex_onePoint_sphere2_hole hW_cl_ne hW_cl_strict hW_cl_A
    (sierpinskiCarpet_subset_unitSquare.trans unitSquare_subset_closedBall_two)
    (fun u hu z _ ↦ unitSquare_subset_closedBall_two (by
      rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
      exact sierpinskiCarpetIFS_mapsTo_unitSquare w hw _
        (isContinuousRetractionOnto_unitSquareRetraction.1 z)))
    hI₀_open hI₀_ne hI₀_cl_ball hI₀_disj frontier_carpetHole_subset_sierpinskiCarpet
    hr₀ hr₀_compl halr₀ hfix₀ hW_cl_miss

end SierpinskiCarpet

end Papers.arxiv_2206_03244
