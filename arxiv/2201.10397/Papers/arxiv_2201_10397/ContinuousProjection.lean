module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.ContinuousBalance
public import Papers.arxiv_2201_10397.ContinuousWeightedL2

/-!
# Continuous Weighted $L^2_w(\mathbb{R})$ Orthogonal Projections and Decomposition

Formalizes weighted $L^2_w(\mathbb{R})$ orthogonal projections (`contProjP1`, `contProjP2`,
`contProjP3`), variational and `Submodule.starProjection` characterization
(`contProjP3_variational`, `contProjP3_eq_starProjection`), and the conservative/nonconservative
decomposition (`contConservPart`, `contNonconservPart`, `prop_f_decomp`, `contProjP1_P2_moments`)
from Guo--Qiu (arXiv:2201.10397, Section 3.2; `\label{eq: projc}`, `\label{prop: f_decomp}`,
`\label{eq: f_decom}`, `\label{eq:f1_cont}`, `\label{rem:35}`).

## Source Notes

* Hypothesis of `\label{prop: f_decomp}` in Section 3.2: assuming only $f \in L^2_w(\mathbb{R})$
  does not imply $\tilde{f} = f / w \in L^2_w(\mathbb{R})$ or integrability of $f$; `prop_f_decomp`
  uses the sharp hypothesis $\tilde{f} = f / w \in L^2_w(\mathbb{R})$.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory Polynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology

section ProjectorsAndDecomp

/-- Orthogonalization shift $c_w = \langle 1, v^2 \rangle_w / \|1\|_w^2$. -/
noncomputable def contOrthRatio (w : ℝ → ℝ) : ℝ :=
  contWeightedInner w (fun _ ↦ 1) (fun v ↦ v ^ 2) / contWeightedNormSq w (fun _ ↦ 1)

theorem contOrthRatio_def (w : ℝ → ℝ) : contOrthRatio w =
    contWeightedInner w (fun _ ↦ 1) (fun v ↦ v ^ 2) / contWeightedNormSq w (fun _ ↦ 1) := rfl

theorem contOrthRatio_gaussianWeight {a : ℝ} (ha : 0 < a) :
    contOrthRatio (gaussianWeight a) = 1 / (2 * a) := by
  obtain ⟨h1, _, h1sq, _⟩ := contWeightedMoments_gaussianWeight ha
  have hne : Real.sqrt (Real.pi / a) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
  rw [contOrthRatio_def, h1sq, h1]; field_simp

theorem contOrthRatio_std : contOrthRatio stdGaussianWeight = 1 := by
  rw [stdGaussianWeight_def, contOrthRatio_gaussianWeight (by norm_num)]; norm_num

/-- Orthogonal projection $P_1(h)$ onto $\mathrm{span}\{1\}$ in $L^2_w(\mathbb{R})$. -/
noncomputable def contProjP1 (w h : ℝ → ℝ) (_v : ℝ) : ℝ :=
  contWeightedInner w h (fun _ ↦ 1) / contWeightedNormSq w (fun _ ↦ 1)

theorem contProjP1_def (w h : ℝ → ℝ) (v : ℝ) : contProjP1 w h v =
    contWeightedInner w h (fun _ ↦ 1) / contWeightedNormSq w (fun _ ↦ 1) := rfl

@[simp, grind =] theorem contProjP1_zero (w : ℝ → ℝ) (v : ℝ) : contProjP1 w 0 v = 0 := by
  simp [contProjP1_def]

/-- Orthogonal projection $P_2(h)$ onto $\mathrm{span}\{1, v\}$ in $L^2_w(\mathbb{R})$. -/
noncomputable def contProjP2 (w h : ℝ → ℝ) (v : ℝ) : ℝ :=
  contProjP1 w h v + (contWeightedInner w h id / contWeightedNormSq w id) * v

theorem contProjP2_def (w h : ℝ → ℝ) (v : ℝ) : contProjP2 w h v =
    contProjP1 w h v + (contWeightedInner w h id / contWeightedNormSq w id) * v := rfl

@[simp, grind =] theorem contProjP2_zero (w : ℝ → ℝ) (v : ℝ) : contProjP2 w 0 v = 0 := by
  simp [contProjP2_def]

/-- Orthogonal projection $P_3(h)$ onto $\mathrm{span}\{1, v, v^2\}$ in $L^2_w(\mathbb{R})$. -/
noncomputable def contProjP3 (w h : ℝ → ℝ) (v : ℝ) : ℝ :=
  contProjP2 w h v + (contWeightedInner w h (fun u ↦ u ^ 2 - contOrthRatio w) /
    contWeightedNormSq w (fun u ↦ u ^ 2 - contOrthRatio w)) * (v ^ 2 - contOrthRatio w)

theorem contProjP3_def (w h : ℝ → ℝ) (v : ℝ) : contProjP3 w h v = contProjP2 w h v +
    (contWeightedInner w h (fun u ↦ u ^ 2 - contOrthRatio w) /
      contWeightedNormSq w (fun u ↦ u ^ 2 - contOrthRatio w)) * (v ^ 2 - contOrthRatio w) := rfl

@[simp, grind =] theorem contProjP3_zero (w : ℝ → ℝ) (v : ℝ) : contProjP3 w 0 v = 0 := by
  simp [contProjP3_def]

theorem contProjP1_mem_span (w h : ℝ → ℝ) :
    contProjP1 w h ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ))} := by
  have heq : contProjP1 w h = (contWeightedInner w h (fun _ ↦ 1) /
      contWeightedNormSq w (fun _ ↦ 1)) • (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext v; simp [contProjP1_def]
  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem contProjP2_mem_span (w h : ℝ → ℝ) :
    contProjP2 w h ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id} := by
  have heq : contProjP2 w h = contProjP1 w h +
      (contWeightedInner w h id / contWeightedNormSq w id) • id := by
    ext v; simp [contProjP2_def]
  rw [heq]; exact Submodule.add_mem _ (Submodule.span_mono (by simp) (contProjP1_mem_span w h))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem contProjP3_mem_span (w h : ℝ → ℝ) :
    contProjP3 w h ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)} := by
  let b₂ : ℝ → ℝ := fun v ↦ v ^ 2 - contOrthRatio w
  have hb₂ : b₂ ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)} := by
    have hsub : b₂ = (fun v : ℝ ↦ v ^ 2) - contOrthRatio w • (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext v; simp [b₂]
    rw [hsub]; exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have heq : contProjP3 w h = contProjP2 w h +
      (contWeightedInner w h b₂ / contWeightedNormSq w b₂) • b₂ := by
    ext v; simp [contProjP3_def, b₂]
  rw [heq]
  have hsub12 : ({(fun _ : ℝ ↦ (1 : ℝ)), id} : Set (ℝ → ℝ)) ⊆
      {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)} :=
    Set.insert_subset_iff.mpr ⟨Set.mem_insert _ _,
      Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
  exact Submodule.add_mem _ (Submodule.span_mono hsub12 (contProjP2_mem_span w h))
    (Submodule.smul_mem _ _ hb₂)

private lemma exists_poly_of_mem_span3 {g : ℝ → ℝ}
    (hg : g ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)}) :
    ∃ d₁ d₂ d₃ : ℝ, g = (C d₁ + C d₂ * X + C d₃ * X ^ 2).eval := by
  rw [Submodule.mem_span_insert] at hg; rcases hg with ⟨d₁, z, hz, hdz⟩
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨d₂, d₃, rfl⟩
  refine ⟨d₁, d₂, d₃, ?_⟩
  ext v; have hv := congrFun hdz v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq] at hv; simp [hv]; ring

private lemma integrable_mul_poly_mul_gaussianWeight_of_memLp {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianWeightedMeasure a)) (q : ℝ[X]) :
    Integrable (fun v ↦ h v * q.eval v * gaussianWeight a v) := by
  have hmul := hh.integrable_mul (memLp_poly_gaussianWeightedMeasure ha q)
  rw [gaussianWeightedMeasure_def, integrable_withDensity_iff
    (measurable_gaussianWeight a).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmul
  refine hmul.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight_pos a v).le, Pi.mul_apply]

private lemma contProjP1_basis_inner {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) :
    contWeightedInner (gaussianWeight a) (contProjP1 (gaussianWeight a) h) (fun _ ↦ 1) =
      contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) := by
  have hne : contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1) ≠ 0 := by
    rw [(contWeightedMoments_gaussianWeight ha).1]
    exact (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne'
  have hfun : contProjP1 (gaussianWeight a) h =
      (contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) /
        contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1)) • (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext v; simp [contProjP1_def]
  rw [hfun, contWeightedInner_smul_left, ← contWeightedNormSq_def, div_mul_cancel₀ _ hne]

/-- Variational projection (`\label{eq: projc}`) for $P_1$ onto $\mathrm{span}\{1\}$. -/
theorem contProjP1_variational {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    {g : ℝ → ℝ} (hg : g ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ))}) :
    contWeightedInner (gaussianWeight a) (contProjP1 (gaussianWeight a) h) g =
      contWeightedInner (gaussianWeight a) h g := by
  rcases Submodule.mem_span_singleton.mp hg with ⟨c, rfl⟩
  rw [contWeightedInner_smul_right, contWeightedInner_smul_right, contProjP1_basis_inner ha h]

private lemma contProjP2_basis_inner {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) :
    contWeightedInner (gaussianWeight a) (contProjP2 (gaussianWeight a) h) (fun _ ↦ 1) =
      contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) ∧
    contWeightedInner (gaussianWeight a) (contProjP2 (gaussianWeight a) h) id =
      contWeightedInner (gaussianWeight a) h id := by
  obtain ⟨_, hid, _, _, hort, _, _⟩ := contWeightedMoments_gaussianWeight ha
  have hidne : contWeightedNormSq (gaussianWeight a) id ≠ 0 := by
    rw [hid]; exact div_ne_zero (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne' (by positivity)
  have hp1_eq : contProjP1 (gaussianWeight a) h =
      (contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) /
        contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1)) • (fun _ : ℝ ↦ (1 : ℝ)) := by
    ext v; simp [contProjP1_def]
  have hp2 : contProjP2 (gaussianWeight a) h = contProjP1 (gaussianWeight a) h +
      (contWeightedInner (gaussianWeight a) h id /
        contWeightedNormSq (gaussianWeight a) id) • id := by
    ext v; simp [contProjP2_def]
  let c₁ := contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) /
    contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1)
  let c₂ := contWeightedInner (gaussianWeight a) h id /
    contWeightedNormSq (gaussianWeight a) id
  have hp1_int : ∀ q : ℝ[X], Integrable (fun v ↦
      contProjP1 (gaussianWeight a) h v * q.eval v * gaussianWeight a v) := fun q ↦ by
    rw [hp1_eq]
    exact ((integrable_poly_mul_gaussianWeight ha q).const_mul c₁).congr
      (ae_of_all _ fun v ↦ by simp [c₁]; ring)
  have hid_int : ∀ q : ℝ[X], Integrable (fun v ↦ (c₂ • id) v * q.eval v * gaussianWeight a v) :=
    fun q ↦ ((integrable_poly_mul_gaussianWeight ha (X * q)).const_mul c₂).congr
      (ae_of_all _ fun v ↦ by simp; ring)
  refine ⟨?_, ?_⟩
  · rw [hp2, contWeightedInner_add_left (by simpa using hp1_int 1) (by simpa using hid_int 1),
      contProjP1_basis_inner ha h, contWeightedInner_smul_left,
      contWeightedInner_symm _ id _, hort, mul_zero, add_zero]
  · rw [hp2, contWeightedInner_add_left (by simpa using hp1_int X) (by simpa using hid_int X),
      hp1_eq, contWeightedInner_smul_left, hort, mul_zero, zero_add, contWeightedInner_smul_left,
      ← contWeightedNormSq_def, div_mul_cancel₀ _ hidne]

/-- Variational projection (`\label{eq: projc}`) for $P_2$ onto $\mathrm{span}\{1, v\}$. -/
theorem contProjP2_variational {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianWeightedMeasure a))
    {g : ℝ → ℝ} (hg : g ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id}) :
    contWeightedInner (gaussianWeight a) (contProjP2 (gaussianWeight a) h) g =
      contWeightedInner (gaussianWeight a) h g := by
  rcases Submodule.mem_span_pair.mp hg with ⟨c₁, c₂, rfl⟩
  rcases Submodule.mem_span_pair.mp (contProjP2_mem_span (gaussianWeight a) h) with ⟨d₁, d₂, hd⟩
  have hp2_int : ∀ q : ℝ[X], Integrable (fun v ↦
      contProjP2 (gaussianWeight a) h v * q.eval v * gaussianWeight a v) := fun q ↦ by
    rw [← hd]
    have hq : (fun v ↦ (d₁ • (fun _ : ℝ ↦ (1 : ℝ)) + d₂ • (id : ℝ → ℝ)) v * q.eval v *
          gaussianWeight a v) =
        fun v ↦ ((C d₁ + C d₂ * X) * q).eval v * gaussianWeight a v := by ext v; simp
    rw [hq]; exact integrable_poly_mul_gaussianWeight ha _
  rw [contWeightedInner_add_right
      (((hp2_int 1).const_mul c₁).congr (ae_of_all _ fun v ↦ by simp; ring))
      (((hp2_int X).const_mul c₂).congr (ae_of_all _ fun v ↦ by simp; ring)),
    contWeightedInner_add_right
      (((integrable_mul_poly_mul_gaussianWeight_of_memLp ha hh 1).const_mul c₁).congr
        (ae_of_all _ fun v ↦ by simp; ring))
      (((integrable_mul_poly_mul_gaussianWeight_of_memLp ha hh X).const_mul c₂).congr
        (ae_of_all _ fun v ↦ by simp; ring)),
    contWeightedInner_smul_right, contWeightedInner_smul_right,
    contWeightedInner_smul_right, contWeightedInner_smul_right,
    (contProjP2_basis_inner ha h).1, (contProjP2_basis_inner ha h).2]

/-- Variational projection (`\label{eq: projc}`) for $P_3$ onto $\mathrm{span}\{1, v, v^2\}$. -/
theorem contProjP3_variational {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianWeightedMeasure a))
    {g : ℝ → ℝ} (hg : g ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)}) :
    contWeightedInner (gaussianWeight a) (contProjP3 (gaussianWeight a) h) g =
      contWeightedInner (gaussianWeight a) h g := by
  obtain ⟨_, _, _, hb2, _, hort02, hort12⟩ := contWeightedMoments_gaussianWeight ha
  have hb2ne : contWeightedNormSq (gaussianWeight a) (fun v ↦ v ^ 2 - 1 / (2 * a)) ≠ 0 := by
    rw [hb2]; exact div_ne_zero (Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)).ne' (by positivity)
  let b₂ : ℝ → ℝ := fun v ↦ v ^ 2 - 1 / (2 * a)
  let qb₂ : ℝ[X] := X ^ 2 - C (1 / (2 * a))
  have hqb₂ : ∀ v, qb₂.eval v = b₂ v := fun v ↦ by simp [qb₂, b₂]
  let c₃ := contWeightedInner (gaussianWeight a) h b₂ / contWeightedNormSq (gaussianWeight a) b₂
  have hp3 : contProjP3 (gaussianWeight a) h = contProjP2 (gaussianWeight a) h + c₃ • b₂ := by
    ext v; simp [contProjP3_def, contOrthRatio_gaussianWeight ha, b₂, c₃]
  rcases Submodule.mem_span_pair.mp (contProjP2_mem_span (gaussianWeight a) h) with ⟨e₁, e₂, he⟩
  have hp2_int : ∀ q : ℝ[X], Integrable (fun v ↦
      contProjP2 (gaussianWeight a) h v * q.eval v * gaussianWeight a v) := fun q ↦ by
    rw [← he]
    have hq : (fun v ↦ (e₁ • (fun _ : ℝ ↦ (1 : ℝ)) + e₂ • (id : ℝ → ℝ)) v * q.eval v *
          gaussianWeight a v) =
        fun v ↦ ((C e₁ + C e₂ * X) * q).eval v * gaussianWeight a v := by ext v; simp
    rw [hq]; exact integrable_poly_mul_gaussianWeight ha _
  have hb2_int : ∀ q : ℝ[X], Integrable (fun v ↦ (c₃ • b₂) v * q.eval v * gaussianWeight a v) :=
    fun q ↦ by
      have hq : (fun v ↦ (c₃ • b₂) v * q.eval v * gaussianWeight a v) =
          fun v ↦ ((C c₃ * qb₂) * q).eval v * gaussianWeight a v := by ext v; simp [b₂, qb₂]
      rw [hq]; exact integrable_poly_mul_gaussianWeight ha _
  have hp3_basis :
      contWeightedInner (gaussianWeight a) (contProjP3 (gaussianWeight a) h) (fun _ ↦ 1) =
        contWeightedInner (gaussianWeight a) h (fun _ ↦ 1) ∧
      contWeightedInner (gaussianWeight a) (contProjP3 (gaussianWeight a) h) id =
        contWeightedInner (gaussianWeight a) h id ∧
      contWeightedInner (gaussianWeight a) (contProjP3 (gaussianWeight a) h) b₂ =
        contWeightedInner (gaussianWeight a) h b₂ := by
    have hi_e1 : Integrable (fun v ↦ (e₁ • (fun _ : ℝ ↦ (1 : ℝ))) v * b₂ v * gaussianWeight a v) :=
      (integrable_poly_mul_gaussianWeight ha (C e₁ * qb₂)).congr
        (ae_of_all _ fun v ↦ by simp [qb₂, b₂])
    have hi_e2 : Integrable (fun v ↦ (e₂ • (id : ℝ → ℝ)) v * b₂ v * gaussianWeight a v) :=
      (integrable_poly_mul_gaussianWeight ha (C e₂ * X * qb₂)).congr
        (ae_of_all _ fun v ↦ by simp [qb₂, b₂])
    have hp2_b2 :
        contWeightedInner (gaussianWeight a) (contProjP2 (gaussianWeight a) h) b₂ = 0 := by
      rw [← he, contWeightedInner_add_left hi_e1 hi_e2,
        contWeightedInner_smul_left, contWeightedInner_smul_left, hort02, hort12]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hp3, contWeightedInner_add_left (by simpa using hp2_int 1) (by simpa using hb2_int 1),
        (contProjP2_basis_inner ha h).1, contWeightedInner_smul_left,
        contWeightedInner_symm _ b₂ _, hort02, mul_zero, add_zero]
    · rw [hp3, contWeightedInner_add_left (by simpa using hp2_int X) (by simpa using hb2_int X),
        (contProjP2_basis_inner ha h).2, contWeightedInner_smul_left,
        contWeightedInner_symm _ b₂ _, hort12, mul_zero, add_zero]
    · have hp2_qb2 := hp2_int qb₂
      have hb2_qb2 := hb2_int qb₂
      simp_rw [hqb₂] at hp2_qb2 hb2_qb2
      rw [hp3, contWeightedInner_add_left hp2_qb2 hb2_qb2,
        hp2_b2, zero_add, contWeightedInner_smul_left, ← contWeightedNormSq_def,
        div_mul_cancel₀ _ hb2ne]
  rcases exists_poly_of_mem_span3 hg with ⟨d₁, d₂, d₃, rfl⟩
  rcases exists_poly_of_mem_span3 (contProjP3_mem_span (gaussianWeight a) h) with
    ⟨p₁, p₂, p₃, hp3e⟩
  let qg₁ : ℝ[X] := C (d₁ + d₃ / (2 * a)) + C d₂ * X
  let qg₂ : ℝ[X] := C d₃ * qb₂
  let qp : ℝ[X] := C p₁ + C p₂ * X + C p₃ * X ^ 2
  have hg_split : (C d₁ + C d₂ * X + C d₃ * X ^ 2).eval = qg₁.eval + qg₂.eval := by
    ext v; simp [qg₁, qg₂, qb₂]; ring
  have hp3_int : ∀ q : ℝ[X], Integrable (fun v ↦
      contProjP3 (gaussianWeight a) h v * q.eval v * gaussianWeight a v) := fun q ↦ by
    rw [hp3e]; exact (integrable_poly_mul_gaussianWeight ha (qp * q)).congr
      (ae_of_all _ fun v ↦ by simp [qp])
  rw [hg_split, contWeightedInner_add_right (hp3_int qg₁) (hp3_int qg₂),
    contWeightedInner_add_right (integrable_mul_poly_mul_gaussianWeight_of_memLp ha hh qg₁)
      (integrable_mul_poly_mul_gaussianWeight_of_memLp ha hh qg₂)]
  have hqg1 : qg₁.eval = (d₁ + d₃ / (2 * a)) • (fun _ : ℝ ↦ (1 : ℝ)) + d₂ • id := by
    ext v; simp [qg₁]
  have hqg2 : qg₂.eval = d₃ • b₂ := by ext v; simp [qg₂, qb₂, b₂]
  have hp3_1 : Integrable (fun v ↦ contProjP3 (gaussianWeight a) h v *
      ((d₁ + d₃ / (2 * a)) • (fun _ : ℝ ↦ (1 : ℝ))) v * gaussianWeight a v) := by
    simpa [Pi.smul_apply, smul_eq_mul] using (integrable_poly_mul_gaussianWeight ha
      (qp * C (d₁ + d₃ / (2 * a)))).congr (ae_of_all _ fun v ↦ by rw [hp3e]; simp [qp])
  have hp3_X : Integrable (fun v ↦ contProjP3 (gaussianWeight a) h v * (d₂ • id) v *
      gaussianWeight a v) := by
    simpa [Pi.smul_apply, smul_eq_mul] using (integrable_poly_mul_gaussianWeight ha
      (qp * (C d₂ * X))).congr (ae_of_all _ fun v ↦ by rw [hp3e]; simp [qp])
  have hh_1 : Integrable (fun v ↦ h v * ((d₁ + d₃ / (2 * a)) • (fun _ : ℝ ↦ (1 : ℝ))) v *
      gaussianWeight a v) := by
    simpa [Pi.smul_apply, smul_eq_mul] using (integrable_mul_poly_mul_gaussianWeight_of_memLp
      ha hh (C (d₁ + d₃ / (2 * a)))).congr (ae_of_all _ fun v ↦ by simp)
  have hh_X : Integrable (fun v ↦ h v * (d₂ • id) v * gaussianWeight a v) := by
    simpa [Pi.smul_apply, smul_eq_mul] using (integrable_mul_poly_mul_gaussianWeight_of_memLp
      ha hh (C d₂ * X)).congr (ae_of_all _ fun v ↦ by simp)
  rw [hqg1, hqg2, contWeightedInner_add_right hp3_1 hp3_X, contWeightedInner_add_right hh_1 hh_X]
  simp only [contWeightedInner_smul_right, hp3_basis.1, hp3_basis.2.1, hp3_basis.2.2]

/-- Variational projection (`\label{eq: projc}`) in rescaled form. -/
theorem contProjP3_variational_rescaled {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale (gaussianWeight a) (f x)) 2 (gaussianWeightedMeasure a))
    {g : ℝ → ℝ} (hg : g ∈ Submodule.span ℝ {(fun _ : ℝ ↦ (1 : ℝ)), id, (fun v : ℝ ↦ v ^ 2)}) :
    ∫ v, gaussianWeight a v *
        contProjP3 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x)) v * g v =
      ∫ v, f x v * g v := by
  have h1 : contWeightedInner (gaussianWeight a)
      (contProjP3 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x))) g =
      ∫ v, gaussianWeight a v *
        contProjP3 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x)) v * g v := by
    rw [contWeightedInner_def]; congr 1; ext v; ring
  have h2 : contWeightedInner (gaussianWeight a)
      (contWeightedRescale (gaussianWeight a) (f x)) g = ∫ v, f x v * g v := by
    rw [contWeightedInner_def]; congr 1; ext v
    rw [contWeightedRescale_def, mul_right_comm, div_mul_cancel₀ _ (gaussianWeight_ne_zero a v)]
  rw [← h1, ← h2]; exact contProjP3_variational ha hf hg

/-- Hilbert-space projection bridge: in $L^2(\mathrm{gaussianWeightedMeasure}\; a)$, `contProjP3`
coincides with `Submodule.starProjection` onto $\mathrm{span}\{1, v, v^2\}$. -/
theorem contProjP3_eq_starProjection {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : MemLp h 2 (gaussianWeightedMeasure a)) :
    let b₀ : Lp ℝ 2 (gaussianWeightedMeasure a) :=
      (memLp_poly_gaussianWeightedMeasure ha 1).toLp _
    let b₁ : Lp ℝ 2 (gaussianWeightedMeasure a) :=
      (memLp_poly_gaussianWeightedMeasure ha X).toLp _
    let b₂ : Lp ℝ 2 (gaussianWeightedMeasure a) :=
      (memLp_poly_gaussianWeightedMeasure ha (X ^ 2)).toLp _
    let K : Submodule ℝ (Lp ℝ 2 (gaussianWeightedMeasure a)) := Submodule.span ℝ {b₀, b₁, b₂}
    have hfin : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
    have hcomp : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
    have hp3 : MemLp (contProjP3 (gaussianWeight a) h) 2 (gaussianWeightedMeasure a) := by
      rcases exists_poly_of_mem_span3 (contProjP3_mem_span (gaussianWeight a) h) with
        ⟨d₁, d₂, d₃, heq⟩
      rw [heq]; exact memLp_poly_gaussianWeightedMeasure ha _
    hp3.toLp (contProjP3 (gaussianWeight a) h) = K.starProjection (hh.toLp h) := by
  intro b₀ b₁ b₂ K hfin hcomp hp3
  have hb₀ : (b₀ : ℝ → ℝ) =ᵐ[gaussianWeightedMeasure a] fun _ ↦ 1 := by
    dsimp [b₀]; simpa only [eval_one] using (memLp_poly_gaussianWeightedMeasure ha 1).coeFn_toLp
  have hb₁ : (b₁ : ℝ → ℝ) =ᵐ[gaussianWeightedMeasure a] id := by
    dsimp [b₁]
    have h1 := (memLp_poly_gaussianWeightedMeasure ha X).coeFn_toLp
    filter_upwards [h1] with v hv
    simpa only [eval_X, id_eq] using hv
  have hb₂ : (b₂ : ℝ → ℝ) =ᵐ[gaussianWeightedMeasure a] fun v ↦ v ^ 2 := by
    dsimp [b₂]
    have h2 := (memLp_poly_gaussianWeightedMeasure ha (X ^ 2)).coeFn_toLp
    filter_upwards [h2] with v hv
    simpa only [eval_pow, eval_X] using hv
  have hmem : hp3.toLp (contProjP3 (gaussianWeight a) h) ∈ K := by
    rcases exists_poly_of_mem_span3 (contProjP3_mem_span (gaussianWeight a) h) with
      ⟨c₁, c₂, c₃, heq⟩
    have hlp : hp3.toLp (contProjP3 (gaussianWeight a) h) = c₁ • b₀ + c₂ • b₁ + c₃ • b₂ := by
      apply Lp.ext
      filter_upwards [hp3.coeFn_toLp, Lp.coeFn_add (c₁ • b₀ + c₂ • b₁) (c₃ • b₂),
        Lp.coeFn_add (c₁ • b₀) (c₂ • b₁), Lp.coeFn_smul c₁ b₀, Lp.coeFn_smul c₂ b₁,
        Lp.coeFn_smul c₃ b₂, hb₀, hb₁, hb₂] with v h0 h1 h2 h3 h4 h5 h6 h7 h8
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, heq]; simp
    rw [hlp]; exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_).symm
  have hinner_eq : ∀ {q : ℝ[X]} {u : ℝ → ℝ} (hu : MemLp u 2 (gaussianWeightedMeasure a)),
      ⟪hu.toLp u, (memLp_poly_gaussianWeightedMeasure ha q).toLp _⟫ =
        contWeightedInner (gaussianWeight a) u q.eval := fun {q u} hu ↦ by
    rw [L2.inner_def]
    have hcongr : ∫ v, ⟪(hu.toLp u) v, ((memLp_poly_gaussianWeightedMeasure ha q).toLp _) v⟫
          ∂gaussianWeightedMeasure a =
        ∫ v, u v * q.eval v ∂gaussianWeightedMeasure a := by
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, (memLp_poly_gaussianWeightedMeasure ha q).coeFn_toLp]
        with v h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    rw [hcongr, gaussianWeightedMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianWeight a).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), contWeightedInner_def]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianWeight_pos a v).le]; ring
  rw [inner_sub_left, sub_eq_zero]
  rw [Submodule.mem_span_insert] at hw; rcases hw with ⟨c₁, z, hz, rfl⟩
  rw [Submodule.mem_span_pair] at hz; rcases hz with ⟨c₂, c₃, rfl⟩
  simp only [inner_add_right, inner_smul_right]
  have h1 := contProjP3_variational ha hh
    (Submodule.subset_span (by simp : (fun _ : ℝ ↦ (1 : ℝ)) ∈ _))
  have h2 := contProjP3_variational ha hh (Submodule.subset_span (by simp : (id : ℝ → ℝ) ∈ _))
  change contWeightedInner (gaussianWeight a) (contProjP3 (gaussianWeight a) h) (fun x ↦ x) =
    contWeightedInner (gaussianWeight a) h (fun x ↦ x) at h2
  have h3 := contProjP3_variational ha hh
    (Submodule.subset_span (by simp : (fun v : ℝ ↦ v ^ 2) ∈ _))
  have hb₀_1 := hinner_eq (q := 1) hh; change ⟪hh.toLp h, b₀⟫ = _ at hb₀_1
  have hb₁_1 := hinner_eq (q := X) hh; change ⟪hh.toLp h, b₁⟫ = _ at hb₁_1
  have hb₂_1 := hinner_eq (q := X ^ 2) hh; change ⟪hh.toLp h, b₂⟫ = _ at hb₂_1
  have hb₀_2 := hinner_eq (q := 1) hp3; change ⟪hp3.toLp _, b₀⟫ = _ at hb₀_2
  have hb₁_2 := hinner_eq (q := X) hp3; change ⟪hp3.toLp _, b₁⟫ = _ at hb₁_2
  have hb₂_2 := hinner_eq (q := X ^ 2) hp3; change ⟪hp3.toLp _, b₂⟫ = _ at hb₂_2
  simp only [eval_one, eval_X, eval_pow] at hb₀_1 hb₁_1 hb₂_1 hb₀_2 hb₁_2 hb₂_2
  rw [hb₀_1, hb₁_1, hb₂_1, hb₀_2, hb₁_2, hb₂_2, h1, h2, h3]

/-- Conservative part $f_1(x, v) = w_a(v) P_3(\tilde{f})(x, v)$ (`\label{eq: f_decom}`). -/
noncomputable def contConservPart (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  gaussianWeight a v *
    contProjP3 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x)) v

theorem contConservPart_def (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    contConservPart a f x v = gaussianWeight a v *
      contProjP3 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x)) v := rfl

@[simp, grind =] theorem contConservPart_zero (a : ℝ) (x v : ℝ) :
    contConservPart a (fun _ _ ↦ 0) x v = 0 := by
  have h0 : contWeightedRescale (gaussianWeight a) (fun _ ↦ 0) = 0 := by
    ext u; simp [contWeightedRescale_def]
  rw [contConservPart_def, h0, contProjP3_zero, mul_zero]

/-- Nonconservative remainder $f_2(x, v) = f(x, v) - f_1(x, v)$ (`\label{eq: f_decom}`). -/
noncomputable def contNonconservPart (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  f x v - contConservPart a f x v

theorem contNonconservPart_def (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    contNonconservPart a f x v = f x v - contConservPart a f x v := rfl

@[simp, grind =] theorem contNonconservPart_zero (a : ℝ) (x v : ℝ) :
    contNonconservPart a (fun _ _ ↦ 0) x v = 0 := by simp [contNonconservPart_def]

/-- Exact decomposition $f = f_1 + f_2$ (`\label{prop: f_decomp}`). -/
theorem contConservPart_add_contNonconservPart (a : ℝ) (f : ℝ → ℝ → ℝ) (x v : ℝ) :
    contConservPart a f x v + contNonconservPart a f x v = f x v := by
  rw [contNonconservPart_def]; ring

/-- Explicit coefficients (`\label{eq:f1_cont}`) for `contConservPart` under the repaired
hypothesis $\tilde{f}(x, \cdot) = f(x, \cdot) / w_a \in L^2_{w_a}(\mathbb{R})$. -/
theorem contConservPart_eq_explicit {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale (gaussianWeight a) (f x)) 2 (gaussianWeightedMeasure a))
    (v : ℝ) :
    contConservPart a f x v = gaussianWeight a v *
      (contMassDensity1D f x / contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1) +
        (contCurrentDensity1D f x / contWeightedNormSq (gaussianWeight a) id) * v +
        ((2 * contKineticEnergy1D f x - contMassDensity1D f x * (1 / (2 * a))) /
          contWeightedNormSq (gaussianWeight a) (fun u ↦ u ^ 2 - 1 / (2 * a))) *
            (v ^ 2 - 1 / (2 * a))) := by
  obtain ⟨hf_int, _, hv2f_int⟩ := integrable_moments_of_memLp_rescale ha hf
  have hrat : contOrthRatio (gaussianWeight a) = 1 / (2 * a) := contOrthRatio_gaussianWeight ha
  have hc1 : contWeightedInner (gaussianWeight a)
      (contWeightedRescale (gaussianWeight a) (f x)) (fun _ ↦ 1) = contMassDensity1D f x := by
    rw [contWeightedInner_def, contMassDensity1D_def]; congr 1; ext u
    rw [contWeightedRescale_def, mul_one, div_mul_cancel₀ _ (gaussianWeight_ne_zero a u)]
  have hc2 : contWeightedInner (gaussianWeight a)
      (contWeightedRescale (gaussianWeight a) (f x)) id = contCurrentDensity1D f x := by
    rw [contWeightedInner_def, contCurrentDensity1D_def]; congr 1; ext u
    rw [contWeightedRescale_def, id_eq, mul_right_comm,
      div_mul_cancel₀ _ (gaussianWeight_ne_zero a u), mul_comm]
  have hc3 : contWeightedInner (gaussianWeight a)
      (contWeightedRescale (gaussianWeight a) (f x)) (fun u ↦ u ^ 2 - 1 / (2 * a)) =
      2 * contKineticEnergy1D f x - contMassDensity1D f x * (1 / (2 * a)) := by
    rw [contWeightedInner_def, contKineticEnergy1D_def, contMassDensity1D_def]
    have heq : (fun u ↦ contWeightedRescale (gaussianWeight a) (f x) u *
          (u ^ 2 - 1 / (2 * a)) * gaussianWeight a u) =
        fun u ↦ u ^ 2 * f x u - (1 / (2 * a)) * f x u := by
      ext u; rw [contWeightedRescale_def, mul_right_comm,
        div_mul_cancel₀ _ (gaussianWeight_ne_zero a u)]; ring
    rw [heq, integral_sub hv2f_int (hf_int.const_mul _), integral_const_mul]; ring
  rw [contConservPart_def, contProjP3_def, contProjP2_def, contProjP1_def, hrat, hc1, hc2, hc3]

/-- **Conservative projection moment preservation (`\label{prop: f_decomp}`)**:
$f_1$ preserves $\rho(x)$, $J(x)$, and $\kappa(x)$. -/
theorem contConservPart_moments {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale (gaussianWeight a) (f x)) 2 (gaussianWeightedMeasure a)) :
    contMassDensity1D (contConservPart a f) x = contMassDensity1D f x ∧
      contCurrentDensity1D (contConservPart a f) x = contCurrentDensity1D f x ∧
      contKineticEnergy1D (contConservPart a f) x = contKineticEnergy1D f x := by
  have h1 := contProjP3_variational_rescaled ha hf
    (Submodule.subset_span (by simp : (fun _ : ℝ ↦ (1 : ℝ)) ∈ _))
  have h2 := contProjP3_variational_rescaled ha hf
    (Submodule.subset_span (by simp : (id : ℝ → ℝ) ∈ _))
  have h3 := contProjP3_variational_rescaled ha hf
    (Submodule.subset_span (by simp : (fun v : ℝ ↦ v ^ 2) ∈ _))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [contMassDensity1D_def, contConservPart_def, mul_one] using h1
  · rw [contCurrentDensity1D_def, contCurrentDensity1D_def]
    simp only [id_eq] at h2
    exact (by simpa only [contConservPart_def, mul_comm (_ * _), mul_comm (f x _)] using h2)
  · rw [contKineticEnergy1D_def, contKineticEnergy1D_def]; congr 1
    exact (by simpa only [contConservPart_def, mul_comm (_ * _), mul_comm (f x _)] using h3)

/-- **Nonconservative remainder moment vanishing (`\label{prop: f_decomp}`)**:
$f_2 = f - f_1$ has zero mass, momentum, and kinetic energy densities. -/
theorem contNonconservPart_moments_eq_zero {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale (gaussianWeight a) (f x)) 2 (gaussianWeightedMeasure a)) :
    contMassDensity1D (contNonconservPart a f) x = 0 ∧
      contCurrentDensity1D (contNonconservPart a f) x = 0 ∧
      contKineticEnergy1D (contNonconservPart a f) x = 0 := by
  obtain ⟨hf_int, hvf_int, hv2f_int⟩ := integrable_moments_of_memLp_rescale ha hf
  rcases exists_poly_of_mem_span3 (contProjP3_mem_span (gaussianWeight a)
    (contWeightedRescale (gaussianWeight a) (f x))) with ⟨d₁, d₂, d₃, heq⟩
  let qp : ℝ[X] := C d₁ + C d₂ * X + C d₃ * X ^ 2
  have hf1_eq : contConservPart a f x = fun v ↦ qp.eval v * gaussianWeight a v := by
    ext v; simp only [contConservPart_def, heq, qp]; ring
  have hf1_int : ∀ q : ℝ[X], Integrable (fun v ↦ q.eval v * contConservPart a f x v) := fun q ↦ by
    rw [hf1_eq]
    exact (integrable_poly_mul_gaussianWeight ha (q * qp)).congr
      (ae_of_all _ fun v ↦ by simp [mul_assoc])
  have hm := contConservPart_moments ha hf
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Integrable (contConservPart a f x) :=
      (hf1_int 1).congr (ae_of_all _ fun v ↦ by simp)
    have hsub := contMassDensity1D_sub hf_int h1
    rw [← hm.1, sub_self] at hsub; exact hsub
  · have h1 : Integrable (fun v ↦ v * contConservPart a f x v) :=
      (hf1_int X).congr (ae_of_all _ fun v ↦ by simp)
    have hsub := contCurrentDensity1D_sub hvf_int h1
    rw [← hm.2.1, sub_self] at hsub; exact hsub
  · have h2 : Integrable (fun v ↦ v ^ 2 * contConservPart a f x v) :=
      (hf1_int (X ^ 2)).congr (ae_of_all _ fun v ↦ by simp)
    have hsub := contKineticEnergy1D_sub hv2f_int h2
    rw [← hm.2.2, sub_self] at hsub; exact hsub

/-- **Conservative continuous decomposition (`\label{prop: f_decomp}`, `\label{eq: f_decom}`,
`\label{eq:f1_cont}`)**: for $w(v) = \exp(-v^2 / 2)$ (`stdGaussianWeight`) and
$\tilde{f}(x, \cdot) = f(x, \cdot) / w \in L^2_w(\mathbb{R})$, $f$ decomposes as $f_1 + f_2$
with explicit representation $f_1(x, v) = w(v)(c_1 + c_2 v + c_3(v^2 - c))$, $f_1$ preserving
$(\rho, J, \kappa)$, and $f_2$ having zero $(\rho, J, \kappa)$. -/
theorem prop_f_decomp {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale stdGaussianWeight (f x)) 2
      (gaussianWeightedMeasure (1 / 2))) :
    let w : ℝ → ℝ := stdGaussianWeight
    let f₁ := contConservPart (1 / 2) f
    let f₂ := contNonconservPart (1 / 2) f
    let c := contOrthRatio w
    let c₁ := contMassDensity1D f x / contWeightedNormSq w (fun _ ↦ 1)
    let c₂ := contCurrentDensity1D f x / contWeightedNormSq w id
    let c₃ := (2 * contKineticEnergy1D f x - contMassDensity1D f x * c) /
      contWeightedNormSq w (fun u ↦ u ^ 2 - c)
    c = 1 ∧
      (∀ v, f x v = f₁ x v + f₂ x v) ∧
      (∀ v, f₁ x v = w v * (c₁ + c₂ * v + c₃ * (v ^ 2 - c))) ∧
      contMassDensity1D f₁ x = contMassDensity1D f x ∧
      contCurrentDensity1D f₁ x = contCurrentDensity1D f x ∧
      contKineticEnergy1D f₁ x = contKineticEnergy1D f x ∧
      contMassDensity1D f₂ x = 0 ∧
      contCurrentDensity1D f₂ x = 0 ∧
      contKineticEnergy1D f₂ x = 0 := by
  intro w f₁ f₂ c c₁ c₂ c₃
  have hf' : MemLp (contWeightedRescale (gaussianWeight (1 / 2)) (f x)) 2
      (gaussianWeightedMeasure (1 / 2)) := by
    simpa only [w, stdGaussianWeight_def] using hf
  have hc : c = 1 := contOrthRatio_std
  have hnorm_half : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  obtain ⟨h1m, h1j, h1k⟩ := contConservPart_moments (a := 1 / 2) (by norm_num) hf'
  obtain ⟨h2m, h2j, h2k⟩ := contNonconservPart_moments_eq_zero (a := 1 / 2) (by norm_num) hf'
  refine ⟨hc, fun v ↦ (contConservPart_add_contNonconservPart (1 / 2) f x v).symm, fun v ↦ ?_,
    h1m, h1j, h1k, h2m, h2j, h2k⟩
  have hexp := contConservPart_eq_explicit (a := 1 / 2) (by norm_num) hf' v
  rw [hnorm_half] at hexp
  simpa only [f₁, w, c₁, c₂, c₃, hc, stdGaussianWeight_def, mul_one] using hexp

/-- Lower-order moment conservation (`\label{rem:35}`): $P_1$ preserves $\rho$ and $P_2$
preserves $\rho$ and $J$. -/
theorem contProjP1_P2_moments {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} {x : ℝ}
    (hf : MemLp (contWeightedRescale (gaussianWeight a) (f x)) 2 (gaussianWeightedMeasure a)) :
    contMassDensity1D (fun y v ↦ gaussianWeight a v *
      contProjP1 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f y)) v) x =
      contMassDensity1D f x ∧
    contMassDensity1D (fun y v ↦ gaussianWeight a v *
      contProjP2 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f y)) v) x =
      contMassDensity1D f x ∧
    contCurrentDensity1D (fun y v ↦ gaussianWeight a v *
      contProjP2 (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f y)) v) x =
      contCurrentDensity1D f x := by
  have hres : ∀ {p g : ℝ → ℝ},
      contWeightedInner (gaussianWeight a) p g =
        contWeightedInner (gaussianWeight a) (contWeightedRescale (gaussianWeight a) (f x)) g →
      ∫ v, g v * (gaussianWeight a v * p v) = ∫ v, g v * f x v := fun {p g} h ↦ by
    rw [contWeightedInner_def, contWeightedInner_def] at h
    have h1 : (fun v ↦ g v * (gaussianWeight a v * p v)) =
        fun v ↦ p v * g v * gaussianWeight a v := by ext v; ring
    have h2 : (fun v ↦ g v * f x v) = fun v ↦
        contWeightedRescale (gaussianWeight a) (f x) v * g v * gaussianWeight a v := by
      ext v; rw [contWeightedRescale_def]
      have hw := gaussianWeight_ne_zero a v; field_simp
    rw [h1, h2, h]
  have hp1 := contProjP1_variational ha (h := contWeightedRescale (gaussianWeight a) (f x))
    (Submodule.subset_span (Set.mem_singleton (fun _ : ℝ ↦ (1 : ℝ))))
  have hp2_1 := contProjP2_variational ha hf
    (Submodule.subset_span (by simp : (fun _ : ℝ ↦ (1 : ℝ)) ∈ _))
  have hp2_2 := contProjP2_variational ha hf
    (Submodule.subset_span (by simp : (id : ℝ → ℝ) ∈ _))
  exact ⟨by simpa only [contMassDensity1D_def, one_mul] using hres hp1,
    by simpa only [contMassDensity1D_def, one_mul] using hres hp2_1,
    by simpa only [contCurrentDensity1D_def, id_eq] using hres hp2_2⟩

end ProjectorsAndDecomp

end Papers.arxiv_2201_10397
