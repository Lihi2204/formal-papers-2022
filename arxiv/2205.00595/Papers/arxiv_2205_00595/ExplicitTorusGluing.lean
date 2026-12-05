module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ExplicitFoliation

/-!
# Injectivity of the Half-Ball Foliation and Covering Lemmas

Formalization of Section 7 (`CP2paper.tex` lines 723–738) of Richard Evan Schwartz,
*Trisecting the 9-vertex complex projective plane* (`arXiv:2205.00595v1`): injectivity of the
polar foliation map `y14FoliationMap : [0, 1] × D² → B₁₄`, the homeomorphism
`[0, 1] × D² ≃ₜ Y₁₄`, and the half-ball covering lemmas for `B₁₄₇` and the cones over
`D_L^+` and `D_U^+`.
-/

public section

namespace Papers.arxiv_2205_00595.ExplicitFoliation

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine
open Papers.arxiv_2205_00595.FlatTorusIsometry

noncomputable section

attribute [local irreducible] bigonLoopY14

/-! ### 1. Injectivity of the Foliation Map and Half-Ball Covering Lemmas -/

lemma primeScale_greyConvex (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    primeScale ⟨greyConvex r u, greyConvex_mem_B14PrimeSet r u⟩ = 0 := by
  set x : B14PrimeSet := ⟨greyConvex r u, greyConvex_mem_B14PrimeSet r u⟩
  have hsub := greyConvex_support_subset r u
  have hz {v : CP2SubdivVertex} (hv : v ∉ greyTriangle259) : x.1.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun hvs ↦ hv (hsub hvs)
  have h7 := hz (v := .orig 7) (by decide); have h2 := hz (v := .orig 2) (by decide)
  have h5 := hz (v := .orig 5) (by decide)
  have hnn8 : 0 ≤ x.1.1 (.orig 8) :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x.1 (.orig 8)
  have htot : (invJoinB14Prime x).1.2.2 + (x.1.1 (.orig 7) + x.1.1 (.orig 8)) = 1 := by
    have hxsum : ∑ v ∈ x.1.1.support, x.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x.1
    rw [finsupp_sum_eq_of_subset (hsub.trans (by decide : greyTriangle259 ⊆
      {.orig 4, .orig 1, .orig 2, .orig 5, .orig 7, .orig 8}))] at hxsum
    repeat (rw [Finset.sum_insert (by decide)] at hxsum)
    rw [Finset.sum_singleton] at hxsum
    rw [invJoinB14Prime_val]; linarith
  have hp := abs_le.1 (invJoinB14Prime x).2.2.2.1
  have he0 : 1 - (invJoinB14Prime x).1.2.2 - |(invJoinB14Prime x).1.2.1| = 0 := by
    rw [invJoinB14Prime_val] at htot ⊢; rw [abs_of_nonneg (by linarith)]; linarith
  rw [primeScale_def, he0, min_eq_right (by have := abs_le.2 hp; linarith)]

lemma primeScale_y14UpperPolar (τ r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    primeScale ⟨(y14UpperPolar τ r u).1, by
      rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩ =
      (1 - ((1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1)) / 2 := by
  have hτ0 : (1 / 2 : ℝ) ≤ max (1 / 2) τ.1 := le_max_left _ _
  have hτ1 : max (1 / 2) τ.1 ≤ 1 := max_le (by norm_num) τ.2.2
  have hsub : (⟨(y14UpperPolar τ r u).1, by
      rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩ : B14PrimeSet) =
      coneB14Prime ⟨(1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1,
        by nlinarith [r.2.1, r.2.2], by nlinarith [r.2.1, r.2.2]⟩
        (diskDUPlus (safeDivUnit (max (1 / 2) τ.1 * r.1)
          ((1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1)
          (mul_nonneg (by linarith) r.2.1) (by nlinarith [r.2.1, r.2.2]), u)) := by
    ext v; exact congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ z.1 v)
      (y14UpperPolar_val τ r u)
  rw [hsub, primeScale_coneB14Prime]
  have hd : primeScale (diskDUPlus (safeDivUnit (max (1 / 2) τ.1 * r.1)
      ((1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1)
      (mul_nonneg (by linarith) r.2.1) (by nlinarith [r.2.1, r.2.2]), u)) = 0 := by
    let pDU := (safeDivUnit (max (1 / 2) τ.1 * r.1)
      ((1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1)
      (mul_nonneg (by linarith) r.2.1) (by nlinarith [r.2.1, r.2.2]), u)
    change primeScale (diskDUPlus pDU) = 0
    by_cases hr : pDU.1.1 ≤ 1 / 2
    · have hdeq : diskDUPlus pDU = ⟨greyConvex (diskHalfT1 pDU) pDU.2,
          greyConvex_mem_B14PrimeSet _ _⟩ := by
        apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_left hr]
      rw [hdeq]; exact primeScale_greyConvex _ u
    · have hdeq : diskDUPlus pDU = ⟨(bigonLoopY14 (diskHalfT2 false pDU) pDU.2).1,
          bigonLoopY14_mem_B14PrimeSet (by
            push Not at hr; rw [diskHalfT2_val]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact le_max_of_le_right (le_of_lt hr)) _⟩ := by
        apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_right hr]
      rw [hdeq]; exact primeScale_eq_zero_of_mem_B147Set _ (bigonLoopY14 _ u).2
  rw [hd]; ring

private lemma bigonLoopY14_half_min_zero (u : Circle) :
    min ((bigonLoopY14 halfUnitIcc u).1.1 (.orig 1))
      (min ((bigonLoopY14 halfUnitIcc u).1.1 (.orig 4))
        ((bigonLoopY14 halfUnitIcc u).1.1 (.orig 8))) = 0 := by
  set y : AbstractSimplicialComplex.Realization cp2NineSubdiv := (bigonLoopY14 halfUnitIcc u).1
  have hnn (v : CP2SubdivVertex) : 0 ≤ y.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y v
  obtain ⟨r, hr0, hr1, hu, hloop⟩ := hexLineLoop_equivIco (-1 / 7)
    (bigonS halfUnitIcc u • basePrimeHex) u
  have hy_eq : y = torus7RealizationHomeomorphB147
      (hexPlaneToTorus7 (bigonS halfUnitIcc u • basePrimeHex + (-r) • diagDirHex)) := by
    dsimp only [y]; rw [bigonLoopY14_def, hloop]
  set s := bigonS halfUnitIcc u
  have hs_eq : s = sHalfReal r := by
    dsimp only [s]
    have hhalf : halfUnitIcc = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext halfUnitIcc_val
    rw [hhalf, bigonS_half, sHalfCircle_eq_sHalfReal_of_Ico hr0 (by linarith) hu]
  set x : hexPlane := s • basePrimeHex + (-r) • diagDirHex
  have hu1 : u1Hex x = s - 3 * r := by
    change (4 * (s * (-1 / 2) + (-r) * 1) + 5 * (s * 1 + (-r) * 1)) / 3 = s - 3 * r; ring
  have hu2 : u2Hex x = -s / 2 - 2 * r := by
    change (5 * (s * (-1 / 2) + (-r) * 1) + (s * 1 + (-r) * 1)) / 3 = -s / 2 - 2 * r; ring
  have hz {m₁ m₂ : ℤ} {v : CP2SubdivVertex}
      (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
      (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
      (hb : u2Hex x - m₂ ≤ u1Hex x - m₁)
      (hv : v ∉ (torus7Facet (intToFin7 (m₁ + 2 * m₂), false)).image b147VertexEmbed := by
        decide) :
      y.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun hvs ↦ hv (by
      rw [hy_eq] at hvs
      exact torus7_support_map_subset _
        (hexPlaneToTorus7_support_of_bounds h1a h1b h2a h2b (by simpa using hb)) hvs)
  by_cases hr_27 : r ≤ 2 / 7
  · have hsr : s = (2 + 2 * r) / 3 := by
      rw [hs_eq, sHalfReal_def, ite_eq_left hr_27]
    by_cases hr_eq : r = -1 / 7
    · have h8 := hz (m₁ := 1) (m₂ := 0) (v := .orig 8)
        (by rw [hu1, hsr, hr_eq]; norm_num) (by rw [hu1, hsr, hr_eq]; norm_num)
        (by rw [hu2, hsr, hr_eq]; norm_num) (by rw [hu2, hsr, hr_eq]; norm_num)
        (by rw [hu1, hu2, hsr, hr_eq]; norm_num)
      rw [h8, min_eq_right (hnn _), min_eq_right (hnn _)]
    · have hr_gt : -1 / 7 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
      have h4 := hz (m₁ := 0) (m₂ := -1) (v := .orig 4)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)
      rw [h4, min_eq_left (hnn _), min_eq_right (hnn _)]
  · by_cases hr_37 : r ≤ 3 / 7
    · have hsr : s = 2 - 4 * r := by
        rw [hs_eq, sHalfReal_def, ite_eq_right (by linarith), ite_eq_left hr_37]
      have h1 := hz (m₁ := -1) (m₂ := -1) (v := .orig 1)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)
      rw [h1, min_eq_left (le_min (hnn _) (hnn _))]
    · have hsr : s = (2 / 3) * r := by
        rw [hs_eq, sHalfReal_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]
      have h8 := hz (m₁ := -2) (m₂ := -2) (v := .orig 8)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)
      rw [h8, min_eq_right (hnn _), min_eq_right (hnn _)]

private lemma greyConvex_min (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    min ((greyConvex r u).1 (.orig 1))
      (min ((greyConvex r u).1 (.orig 4)) ((greyConvex r u).1 (.orig 8))) = (1 - r.1) / 3 := by
  have hb (v : CP2SubdivVertex) (hv : v ∈ greyTriangle259) : bary259.1 v = 1 / 3 := by
    rw [greyTriangle259_def] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> rw [bary259_val] <;> simp
  simp only [greyConvex_apply, hb (.orig 1) (by decide), hb (.orig 4) (by decide),
    hb (.orig 8) (by decide)]
  rw [min_add_add_left, min_add_add_left, ← mul_min_of_nonneg _ _ r.2.1,
    ← mul_min_of_nonneg _ _ r.2.1, bigonLoopY14_half_min_zero]; ring

private lemma greyConvex_injective {r₁ r₂ : Set.Icc (0 : ℝ) 1} {u₁ u₂ : Circle}
    (h : greyConvex r₁ u₁ = greyConvex r₂ u₂) : r₁ = r₂ ∧ (r₁.1 ≠ 0 → u₁ = u₂) := by
  have hr : r₁ = r₂ := Subtype.ext <| by
    have hm1 := greyConvex_min r₁ u₁; have hm2 := greyConvex_min r₂ u₂; rw [h] at hm1; linarith
  refine ⟨hr, fun hr0 ↦ ?_⟩; subst hr
  have hy : (bigonLoopY14 halfUnitIcc u₁ :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      bigonLoopY14 halfUnitIcc u₂ := by
    apply Subtype.ext; ext v
    have hv := congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ z.1 v) h
    rw [greyConvex_apply, greyConvex_apply] at hv
    exact mul_left_cancel₀ hr0 (add_left_cancel hv)
  have hh := congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) (Subtype.ext hy)
  rw [h147_bigonLoopY14, h147_bigonLoopY14] at hh
  exact Subtype.ext (by simpa using congrArg (ratio 0 ((0 : Fin 3).succAbove 1)) hh)

private lemma polar_param_unique {σ₁ σ₂ r₁ r₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁ ∧ σ₁ ≤ 1 / 2) (hσ₂ : 0 ≤ σ₂ ∧ σ₂ ≤ 1 / 2)
    (hr₁ : 0 ≤ r₁ ∧ r₁ ≤ 1) (hr₂ : 0 ≤ r₂ ∧ r₂ ≤ 1)
    (hs : (1 - r₁) * (2 * σ₁) + r₁ = (1 - r₂) * (2 * σ₂) + r₂)
    (ha : (1 - σ₁) * r₁ = (1 - σ₂) * r₂) : σ₁ = σ₂ ∧ r₁ = r₂ := by
  have hlin : 2 * σ₁ - r₁ = 2 * σ₂ - r₂ := by linarith
  have hfac : (σ₂ - σ₁) * (2 - r₁ - 2 * σ₂) = 0 := by
    have : r₂ = r₁ + 2 * (σ₂ - σ₁) := by linarith
    rw [this] at ha; linarith
  rcases mul_eq_zero.1 hfac with hσ | hdeg
  · refine ⟨by linarith, by linarith⟩
  · have hr1_eq : r₁ = 1 := by linarith
    have hσ2_eq : σ₂ = 1 / 2 := by linarith
    have hσ1_eq : σ₁ = 1 / 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩

lemma b147Set_apply_mid14 (x : B147Set) : x.1.1 .mid14 = 0 :=
  Finsupp.notMem_support_iff.1 fun hm ↦ by
    have hx := x.2
    rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff] at hx
    obtain ⟨_, t, ht, hsubt⟩ := hx
    have hmt := hsubt hm
    rw [B147Triangles_def] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp at hmt

lemma diskHalfPlus_apply_mid14 (flip : Bool) (p : Set.Icc (0 : ℝ) 1 × Circle) :
    (diskHalfPlus flip p).1 .mid14 = 0 := by
  rw [diskHalfPlus_apply]
  split_ifs with hr
  · exact Finsupp.notMem_support_iff.1 fun hm ↦ by
      have h := greyConvex_support_subset _ p.2 hm; rw [greyTriangle259_def] at h; simp at h
  · exact b147Set_apply_mid14 (bigonLoopY14 _ p.2)

lemma y14LowerPolar_apply_mid14 {τ r : Set.Icc (0 : ℝ) 1}
    (hτ : τ.1 ≤ 1 / 2) (u : Circle) :
    (y14LowerPolar τ r u).1.1 .mid14 = 1 - ((1 - r.1) * (2 * τ.1) + r.1) := by
  rw [y14LowerPolar_val, coneMid14_val]
  simp only [min_eq_right hτ, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    vertexMid14_def, AbstractSimplicialComplex.vertex_val, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, diskDLPlus_apply, diskHalfPlus_apply_mid14, mul_zero, add_zero]

lemma b14PrimeSet_apply_mid14 (x : B14PrimeSet) : x.1.1 .mid14 = 0 :=
  Finsupp.notMem_support_iff.1 fun hm ↦ by
    obtain ⟨_, τf, hτf, hsub⟩ := x.2
    have hmt := hsub hm
    rw [B14PrimeFacets_def] at hτf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτf
    rcases hτf with rfl | rfl | rfl <;> simp at hmt

lemma y14UpperPolar_apply_mid14 (τ r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (y14UpperPolar τ r u).1.1 .mid14 = 0 :=
  b14PrimeSet_apply_mid14 ⟨(y14UpperPolar τ r u).1, by
    rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩

private lemma diskHalfPlus_min_orig (flip : Bool) (p : Set.Icc (0 : ℝ) 1 × Circle) :
    min ((diskHalfPlus flip p).1 (.orig 1))
      (min ((diskHalfPlus flip p).1 (.orig 4)) ((diskHalfPlus flip p).1 (.orig 8))) =
      max 0 (1 - 2 * p.1.1) / 3 := by
  rw [diskHalfPlus_apply]
  split_ifs with hr
  · rw [greyConvex_min, max_eq_right (by linarith), diskHalfT1_val,
      min_eq_right hr, max_eq_right (by linarith [p.1.2.1])]
  · push Not at hr; rw [max_eq_left (by linarith), zero_div]
    set y : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
      (bigonLoopY14 (diskHalfT2 flip p) p.2).1
    have hnn (v : CP2SubdivVertex) : 0 ≤ y.1 v :=
      AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y v
    have hy := (bigonLoopY14 (diskHalfT2 flip p) p.2).2
    rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff] at hy
    obtain ⟨_, t, ht, hsubt⟩ := hy
    have hz {v : CP2SubdivVertex} (hv : v ∉ t) : y.1 v = 0 :=
      Finsupp.notMem_support_iff.1 fun hvs ↦ hv (hsubt hvs)
    rw [B147Triangles_def] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals
      first
      | (have h1 := hz (v := .orig 1) (by decide)
         rw [h1, min_eq_left (le_min (hnn _) (hnn _))])
      | (have h4 := hz (v := .orig 4) (by decide)
         rw [h4, min_eq_left (hnn _), min_eq_right (hnn _)])
      | (have h8 := hz (v := .orig 8) (by decide)
         rw [h8, min_eq_right (hnn _), min_eq_right (hnn _)])

private lemma diskHalfPlus_injective (flip : Bool) {p₁ p₂ : Set.Icc (0 : ℝ) 1 × Circle}
    (h : diskHalfPlus flip p₁ = diskHalfPlus flip p₂) :
    p₁.1 = p₂.1 ∧ (p₁.1.1 ≠ 0 → p₁.2 = p₂.2) := by
  have h12 : 1 / 2 ≤ p₁.1.1 ↔ 1 / 2 ≤ p₂.1.1 := by
    have hm12 : min ((diskHalfPlus flip p₁).1 (.orig 1))
        (min ((diskHalfPlus flip p₁).1 (.orig 4)) ((diskHalfPlus flip p₁).1 (.orig 8))) =
        min ((diskHalfPlus flip p₂).1 (.orig 1))
        (min ((diskHalfPlus flip p₂).1 (.orig 4)) ((diskHalfPlus flip p₂).1 (.orig 8))) := by rw [h]
    rw [diskHalfPlus_min_orig, diskHalfPlus_min_orig] at hm12
    constructor <;> intro hle <;> by_contra hlt <;> push Not at hlt
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hm12; linarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)] at hm12; linarith
  by_cases hge1 : 1 / 2 ≤ p₁.1.1
  · have hge2 : 1 / 2 ≤ p₂.1.1 := h12.1 hge1
    have eq_bigon (p : Set.Icc (0 : ℝ) 1 × Circle) (hge : 1 / 2 ≤ p.1.1) :
        diskHalfPlus flip p = (bigonLoopY14 (diskHalfT2 flip p) p.2).1 := by
      rw [diskHalfPlus_apply]; split_ifs with hle
      · have hp : p.1.1 = 1 / 2 := le_antisymm hle hge
        have ht1 : diskHalfT1 p = ⟨1, zero_le_one, le_rfl⟩ := by
          apply Subtype.ext; rw [diskHalfT1_val, hp]; norm_num
        have ht2 : diskHalfT2 flip p = halfUnitIcc := by
          apply Subtype.ext; rw [diskHalfT2_val, halfUnitIcc_val, hp]; split_ifs <;> norm_num
        rw [ht1, ht2]; ext v; rw [greyConvex_apply]; norm_num
      · rfl
    have hg : (bigonLoopY14 (diskHalfT2 flip p₁) p₁.2).1 =
        (bigonLoopY14 (diskHalfT2 flip p₂) p₂.2).1 :=
      (eq_bigon p₁ hge1).symm.trans (h.trans (eq_bigon p₂ hge2))
    have hbg : bigonLoopY14 (diskHalfT2 flip p₁) p₁.2 =
        bigonLoopY14 (diskHalfT2 flip p₂) p₂.2 := Subtype.ext hg
    have hh := congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) hbg
    rw [h147_bigonLoopY14, h147_bigonLoopY14] at hh
    have hu : p₁.2 = p₂.2 :=
      Subtype.ext (by simpa using congrArg (ratio 0 ((0 : Fin 3).succAbove 1)) hh)
    have hs_eq : bigonS (diskHalfT2 flip p₁) p₁.2 = bigonS (diskHalfT2 flip p₂) p₂.2 := by
      have hr1 := congrArg (ratio 0 ((0 : Fin 3).succAbove 0)) hh
      have hr1' : Complex.exp ((Real.pi * bigonS (diskHalfT2 flip p₁) p₁.2) * Complex.I) =
          Complex.exp ((Real.pi * bigonS (diskHalfT2 flip p₂) p₂.2) * Complex.I) := by
        simpa using hr1
      have harg := congrArg Complex.arg hr1'
      have h1 : (Real.pi * bigonS (diskHalfT2 flip p₁) p₁.2) * Complex.I =
          ((Real.pi * bigonS (diskHalfT2 flip p₁) p₁.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (Real.pi * bigonS (diskHalfT2 flip p₂) p₂.2) * Complex.I =
          ((Real.pi * bigonS (diskHalfT2 flip p₂) p₂.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      obtain ⟨b1a, b1b⟩ := bigonS_bounds (diskHalfT2 flip p₁) p₁.2
      obtain ⟨b2a, b2b⟩ := bigonS_bounds (diskHalfT2 flip p₂) p₂.2
      have hpi1a : 0 ≤ Real.pi * bigonS (diskHalfT2 flip p₁) p₁.2 :=
        mul_nonneg (le_of_lt Real.pi_pos) b1a
      have hpi1b : Real.pi * bigonS (diskHalfT2 flip p₁) p₁.2 ≤ Real.pi :=
        mul_le_of_le_one_right (le_of_lt Real.pi_pos) b1b
      have hpi2a : 0 ≤ Real.pi * bigonS (diskHalfT2 flip p₂) p₂.2 :=
        mul_nonneg (le_of_lt Real.pi_pos) b2a
      have hpi2b : Real.pi * bigonS (diskHalfT2 flip p₂) p₂.2 ≤ Real.pi :=
        mul_le_of_le_one_right (le_of_lt Real.pi_pos) b2b
      have hp := Real.pi_pos
      rw [h1, h2, Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩,
        (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩] at harg
      exact mul_left_cancel₀ Real.pi_ne_zero harg
    rw [hu] at hs_eq
    have ht_eq := congrArg Subtype.val ((bigonS_strictMono p₂.2).injective hs_eq)
    rw [diskHalfT2_val, diskHalfT2_val, max_eq_right hge1, max_eq_right hge2] at ht_eq
    refine ⟨Subtype.ext ?_, fun _ ↦ hu⟩
    cases flip <;> simp at ht_eq ⊢ <;> linarith
  · have hlt1 : p₁.1.1 < 1 / 2 := lt_of_not_ge hge1
    have hlt2 : p₂.1.1 < 1 / 2 := lt_of_not_ge fun h2 ↦ hge1 (h12.2 h2)
    have hle1 : p₁.1.1 ≤ 1 / 2 := le_of_lt hlt1
    have hle2 : p₂.1.1 ≤ 1 / 2 := le_of_lt hlt2
    have hg := h
    rw [diskHalfPlus_apply, diskHalfPlus_apply, ite_eq_left hle1, ite_eq_left hle2] at hg
    obtain ⟨hr, hu⟩ := greyConvex_injective hg
    have hrval : 2 * p₁.1.1 = 2 * p₂.1.1 := by
      have hv := congrArg Subtype.val hr
      rw [diskHalfT1_val, diskHalfT1_val, min_eq_right hle1,
        max_eq_right (by linarith [p₁.1.2.1]), min_eq_right hle2,
        max_eq_right (by linarith [p₂.1.2.1])] at hv
      exact hv
    exact ⟨Subtype.ext (by linarith), fun hp0 ↦ hu (by
      rw [diskHalfT1_val, min_eq_right hle1, max_eq_right (by linarith [p₁.1.2.1])]
      exact mul_ne_zero two_ne_zero hp0)⟩

private lemma y14LowerPolar_injective {τ₁ τ₂ r₁ r₂ : Set.Icc (0 : ℝ) 1}
    (hτ₁ : τ₁.1 ≤ 1 / 2) (hτ₂ : τ₂.1 ≤ 1 / 2) {u₁ u₂ : Circle}
    (h : y14LowerPolar τ₁ r₁ u₁ = y14LowerPolar τ₂ r₂ u₂) :
    τ₁ = τ₂ ∧ r₁ = r₂ ∧ (r₁.1 ≠ 0 → u₁ = u₂) := by
  have hs : (1 - r₁.1) * (2 * τ₁.1) + r₁.1 = (1 - r₂.1) * (2 * τ₂.1) + r₂.1 := by
    have hm1 := @y14LowerPolar_apply_mid14 τ₁ r₁ hτ₁ u₁
    have hm2 := @y14LowerPolar_apply_mid14 τ₂ r₂ hτ₂ u₂
    rw [h] at hm1; linarith
  by_cases hs0 : (1 - r₁.1) * (2 * τ₁.1) + r₁.1 = 0
  · have hr1 : r₁.1 = 0 := by nlinarith [τ₁.2.1, r₁.2.1, r₁.2.2]
    have hτ1 : τ₁.1 = 0 := by nlinarith [τ₁.2.1]
    have hr2 : r₂.1 = 0 := by nlinarith [τ₂.2.1, r₂.2.1, r₂.2.2]
    have hτ2 : τ₂.1 = 0 := by nlinarith [τ₂.2.1]
    exact ⟨Subtype.ext (hτ1.trans hτ2.symm), Subtype.ext (hr1.trans hr2.symm),
      fun h0 ↦ absurd hr1 h0⟩
  · have hspos : 0 < (1 - r₁.1) * (2 * τ₁.1) + r₁.1 :=
      lt_of_le_of_ne (by nlinarith [τ₁.2.1, r₁.2.1, r₁.2.2]) (Ne.symm hs0)
    have hval := congrArg (fun x : B14Set ↦ x.1.1) h
    rw [y14LowerPolar_val, y14LowerPolar_val, coneMid14_val, coneMid14_val] at hval
    simp only [min_eq_right hτ₁, min_eq_right hτ₂, hs, diskDLPlus_apply] at hval
    have hd : diskHalfPlus true (safeDivUnit ((1 - τ₁.1) * r₁.1)
          ((1 - r₂.1) * (2 * τ₂.1) + r₂.1) _ _, u₁) =
        diskHalfPlus true (safeDivUnit ((1 - τ₂.1) * r₂.1)
          ((1 - r₂.1) * (2 * τ₂.1) + r₂.1) _ _, u₂) :=
      Subtype.ext (smul_right_injective _ (by linarith) (add_left_cancel hval))
    obtain ⟨hrDL, hu⟩ := diskHalfPlus_injective true hd
    have ha : (1 - τ₁.1) * r₁.1 = (1 - τ₂.1) * r₂.1 := by
      have hdiv := congrArg Subtype.val hrDL
      rw [safeDivUnit_val, safeDivUnit_val,
        ite_eq_right (by linarith), ite_eq_right (by linarith)] at hdiv
      exact (div_left_inj₀ (by linarith)).1 hdiv
    obtain ⟨hτeq, hreq⟩ := polar_param_unique ⟨τ₁.2.1, hτ₁⟩ ⟨τ₂.2.1, hτ₂⟩ r₁.2 r₂.2 hs ha
    refine ⟨Subtype.ext hτeq, Subtype.ext hreq, fun hr0 ↦ hu ?_⟩
    rw [safeDivUnit_val, ite_eq_right (by linarith)]
    exact div_ne_zero (mul_ne_zero (by linarith) hr0) (by linarith)

private lemma y14UpperPolar_injective {τ₁ τ₂ r₁ r₂ : Set.Icc (0 : ℝ) 1}
    (hτ₁ : 1 / 2 ≤ τ₁.1) (hτ₂ : 1 / 2 ≤ τ₂.1) {u₁ u₂ : Circle}
    (h : y14UpperPolar τ₁ r₁ u₁ = y14UpperPolar τ₂ r₂ u₂) :
    τ₁ = τ₂ ∧ r₁ = r₂ ∧ (r₁.1 ≠ 0 → u₁ = u₂) := by
  have hs : (1 - r₁.1) * (2 - 2 * τ₁.1) + r₁.1 = (1 - r₂.1) * (2 - 2 * τ₂.1) + r₂.1 := by
    have hp1 := primeScale_y14UpperPolar τ₁ r₁ u₁; have hp2 := primeScale_y14UpperPolar τ₂ r₂ u₂
    have hy_eq : (y14UpperPolar τ₁ r₁ u₁).1 = (y14UpperPolar τ₂ r₂ u₂).1 := congrArg Subtype.val h
    simp only [hy_eq, max_eq_right hτ₁, max_eq_right hτ₂] at hp1 hp2; linarith
  by_cases hs0 : (1 - r₁.1) * (2 - 2 * τ₁.1) + r₁.1 = 0
  · have hr1 : r₁.1 = 0 := by nlinarith [τ₁.2.2, r₁.2.1, r₁.2.2]
    have hτ1 : τ₁.1 = 1 := by nlinarith [τ₁.2.2]
    have hr2 : r₂.1 = 0 := by nlinarith [τ₂.2.2, r₂.2.1, r₂.2.2]
    have hτ2 : τ₂.1 = 1 := by nlinarith [τ₂.2.2]
    exact ⟨Subtype.ext (hτ1.trans hτ2.symm), Subtype.ext (hr1.trans hr2.symm),
      fun h0 ↦ absurd hr1 h0⟩
  · have hsne : (1 - r₂.1) * (2 - 2 * τ₂.1) + r₂.1 ≠ 0 := by rw [← hs]; exact hs0
    have hqeq : (invJoinB14Prime (coneB14Prime _ (diskDUPlus (safeDivUnit (max (1 / 2) τ₁.1 * r₁.1)
          ((1 - r₁.1) * (2 - 2 * max (1 / 2) τ₁.1) + r₁.1) _ _, u₁)))).1 =
        (invJoinB14Prime (coneB14Prime _ (diskDUPlus (safeDivUnit (max (1 / 2) τ₂.1 * r₂.1)
          ((1 - r₂.1) * (2 - 2 * max (1 / 2) τ₂.1) + r₂.1) _ _, u₂)))).1 :=
      congrArg (fun p ↦ (invJoinB14Prime p).1) (Subtype.ext
        ((y14UpperPolar_val τ₁ r₁ u₁).symm.trans
          ((congrArg Subtype.val h).trans (y14UpperPolar_val τ₂ r₂ u₂))))
    rw [invJoinB14Prime_coneB14Prime_val, invJoinB14Prime_coneB14Prime_val] at hqeq
    simp only [max_eq_right hτ₁, max_eq_right hτ₂, hs] at hqeq
    have hq_disk : invJoinB14Prime
        (diskDUPlus (safeDivUnit (τ₁.1 * r₁.1) ((1 - r₂.1) * (2 - 2 * τ₂.1) + r₂.1) _ _, u₁)) =
        invJoinB14Prime
        (diskDUPlus (safeDivUnit (τ₂.1 * r₂.1) ((1 - r₂.1) * (2 - 2 * τ₂.1) + r₂.1) _ _, u₂)) :=
      Subtype.ext (Prod.ext (mul_right_injective₀ hsne
          (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.1) hqeq))
        (Prod.ext (mul_right_injective₀ hsne (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hqeq))
          (mul_right_injective₀ hsne
            (add_left_cancel (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hqeq)))))
    have hd_sub := congrArg joinB14Prime hq_disk
    rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime] at hd_sub
    obtain ⟨hrDU, hu⟩ := diskHalfPlus_injective false (congrArg Subtype.val hd_sub)
    have ha : τ₁.1 * r₁.1 = τ₂.1 * r₂.1 := by
      have hdiv := congrArg Subtype.val hrDU
      rw [safeDivUnit_val, safeDivUnit_val, ite_eq_right hsne, ite_eq_right hsne] at hdiv
      exact (div_left_inj₀ hsne).1 hdiv
    have hτ1_1 : τ₁.1 ≤ 1 := τ₁.2.2; have hτ2_1 : τ₂.1 ≤ 1 := τ₂.2.2
    have hσ₁ : 0 ≤ 1 - τ₁.1 ∧ 1 - τ₁.1 ≤ 1 / 2 := ⟨by linarith, by linarith⟩
    have hσ₂ : 0 ≤ 1 - τ₂.1 ∧ 1 - τ₂.1 ≤ 1 / 2 := ⟨by linarith, by linarith⟩
    obtain ⟨hσeq, hreq⟩ := polar_param_unique hσ₁ hσ₂ r₁.2 r₂.2 (by linarith) (by linarith)
    refine ⟨Subtype.ext (by linarith), Subtype.ext hreq, fun hr0 ↦ hu ?_⟩
    rw [safeDivUnit_val, ite_eq_right hsne]
    exact div_ne_zero (mul_ne_zero (by linarith) hr0) hsne

private lemma y14Lower_eq_y14Upper_half {τ₁ r₁ τ₂ r₂ : Set.Icc (0 : ℝ) 1} {u₁ u₂ : Circle}
    (h1 : τ₁.1 ≤ 1 / 2) (h2 : ¬(τ₂.1 ≤ 1 / 2))
    (heq' : y14LowerPolar τ₁ r₁ u₁ = y14UpperPolar τ₂ r₂ u₂) : τ₁.1 = 1 / 2 := by
  have hm : 1 - ((1 - r₁.1) * (2 * τ₁.1) + r₁.1) = 0 := by
    have hm1 := @y14LowerPolar_apply_mid14 τ₁ r₁ h1 u₁
    rw [heq', y14UpperPolar_apply_mid14] at hm1; exact hm1.symm
  have h1r : (1 - r₁.1) * (1 - 2 * τ₁.1) = 0 := by linarith
  rcases mul_eq_zero.1 h1r with hr1 | hτ1
  · exfalso
    have hr1_eq : r₁.1 = 1 := by linarith
    have hs1 : (1 - r₁.1) * (2 * min (1 / 2) τ₁.1) + r₁.1 = 1 := by rw [hr1_eq]; ring
    have hrDL1 : safeDivUnit ((1 - min (1 / 2) τ₁.1) * r₁.1) 1
        (by have := min_le_left (1 / 2 : ℝ) τ₁.1; nlinarith [r₁.2.1])
        (by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ₁.2.1
            have := min_le_left (1 / 2 : ℝ) τ₁.1; nlinarith [r₁.2.1, r₁.2.2]) =
        ⟨1 - τ₁.1, by linarith [τ₁.2.2], by linarith [τ₁.2.1]⟩ := by
      apply Subtype.ext; dsimp only
      rw [safeDivUnit_val, ite_eq_right one_ne_zero, min_eq_right h1, hr1_eq]; ring
    have hy1 : (y14LowerPolar τ₁ r₁ u₁).1 = (bigonLoopY14 τ₁ u₁).1 := by
      apply Subtype.ext; ext v
      rw [y14LowerPolar_val, coneMid14_val]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hs1, sub_self (1 : ℝ), zero_mul, one_mul, zero_add]
      rw [hrDL1, diskDLPlus_apply, diskHalfPlus_apply]
      by_cases hτ1_half : τ₁.1 = 1 / 2
      · rw [ite_eq_left (by dsimp only; linarith), greyConvex_apply, diskHalfT1_val]
        have h1_half : 2 * max 0 (min (1 / 2) (1 - τ₁.1)) = 1 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith [τ₁.2.2]), hτ1_half]; norm_num
        dsimp only; rw [h1_half, sub_self, zero_mul, zero_add, one_mul]
        exact congrArg (fun t ↦ (bigonLoopY14 t u₁).1.1 v) (Subtype.ext hτ1_half).symm
      · rw [ite_eq_right (by dsimp only; linarith [lt_of_le_of_ne h1 hτ1_half])]
        exact congrArg (fun t ↦ (bigonLoopY14 t u₁).1.1 v) (Subtype.ext <| by
          rw [diskHalfT2_val, ite_eq_left rfl]
          have hm : max (1 / 2) (1 - τ₁.1) = 1 - τ₁.1 := max_eq_right (by linarith)
          linarith)
    have hp : primeScale ⟨(y14UpperPolar τ₂ r₂ u₂).1, by
        rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩ = 0 := by
      have hy_sub : (y14UpperPolar τ₂ r₂ u₂).1 = (y14LowerPolar τ₁ r₁ u₁).1 :=
        congrArg Subtype.val heq'.symm
      simp only [hy_sub, hy1]; exact primeScale_eq_zero_of_mem_B147Set _ (bigonLoopY14 _ u₁).2
    rw [primeScale_y14UpperPolar, max_eq_right (by push Not at h2; linarith)] at hp
    have h2r : (1 - r₂.1) * (2 * τ₂.1 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2r with hr2 | hτ2
    · have hr2_eq : r₂.1 = 1 := by linarith
      have hs2 : (1 - r₂.1) * (2 - 2 * max (1 / 2) τ₂.1) + r₂.1 = 1 := by rw [hr2_eq]; ring
      have hrDU2 : safeDivUnit (max (1 / 2) τ₂.1 * r₂.1)
          ((1 - r₂.1) * (2 - 2 * max (1 / 2) τ₂.1) + r₂.1)
          (by have := le_max_left (1 / 2 : ℝ) τ₂.1; nlinarith [r₂.2.1])
          (by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ₂.2.2
              have := le_max_left (1 / 2 : ℝ) τ₂.1; nlinarith [r₂.2.1, r₂.2.2]) = τ₂ := by
        apply Subtype.ext
        rw [safeDivUnit_val, ite_eq_right (by rw [hs2]; exact one_ne_zero), hs2, hr2_eq,
          max_eq_right (by push Not at h2; linarith)]; ring
      have hy2 : (y14UpperPolar τ₂ r₂ u₂).1 = (bigonLoopY14 τ₂ u₂).1 := by
        rw [y14UpperPolar_val]; dsimp only; rw [hrDU2]
        have hs2_sub : (⟨(1 - r₂.1) * (2 - 2 * max (1 / 2) τ₂.1) + r₂.1,
            by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ₂.2.2; nlinarith [r₂.2.1, r₂.2.2],
            by have := le_max_left (1 / 2 : ℝ) τ₂.1; nlinarith [r₂.2.1, r₂.2.2]⟩ :
            Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs2
        rw [hs2_sub, congrArg Subtype.val (coneB14Prime_one _)]
        apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply,
          ite_eq_right (by push Not at h2; linarith)]
        exact congrArg (fun t ↦ (bigonLoopY14 t u₂).1.1) (Subtype.ext <| by
          rw [diskHalfT2_val]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact max_eq_right (le_of_lt (by push Not at h2; exact h2)))
      have hbg : bigonLoopY14 τ₁ u₁ = bigonLoopY14 τ₂ u₂ :=
        Subtype.ext (hy1.symm.trans ((congrArg Subtype.val heq').trans hy2))
      have hh := congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) hbg
      rw [h147_bigonLoopY14, h147_bigonLoopY14] at hh
      have hu : u₁ = u₂ :=
        Subtype.ext (by simpa using congrArg (ratio 0 ((0 : Fin 3).succAbove 1)) hh)
      have hτeq : τ₁ = τ₂ := (bigonS_strictMono u₂).injective (by
        have hr1' := congrArg (ratio 0 ((0 : Fin 3).succAbove 0)) hh
        have hr1'' : Complex.exp ((Real.pi * bigonS τ₁ u₂) * Complex.I) =
            Complex.exp ((Real.pi * bigonS τ₂ u₂) * Complex.I) := by
          simpa [hu] using hr1'
        have harg := congrArg Complex.arg hr1''
        have e1 : (Real.pi * bigonS τ₁ u₂) * Complex.I =
            ((Real.pi * bigonS τ₁ u₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have e2 : (Real.pi * bigonS τ₂ u₂) * Complex.I =
            ((Real.pi * bigonS τ₂ u₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        obtain ⟨b1a, b1b⟩ := bigonS_bounds τ₁ u₂; obtain ⟨b2a, b2b⟩ := bigonS_bounds τ₂ u₂
        have hpi1a : 0 ≤ Real.pi * bigonS τ₁ u₂ := mul_nonneg (le_of_lt Real.pi_pos) b1a
        have hpi1b : Real.pi * bigonS τ₁ u₂ ≤ Real.pi :=
          mul_le_of_le_one_right (le_of_lt Real.pi_pos) b1b
        have hpi2a : 0 ≤ Real.pi * bigonS τ₂ u₂ := mul_nonneg (le_of_lt Real.pi_pos) b2a
        have hpi2b : Real.pi * bigonS τ₂ u₂ ≤ Real.pi :=
          mul_le_of_le_one_right (le_of_lt Real.pi_pos) b2b
        have hp := Real.pi_pos
        rw [e1, e2, Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩,
          (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩] at harg
        exact mul_left_cancel₀ Real.pi_ne_zero harg)
      exact absurd (hτeq ▸ h1) h2
    · exact absurd (show τ₂.1 ≤ 1 / 2 by linarith) h2
  · linarith

theorem y14FoliationMap_injective : Function.Injective y14FoliationMap := by
  rintro ⟨τ₁, w₁⟩ ⟨τ₂, w₂⟩ heq
  let r₁ : Set.Icc (0 : ℝ) 1 := ⟨‖w₁.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w₁.2⟩
  let r₂ : Set.Icc (0 : ℝ) 1 := ⟨‖w₂.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w₂.2⟩
  let u₁ : Circle := unitCircleOfComplex w₁.1
  let u₂ : Circle := unitCircleOfComplex w₂.1
  have finish {hτ : τ₁ = τ₂} {hr : r₁ = r₂} (hu : r₁.1 ≠ 0 → u₁ = u₂) :
      (τ₁, w₁) = (τ₂, w₂) := by
    have hnorm : ‖w₁.1‖ = ‖w₂.1‖ := congrArg Subtype.val hr
    refine Prod.ext hτ (Subtype.ext ?_)
    by_cases hw1 : w₁.1 = 0
    · exact hw1.trans (norm_eq_zero.1 (hnorm.symm.trans (by simp [hw1]))).symm
    · have hw2 : w₂.1 ≠ 0 := fun h ↦ hw1 (norm_eq_zero.1 (hnorm.trans (by simp [h])))
      have hu' : (unitCircleOfComplex w₁.1 : ℂ) = (unitCircleOfComplex w₂.1 : ℂ) :=
        congrArg Subtype.val (hu (norm_ne_zero_iff.2 hw1))
      rw [unitCircleOfComplex_of_ne_zero hw1, unitCircleOfComplex_of_ne_zero hw2] at hu'
      change w₁.1 / (‖w₁.1‖ : ℂ) = w₂.1 / (‖w₂.1‖ : ℂ) at hu'
      rw [hnorm] at hu'
      exact (div_left_inj₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw2))).1 hu'
  have heq' : (if τ₁.1 ≤ 1 / 2 then y14LowerPolar τ₁ r₁ u₁ else y14UpperPolar τ₁ r₁ u₁) =
      (if τ₂.1 ≤ 1 / 2 then y14LowerPolar τ₂ r₂ u₂ else y14UpperPolar τ₂ r₂ u₂) := by
    simpa only [y14FoliationMap_apply] using heq
  by_cases h1 : τ₁.1 ≤ 1 / 2 <;> by_cases h2 : τ₂.1 ≤ 1 / 2
  · rw [ite_eq_left h1, ite_eq_left h2] at heq'
    obtain ⟨hτ, hr, hu⟩ := y14LowerPolar_injective h1 h2 heq'
    exact finish (hτ := hτ) (hr := hr) hu
  · rw [ite_eq_left h1, ite_eq_right h2] at heq'
    have hτ1_half := y14Lower_eq_y14Upper_half h1 h2 heq'
    rw [y14LowerPolar_eq_y14UpperPolar_of_half hτ1_half u₁] at heq'
    obtain ⟨hτ, hr, hu⟩ :=
      y14UpperPolar_injective (by linarith) (by push Not at h2; linarith) heq'
    exact finish (hτ := hτ) (hr := hr) hu
  · rw [ite_eq_right h1, ite_eq_left h2] at heq'
    have hτ2_half := y14Lower_eq_y14Upper_half h2 h1 heq'.symm
    rw [y14LowerPolar_eq_y14UpperPolar_of_half hτ2_half u₂] at heq'
    obtain ⟨hτ, hr, hu⟩ :=
      y14UpperPolar_injective (by push Not at h1; linarith) (by linarith) heq'
    exact finish (hτ := hτ) (hr := hr) hu
  · rw [ite_eq_right h1, ite_eq_right h2] at heq'
    obtain ⟨hτ, hr, hu⟩ :=
      y14UpperPolar_injective (by push Not at h1; linarith) (by push Not at h2; linarith) heq'
    exact finish (hτ := hτ) (hr := hr) hu

/-- Explicit foliation homeomorphism `[0, 1] × D² ≃ₜ Y₁₄` (`CP2paper.tex` lines 729–738). -/
def y14FoliationHomeomorph :
    (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) ≃ₜ Y14 :=
  let e : (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) ≃ Y14 :=
    Equiv.ofInjective (Subtype.val ∘ y14FoliationMap)
      (Subtype.val_injective.comp y14FoliationMap_injective)
  (Continuous.subtype_mk (continuous_subtype_val.comp y14FoliationMap.continuous)
    (fun q ↦ mem_range_self q)).homeoOfEquivCompactToT2 (f := e)

/-- The half-ball $Y_{14}$ is homeomorphic to the $3$-ball $[0, 1] \times D^2$
(`CP2paper.tex` line 639). -/
def y14HomeomorphBall :
    (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) ≃ₜ Y14 :=
  y14FoliationHomeomorph

theorem y14FoliationHomeomorph_val
    (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
    (y14FoliationHomeomorph q : AbstractSimplicialComplex.Realization cp2NineSubdiv) =
      (y14FoliationMap q).1 := by
  unfold y14FoliationHomeomorph; rfl

lemma y14FoliationMap_zero (w : Metric.closedBall (0 : ℂ) 1) :
    (y14FoliationMap (⟨0, le_rfl, zero_le_one⟩, w)).1 = (diskMapD14DoublePrime w).1 := by
  by_cases hw : w.1 = 0
  · have hw0 : w = 0 := Subtype.ext hw
    subst hw0
    rw [y14FoliationMap_apply, diskMapD14DoublePrime_apply,
      ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
        mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
    rw [hsub, y14LowerPolar_zero (by norm_num), congrArg Subtype.val (coneMid14_zero _)]
    exact y14Core_zero
  · rw [y14FoliationMap_apply, diskMapD14DoublePrime_apply,
      ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only
    have hs : (1 - ‖w.1‖) * (2 * min (1 / 2 : ℝ) 0) + ‖w.1‖ = ‖w.1‖ := by norm_num
    have hne : (1 - ‖w.1‖) * (2 * min (1 / 2 : ℝ) 0) + ‖w.1‖ ≠ 0 := by
      rw [hs]; exact norm_ne_zero_iff.2 hw
    have hrDL0 : safeDivUnit ((1 - min (1 / 2 : ℝ) 0) * ‖w.1‖)
        ((1 - ‖w.1‖) * (2 * min (1 / 2 : ℝ) 0) + ‖w.1‖)
        (by have := min_le_left (1 / 2 : ℝ) 0; nlinarith [norm_nonneg w.1])
        (by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_rfl : (0 : ℝ) ≤ 0)
            have := min_le_left (1 / 2 : ℝ) 0; nlinarith [norm_nonneg w.1]) =
        ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext; dsimp only; rw [safeDivUnit_val, ite_eq_right hne, hs]; norm_num
      exact fun h ↦ hw (congrArg Subtype.val h)
    rw [y14LowerPolar_val]; dsimp only; rw [hrDL0]
    refine congrArg Subtype.val (congrArg₂ coneMid14 (Subtype.ext ?_) (Subtype.ext ?_))
    · dsimp only; exact hs
    · rw [diskDLPlus_apply, diskHalfPlus_apply, ite_eq_right (by norm_num)]
      have h0 : diskHalfT2 true (⟨1, zero_le_one, le_rfl⟩, unitCircleOfComplex w.1) =
          ⟨0, le_rfl, zero_le_one⟩ := by
        apply Subtype.ext; rw [diskHalfT2_val]; norm_num
      rw [h0, bigonLoopY14_zero]

lemma y14FoliationMap_one (w : Metric.closedBall (0 : ℂ) 1) :
    (y14FoliationMap (⟨1, zero_le_one, le_rfl⟩, w)).1 = (diskMapD14Prime w).1 := by
  by_cases hw : w.1 = 0
  · have hw0 : w = 0 := Subtype.ext hw
    subst hw0
    rw [y14FoliationMap_apply, diskMapD14Prime_apply,
      ite_eq_right (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
    have hsub : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
        mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
    rw [hsub, y14UpperPolar_zero (by norm_num), congrArg Subtype.val (coneB14Prime_zero _)]
    exact y14Core_one
  · rw [y14FoliationMap_apply, diskMapD14Prime_apply,
      ite_eq_right (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
    dsimp only
    have hs : (1 - ‖w.1‖) * (2 - 2 * max (1 / 2 : ℝ) 1) + ‖w.1‖ = ‖w.1‖ := by norm_num
    have hne : (1 - ‖w.1‖) * (2 - 2 * max (1 / 2 : ℝ) 1) + ‖w.1‖ ≠ 0 := by
      rw [hs]; exact norm_ne_zero_iff.2 hw
    have hrDU : safeDivUnit (max (1 / 2 : ℝ) 1 *
        (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1).1)
        ((1 - (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1).1) *
          (2 - 2 * max (1 / 2 : ℝ) 1) +
          (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1).1)
        (by positivity) (by dsimp only; rw [hs]; norm_num) = ⟨1, zero_le_one, le_rfl⟩ := by
      apply Subtype.ext; dsimp only; rw [safeDivUnit_val, ite_eq_right hne, hs,
        max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      simp only [one_mul]; exact div_self (norm_ne_zero_iff.2 hw)
    rw [y14UpperPolar_val]; dsimp only; rw [hrDU]
    refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_) (Subtype.ext ?_))
    · dsimp only; exact hs
    · rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_right (by norm_num)]
      have h1 : diskHalfT2 false (⟨1, zero_le_one, le_rfl⟩, unitCircleOfComplex w.1) =
          ⟨1, zero_le_one, le_rfl⟩ := by
        apply Subtype.ext; rw [diskHalfT2_val]; norm_num
      rw [h1, bigonLoopY14_one]; rfl

lemma y14FoliationMap_circle (τ : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (y14FoliationMap (τ, ⟨(u : ℂ), by simp⟩)).1 = (bigonLoopY14 τ u).1 := by
  let w : Metric.closedBall (0 : ℂ) 1 := ⟨(u : ℂ), by simp⟩
  have hnu : ‖w.1‖ = 1 := Circle.norm_coe u
  have hwu : unitCircleOfComplex w.1 = u := unitCircleOfComplex_coe u
  change (y14FoliationMap (τ, w)).1 = (bigonLoopY14 τ u).1
  rw [y14FoliationMap_apply]; dsimp only; rw [hwu]
  by_cases hτ : τ.1 ≤ 1 / 2
  · rw [ite_eq_left hτ]
    have hs1 : (1 - ‖w.1‖) * (2 * min (1 / 2) τ.1) + ‖w.1‖ = 1 := by rw [hnu]; ring
    apply Subtype.ext; ext v
    rw [y14LowerPolar_val, coneMid14_val]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs1, sub_self (1 : ℝ), zero_mul, one_mul, zero_add]
    have hrDL_eq : safeDivUnit ((1 - min (1 / 2) τ.1) * ‖w.1‖) 1
        (by have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [norm_nonneg w.1])
        (by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ.2.1
            have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [norm_nonneg w.1, hnu]) =
        ⟨1 - τ.1, by linarith [τ.2.2], by linarith [τ.2.1]⟩ := by
      apply Subtype.ext; dsimp only
      rw [safeDivUnit_val, ite_eq_right one_ne_zero, min_eq_right hτ, hnu]; ring
    rw [hrDL_eq, diskDLPlus_apply, diskHalfPlus_apply]
    by_cases hτh : τ.1 = 1 / 2
    · rw [ite_eq_left (by dsimp only; linarith), greyConvex_apply, diskHalfT1_val]
      have h1_half : 2 * max 0 (min (1 / 2) (1 - τ.1)) = 1 := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith [τ.2.2]), hτh]; norm_num
      dsimp only; rw [h1_half, sub_self, zero_mul, zero_add, one_mul]
      exact congrArg (fun t ↦ (bigonLoopY14 t u).1.1 v) (Subtype.ext hτh).symm
    · rw [ite_eq_right (by dsimp only; linarith [lt_of_le_of_ne hτ hτh])]
      exact congrArg (fun t ↦ (bigonLoopY14 t u).1.1 v) (Subtype.ext <| by
        rw [diskHalfT2_val, ite_eq_left rfl]
        have hm : max (1 / 2) (1 - τ.1) = 1 - τ.1 := max_eq_right (by linarith)
        linarith)
  · rw [ite_eq_right hτ]
    have hrw_sub : (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hnu
    have hs2 : (1 - (1 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 1 = 1 := by ring
    have hrDU2 : safeDivUnit (max (1 / 2) τ.1 * (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1).1)
        ((1 - (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1).1) *
          (2 - 2 * max (1 / 2) τ.1) + (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1).1)
        (by have := le_max_left (1 / 2 : ℝ) τ.1; nlinarith)
        (by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ.2.2
            have := le_max_left (1 / 2 : ℝ) τ.1; nlinarith) = τ := by
      apply Subtype.ext; dsimp only
      rw [safeDivUnit_val, ite_eq_right (by rw [hs2]; exact one_ne_zero), hs2,
        max_eq_right (by push Not at hτ; linarith)]; ring
    rw [hrw_sub, y14UpperPolar_val]; dsimp only; rw [hrDU2]
    have hs2_sub : (⟨(1 - (1 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 1,
        by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ.2.2; nlinarith,
        by have := le_max_left (1 / 2 : ℝ) τ.1; nlinarith⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs2
    rw [hs2_sub, congrArg Subtype.val (coneB14Prime_one _)]
    apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply,
      ite_eq_right (by push Not at hτ; linarith)]
    exact congrArg (fun t ↦ (bigonLoopY14 t u).1.1) (Subtype.ext <| by
      rw [diskHalfT2_val]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact max_eq_right (le_of_lt (by push Not at hτ; exact hτ)))

lemma bigonLoopY14_mem_Y14 (τ : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (bigonLoopY14 τ u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ Y14 :=
  ⟨(τ, ⟨(u : ℂ), by simp⟩), y14FoliationMap_circle τ u⟩

lemma B147Set_subset_Y14_union : B147Set ⊆ Y14 ∪ subdivRealT '' Y14 := by
  intro x hx
  let p := h147 ⟨x, hx⟩
  obtain ⟨h0, hu1, hu2⟩ := (mem_beta147_iff_norm_ratio p.1).1 p.2
  have hp_eq : p.1 = affineParam 0 ![ratio 0 1 p.1, ratio 0 2 p.1] := by
    refine (eq_iff_ratio_eq h0 (by simp)).2 fun i ↦ ?_; fin_cases i <;> simp
  let u : Circle := ⟨ratio 0 2 p.1, mem_sphere_zero_iff_norm.2 hu2⟩
  let t : ℝ := Complex.arg (ratio 0 1 p.1)
  have hexp1 : Complex.exp ((t : ℂ) * Complex.I) = ratio 0 1 p.1 := by
    have h := Complex.norm_mul_exp_arg_mul_I (ratio 0 1 p.1)
    rwa [hu1, Complex.ofReal_one, one_mul] at h
  have find_tau (v : Circle) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi) :
      ∃ τ : Set.Icc (0 : ℝ) 1, Real.pi * bigonS τ v = θ := by
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun a ↦
      ⟨max 0 (min 1 a), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcont : Continuous (fun a : ℝ ↦ Real.pi * bigonS (clamp a) v) :=
      continuous_const.mul ((continuous_bigonS.comp
        ((Continuous.subtype_mk
          (continuous_const.max (continuous_const.min continuous_id)) _).prodMk continuous_const)))
    have hmem : θ ∈ Set.Icc (Real.pi * bigonS (clamp (0 : ℝ)) v)
        (Real.pi * bigonS (clamp (1 : ℝ)) v) := by
      have c0 : clamp (0 : ℝ) = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by dsimp [clamp]; norm_num)
      have c1 : clamp (1 : ℝ) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by dsimp [clamp]; norm_num)
      rw [c0, c1, bigonS_zero, bigonS_one, mul_zero, mul_one]; exact ⟨hθ0, hθ1⟩
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    exact ⟨clamp a, ha⟩
  by_cases ht : 0 ≤ t
  · obtain ⟨τ, hτ⟩ := find_tau u ht (Complex.arg_le_pi _)
    left
    have hx_eq : x = (bigonLoopY14 τ u).1 := by
      have h_eq : (⟨x, hx⟩ : B147Set) = bigonLoopY14 τ u := h147.injective (Subtype.ext ?_)
      · exact congrArg Subtype.val h_eq
      · rw [h147_bigonLoopY14]; change p.1 = _
        rw [hp_eq, show (Real.pi * bigonS τ u : ℂ) = (t : ℂ) by exact_mod_cast hτ, hexp1]
    rw [hx_eq]; exact bigonLoopY14_mem_Y14 τ u
  · push Not at ht
    have harg_gt : -Real.pi < t := Complex.neg_pi_lt_arg (ratio 0 1 p.1)
    obtain ⟨τ, hτ⟩ := find_tau u⁻¹ (θ := -t) (by linarith) (by linarith)
    right
    refine ⟨(bigonLoopY14 τ u⁻¹).1, bigonLoopY14_mem_Y14 τ u⁻¹, ?_⟩
    have hsub_eq : subdivRealT (bigonLoopY14 τ u⁻¹).1 = x := by
      have h_eq : (⟨subdivRealT (bigonLoopY14 τ u⁻¹).1,
          subdivRealT_mem_B147Set (bigonLoopY14 τ u⁻¹).2⟩ : B147Set) = ⟨x, hx⟩ :=
        h147.injective (Subtype.ext ?_)
      · exact congrArg Subtype.val h_eq
      · change (h147 ⟨subdivRealT (bigonLoopY14 τ u⁻¹).1,
          subdivRealT_mem_B147Set (bigonLoopY14 τ u⁻¹).2⟩).1 = p.1
        rw [h147_subdivRealT (bigonLoopY14 τ u⁻¹).2, h147_bigonLoopY14,
          show (Real.pi * bigonS τ u⁻¹ : ℂ) = ((-t : ℝ) : ℂ) by exact_mod_cast hτ, hp_eq]
        have hc : tauComplex (affineParam 0
            ![Complex.exp (((-t : ℝ) : ℂ) * Complex.I), (u⁻¹ : Circle)]) ∈ affineOpen 0 :=
          (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
        refine (eq_iff_ratio_eq hc (by simp)).2 fun i ↦ ?_
        change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 _) = _
        rw [ratio_conjHomeomorph]; fin_cases i
        · simp [← Complex.exp_conj, ← hexp1]
        · rw [Circle.coe_inv_eq_conj]; simp [u]
    exact hsub_eq

lemma coneMid14_diskDLPlus_mem_Y14 (s r' : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (coneMid14 s (diskDLPlus (r', u))).1 ∈ Y14 := by
  by_cases hs0 : s.1 = 0
  · have hsub : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hs0
    rw [hsub, coneMid14_zero]
    refine ⟨(⟨0, le_rfl, zero_le_one⟩, 0), (y14FoliationMap_zero 0).trans ?_⟩
    rw [diskMapD14DoublePrime_apply]
    have hsub0 : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
        mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
    rw [hsub0, coneMid14_zero]
  · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
    let τmax : ℝ := min (1 / 2) (1 - r'.1 * s.1)
    have hτmax0 : 0 ≤ τmax := le_min (by norm_num) (by nlinarith [r'.2.2, s.2.2])
    have hτmax_half : τmax ≤ 1 / 2 := min_le_left _ _
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min τmax x), le_max_left _ _,
       max_le zero_le_one (le_trans (min_le_left _ _) (by linarith))⟩
    let rF (x : ℝ) : ℝ := (r'.1 * s.1) / (1 - (clamp x).1)
    let f (x : ℝ) : ℝ := (1 - rF x) * (2 * (clamp x).1) + rF x - s.1
    have h1_clamp (x : ℝ) : 1 / 2 ≤ 1 - (clamp x).1 := by
      have : (clamp x).1 ≤ τmax := max_le hτmax0 (min_le_left _ _); linarith
    have hcont : Continuous f := by
      have hc : Continuous (fun x : ℝ ↦ (clamp x).1) :=
        continuous_subtype_val.comp (Continuous.subtype_mk
          (continuous_const.max (continuous_const.min continuous_id)) _)
      have hrF : Continuous rF := continuous_const.div (continuous_const.sub hc)
        (fun x ↦ by linarith [h1_clamp x])
      dsimp only [f]; fun_prop
    have hf0 : f 0 ≤ 0 := by
      have hc0 : (clamp 0).1 = 0 := by dsimp [clamp]; rw [min_eq_right hτmax0, max_self]
      dsimp [f, rF]; rw [hc0]; simp; nlinarith [r'.2.2, s.2.1]
    have hftmax : 0 ≤ f τmax := by
      have hct : (clamp τmax).1 = τmax := by dsimp [clamp]; rw [min_self, max_eq_right hτmax0]
      dsimp [f, rF]; rw [hct]
      by_cases hle : 1 / 2 ≤ 1 - r'.1 * s.1
      · have ht : τmax = 1 / 2 := min_eq_left hle; rw [ht]; ring_nf; linarith [s.2.2]
      · push Not at hle; have ht : τmax = 1 - r'.1 * s.1 := min_eq_right (by linarith)
        rw [ht, show 1 - (1 - r'.1 * s.1) = r'.1 * s.1 by ring,
          div_self (by nlinarith [r'.2.2, s.2.2])]; ring_nf; linarith [s.2.2]
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hτmax0 hcont.continuousOn ⟨hf0, hftmax⟩
    let τ₀ : Set.Icc (0 : ℝ) 1 := clamp x₀
    have hτ₀_le : τ₀.1 ≤ 1 / 2 := le_trans (max_le hτmax0 (min_le_left _ _)) hτmax_half
    have hrs_le : r'.1 * s.1 ≤ 1 - τ₀.1 := by
      have : τ₀.1 ≤ 1 - r'.1 * s.1 :=
        le_trans (max_le hτmax0 (min_le_left _ _)) (min_le_right _ _)
      linarith
    let r₀ : Set.Icc (0 : ℝ) 1 := ⟨(r'.1 * s.1) / (1 - τ₀.1),
      div_nonneg (mul_nonneg r'.2.1 s.2.1) (by linarith), (div_le_one (by linarith)).2 hrs_le⟩
    have hs_eq : (1 - r₀.1) * (2 * τ₀.1) + r₀.1 = s.1 := by
      have h0 : f x₀ = 0 := hx₀; dsimp [f, rF, r₀, τ₀] at h0 ⊢; linarith
    have ha_eq : ((1 - τ₀.1) * r₀.1) / s.1 = r'.1 := by
      have hne1 : 1 - τ₀.1 ≠ 0 := by linarith
      have : (1 - τ₀.1) * r₀.1 = r'.1 * s.1 :=
        (mul_comm (1 - τ₀.1) r₀.1).trans (div_mul_cancel₀ (r'.1 * s.1) hne1)
      rw [this, mul_div_cancel_right₀ _ hs0]
    let w : Metric.closedBall (0 : ℂ) 1 :=
      ⟨r₀.1 * (u : ℂ), by simp [abs_of_nonneg r₀.2.1, r₀.2.2]⟩
    refine ⟨(τ₀, w), ?_⟩
    by_cases hr₀0 : r₀.1 = 0
    · have hr'0 : r' = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext <| by rw [← ha_eq, hr₀0]; simp
      have hw0 : w = 0 := by apply Subtype.ext; simp [w, hr₀0]
      have hdisk0 (v : Circle) :
          diskDLPlus (⟨0, le_rfl, zero_le_one⟩, v) =
            ⟨bary259, bary259_mem_B14DoublePrimeSet⟩ := by
        apply Subtype.ext; rw [diskDLPlus_apply, diskHalfPlus_apply, ite_eq_left (by norm_num)]
        apply Subtype.ext; ext z; rw [greyConvex_apply, diskHalfT1_val]; simp
      change (y14FoliationMap (τ₀, w)).1 = _
      rw [hw0, y14FoliationMap_apply]; dsimp only
      have hsub0 : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
          mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
      rw [ite_eq_left hτ₀_le, hsub0, hr'0, y14LowerPolar_val]; dsimp only
      have hrDL0 : safeDivUnit ((1 - min (1 / 2) τ₀.1) *
          (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1)
          ((1 - (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1) *
            (2 * min (1 / 2) τ₀.1) + (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1)
          (by simp)
          (by dsimp only; have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ₀.2.1; linarith) =
          ⟨0, le_rfl, zero_le_one⟩ := by
        apply Subtype.ext; dsimp only; rw [safeDivUnit_val]; split_ifs <;> simp
      rw [hrDL0, hdisk0, hdisk0]
      refine congrArg Subtype.val (congrArg₂ coneMid14 (Subtype.ext ?_) rfl)
      dsimp only; rw [min_eq_right hτ₀_le, ← hs_eq, hr₀0]
    · change (y14FoliationMap (τ₀, w)).1 = _
      rw [y14FoliationMap_apply]; dsimp only
      have hnorm : ‖w.1‖ = r₀.1 := by simp [w, abs_of_nonneg r₀.2.1]
      have hrw : (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1) = r₀ :=
        Subtype.ext hnorm
      have huc : unitCircleOfComplex w.1 = u :=
        unitCircleOfComplex_smul_of_pos (lt_of_le_of_ne r₀.2.1 (Ne.symm hr₀0)) u
      rw [ite_eq_left hτ₀_le, huc, hrw, y14LowerPolar_val]
      refine congrArg Subtype.val (congrArg₂ coneMid14 (Subtype.ext ?_)
        (congrArg diskDLPlus (Prod.ext (Subtype.ext ?_) rfl)))
      · dsimp only; rw [min_eq_right hτ₀_le]; exact hs_eq
      · rw [safeDivUnit_val,
          ite_eq_right (by rw [min_eq_right hτ₀_le, hs_eq]; exact hs0),
          min_eq_right hτ₀_le, hs_eq]; exact ha_eq

lemma coneB14Prime_diskDUPlus_mem_Y14 (s r' : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (coneB14Prime s (diskDUPlus (r', u))).1 ∈ Y14 := by
  by_cases hs0 : s.1 = 0
  · have hsub : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hs0
    rw [hsub, coneB14Prime_zero]
    refine ⟨(⟨1, zero_le_one, le_rfl⟩, 0), (y14FoliationMap_one 0).trans ?_⟩
    rw [diskMapD14Prime_apply]
    have hsub0 : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
        mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
    rw [hsub0, coneB14Prime_zero]
  · have hspos : 0 < s.1 := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
    let σmax : ℝ := min (1 / 2) (1 - r'.1 * s.1)
    have hσmax0 : 0 ≤ σmax := le_min (by norm_num) (by nlinarith [r'.2.2, s.2.2])
    have hσmax1 : σmax ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min σmax x), le_max_left _ _, max_le zero_le_one (le_trans (min_le_left _ _) hσmax1)⟩
    let rF (x : ℝ) : ℝ := (r'.1 * s.1) / (1 - (clamp x).1)
    let f (x : ℝ) : ℝ := (1 - rF x) * (2 * (clamp x).1) + rF x - s.1
    have h1_clamp (x : ℝ) : 1 / 2 ≤ 1 - (clamp x).1 := by
      have : (clamp x).1 ≤ σmax := max_le hσmax0 (min_le_left _ _)
      linarith [min_le_left (1 / 2 : ℝ) (1 - r'.1 * s.1)]
    have hcont : Continuous f := by
      have hc : Continuous (fun x : ℝ ↦ (clamp x).1) :=
        continuous_subtype_val.comp (Continuous.subtype_mk
          (continuous_const.max (continuous_const.min continuous_id)) _)
      have hrF : Continuous rF := continuous_const.div (continuous_const.sub hc)
        (fun x ↦ by linarith [h1_clamp x])
      dsimp only [f]; fun_prop
    have hf0 : f 0 ≤ 0 := by
      have hc0 : (clamp 0).1 = 0 := by dsimp [clamp]; rw [min_eq_right hσmax0, max_self]
      dsimp [f, rF]; rw [hc0]; simp; nlinarith [r'.2.2, s.2.1]
    have hfsmax : 0 ≤ f σmax := by
      have hct : (clamp σmax).1 = σmax := by dsimp [clamp]; rw [min_self, max_eq_right hσmax0]
      dsimp [f, rF]; rw [hct]
      by_cases hle : 1 / 2 ≤ 1 - r'.1 * s.1
      · have ht : σmax = 1 / 2 := min_eq_left hle; rw [ht]; ring_nf; linarith [s.2.2]
      · push Not at hle; have ht : σmax = 1 - r'.1 * s.1 := min_eq_right (by linarith)
        rw [ht, show 1 - (1 - r'.1 * s.1) = r'.1 * s.1 by ring,
          div_self (by nlinarith [r'.2.2, s.2.2])]; ring_nf; linarith [s.2.2]
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hσmax0 hcont.continuousOn ⟨hf0, hfsmax⟩
    let σ₀ : Set.Icc (0 : ℝ) 1 := clamp x₀
    have hσ₀_le : σ₀.1 ≤ 1 / 2 := le_trans (max_le hσmax0 (min_le_left _ _)) (min_le_left _ _)
    have hrs_le : r'.1 * s.1 ≤ 1 - σ₀.1 := by
      have : σ₀.1 ≤ 1 - r'.1 * s.1 :=
        le_trans (max_le hσmax0 (min_le_left _ _)) (min_le_right _ _)
      linarith
    let r₀ : Set.Icc (0 : ℝ) 1 := ⟨(r'.1 * s.1) / (1 - σ₀.1),
      div_nonneg (mul_nonneg r'.2.1 s.2.1) (by linarith [h1_clamp x₀]),
      (div_le_one (by linarith [h1_clamp x₀])).2 hrs_le⟩
    let τ₀ : Set.Icc (0 : ℝ) 1 := ⟨1 - σ₀.1, by linarith [h1_clamp x₀], by linarith [σ₀.2.1]⟩
    have hs_eq : (1 - r₀.1) * (2 - 2 * τ₀.1) + r₀.1 = s.1 := by
      have h0 : f x₀ = 0 := hx₀; dsimp [f, rF, r₀, τ₀, σ₀] at h0 ⊢; linarith
    have ha_eq : (τ₀.1 * r₀.1) / s.1 = r'.1 := by
      have hne1 : 1 - σ₀.1 ≠ 0 := by linarith [h1_clamp x₀]
      have : τ₀.1 * r₀.1 = r'.1 * s.1 :=
        (mul_comm τ₀.1 r₀.1).trans (div_mul_cancel₀ (r'.1 * s.1) hne1)
      rw [this, mul_div_cancel_right₀ _ hs0]
    let w : Metric.closedBall (0 : ℂ) 1 :=
      ⟨r₀.1 * (u : ℂ), by simp [abs_of_nonneg r₀.2.1, r₀.2.2]⟩
    refine ⟨(τ₀, w), ?_⟩
    by_cases hr₀0 : r₀.1 = 0
    · have hr'0 : r' = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext <| by rw [← ha_eq, hr₀0]; simp
      have hw0 : w = 0 := by apply Subtype.ext; simp [w, hr₀0]
      have hdisk0 (v : Circle) :
          diskDUPlus (⟨0, le_rfl, zero_le_one⟩, v) =
            ⟨bary259, bary259_mem_B14PrimeSet⟩ := by
        apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_left (by norm_num)]
        apply Subtype.ext; ext z; rw [greyConvex_apply, diskHalfT1_val]; simp
      change (y14FoliationMap (τ₀, w)).1 = _
      rw [hw0, y14FoliationMap_apply]; dsimp only
      have hsub0 : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
          mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
          ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
      have hrDU0 : safeDivUnit (max (1 / 2) τ₀.1 *
          (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1)
          ((1 - (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1) *
            (2 - 2 * max (1 / 2) τ₀.1) + (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1)
          (by simp)
          (by dsimp only; have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ₀.2.2; linarith) =
          ⟨0, le_rfl, zero_le_one⟩ := by
        apply Subtype.ext; dsimp only; rw [safeDivUnit_val]; split_ifs <;> simp
      by_cases hσ_half : σ₀.1 = 1 / 2
      · have hτ_half : τ₀.1 = 1 / 2 := by dsimp [τ₀]; linarith
        rw [ite_eq_left (le_of_eq hτ_half),
          congrArg Subtype.val (y14LowerPolar_eq_y14UpperPolar_of_half hτ_half _),
          hsub0, hr'0, y14UpperPolar_val]; dsimp only; rw [hrDU0, hdisk0, hdisk0]
        refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_) rfl)
        dsimp only; rw [max_eq_right (le_of_eq hτ_half.symm), ← hs_eq, hr₀0]
      · have hgt : ¬(τ₀.1 ≤ 1 / 2) := by dsimp [τ₀]; linarith [lt_of_le_of_ne hσ₀_le hσ_half]
        rw [ite_eq_right hgt, hsub0, hr'0, y14UpperPolar_val]; dsimp only
        rw [hrDU0, hdisk0, hdisk0]
        refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_) rfl)
        dsimp only; rw [max_eq_right (by push Not at hgt; linarith), ← hs_eq, hr₀0]
    · change (y14FoliationMap (τ₀, w)).1 = _
      rw [y14FoliationMap_apply]; dsimp only
      have hnorm : ‖w.1‖ = r₀.1 := by simp [w, abs_of_nonneg r₀.2.1]
      have hrw : (⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩ : Set.Icc (0 : ℝ) 1) = r₀ :=
        Subtype.ext hnorm
      have huc : unitCircleOfComplex w.1 = u :=
        unitCircleOfComplex_smul_of_pos (lt_of_le_of_ne r₀.2.1 (Ne.symm hr₀0)) u
      by_cases hσ_half : σ₀.1 = 1 / 2
      · have hτ_half : τ₀.1 = 1 / 2 := by dsimp [τ₀]; linarith
        rw [ite_eq_left (le_of_eq hτ_half),
          congrArg Subtype.val (y14LowerPolar_eq_y14UpperPolar_of_half hτ_half _),
          huc, hrw, y14UpperPolar_val]
        refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_)
          (congrArg diskDUPlus (Prod.ext (Subtype.ext ?_) rfl)))
        · dsimp only; rw [max_eq_right (le_of_eq hτ_half.symm)]; exact hs_eq
        · rw [safeDivUnit_val,
            ite_eq_right (by rw [max_eq_right (le_of_eq hτ_half.symm), hs_eq]; exact hs0),
            max_eq_right (le_of_eq hτ_half.symm), hs_eq]; exact ha_eq
      · have hgt : ¬(τ₀.1 ≤ 1 / 2) := by dsimp [τ₀]; linarith [lt_of_le_of_ne hσ₀_le hσ_half]
        rw [ite_eq_right hgt, huc, hrw, y14UpperPolar_val]
        refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_)
          (congrArg diskDUPlus (Prod.ext (Subtype.ext ?_) rfl)))
        · dsimp only; rw [max_eq_right (by push Not at hgt; linarith)]; exact hs_eq
        · rw [safeDivUnit_val,
            ite_eq_right (by
              rw [max_eq_right (by push Not at hgt; linarith), hs_eq]; exact hs0),
            max_eq_right (by push Not at hgt; linarith), hs_eq]; exact ha_eq

end

end Papers.arxiv_2205_00595.ExplicitFoliation
