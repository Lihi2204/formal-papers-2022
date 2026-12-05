module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v1),
https://arxiv.org/abs/2205.00595v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ExplicitTorusGluing

/-!
# Explicit $T$-Equivariant Solid-Torus Homeomorphism $h_{14} : B_{14} \simeq_t \beta_{14}$

Formalization of Section 6 (lines 639–672, 684–703) and Section 7 (lines 755–760) of Richard Evan
Schwartz, *Trisecting the 9-vertex complex projective plane* (`arXiv:2205.00595v1`): the half-ball
decomposition $B_{14} = Y_{14} \cup T(Y_{14})$ along $D_{14}' \cup D_{14}''$, the half-ball
homeomorphism $h_{Y_{14}} : Y_{14} \simeq_t \Upsilon_{14}$, and the glued $T$-equivariant
homeomorphism $h_{14} : B_{14} \simeq_t \beta_{14}$ extending $h_{147}$.
-/

public section

namespace Papers.arxiv_2205_00595.ExplicitFoliation

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine
open Papers.arxiv_2205_00595.FlatTorusIsometry

noncomputable section

attribute [local irreducible] bigonLoopY14

/-! ### 1. $T$-Invariance of $B_{14}'$, $B_{14}''$, $B_{14}$ and Cone Equivariance -/

private lemma subdivPermT_involutive (v : CP2SubdivVertex) :
    subdivPermT (subdivPermT v) = v := by
  have h := subdivPermT.apply_symm_apply v; rwa [subdivPermT_symm] at h
private lemma subdivRealT_apply_coord
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) (v : CP2SubdivVertex) :
    (subdivRealT x).1 v = x.1 (subdivPermT v) := by
  rw [subdivRealT_val, Finsupp.mapDomain_equiv_apply (f := subdivPermT), subdivPermT_symm]
private lemma subdivRealT_support
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    (subdivRealT x).1.support = x.1.support.image subdivPermT := by
  ext v; simp only [Finsupp.mem_support_iff, Finset.mem_image, subdivRealT_apply_coord]
  exact ⟨fun h ↦ ⟨subdivPermT v, h, subdivPermT_involutive v⟩,
    by rintro ⟨u, hu, rfl⟩; rwa [subdivPermT_involutive]⟩

/-- The realized involution `subdivRealT` preserves `B14PrimeSet`. -/
theorem subdivRealT_mem_B14PrimeSet
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B14PrimeSet) :
    subdivRealT x ∈ B14PrimeSet := by
  obtain ⟨hne, τ, hτ, hsub⟩ := hx
  refine ⟨by rw [subdivRealT_support]; exact hne.image _, τ.image subdivPermT, ?_,
    by rw [subdivRealT_support]; exact Finset.image_subset_image hsub⟩
  rw [B14PrimeFacets_def] at hτ ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl <;> decide

/-- The realized involution `subdivRealT` preserves `B14DoublePrimeSet`. -/
theorem subdivRealT_mem_B14DoublePrimeSet
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B14DoublePrimeSet) :
    subdivRealT x ∈ B14DoublePrimeSet := by
  obtain ⟨hne, τ, hτ, hsub⟩ := hx
  refine ⟨by rw [subdivRealT_support]; exact hne.image _, τ.image subdivPermT, ?_,
    by rw [subdivRealT_support]; exact Finset.image_subset_image hsub⟩
  rw [B14DoublePrimeFacets_def] at hτ ⊢; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The realized involution `subdivRealT` preserves `B14Set`. -/
theorem subdivRealT_mem_B14Set
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B14Set) :
    subdivRealT x ∈ B14Set := by
  rw [b14Set_eq_union] at hx ⊢
  exact hx.imp subdivRealT_mem_B14PrimeSet subdivRealT_mem_B14DoublePrimeSet
private lemma coneMid14_one (x : B14DoublePrimeSet) :
    coneMid14 ⟨1, zero_le_one, le_rfl⟩ x = x := by
  apply Subtype.ext; apply Subtype.ext; ext v; rw [coneMid14_val]; simp
private lemma subdivRealT_coneMid14 (s : Set.Icc (0 : ℝ) 1) (x : B14DoublePrimeSet) :
    subdivRealT (coneMid14 s x).1 =
      (coneMid14 s ⟨subdivRealT x.1, subdivRealT_mem_B14DoublePrimeSet x.2⟩).1 := by
  apply Subtype.ext; ext v
  rw [subdivRealT_apply_coord, coneMid14_val, coneMid14_val]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    vertexMid14_def, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply,
    subdivRealT_apply_coord]
  have hmid : (CP2SubdivVertex.mid14 = subdivPermT v) ↔ (CP2SubdivVertex.mid14 = v) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, subdivPermT_mid14]⟩
    have := congrArg subdivPermT h; rwa [subdivPermT_mid14, subdivPermT_involutive] at this
  simp only [hmid]
private lemma invJoinB14Prime_subdivRealT_val (x : B14PrimeSet) :
    (invJoinB14Prime ⟨subdivRealT x.1, subdivRealT_mem_B14PrimeSet x.2⟩).1 =
      (-(invJoinB14Prime x).1.1, -(invJoinB14Prime x).1.2.1, (invJoinB14Prime x).1.2.2) := by
  obtain ⟨h4, h5, h1, h2, h7, h8⟩ := subdivPermT_orig_swaps
  simp only [invJoinB14Prime_val, subdivRealT_apply_coord, h4, h5, h1, h2, h7, h8]
  ext <;> dsimp only <;> ring
private lemma subdivRealT_coneB14Prime (s : Set.Icc (0 : ℝ) 1) (x : B14PrimeSet) :
    subdivRealT (coneB14Prime s x).1 =
      (coneB14Prime s ⟨subdivRealT x.1, subdivRealT_mem_B14PrimeSet x.2⟩).1 := by
  have hq : invJoinB14Prime ⟨subdivRealT (coneB14Prime s x).1,
        subdivRealT_mem_B14PrimeSet (coneB14Prime s x).2⟩ =
      invJoinB14Prime (coneB14Prime s ⟨subdivRealT x.1, subdivRealT_mem_B14PrimeSet x.2⟩) := by
    apply Subtype.ext
    rw [invJoinB14Prime_subdivRealT_val, invJoinB14Prime_coneB14Prime_val,
      invJoinB14Prime_coneB14Prime_val, invJoinB14Prime_subdivRealT_val]
    ext <;> dsimp only <;> ring
  have h := congrArg joinB14Prime hq
  rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime] at h
  exact congrArg Subtype.val h
private lemma primeScale_subdivRealT (x : B14PrimeSet) :
    primeScale ⟨subdivRealT x.1, subdivRealT_mem_B14PrimeSet x.2⟩ = primeScale x := by
  rw [primeScale_def, primeScale_def, invJoinB14Prime_subdivRealT_val]; simp only [abs_neg]

/-! ### 2. Boundary Characterization of $Y_{14}$ and Surjectivity of `greyConvex` -/

private lemma greyConvex_eq_diskDLPlus (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (diskDLPlus (⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u)).1 = greyConvex r u := by
  rw [diskDLPlus_apply, diskHalfPlus_apply, ite_eq_left (by dsimp only; linarith [r.2.2])]
  congr 1; apply Subtype.ext; rw [diskHalfT1_val]
  rw [min_eq_right (by linarith [r.2.2]), max_eq_right (by linarith [r.2.1])]; ring
private lemma greyConvex_eq_diskDUPlus (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (diskDUPlus (⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u)).1 = greyConvex r u := by
  rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_left (by dsimp only; linarith [r.2.2])]
  congr 1; apply Subtype.ext; rw [diskHalfT1_val]
  rw [min_eq_right (by linarith [r.2.2]), max_eq_right (by linarith [r.2.1])]; ring
private lemma mem_grey_or_T_grey_of_mem_inf
    {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hP : y ∈ B14PrimeSet) (hDP : y ∈ B14DoublePrimeSet) :
    y ∈ greyTriangle259Set ∨ subdivRealT y ∈ greyTriangle259Set := by
  have hinf : y.1.support ∈ B14Prime ⊓ B14DoublePrime := ⟨hP, hDP⟩
  rw [B14Prime_inf_B14DoublePrime_eq, mem_ofFacetsFinset_iff] at hinf
  obtain ⟨_, g, hg, hsubg⟩ := hinf; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact Or.inl hsubg
  · right; change (subdivRealT y).1.support ⊆ greyTriangle259
    rw [subdivRealT_support, greyTriangle259_def]
    exact (Finset.image_subset_image hsubg).trans
      (by decide : ({.orig 2, .orig 5, .orig 7} : Finset CP2SubdivVertex).image subdivPermT ⊆
        {.orig 1, .orig 4, .orig 8})
private lemma b147Set_min_grey_zero
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hx : x ∈ B147Set) :
    min (x.1 (.orig 1)) (min (x.1 (.orig 4)) (x.1 (.orig 8))) = 0 := by
  have hnn (v : CP2SubdivVertex) : 0 ≤ x.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x v
  rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff] at hx
  obtain ⟨_, t, ht, hsubt⟩ := hx
  have hz {v : CP2SubdivVertex} (hv : v ∉ t) : x.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun hvs ↦ hv (hsubt hvs)
  rw [B147Triangles_def] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    first
    | (have h1 := hz (v := .orig 1) (by decide); rw [h1, min_eq_left (le_min (hnn _) (hnn _))])
    | (have h4 := hz (v := .orig 4) (by decide); rw [h4, min_eq_left (hnn _), min_eq_right (hnn _)])
    | (have h8 := hz (v := .orig 8) (by decide)
       rw [h8, min_eq_right (hnn _), min_eq_right (hnn _)])
private lemma greyConvex_eq_bigonLoop_of_mem_B147 {r : Set.Icc (0 : ℝ) 1} {u : Circle}
    (hx : greyConvex r u ∈ B147Set) : r.1 = 1 := by
  have hmin := b147Set_min_grey_zero hx
  have hge (v : CP2SubdivVertex) (hv : bary259.1 v = 1 / 3) :
      (1 - r.1) / 3 ≤ (greyConvex r u).1 v := by
    rw [greyConvex_apply, hv]
    nlinarith [r.2.1, AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv
      (bigonLoopY14 halfUnitIcc u).1 v]
  have hle : (1 - r.1) / 3 ≤ min ((greyConvex r u).1 (.orig 1))
      (min ((greyConvex r u).1 (.orig 4)) ((greyConvex r u).1 (.orig 8))) :=
    le_min (hge (.orig 1) (by rw [bary259_val]; simp))
      (le_min (hge (.orig 4) (by rw [bary259_val]; simp))
        (hge (.orig 8) (by rw [bary259_val]; simp)))
  linarith [r.2.2, hmin]
private lemma y14FoliationMap_mem_B147Set_iff
    (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
    (y14FoliationMap q).1 ∈ B147Set ↔ ‖q.2.1‖ = 1 := by
  rcases q with ⟨τ, w⟩
  constructor
  · intro hx
    let r : Set.Icc (0 : ℝ) 1 := ⟨‖w.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w.2⟩
    let u : Circle := unitCircleOfComplex w.1
    change r.1 = 1
    by_cases hτ : τ.1 ≤ 1 / 2
    · have hxeq : (y14FoliationMap (τ, w)).1 = (y14LowerPolar τ r u).1 := by
        rw [y14FoliationMap_apply, ite_eq_left hτ]
      have hmid : (y14LowerPolar τ r u).1.1 .mid14 = 0 :=
        hxeq ▸ b147Set_apply_mid14 ⟨(y14FoliationMap (τ, w)).1, hx⟩
      rw [y14LowerPolar_apply_mid14 hτ u] at hmid
      rcases mul_eq_zero.1 (show (1 - r.1) * (1 - 2 * τ.1) = 0 by linarith) with hr1 | hτh
      · linarith
      · have hτeq : τ.1 = 1 / 2 := by linarith
        have hs1 : (1 - r.1) * (2 * min (1 / 2) τ.1) + r.1 = 1 := by rw [hτeq, min_self]; ring
        have hgy : (y14LowerPolar τ r u).1 = greyConvex r u := by
          rw [y14LowerPolar_val]; dsimp only
          have hs_sub : (⟨(1 - r.1) * (2 * min (1 / 2) τ.1) + r.1,
              by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ.2.1; nlinarith [r.2.1, r.2.2],
              by have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [r.2.1, r.2.2]⟩ :
              Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs1
          have hrDL : safeDivUnit ((1 - min (1 / 2) τ.1) * r.1)
              ((1 - r.1) * (2 * min (1 / 2) τ.1) + r.1)
              (by have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [r.2.1])
              (by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ.2.1
                  have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [r.2.1, r.2.2]) =
              ⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ := by
            apply Subtype.ext; dsimp only
            rw [safeDivUnit_val, ite_eq_right (by linarith), hs1, hτeq, min_self]; ring
          rw [hs_sub, hrDL, coneMid14_one, greyConvex_eq_diskDLPlus]
        rw [hxeq, hgy] at hx; exact greyConvex_eq_bigonLoop_of_mem_B147 hx
    · have hxeq : (y14FoliationMap (τ, w)).1 = (y14UpperPolar τ r u).1 := by
        rw [y14FoliationMap_apply, ite_eq_right hτ]
      have hps : primeScale ⟨(y14UpperPolar τ r u).1, by
          rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩ = 0 :=
        primeScale_eq_zero_of_mem_B147Set _ (hxeq ▸ hx)
      rw [primeScale_y14UpperPolar, max_eq_right (by push Not at hτ; linarith)] at hps
      rcases mul_eq_zero.1 (show (1 - r.1) * (2 * τ.1 - 1) = 0 by linarith) with hr1 | hτh
      · linarith
      · push Not at hτ; linarith
  · intro hnorm
    let u : Circle := ⟨w.1, mem_sphere_zero_iff_norm.2 hnorm⟩
    rw [show w = ⟨(u : ℂ), by simp⟩ from Subtype.ext rfl, y14FoliationMap_circle]
    exact (bigonLoopY14 τ u).2
private lemma b147Set_eq_bigonLoopY14_or_T
    {y : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hy : y ∈ B147Set) :
    ∃ τ : Set.Icc (0 : ℝ) 1, ∃ u : Circle,
      y = (bigonLoopY14 τ u).1 ∨ y = subdivRealT (bigonLoopY14 τ u).1 := by
  have of_Y14 {z : AbstractSimplicialComplex.Realization cp2NineSubdiv}
      (hzY : z ∈ Y14) (hz7 : z ∈ B147Set) :
      ∃ τ : Set.Icc (0 : ℝ) 1, ∃ u : Circle, z = (bigonLoopY14 τ u).1 := by
    obtain ⟨⟨τ, w⟩, hz_eq⟩ := hzY
    change (y14FoliationMap (τ, w)).1 = z at hz_eq; subst hz_eq
    let u : Circle := ⟨w.1, mem_sphere_zero_iff_norm.2
      ((y14FoliationMap_mem_B147Set_iff (τ, w)).1 hz7)⟩
    exact ⟨τ, u, by rw [show w = ⟨(u : ℂ), by simp⟩ from Subtype.ext rfl, y14FoliationMap_circle]⟩
  rcases B147Set_subset_Y14_union hy with hyY | ⟨z, hzY, rfl⟩
  · obtain ⟨τ, u, h⟩ := of_Y14 hyY hy; exact ⟨τ, u, Or.inl h⟩
  · have hz7 : z ∈ B147Set := by
      have h := subdivRealT_mem_B147Set hy; rwa [subdivRealT_involutive] at h
    obtain ⟨τ, u, h⟩ := of_Y14 hzY hz7; exact ⟨τ, u, Or.inr (congrArg subdivRealT h)⟩
private lemma bigonLoopY14_half_at_real {r : ℝ} (hr0 : -1 / 7 ≤ r) (hr1 : r < 6 / 7) :
    (bigonLoopY14 halfUnitIcc (Circle.exp (2 * Real.pi * r))).1.1 =
      Finsupp.mapDomain b147VertexEmbed
        (hexPlaneToTorus7Finsupp (sHalfReal r • basePrimeHex + (-r) • diagDirHex)) := by
  let u : Circle := Circle.exp (2 * Real.pi * r)
  obtain ⟨r', hr'0, hr'1, hu', hloop⟩ :=
    hexLineLoop_equivIco (-1 / 7) (bigonS halfUnitIcc u • basePrimeHex) u
  have hrr' : r' = r := by
    have hq : (r' : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ)) := by
      apply (AddCircle.homeomorphCircle one_ne_zero).injective
      simpa [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk] using hu'.symm
    have h1 := congrArg (fun a : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 7) a).1) hq
    have he1 : (AddCircle.equivIco (1 : ℝ) (-1 / 7) (r' : AddCircle (1 : ℝ))).1 = r' :=
      congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) (-1 / 7)).apply_symm_apply
        ⟨r', hr'0, hr'1⟩)
    have he2 : (AddCircle.equivIco (1 : ℝ) (-1 / 7) (r : AddCircle (1 : ℝ))).1 = r :=
      congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) (-1 / 7)).apply_symm_apply
        ⟨r, hr0, by linarith⟩)
    exact he1.symm.trans (h1.trans he2)
  have hs : bigonS halfUnitIcc u = sHalfReal r := by
    rw [show halfUnitIcc = ⟨1 / 2, by norm_num, by norm_num⟩ from Subtype.ext halfUnitIcc_val,
      bigonS_half, sHalfCircle_eq_sHalfReal_of_Ico hr0 hr1 rfl]
  rw [bigonLoopY14_def, hloop, hrr', hs, torus7RealizationHomeomorphB147_apply]; rfl
private lemma hexPlaneToTorus7Finsupp_diag {x : hexPlane} {m₁ m₂ : ℤ}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
    (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
    (heq : u2Hex x - m₂ = u1Hex x - m₁) :
    hexPlaneToTorus7Finsupp x =
      (1 - (u1Hex x - m₁)) • Finsupp.single (intToFin7 (m₁ + 2 * m₂)) (1 : ℝ) +
      (u1Hex x - m₁) • Finsupp.single (intToFin7 (m₁ + 2 * m₂) + 3) (1 : ℝ) := by
  have hf1 : ⌊u1Hex x⌋ = m₁ := Int.floor_eq_iff.2 ⟨h1a, h1b⟩
  have hf2 : ⌊u2Hex x⌋ = m₂ := Int.floor_eq_iff.2 ⟨h2a, h2b⟩
  rw [hexPlaneToTorus7Finsupp_apply]; dsimp only [Int.fract]
  rw [hf1, hf2, heq, ite_eq_left le_rfl, sub_self, zero_smul, add_zero]
private lemma hexPlaneToTorus7Finsupp_horz {x : hexPlane} {m₁ m₂ : ℤ}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1) (h2 : u2Hex x = m₂) :
    hexPlaneToTorus7Finsupp x =
      (1 - (u1Hex x - m₁)) • Finsupp.single (intToFin7 (m₁ + 2 * m₂)) (1 : ℝ) +
      (u1Hex x - m₁) • Finsupp.single (intToFin7 (m₁ + 2 * m₂) + 1) (1 : ℝ) := by
  have hf1 : ⌊u1Hex x⌋ = m₁ := Int.floor_eq_iff.2 ⟨h1a, h1b⟩
  have hf2 : ⌊u2Hex x⌋ = m₂ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [hexPlaneToTorus7Finsupp_apply]; dsimp only [Int.fract]
  rw [hf1, hf2, h2, sub_self, ite_eq_left (by linarith), sub_zero, zero_smul, add_zero]
private lemma mapDomain_b147_eq_linear {a b : Fin 7} {c₁ c₂ : ℝ}
    (y : AbstractSimplicialComplex.Realization cp2NineSubdiv)
    (h1 : y.1 (b147VertexEmbed a) = c₁) (h2 : y.1 (b147VertexEmbed b) = c₂) (hne : a ≠ b)
    (hsupp : y.1.support ⊆ {b147VertexEmbed a, b147VertexEmbed b}) :
    Finsupp.mapDomain b147VertexEmbed
        (c₁ • Finsupp.single a (1 : ℝ) + c₂ • Finsupp.single b (1 : ℝ)) = y.1 := by
  ext v
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hva : b147VertexEmbed a = v
  · subst hva
    have hba : b147VertexEmbed b ≠ b147VertexEmbed a :=
      fun h ↦ hne (b147VertexEmbed.injective h).symm
    simp [hba, h1]
  · by_cases hvb : b147VertexEmbed b = v
    · subst hvb; simp [hva, h2]
    · simp only [hva, hvb, ↓reduceIte, mul_zero, add_zero]
      exact (Finsupp.notMem_support_iff.1 fun hvs ↦ by
        have hm := hsupp hvs; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> [exact hva rfl; exact hvb rfl]).symm
private lemma mapDomain_b147_eq_single {a : Fin 7}
    (y : AbstractSimplicialComplex.Realization cp2NineSubdiv)
    (h1 : y.1 (b147VertexEmbed a) = 1) (hsupp : y.1.support ⊆ {b147VertexEmbed a}) :
    Finsupp.mapDomain b147VertexEmbed (Finsupp.single a (1 : ℝ)) = y.1 := by
  ext v; rw [Finsupp.mapDomain_single, Finsupp.single_apply]
  by_cases hva : b147VertexEmbed a = v
  · subst hva; simp [h1]
  · simp only [hva, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.1 fun hvs ↦
      hva (Finset.mem_singleton.1 (hsupp hvs)).symm).symm
private lemma u1Hex_bigon (s r : ℝ) :
    u1Hex (s • basePrimeHex + (-r) • diagDirHex) = s - 3 * r := by
  change (4 * (s * (-1 / 2) + (-r) * 1) + 5 * (s * 1 + (-r) * 1)) / 3 = s - 3 * r; ring
private lemma u2Hex_bigon (s r : ℝ) :
    u2Hex (s • basePrimeHex + (-r) • diagDirHex) = -s / 2 - 2 * r := by
  change (5 * (s * (-1 / 2) + (-r) * 1) + (s * 1 + (-r) * 1)) / 3 = -s / 2 - 2 * r; ring
private lemma bigonLoopY14_half_surj_bdry
    {y : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hsub : y.1.support ⊆ greyTriangle259)
    (hmin : min (y.1 (.orig 1)) (min (y.1 (.orig 4)) (y.1 (.orig 8))) = 0) :
    ∃ u : Circle, (bigonLoopY14 halfUnitIcc u).1 = y := by
  have hnn (v : CP2SubdivVertex) : 0 ≤ y.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y v
  have hsum : y.1 (.orig 1) + y.1 (.orig 4) + y.1 (.orig 8) = 1 := by
    have h1 : ∑ v ∈ y.1.support, y.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y
    rw [finsupp_sum_eq_of_subset hsub, greyTriangle259_def, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h1; linarith
  have hcase : (y.1 (.orig 4) = 0 ∧ 0 < y.1 (.orig 1)) ∨
      (y.1 (.orig 1) = 0 ∧ 0 < y.1 (.orig 8)) ∨
      (y.1 (.orig 8) = 0 ∧ 0 < y.1 (.orig 4)) := by
    rcases min_choice (y.1 (.orig 1)) (min (y.1 (.orig 4)) (y.1 (.orig 8))) with h1 | h48
    · by_cases hp8 : 0 < y.1 (.orig 8)
      · exact Or.inr (Or.inl ⟨by linarith, hp8⟩)
      · exact Or.inr (Or.inr ⟨le_antisymm (not_lt.1 hp8) (hnn _), by linarith [hnn (.orig 8)]⟩)
    · rcases min_choice (y.1 (.orig 4)) (y.1 (.orig 8)) with h4 | h8
      · by_cases hp1 : 0 < y.1 (.orig 1)
        · exact Or.inl ⟨by linarith, hp1⟩
        · exact Or.inr (Or.inl ⟨le_antisymm (not_lt.1 hp1) (hnn _), by linarith [hnn (.orig 1)]⟩)
      · by_cases hp4 : 0 < y.1 (.orig 4)
        · exact Or.inr (Or.inr ⟨by linarith, hp4⟩)
        · exact Or.inl ⟨le_antisymm (not_lt.1 hp4) (hnn _), by linarith [hnn (.orig 4)]⟩
  have hsupp2 {a b : Fin 7} {w : CP2SubdivVertex} (hw : y.1 w = 0)
      (hinc : greyTriangle259 ⊆ {b147VertexEmbed a, b147VertexEmbed b, w}) :
      y.1.support ⊆ {b147VertexEmbed a, b147VertexEmbed b} := fun v hv ↦ by
    have hm := hinc (hsub hv); simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hw (Finsupp.mem_support_iff.1 hv)
  have hsupp1 {a : Fin 7} {w₁ w₂ : CP2SubdivVertex} (h1 : y.1 w₁ = 0) (h2 : y.1 w₂ = 0)
      (hinc : greyTriangle259 ⊆ {b147VertexEmbed a, w₁, w₂}) :
      y.1.support ⊆ {b147VertexEmbed a} := fun v hv ↦ by
    have hm := hinc (hsub hv); simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact absurd h1 (Finsupp.mem_support_iff.1 hv)
    · exact absurd h2 (Finsupp.mem_support_iff.1 hv)
  rcases hcase with ⟨h4, hp1⟩ | ⟨h1, hp8⟩ | ⟨h8, hp4⟩
  · let r : ℝ := (2 - 3 * y.1 (.orig 1)) / 7
    refine ⟨Circle.exp (2 * Real.pi * r), Subtype.ext ?_⟩
    rw [bigonLoopY14_half_at_real (by dsimp [r]; linarith [hnn (.orig 8)]) (by dsimp [r]; linarith)]
    have hsr : sHalfReal r = (2 + 2 * r) / 3 := by
      rw [sHalfReal_def, ite_eq_left (by dsimp [r]; linarith)]
    set x : hexPlane := sHalfReal r • basePrimeHex + (-r) • diagDirHex
    have hu1 : u1Hex x = y.1 (.orig 1) := by rw [u1Hex_bigon, hsr]; dsimp [r]; ring
    have hu2 : u2Hex x = y.1 (.orig 1) - 1 := by rw [u2Hex_bigon, hsr]; dsimp [r]; ring
    by_cases h1eq : y.1 (.orig 1) = 1
    · rw [hexPlaneToTorus7Finsupp_diag (m₁ := 1) (m₂ := 0) (by rw [hu1, h1eq]; norm_num)
        (by rw [hu1, h1eq]; norm_num) (by rw [hu2, h1eq]; norm_num)
        (by rw [hu2, h1eq]; norm_num) (by rw [hu1, hu2, h1eq]; norm_num),
        hu1, h1eq, Int.cast_one, sub_self, sub_zero, one_smul, zero_smul, add_zero]
      exact mapDomain_b147_eq_single (a := 1) y h1eq
        (hsupp1 (w₂ := .orig 8) h4 (by linarith) (by rw [greyTriangle259_def]; decide))
    · have hlt1 : y.1 (.orig 1) < 1 := lt_of_le_of_ne (by linarith [hnn (.orig 8)]) h1eq
      rw [hexPlaneToTorus7Finsupp_diag (m₁ := 0) (m₂ := -1) (by rw [hu1]; push_cast; linarith)
        (by rw [hu1]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu1, hu2]; push_cast; ring),
        hu1, Int.cast_zero, sub_zero, show 1 - y.1 (.orig 1) = y.1 (.orig 8) by linarith]
      exact mapDomain_b147_eq_linear (a := 5) (b := 1) y rfl rfl (by decide)
        (hsupp2 h4 (by rw [greyTriangle259_def]; decide))
  · let r : ℝ := (3 - y.1 (.orig 8)) / 7
    have hr0 : 2 / 7 ≤ r := by dsimp [r]; linarith [hnn (.orig 4)]
    refine ⟨Circle.exp (2 * Real.pi * r), Subtype.ext ?_⟩
    rw [bigonLoopY14_half_at_real (by linarith) (by dsimp [r]; linarith)]
    have hsr : sHalfReal r = 2 - 4 * r := by
      by_cases hr27 : r = 2 / 7
      · rw [sHalfReal_def, ite_eq_left (by linarith), hr27]; norm_num
      · rw [sHalfReal_def, ite_eq_right (by linarith [lt_of_le_of_ne hr0 (Ne.symm hr27)]),
          ite_eq_left (by dsimp [r]; linarith)]
    set x : hexPlane := sHalfReal r • basePrimeHex + (-r) • diagDirHex
    have hu1 : u1Hex x = y.1 (.orig 8) - 1 := by rw [u1Hex_bigon, hsr]; dsimp [r]; ring
    have hu2 : u2Hex x = -1 := by rw [u2Hex_bigon, hsr]; dsimp [r]; ring
    by_cases h8eq : y.1 (.orig 8) = 1
    · rw [hexPlaneToTorus7Finsupp_horz (m₁ := 0) (m₂ := -1) (by rw [hu1, h8eq]; norm_num)
        (by rw [hu1, h8eq]; norm_num) (by rw [hu2]; norm_num),
        hu1, h8eq, Int.cast_zero, sub_self, sub_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact mapDomain_b147_eq_single (a := 5) y h8eq
        (hsupp1 (w₂ := .orig 4) h1 (by linarith) (by rw [greyTriangle259_def]; decide))
    · have hlt8 : y.1 (.orig 8) < 1 := lt_of_le_of_ne (by linarith [hnn (.orig 4)]) h8eq
      rw [hexPlaneToTorus7Finsupp_horz (m₁ := -1) (m₂ := -1) (by rw [hu1]; push_cast; linarith)
        (by rw [hu1]; push_cast; linarith) (by rw [hu2]; norm_num),
        hu1, Int.cast_neg, Int.cast_one, sub_neg_eq_add, sub_add_cancel,
        show 1 - y.1 (.orig 8) = y.1 (.orig 4) by linarith]
      exact mapDomain_b147_eq_linear (a := 4) (b := 5) y rfl rfl (by decide)
        (hsupp2 h1 (by rw [greyTriangle259_def]; decide))
  · let r : ℝ := (6 - 3 * y.1 (.orig 4)) / 7
    have hr0 : 3 / 7 ≤ r := by dsimp [r]; linarith [hnn (.orig 1)]
    refine ⟨Circle.exp (2 * Real.pi * r), Subtype.ext ?_⟩
    rw [bigonLoopY14_half_at_real (by linarith) (by dsimp [r]; linarith)]
    have hsr : sHalfReal r = (2 / 3) * r := by
      by_cases hr37 : r = 3 / 7
      · rw [sHalfReal_def, ite_eq_right (by linarith), ite_eq_left (by linarith), hr37]; norm_num
      · rw [sHalfReal_def, ite_eq_right (by linarith),
          ite_eq_right (by linarith [lt_of_le_of_ne hr0 (Ne.symm hr37)])]
    set x : hexPlane := sHalfReal r • basePrimeHex + (-r) • diagDirHex
    have hu1 : u1Hex x = y.1 (.orig 4) - 2 := by rw [u1Hex_bigon, hsr]; dsimp [r]; ring
    have hu2 : u2Hex x = y.1 (.orig 4) - 2 := by rw [u2Hex_bigon, hsr]; dsimp [r]; ring
    by_cases h4eq : y.1 (.orig 4) = 1
    · rw [hexPlaneToTorus7Finsupp_diag (m₁ := -1) (m₂ := -1) (by rw [hu1, h4eq]; norm_num)
        (by rw [hu1, h4eq]; norm_num) (by rw [hu2, h4eq]; norm_num)
        (by rw [hu2, h4eq]; norm_num) (by rw [hu1, hu2]),
        hu1, h4eq, show (1 : ℝ) - 2 - ((-1 : ℤ) : ℝ) = 0 by norm_num,
        sub_zero, one_smul, zero_smul, add_zero]
      exact mapDomain_b147_eq_single (a := 4) y h4eq
        (hsupp1 (w₂ := .orig 1) h8 (by linarith) (by rw [greyTriangle259_def]; decide))
    · have hlt4 : y.1 (.orig 4) < 1 := lt_of_le_of_ne (by linarith [hnn (.orig 1)]) h4eq
      rw [hexPlaneToTorus7Finsupp_diag (m₁ := -2) (m₂ := -2) (by rw [hu1]; push_cast; linarith)
        (by rw [hu1]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu1, hu2]),
        hu1, Int.cast_neg, Int.cast_ofNat, sub_neg_eq_add, sub_add_cancel,
        show 1 - y.1 (.orig 4) = y.1 (.orig 1) by linarith]
      exact mapDomain_b147_eq_linear (a := 1) (b := 4) y rfl rfl (by decide)
        (hsupp2 h8 (by rw [greyTriangle259_def]; decide))
private lemma greyTriangle259Set_subset_range_greyConvex
    {y : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hy : y ∈ greyTriangle259Set) :
    ∃ r : Set.Icc (0 : ℝ) 1, ∃ u : Circle, greyConvex r u = y := by
  have hsub : y.1.support ⊆ greyTriangle259 := hy
  have hnn (v : CP2SubdivVertex) : 0 ≤ y.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y v
  have hsum : y.1 (.orig 1) + y.1 (.orig 4) + y.1 (.orig 8) = 1 := by
    have h1 : ∑ v ∈ y.1.support, y.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y
    rw [finsupp_sum_eq_of_subset hsub, greyTriangle259_def, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h1; linarith
  set m : ℝ := min (y.1 (.orig 1)) (min (y.1 (.orig 4)) (y.1 (.orig 8)))
  have hm0 : 0 ≤ m := le_min (hnn _) (le_min (hnn _) (hnn _))
  have hm1 : m ≤ y.1 (.orig 1) := min_le_left _ _
  have hm4 : m ≤ y.1 (.orig 4) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm8 : m ≤ y.1 (.orig 8) := le_trans (min_le_right _ _) (min_le_right _ _)
  by_cases hm_eq : 3 * m = 1
  · refine ⟨⟨0, le_rfl, zero_le_one⟩, 1, Subtype.ext <| Finsupp.ext fun v ↦ ?_⟩
    rw [greyConvex_apply]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    by_cases hv : v ∈ greyTriangle259
    · rw [greyTriangle259_def] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> (rw [bary259_val]; simp; linarith)
    · rw [Finsupp.notMem_support_iff.1 fun h ↦ hv (hsub h),
        Finsupp.notMem_support_iff.1 fun h ↦ hv (bary259_support_subset h)]
  · have hrpos : 0 < 1 - 3 * m := lt_of_le_of_ne (by linarith) (fun h ↦ hm_eq (by linarith))
    set r : ℝ := 1 - 3 * m
    let f : CP2SubdivVertex →₀ ℝ :=
      ((y.1 (.orig 1) - m) / r) • Finsupp.single (.orig 1) 1 +
      ((y.1 (.orig 4) - m) / r) • Finsupp.single (.orig 4) 1 +
      ((y.1 (.orig 8) - m) / r) • Finsupp.single (.orig 8) 1
    have hf_supp : f.support ⊆ greyTriangle259 := fun v hv ↦ by
      simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] at hv
      rw [greyTriangle259_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! h; simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2] at hv
    have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
      simp only [f, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      all_goals
        refine mul_nonneg (div_nonneg (by linarith) (le_of_lt hrpos)) ?_
        split_ifs <;> norm_num
    have hf_1 : f (.orig 1) = (y.1 (.orig 1) - m) / r := by simp [f]
    have hf_4 : f (.orig 4) = (y.1 (.orig 4) - m) / r := by simp [f]
    have hf_8 : f (.orig 8) = (y.1 (.orig 8) - m) / r := by simp [f]
    have hf_sum : ∑ v ∈ f.support, f v = 1 := by
      rw [finsupp_sum_eq_of_subset hf_supp, greyTriangle259_def, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hf_1, hf_4, hf_8]
      field_simp [ne_of_gt hrpos]; dsimp [r]; linarith
    let z : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
      ⟨f, realization_mem_of_finsupp hf_nn hf_sum
        (cp2NineSubdiv.isRelLowerSet_faces.mem_of_le
          (facet_B14Prime_mem_cp2NineSubdiv {.orig 4, .orig 1, .orig 7, .orig 8}
            (by rw [B14PrimeFacets_def]; simp))
          greyTriangle259_subset_facet1478 ⟨.orig 1, by rw [greyTriangle259_def]; simp⟩) hf_supp⟩
    have hz_min : min (z.1 (.orig 1)) (min (z.1 (.orig 4)) (z.1 (.orig 8))) = 0 := by
      change min (f (.orig 1)) (min (f (.orig 4)) (f (.orig 8))) = 0; rw [hf_1, hf_4, hf_8]
      have hnn1 : 0 ≤ (y.1 (.orig 1) - m) / r := div_nonneg (by linarith) (le_of_lt hrpos)
      have hnn4 : 0 ≤ (y.1 (.orig 4) - m) / r := div_nonneg (by linarith) (le_of_lt hrpos)
      have hnn8 : 0 ≤ (y.1 (.orig 8) - m) / r := div_nonneg (by linarith) (le_of_lt hrpos)
      rcases min_choice (y.1 (.orig 1)) (min (y.1 (.orig 4)) (y.1 (.orig 8))) with h1 | h48
      · rw [show y.1 (.orig 1) = m from h1.symm, sub_self, zero_div, min_eq_left (le_min hnn4 hnn8)]
      · rcases min_choice (y.1 (.orig 4)) (y.1 (.orig 8)) with h4 | h8
        · rw [show y.1 (.orig 4) = m by linarith, sub_self, zero_div, min_eq_left hnn8,
            min_eq_right hnn1]
        · rw [show y.1 (.orig 8) = m by linarith, sub_self, zero_div, min_eq_right hnn4,
            min_eq_right hnn1]
    obtain ⟨u, hu⟩ := bigonLoopY14_half_surj_bdry hf_supp hz_min
    refine ⟨⟨r, le_of_lt hrpos, by dsimp [r]; linarith⟩, u, Subtype.ext <| Finsupp.ext fun v ↦ ?_⟩
    rw [greyConvex_apply, hu]
    by_cases hv : v ∈ greyTriangle259
    · rw [greyTriangle259_def] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        (change (1 - r) * bary259.1 _ + r * f _ = _
         rw [bary259_val]; simp [f]; field_simp [ne_of_gt hrpos]; dsimp [r]; ring)
    · rw [Finsupp.notMem_support_iff.1 fun h ↦ hv (hsub h),
        Finsupp.notMem_support_iff.1 fun h ↦ hv (bary259_support_subset h),
        Finsupp.notMem_support_iff.1 fun h ↦ hv (hf_supp h)]; ring

/-! ### 3. Covering and Gluing Intersection of $Y_{14}$ and $T(Y_{14})$ -/

private lemma bigonLoopY14_eq_diskDLPlus {τ : Set.Icc (0 : ℝ) 1} (hτ : τ.1 < 1 / 2) (u : Circle) :
    (bigonLoopY14 τ u).1 =
      (diskDLPlus (⟨1 - τ.1, by linarith [τ.2.2], by linarith [τ.2.1]⟩, u)).1 := by
  rw [diskDLPlus_apply, diskHalfPlus_apply, ite_eq_right (by dsimp only; linarith)]
  exact congrArg (fun t ↦ (bigonLoopY14 t u).1) (Subtype.ext <| by
    rw [diskHalfT2_val, ite_eq_left rfl, max_eq_right (by dsimp only; linarith)]; dsimp only; ring)
private lemma bigonLoopY14_eq_diskDUPlus {τ : Set.Icc (0 : ℝ) 1} (hτ : 1 / 2 < τ.1) (u : Circle) :
    (bigonLoopY14 τ u).1 = (diskDUPlus (τ, u)).1 := by
  rw [diskDUPlus_apply, diskHalfPlus_apply, ite_eq_right (by linarith)]
  exact congrArg (fun t ↦ (bigonLoopY14 t u).1) (Subtype.ext <| by
    rw [diskHalfT2_val]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_right (le_of_lt hτ)).symm)
private lemma B14DoublePrimeSet_subset_Y14_union :
    B14DoublePrimeSet ⊆ Y14 ∪ subdivRealT '' Y14 := by
  intro x hx
  have hm0 : 0 ≤ x.1 .mid14 :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv x .mid14
  have hsum_x : ∑ v ∈ x.1.support, x.1 v = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv x
  have hm1 : x.1 .mid14 ≤ 1 := by
    by_cases hm : .mid14 ∈ x.1.support
    · rw [← hsum_x]
      exact Finset.single_le_sum (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg _ x v) hm
    · rw [Finsupp.notMem_support_iff.1 hm]; exact zero_le_one
  by_cases hmeq : x.1 .mid14 = 1
  · left
    have hxmid : x = vertexMid14 := by
      have hm_in : .mid14 ∈ x.1.support := Finsupp.mem_support_iff.2 (by linarith)
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        AbstractSimplicialComplex.Realization.nonneg _ x v).1
          (show ∑ v ∈ x.1.support.erase .mid14, x.1 v = 0 by
            linarith [Finset.add_sum_erase x.1.support (fun v ↦ x.1 v) hm_in])
      apply Subtype.ext; ext v
      rw [vertexMid14_def, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
      by_cases hv : .mid14 = v
      · subst hv; simp [hmeq]
      · simp only [hv, ↓reduceIte]
        by_cases hvs : v ∈ x.1.support
        · exact hz v (Finset.mem_erase.2 ⟨Ne.symm hv, hvs⟩)
        · exact Finsupp.notMem_support_iff.1 hvs
    rw [hxmid]
    have h0 := coneMid14_diskDLPlus_mem_Y14 ⟨0, le_rfl, zero_le_one⟩ ⟨0, le_rfl, zero_le_one⟩ 1
    rwa [coneMid14_zero] at h0
  · have hspos : 0 < 1 - x.1 .mid14 := lt_of_le_of_ne (by linarith) (fun h ↦ hmeq (by linarith))
    set s : ℝ := 1 - x.1 .mid14
    obtain ⟨_, τ, hτ, hsub⟩ := hx
    let f : CP2SubdivVertex →₀ ℝ := (1 / s) • (x.1 - x.1 .mid14 • Finsupp.single .mid14 1)
    have hf_apply (v : CP2SubdivVertex) : f v = if v = .mid14 then 0 else x.1 v / s := by
      by_cases hvm : v = .mid14
      · subst hvm; simp [f]
      · simp only [f, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
          Finsupp.single_apply, Ne.symm hvm, hvm, ↓reduceIte, mul_zero, sub_zero, smul_eq_mul]; ring
    have hsub_x : f.support ⊆ x.1.support.erase .mid14 := fun v hv ↦ by
      rw [Finsupp.mem_support_iff, hf_apply] at hv
      by_cases hvm : v = .mid14
      · simp [hvm] at hv
      · simp only [hvm, ↓reduceIte] at hv
        exact Finset.mem_erase.2 ⟨hvm, Finsupp.mem_support_iff.2 fun h0 ↦ by simp [h0] at hv⟩
    have hf_supp : f.support ⊆ τ.erase .mid14 := hsub_x.trans (Finset.erase_subset_erase _ hsub)
    have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
      rw [hf_apply]; split_ifs
      · exact le_rfl
      · exact div_nonneg (AbstractSimplicialComplex.Realization.nonneg _ x v) (le_of_lt hspos)
    have hf_sum : ∑ v ∈ f.support, f v = 1 := by
      rw [finsupp_sum_eq_of_subset hsub_x,
        Finset.sum_congr rfl fun v hv ↦ by rw [hf_apply, ite_eq_right (Finset.mem_erase.1 hv).1],
        ← Finset.sum_div]
      have htot : ∑ v ∈ x.1.support.erase .mid14, x.1 v = s := by
        by_cases hmid : .mid14 ∈ x.1.support
        · linarith [Finset.add_sum_erase x.1.support (fun v ↦ x.1 v) hmid]
        · rw [Finset.erase_eq_of_notMem hmid, hsum_x]; dsimp [s]
          rw [Finsupp.notMem_support_iff.1 hmid]; ring
      rw [htot, div_self (ne_of_gt hspos)]
    have hf_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h0 ↦ by
      rw [h0, Finsupp.support_zero, Finset.sum_empty] at hf_sum; linarith
    let y : B14DoublePrimeSet :=
      ⟨⟨f, realization_mem_of_finsupp hf_nn hf_sum (facet_B14DoublePrime_mem_cp2NineSubdiv τ hτ)
          (hf_supp.trans (Finset.erase_subset _ _))⟩,
       ⟨hf_ne, τ, hτ, hf_supp.trans (Finset.erase_subset _ _)⟩⟩
    let sIcc : Set.Icc (0 : ℝ) 1 := ⟨s, le_of_lt hspos, by dsimp [s]; linarith⟩
    have hx_cone : x = (coneMid14 sIcc y).1 := by
      apply Subtype.ext; ext v; rw [coneMid14_val]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vertexMid14_def, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
      change x.1 v = (1 - s) * (if .mid14 = v then 1 else 0) + s * f v
      rw [hf_apply]; by_cases hvm : v = .mid14
      · subst hvm; simp [s]
      · simp only [Ne.symm hvm, hvm, ↓reduceIte, mul_zero, zero_add,
          mul_div_cancel₀ _ (ne_of_gt hspos)]
    have hy_in_disc (z : B14DoublePrimeSet) (hz : z.1 ∈ greyTriangle259Set) :
        (coneMid14 sIcc z).1 ∈ Y14 := by
      obtain ⟨r, u, hru⟩ := greyTriangle259Set_subset_range_greyConvex hz
      rw [show z = diskDLPlus (⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u) from
        Subtype.ext ((greyConvex_eq_diskDLPlus r u).trans hru).symm]
      exact coneMid14_diskDLPlus_mem_Y14 sIcc _ u
    by_cases hyP : y.1 ∈ B14PrimeSet
    · rcases mem_grey_or_T_grey_of_mem_inf hyP y.2 with hg | hTg
      · left; rw [hx_cone]; exact hy_in_disc y hg
      · right; refine ⟨subdivRealT x, ?_, subdivRealT_involutive x⟩
        rw [hx_cone, subdivRealT_coneMid14]; exact hy_in_disc ⟨subdivRealT y.1, _⟩ hTg
    · have hy7 : y.1 ∈ B147Set := by
        rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
        refine ⟨hf_ne, τ.erase .mid14, ?_, hf_supp⟩
        rw [B14DoublePrimeFacets_def] at hτ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
        rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals
          first
          | (rw [B147Triangles_def]; decide)
          | (exfalso; exact hyP ⟨hf_ne, {.orig 4, .orig 1, .orig 7, .orig 8},
              by rw [B14PrimeFacets_def]; simp, hf_supp.trans (by decide)⟩)
          | (exfalso; exact hyP ⟨hf_ne, {.orig 2, .orig 5, .orig 7, .orig 8},
              by rw [B14PrimeFacets_def]; simp, hf_supp.trans (by decide)⟩)
      obtain ⟨τ₀, u₀, hbg | hbg⟩ := b147Set_eq_bigonLoopY14_or_T hy7
      · have hτ₀ : τ₀.1 < 1 / 2 := lt_of_not_ge fun h ↦
          hyP (hbg ▸ bigonLoopY14_mem_B14PrimeSet h u₀)
        left; rw [hx_cone, show y = diskDLPlus _ from Subtype.ext (hbg.trans
          (bigonLoopY14_eq_diskDLPlus hτ₀ u₀))]; exact coneMid14_diskDLPlus_mem_Y14 sIcc _ u₀
      · have hτ₀ : τ₀.1 < 1 / 2 := lt_of_not_ge fun h ↦
          hyP (hbg.symm ▸ subdivRealT_mem_B14PrimeSet (bigonLoopY14_mem_B14PrimeSet h u₀))
        right; refine ⟨subdivRealT x, ?_, subdivRealT_involutive x⟩
        rw [hx_cone, subdivRealT_coneMid14,
          show (⟨subdivRealT y.1, subdivRealT_mem_B14DoublePrimeSet y.2⟩ : B14DoublePrimeSet) =
            diskDLPlus _ from Subtype.ext (by dsimp only; rw [hbg, subdivRealT_involutive,
              bigonLoopY14_eq_diskDLPlus hτ₀ u₀])]
        exact coneMid14_diskDLPlus_mem_Y14 sIcc _ u₀
private lemma primeScale_eq_zero_mem_grey_or_B147 (y : B14PrimeSet) (hy0 : primeScale y = 0) :
    y.1 ∈ B14DoublePrimeSet ∨ y.1 ∈ B147Set := by
  obtain ⟨hne, τ, hτ, hsub⟩ := y.2
  have hnn (v : CP2SubdivVertex) : 0 ≤ y.1.1 v :=
    AbstractSimplicialComplex.Realization.nonneg cp2NineSubdiv y.1 v
  have hsub6 : y.1.1.support ⊆ {.orig 4, .orig 1, .orig 2, .orig 5, .orig 7, .orig 8} :=
    hsub.trans (by
      rw [B14PrimeFacets_def] at hτ; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl <;> decide)
  have htot : (invJoinB14Prime y).1.2.2 + (y.1.1 (.orig 7) + y.1.1 (.orig 8)) = 1 := by
    have hsum : ∑ v ∈ y.1.1.support, y.1.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y.1
    rw [finsupp_sum_eq_of_subset hsub6] at hsum
    repeat (rw [Finset.sum_insert (by decide)] at hsum)
    rw [Finset.sum_singleton] at hsum; rw [invJoinB14Prime_val]; linarith
  rw [primeScale_def] at hy0
  rcases min_choice ((invJoinB14Prime y).1.2.2 - (2 / 3 : ℝ) * |(invJoinB14Prime y).1.1|)
      (1 - (invJoinB14Prime y).1.2.2 - |(invJoinB14Prime y).1.2.1|) with hp0 | he0
  · rw [hp0, invJoinB14Prime_val] at hy0; dsimp only at hy0
    by_cases hp : -(3 / 2 : ℝ) * y.1.1 (.orig 4) - (1 / 2 : ℝ) * y.1.1 (.orig 1) +
        (1 / 2 : ℝ) * y.1.1 (.orig 2) + (3 / 2 : ℝ) * y.1.1 (.orig 5) ≤ 0
    · rw [abs_of_nonpos hp] at hy0
      right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
      refine ⟨hne, {.orig 4, .orig 7, .orig 8}, by rw [B147Triangles_def]; decide, fun v hv ↦ ?_⟩
      have hm := hsub6 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | decide
        | exact False.elim ((Finsupp.mem_support_iff.1 hv)
            (by linarith [hnn (.orig 1), hnn (.orig 2), hnn (.orig 5)]))
    · push Not at hp; rw [abs_of_pos hp] at hy0
      right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
      refine ⟨hne, {.orig 5, .orig 7, .orig 8}, by rw [B147Triangles_def]; decide, fun v hv ↦ ?_⟩
      have hm := hsub6 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | decide
        | exact False.elim ((Finsupp.mem_support_iff.1 hv)
            (by linarith [hnn (.orig 4), hnn (.orig 1), hnn (.orig 2)]))
  · rw [he0] at hy0; rw [invJoinB14Prime_val] at hy0 htot; dsimp only at hy0 htot
    by_cases he : -y.1.1 (.orig 7) + y.1.1 (.orig 8) ≤ 0
    · rw [abs_of_nonpos he] at hy0
      have hsube : y.1.1.support ⊆ τ.erase (.orig 8) := fun v hv ↦
        Finset.mem_erase.2 ⟨fun h8 ↦ Finsupp.mem_support_iff.1 hv (h8 ▸ by linarith), hsub hv⟩
      rw [B14PrimeFacets_def] at hτ; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl
      · right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
        exact ⟨hne, {.orig 1, .orig 4, .orig 7}, by rw [B147Triangles_def]; decide,
          hsube.trans (by decide)⟩
      · right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
        exact ⟨hne, {.orig 1, .orig 2, .orig 7}, by rw [B147Triangles_def]; decide,
          hsube.trans (by decide)⟩
      · left; exact ⟨hne, {.mid14, .orig 2, .orig 5, .orig 7},
          by rw [B14DoublePrimeFacets_def]; simp, hsube.trans (by decide)⟩
    · push Not at he; rw [abs_of_pos he] at hy0
      have hsube : y.1.1.support ⊆ τ.erase (.orig 7) := fun v hv ↦
        Finset.mem_erase.2 ⟨fun h7 ↦ Finsupp.mem_support_iff.1 hv (h7 ▸ by linarith), hsub hv⟩
      rw [B14PrimeFacets_def] at hτ; simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl
      · left; exact ⟨hne, {.mid14, .orig 1, .orig 4, .orig 8},
          by rw [B14DoublePrimeFacets_def]; simp, hsube.trans (by decide)⟩
      · right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
        exact ⟨hne, {.orig 1, .orig 2, .orig 8}, by rw [B147Triangles_def]; decide,
          hsube.trans (by decide)⟩
      · right; rw [mem_B147Set_iff, B147_eq_ofFacets, mem_ofFacetsFinset_iff]
        exact ⟨hne, {.orig 2, .orig 5, .orig 8}, by rw [B147Triangles_def]; decide,
          hsube.trans (by decide)⟩
private lemma B14PrimeSet_subset_Y14_union : B14PrimeSet ⊆ Y14 ∪ subdivRealT '' Y14 := by
  intro x hx
  let xp : B14PrimeSet := ⟨x, hx⟩
  set q : PrimeCoords := invJoinB14Prime xp
  have hps_nn : 0 ≤ primeScale xp := primeScale_nonneg xp
  have hps_le1 : primeScale xp ≤ q.1.2.2 - (2 / 3 : ℝ) * |q.1.1| := by
    rw [primeScale_def]; exact min_le_left _ _
  have hps_le2 : primeScale xp ≤ 1 - q.1.2.2 - |q.1.2.1| := by
    rw [primeScale_def]; exact min_le_right _ _
  have hps_le : primeScale xp ≤ 1 / 2 := by linarith [abs_nonneg q.1.1, abs_nonneg q.1.2.1]
  by_cases hps_half : primeScale xp = 1 / 2
  · left
    have hq0 : q.1 = (0, 0, 1 / 2) := by
      have ha1 : |q.1.1| = 0 := le_antisymm (by linarith [abs_nonneg q.1.2.1]) (abs_nonneg _)
      have ha2 : |q.1.2.1| = 0 := le_antisymm (by linarith [abs_nonneg q.1.1]) (abs_nonneg _)
      ext <;> dsimp only <;> [exact abs_eq_zero.1 ha1; exact abs_eq_zero.1 ha2; linarith]
    have hx_eq : x = bary2389 := by
      have hi : invJoinB14Prime (coneB14Prime ⟨0, le_rfl, zero_le_one⟩ xp) =
        invJoinB14Prime xp := by
        apply Subtype.ext; rw [invJoinB14Prime_coneB14Prime_val]; change _ = q.1
        rw [hq0]; ext <;> norm_num
      have hj := congrArg joinB14Prime hi
      rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime, coneB14Prime_zero] at hj
      exact (congrArg Subtype.val hj).symm
    rw [hx_eq]
    have h0 := coneB14Prime_diskDUPlus_mem_Y14 ⟨0, le_rfl, zero_le_one⟩ ⟨0, le_rfl, zero_le_one⟩ 1
    rwa [coneB14Prime_zero] at h0
  · have hspos : 0 < 1 - 2 * primeScale xp :=
      lt_of_le_of_ne (by linarith) (fun h ↦ hps_half (by linarith))
    set s : ℝ := 1 - 2 * primeScale xp
    let p' : ℝ := q.1.1 / s; let e' : ℝ := q.1.2.1 / s; let μ' : ℝ := 1 / 2 + (q.1.2.2 - 1 / 2) / s
    have hp'_bound : |p'| ≤ (3 / 2 : ℝ) * μ' := by
      dsimp [p', μ']; rw [abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
      have : (3 / 2 : ℝ) * (1 / 2 + (q.1.2.2 - 1 / 2) / s) * s =
          (3 / 2 : ℝ) * (s / 2 + q.1.2.2 - 1 / 2) := by field_simp [ne_of_gt hspos]; ring
      rw [this]; dsimp [s]; linarith
    have he'_bound : |e'| ≤ 1 - μ' := by
      dsimp [e', μ']; rw [abs_div, abs_of_pos hspos, div_le_iff₀ hspos]
      have : (1 - (1 / 2 + (q.1.2.2 - 1 / 2) / s)) * s = s / 2 - (q.1.2.2 - 1 / 2) := by
        field_simp [ne_of_gt hspos]; ring
      rw [this]; dsimp [s]; linarith
    let y : B14PrimeSet := joinB14Prime ⟨(p', e', μ'),
      ⟨by linarith [abs_nonneg p'], by linarith [abs_nonneg e'], hp'_bound, he'_bound⟩⟩
    let sIcc : Set.Icc (0 : ℝ) 1 := ⟨s, le_of_lt hspos, by dsimp [s]; linarith⟩
    have hx_cone : xp = coneB14Prime sIcc y := by
      have hi : invJoinB14Prime (coneB14Prime sIcc y) = invJoinB14Prime xp := by
        apply Subtype.ext; rw [invJoinB14Prime_coneB14Prime_val, invJoinB14Prime_joinB14Prime]
        ext <;> dsimp only [sIcc, p', e', μ']
        · exact mul_div_cancel₀ _ (ne_of_gt hspos)
        · exact mul_div_cancel₀ _ (ne_of_gt hspos)
        · field_simp [ne_of_gt hspos]; ring
      have hj := congrArg joinB14Prime hi
      rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime] at hj; exact hj.symm
    have hy_ps0 : primeScale y = 0 := by
      have h1 := primeScale_coneB14Prime sIcc y; rw [← hx_cone] at h1
      exact (mul_eq_zero.1 (show s * primeScale y =
        0 by dsimp [sIcc, s] at h1; linarith)).resolve_left
        (ne_of_gt hspos)
    have hy_in_disc (z : B14PrimeSet) (hz : z.1 ∈ greyTriangle259Set) :
        (coneB14Prime sIcc z).1 ∈ Y14 := by
      obtain ⟨r, u, hru⟩ := greyTriangle259Set_subset_range_greyConvex hz
      rw [show z = diskDUPlus (⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u) from
        Subtype.ext ((greyConvex_eq_diskDUPlus r u).trans hru).symm]
      exact coneB14Prime_diskDUPlus_mem_Y14 sIcc _ u
    by_cases hyDP : y.1 ∈ B14DoublePrimeSet
    · rcases mem_grey_or_T_grey_of_mem_inf y.2 hyDP with hg | hTg
      · left; change xp.1 ∈ Y14; rw [hx_cone]; exact hy_in_disc y hg
      · right; refine ⟨subdivRealT x, ?_, subdivRealT_involutive x⟩
        change subdivRealT xp.1 ∈ Y14; rw [hx_cone, subdivRealT_coneB14Prime]
        exact hy_in_disc ⟨subdivRealT y.1, _⟩ hTg
    · have hy7 : y.1 ∈ B147Set := (primeScale_eq_zero_mem_grey_or_B147 y hy_ps0).resolve_left hyDP
      obtain ⟨τ₀, u₀, hbg | hbg⟩ := b147Set_eq_bigonLoopY14_or_T hy7
      · have hτ₀ : 1 / 2 < τ₀.1 := lt_of_not_ge fun h ↦
          hyDP (hbg ▸ bigonLoopY14_mem_B14DoublePrimeSet h u₀)
        left; change xp.1 ∈ Y14
        rw [hx_cone, show y = diskDUPlus (τ₀, u₀) from
          Subtype.ext (hbg.trans (bigonLoopY14_eq_diskDUPlus hτ₀ u₀))]
        exact coneB14Prime_diskDUPlus_mem_Y14 sIcc τ₀ u₀
      · have hτ₀ : 1 / 2 < τ₀.1 := lt_of_not_ge fun h ↦
          hyDP (hbg.symm ▸ subdivRealT_mem_B14DoublePrimeSet
            (bigonLoopY14_mem_B14DoublePrimeSet h u₀))
        right; refine ⟨subdivRealT x, ?_, subdivRealT_involutive x⟩
        change subdivRealT xp.1 ∈ Y14
        rw [hx_cone, subdivRealT_coneB14Prime,
          show (⟨subdivRealT y.1, subdivRealT_mem_B14PrimeSet y.2⟩ : B14PrimeSet) =
            diskDUPlus (τ₀, u₀) from Subtype.ext (by dsimp only; rw [hbg, subdivRealT_involutive,
              bigonLoopY14_eq_diskDUPlus hτ₀ u₀])]
        exact coneB14Prime_diskDUPlus_mem_Y14 sIcc τ₀ u₀

/-- The half-ball $Y_{14}$ and its $T$-image cover $B_{14}$. -/
theorem Y14_union_subdivRealT : Y14 ∪ subdivRealT '' Y14 = B14Set := by
  refine Subset.antisymm (union_subset Y14_subset_B14Set fun _ ⟨_, hx, h⟩ ↦
    h ▸ subdivRealT_mem_B14Set (Y14_subset_B14Set hx)) ?_
  rw [b14Set_eq_union]
  exact union_subset B14PrimeSet_subset_Y14_union B14DoublePrimeSet_subset_Y14_union
private lemma bigonLoopY14_subdivRealT_ne {τ₁ τ₂ : Set.Icc (0 : ℝ) 1}
    (h10 : 0 < τ₁.1) (h11 : τ₁.1 < 1) (h20 : 0 < τ₂.1) (h21 : τ₂.1 < 1) (u₁ u₂ : Circle) :
    subdivRealT (bigonLoopY14 τ₁ u₁).1 ≠ (bigonLoopY14 τ₂ u₂).1 := by
  intro heq
  have h147_eq : (h147 ⟨subdivRealT (bigonLoopY14 τ₁ u₁).1,
      subdivRealT_mem_B147Set (bigonLoopY14 τ₁ u₁).2⟩ : ComplexProjectiveSpace 2) =
      (h147 (bigonLoopY14 τ₂ u₂) : ComplexProjectiveSpace 2) :=
    congrArg (fun p : B147Set ↦ (h147 p : ComplexProjectiveSpace 2)) (Subtype.ext heq)
  rw [h147_subdivRealT (bigonLoopY14 τ₁ u₁).2, h147_bigonLoopY14, h147_bigonLoopY14,
    tauComplex_affineParam] at h147_eq
  have he1 : (Real.pi * bigonS τ₁ u₁) * Complex.I =
      ((Real.pi * bigonS τ₁ u₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have he2 : (Real.pi * bigonS τ₂ u₂) * Complex.I =
      ((Real.pi * bigonS τ₂ u₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hr1 : (starRingEnd ℂ (Complex.exp ((Real.pi * bigonS τ₁ u₁ : ℝ) * Complex.I))).im =
      (Complex.exp ((Real.pi * bigonS τ₂ u₂ : ℝ) * Complex.I)).im := by
    simpa [he1, he2] using congrArg (fun p ↦ (ratio 0 1 p).im) h147_eq
  rw [Complex.conj_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at hr1
  have hs10 : 0 < bigonS τ₁ u₁ := by rw [← bigonS_zero u₁]; exact bigonS_strictMono u₁ h10
  have hs11 : bigonS τ₁ u₁ < 1 := by rw [← bigonS_one u₁]; exact bigonS_strictMono u₁ h11
  have hs20 : 0 < bigonS τ₂ u₂ := by rw [← bigonS_zero u₂]; exact bigonS_strictMono u₂ h20
  have hs21 : bigonS τ₂ u₂ < 1 := by rw [← bigonS_one u₂]; exact bigonS_strictMono u₂ h21
  have hsin1 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs10) (by nlinarith [Real.pi_pos])
  have hsin2 := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs20) (by nlinarith [Real.pi_pos])
  linarith
private lemma diskHalfPlus_subdivRealT_ne (flip : Bool) {r₁ r₂ : Set.Icc (0 : ℝ) 1}
    (hr₁ : r₁.1 < 1) (hr₂ : r₂.1 < 1) (u₁ u₂ : Circle) :
    subdivRealT (diskHalfPlus flip (r₁, u₁)) ≠ diskHalfPlus flip (r₂, u₂) := by
  intro heq
  have hgt_bounds {r : Set.Icc (0 : ℝ) 1} (h1 : ¬(r.1 ≤ 1 / 2)) (h2 : r.1 < 1) (u : Circle) :
      0 < (diskHalfT2 flip (r, u)).1 ∧ (diskHalfT2 flip (r, u)).1 < 1 := by
    push Not at h1; rw [diskHalfT2_val, max_eq_right (le_of_lt h1)]
    cases flip <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith
  have hmixed {rₐ r_b : Set.Icc (0 : ℝ) 1} (ha : rₐ.1 ≤ 1 / 2)
      (hb1 : ¬(r_b.1 ≤ 1 / 2)) (hb2 : r_b.1 < 1) (uₐ u_b : Circle)
      (h : subdivRealT (diskHalfPlus flip (rₐ, uₐ)) = diskHalfPlus flip (r_b, u_b)) : False := by
    rw [diskHalfPlus_apply, ite_eq_left ha, diskHalfPlus_apply, ite_eq_right hb1] at h
    have hmem : greyConvex (diskHalfT1 (rₐ, uₐ)) uₐ ∈ B147Set := by
      have h1 := subdivRealT_mem_B147Set (bigonLoopY14 (diskHalfT2 flip (r_b, u_b)) u_b).2
      rwa [← h, subdivRealT_involutive] at h1
    have ht1 : (diskHalfT1 (rₐ, uₐ)).1 = 1 := greyConvex_eq_bigonLoop_of_mem_B147 hmem
    have hgy : greyConvex (diskHalfT1 (rₐ, uₐ)) uₐ = (bigonLoopY14 halfUnitIcc uₐ).1 := by
      apply Subtype.ext; ext v; rw [greyConvex_apply, ht1]; ring
    rw [hgy] at h; obtain ⟨hb0, hb1'⟩ := hgt_bounds hb1 hb2 u_b
    exact bigonLoopY14_subdivRealT_ne (by rw [halfUnitIcc_val]; norm_num)
      (by rw [halfUnitIcc_val]; norm_num) hb0 hb1' uₐ u_b h
  by_cases h1 : r₁.1 ≤ 1 / 2 <;> by_cases h2 : r₂.1 ≤ 1 / 2
  · rw [diskHalfPlus_apply, ite_eq_left h1, diskHalfPlus_apply, ite_eq_left h2] at heq
    obtain ⟨v, hv⟩ := (AbstractSimplicialComplex.support_mem cp2NineSubdiv
      (greyConvex (diskHalfT1 (r₂, u₂)) u₂)).1
    have hv1 : v ∈ greyTriangle259 := greyConvex_support_subset _ u₂ hv
    have hv2 : v ∈ greyTriangle259.image subdivPermT := by
      rw [← heq, subdivRealT_support] at hv
      exact Finset.image_subset_image (greyConvex_support_subset _ u₁) hv
    rw [greyTriangle259_def] at hv1 hv2
    exact Finset.disjoint_left.1 (by decide : Disjoint ({.orig 1, .orig 4, .orig 8} :
      Finset CP2SubdivVertex) (({.orig 1, .orig 4, .orig 8} :
      Finset CP2SubdivVertex).image subdivPermT)) hv1 hv2
  · exact hmixed h1 h2 hr₂ u₁ u₂ heq
  · exact hmixed h2 h1 hr₁ u₂ u₁ (by rw [← heq, subdivRealT_involutive])
  · rw [diskHalfPlus_apply, ite_eq_right h1, diskHalfPlus_apply, ite_eq_right h2] at heq
    obtain ⟨h1a, h1b⟩ := hgt_bounds h1 hr₁ u₁; obtain ⟨h2a, h2b⟩ := hgt_bounds h2 hr₂ u₂
    exact bigonLoopY14_subdivRealT_ne h1a h1b h2a h2b u₁ u₂ heq
private lemma pos_of_convex {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) :
    0 < (1 - r) * t + r := by
  by_cases hr : r = 1
  · rw [hr]; norm_num
  · have : 0 < 1 - r := lt_of_le_of_ne (sub_nonneg.2 hr1) (fun h ↦ hr (by linarith)); nlinarith
private lemma y14UpperPolar_subdivRealT_ne {τ₁ τ₂ r₁ r₂ : Set.Icc (0 : ℝ) 1}
    (h1a : 1 / 2 ≤ τ₁.1) (h1b : τ₁.1 < 1) (h2a : 1 / 2 ≤ τ₂.1) (h2b : τ₂.1 < 1)
    (u₁ u₂ : Circle) :
    subdivRealT (y14UpperPolar τ₁ r₁ u₁).1 ≠ (y14UpperPolar τ₂ r₂ u₂).1 := by
  intro heq
  let s₁ : ℝ := (1 - r₁.1) * (2 - 2 * τ₁.1) + r₁.1
  let s₂ : ℝ := (1 - r₂.1) * (2 - 2 * τ₂.1) + r₂.1
  have hs : s₁ = s₂ := by
    have hp1 := primeScale_y14UpperPolar τ₁ r₁ u₁; have hp2 := primeScale_y14UpperPolar τ₂ r₂ u₂
    have hps_T := primeScale_subdivRealT ⟨(y14UpperPolar τ₁ r₁ u₁).1, by
      rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩
    have hsub : (⟨subdivRealT (y14UpperPolar τ₁ r₁ u₁).1,
        subdivRealT_mem_B14PrimeSet (by rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2)⟩ :
        B14PrimeSet) = ⟨(y14UpperPolar τ₂ r₂ u₂).1, by
          rw [y14UpperPolar_val]; exact (coneB14Prime _ _).2⟩ := Subtype.ext heq
    rw [hsub] at hps_T; rw [max_eq_right h1a] at hp1; rw [max_eq_right h2a] at hp2
    dsimp only [s₁, s₂]; linarith
  have hs1_pos : 0 < s₁ := pos_of_convex r₁.2.1 r₁.2.2 (by linarith)
  have hs2_ne : s₂ ≠ 0 := by linarith
  let rDU₁ := safeDivUnit (τ₁.1 * r₁.1) s₁ (mul_nonneg (by linarith) r₁.2.1)
    (by dsimp [s₁]; nlinarith [r₁.2.1, r₁.2.2, τ₁.2.2])
  let rDU₂ := safeDivUnit (τ₂.1 * r₂.1) s₂ (mul_nonneg (by linarith) r₂.2.1)
    (by dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2, τ₂.2.2])
  let s₂Icc : Set.Icc (0 : ℝ) 1 := ⟨s₂, by linarith, by dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2]⟩
  have h1_val : subdivRealT (y14UpperPolar τ₁ r₁ u₁).1 =
      (coneB14Prime s₂Icc ⟨subdivRealT (diskDUPlus (rDU₁, u₁)).1,
        subdivRealT_mem_B14PrimeSet (diskDUPlus (rDU₁, u₁)).2⟩).1 := by
    rw [y14UpperPolar_val, subdivRealT_coneB14Prime]
    refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_) (Subtype.ext <|
      congrArg subdivRealT <| congrArg (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ (diskDUPlus p).1)
        (Prod.ext (Subtype.ext ?_) rfl)))
    · dsimp only [s₂Icc]; rw [max_eq_right h1a]; exact hs
    · dsimp only [rDU₁]; rw [safeDivUnit_val, safeDivUnit_val, max_eq_right h1a]
  have h2_val : (y14UpperPolar τ₂ r₂ u₂).1 = (coneB14Prime s₂Icc (diskDUPlus (rDU₂, u₂))).1 := by
    rw [y14UpperPolar_val]
    refine congrArg Subtype.val (congrArg₂ coneB14Prime (Subtype.ext ?_)
      (congrArg diskDUPlus (Prod.ext (Subtype.ext ?_) rfl)))
    · dsimp only [s₂Icc, s₂]; rw [max_eq_right h2a]
    · dsimp only [rDU₂]; rw [safeDivUnit_val, safeDivUnit_val, max_eq_right h2a]
  have hqeq : (invJoinB14Prime (coneB14Prime s₂Icc ⟨subdivRealT (diskDUPlus (rDU₁, u₁)).1,
        subdivRealT_mem_B14PrimeSet (diskDUPlus (rDU₁, u₁)).2⟩)).1 =
      (invJoinB14Prime (coneB14Prime s₂Icc (diskDUPlus (rDU₂, u₂)))).1 :=
    congrArg (fun p ↦ (invJoinB14Prime p).1) (Subtype.ext (h1_val.symm.trans (heq.trans h2_val)))
  rw [invJoinB14Prime_coneB14Prime_val, invJoinB14Prime_coneB14Prime_val] at hqeq
  have hd_sub := congrArg joinB14Prime (Subtype.ext (Prod.ext
      (mul_right_injective₀ hs2_ne (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.1) hqeq))
      (Prod.ext (mul_right_injective₀ hs2_ne (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hqeq))
        (mul_right_injective₀ hs2_ne
          (add_left_cancel (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hqeq))))) :
    invJoinB14Prime ⟨subdivRealT (diskDUPlus (rDU₁, u₁)).1,
      subdivRealT_mem_B14PrimeSet (diskDUPlus (rDU₁, u₁)).2⟩ =
    invJoinB14Prime (diskDUPlus (rDU₂, u₂)))
  rw [joinB14Prime_invJoinB14Prime, joinB14Prime_invJoinB14Prime] at hd_sub
  refine diskHalfPlus_subdivRealT_ne false ?_ ?_ u₁ u₂ (congrArg Subtype.val hd_sub)
  · dsimp only [rDU₁]; rw [safeDivUnit_val, ite_eq_right (ne_of_gt hs1_pos), div_lt_one hs1_pos]
    dsimp [s₁]; nlinarith [r₁.2.1, r₁.2.2]
  · dsimp only [rDU₂]; rw [safeDivUnit_val, ite_eq_right hs2_ne, div_lt_one (by linarith)]
    dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2]
private lemma y14LowerPolar_subdivRealT_ne {τ₁ τ₂ r₁ r₂ : Set.Icc (0 : ℝ) 1}
    (h1a : 0 < τ₁.1) (h1b : τ₁.1 ≤ 1 / 2) (h2a : 0 < τ₂.1) (h2b : τ₂.1 ≤ 1 / 2)
    (u₁ u₂ : Circle) :
    subdivRealT (y14LowerPolar τ₁ r₁ u₁).1 ≠ (y14LowerPolar τ₂ r₂ u₂).1 := by
  intro heq
  let s₁ : ℝ := (1 - r₁.1) * (2 * τ₁.1) + r₁.1
  let s₂ : ℝ := (1 - r₂.1) * (2 * τ₂.1) + r₂.1
  have hs : s₁ = s₂ := by
    have hm1 := @y14LowerPolar_apply_mid14 τ₁ r₁ h1b u₁
    have hm2 := @y14LowerPolar_apply_mid14 τ₂ r₂ h2b u₂
    have hT : (subdivRealT (y14LowerPolar τ₁ r₁ u₁).1).1 .mid14 =
        (y14LowerPolar τ₁ r₁ u₁).1.1 .mid14 := by rw [subdivRealT_apply_coord, subdivPermT_mid14]
    rw [heq] at hT; dsimp only [s₁, s₂]; linarith
  have hs1_pos : 0 < s₁ := pos_of_convex r₁.2.1 r₁.2.2 (by linarith)
  have hs2_ne : s₂ ≠ 0 := by linarith
  let rDL₁ := safeDivUnit ((1 - τ₁.1) * r₁.1) s₁ (mul_nonneg (by linarith) r₁.2.1)
    (by dsimp [s₁]; nlinarith [r₁.2.1, r₁.2.2, τ₁.2.1])
  let rDL₂ := safeDivUnit ((1 - τ₂.1) * r₂.1) s₂ (mul_nonneg (by linarith) r₂.2.1)
    (by dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2, τ₂.2.1])
  let s₂Icc : Set.Icc (0 : ℝ) 1 := ⟨s₂, by linarith, by dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2]⟩
  have h1_val : subdivRealT (y14LowerPolar τ₁ r₁ u₁).1 =
      (coneMid14 s₂Icc ⟨subdivRealT (diskDLPlus (rDL₁, u₁)).1,
        subdivRealT_mem_B14DoublePrimeSet (diskDLPlus (rDL₁, u₁)).2⟩).1 := by
    rw [y14LowerPolar_val, subdivRealT_coneMid14]
    refine congrArg Subtype.val (congrArg₂ coneMid14 (Subtype.ext ?_) (Subtype.ext <|
      congrArg subdivRealT <| congrArg (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ (diskDLPlus p).1)
        (Prod.ext (Subtype.ext ?_) rfl)))
    · dsimp only [s₂Icc]; rw [min_eq_right h1b]; exact hs
    · dsimp only [rDL₁]; rw [safeDivUnit_val, safeDivUnit_val, min_eq_right h1b]
  have h2_val : (y14LowerPolar τ₂ r₂ u₂).1 = (coneMid14 s₂Icc (diskDLPlus (rDL₂, u₂))).1 := by
    rw [y14LowerPolar_val]
    refine congrArg Subtype.val (congrArg₂ coneMid14 (Subtype.ext ?_)
      (congrArg diskDLPlus (Prod.ext (Subtype.ext ?_) rfl)))
    · dsimp only [s₂Icc, s₂]; rw [min_eq_right h2b]
    · dsimp only [rDL₂]; rw [safeDivUnit_val, safeDivUnit_val, min_eq_right h2b]
  have hval := congrArg (fun z : AbstractSimplicialComplex.Realization cp2NineSubdiv ↦ z.1)
    (h1_val.symm.trans (heq.trans h2_val))
  rw [coneMid14_val, coneMid14_val] at hval
  refine diskHalfPlus_subdivRealT_ne true ?_ ?_ u₁ u₂
    (Subtype.ext (smul_right_injective _ hs2_ne (add_left_cancel hval)))
  · dsimp only [rDL₁]; rw [safeDivUnit_val, ite_eq_right (ne_of_gt hs1_pos), div_lt_one hs1_pos]
    dsimp [s₁]; nlinarith [r₁.2.1, r₁.2.2]
  · dsimp only [rDL₂]; rw [safeDivUnit_val, ite_eq_right hs2_ne, div_lt_one (by linarith)]
    dsimp [s₂]; nlinarith [r₂.2.1, r₂.2.2]
private lemma y14FoliationMap_subdivRealT_ne
    {τ₁ τ₂ : Set.Icc (0 : ℝ) 1} (h10 : 0 < τ₁.1) (h11 : τ₁.1 < 1)
    (h20 : 0 < τ₂.1) (h21 : τ₂.1 < 1) (w₁ w₂ : Metric.closedBall (0 : ℂ) 1) :
    subdivRealT (y14FoliationMap (τ₁, w₁)).1 ≠ (y14FoliationMap (τ₂, w₂)).1 := by
  intro heq
  have hmixed {τₐ τ_b : Set.Icc (0 : ℝ) 1} {wₐ w_b : Metric.closedBall (0 : ℂ) 1}
      (ha0 : 0 < τₐ.1) (ha1 : τₐ.1 ≤ 1 / 2) (hb1 : ¬(τ_b.1 ≤ 1 / 2)) (hb2 : τ_b.1 < 1)
      (h : subdivRealT (y14FoliationMap (τₐ, wₐ)).1 = (y14FoliationMap (τ_b, w_b)).1) : False := by
    let rₐ : Set.Icc (0 : ℝ) 1 := ⟨‖wₐ.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 wₐ.2⟩
    let r_b : Set.Icc (0 : ℝ) 1 := ⟨‖w_b.1‖, norm_nonneg _, mem_closedBall_zero_iff.1 w_b.2⟩
    let uₐ := unitCircleOfComplex wₐ.1; let u_b := unitCircleOfComplex w_b.1
    have ha_eq : (y14FoliationMap (τₐ, wₐ)).1 = (y14LowerPolar τₐ rₐ uₐ).1 := by
      rw [y14FoliationMap_apply, ite_eq_left ha1]
    have hb_eq : (y14FoliationMap (τ_b, w_b)).1 = (y14UpperPolar τ_b r_b u_b).1 := by
      rw [y14FoliationMap_apply, ite_eq_right hb1]
    have hm : 1 - ((1 - rₐ.1) * (2 * τₐ.1) + rₐ.1) = 0 := by
      have hm1 := @y14LowerPolar_apply_mid14 τₐ rₐ ha1 uₐ
      have hT : (subdivRealT (y14LowerPolar τₐ rₐ uₐ).1).1 .mid14 =
          (y14LowerPolar τₐ rₐ uₐ).1.1 .mid14 := by rw [subdivRealT_apply_coord, subdivPermT_mid14]
      rw [← ha_eq, h, hb_eq, y14UpperPolar_apply_mid14, ha_eq] at hT; linarith
    rcases mul_eq_zero.1 (show (1 - rₐ.1) * (1 - 2 * τₐ.1) = 0 by linarith) with hr1 | hτh
    · have hnormₐ : ‖wₐ.1‖ = 1 := by change rₐ.1 = 1; linarith
      have hb7 : (y14FoliationMap (τ_b, w_b)).1 ∈ B147Set :=
        h ▸ subdivRealT_mem_B147Set ((y14FoliationMap_mem_B147Set_iff (τₐ, wₐ)).2 hnormₐ)
      let vₐ : Circle := ⟨wₐ.1, mem_sphere_zero_iff_norm.2 hnormₐ⟩
      let v_b : Circle := ⟨w_b.1, mem_sphere_zero_iff_norm.2
        ((y14FoliationMap_mem_B147Set_iff (τ_b, w_b)).1 hb7)⟩
      rw [show wₐ = ⟨(vₐ : ℂ), by simp⟩ from Subtype.ext rfl,
        show w_b = ⟨(v_b : ℂ), by simp⟩ from Subtype.ext rfl,
        y14FoliationMap_circle, y14FoliationMap_circle] at h
      push Not at hb1
      exact bigonLoopY14_subdivRealT_ne ha0 (by linarith) (by linarith) hb2 vₐ v_b h
    · rw [ha_eq, hb_eq, y14LowerPolar_eq_y14UpperPolar_of_half (by linarith) uₐ] at h
      push Not at hb1
      exact y14UpperPolar_subdivRealT_ne (by linarith) (by linarith) (by linarith) hb2 uₐ u_b h
  by_cases h1 : τ₁.1 ≤ 1 / 2 <;> by_cases h2 : τ₂.1 ≤ 1 / 2
  · rw [y14FoliationMap_apply, ite_eq_left h1, y14FoliationMap_apply, ite_eq_left h2] at heq
    exact y14LowerPolar_subdivRealT_ne h10 h1 h20 h2 _ _ heq
  · exact hmixed h10 h1 h2 h21 heq
  · exact hmixed h20 h2 h1 h11 (by rw [← heq, subdivRealT_involutive])
  · rw [y14FoliationMap_apply, ite_eq_right h1, y14FoliationMap_apply, ite_eq_right h2] at heq
    push Not at h1 h2
    exact y14UpperPolar_subdivRealT_ne (le_of_lt h1) h11 (le_of_lt h2) h21 _ _ heq

/-- The half-balls $Y_{14}$ and $T(Y_{14})$ meet precisely along $D_{14}' \cup D_{14}''$. -/
theorem Y14_inter_subdivRealT :
    Y14 ∩ subdivRealT '' Y14 = diskD14Prime ∪ diskD14DoublePrime := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨⟨τ₁, w₁⟩, hx1⟩, ⟨y, ⟨⟨τ₂, w₂⟩, hy2⟩, hTy⟩⟩
    change (y14FoliationMap (τ₁, w₁)).1 = x at hx1; change (y14FoliationMap (τ₂, w₂)).1 = y at hy2
    by_cases h10 : τ₁.1 = 0
    · right; exact ⟨w₁, by rwa [show τ₁ = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext h10,
        y14FoliationMap_zero] at hx1⟩
    · by_cases h11 : τ₁.1 = 1
      · left; exact ⟨w₁, by rwa [show τ₁ = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext h11,
          y14FoliationMap_one] at hx1⟩
      · by_cases h20 : τ₂.1 = 0
        · right
          rw [show τ₂ = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext h20,
            y14FoliationMap_zero] at hy2
          exact ⟨⟨starRingEnd ℂ w₂.1, closedBall_conj_mem⟩, by
            rw [← hTy, ← hy2, subdivRealT_diskMapD14DoublePrime]; rfl⟩
        · by_cases h21 : τ₂.1 = 1
          · left
            rw [show τ₂ = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext h21,
              y14FoliationMap_one] at hy2
            exact ⟨⟨starRingEnd ℂ w₂.1, closedBall_conj_mem⟩, by
              rw [← hTy, ← hy2, subdivRealT_diskMapD14Prime]; rfl⟩
          · exact False.elim (y14FoliationMap_subdivRealT_ne
              (lt_of_le_of_ne τ₂.2.1 (Ne.symm h20)) (lt_of_le_of_ne τ₂.2.2 h21)
              (lt_of_le_of_ne τ₁.2.1 (Ne.symm h10)) (lt_of_le_of_ne τ₁.2.2 h11) w₂ w₁
              (by rw [hy2, hTy, hx1]))
  · refine union_subset (fun x hx ↦ ⟨?_, ?_⟩) (fun x hx ↦ ⟨?_, ?_⟩)
    · rcases hx with ⟨w, rfl⟩; exact ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩
    · rw [← subdivRealT_image_diskD14Prime] at hx; rcases hx with ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨(diskMapD14Prime w).1, ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩, rfl⟩
    · rcases hx with ⟨w, rfl⟩; exact ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩
    · rw [← subdivRealT_image_diskD14DoublePrime] at hx; rcases hx with ⟨y, ⟨w, rfl⟩, rfl⟩
      exact ⟨(diskMapD14DoublePrime w).1,
        ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩, rfl⟩

/-- $T(Y_{14})$ equals the closure of $B_{14} \setminus Y_{14}$. -/
theorem subdivRealT_image_Y14_eq_closure : subdivRealT '' Y14 = closure (B14Set \ Y14) := by
  refine Subset.antisymm ?_ (closure_minimal
    (fun x ⟨hxB, hxnot⟩ ↦ (Y14_union_subdivRealT.symm ▸ hxB).resolve_left hxnot)
    ((isCompact_range (continuous_subtype_val.comp y14FoliationMap.continuous)).image
      subdivRealT.continuous).isClosed)
  rintro _ ⟨_, ⟨⟨τ, w⟩, rfl⟩, rfl⟩
  let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨(1 - 1 / ((n : ℝ) + 2)) * τ.1 + (1 / ((n : ℝ) + 2)) * (1 / 2),
     by have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hn]; linarith
        nlinarith [τ.2.1, div_nonneg zero_le_one (le_of_lt hn)],
     by have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hn]; linarith
        nlinarith [τ.2.2, div_nonneg zero_le_one (le_of_lt hn)]⟩
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hseq : Filter.Tendsto seq Filter.atTop (nhds τ) := by
    rw [tendsto_subtype_rng]
    simpa [seq, one_div] using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      (tendsto_const_nhds (x := τ.1))).add (hinv.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
  refine mem_closure_of_tendsto ((subdivRealT.continuous.comp
      (continuous_subtype_val.comp y14FoliationMap.continuous)).continuousAt.tendsto.comp
      (hseq.prodMk_nhds tendsto_const_nhds))
    (Filter.Eventually.of_forall fun n ↦
      ⟨subdivRealT_mem_B14Set (y14FoliationMap _).2, fun hY ↦ ?_⟩)
  have hmem_inter : (y14FoliationMap (seq n, w)).1 ∈ diskD14Prime ∪ diskD14DoublePrime := by
    rw [← Y14_inter_subdivRealT]; exact ⟨⟨(seq n, w), rfl⟩, ⟨_, hY, subdivRealT_involutive _⟩⟩
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn
  have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; linarith
  rcases hmem_inter with ⟨w', hw'⟩ | ⟨w', hw'⟩
  · change (diskMapD14Prime w').1 = _ at hw'; rw [← y14FoliationMap_one w'] at hw'
    have h1 : (1 : ℝ) = (seq n).1 := congrArg (fun p : Set.Icc (0 : ℝ) 1 × _ ↦ p.1.1)
      (y14FoliationMap_injective (Subtype.ext hw'))
    dsimp [seq] at h1; nlinarith [τ.2.2]
  · change (diskMapD14DoublePrime w').1 = _ at hw'; rw [← y14FoliationMap_zero w'] at hw'
    have h0 : (0 : ℝ) = (seq n).1 := congrArg (fun p : Set.Icc (0 : ℝ) 1 × _ ↦ p.1.1)
      (y14FoliationMap_injective (Subtype.ext hw'))
    dsimp [seq] at h0; nlinarith [τ.2.1]

/-! ### 4. The Half-Ball Homeomorphism $h_{Y_{14}} : Y_{14} \simeq_t \Upsilon_{14}$ -/

private lemma upsilon14FoliationHomeomorph_val
    (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
    (upsilon14FoliationHomeomorph q : ComplexProjectiveSpace 2) =
      affineParam 0 ![Complex.exp
        ((((1 - ‖q.2.1‖) * (Real.pi * bigonS q.1 (Circle.exp (-2 * Real.pi / 7))) +
          ‖q.2.1‖ * (Real.pi * bigonS q.1 (unitCircleOfComplex q.2.1))) : ℝ) * Complex.I),
        q.2.1] := rfl
private lemma closedBall_zero_norm_Icc :
    (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
      mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨0, le_rfl, zero_le_one⟩ := by apply Subtype.ext; simp
/-- Explicit homeomorphism $h_{Y_{14}} : Y_{14} \simeq_t \Upsilon_{14}$ matching the foliations. -/
def hY14 : Y14 ≃ₜ upsilon14 := y14FoliationHomeomorph.symm.trans upsilon14FoliationHomeomorph
/-- Formula for `hY14` on foliation coordinates. -/
theorem hY14_y14FoliationMap (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
    hY14 ⟨(y14FoliationMap q).1, ⟨q, rfl⟩⟩ = upsilon14FoliationHomeomorph q := by
  rw [← show y14FoliationHomeomorph q = ⟨(y14FoliationMap q).1, ⟨q, rfl⟩⟩ from
    Subtype.ext (y14FoliationHomeomorph_val q), hY14, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
/-- `[14]` lies in `Y14`. -/
theorem vertexMid14_mem_Y14 : vertexMid14 ∈ Y14 :=
  ⟨(⟨0, le_rfl, zero_le_one⟩, 0), (y14FoliationMap_zero 0).trans (by
    rw [diskMapD14DoublePrime_apply, closedBall_zero_norm_Icc, coneMid14_zero])⟩
/-- `[[23][89]]` lies in `Y14`. -/
theorem bary2389_mem_Y14 : bary2389 ∈ Y14 :=
  ⟨(⟨1, zero_le_one, le_rfl⟩, 0), (y14FoliationMap_one 0).trans (by
    rw [diskMapD14Prime_apply, closedBall_zero_norm_Icc, coneB14Prime_zero])⟩
/-- Action of `hY14` on the disk $D_{14}''$. -/
theorem hY14_diskMapD14DoublePrime (w : Metric.closedBall (0 : ℂ) 1) :
    (hY14 ⟨(diskMapD14DoublePrime w).1,
        ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩⟩ :
      ComplexProjectiveSpace 2) = affineParam 0 ![1, w.1] := by
  let p : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 := (⟨0, le_rfl, zero_le_one⟩, w)
  have heq : (⟨(diskMapD14DoublePrime w).1,
      ⟨p, y14FoliationMap_zero w⟩⟩ : Y14) = ⟨(y14FoliationMap p).1, ⟨p, rfl⟩⟩ :=
    Subtype.ext (y14FoliationMap_zero w).symm
  rw [heq, hY14_y14FoliationMap, upsilon14FoliationHomeomorph_val]
  simp only [p, bigonS_zero, mul_zero, add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
/-- Action of `hY14` on the disk $D_{14}'$. -/
theorem hY14_diskMapD14Prime (w : Metric.closedBall (0 : ℂ) 1) :
    (hY14 ⟨(diskMapD14Prime w).1,
        ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩⟩ :
      ComplexProjectiveSpace 2) = affineParam 0 ![-1, w.1] := by
  let p : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1 := (⟨1, zero_le_one, le_rfl⟩, w)
  have heq : (⟨(diskMapD14Prime w).1,
      ⟨p, y14FoliationMap_one w⟩⟩ : Y14) = ⟨(y14FoliationMap p).1, ⟨p, rfl⟩⟩ :=
    Subtype.ext (y14FoliationMap_one w).symm
  rw [heq, hY14_y14FoliationMap, upsilon14FoliationHomeomorph_val]
  simp only [p, bigonS_one, mul_one]
  rw [show (1 - ‖w.1‖) * Real.pi + ‖w.1‖ * Real.pi = Real.pi by ring, Complex.exp_pi_mul_I]
/-- `hY14` sends `[14]` to `[1 : 1 : 0]`. -/
theorem hY14_vertexMid14 :
    (hY14 ⟨vertexMid14, vertexMid14_mem_Y14⟩ : ComplexProjectiveSpace 2) =
      affineParam 0 ![1, 0] := by
  rw [show (⟨vertexMid14, vertexMid14_mem_Y14⟩ : Y14) = ⟨(diskMapD14DoublePrime 0).1,
      ⟨(⟨0, le_rfl, zero_le_one⟩, 0), y14FoliationMap_zero 0⟩⟩ from Subtype.ext (by
        dsimp only; rw [diskMapD14DoublePrime_apply, closedBall_zero_norm_Icc, coneMid14_zero]),
    hY14_diskMapD14DoublePrime]; rfl
/-- `hY14` sends `[259]` to `[1 : e^{4πi/7} : 0]`. -/
theorem hY14_bary259 :
    (hY14 ⟨bary259, bary259_mem_Y14⟩ : ComplexProjectiveSpace 2) =
      affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7), 0] := by
  have hb : (y14FoliationMap (halfUnitIcc, 0)).1 = bary259 := by
    rw [y14FoliationMap_apply, ite_eq_left (by rw [halfUnitIcc_val]), closedBall_zero_norm_Icc,
      y14LowerPolar_zero (by rw [halfUnitIcc_val])]; exact y14Core_half
  rw [show (⟨bary259, bary259_mem_Y14⟩ : Y14) =
      ⟨(y14FoliationMap (halfUnitIcc, 0)).1, ⟨(halfUnitIcc, 0), rfl⟩⟩ from Subtype.ext hb.symm,
    hY14_y14FoliationMap, upsilon14FoliationHomeomorph_val]
  have hz0 : (0 : Metric.closedBall (0 : ℂ) 1).1 = 0 := rfl
  simp only [hz0, norm_zero, sub_zero, one_mul, zero_mul, add_zero,
    show halfUnitIcc = ⟨1 / 2, by norm_num, by norm_num⟩ from Subtype.ext halfUnitIcc_val,
    bigonS_half, sHalfCircle_symmAxis]
  congr 1; ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; congr 1; push_cast; ring
  · rfl
/-- `hY14` sends `[[23][89]]` to `[1 : -1 : 0]`. -/
theorem hY14_bary2389 :
    (hY14 ⟨bary2389, bary2389_mem_Y14⟩ : ComplexProjectiveSpace 2) = affineParam 0 ![-1, 0] := by
  rw [show (⟨bary2389, bary2389_mem_Y14⟩ : Y14) = ⟨(diskMapD14Prime 0).1,
      ⟨(⟨1, zero_le_one, le_rfl⟩, 0), y14FoliationMap_one 0⟩⟩ from Subtype.ext (by
        dsimp only; rw [diskMapD14Prime_apply, closedBall_zero_norm_Icc, coneB14Prime_zero]),
    hY14_diskMapD14Prime]; rfl
/-- `hY14` agrees with `h147` on $Y_{14} \cap B_{147}$. -/
theorem hY14_eq_h147 {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hxY : x ∈ Y14) (hx7 : x ∈ B147Set) :
    (hY14 ⟨x, hxY⟩ : ComplexProjectiveSpace 2) = (h147 ⟨x, hx7⟩ : ComplexProjectiveSpace 2) := by
  obtain ⟨⟨τ, w⟩, hx_eq⟩ := hxY; change (y14FoliationMap (τ, w)).1 = x at hx_eq; subst hx_eq
  let u : Circle := ⟨w.1, mem_sphere_zero_iff_norm.2
    ((y14FoliationMap_mem_B147Set_iff (τ, w)).1 hx7)⟩
  have hw : w = ⟨(u : ℂ), by simp⟩ := Subtype.ext rfl
  have h1 : (hY14 ⟨(y14FoliationMap (τ, w)).1, ⟨(τ, w), rfl⟩⟩ : ComplexProjectiveSpace 2) =
      affineParam 0 ![Complex.exp ((Real.pi * bigonS τ u) * Complex.I), (u : ℂ)] := by
    rw [hY14_y14FoliationMap, upsilon14FoliationHomeomorph_val, hw]
    simp only [Circle.norm_coe, sub_self, zero_mul, one_mul, zero_add, unitCircleOfComplex_coe]
    congr 1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; congr 1; push_cast; ring
    · rfl
  rw [h1, show (⟨(y14FoliationMap (τ, w)).1, hx7⟩ : B147Set) = bigonLoopY14 τ u from
    Subtype.ext (by dsimp only; rw [hw, y14FoliationMap_circle]), h147_bigonLoopY14]
/-- On the gluing boundary $D_{14}' \cup D_{14}''$, `hY14` conjugates $T$ to $\mathcal{T}$. -/
theorem hY14_subdivRealT_on_disks {x : AbstractSimplicialComplex.Realization cp2NineSubdiv}
    (hx : x ∈ diskD14Prime ∪ diskD14DoublePrime) (hxY : x ∈ Y14) (hTxY : subdivRealT x ∈ Y14) :
    (hY14 ⟨subdivRealT x, hTxY⟩ : ComplexProjectiveSpace 2) = tauComplex (hY14 ⟨x, hxY⟩) := by
  rcases hx with ⟨w, hwx⟩ | ⟨w, hwx⟩
  · change (diskMapD14Prime w).1 = x at hwx; subst hwx
    rw [show (⟨subdivRealT (diskMapD14Prime w).1, hTxY⟩ : Y14) =
        ⟨(diskMapD14Prime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1,
          ⟨(⟨1, zero_le_one, le_rfl⟩, ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩),
            y14FoliationMap_one _⟩⟩ from Subtype.ext (subdivRealT_diskMapD14Prime w),
      hY14_diskMapD14Prime, hY14_diskMapD14Prime, tauComplex_affineParam, map_neg, map_one]
  · change (diskMapD14DoublePrime w).1 = x at hwx; subst hwx
    rw [show (⟨subdivRealT (diskMapD14DoublePrime w).1, hTxY⟩ : Y14) =
        ⟨(diskMapD14DoublePrime ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩).1,
          ⟨(⟨0, le_rfl, zero_le_one⟩, ⟨starRingEnd ℂ w.1, closedBall_conj_mem⟩),
            y14FoliationMap_zero _⟩⟩ from Subtype.ext (subdivRealT_diskMapD14DoublePrime w),
      hY14_diskMapD14DoublePrime, hY14_diskMapD14DoublePrime, tauComplex_affineParam, map_one]

/-! ### 5. The Glued $T$-Equivariant Homeomorphism $h_{14} : B_{14} \simeq_t \beta_{14}$ -/

private lemma tauComplex_mem_beta14 {p : ComplexProjectiveSpace 2} (hp : p ∈ beta14) :
    tauComplex p ∈ beta14 := by
  obtain ⟨h0, h1, h2⟩ := (mem_beta14_iff_norm_ratio p).1 hp
  refine (mem_beta14_iff_norm_ratio _).2 ⟨(conjHomeomorph_mem_affineOpen_iff 0 p).2 h0, ?_, ?_⟩
  · change ‖ratio 0 1 (conjHomeomorph 2 p)‖ = 1; rw [ratio_conjHomeomorph]; simpa using h1
  · change ‖ratio 0 2 (conjHomeomorph 2 p)‖ ≤ 1; rw [ratio_conjHomeomorph]; simpa using h2
private lemma tauComplex_mem_beta147_iff (p : ComplexProjectiveSpace 2) :
    tauComplex p ∈ beta147 ↔ p ∈ beta147 := by
  have fwd {q : ComplexProjectiveSpace 2} (hq : q ∈ beta147) : tauComplex q ∈ beta147 := by
    obtain ⟨h0, h1, h2⟩ := (mem_beta147_iff_norm_ratio q).1 hq
    refine (mem_beta147_iff_norm_ratio _).2 ⟨(conjHomeomorph_mem_affineOpen_iff 0 q).2 h0, ?_, ?_⟩
    · change ‖ratio 0 1 (conjHomeomorph 2 q)‖ = 1; rw [ratio_conjHomeomorph]; simpa using h1
    · change ‖ratio 0 2 (conjHomeomorph 2 q)‖ = 1; rw [ratio_conjHomeomorph]; simpa using h2
  exact ⟨fun h ↦ tauComplex_involutive p ▸ fwd h, fwd⟩
private lemma b14Set_mem_Y14_or_subdivRealT (x : B14Set) : x.1 ∈ Y14 ∨ subdivRealT x.1 ∈ Y14 := by
  have hx : x.1 ∈ Y14 ∪ subdivRealT '' Y14 := Y14_union_subdivRealT.symm ▸ x.2
  rcases hx with h | ⟨y, hy, hyx⟩
  · exact Or.inl h
  · right; rwa [← hyx, subdivRealT_involutive]
private lemma beta14_mem_upsilon14_or_tauComplex (p : beta14) :
    p.1 ∈ upsilon14 ∨ tauComplex p.1 ∈ upsilon14 := by
  have hp : p.1 ∈ upsilon14 ∪ tauComplex '' upsilon14 := upsilon14_union_tauComplex.symm ▸ p.2
  rcases hp with h | ⟨q, hq, hqp⟩
  · exact Or.inl h
  · right; rwa [← hqp, tauComplex_involutive]
private def h14ToFun (x : B14Set) : beta14 := by
  classical
  exact if hx : x.1 ∈ Y14 then ⟨(hY14 ⟨x.1, hx⟩).1, upsilon14_subset_beta14 (hY14 ⟨x.1, hx⟩).2⟩
  else
    have hTx : subdivRealT x.1 ∈ Y14 := (b14Set_mem_Y14_or_subdivRealT x).resolve_left hx
    ⟨tauComplex (hY14 ⟨subdivRealT x.1, hTx⟩).1,
      tauComplex_mem_beta14 (upsilon14_subset_beta14 (hY14 ⟨subdivRealT x.1, hTx⟩).2)⟩
private lemma h14ToFun_of_mem_Y14 {x : B14Set} (hx : x.1 ∈ Y14) :
    (h14ToFun x : ComplexProjectiveSpace 2) = (hY14 ⟨x.1, hx⟩ : ComplexProjectiveSpace 2) := by
  classical
  change (if hx' : x.1 ∈ Y14 then (⟨(hY14 ⟨x.1, hx'⟩).1, _⟩ : beta14) else _).1 = _
  rw [dite_eq_left hx]
private lemma h14ToFun_of_subdivRealT_mem_Y14 {x : B14Set} (hTx : subdivRealT x.1 ∈ Y14) :
    (h14ToFun x : ComplexProjectiveSpace 2) = tauComplex (hY14 ⟨subdivRealT x.1, hTx⟩) := by
  classical
  by_cases hx : x.1 ∈ Y14
  · rw [h14ToFun_of_mem_Y14 hx]
    have hdisk : x.1 ∈ diskD14Prime ∪ diskD14DoublePrime := by
      rw [← Y14_inter_subdivRealT]; exact ⟨hx, ⟨subdivRealT x.1, hTx, subdivRealT_involutive x.1⟩⟩
    rw [hY14_subdivRealT_on_disks hdisk hx hTx, tauComplex_involutive]
  · change (if hx' : x.1 ∈ Y14 then _ else
      (⟨tauComplex (hY14 ⟨subdivRealT x.1, _⟩).1, _⟩ : beta14)).1 = _
    rw [dite_eq_right hx]
private def h14InvFun (p : beta14) : B14Set := by
  classical
  exact if hp : p.1 ∈ upsilon14 then
    ⟨(hY14.symm ⟨p.1, hp⟩).1, Y14_subset_B14Set (hY14.symm ⟨p.1, hp⟩).2⟩
  else
    have hTp : tauComplex p.1 ∈ upsilon14 := (beta14_mem_upsilon14_or_tauComplex p).resolve_left hp
    ⟨subdivRealT (hY14.symm ⟨tauComplex p.1, hTp⟩).1,
      subdivRealT_mem_B14Set (Y14_subset_B14Set (hY14.symm ⟨tauComplex p.1, hTp⟩).2)⟩
private lemma h14InvFun_of_mem_upsilon14 {p : beta14} (hp : p.1 ∈ upsilon14) :
    (h14InvFun p).1 = (hY14.symm ⟨p.1, hp⟩).1 := by
  classical
  change (if hp' : p.1 ∈ upsilon14 then (⟨(hY14.symm ⟨p.1, hp'⟩).1, _⟩ : B14Set) else _).1 = _
  rw [dite_eq_left hp]
private lemma hY14_symm_mem_disks_of_mem_deltas {p : ComplexProjectiveSpace 2}
    (hp : p ∈ delta14Prime ∪ delta14DoublePrime) (hpU : p ∈ upsilon14) :
    (hY14.symm ⟨p, hpU⟩).1 ∈ diskD14Prime ∪ diskD14DoublePrime := by
  rcases hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · let w : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hz⟩
    have hsym := congrArg hY14.symm (Subtype.ext (hY14_diskMapD14Prime w) :
      hY14 ⟨(diskMapD14Prime w).1, ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩⟩ =
        ⟨affineParam 0 ![-1, z], hpU⟩)
    rw [Homeomorph.symm_apply_apply] at hsym; left; exact ⟨w, congrArg Subtype.val hsym⟩
  · let w : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hz⟩
    have hsym := congrArg hY14.symm (Subtype.ext (hY14_diskMapD14DoublePrime w) :
      hY14 ⟨(diskMapD14DoublePrime w).1, ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩⟩ =
        ⟨affineParam 0 ![1, z], hpU⟩)
    rw [Homeomorph.symm_apply_apply] at hsym; right; exact ⟨w, congrArg Subtype.val hsym⟩
private lemma h14InvFun_of_tauComplex_mem_upsilon14 {p : beta14}
    (hTp : tauComplex p.1 ∈ upsilon14) :
    (h14InvFun p).1 = subdivRealT (hY14.symm ⟨tauComplex p.1, hTp⟩).1 := by
  classical
  by_cases hp : p.1 ∈ upsilon14
  · rw [h14InvFun_of_mem_upsilon14 hp]
    have hdel : p.1 ∈ delta14Prime ∪ delta14DoublePrime := by
      rw [← upsilon14_inter_tauComplex]
      exact ⟨hp, ⟨tauComplex p.1, hTp, tauComplex_involutive p.1⟩⟩
    set x : Y14 := hY14.symm ⟨p.1, hp⟩
    have hx_disk := hY14_symm_mem_disks_of_mem_deltas hdel hp
    have hTxY : subdivRealT x.1 ∈ Y14 := by
      rw [← Y14_inter_subdivRealT] at hx_disk
      rcases hx_disk.2 with ⟨y, hy, hyx⟩; rwa [← hyx, subdivRealT_involutive]
    have h2 : (⟨subdivRealT x.1, hTxY⟩ : Y14) = hY14.symm ⟨tauComplex p.1, hTp⟩ := by
      apply hY14.injective; rw [hY14.apply_symm_apply]
      apply Subtype.ext; rw [hY14_subdivRealT_on_disks hx_disk x.2 hTxY]
      exact congrArg tauComplex (congrArg Subtype.val (hY14.apply_symm_apply ⟨p.1, hp⟩))
    simpa [subdivRealT_involutive] using congrArg (fun z : Y14 ↦ subdivRealT z.1) h2
  · change (if hp' : p.1 ∈ upsilon14 then _ else
      (⟨subdivRealT (hY14.symm ⟨tauComplex p.1, _⟩).1, _⟩ : B14Set)).1 = _
    rw [dite_eq_right hp]
private lemma h14ToFun_left_inv (x : B14Set) : h14InvFun (h14ToFun x) = x := by
  apply Subtype.ext
  rcases b14Set_mem_Y14_or_subdivRealT x with hx | hTx
  · have hmem : (h14ToFun x).1 ∈ upsilon14 := by
      rw [h14ToFun_of_mem_Y14 hx]; exact (hY14 ⟨x.1, hx⟩).2
    rw [h14InvFun_of_mem_upsilon14 hmem,
      show (⟨(h14ToFun x).1, hmem⟩ : upsilon14) = hY14 ⟨x.1, hx⟩ from
        Subtype.ext (h14ToFun_of_mem_Y14 hx), Homeomorph.symm_apply_apply]
  · have hmem : tauComplex (h14ToFun x).1 ∈ upsilon14 := by
      rw [h14ToFun_of_subdivRealT_mem_Y14 hTx, tauComplex_involutive]
      exact (hY14 ⟨subdivRealT x.1, hTx⟩).2
    rw [h14InvFun_of_tauComplex_mem_upsilon14 hmem,
      show (⟨tauComplex (h14ToFun x).1, hmem⟩ : upsilon14) = hY14 ⟨subdivRealT x.1, hTx⟩ from
        Subtype.ext (by dsimp only; rw [h14ToFun_of_subdivRealT_mem_Y14 hTx,
          tauComplex_involutive]), Homeomorph.symm_apply_apply, subdivRealT_involutive]
private lemma h14ToFun_right_inv (p : beta14) : h14ToFun (h14InvFun p) = p := by
  apply Subtype.ext
  rcases beta14_mem_upsilon14_or_tauComplex p with hp | hTp
  · have hmem : (h14InvFun p).1 ∈ Y14 := by
      rw [h14InvFun_of_mem_upsilon14 hp]; exact (hY14.symm ⟨p.1, hp⟩).2
    rw [h14ToFun_of_mem_Y14 hmem,
      show (⟨(h14InvFun p).1, hmem⟩ : Y14) = hY14.symm ⟨p.1, hp⟩ from
        Subtype.ext (h14InvFun_of_mem_upsilon14 hp), Homeomorph.apply_symm_apply]
  · have hmem : subdivRealT (h14InvFun p).1 ∈ Y14 := by
      rw [h14InvFun_of_tauComplex_mem_upsilon14 hTp, subdivRealT_involutive]
      exact (hY14.symm ⟨tauComplex p.1, hTp⟩).2
    rw [h14ToFun_of_subdivRealT_mem_Y14 hmem,
      show (⟨subdivRealT (h14InvFun p).1, hmem⟩ : Y14) = hY14.symm ⟨tauComplex p.1, hTp⟩ from
        Subtype.ext (by dsimp only; rw [h14InvFun_of_tauComplex_mem_upsilon14 hTp,
          subdivRealT_involutive]), Homeomorph.apply_symm_apply, tauComplex_involutive]
private lemma isCompact_Y14 : IsCompact Y14 :=
  isCompact_range (continuous_subtype_val.comp y14FoliationMap.continuous)
private lemma isCompact_B14Set : IsCompact B14Set := by
  rw [← Y14_union_subdivRealT]
  exact isCompact_Y14.union (isCompact_Y14.image subdivRealT.continuous)
private lemma continuous_h14ToFun : Continuous h14ToFun := by
  let S₁ : Set B14Set := {x | x.1 ∈ Y14}; let S₂ : Set B14Set := {x | subdivRealT x.1 ∈ Y14}
  have huniv : (Set.univ : Set B14Set) = S₁ ∪ S₂ := by
    ext x; simp only [mem_univ, true_iff, mem_union, S₁, S₂, mem_ofPred_eq]
    exact b14Set_mem_Y14_or_subdivRealT x
  have hc1 : ContinuousOn h14ToFun S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Continuous.subtype_mk (continuous_subtype_val.comp (hY14.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun q ↦ q.2)))
      fun q ↦ upsilon14_subset_beta14 (hY14 ⟨q.1.1, q.2⟩).2).congr fun q ↦
        Subtype.ext (h14ToFun_of_mem_Y14 q.2).symm
  have hc2 : ContinuousOn h14ToFun S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Continuous.subtype_mk (tauComplex.continuous.comp (continuous_subtype_val.comp
      (hY14.continuous.comp (Continuous.subtype_mk (subdivRealT.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) fun q ↦ q.2))))
      fun q ↦ tauComplex_mem_beta14
        (upsilon14_subset_beta14 (hY14 ⟨subdivRealT q.1.1, q.2⟩).2)).congr
          fun q ↦ Subtype.ext (h14ToFun_of_subdivRealT_mem_Y14 q.2).symm
  rw [← continuousOn_univ, huniv]
  exact hc1.union_of_isClosed hc2 (isCompact_Y14.isClosed.preimage continuous_subtype_val)
    (isCompact_Y14.isClosed.preimage (subdivRealT.continuous.comp continuous_subtype_val))

/-- Explicit $T$-equivariant homeomorphism $h_{14} : B_{14} \simeq_t \beta_{14}$ extending
$h_{147}$. -/
def h14 : B14Set ≃ₜ beta14 :=
  have : CompactSpace B14Set := isCompact_iff_compactSpace.mp isCompact_B14Set
  continuous_h14ToFun.homeoOfEquivCompactToT2
    (f := { toFun := h14ToFun, invFun := h14InvFun,
            left_inv := h14ToFun_left_inv, right_inv := h14ToFun_right_inv })
/-- On $Y_{14}$, `h14` agrees with `hY14`. -/
theorem h14_apply_of_mem_Y14 {x : B14Set} (hx : x.1 ∈ Y14) :
    (h14 x : ComplexProjectiveSpace 2) = (hY14 ⟨x.1, hx⟩ : ComplexProjectiveSpace 2) :=
  h14ToFun_of_mem_Y14 hx
/-- `h14` conjugates $T$ (`subdivRealT`) to $\mathcal{T}$ (`tauComplex`) on all of $B_{14}$. -/
theorem h14_subdivRealT (x : B14Set) :
    (h14 ⟨subdivRealT x.1, subdivRealT_mem_B14Set x.2⟩ : ComplexProjectiveSpace 2) =
      tauComplex (h14 x) := by
  change (h14ToFun ⟨subdivRealT x.1, subdivRealT_mem_B14Set x.2⟩ : ComplexProjectiveSpace 2) =
    tauComplex (h14ToFun x)
  rcases b14Set_mem_Y14_or_subdivRealT x with hx | hTx
  · have hTTx : subdivRealT (subdivRealT x.1) ∈ Y14 := by rwa [subdivRealT_involutive]
    rw [h14ToFun_of_subdivRealT_mem_Y14 hTTx, h14ToFun_of_mem_Y14 hx]
    exact congrArg tauComplex (congrArg (fun z : Y14 ↦ (hY14 z : ComplexProjectiveSpace 2))
      (Subtype.ext (subdivRealT_involutive x.1)))
  · rw [h14ToFun_of_mem_Y14 hTx, h14ToFun_of_subdivRealT_mem_Y14 hTx, tauComplex_involutive]
/-- `h14` extends `h147` on $B_{147} \subseteq B_{14}$. -/
theorem h14_eq_h147 (x : B147Set) :
    (h14 ⟨x.1, b147Set_subset_B14Set x.2⟩ : ComplexProjectiveSpace 2) =
      (h147 x : ComplexProjectiveSpace 2) := by
  rcases b14Set_mem_Y14_or_subdivRealT ⟨x.1, b147Set_subset_B14Set x.2⟩ with hx | hTx
  · rw [h14_apply_of_mem_Y14 hx]; exact hY14_eq_h147 hx x.2
  · change (h14ToFun ⟨x.1, b147Set_subset_B14Set x.2⟩ : ComplexProjectiveSpace 2) = _
    rw [h14ToFun_of_subdivRealT_mem_Y14 hTx, hY14_eq_h147 hTx (subdivRealT_mem_B147Set x.2),
      h147_subdivRealT x.2, tauComplex_involutive]
/-- `h14` maps $B_{147}$ precisely onto $\beta_{147}$. -/
theorem h14_mem_beta147_iff (x : B14Set) :
    (h14 x : ComplexProjectiveSpace 2) ∈ beta147 ↔ x.1 ∈ B147Set := by
  have on_Y14 {z : AbstractSimplicialComplex.Realization cp2NineSubdiv} (hz : z ∈ Y14) :
      (hY14 ⟨z, hz⟩ : ComplexProjectiveSpace 2) ∈ beta147 ↔ z ∈ B147Set := by
    obtain ⟨⟨τ, w⟩, hz_eq⟩ := hz
    change (y14FoliationMap (τ, w)).1 = z at hz_eq; subst hz_eq
    rw [hY14_y14FoliationMap, upsilon14FoliationHomeomorph_val, y14FoliationMap_mem_B147Set_iff]
    set θ : ℝ := (1 - ‖w.1‖) * (Real.pi * bigonS τ (Circle.exp (-2 * Real.pi / 7))) +
      ‖w.1‖ * (Real.pi * bigonS τ (unitCircleOfComplex w.1))
    rw [mem_beta147_iff_norm_ratio]; simp [Complex.norm_exp_ofReal_mul_I]
  rcases b14Set_mem_Y14_or_subdivRealT x with hx | hTx
  · rw [h14_apply_of_mem_Y14 hx]; exact on_Y14 hx
  · change (h14ToFun x : ComplexProjectiveSpace 2) ∈ beta147 ↔ x.1 ∈ B147Set
    rw [h14ToFun_of_subdivRealT_mem_Y14 hTx, tauComplex_mem_beta147_iff, on_Y14 hTx]
    exact ⟨fun h ↦ subdivRealT_involutive x.1 ▸ subdivRealT_mem_B147Set h, subdivRealT_mem_B147Set⟩
/-- `h14` maps $Y_{14}$ onto $\Upsilon_{14}$. -/
theorem h14_image_Y14 : Subtype.val '' (h14 '' {x : B14Set | x.1 ∈ Y14}) = upsilon14 := by
  ext p; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨x, hxY, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ (h14_apply_of_mem_Y14 hxY ▸ (hY14 ⟨x.1, hxY⟩).2),
    fun hp ↦ ?_⟩
  let y : Y14 := hY14.symm ⟨p, hp⟩
  refine ⟨h14 ⟨y.1, Y14_subset_B14Set y.2⟩, ⟨⟨y.1, Y14_subset_B14Set y.2⟩, y.2, rfl⟩, ?_⟩
  rw [h14_apply_of_mem_Y14 y.2]; exact congrArg Subtype.val (hY14.apply_symm_apply ⟨p, hp⟩)
/-- `h14` sends `[14]` to `[1 : 1 : 0]`. -/
theorem h14_vertexMid14 :
    (h14 ⟨vertexMid14, b14DoublePrimeSet_subset_B14Set vertexMid14_mem_B14DoublePrimeSet⟩ :
      ComplexProjectiveSpace 2) = affineParam 0 ![1, 0] :=
  (h14_apply_of_mem_Y14 vertexMid14_mem_Y14).trans hY14_vertexMid14
/-- `h14` sends `[259]` to `[1 : e^{4πi/7} : 0]`. -/
theorem h14_bary259 :
    (h14 ⟨bary259, b14PrimeSet_subset_B14Set bary259_mem_B14PrimeSet⟩ :
      ComplexProjectiveSpace 2) = affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7), 0] :=
  (h14_apply_of_mem_Y14 bary259_mem_Y14).trans hY14_bary259
/-- `h14` sends `[[23][89]]` to `[1 : -1 : 0]`. -/
theorem h14_bary2389 :
    (h14 ⟨bary2389, b14PrimeSet_subset_B14Set bary2389_mem_B14PrimeSet⟩ :
      ComplexProjectiveSpace 2) = affineParam 0 ![-1, 0] :=
  (h14_apply_of_mem_Y14 bary2389_mem_Y14).trans hY14_bary2389
/-- `h14` maps the disk $D_{14}'$ onto $\Delta_{14}'$. -/
theorem h14_image_diskD14Prime :
    Subtype.val '' (h14 '' {x : B14Set | x.1 ∈ diskD14Prime}) = delta14Prime := by
  ext p; simp only [mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨x, ⟨w, hwx⟩, rfl⟩, rfl⟩; change (diskMapD14Prime w).1 = x.1 at hwx
    have hxY : x.1 ∈ Y14 := ⟨(⟨1, zero_le_one, le_rfl⟩, w), (y14FoliationMap_one w).trans hwx⟩
    rw [h14_apply_of_mem_Y14 hxY, show (⟨x.1, hxY⟩ : Y14) = ⟨(diskMapD14Prime w).1,
        ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩⟩ from Subtype.ext hwx.symm,
      hY14_diskMapD14Prime]; exact ⟨w.1, mem_closedBall_zero_iff.1 w.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let w : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hz⟩
    let x : B14Set := ⟨(diskMapD14Prime w).1, b14PrimeSet_subset_B14Set (diskMapD14Prime w).2⟩
    refine ⟨h14 x, ⟨x, ⟨w, rfl⟩, rfl⟩, ?_⟩
    rw [h14_apply_of_mem_Y14 (x := x) ⟨(⟨1, zero_le_one, le_rfl⟩, w), y14FoliationMap_one w⟩]
    exact hY14_diskMapD14Prime w
/-- `h14` maps the disk $D_{14}''$ onto $\Delta_{14}''$. -/
theorem h14_image_diskD14DoublePrime :
    Subtype.val '' (h14 '' {x : B14Set | x.1 ∈ diskD14DoublePrime}) = delta14DoublePrime := by
  ext p; simp only [mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨_, ⟨x, ⟨w, hwx⟩, rfl⟩, rfl⟩; change (diskMapD14DoublePrime w).1 = x.1 at hwx
    have hxY : x.1 ∈ Y14 := ⟨(⟨0, le_rfl, zero_le_one⟩, w), (y14FoliationMap_zero w).trans hwx⟩
    rw [h14_apply_of_mem_Y14 hxY, show (⟨x.1, hxY⟩ : Y14) = ⟨(diskMapD14DoublePrime w).1,
        ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩⟩ from Subtype.ext hwx.symm,
      hY14_diskMapD14DoublePrime]; exact ⟨w.1, mem_closedBall_zero_iff.1 w.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    let w : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.2 hz⟩
    let x : B14Set :=
      ⟨(diskMapD14DoublePrime w).1, b14DoublePrimeSet_subset_B14Set (diskMapD14DoublePrime w).2⟩
    refine ⟨h14 x, ⟨x, ⟨w, rfl⟩, rfl⟩, ?_⟩
    rw [h14_apply_of_mem_Y14 (x := x) ⟨(⟨0, le_rfl, zero_le_one⟩, w), y14FoliationMap_zero w⟩]
    exact hY14_diskMapD14DoublePrime w

end

end Papers.arxiv_2205_00595.ExplicitFoliation
