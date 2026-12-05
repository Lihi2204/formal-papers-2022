module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.Defs

import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import Papers.arxiv_2206_07804.DihedralConjugacy
import Papers.arxiv_2206_07804.RankThreeAcute
import Papers.arxiv_2206_07804.ReflectionSeparation

/-!
# The Key Separation Lemma for Sharp-Angled Reflections

This module formalizes Lemma 3.2 of Section 3 (`sec:well defined`) of
Damian Osajda and Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `key_lemma`: if `r, q : W` are sharp-angled reflections, `g : W` lies in a
  geometric fundamental domain for `⟨r, q⟩`, some wall separates `g` from `cs.wallEdges r` or
  `cs.wallEdges q`, and `w'` is a reflection distinct from `r, q` conjugate to `r` or `q` by an
  element of `⟨r, q⟩`, then some wall separates `g` from `cs.wallEdges w'`.

## Source correspondence

* Section 3 (`sec:well defined`), Lemma 3.2: `key_lemma`.
-/

public section

namespace Papers.arxiv_2206_07804

section KeyLemma

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma reindex_isReflection_iff {B B' G : Type*} [Group G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (e : B ≃ B') (t : G) :
    (cs.reindex e).IsReflection t ↔ cs.IsReflection t :=
  ⟨fun ⟨w, i, hi⟩ ↦ ⟨w, e.symm i, by simpa using hi⟩,
   fun ⟨w, i, hi⟩ ↦ ⟨w, e i, by simpa using hi⟩⟩

private lemma not_wallSeparatesFromWall_of_wallsIntersect_gen {B₃ W₃ : Type*} [Group W₃]
    {M₃ : CoxeterMatrix B₃} (cs₃ : CoxeterSystem M₃ W₃) {u g r : W₃}
    (hint : cs₃.WallsIntersect u r) : ¬ cs₃.WallSeparatesFromWall u g r := by
  intro hsep
  have hint' := (cs₃.wallsIntersect_iff).mp (cs₃.wallsIntersect_symm.mp hint)
  obtain ⟨_, ⟨w₁, i, hwi⟩, hall⟩ := (cs₃.wallSeparatesFromWall_iff).mp hsep
  obtain ⟨⟨e₁, he₁, hn₁⟩, ⟨e₂, he₂, hn₂⟩⟩ := hint'.2.2.2
  have h1 := hall e₁ he₁
  have h2 := hall e₂ he₂
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have ha₁ := h1 a₁ (Sym2.mem_mk_left a₁ b₁)
      have ha₂ := h2 a₂ (Sym2.mem_mk_left a₂ b₂)
      have hna₁ := hn₁ a₁ (Sym2.mem_mk_left a₁ b₁)
      have hna₂ := hn₂ a₂ (Sym2.mem_mk_left a₂ b₂)
      rw [cs₃.wallSeparatesVertices_iff] at ha₁ ha₂
      by_cases hug : u ∈ cs₃.leftInversions g
      · exact (ha₂.2.mp hug) hna₂
      · exact hug (ha₁.2.mpr hna₁)

/-- **Key Separation Lemma** (Lemma 3.2,  of `arXiv:2206.07804`):
if `r, q : W` are sharp-angled reflections (`IsSharpAngled cs r q`), `g : W` lies in a geometric
fundamental domain `F` for `⟨r, q⟩` (`IsGeometricFundamentalDomain cs r q F`, `g ∈ F`), some wall
`u` separates `g` from `cs.wallEdges r` or `cs.wallEdges q`, and `w'` is a reflection distinct from
`r, q` that is the conjugate of `r` or `q` by an element of `Subgroup.closure {r, q}`, then some
wall `u'` separates `g` from `cs.wallEdges w'`. -/
theorem key_lemma {r q g w' : W} {F : Set W}
    (hsharp : IsSharpAngled cs r q)
    (hdom : IsGeometricFundamentalDomain cs r q F) (hg : g ∈ F)
    (hsep : ∃ u : W, cs.WallSeparatesFromWall u g r ∨ cs.WallSeparatesFromWall u g q)
    (hw' : cs.IsReflection w') (hne_r : w' ≠ r) (hne_q : w' ≠ q)
    (hconj : ∃ x ∈ Subgroup.closure ({r, q} : Set W),
      w' = x * r * x⁻¹ ∨ w' = x * q * x⁻¹) :
    ∃ u' : W, cs.WallSeparatesFromWall u' g w' := by
  classical
  obtain ⟨u, hu_sep⟩ := hsep
  have hu : cs.IsReflection u := hu_sep.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hr : cs.IsReflection r := hsharp.1.1
  have hq : cs.IsReflection q := hsharp.1.2.1
  let R : Set W := {u, r, q}
  have hR_refl : ∀ t ∈ R, cs.IsReflection t := by
    intro t ht
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with ht0 | ht1 | ht2
    exacts [ht0 ▸ hu, ht1 ▸ hr, ht2 ▸ hq]
  let W₀ : Subgroup W := Subgroup.closure R
  have hW₀ : cs.IsReflectionSubgroup W₀ :=
    cs.isReflectionSubgroup_iff_exists_subset.mpr ⟨R, hR_refl, rfl⟩
  have hcan_fin : (cs.canonicalGenerators W₀).Finite :=
    cs.finite_canonicalGenerators_of_finite hR_refl (Set.toFinite R)
  have hcan_le : (cs.canonicalGenerators W₀).ncard ≤ 3 := by
    refine (cs.ncard_canonicalGenerators_le_ncard hR_refl (Set.toFinite R)).trans ?_
    exact (Set.ncard_insert_le u {r, q}).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le r {q}).trans (by rw [Set.ncard_singleton])) 1)
  have huW₀ : u ∈ W₀ := Subgroup.subset_closure (by simp [R])
  have hrW₀ : r ∈ W₀ := Subgroup.subset_closure (by simp [R])
  have hqW₀ : q ∈ W₀ := Subgroup.subset_closure (by simp [R])
  have hinf_W₀ : Infinite W₀ := by
    refine ⟨fun hfin ↦ ?_⟩
    rcases hu_sep with hur | huq
    · have hfin_ur : (Subgroup.closure ({u, r} : Set W) : Set W).Finite := by
        have hsub : Subgroup.closure ({u, r} : Set W) ≤ W₀ := by
          rw [Subgroup.closure_le]
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with hy1 | hy2; exacts [hy1 ▸ huW₀, hy2 ▸ hrW₀]
        exact (Set.toFinite (W₀ : Set W)).subset hsub
      exact not_wallSeparatesFromWall_of_wallsIntersect_gen cs
        ((cs.wallsIntersect_iff_finite_closure hu hr
          (cs.wallSeparatesFromWall_ne hur)).mpr hfin_ur) hur
    · have hfin_uq : (Subgroup.closure ({u, q} : Set W) : Set W).Finite := by
        have hsub : Subgroup.closure ({u, q} : Set W) ≤ W₀ := by
          rw [Subgroup.closure_le]
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with hy1 | hy2; exacts [hy1 ▸ huW₀, hy2 ▸ hqW₀]
        exact (Set.toFinite (W₀ : Set W)).subset hsub
      exact not_wallSeparatesFromWall_of_wallsIntersect_gen cs
        ((cs.wallsIntersect_iff_finite_closure hu hq
          (cs.wallSeparatesFromWall_ne huq)).mpr hfin_uq) huq
  have hcan_eq3 : (cs.canonicalGenerators W₀).ncard = 3 := by
    by_contra hne3
    let n := (cs.canonicalGenerators W₀).ncard
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn_cases with hn0 | hn1 | hn2
    · have hbot : W₀ = ⊥ := by
        rw [← cs.closure_canonicalGenerators_eq hW₀, (Set.ncard_eq_zero hcan_fin).mp hn0,
          Subgroup.closure_empty]
      exact isReflection_ne_one cs hr (Subgroup.mem_bot.mp (hbot ▸ hrW₀))
    · obtain ⟨t, ht_eq⟩ := Set.ncard_eq_one.mp hn1
      have htR : cs.IsReflection t :=
        (cs.mem_canonicalGenerators.mp (ht_eq ▸ Set.mem_singleton t)).1
      have hsub : (W₀ : Set W) ⊆ {1, t} := by
        intro x hx
        rw [← cs.closure_canonicalGenerators_eq hW₀, ht_eq] at hx
        exact Subgroup.closure_induction (p := fun y _ ↦ y ∈ ({1, t} : Set W))
          (fun y hy ↦ by simp at hy; simp [hy]) (by simp)
          (fun a b _ _ ha hb ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [htR.mul_self])
          (fun a _ ha ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
            rcases ha with rfl | rfl <;> simp [htR.inv]) hx
      have _ : Finite W₀ :=
        Finite.of_injective (fun x : W₀ ↦ (⟨x.1, hsub x.2⟩ : ({1, t} : Set W)))
          (fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : ({1, t} : Set W) → W) hab))
      exact not_finite W₀
    · have _ : Fintype (cs.canonicalGenerators W₀) := hcan_fin.fintype
      have hcard : Fintype.card (cs.canonicalGenerators W₀) = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hn2
      let e2 : Fin 2 ≃ cs.canonicalGenerators W₀ := (Fintype.equivFinOfCardEq hcard).symm
      let cs₀ := (cs.reflectionSubgroupSystem hW₀).reindex e2.symm
      let M₀ := (cs.reflectionSubgroupMatrix W₀).reindex e2.symm
      have hm01_zero : M₀ 0 1 = 0 := by
        by_contra hm01_ne0
        have hm01_ge2 : 2 ≤ M₀ 0 1 := by
          have := M₀.off_diagonal 0 1 (by decide); omega
        have hwi01 : cs₀.WallsIntersect (cs₀.simple 0) (cs₀.simple 1) := by
          rw [← cs₀.reflectionOfPosRoot_single 0, ← cs₀.reflectionOfPosRoot_single 1,
            cs₀.wallsIntersect_iff_abs_geometricForm_lt_one
              ⟨Finsupp.single 0 1, cs₀.single_mem_posGeometricRoots 0⟩
              ⟨Finsupp.single 1 1, cs₀.single_mem_posGeometricRoots 1⟩
              (fun h ↦ by
                have := congrArg (fun x : cs₀.posGeometricRoots ↦ x.1 0) h
                simp at this)]
          simp only [CoxeterMatrix.geometricForm_single_single, mul_one, one_mul, abs_neg]
          have hpos_ang : 0 < Real.pi / (M₀ 0 1 : ℝ) := div_pos Real.pi_pos (by positivity)
          have hle_half : Real.pi / (M₀ 0 1 : ℝ) ≤ Real.pi / 2 :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hm01_ge2)
          have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (M₀ 0 1 : ℝ)) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          rw [abs_of_nonneg hcos_nonneg, ← Real.cos_zero]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hpos_ang
        have hfin_cl : (Subgroup.closure ({cs₀.simple 0, cs₀.simple 1} : Set W₀) : Set W₀).Finite :=
          (cs₀.wallsIntersect_iff_finite_closure (cs₀.isReflection_simple 0)
            (cs₀.isReflection_simple 1) (cs₀.simple_injective.ne (by decide))).mp hwi01
        have hcl_top : Subgroup.closure ({cs₀.simple 0, cs₀.simple 1} : Set W₀) = ⊤ := by
          rw [eq_top_iff]; rintro x _
          have hx_cl : x.1 ∈ Subgroup.closure (cs.canonicalGenerators W₀) := by
            rw [cs.closure_canonicalGenerators_eq hW₀]; exact x.2
          have hlift : ∀ y (hy : y ∈ Subgroup.closure (cs.canonicalGenerators W₀)),
              (⟨y, by rw [← cs.closure_canonicalGenerators_eq hW₀]; exact hy⟩ : W₀) ∈
                Subgroup.closure ({cs₀.simple 0, cs₀.simple 1} : Set W₀) := by
            intro y hy
            refine Subgroup.closure_induction
              (p := fun z hz ↦
                (⟨z, by rw [← cs.closure_canonicalGenerators_eq hW₀]; exact hz⟩ : W₀) ∈
                  Subgroup.closure ({cs₀.simple 0, cs₀.simple 1} : Set W₀))
              (fun z hz ↦ by
                let idx := e2.symm ⟨z, hz⟩
                have hidx_eq : (e2 idx : W) = z := by simp [idx]
                have hsimp : cs₀.simple idx =
                    (⟨z, by
                      rw [← cs.closure_canonicalGenerators_eq hW₀]
                      exact Subgroup.subset_closure hz⟩ : W₀) := by
                  ext; simp [cs₀, hidx_eq]
                rw [← hsimp]
                rcases fin2_eq idx with h0 | h1
                · rw [h0]; exact Subgroup.subset_closure (by simp)
                · rw [h1]; exact Subgroup.subset_closure (by simp))
              (by convert Subgroup.one_mem _)
              (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
              (fun a _ ha ↦ Subgroup.inv_mem _ ha) hy
          exact hlift x.1 hx_cl
        have huniv : (Set.univ : Set W₀).Finite := by
          rw [← Subgroup.coe_top, ← hcl_top]; exact hfin_cl
        have _ : Finite W₀ := Set.finite_univ_iff.mp huniv
        exact not_finite W₀
      have hm10_zero : M₀ 1 0 = 0 := (M₀.symmetric 1 0).trans hm01_zero
      have hform_fin2 : ∀ u v : Fin 2 →₀ ℝ,
          M₀.geometricForm u v = (u 0 - u 1) * (v 0 - v 1) := by
        intro u v
        have hu_eq : u = u 0 • Finsupp.single 0 1 + u 1 • Finsupp.single 1 1 := by
          ext k; fin_cases k <;> simp
        have hv_eq : v = v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1 := by
          ext k; fin_cases k <;> simp
        calc
          M₀.geometricForm u v =
              M₀.geometricForm (u 0 • Finsupp.single 0 1 + u 1 • Finsupp.single 1 1)
                (v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1) := by
            rw [← hu_eq, ← hv_eq]
          _ = (u 0 - u 1) * (v 0 - v 1) := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              CoxeterMatrix.geometricForm_single_single, M₀.diagonal, hm01_zero, hm10_zero,
              Nat.cast_one, Nat.cast_zero, div_one, div_zero, Real.cos_pi, Real.cos_zero]
            ring
      let r₀ : W₀ := ⟨r, hrW₀⟩
      let q₀ : W₀ := ⟨q, hqW₀⟩
      have hr₀ : cs₀.IsReflection r₀ := by
        rw [reindex_isReflection_iff]
        exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ r₀).mpr hr
      have hq₀ : cs₀.IsReflection q₀ := by
        rw [reindex_isReflection_iff]
        exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ q₀).mpr hq
      let α_r := cs₀.reflectionOfPosRoot.symm ⟨r₀, hr₀⟩
      let α_q := cs₀.reflectionOfPosRoot.symm ⟨q₀, hq₀⟩
      have hα_r : (cs₀.reflectionOfPosRoot α_r).1 = r₀ := by simp [α_r]
      have hα_q : (cs₀.reflectionOfPosRoot α_q).1 = q₀ := by simp [α_q]
      have hsq_r : (α_r.1 0 - α_r.1 1) ^ 2 = 1 := by
        have h1 := cs₀.geometricForm_self_of_mem_geometricRoots
          (cs₀.mem_posGeometricRoots.mp α_r.2).1
        rw [hform_fin2] at h1; linarith [show (α_r.1 0 - α_r.1 1) ^ 2 =
          (α_r.1 0 - α_r.1 1) * (α_r.1 0 - α_r.1 1) by ring]
      have hsq_q : (α_q.1 0 - α_q.1 1) ^ 2 = 1 := by
        have h1 := cs₀.geometricForm_self_of_mem_geometricRoots
          (cs₀.mem_posGeometricRoots.mp α_q.2).1
        rw [hform_fin2] at h1; linarith [show (α_q.1 0 - α_q.1 1) ^ 2 =
          (α_q.1 0 - α_q.1 1) * (α_q.1 0 - α_q.1 1) by ring]
      have hwi_0 : cs₀.WallsIntersect r₀ q₀ := by
        rw [cs₀.wallsIntersect_iff_finite_closure hr₀ hq₀
          (fun h ↦ hsharp.1.2.2.1 (congrArg Subtype.val h))]
        have hfin_W : (Subgroup.closure ({r, q} : Set W) : Set W).Finite :=
          (cs.wallsIntersect_iff_finite_closure hr hq hsharp.1.2.2.1).mp hsharp.1
        refine (hfin_W.preimage Subtype.val_injective.injOn).subset ?_
        have hsub_cl : Subgroup.closure ({r₀, q₀} : Set W₀) ≤
            (Subgroup.closure ({r, q} : Set W)).comap W₀.subtype := by
          rw [Subgroup.closure_le]
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact Subgroup.subset_closure (by simp : r ∈ ({r, q} : Set W))
          · exact Subgroup.subset_closure (by simp : q ∈ ({r, q} : Set W))
        exact hsub_cl
      rw [← hα_r, ← hα_q, cs₀.wallsIntersect_iff_abs_geometricForm_lt_one α_r α_q
        (fun h ↦ hsharp.1.2.2.1 (by
          have := congrArg (fun x : cs₀.posGeometricRoots ↦ (cs₀.reflectionOfPosRoot x).1.1) h
          rw [hα_r, hα_q] at this; exact this)), hform_fin2] at hwi_0
      have hsq_prod : ((α_r.1 0 - α_r.1 1) * (α_q.1 0 - α_q.1 1)) ^ 2 = 1 := by
        calc
          ((α_r.1 0 - α_r.1 1) * (α_q.1 0 - α_q.1 1)) ^ 2 =
              (α_r.1 0 - α_r.1 1) ^ 2 * (α_q.1 0 - α_q.1 1) ^ 2 := by ring
          _ = 1 * 1 := by rw [hsq_r, hsq_q]
          _ = 1 := mul_one 1
      have habs_lt := abs_lt.mp hwi_0
      nlinarith
  have _ : Fintype (cs.canonicalGenerators W₀) := hcan_fin.fintype
  have hcard3 : Fintype.card (cs.canonicalGenerators W₀) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcan_eq3
  let e3 : Fin 3 ≃ cs.canonicalGenerators W₀ := (Fintype.equivFinOfCardEq hcard3).symm
  let cs₃ := (cs.reflectionSubgroupSystem hW₀).reindex e3.symm
  let M₃ := (cs.reflectionSubgroupMatrix W₀).reindex e3.symm
  let r₃ : W₀ := ⟨r, hrW₀⟩
  let q₃ : W₀ := ⟨q, hqW₀⟩
  let u₃ : W₀ := ⟨u, huW₀⟩
  have hr₃ : cs₃.IsReflection r₃ := by
    rw [reindex_isReflection_iff]
    exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ r₃).mpr hr
  have hq₃ : cs₃.IsReflection q₃ := by
    rw [reindex_isReflection_iff]
    exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ q₃).mpr hq
  have hu₃ : cs₃.IsReflection u₃ := by
    rw [reindex_isReflection_iff]
    exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ u₃).mpr hu
  have hcl_le_W₀ : Subgroup.closure ({r, q} : Set W) ≤ W₀ := by
    rw [Subgroup.closure_le]
    intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy1 | hy2; exacts [hy1 ▸ hrW₀, hy2 ▸ hqW₀]
  have hw'W₀ : w' ∈ W₀ := by
    obtain ⟨x, hx, hxw⟩ := hconj
    have hxW₀ := hcl_le_W₀ hx
    rcases hxw with rfl | rfl
    · exact W₀.mul_mem (W₀.mul_mem hxW₀ hrW₀) (W₀.inv_mem hxW₀)
    · exact W₀.mul_mem (W₀.mul_mem hxW₀ hqW₀) (W₀.inv_mem hxW₀)
  let w'₃ : W₀ := ⟨w', hw'W₀⟩
  have hw'₃ : cs₃.IsReflection w'₃ := by
    rw [reindex_isReflection_iff]
    exact (cs.reflectionSubgroupSystem_isReflection_iff hW₀ w'₃).mpr hw'
  obtain ⟨g₃, hg₃⟩ := exists_chamber_in_reflectionSubgroup cs hW₀ e3 g
  have hsep₃ : ∃ u₀ : W₀,
      cs₃.WallSeparatesFromWall u₀ g₃ r₃ ∨ cs₃.WallSeparatesFromWall u₀ g₃ q₃ := by
    refine ⟨u₃, ?_⟩
    rcases hu_sep with hur | huq
    · left; exact (wallSeparatesFromWall_reflectionSubgroup_iff cs hW₀ e3 hg₃ hu₃ hr₃).mp hur
    · right; exact (wallSeparatesFromWall_reflectionSubgroup_iff cs hW₀ e3 hg₃ hu₃ hq₃).mp huq
  obtain ⟨⟨h₀, hh₀_cl⟩, _, _, hr₀_can_W, hq₀_can_W, hacute_W⟩ :=
    fundamentalDomain_acute_chamber cs hsharp hdom hg
  have hr₀_not_W : h₀⁻¹ * r * h₀ ∉ cs.leftInversions (h₀⁻¹ * g) :=
    hacute_W _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀_cl)
      (Subgroup.subset_closure (by simp))) hh₀_cl) (by simpa using hr.conj h₀⁻¹)
  have hq₀_not_W : h₀⁻¹ * q * h₀ ∉ cs.leftInversions (h₀⁻¹ * g) :=
    hacute_W _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀_cl)
      (Subgroup.subset_closure (by simp))) hh₀_cl) (by simpa using hq.conj h₀⁻¹)
  let h₀₃ : W₀ := ⟨h₀, hcl_le_W₀ hh₀_cl⟩
  have hh₀₃_cl : h₀₃ ∈ Subgroup.closure ({r₃, q₃} : Set W₀) := by
    refine Subgroup.closure_induction
      (p := fun y hy ↦ (⟨y, hcl_le_W₀ hy⟩ : W₀) ∈ Subgroup.closure ({r₃, q₃} : Set W₀))
      (fun y hy ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy1 | hy2
        · have : (⟨y, hcl_le_W₀ (Subgroup.subset_closure (by simp [hy1]))⟩ : W₀) = r₃ :=
            Subtype.ext hy1
          rw [this]; exact Subgroup.subset_closure (by simp)
        · have : (⟨y, hcl_le_W₀ (Subgroup.subset_closure (by simp [hy2]))⟩ : W₀) = q₃ :=
            Subtype.ext hy2
          rw [this]; exact Subgroup.subset_closure (by simp))
      (by convert Subgroup.one_mem _)
      (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
      (fun a _ ha ↦ Subgroup.inv_mem _ ha) hh₀_cl
  have hlen_eq3 : ∀ x : W₀, cs₃.length x = (cs.reflectionSubgroupSystem hW₀).length x := by
    intro x; apply le_antisymm
    · obtain ⟨ω, hω, hx⟩ := (cs.reflectionSubgroupSystem hW₀).exists_isReduced x; subst hx
      have hprod :
          cs₃.wordProd (ω.map e3.symm) = (cs.reflectionSubgroupSystem hW₀).wordProd ω := by
        clear hω; induction ω with
        | nil => simp
        | cons b l ih => simp [cs₃, CoxeterSystem.wordProd_cons, ih]
      rw [hω.eq, ← List.length_map e3.symm, ← hprod]; exact cs₃.length_wordProd_le _
    · obtain ⟨ω, hω, hx⟩ := cs₃.exists_isReduced x; subst hx
      have hprod : (cs.reflectionSubgroupSystem hW₀).wordProd (ω.map e3) = cs₃.wordProd ω := by
        clear hω; induction ω with
        | nil => simp
        | cons b l ih => simp [cs₃, CoxeterSystem.wordProd_cons, ih]
      rw [hω.eq, ← List.length_map e3, ← hprod]
      exact (cs.reflectionSubgroupSystem hW₀).length_wordProd_le _
  have hsub_iff3 : ∀ (z t : W₀), t ∈ cs₃.leftInversions z ↔ t.1 ∈ cs.leftInversions z.1 := by
    intro z t
    have hmem : t.1 ∈ cs.subLeftInversions W₀ z.1 ↔ t.1 ∈ cs.leftInversions z.1 := by
      simp [cs.mem_subLeftInversions, t.2]
    rw [← hmem, cs.subLeftInversions_eq_image_reflectionSubgroupSystem hW₀ z,
      Subtype.val_injective.mem_set_image]
    simp only [cs₃, CoxeterSystem.mem_leftInversions]
    exact ⟨fun ⟨⟨w, i, hi⟩, hlt⟩ ↦ ⟨⟨w, e3 i, by simpa using hi⟩, by rwa [← hlen_eq3, ← hlen_eq3]⟩,
           fun ⟨⟨w, i, hi⟩, hlt⟩ ↦ ⟨⟨w, e3.symm i, by simpa using hi⟩, by rwa [hlen_eq3, hlen_eq3]⟩⟩
  have hr₀_refl3 : cs₃.IsReflection (h₀₃⁻¹ * r₃ * h₀₃) := by simpa using hr₃.conj h₀₃⁻¹
  have hq₀_refl3 : cs₃.IsReflection (h₀₃⁻¹ * q₃ * h₀₃) := by simpa using hq₃.conj h₀₃⁻¹
  have hr₀_can3 :
      h₀₃⁻¹ * r₃ * h₀₃ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₃, q₃} : Set W₀)) := by
    refine cs₃.mem_canonicalGenerators.mpr ⟨hr₀_refl3,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀₃_cl)
        (Subgroup.subset_closure (by simp))) hh₀₃_cl, ?_⟩
    ext t
    simp only [cs₃.mem_subLeftInversions, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht_in, ht_cl⟩
      have ht_clW : t.1 ∈ Subgroup.closure ({r, q} : Set W) := by
        refine Subgroup.closure_induction
          (p := fun y _ ↦ y.1 ∈ Subgroup.closure ({r, q} : Set W))
          (fun y hy ↦ by
            rcases hy with rfl | rfl
            · exact Subgroup.subset_closure (by simp [r₃])
            · exact Subgroup.subset_closure (by simp [q₃]))
          (Subgroup.one_mem _)
          (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
          (fun a _ ha ↦ Subgroup.inv_mem _ ha) ht_cl
      have ht_subW : t.1 ∈ cs.subLeftInversions (Subgroup.closure ({r, q} : Set W))
          (h₀⁻¹ * r * h₀) :=
        cs.mem_subLeftInversions.mpr ⟨(hsub_iff3 _ t).mp ht_in, ht_clW⟩
      rw [(cs.mem_canonicalGenerators.mp hr₀_can_W).2.2, Set.mem_singleton_iff] at ht_subW
      exact Subtype.ext ht_subW
    · rintro rfl
      refine ⟨?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀₃_cl)
        (Subgroup.subset_closure (by simp))) hh₀₃_cl⟩
      rw [cs₃.mem_leftInversions]
      refine ⟨hr₀_refl3, ?_⟩
      rw [hr₀_refl3.mul_self, cs₃.length_one]
      exact hr₀_refl3.odd_length.pos
  have hq₀_can3 :
      h₀₃⁻¹ * q₃ * h₀₃ ∈ cs₃.canonicalGenerators (Subgroup.closure ({r₃, q₃} : Set W₀)) := by
    refine cs₃.mem_canonicalGenerators.mpr ⟨hq₀_refl3,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀₃_cl)
        (Subgroup.subset_closure (by simp))) hh₀₃_cl, ?_⟩
    ext t
    simp only [cs₃.mem_subLeftInversions, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht_in, ht_cl⟩
      have ht_clW : t.1 ∈ Subgroup.closure ({r, q} : Set W) := by
        refine Subgroup.closure_induction
          (p := fun y _ ↦ y.1 ∈ Subgroup.closure ({r, q} : Set W))
          (fun y hy ↦ by
            rcases hy with rfl | rfl
            · exact Subgroup.subset_closure (by simp [r₃])
            · exact Subgroup.subset_closure (by simp [q₃]))
          (Subgroup.one_mem _)
          (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
          (fun a _ ha ↦ Subgroup.inv_mem _ ha) ht_cl
      have ht_subW : t.1 ∈ cs.subLeftInversions (Subgroup.closure ({r, q} : Set W))
          (h₀⁻¹ * q * h₀) :=
        cs.mem_subLeftInversions.mpr ⟨(hsub_iff3 _ t).mp ht_in, ht_clW⟩
      rw [(cs.mem_canonicalGenerators.mp hq₀_can_W).2.2, Set.mem_singleton_iff] at ht_subW
      exact Subtype.ext ht_subW
    · rintro rfl
      refine ⟨?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hh₀₃_cl)
        (Subgroup.subset_closure (by simp))) hh₀₃_cl⟩
      rw [cs₃.mem_leftInversions]
      refine ⟨hq₀_refl3, ?_⟩
      rw [hq₀_refl3.mul_self, cs₃.length_one]
      exact hq₀_refl3.odd_length.pos
  have hconj_not_W₀ : ∀ {s : W} (hsW₀ : s ∈ W₀) (hsR : cs.IsReflection s),
      h₀⁻¹ * s * h₀ ∉ cs.leftInversions (h₀⁻¹ * g) →
      h₀₃⁻¹ * (⟨s, hsW₀⟩ : W₀) * h₀₃ ∉ cs₃.leftInversions (h₀₃⁻¹ * g₃) := by
    intro s hsW₀ hsR hs_not h_in
    apply hs_not
    rw [← cs.wallSeparatesVertices_one_iff]
    rw [← cs₃.wallSeparatesVertices_one_iff] at h_in
    have h1 :=
      (cs₃.wallSeparatesVertices_mul_left_iff h₀₃ (h₀₃⁻¹ * ⟨s, hsW₀⟩ * h₀₃) 1 (h₀₃⁻¹ * g₃)).mpr h_in
    have hinv : h₀₃ * (h₀₃⁻¹ * ⟨s, hsW₀⟩ * h₀₃) * h₀₃⁻¹ = ⟨s, hsW₀⟩ := by group
    have hg_eq : h₀₃ * (h₀₃⁻¹ * g₃) = g₃ := by group
    rw [hinv, mul_one, hg_eq, cs₃.wallSeparatesVertices_iff] at h1
    have h2 := cs.wallSeparatesVertices_mul_left_iff h₀ (h₀⁻¹ * s * h₀) 1 (h₀⁻¹ * g)
    have hinv2 : h₀ * (h₀⁻¹ * s * h₀) * h₀⁻¹ = s := by group
    have hg_eq2 : h₀ * (h₀⁻¹ * g) = g := by group
    rw [hinv2, mul_one, hg_eq2, cs.wallSeparatesVertices_iff] at h2
    rw [← h2]; refine ⟨hsR, ?_⟩
    rw [← hsub_iff3 h₀₃ ⟨s, hsW₀⟩, ← hg₃ ⟨s, hsW₀⟩]
    exact h1.2
  have hr₀_not3 : h₀₃⁻¹ * r₃ * h₀₃ ∉ cs₃.leftInversions (h₀₃⁻¹ * g₃) :=
    hconj_not_W₀ hrW₀ hr hr₀_not_W
  have hq₀_not3 : h₀₃⁻¹ * q₃ * h₀₃ ∉ cs₃.leftInversions (h₀₃⁻¹ * g₃) :=
    hconj_not_W₀ hqW₀ hq hq₀_not_W
  have hsharp₃ : IsSharpAngled cs₃ r₃ q₃ := by
    have hwi₃ : cs₃.WallsIntersect r₃ q₃ := by
      rw [cs₃.wallsIntersect_iff_finite_closure hr₃ hq₃
        (fun h ↦ hsharp.1.2.2.1 (congrArg Subtype.val h))]
      have hfin_W : (Subgroup.closure ({r, q} : Set W) : Set W).Finite :=
        (cs.wallsIntersect_iff_finite_closure hr hq hsharp.1.2.2.1).mp hsharp.1
      refine (hfin_W.preimage Subtype.val_injective.injOn).subset ?_
      have hsub_cl : Subgroup.closure ({r₃, q₃} : Set W₀) ≤
          (Subgroup.closure ({r, q} : Set W)).comap W₀.subtype := by
        rw [Subgroup.closure_le]
        intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact Subgroup.subset_closure (by simp : r ∈ ({r, q} : Set W))
        · exact Subgroup.subset_closure (by simp : q ∈ ({r, q} : Set W))
      exact hsub_cl
    have hnc₃ : ¬ Commute r₃ q₃ := fun h ↦ hsharp.2.1 (congrArg Subtype.val h)
    refine ⟨hwi₃, hnc₃, ?_⟩
    let H₀ : Subgroup W₀ := Subgroup.closure ({r₃, q₃} : Set W₀)
    have hH₀_fin : (H₀ : Set W₀).Finite :=
      (cs₃.wallsIntersect_iff_finite_closure hr₃ hq₃ (fun h ↦ hnc₃ (h ▸ Commute.refl q₃))).mp hwi₃
    have hH₀_refl : cs₃.IsReflectionSubgroup H₀ :=
      cs₃.isReflectionSubgroup_iff_exists_subset.mpr
        ⟨{r₃, q₃}, by
          intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with hy1 | hy2; exacts [hy1 ▸ hr₃, hy2 ▸ hq₃], rfl⟩
    have hH₀_dih : cs₃.IsDihedralReflectionSubgroup H₀ := by
      refine ⟨hH₀_refl, ?_⟩
      have hgen_refl : ∀ y ∈ ({r₃, q₃} : Set W₀), cs₃.IsReflection y := by
        intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with hy1 | hy2; exacts [hy1 ▸ hr₃, hy2 ▸ hq₃]
      have hle2 : (cs₃.canonicalGenerators H₀).ncard ≤ 2 :=
        (cs₃.ncard_canonicalGenerators_le_ncard hgen_refl (Set.toFinite _)).trans
          ((Set.ncard_insert_le r₃ {q₃}).trans (by rw [Set.ncard_singleton]))
      have hcan0_fin := cs₃.finite_canonicalGenerators_of_finite hgen_refl (Set.toFinite _)
      by_contra hne2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          (by omega : (cs₃.canonicalGenerators H₀).ncard ≤ 1) with hn0 | hn1
      · have hbot : H₀ = ⊥ := by
          rw [← cs₃.closure_canonicalGenerators_eq hH₀_refl,
            (Set.ncard_eq_zero hcan0_fin).mp hn0, Subgroup.closure_empty]
        exact isReflection_ne_one cs₃ hr₃
          (Subgroup.mem_bot.mp (hbot ▸ Subgroup.subset_closure (by simp)))
      · obtain ⟨t, ht_eq⟩ := Set.ncard_eq_one.mp hn1
        have hcomm_H₀ : ∀ x ∈ H₀, ∀ y ∈ H₀, x * y = y * x := by
          intro x hx y hy
          rw [← cs₃.closure_canonicalGenerators_eq hH₀_refl, ht_eq] at hx hy
          have hpow : ∀ z ∈ Subgroup.closure ({t} : Set W₀), ∃ k : ℤ, z = t ^ k := by
            intro z hz
            refine Subgroup.closure_induction (p := fun w _ ↦ ∃ k : ℤ, w = t ^ k)
              (fun w hw ↦ ⟨1, by simp at hw; simp [hw]⟩) ⟨0, by simp⟩
              (fun a b _ _ ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ ⟨ka + kb, by rw [hka, hkb, zpow_add]⟩)
              (fun a _ ⟨ka, hka⟩ ↦ ⟨-ka, by rw [hka, zpow_neg]⟩) hz
          obtain ⟨kx, rfl⟩ := hpow x hx
          obtain ⟨ky, rfl⟩ := hpow y hy
          rw [← zpow_add, ← zpow_add, add_comm]
        exact hnc₃ (hcomm_H₀ r₃ (Subgroup.subset_closure (by simp))
          q₃ (Subgroup.subset_closure (by simp)))
    have hH₀_max : cs₃.IsMaxDihedralReflectionSubgroup H₀ := by
      refine ⟨hH₀_dih, fun K hK_dih hH₀_K ↦ ?_⟩
      apply le_antisymm hH₀_K
      obtain ⟨a_W, i_W, j_W, ha_r, ha_q⟩ := hsharp.2.2
      have hi_W_j_W : i_W ≠ j_W := fun h ↦ hsharp.1.2.2.1 (by
        have h1 : a_W * r * a_W⁻¹ = a_W * q * a_W⁻¹ := by rw [ha_r, ha_q, h]
        have h2 : a_W⁻¹ * (a_W * r * a_W⁻¹) * a_W = a_W⁻¹ * (a_W * q * a_W⁻¹) * a_W := by rw [h1]
        simpa [mul_assoc] using h2)
      let P_W := (cs.parabolic ({i_W, j_W} : Set B)).map (MulAut.conj a_W⁻¹ : W →* W)
      have hP_W_max := cs.isMaxDihedralReflectionSubgroup_conj_parabolic hi_W_j_W a_W⁻¹
      let K_W : Subgroup W := K.map W₀.subtype
      have hK_W_refl : cs.IsReflectionSubgroup K_W := by
        refine cs.isReflectionSubgroup_iff_exists_subset.mpr
          ⟨Subtype.val '' cs₃.canonicalGenerators K, ?_, ?_⟩
        · rintro _ ⟨t, ht, rfl⟩
          have htR : cs₃.IsReflection t := (cs₃.mem_canonicalGenerators.mp ht).1
          rw [reindex_isReflection_iff, cs.reflectionSubgroupSystem_isReflection_iff] at htR
          exact htR
        · apply le_antisymm
          · rw [Subgroup.closure_le]; rintro _ ⟨t, ht, rfl⟩
            exact ⟨t,
              (cs₃.closure_canonicalGenerators_eq hK_dih.1).symm ▸ Subgroup.subset_closure ht, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩
            rw [← cs₃.closure_canonicalGenerators_eq hK_dih.1] at hx
            refine Subgroup.closure_induction
              (p := fun y _ ↦ y.1 ∈ Subgroup.closure (Subtype.val '' cs₃.canonicalGenerators K))
              (fun y hy ↦ Subgroup.subset_closure ⟨y, hy, rfl⟩)
              (Subgroup.one_mem _)
              (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
              (fun a _ ha ↦ Subgroup.inv_mem _ ha) hx
      have hP_W_le_K_W : P_W ≤ K_W := by
        rintro _ ⟨x, hxP, rfl⟩
        have hP_cl : cs.parabolic ({i_W, j_W} : Set B) =
            Subgroup.closure ({cs.simple i_W, cs.simple j_W} : Set W) := by
          apply le_antisymm
          · rintro y hy
            obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hy
            clear hy
            induction ω with
            | nil => exact Subgroup.one_mem _
            | cons k l ih =>
              rw [cs.wordProd_cons]
              refine Subgroup.mul_mem _ ?_ (ih fun b hb ↦ hω b (by simp [hb]))
              rcases hω k (by simp) with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
          · rw [Subgroup.closure_le]; rintro y (rfl | rfl) <;>
              exact cs.simple_mem_parabolic (by simp)
        rw [hP_cl] at hxP
        refine Subgroup.closure_induction
          (p := fun y _ ↦ (MulAut.conj a_W⁻¹ : W →* W) y ∈ K_W)
          (fun y hy ↦ by
            rcases hy with rfl | rfl
            · have : (MulAut.conj a_W⁻¹ : W →* W) (cs.simple i_W) = r := by
                rw [← ha_r]; simp [mul_assoc]
              rw [this]; exact ⟨r₃, hH₀_K (Subgroup.subset_closure (by simp)), rfl⟩
            · have : (MulAut.conj a_W⁻¹ : W →* W) (cs.simple j_W) = q := by
                rw [← ha_q]; simp [mul_assoc]
              rw [this]; exact ⟨q₃, hH₀_K (Subgroup.subset_closure (by simp)), rfl⟩)
          (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_mul]; exact K_W.mul_mem ha hb)
          (fun a _ ha ↦ by rw [map_inv]; exact K_W.inv_mem ha) hxP
      have hK_W_dih : cs.IsDihedralReflectionSubgroup K_W := by
        refine ⟨hK_W_refl, ?_⟩
        have hcanK_fin : (cs₃.canonicalGenerators K).Finite :=
          Set.finite_of_ncard_ne_zero (by rw [hK_dih.2]; exact two_ne_zero)
        have himg_refl : ∀ z ∈ (Subtype.val '' cs₃.canonicalGenerators K), cs.IsReflection z := by
          rintro _ ⟨t, ht, rfl⟩
          have htR := (cs₃.mem_canonicalGenerators.mp ht).1
          rw [reindex_isReflection_iff, cs.reflectionSubgroupSystem_isReflection_iff] at htR
          exact htR
        have hK_W_cl : K_W = Subgroup.closure (Subtype.val '' cs₃.canonicalGenerators K) := by
          apply le_antisymm
          · rintro _ ⟨x, hx, rfl⟩
            rw [← cs₃.closure_canonicalGenerators_eq hK_dih.1] at hx
            refine Subgroup.closure_induction
              (p := fun y _ ↦ y.1 ∈ Subgroup.closure (Subtype.val '' cs₃.canonicalGenerators K))
              (fun y hy ↦ Subgroup.subset_closure ⟨y, hy, rfl⟩)
              (Subgroup.one_mem _)
              (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
              (fun a _ ha ↦ Subgroup.inv_mem _ ha) hx
          · rw [Subgroup.closure_le]; rintro _ ⟨t, ht, rfl⟩
            exact ⟨t,
              (cs₃.closure_canonicalGenerators_eq hK_dih.1).symm ▸ Subgroup.subset_closure ht, rfl⟩
        have hle2 : (cs.canonicalGenerators K_W).ncard ≤ 2 := by
          rw [hK_W_cl]
          refine (cs.ncard_canonicalGenerators_le_ncard himg_refl (hcanK_fin.image _)).trans ?_
          exact (Set.ncard_image_le hcanK_fin).trans hK_dih.2.le
        have hcanKW_fin : (cs.canonicalGenerators K_W).Finite := by
          rw [hK_W_cl]
          exact cs.finite_canonicalGenerators_of_finite himg_refl (hcanK_fin.image _)
        by_contra hne2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
          (by omega : (cs.canonicalGenerators K_W).ncard ≤ 1) with hn0 | hn1
        · have hbot : K_W = ⊥ := by
            rw [← cs.closure_canonicalGenerators_eq hK_W_refl,
              (Set.ncard_eq_zero hcanKW_fin).mp hn0, Subgroup.closure_empty]
          exact isReflection_ne_one cs hr
            (Subgroup.mem_bot.mp (hbot ▸ hP_W_le_K_W
              ⟨cs.simple i_W, cs.simple_mem_parabolic (by simp),
                by rw [← ha_r]; simp [mul_assoc]⟩))
        · obtain ⟨t, ht_eq⟩ := Set.ncard_eq_one.mp hn1
          have hcomm_KW : ∀ x ∈ K_W, ∀ y ∈ K_W, x * y = y * x := by
            intro x hx y hy
            rw [← cs.closure_canonicalGenerators_eq hK_W_refl, ht_eq] at hx hy
            have hpow : ∀ z ∈ Subgroup.closure ({t} : Set W), ∃ k : ℤ, z = t ^ k := by
              intro z hz
              refine Subgroup.closure_induction (p := fun w _ ↦ ∃ k : ℤ, w = t ^ k)
                (fun w hw ↦ ⟨1, by simp at hw; simp [hw]⟩) ⟨0, by simp⟩
                (fun a b _ _ ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ ⟨ka + kb, by rw [hka, hkb, zpow_add]⟩)
                (fun a _ ⟨ka, hka⟩ ↦ ⟨-ka, by rw [hka, zpow_neg]⟩) hz
            obtain ⟨kx, rfl⟩ := hpow x hx
            obtain ⟨ky, rfl⟩ := hpow y hy
            rw [← zpow_add, ← zpow_add, add_comm]
          have hr_KW : r ∈ K_W := ⟨r₃, hH₀_K (Subgroup.subset_closure (by simp)), rfl⟩
          have hq_KW : q ∈ K_W := ⟨q₃, hH₀_K (Subgroup.subset_closure (by simp)), rfl⟩
          exact hsharp.2.1 (hcomm_KW r hr_KW q hq_KW)
      have hK_W_eq : K_W = P_W := (hP_W_max.2 K_W hK_W_dih hP_W_le_K_W).symm
      intro k hkK
      have hk_PW : k.1 ∈ P_W := hK_W_eq ▸ ⟨k, hkK, rfl⟩
      obtain ⟨x, hxP, hxk⟩ := hk_PW
      have hP_cl : cs.parabolic ({i_W, j_W} : Set B) =
          Subgroup.closure ({cs.simple i_W, cs.simple j_W} : Set W) := by
        apply le_antisymm
        · rintro y hy
          obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hy
          clear hy
          induction ω with
          | nil => exact Subgroup.one_mem _
          | cons k l ih =>
            rw [cs.wordProd_cons]
            refine Subgroup.mul_mem _ ?_ (ih fun b hb ↦ hω b (by simp [hb]))
            rcases hω k (by simp) with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
        · rw [Subgroup.closure_le]; rintro y (rfl | rfl) <;>
            exact cs.simple_mem_parabolic (by simp)
      rw [hP_cl] at hxP
      have hmem_H₀ : ∀ y (hy : y ∈ Subgroup.closure ({cs.simple i_W, cs.simple j_W} : Set W))
          (hyW₀ : (MulAut.conj a_W⁻¹ : W →* W) y ∈ W₀),
          (⟨(MulAut.conj a_W⁻¹ : W →* W) y, hyW₀⟩ : W₀) ∈ H₀ := by
        intro y hy
        refine Subgroup.closure_induction
          (p := fun z _ ↦ ∀ hzW₀ : (MulAut.conj a_W⁻¹ : W →* W) z ∈ W₀,
            (⟨(MulAut.conj a_W⁻¹ : W →* W) z, hzW₀⟩ : W₀) ∈ H₀)
          (fun z hz hzW₀ ↦ by
            rcases hz with rfl | rfl
            · have : (⟨(MulAut.conj a_W⁻¹ : W →* W) (cs.simple i_W), hzW₀⟩ : W₀) = r₃ := by
                ext; dsimp only [r₃]; rw [← ha_r]; simp [mul_assoc]
              rw [this]; exact Subgroup.subset_closure (by simp)
            · have : (⟨(MulAut.conj a_W⁻¹ : W →* W) (cs.simple j_W), hzW₀⟩ : W₀) = q₃ := by
                ext; dsimp only [q₃]; rw [← ha_q]; simp [mul_assoc]
              rw [this]; exact Subgroup.subset_closure (by simp))
          (fun hzW₀ ↦ by
            have : (⟨(MulAut.conj a_W⁻¹ : W →* W) 1, hzW₀⟩ : W₀) = 1 := by ext; simp
            rw [this]; exact Subgroup.one_mem _)
          (fun a b _ _ ha hb habW₀ ↦ by
            have haW₀ : (MulAut.conj a_W⁻¹ : W →* W) a ∈ W₀ := by
              have : (MulAut.conj a_W⁻¹ : W →* W) a ∈ K_W := by
                rw [hK_W_eq]; exact ⟨a, hP_cl ▸ ‹a ∈ _›, rfl⟩
              obtain ⟨za, _, hza⟩ := this; exact hza ▸ za.2
            have hbW₀ : (MulAut.conj a_W⁻¹ : W →* W) b ∈ W₀ := by
              have : (MulAut.conj a_W⁻¹ : W →* W) b ∈ K_W := by
                rw [hK_W_eq]; exact ⟨b, hP_cl ▸ ‹b ∈ _›, rfl⟩
              obtain ⟨zb, _, hzb⟩ := this; exact hzb ▸ zb.2
            have heq : (⟨(MulAut.conj a_W⁻¹ : W →* W) (a * b), habW₀⟩ : W₀) =
                ⟨(MulAut.conj a_W⁻¹ : W →* W) a, haW₀⟩ *
                  ⟨(MulAut.conj a_W⁻¹ : W →* W) b, hbW₀⟩ := by
              ext; simp [map_mul]
            rw [heq]; exact H₀.mul_mem (ha haW₀) (hb hbW₀))
          (fun a _ ha haW₀ ↦ by
            have haW₀' : (MulAut.conj a_W⁻¹ : W →* W) a ∈ W₀ := by
              have : (MulAut.conj a_W⁻¹ : W →* W) a ∈ K_W := by
                rw [hK_W_eq]; exact ⟨a, hP_cl ▸ ‹a ∈ _›, rfl⟩
              obtain ⟨za, _, hza⟩ := this; exact hza ▸ za.2
            have heq : (⟨(MulAut.conj a_W⁻¹ : W →* W) a⁻¹, haW₀⟩ : W₀) =
                (⟨(MulAut.conj a_W⁻¹ : W →* W) a, haW₀'⟩ : W₀)⁻¹ := by
              ext; simp [map_inv]
            rw [heq]; exact H₀.inv_mem (ha haW₀')) hy
      have hres := hmem_H₀ x hxP (hxk ▸ k.2)
      have hk_eq : (⟨(MulAut.conj a_W⁻¹ : W →* W) x, hxk ▸ k.2⟩ : W₀) = k := Subtype.ext hxk
      rwa [hk_eq] at hres
    obtain ⟨i, j, v, hij, hM3_ne, _, hH₀_conj, _, _⟩ :=
      cs₃.exists_conj_parabolic_of_isMaxDihedral_finite hH₀_max hH₀_fin
    let P_ij := cs₃.parabolic ({i, j} : Set (Fin 3))
    have hs₁_mem : v⁻¹ * r₃ * v ∈ P_ij := by
      have hrH : r₃ ∈ H₀ := Subgroup.subset_closure (by simp)
      rw [hH₀_conj] at hrH
      obtain ⟨y, hyP, hy_eq⟩ := hrH
      have : v⁻¹ * r₃ * v = y := by
        rw [← hy_eq]; simp [mul_assoc]
      rwa [this]
    have hs₂_mem : v⁻¹ * q₃ * v ∈ P_ij := by
      have hqH : q₃ ∈ H₀ := Subgroup.subset_closure (by simp)
      rw [hH₀_conj] at hqH
      obtain ⟨y, hyP, hy_eq⟩ := hqH
      have : v⁻¹ * q₃ * v = y := by
        rw [← hy_eq]; simp [mul_assoc]
      rwa [this]
    have hm3_ge3 : 3 ≤ M₃ i j := by
      have hne0 : M₃ i j ≠ 0 := hM3_ne
      have hne1 : M₃ i j ≠ 1 := M₃.off_diagonal i j hij
      have hne2 : M₃ i j ≠ 2 := by
        intro h2; apply hnc₃
        have hord := cs₃.orderOf_simple_mul_simple i j
        rw [h2] at hord
        have hsq : (cs₃.simple i * cs₃.simple j) ^ 2 = 1 := by
          rw [← hord]; exact pow_orderOf_eq_one _
        have h1 : (cs₃.simple i * cs₃.simple j) * (cs₃.simple i * cs₃.simple j) = 1 := by
          simpa [sq] using hsq
        have hcomm_s : cs₃.simple i * cs₃.simple j = cs₃.simple j * cs₃.simple i := by
          calc
            cs₃.simple i * cs₃.simple j =
                cs₃.simple i * ((cs₃.simple i * cs₃.simple j) * (cs₃.simple i * cs₃.simple j)) *
                  cs₃.simple j := by rw [h1, mul_one]
            _ = ((cs₃.simple i * cs₃.simple i) * (cs₃.simple j * cs₃.simple i)) *
                  (cs₃.simple j * cs₃.simple j) := by simp [mul_assoc]
            _ = cs₃.simple j * cs₃.simple i := by simp [cs₃.simple_mul_simple_self]
        have hcomm_P : ∀ x ∈ P_ij, ∀ y ∈ P_ij, x * y = y * x := by
          intro x hx y hy
          obtain ⟨ωx, hωx, rfl⟩ := cs₃.exists_wordProd_eq_of_mem_parabolic hx
          obtain ⟨ωy, hωy, rfl⟩ := cs₃.exists_wordProd_eq_of_mem_parabolic hy
          have hcomm_gen : ∀ a ∈ ({i, j} : Set (Fin 3)), ∀ b ∈ ({i, j} : Set (Fin 3)),
              cs₃.simple a * cs₃.simple b = cs₃.simple b * cs₃.simple a := by
            rintro a (rfl | rfl) b (rfl | rfl)
            exacts [rfl, hcomm_s, hcomm_s.symm, rfl]
          have hcomm_left : ∀ (a : Fin 3) (ha : a ∈ ({i, j} : Set (Fin 3))) (ω : List (Fin 3)),
              (∀ b ∈ ω, b ∈ ({i, j} : Set (Fin 3))) →
              cs₃.simple a * cs₃.wordProd ω = cs₃.wordProd ω * cs₃.simple a := by
            intro a ha ω hω
            induction ω with
            | nil => simp
            | cons b l ihl =>
              rw [cs₃.wordProd_cons, ← mul_assoc, hcomm_gen a ha b (hω b (by simp)),
                mul_assoc, ihl (fun c hc ↦ hω c (by simp [hc])), ← mul_assoc]
          clear hx hy
          induction ωx with
          | nil => simp
          | cons a l ihx =>
            rw [cs₃.wordProd_cons, mul_assoc, ihx (fun c hc ↦ hωx c (by simp [hc])),
              ← mul_assoc, hcomm_left a (hωx a (by simp)) ωy hωy, mul_assoc]
        have h1' : v⁻¹ * (r₃ * q₃) * v = v⁻¹ * (q₃ * r₃) * v := by
          calc
            v⁻¹ * (r₃ * q₃) * v = (v⁻¹ * r₃ * v) * (v⁻¹ * q₃ * v) := by group
            _ = (v⁻¹ * q₃ * v) * (v⁻¹ * r₃ * v) := hcomm_P _ hs₁_mem _ hs₂_mem
            _ = v⁻¹ * (q₃ * r₃) * v := by group
        have h2' : v * (v⁻¹ * (r₃ * q₃) * v) * v⁻¹ = v * (v⁻¹ * (q₃ * r₃) * v) * v⁻¹ := by
          rw [h1']
        simpa [Commute, SemiconjBy, mul_assoc] using h2'
      omega
    set m := M₃ i j
    let t_i : W := (e3 i : W)
    let t_j : W := (e3 j : W)
    have ht_i_can : t_i ∈ cs.canonicalGenerators W₀ := (e3 i).2
    have ht_j_can : t_j ∈ cs.canonicalGenerators W₀ := (e3 j).2
    have ht_ij_ne : t_i ≠ t_j := fun h ↦ hij (e3.injective (Subtype.ext h))
    have hm_ord : orderOf (t_i * t_j) = m := by
      simp [m, M₃, CoxeterMatrix.reindex, CoxeterSystem.reflectionSubgroupMatrix_apply, t_i, t_j]
    let β_i := cs.reflectionOfPosRoot.symm ⟨t_i, (cs.mem_canonicalGenerators.mp ht_i_can).1⟩
    let β_j := cs.reflectionOfPosRoot.symm ⟨t_j, (cs.mem_canonicalGenerators.mp ht_j_can).1⟩
    have hβ_i : (cs.reflectionOfPosRoot β_i).1 = t_i := by simp [β_i]
    have hβ_j : (cs.reflectionOfPosRoot β_j).1 = t_j := by simp [β_j]
    have hform_tij : M.geometricForm β_i.1 β_j.1 = -Real.cos (Real.pi / (m : ℝ)) := by
      rw [← hm_ord]
      exact geometricForm_canonicalGenerators_eq_neg_cos cs hW₀ ht_i_can ht_j_can ht_ij_ne
        (hm_ord.symm ▸ hm3_ge3)
    let α₁ := cs₃.reflectionOfPosRoot.symm ⟨v⁻¹ * r₃ * v, by simpa using hr₃.conj v⁻¹⟩
    let α₂ := cs₃.reflectionOfPosRoot.symm ⟨v⁻¹ * q₃ * v, by simpa using hq₃.conj v⁻¹⟩
    have hα₁ : (cs₃.reflectionOfPosRoot α₁).1 = v⁻¹ * r₃ * v := by simp [α₁]
    have hα₂ : (cs₃.reflectionOfPosRoot α₂).1 = v⁻¹ * q₃ * v := by simp [α₂]
    obtain ⟨a, ha_lt, ha_eq⟩ := dihed_posRoot_has_index cs₃ hij hm3_ge3 hs₁_mem hα₁
    obtain ⟨b, hb_lt, hb_eq⟩ := dihed_posRoot_has_index cs₃ hij hm3_ge3 hs₂_mem hα₂
    set θ := Real.pi / (m : ℝ)
    let γ₁_vec : B →₀ ℝ :=
      (Real.sin (((a + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • β_i.1 +
        (Real.sin ((a : ℝ) * θ) / Real.sin θ) • β_j.1
    let γ₂_vec : B →₀ ℝ :=
      (Real.sin (((b + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • β_i.1 +
        (Real.sin ((b : ℝ) * θ) / Real.sin θ) • β_j.1
    have hform_lift : M.geometricForm γ₁_vec γ₂_vec = M₃.geometricForm α₁.1 α₂.1 := by
      have h00_W : M.geometricForm β_i.1 β_i.1 = 1 :=
        cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β_i.2).1
      have h11_W : M.geometricForm β_j.1 β_j.1 = 1 :=
        cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β_j.2).1
      have h00_3 : M₃.geometricForm (Finsupp.single i 1) (Finsupp.single i 1) = 1 := by
        simp [CoxeterMatrix.geometricForm_single_single]
      have h11_3 : M₃.geometricForm (Finsupp.single j 1) (Finsupp.single j 1) = 1 := by
        simp [CoxeterMatrix.geometricForm_single_single]
      have h01_3 : M₃.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) =
          -Real.cos θ := by simp [CoxeterMatrix.geometricForm_single_single, θ, m]
      rw [ha_eq, hb_eq]
      simp only [γ₁_vec, γ₂_vec, θ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, h00_W, h11_W, hform_tij, M.geometricForm_comm β_j.1 β_i.1,
        h00_3, h11_3, h01_3, M₃.geometricForm_comm (Finsupp.single j 1) (Finsupp.single i 1)]
    have hφ_i : W₀.subtype (cs₃.simple i) = t_i := by
      simp [cs₃, cs.reflectionSubgroupSystem_simple, t_i]
    have hφ_j : W₀.subtype (cs₃.simple j) = t_j := by
      simp [cs₃, cs.reflectionSubgroupSystem_simple, t_j]
    obtain ⟨hγ₁_root, hγ₁_ref⟩ := dihed_ray_lift_posRoot cs cs₃ hij hm3_ge3 hs₁_mem hα₁
      ha_lt ha_eq hβ_i hβ_j hform_tij W₀.subtype hφ_i hφ_j
    obtain ⟨hγ₂_root, hγ₂_ref⟩ := dihed_ray_lift_posRoot cs cs₃ hij hm3_ge3 hs₂_mem hα₂
      hb_lt hb_eq hβ_i hβ_j hform_tij W₀.subtype hφ_i hφ_j
    obtain ⟨a_W, i_W, j_W, ha_r, ha_q⟩ := hsharp.2.2
    let g_conj := a_W * v.1
    have hg_r : g_conj * (cs.reflectionOfPosRoot ⟨γ₁_vec, hγ₁_root⟩).1 * g_conj⁻¹ =
        cs.simple i_W := by
      rw [hγ₁_ref]
      have hv_r : W₀.subtype (v⁻¹ * r₃ * v) = v⁻¹.1 * r * v.1 := rfl
      rw [hv_r, ← ha_r]; simp [g_conj, mul_assoc, mul_inv_rev]
    have hg_q : g_conj * (cs.reflectionOfPosRoot ⟨γ₂_vec, hγ₂_root⟩).1 * g_conj⁻¹ =
        cs.simple j_W := by
      rw [hγ₂_ref]
      have hv_q : W₀.subtype (v⁻¹ * q₃ * v) = v⁻¹.1 * q * v.1 := rfl
      rw [hv_q, ← ha_q]; simp [g_conj, mul_assoc, mul_inv_rev]
    have hrep1 : cs.geometricRepresentation g_conj γ₁_vec = Finsupp.single i_W 1 ∨
        cs.geometricRepresentation g_conj γ₁_vec = -Finsupp.single i_W 1 := by
      have href : (cs.reflectionOfPosRoot ⟨Finsupp.single i_W 1,
          cs.single_mem_posGeometricRoots i_W⟩).1 =
          g_conj * (cs.reflectionOfPosRoot ⟨γ₁_vec, hγ₁_root⟩).1 * g_conj⁻¹ := by
        rw [cs.reflectionOfPosRoot_single, hg_r]
      have horb := (cs.geometricRepresentation_apply_mem_geometricRoots_iff g_conj).mpr
        (cs.mem_posGeometricRoots.mp hγ₁_root).1
      by_cases hpos : cs.geometricRepresentation g_conj γ₁_vec ∈ cs.posGeometricRoots
      · left
        have href_pos : (cs.reflectionOfPosRoot ⟨_, hpos⟩).1 =
            g_conj * (cs.reflectionOfPosRoot ⟨γ₁_vec, hγ₁_root⟩).1 * g_conj⁻¹ :=
          reflectionOfPosRoot_conj_apply cs (u := g_conj)
            (γ := ⟨γ₁_vec, hγ₁_root⟩) (η := ⟨_, hpos⟩) (Or.inl rfl)
        have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href.trans href_pos.symm))
        exact (congrArg Subtype.val hinj).symm
      · right
        have hneg : cs.geometricRepresentation g_conj γ₁_vec ∈ cs.negGeometricRoots := by
          by_contra hnot
          exact hpos ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots horb).mpr hnot)
        have hneg_pos : -cs.geometricRepresentation g_conj γ₁_vec ∈ cs.posGeometricRoots :=
          cs.neg_mem_negGeometricRoots_iff.mp (by simpa using hneg)
        have href_neg : (cs.reflectionOfPosRoot ⟨_, hneg_pos⟩).1 =
            g_conj * (cs.reflectionOfPosRoot ⟨γ₁_vec, hγ₁_root⟩).1 * g_conj⁻¹ :=
          reflectionOfPosRoot_conj_apply cs (u := g_conj)
            (γ := ⟨γ₁_vec, hγ₁_root⟩) (η := ⟨_, hneg_pos⟩) (Or.inr rfl)
        have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href.trans href_neg.symm))
        have hval : Finsupp.single i_W 1 = -cs.geometricRepresentation g_conj γ₁_vec :=
          congrArg Subtype.val hinj
        exact neg_eq_iff_eq_neg.mp hval.symm
    have hrep2 : cs.geometricRepresentation g_conj γ₂_vec = Finsupp.single j_W 1 ∨
        cs.geometricRepresentation g_conj γ₂_vec = -Finsupp.single j_W 1 := by
      have href : (cs.reflectionOfPosRoot ⟨Finsupp.single j_W 1,
          cs.single_mem_posGeometricRoots j_W⟩).1 =
          g_conj * (cs.reflectionOfPosRoot ⟨γ₂_vec, hγ₂_root⟩).1 * g_conj⁻¹ := by
        rw [cs.reflectionOfPosRoot_single, hg_q]
      have horb := (cs.geometricRepresentation_apply_mem_geometricRoots_iff g_conj).mpr
        (cs.mem_posGeometricRoots.mp hγ₂_root).1
      by_cases hpos : cs.geometricRepresentation g_conj γ₂_vec ∈ cs.posGeometricRoots
      · left
        have href_pos : (cs.reflectionOfPosRoot ⟨_, hpos⟩).1 =
            g_conj * (cs.reflectionOfPosRoot ⟨γ₂_vec, hγ₂_root⟩).1 * g_conj⁻¹ :=
          reflectionOfPosRoot_conj_apply cs (u := g_conj)
            (γ := ⟨γ₂_vec, hγ₂_root⟩) (η := ⟨_, hpos⟩) (Or.inl rfl)
        have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href.trans href_pos.symm))
        exact (congrArg Subtype.val hinj).symm
      · right
        have hneg : cs.geometricRepresentation g_conj γ₂_vec ∈ cs.negGeometricRoots := by
          by_contra hnot
          exact hpos ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots horb).mpr hnot)
        have hneg_pos : -cs.geometricRepresentation g_conj γ₂_vec ∈ cs.posGeometricRoots :=
          cs.neg_mem_negGeometricRoots_iff.mp (by simpa using hneg)
        have href_neg : (cs.reflectionOfPosRoot ⟨_, hneg_pos⟩).1 =
            g_conj * (cs.reflectionOfPosRoot ⟨γ₂_vec, hγ₂_root⟩).1 * g_conj⁻¹ :=
          reflectionOfPosRoot_conj_apply cs (u := g_conj)
            (γ := ⟨γ₂_vec, hγ₂_root⟩) (η := ⟨_, hneg_pos⟩) (Or.inr rfl)
        have hinj := cs.reflectionOfPosRoot.injective (Subtype.ext (href.trans href_neg.symm))
        have hval : Finsupp.single j_W 1 = -cs.geometricRepresentation g_conj γ₂_vec :=
          congrArg Subtype.val hinj
        exact neg_eq_iff_eq_neg.mp hval.symm
    have hpres : M.geometricForm (cs.geometricRepresentation g_conj γ₁_vec)
        (cs.geometricRepresentation g_conj γ₂_vec) = M.geometricForm γ₁_vec γ₂_vec :=
      cs.geometricForm_geometricRepresentation g_conj γ₁_vec γ₂_vec
    have hM_eq_m : M i_W j_W = m := by
      have hord_W : orderOf (r₃ * q₃) = M i_W j_W := by
        have h1 : a_W * (r * q) * a_W⁻¹ = cs.simple i_W * cs.simple j_W := by
          rw [← ha_r, ← ha_q]; group
        have h2 : orderOf (cs.simple i_W * cs.simple j_W) = orderOf (r * q) := by
          rw [← h1]; exact (MulAut.conj a_W).orderOf_eq (r * q)
        have h3 : orderOf (r₃ * q₃) = orderOf (r * q) :=
          (orderOf_injective W₀.subtype Subtype.val_injective (r₃ * q₃)).symm
        rw [h3, ← h2, cs.orderOf_simple_mul_simple]
      have hord_ne0 : orderOf (r₃ * q₃) ≠ 0 := by
        have _ : Finite H₀ := hH₀_fin.to_subtype
        have hord_sub : orderOf (⟨r₃ * q₃, Subgroup.mul_mem _
            (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))⟩ : H₀) = orderOf (r₃ * q₃) :=
          (orderOf_injective H₀.subtype Subtype.val_injective _).symm
        rw [← hord_sub]
        exact (orderOf_pos _).ne'
      have hcard_H₀ : Nat.card H₀ = 2 * orderOf (r₃ * q₃) :=
        natCard_dihedral_closure_eq_two_mul_orderOf cs₃ hr₃ hq₃ hord_ne0
      have hP_ij_cl : P_ij = Subgroup.closure ({cs₃.simple i, cs₃.simple j} : Set W₀) := by
        apply le_antisymm
        · rintro y hy
          obtain ⟨ω, hω, rfl⟩ := cs₃.exists_wordProd_eq_of_mem_parabolic hy
          clear hy
          induction ω with
          | nil => exact Subgroup.one_mem _
          | cons k l ih =>
            rw [cs₃.wordProd_cons]
            refine Subgroup.mul_mem _ ?_ (ih fun b hb ↦ hω b (by simp [hb]))
            rcases hω k (by simp) with rfl | rfl <;> exact Subgroup.subset_closure (by simp)
        · rw [Subgroup.closure_le]; rintro y (rfl | rfl) <;>
            exact cs₃.simple_mem_parabolic (by simp)
      have hcard_Pij : Nat.card P_ij = 2 * m := by
        rw [hP_ij_cl]
        have hord_ij : orderOf (cs₃.simple i * cs₃.simple j) = m :=
          cs₃.orderOf_simple_mul_simple i j
        rw [← hord_ij]
        exact natCard_dihedral_closure_eq_two_mul_orderOf cs₃
          (cs₃.isReflection_simple i) (cs₃.isReflection_simple j) (by omega)
      have hcard_eq : Nat.card H₀ = Nat.card P_ij := by
        rw [hH₀_conj]
        exact Nat.card_congr (Equiv.ofBijective
          (fun x : P_ij ↦ (⟨MulAut.conj v x.1, x.1, x.2, rfl⟩ : P_ij.map (MulAut.conj v)))
          ⟨fun a b hab ↦ Subtype.ext ((MulAut.conj v).injective (congrArg Subtype.val hab)),
           fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm
      omega
    have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) := by
      have hpos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos (by positivity)
      have hlt : Real.pi / (m : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3_ge3
        nlinarith [Real.pi_pos]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
    have hform_abs : |M₃.geometricForm α₁.1 α₂.1| = Real.cos (Real.pi / (M₃ i j : ℝ)) := by
      rw [← hform_lift, ← hpres]
      change |M.geometricForm (cs.geometricRepresentation g_conj γ₁_vec)
          (cs.geometricRepresentation g_conj γ₂_vec)| = Real.cos (Real.pi / (m : ℝ))
      rcases hrep1 with h1 | h1 <;> rcases hrep2 with h2 | h2
      · rw [h1, h2, CoxeterMatrix.geometricForm_single_single, hM_eq_m]
        simp [abs_neg, abs_of_pos hcos_pos]
      · rw [h1, h2, map_neg, CoxeterMatrix.geometricForm_single_single, hM_eq_m]
        simp [abs_of_pos hcos_pos]
      · rw [h1, h2, map_neg, LinearMap.neg_apply, CoxeterMatrix.geometricForm_single_single,
          hM_eq_m]
        simp [abs_of_pos hcos_pos]
      · rw [h1, h2, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
          CoxeterMatrix.geometricForm_single_single, hM_eq_m]
        simp [abs_neg, abs_of_pos hcos_pos]
    obtain ⟨u, _, hu_conj⟩ := dihed_adj_index_conj_simple cs₃ hij hm3_ge3 hs₁_mem hs₂_mem
      hα₁ hα₂ hform_abs
    rcases hu_conj with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact ⟨u * v⁻¹, i, j, by simpa [mul_assoc, mul_inv_rev] using hu1,
        by simpa [mul_assoc, mul_inv_rev] using hu2⟩
    · exact ⟨u * v⁻¹, j, i, by simpa [mul_assoc, mul_inv_rev] using hu1,
        by simpa [mul_assoc, mul_inv_rev] using hu2⟩
  have hne'_r3 : w'₃ ≠ r₃ := fun h ↦ hne_r (congrArg Subtype.val h)
  have hne'_q3 : w'₃ ≠ q₃ := fun h ↦ hne_q (congrArg Subtype.val h)
  have hconj₃ : ∃ x ∈ Subgroup.closure ({r₃, q₃} : Set W₀),
      w'₃ = x * r₃ * x⁻¹ ∨ w'₃ = x * q₃ * x⁻¹ := by
    obtain ⟨x, hx, hxw⟩ := hconj
    refine ⟨⟨x, hcl_le_W₀ hx⟩, ?_, ?_⟩
    · refine Subgroup.closure_induction
        (p := fun y hy ↦ (⟨y, hcl_le_W₀ hy⟩ : W₀) ∈ Subgroup.closure ({r₃, q₃} : Set W₀))
        (fun y hy ↦ by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with hy1 | hy2
          · have : (⟨y, hcl_le_W₀ (Subgroup.subset_closure (by simp [hy1]))⟩ : W₀) = r₃ :=
              Subtype.ext hy1
            rw [this]; exact Subgroup.subset_closure (by simp)
          · have : (⟨y, hcl_le_W₀ (Subgroup.subset_closure (by simp [hy2]))⟩ : W₀) = q₃ :=
              Subtype.ext hy2
            rw [this]; exact Subgroup.subset_closure (by simp))
        (by convert Subgroup.one_mem _)
        (fun a b _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
        (fun a _ ha ↦ Subgroup.inv_mem _ ha) hx
    · rcases hxw with rfl | rfl
      · left; ext; rfl
      · right; ext; rfl
  obtain ⟨u'₃, hu'₃⟩ := key_lemma_rankThree_of_acute cs₃ hsharp₃ hh₀₃_cl hr₀_can3 hq₀_can3
    hr₀_not3 hq₀_not3 hsep₃ hw'₃ hne'_r3 hne'_q3 hconj₃
  refine ⟨u'₃.1, ?_⟩
  exact (wallSeparatesFromWall_reflectionSubgroup_iff cs hW₀ e3 hg₃ hu'₃.1 hw'₃).mpr hu'₃

end KeyLemma

end Papers.arxiv_2206_07804
