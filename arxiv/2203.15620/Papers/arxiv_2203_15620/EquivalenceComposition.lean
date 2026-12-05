module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.BlowUp

/-!
# Balanced-Quotient Composition and the Blow-Up Isomorphism Criterion

This module formalizes balanced-product composition of topological groupoid equivalences
(`Papers.arxiv_2203_15620.GroupoidEquivalence.trans`, Williams *Tool Kit* Lemma 2.47) and
Theorem 1.4 (`Papers.arxiv_2203_15620.equivalentGroupoids_iff_exists_blowUp_iso`,
`\label{thm-main-tool}`, Williams *Tool Kit* Theorem 2.52) of van Wyk and Williams (*Properties
preserved by groupoid equivalence*, `arXiv:2203.15620v1`).

## Main declarations

- `Papers.arxiv_2203_15620.GroupoidEquivalence.balancedSetoid`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.BalancedQuotient`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.trans`: composition of equivalences via the
  balanced quotient `(Z₁ *_s Z₂) / K`.
- `Papers.arxiv_2203_15620.equivalentGroupoids_iff_exists_blowUp_iso`: blow-up isomorphism
  criterion (`\label{thm-main-tool}`).
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

/-! ### 2. Balanced-Product Composition of Groupoid Equivalences -/

namespace GroupoidEquivalence

section Composition

variable {G K H : Type*} [Category G] [IsGroupoid G] [Category K] [IsGroupoid K]
  [Category H] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total K)]
  [TopologicalSpace (Quiver.Total H)] [IsOpenGroupoid G] [IsOpenGroupoid K] [IsOpenGroupoid H]
  {Z₁ Z₂ : Type*} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  (E₁ : GroupoidEquivalence G K Z₁) (E₂ : GroupoidEquivalence K H Z₂)

omit [TopologicalSpace K] [TopologicalSpace (Quiver.Total K)] [IsOpenGroupoid K] in
private theorem total_inv_comp
    (k₂ k₁ : Quiver.Total K) (hk21 : k₂.right = k₁.left) :
    (⟨(k₂.comp k₁ hk21).right, (k₂.comp k₁ hk21).left,
      inv (k₂.comp k₁ hk21).hom⟩ : Quiver.Total K) =
    (⟨k₁.right, k₁.left, inv k₁.hom⟩ : Quiver.Total K).comp
      ⟨k₂.right, k₂.left, inv k₂.hom⟩ hk21.symm := by
  obtain ⟨y₁, y₂, ψ₁⟩ := k₂; obtain ⟨y₂', y₃, ψ₂⟩ := k₁
  dsimp only at hk21; subst hk21
  exact Quiver.Total.ext
    ((Quiver.Total.comp_right (C := K) ⟨y₁, y₂, ψ₁⟩ ⟨y₂, y₃, ψ₂⟩ rfl).trans
      (Quiver.Total.comp_left (C := K) ⟨y₃, y₂, inv ψ₂⟩ ⟨y₂, y₁, inv ψ₁⟩ rfl).symm)
    ((Quiver.Total.comp_left (C := K) ⟨y₁, y₂, ψ₁⟩ ⟨y₂, y₃, ψ₂⟩ rfl).trans
      (Quiver.Total.comp_right (C := K) ⟨y₃, y₂, inv ψ₂⟩ ⟨y₂, y₁, inv ψ₁⟩ rfl).symm) (by
    rw [Quiver.Total.comp_def, Quiver.Total.comp_def]
    simp only [eqToHom_refl, Category.id_comp, IsIso.inv_comp, HEq.rfl])

/-- The balanced equivalence relation on the fiber product
`P = { (z₁, z₂) ∈ Z₁ × Z₂ | s_{Z₁}(z₁) = r_{Z₂}(z₂) }` identifying `(z₁ · k, z₂)` with
`(z₁, k · z₂)` (`(z₁, z₂) ≈ (z₁ · k, k⁻¹ · z₂)`). -/
def balancedSetoid :
    Setoid { p : Z₁ × Z₂ // E₁.right.anchor p.1 = E₂.left.anchor p.2 } where
  r p₁ p₂ :=
    ∃ (k : Quiver.Total K) (hk : E₁.right.anchor p₁.1.1 = k.right),
      E₁.right.smul p₁.1.1 k hk = p₂.1.1 ∧
      E₂.left.smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 (hk.symm.trans p₁.2) = p₂.1.2
  iseqv :=
    { refl p := by
        let k₁ : Quiver.Total K :=
          ⟨E₁.right.anchor p.1.1, E₁.right.anchor p.1.1, 𝟙 (E₁.right.anchor p.1.1)⟩
        refine ⟨k₁, rfl, E₁.right.act_one p.1.1, ?_⟩
        have hk1 : (⟨k₁.right, k₁.left, inv k₁.hom⟩ : Quiver.Total K) =
            ⟨E₂.left.anchor p.1.2, E₂.left.anchor p.1.2, 𝟙 (E₂.left.anchor p.1.2)⟩ := by
          have hobj : E₁.right.anchor p.1.1 = E₂.left.anchor p.1.2 := p.2
          simp only [k₁, IsIso.inv_id, Quiver.Total.mk.injEq]
          exact ⟨hobj, hobj, by
            generalize E₁.right.anchor p.1.1 = u at hobj ⊢
            subst hobj; rfl⟩
        change E₂.left.smul ⟨k₁.right, k₁.left, inv k₁.hom⟩ p.1.2 _ = p.1.2
        simp only [hk1]; exact E₂.left.one_act p.1.2
      symm := by
        rintro p₁ p₂ ⟨k, hk, hw₁, hw₂⟩
        let kinv : Quiver.Total K := ⟨k.right, k.left, inv k.hom⟩
        have hkinv_r : E₁.right.anchor p₂.1.1 = kinv.right := by
          rw [← hw₁]; exact E₁.right.anchor_smul p₁.1.1 k hk
        refine ⟨kinv, hkinv_r, ?_, ?_⟩
        · have heq_act : E₁.right.smul p₂.1.1 kinv hkinv_r =
              E₁.right.smul (E₁.right.smul p₁.1.1 k hk) kinv
                (E₁.right.anchor_smul p₁.1.1 k hk) := by
            change E₁.right.act ⟨(p₂.1.1, kinv), hkinv_r⟩ = E₁.right.act ⟨(_, kinv), _⟩
            congr 1; exact Subtype.ext (Prod.ext hw₁.symm rfl)
          exact heq_act.trans (E₁.right.smul_inv_smul p₁.1.1 k hk)
        · have heq_act : E₂.left.smul ⟨kinv.right, kinv.left, inv kinv.hom⟩ p₂.1.2
              (hkinv_r.symm.trans p₂.2) =
              E₂.left.smul ⟨kinv.right, kinv.left, inv kinv.hom⟩
                (E₂.left.smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 (hk.symm.trans p₁.2))
                (E₂.left.anchor_smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2
                  (hk.symm.trans p₁.2)).symm := by
            change E₂.left.act ⟨(_, p₂.1.2), _⟩ = E₂.left.act ⟨(_, _), _⟩
            congr 1; exact Subtype.ext (Prod.ext rfl hw₂.symm)
          have hinv_inv : (⟨kinv.right, kinv.left, inv kinv.hom⟩ : Quiver.Total K) =
              ⟨(⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).right,
                (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).left,
                inv (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).hom⟩ := by
            obtain ⟨y₁, y₂, ψ⟩ := k; simp [kinv]
          refine heq_act.trans ?_
          simp only [hinv_inv]
          exact E₂.left.inv_smul_smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 (hk.symm.trans p₁.2)
      trans := by
        rintro p₁ p₂ p₃ ⟨k₁, hk₁, hw₁, hw₂⟩ ⟨k₂, hk₂, hu₁, hu₂⟩
        have hk21 : k₂.right = k₁.left := by
          rw [← hk₂, ← hw₁]; exact E₁.right.anchor_smul p₁.1.1 k₁ hk₁
        refine ⟨k₂.comp k₁ hk21, hk₁.trans (Quiver.Total.comp_right k₂ k₁ hk21).symm, ?_, ?_⟩
        · calc E₁.right.smul p₁.1.1 (k₂.comp k₁ hk21) _
              = E₁.right.smul (E₁.right.smul p₁.1.1 k₁ hk₁) k₂
                  ((E₁.right.anchor_smul p₁.1.1 k₁ hk₁).trans hk21.symm) :=
                E₁.right.act_comp p₁.1.1 k₂ k₁ hk21 hk₁
            _ = E₁.right.smul p₂.1.1 k₂ hk₂ := by
                change E₁.right.act ⟨(_, k₂), _⟩ = E₁.right.act ⟨(_, k₂), _⟩
                congr 1; exact Subtype.ext (Prod.ext hw₁ rfl)
            _ = p₃.1.1 := hu₁
        · have hcomp_inv :
              (⟨(k₂.comp k₁ hk21).right, (k₂.comp k₁ hk21).left,
                inv (k₂.comp k₁ hk21).hom⟩ : Quiver.Total K) =
              (⟨k₁.right, k₁.left, inv k₁.hom⟩ : Quiver.Total K).comp
                ⟨k₂.right, k₂.left, inv k₂.hom⟩ hk21.symm :=
            total_inv_comp k₂ k₁ hk21
          calc E₂.left.smul ⟨(k₂.comp k₁ hk21).right, (k₂.comp k₁ hk21).left,
                  inv (k₂.comp k₁ hk21).hom⟩ p₁.1.2 _
              = E₂.left.smul
                  ((⟨k₁.right, k₁.left, inv k₁.hom⟩ : Quiver.Total K).comp
                    ⟨k₂.right, k₂.left, inv k₂.hom⟩ hk21.symm) p₁.1.2 _ := by
                change E₂.left.act ⟨(_, p₁.1.2), _⟩ = E₂.left.act ⟨(_, p₁.1.2), _⟩
                congr 1; exact Subtype.ext (Prod.ext hcomp_inv rfl)
            _ = E₂.left.smul ⟨k₂.right, k₂.left, inv k₂.hom⟩
                  (E₂.left.smul ⟨k₁.right, k₁.left, inv k₁.hom⟩ p₁.1.2 (hk₁.symm.trans p₁.2))
                  (hk21.trans (E₂.left.anchor_smul ⟨k₁.right, k₁.left, inv k₁.hom⟩ p₁.1.2
                    (hk₁.symm.trans p₁.2)).symm) :=
                E₂.left.comp_act _ _ p₁.1.2 hk21.symm (hk₁.symm.trans p₁.2)
            _ = E₂.left.smul ⟨k₂.right, k₂.left, inv k₂.hom⟩ p₂.1.2 (hk₂.symm.trans p₂.2) := by
                change E₂.left.act ⟨(_, _), _⟩ = E₂.left.act ⟨(_, p₂.1.2), _⟩
                congr 1; exact Subtype.ext (Prod.ext rfl hw₂)
            _ = p₃.1.2 := hu₂ }

/-- The balanced quotient space `(Z₁ *_s Z₂) / K` of a `(G, K)`-equivalence `E₁` and a
`(K, H)`-equivalence `E₂`. -/
abbrev BalancedQuotient : Type _ :=
  Quotient (balancedSetoid E₁ E₂)

/-- Composition of a `(G, K)`-equivalence `E₁` and a `(K, H)`-equivalence `E₂` on
`BalancedQuotient E₁ E₂` (Williams *Tool Kit* Lemma 2.47). -/
noncomputable def trans : GroupoidEquivalence G H (BalancedQuotient E₁ E₂) := by
  have := E₁.locallyCompactSpace
  have := E₁.t2Space
  have := E₂.locallyCompactSpace
  have := E₂.t2Space
  have := IsOpenGroupoid.t2Space_obj (G := K)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := K)
  have := IsOpenGroupoid.t2Space_total (G := K)
  let P := { p : Z₁ × Z₂ // E₁.right.anchor p.1 = E₂.left.anchor p.2 }
  have hP_closed : IsClosed { p : Z₁ × Z₂ | E₁.right.anchor p.1 = E₂.left.anchor p.2 } :=
    isClosed_eq (E₁.right.continuous_anchor.comp continuous_fst)
      (E₂.left.continuous_anchor.comp continuous_snd)
  have : LocallyCompactSpace P := hP_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let Dom := { q : P × Quiver.Total K // E₁.right.anchor q.1.1.1 = q.2.right }
  let actP : Dom → P := fun q ↦
    ⟨(E₁.right.smul q.1.1.1.1 q.1.2 q.2,
      E₂.left.smul ⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩ q.1.1.1.2 (q.2.symm.trans q.1.1.2)),
      (E₁.right.anchor_smul q.1.1.1.1 q.1.2 q.2).trans
        (E₂.left.anchor_smul ⟨q.1.2.right, q.1.2.left, inv q.1.2.hom⟩ q.1.1.1.2
          (q.2.symm.trans q.1.1.2)).symm⟩
  have hactP_cont : Continuous actP :=
    ((E₁.right.continuous_act.comp
        (((continuous_fst.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).prodMk
      (E₂.left.continuous_act.comp
        (((TauCeti.IsTopologicalGroupoid.continuous_inverse.comp
          (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val)))).subtype_mk _))).subtype_mk _
  have hπ_open : IsOpenMap (Quotient.mk (balancedSetoid E₁ E₂)) := by
    intro U hU
    rw [isOpen_coinduced, isOpen_iff_mem_nhds]
    intro p ⟨p₀, hp₀U, hp₀_rel⟩
    obtain ⟨k, hk, hw₁, hw₂⟩ := Quotient.exact hp₀_rel
    let Sat : Set P := { p' | ∃ (c : Quiver.Total K) (hc : E₁.right.anchor p'.1.1 = c.right),
      actP ⟨(p', c), hc⟩ ∈ U }
    have hSat_open : IsOpen Sat := by
      rw [isOpen_iff_mem_nhds]; intro p' hp'
      obtain ⟨c, hc, hp''U⟩ := hp'
      obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
        (nhds_induced (Subtype.val : Dom → _) ⟨(p', c), hc⟩ ▸
          (hactP_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds hp''U)))
      obtain ⟨O₁, O₂, hO₁_open, hp'O₁, hO₂_open, hcO₂, hO₁₂⟩ :=
        mem_nhds_prod_iff'.mp hW
      have h_img : Quiver.Total.right '' O₂ ∈
          𝓝 (E₁.right.anchor p'.1.1) := by
        rw [hc]
        exact (IsOpenGroupoid.isOpenMap_target (G := K)).image_mem_nhds (hO₂_open.mem_nhds hcO₂)
      refine Filter.mem_of_superset (Filter.inter_mem (hO₁_open.mem_nhds hp'O₁)
        ((E₁.right.continuous_anchor.comp (continuous_fst.comp
          continuous_subtype_val)).continuousAt.preimage_mem_nhds h_img)) ?_
      rintro q ⟨hqO₁, d, hdO₂, hdq⟩
      exact ⟨d, hdq.symm, hWU (hO₁₂ ⟨hqO₁, hdO₂⟩)⟩
    have hpSat : p ∈ Sat := by
      obtain ⟨kinv, hkinv_r, hinv₁, hinv₂⟩ := (balancedSetoid E₁ E₂).symm ⟨k, hk, hw₁, hw₂⟩
      refine ⟨kinv, hkinv_r, ?_⟩
      have heq : actP ⟨(p, kinv), hkinv_r⟩ = p₀ := Subtype.ext (Prod.ext hinv₁ hinv₂)
      rwa [heq]
    refine Filter.mem_of_superset (hSat_open.mem_nhds hpSat) ?_
    rintro p' ⟨c, hc, hp''U⟩
    exact ⟨actP ⟨(p', c), hc⟩, hp''U,
      (Quotient.sound (s := balancedSetoid E₁ E₂) (a := p') (b := actP ⟨(p', c), hc⟩)
        ⟨c, hc, rfl, rfl⟩).symm⟩
  have hgraph_closed : IsClosed { pair : P × P | balancedSetoid E₁ E₂ pair.1 pair.2 } := by
    let Φ : Dom → P × P := fun q ↦ (q.1.1, actP q)
    have hΦ_prop : IsProperMap Φ := by
      rw [isProperMap_iff_ultrafilter]
      refine ⟨(continuous_fst.comp continuous_subtype_val).prodMk hactP_cont, ?_⟩
      rintro 𝒰 ⟨(p₁ : P), (p₂ : P)⟩ hlim
      have hp1_lim : Tendsto (fun q : Dom ↦ q.1.1) (𝒰 : Filter _) (𝓝 p₁) :=
        (continuous_fst.tendsto (p₁, p₂)).comp hlim
      have hp2_lim : Tendsto (fun q : Dom ↦ actP q) (𝒰 : Filter _) (𝓝 p₂) :=
        (continuous_snd.tendsto (p₁, p₂)).comp hlim
      let toPair : Dom → RightActionPair K E₁.right.anchor := fun q ↦ ⟨(q.1.1.1.1, q.1.2), q.2⟩
      have hE1_lim : Tendsto (fun q : RightActionPair K E₁.right.anchor ↦
          (q.1.1, E₁.right.act q))
          (𝒰.map toPair : Filter _) (𝓝 (p₁.1.1, p₂.1.1)) :=
        ((continuous_fst.comp continuous_subtype_val).tendsto p₁ |>.comp hp1_lim).prodMk_nhds
          ((continuous_fst.comp continuous_subtype_val).tendsto p₂ |>.comp hp2_lim)
      obtain ⟨⟨⟨z₁₀, k₀⟩, hk₀⟩, hlim₀, hle₀⟩ :=
        (isProperMap_iff_ultrafilter.mp E₁.right_proper).2 hE1_lim
      have hk0_lim : Tendsto (fun q : Dom ↦ q.1.2) (𝒰 : Filter _) (𝓝 k₀) :=
        continuous_snd.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle₀)
      have hz1 : z₁₀ = p₁.1.1 := tendsto_nhds_unique
        (continuous_fst.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle₀))
        ((continuous_fst.comp continuous_subtype_val).tendsto p₁ |>.comp hp1_lim)
      have hk₀' : E₁.right.anchor p₁.1.1 = k₀.right := hz1 ▸ hk₀
      refine ⟨⟨(p₁, k₀), hk₀'⟩, ?_, ?_⟩
      · refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_))
        · calc E₁.right.smul p₁.1.1 k₀ hk₀'
              _ = E₁.right.act ⟨(z₁₀, k₀), hk₀⟩ := by
                subst z₁₀; rfl
              _ = p₂.1.1 := (Prod.mk.inj hlim₀).2
        · exact tendsto_nhds_unique
            ((E₂.left.continuous_act.tendsto _).comp
              (tendsto_subtype_rng.mpr
                ((TauCeti.IsTopologicalGroupoid.continuous_inverse.tendsto k₀ |>.comp
                  hk0_lim).prodMk_nhds
                  ((continuous_snd.comp continuous_subtype_val).tendsto p₁ |>.comp hp1_lim))))
            ((continuous_snd.comp continuous_subtype_val).tendsto p₂ |>.comp hp2_lim)
      · exact tendsto_subtype_rng.mpr (hp1_lim.prodMk_nhds hk0_lim)
    have hrange : Set.range Φ = { pair : P × P | balancedSetoid E₁ E₂ pair.1 pair.2 } := by
      ext ⟨p₁, p₂⟩; constructor
      · rintro ⟨⟨⟨p, k⟩, hk⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨k, hk, rfl, rfl⟩
      · rintro ⟨k, hk, h1, h2⟩
        exact ⟨⟨(p₁, k), hk⟩, Prod.ext rfl (Subtype.ext (Prod.ext h1 h2))⟩
    rw [← hrange]; exact hΦ_prop.isClosedMap.isClosed_range
  have hoqm : IsOpenQuotientMap (Quotient.mk (balancedSetoid E₁ E₂)) :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', hπ_open⟩
  have hpre : Prod.map (Quotient.mk (balancedSetoid E₁ E₂))
      (Quotient.mk (balancedSetoid E₁ E₂)) ⁻¹' Set.diagonal (BalancedQuotient E₁ E₂) =
      { pair : P × P | balancedSetoid E₁ E₂ pair.1 pair.2 } :=
    Set.ext fun ⟨p₁, p₂⟩ ↦ Quotient.eq
  have hdiag : IsClosed (Set.diagonal (BalancedQuotient E₁ E₂)) :=
    (hoqm.prodMap hoqm).isQuotientMap.isClosed_preimage.mp (hpre.symm ▸ hgraph_closed)
  have : T2Space (BalancedQuotient E₁ E₂) :=
    ⟨fun {z₁ z₂} hne ↦ by
      obtain ⟨U, V, hU, hV, hz₁U, hz₂V, hUV⟩ :=
        isOpen_prod_iff.mp hdiag.isOpen_compl z₁ z₂ hne
      exact ⟨U, V, hU, hV, hz₁U, hz₂V, Set.disjoint_left.mpr fun x hxU hxV ↦
        hUV (Set.mk_mem_prod hxU hxV) rfl⟩⟩
  have : LocallyCompactSpace (BalancedQuotient E₁ E₂) :=
    ⟨fun z N hN ↦ by
      induction z using Quotient.inductionOn with | h p =>
      obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds p
      obtain ⟨L, ⟨hL_mem, hL_comp⟩, hL_sub⟩ := compact_basis_nhds p |>.mem_iff.mp
        (Filter.inter_mem hK_mem ((continuous_quotient_mk'.tendsto p) hN))
      exact ⟨Quotient.mk (balancedSetoid E₁ E₂) '' L,
        hπ_open.image_mem_nhds hL_mem,
        Set.image_subset_iff.mpr (fun x hx ↦ (hL_sub hx).2),
        hL_comp.image continuous_quotient_mk'⟩⟩
  let lAncP : P → G := fun p ↦ E₁.left.anchor p.1.1
  have hlAnc_inv : ∀ p₁ p₂ : P, balancedSetoid E₁ E₂ p₁ p₂ → lAncP p₁ = lAncP p₂ := by
    rintro p₁ p₂ ⟨k, hk, hw₁, _⟩
    dsimp only [lAncP]; rw [← hw₁]; exact (E₁.left_anchor_right_smul p₁.1.1 k hk).symm
  let rAncP : P → H := fun p ↦ E₂.right.anchor p.1.2
  have hrAnc_inv : ∀ p₁ p₂ : P, balancedSetoid E₁ E₂ p₁ p₂ → rAncP p₁ = rAncP p₂ := by
    rintro p₁ p₂ ⟨k, hk, _, hw₂⟩
    dsimp only [rAncP]; rw [← hw₂]; exact (E₂.right_anchor_left_smul _ p₁.1.2 _).symm
  let lActP : LeftActionPair G lAncP → P := fun q ↦
    ⟨(E₁.left.smul q.1.1 q.1.2.1.1 q.2, q.1.2.1.2),
      (E₁.right_anchor_left_smul q.1.1 q.1.2.1.1 q.2).trans q.1.2.2⟩
  let rActP : RightActionPair H rAncP → P := fun q ↦
    ⟨(q.1.1.1.1, E₂.right.smul q.1.1.1.2 q.1.2 q.2),
      q.1.1.2.trans (E₂.left_anchor_right_smul q.1.1.1.2 q.1.2 q.2).symm⟩
  let projL : LeftActionPair G lAncP → LeftActionPair G (Quotient.lift lAncP hlAnc_inv) :=
    fun q ↦ ⟨(q.1.1, Quotient.mk (balancedSetoid E₁ E₂) q.1.2), q.2⟩
  have hprojL_oqm : IsOpenQuotientMap projL := by
    refine ⟨fun q ↦ ?_, (continuous_fst.comp continuous_subtype_val |>.prodMk
      (continuous_quotient_mk'.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _,
      fun U hU ↦ ?_⟩
    · obtain ⟨⟨a, z⟩, ha⟩ := q; induction z using Quotient.inductionOn with | h p =>
      exact ⟨⟨(a, p), ha⟩, rfl⟩
    · rw [isOpen_iff_mem_nhds]; rintro ⟨⟨a, z⟩, ha⟩ ⟨⟨⟨a', p'⟩, ha'⟩, hp'U, hmk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
      obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
        (nhds_induced (Subtype.val : LeftActionPair G lAncP → _) ⟨(a', p'), ha'⟩ ▸
          (hU.mem_nhds hp'U))
      obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
      rw [nhds_induced, nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.preimage_mem_comap (Filter.prod_mem_prod hW₁ (hπ_open.image_mem_nhds hW₂))) ?_
      rintro ⟨⟨a'', z''⟩, ha''⟩ ⟨ha''W₁, p'', hp''W₂, rfl⟩
      exact ⟨⟨(a'', p''), ha''⟩, hWU (hW₁₂ ⟨ha''W₁, hp''W₂⟩), rfl⟩
  have hqL_well : ∀ q₁ q₂ : LeftActionPair G lAncP, projL q₁ = projL q₂ →
      Quotient.mk (balancedSetoid E₁ E₂) (lActP q₁) =
        Quotient.mk (balancedSetoid E₁ E₂) (lActP q₂) := by
    rintro ⟨⟨a₁, p₁⟩, ha₁⟩ ⟨⟨a₂, p₂⟩, ha₂⟩ hmk
    obtain ⟨rfl, hqp⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
    apply Quotient.sound
    obtain ⟨k, hk, hw₁, hw₂⟩ := Quotient.exact hqp
    refine ⟨k, (E₁.right_anchor_left_smul a₁ p₁.1.1 ha₁).trans hk, ?_, hw₂⟩
    have hact_eq : E₁.left.smul a₁ (E₁.right.smul p₁.1.1 k hk)
        ((E₁.left_anchor_right_smul p₁.1.1 k hk).trans ha₁.symm).symm =
        E₁.left.smul a₁ p₂.1.1 ha₂ := by congr 1
    exact (E₁.smul_comm a₁ p₁.1.1 k ha₁ hk).trans hact_eq
  let qL : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) → BalancedQuotient E₁ E₂ :=
    fun q ↦ Quotient.mk (balancedSetoid E₁ E₂) (lActP (hprojL_oqm.surjective q).choose)
  have hqL_eq : ∀ q : LeftActionPair G lAncP,
      qL (projL q) = Quotient.mk (balancedSetoid E₁ E₂) (lActP q) := fun q ↦
    hqL_well _ q (hprojL_oqm.surjective (projL q)).choose_spec
  have hqL_cont : Continuous qL :=
    hprojL_oqm.isQuotientMap.continuous_iff.mpr
      ((continuous_quotient_mk'.comp (continuous_induced_rng.mpr
        ((E₁.left.continuous_act.comp (((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))).subtype_mk _)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val)))))).congr fun q ↦ (hqL_eq q).symm)
  let projR : RightActionPair H rAncP → RightActionPair H (Quotient.lift rAncP hrAnc_inv) :=
    fun q ↦ ⟨(Quotient.mk (balancedSetoid E₁ E₂) q.1.1, q.1.2), q.2⟩
  have hprojR_oqm : IsOpenQuotientMap projR := by
    refine ⟨fun q ↦ ?_, ((continuous_quotient_mk'.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _,
      fun U hU ↦ ?_⟩
    · obtain ⟨⟨z, b⟩, hb⟩ := q; induction z using Quotient.inductionOn with | h p =>
      exact ⟨⟨(p, b), hb⟩, rfl⟩
    · rw [isOpen_iff_mem_nhds]; rintro ⟨⟨z, b⟩, hb⟩ ⟨⟨⟨p', b'⟩, hb'⟩, hp'U, hmk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
      obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp
        (nhds_induced (Subtype.val : RightActionPair H rAncP → _) ⟨(p', b'), hb'⟩ ▸
          (hU.mem_nhds hp'U))
      obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
      rw [nhds_induced, nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.preimage_mem_comap (Filter.prod_mem_prod (hπ_open.image_mem_nhds hW₁) hW₂)) ?_
      rintro ⟨⟨z'', b''⟩, hb''⟩ ⟨⟨p'', hp''W₁, rfl⟩, hb''W₂⟩
      exact ⟨⟨(p'', b''), hb''⟩, hWU (hW₁₂ ⟨hp''W₁, hb''W₂⟩), rfl⟩
  have hqR_well : ∀ q₁ q₂ : RightActionPair H rAncP, projR q₁ = projR q₂ →
      Quotient.mk (balancedSetoid E₁ E₂) (rActP q₁) =
        Quotient.mk (balancedSetoid E₁ E₂) (rActP q₂) := by
    rintro ⟨⟨p₁, b₁⟩, hb₁⟩ ⟨⟨p₂, b₂⟩, hb₂⟩ hmk
    obtain ⟨hqp, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hmk)
    apply Quotient.sound
    obtain ⟨k, hk, hw₁, hw₂⟩ := Quotient.exact hqp
    refine ⟨k, hk, hw₁, ?_⟩
    have hact_eq : E₂.right.smul
        (E₂.left.smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 (p₁.2.symm.trans hk).symm) b₁
        ((E₂.right_anchor_left_smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 _).trans hb₁) =
        E₂.right.smul p₂.1.2 b₁ hb₂ := by congr 1
    exact (E₂.smul_comm ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 b₁
      (p₁.2.symm.trans hk).symm hb₁).symm.trans hact_eq
  let qR : RightActionPair H (Quotient.lift rAncP hrAnc_inv) → BalancedQuotient E₁ E₂ :=
    fun q ↦ Quotient.mk (balancedSetoid E₁ E₂) (rActP (hprojR_oqm.surjective q).choose)
  have hqR_eq : ∀ q : RightActionPair H rAncP,
      qR (projR q) = Quotient.mk (balancedSetoid E₁ E₂) (rActP q) := fun q ↦
    hqR_well _ q (hprojR_oqm.surjective (projR q)).choose_spec
  have hqR_cont : Continuous qR :=
    hprojR_oqm.isQuotientMap.continuous_iff.mpr
      ((continuous_quotient_mk'.comp (continuous_induced_rng.mpr
        ((continuous_fst.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).prodMk
          (E₂.right.continuous_act.comp (((continuous_snd.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))).prodMk
            (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))).congr
        fun q ↦ (hqR_eq q).symm)
  let leftAct : LeftGroupoidAction G (BalancedQuotient E₁ E₂) :=
    { anchor := Quotient.lift lAncP hlAnc_inv
      continuous_anchor := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (E₁.left.continuous_anchor.comp (continuous_fst.comp continuous_subtype_val))
      act := qL
      continuous_act := hqL_cont
      anchor_act := fun q ↦ by
        obtain ⟨⟨a, z⟩, ha⟩ := q; induction z using Quotient.inductionOn with | h p =>
        change Quotient.lift lAncP hlAnc_inv (qL (projL ⟨(a, p), ha⟩)) = a.right
        rw [hqL_eq]; exact E₁.left.anchor_smul a p.1.1 ha
      one_act := fun z ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qL (projL ⟨(_, p), rfl⟩) = Quotient.mk _ p
        rw [hqL_eq]
        exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (E₁.left.one_act p.1.1) rfl))
      comp_act := fun a b z hab haz ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qL (projL ⟨(a.comp b hab, p), (Quiver.Total.comp_left a b hab).trans haz⟩) =
          qL ⟨(b, qL (projL ⟨(a, p), haz⟩)),
            (hab.symm.trans (E₁.left.anchor_smul a p.1.1 haz).symm).trans
              (congrArg (Quotient.lift lAncP hlAnc_inv) (hqL_eq ⟨(a, p), haz⟩).symm)⟩
        simp only [hqL_eq]
        rw [show (⟨(b, Quotient.mk _ (lActP ⟨(a, p), haz⟩)),
            hab.symm.trans (E₁.left.anchor_smul a p.1.1 haz).symm⟩ :
            LeftActionPair G (Quotient.lift lAncP hlAnc_inv)) =
          projL ⟨(b, lActP ⟨(a, p), haz⟩),
            hab.symm.trans (E₁.left.anchor_smul a p.1.1 haz).symm⟩ from Subtype.ext rfl, hqL_eq]
        exact congrArg (Quotient.mk _)
          (Subtype.ext (Prod.ext (E₁.left.comp_act a b p.1.1 hab haz) rfl)) }
  let rightAct : RightGroupoidAction H (BalancedQuotient E₁ E₂) :=
    { anchor := Quotient.lift rAncP hrAnc_inv
      continuous_anchor := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (E₂.right.continuous_anchor.comp (continuous_snd.comp continuous_subtype_val))
      act := qR
      continuous_act := hqR_cont
      anchor_act := fun q ↦ by
        obtain ⟨⟨z, b⟩, hb⟩ := q; induction z using Quotient.inductionOn with | h p =>
        change Quotient.lift rAncP hrAnc_inv (qR (projR ⟨(p, b), hb⟩)) = b.left
        rw [hqR_eq]; exact E₂.right.anchor_smul p.1.2 b hb
      act_one := fun z ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qR (projR ⟨(p, _), rfl⟩) = Quotient.mk _ p
        rw [hqR_eq]
        exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl (E₂.right.act_one p.1.2)))
      act_comp := fun z a b hab hzb ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qR (projR ⟨(p, a.comp b hab), hzb.trans (Quiver.Total.comp_right a b hab).symm⟩) =
          qR ⟨(qR (projR ⟨(p, b), hzb⟩), a),
            (congrArg (Quotient.lift rAncP hrAnc_inv) (hqR_eq ⟨(p, b), hzb⟩)).trans
              ((E₂.right.anchor_smul p.1.2 b hzb).trans hab.symm)⟩
        simp only [hqR_eq]
        rw [show (⟨(Quotient.mk _ (rActP ⟨(p, b), hzb⟩), a),
            (E₂.right.anchor_smul p.1.2 b hzb).trans hab.symm⟩ :
            RightActionPair H (Quotient.lift rAncP hrAnc_inv)) =
          projR ⟨(rActP ⟨(p, b), hzb⟩, a),
            (E₂.right.anchor_smul p.1.2 b hzb).trans hab.symm⟩ from Subtype.ext rfl, hqR_eq]
        exact congrArg (Quotient.mk _)
          (Subtype.ext (Prod.ext rfl (E₂.right.act_comp p.1.2 a b hab hzb))) }
  refine
    { left := leftAct
      right := rightAct
      locallyCompactSpace := inferInstance
      t2Space := inferInstance
      left_free := fun a z haz hact ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qL (projL ⟨(a, p), haz⟩) = Quotient.mk _ p at hact
        rw [hqL_eq] at hact
        obtain ⟨k, hk, hw₁, hw₂⟩ := Quotient.exact hact
        have hkinv := E₂.left_free _ p.1.2 _ hw₂
        have hk_id : k = ⟨E₁.right.anchor (lActP ⟨(a, p), haz⟩).1.1,
            E₁.right.anchor (lActP ⟨(a, p), haz⟩).1.1,
            𝟙 (E₁.right.anchor (lActP ⟨(a, p), haz⟩).1.1)⟩ := by
          obtain ⟨y₁, y₂, ψ⟩ := k
          simp only [Quiver.Total.mk.injEq] at hkinv
          rcases hkinv with ⟨rfl, rfl, hψ⟩
          have hψ1 : inv ψ = 𝟙 _ := eq_of_heq hψ
          have hψ_id : ψ = 𝟙 _ :=
            (IsIso.inv_inv (f := ψ)).symm.trans (by simp only [hψ1, IsIso.inv_id])
          obtain rfl := hψ_id
          have hobj : E₁.right.anchor (lActP ⟨(a, p), haz⟩).1.1 = E₂.left.anchor p.1.2 :=
            (E₁.right_anchor_left_smul a p.1.1 haz).trans p.2
          generalize E₁.right.anchor (lActP ⟨(a, p), haz⟩).1.1 = u₁ at hobj ⊢
          generalize E₂.left.anchor p.1.2 = u₂ at hobj ⊢
          subst hobj; rfl
        have hw₁' : E₁.left.smul a p.1.1 haz = p.1.1 := by
          have := hw₁
          simp only [hk_id] at this
          change E₁.right.act ⟨(_, _), _⟩ = p.1.1 at this
          rwa [E₁.right.act_one] at this
        exact E₁.left_free a p.1.1 haz hw₁'
      left_proper := by
        rw [LeftGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨?_, fun 𝒰 ⟨z₁, z₂⟩ hlim ↦ ?_⟩
        · exact hqL_cont.prodMk (continuous_snd.comp continuous_subtype_val)
        · induction z₁ using Quotient.inductionOn with | h p₁ =>
          induction z₂ using Quotient.inductionOn with | h p₂ =>
          have hp2_lim : Tendsto (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦
              q.1.2) (𝒰 : Filter _) (𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₂)) :=
            continuous_snd.tendsto _ |>.comp hlim
          let 𝒱₀ : Filter P :=
            𝓝 p₂ ⊓ Filter.comap (Quotient.mk (balancedSetoid E₁ E₂))
              (Filter.map (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦ q.1.2) 𝒰)
          have h𝒱₀_ne : 𝒱₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hA, B, hB, hAB⟩ :=
              Filter.mem_inf_iff.mp (hemp.symm ▸ (Filter.mem_bot : (∅ : Set P) ∈ ⊥))
            obtain ⟨S, hSU, hSB⟩ := Filter.mem_comap.mp hB
            have h1 : Quotient.mk (balancedSetoid E₁ E₂) '' A ∈
                𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₂) :=
              isOpenMap_iff_nhds_le.mp hπ_open p₂ (Filter.image_mem_map hA)
            obtain ⟨z, ⟨p', hp'A, hqp'⟩, ⟨q, hqS, rfl⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot
                (Filter.inter_mem (hp2_lim h1) (Filter.image_mem_map hSU))
            have hmem : p' ∈ (∅ : Set P) := by
              rw [hAB]
              refine ⟨hp'A, hSB ?_⟩
              change Quotient.mk (balancedSetoid E₁ E₂) p' ∈ S
              rw [hqp']; exact hqS
            exact hmem
          obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le 𝒱₀
          have hv_lim : Tendsto id (𝒱 : Filter P) (𝓝 p₂) := h𝒱.trans inf_le_left
          have hv_eq : Filter.map (Quotient.mk (balancedSetoid E₁ E₂)) 𝒱 =
              Filter.map (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦ q.1.2) 𝒰 :=
            Ultrafilter.unique
              (𝒰.map (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦ q.1.2))
              (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))
          let 𝒲₀ : Filter (LeftActionPair G lAncP) :=
            Filter.comap projL 𝒰 ⊓ Filter.comap (fun q : LeftActionPair G lAncP ↦ q.1.2) 𝒱
          have h𝒲₀_ne : 𝒲₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hAU, B, hBV, hAB⟩ := Filter.mem_inf_iff.mp
              (hemp.symm ▸ (Filter.mem_bot : (∅ : Set (LeftActionPair G lAncP)) ∈ ⊥))
            obtain ⟨S₁, hS₁U, hS₁A⟩ := Filter.mem_comap.mp hAU
            obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
            have h1 : (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦ q.1.2) '' S₁ ∈
                Filter.map (fun q : LeftActionPair G (Quotient.lift lAncP hlAnc_inv) ↦ q.1.2) 𝒰 :=
              Filter.image_mem_map hS₁U
            have h2 : Quotient.mk (balancedSetoid E₁ E₂) '' S₂ ∈
                Filter.map (Quotient.mk (balancedSetoid E₁ E₂)) 𝒱 := Filter.image_mem_map hS₂V
            rw [hv_eq] at h2
            obtain ⟨z, ⟨q, hqS₁, rfl⟩, ⟨p', hp'S₂, hqp'⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot (Filter.inter_mem h1 h2)
            rcases q with ⟨⟨a₀, z₀⟩, haz₀⟩
            induction z₀ using Quotient.inductionOn with | h p₀ =>
            have ha_eq : a₀.left = lAncP p' :=
              (haz₀ : a₀.left = lAncP p₀).trans (hlAnc_inv p₀ p' (Quotient.exact hqp'.symm))
            let q' : LeftActionPair G lAncP := ⟨(a₀, p'), ha_eq⟩
            have hproj_eq : projL q' = ⟨(a₀, Quotient.mk (balancedSetoid E₁ E₂) p₀), haz₀⟩ :=
              Subtype.ext (Prod.ext rfl hqp')
            have hmem : q' ∈ (∅ : Set (LeftActionPair G lAncP)) := by
              rw [hAB]
              refine ⟨hS₁A ?_, hS₂B hp'S₂⟩
              rw [Set.mem_preimage, hproj_eq]; exact hqS₁
            exact hmem
          obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le 𝒲₀
          have hw_proj : Filter.map projL 𝒲 = 𝒰 :=
            Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_left))
          have hw_p2 : Tendsto (fun q : LeftActionPair G lAncP ↦ q.1.2) (𝒲 : Filter _) (𝓝 p₂) :=
            hv_lim.comp (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_right))
          let PairQP := { qp : LeftActionPair G lAncP × P //
            balancedSetoid E₁ E₂ (lActP qp.1) qp.2 }
          have hqL_lim : Tendsto (fun q : LeftActionPair G lAncP ↦
              Quotient.mk (balancedSetoid E₁ E₂) (lActP q)) (𝒲 : Filter _)
              (𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₁)) := by
            have : (fun q : LeftActionPair G lAncP ↦
                Quotient.mk (balancedSetoid E₁ E₂) (lActP q)) = qL ∘ projL :=
              funext fun q ↦ (hqL_eq q).symm
            rw [this, ← Filter.tendsto_map'_iff, hw_proj]
            exact continuous_fst.tendsto _ |>.comp hlim
          let 𝒬₀ : Filter PairQP :=
            Filter.comap (fun qp : PairQP ↦ qp.1.1) 𝒲 ⊓
              Filter.comap (fun qp : PairQP ↦ qp.1.2) (𝓝 p₁)
          have h𝒬₀_ne : 𝒬₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hAW, B, hBV, hAB⟩ :=
              Filter.mem_inf_iff.mp (hemp.symm ▸ (Filter.mem_bot : (∅ : Set PairQP) ∈ ⊥))
            obtain ⟨S₁, hS₁W, hS₁A⟩ := Filter.mem_comap.mp hAW
            obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
            have h1 : (fun q : LeftActionPair G lAncP ↦
                Quotient.mk (balancedSetoid E₁ E₂) (lActP q)) '' S₁ ∈
                Filter.map (fun q ↦ Quotient.mk (balancedSetoid E₁ E₂) (lActP q)) 𝒲 :=
              Filter.image_mem_map hS₁W
            have h2 : Quotient.mk (balancedSetoid E₁ E₂) '' S₂ ∈
                𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₁) :=
              isOpenMap_iff_nhds_le.mp hπ_open p₁ (Filter.image_mem_map hS₂V)
            obtain ⟨z, ⟨p', hp'S₂, hqp'⟩, ⟨q, hqS₁, rfl⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot (Filter.inter_mem (hqL_lim h2) h1)
            have hmem : (⟨(q, p'), Quotient.exact hqp'.symm⟩ : PairQP) ∈ (∅ : Set PairQP) := by
              rw [hAB]; exact ⟨hS₁A hqS₁, hS₂B hp'S₂⟩
            exact hmem
          obtain ⟨𝒬, h𝒬⟩ := Ultrafilter.exists_le 𝒬₀
          have hq_q : Filter.map (fun qp : PairQP ↦ qp.1.1) 𝒬 = 𝒲 :=
            Ultrafilter.unique 𝒲 (Filter.map_le_iff_le_comap.mpr (h𝒬.trans inf_le_left))
          have hq_p1 : Tendsto (fun qp : PairQP ↦ qp.1.2) (𝒬 : Filter _) (𝓝 p₁) :=
            Filter.tendsto_comap.mono_left (h𝒬.trans inf_le_right)
          have hq_p2 : Tendsto (fun qp : PairQP ↦ qp.1.1.1.2) (𝒬 : Filter _) (𝓝 p₂) := by
            have : (fun qp : PairQP ↦ qp.1.1.1.2) =
                (fun q : LeftActionPair G lAncP ↦ q.1.2) ∘ (fun qp : PairQP ↦ qp.1.1) := rfl
            rw [this, ← Filter.tendsto_map'_iff, hq_q]; exact hw_p2
          -- Step 4: Use `E₂.left_proper` on `k(qp)⁻¹ · qp.1.1.1.2.1.2 = qp.1.2.1.2` to get `k₀`.
          let kOf : PairQP → Quiver.Total K := fun qp ↦ Classical.choose qp.2
          have hkOf_r : ∀ qp : PairQP, E₁.right.anchor (lActP qp.1.1).1.1 = (kOf qp).right :=
            fun qp ↦ (Classical.choose_spec qp.2).1
          have hkOf_1 : ∀ qp : PairQP,
              E₁.right.smul (lActP qp.1.1).1.1 (kOf qp) (hkOf_r qp) = qp.1.2.1.1 :=
            fun qp ↦ (Classical.choose_spec qp.2).2.1
          have hkOf_2 : ∀ qp : PairQP,
              E₂.left.smul ⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩
                qp.1.1.1.2.1.2 ((lActP qp.1.1).2.symm.trans (hkOf_r qp)).symm = qp.1.2.1.2 :=
            fun qp ↦ (Classical.choose_spec qp.2).2.2
          let toPair₂ : PairQP → LeftActionPair K E₂.left.anchor := fun qp ↦
            ⟨(⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩, qp.1.1.1.2.1.2),
              ((lActP qp.1.1).2.symm.trans (hkOf_r qp)).symm⟩
          have hlim₂ : Tendsto (fun q : LeftActionPair K E₂.left.anchor ↦
              (E₂.left.act q, q.1.2))
              (𝒬.map toPair₂ : Filter _) (𝓝 (p₁.1.2, p₂.1.2)) :=
            ((continuous_snd.comp continuous_subtype_val).tendsto p₁ |>.comp hq_p1 |>.congr'
              (Eventually.of_forall fun qp ↦ (hkOf_2 qp).symm)).prodMk_nhds
              ((continuous_snd.comp continuous_subtype_val).tendsto p₂ |>.comp hq_p2)
          obtain ⟨⟨⟨kinv₀, z₂₀⟩, hkinv₀⟩, _, hle_k0⟩ :=
            (isProperMap_iff_ultrafilter.mp E₂.left_proper).2 hlim₂
          let k₀ : Quiver.Total K := ⟨kinv₀.right, kinv₀.left, inv kinv₀.hom⟩
          have hk_lim : Tendsto kOf (𝒬 : Filter _) (𝓝 k₀) := by
            have hinv_lim : Tendsto (fun qp : PairQP ↦
                (⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩ : Quiver.Total K))
                (𝒬 : Filter _) (𝓝 kinv₀) :=
              continuous_fst.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle_k0)
            refine (TauCeti.IsTopologicalGroupoid.continuous_inverse.tendsto kinv₀).comp
              hinv_lim |>.congr' ?_
            filter_upwards with qp
            exact Quiver.Total.ext rfl rfl (by simp)
          -- Step 5: `(lActP qp.1.1).1.1 = qp.1.2.1.1 · k(qp)⁻¹ → p₁.1.1 · k₀⁻¹`, so
          -- `E₁.left_proper` yields `a₀ : Quiver.Total G` with `q.1.1 → a₀`!
          have hk₀_l : k₀.left = E₁.right.anchor p₁.1.1 := by
            have h1 : Tendsto (fun qp : PairQP ↦ (kOf qp).left) (𝒬 : Filter _) (𝓝 k₀.left) :=
              TauCeti.IsTopologicalGroupoid.continuous_source.tendsto k₀ |>.comp hk_lim
            have h2 : Tendsto (fun qp : PairQP ↦ E₁.right.anchor qp.1.2.1.1)
                (𝒬 : Filter _) (𝓝 (E₁.right.anchor p₁.1.1)) :=
              (E₁.right.continuous_anchor.comp (continuous_fst.comp
                continuous_subtype_val)).tendsto p₁ |>.comp hq_p1
            refine tendsto_nhds_unique (h1.congr' ?_) h2
            filter_upwards with qp
            rw [← hkOf_1 qp, E₁.right.anchor_smul]
          let w₁₀ : Z₁ := E₁.right.smul p₁.1.1 ⟨k₀.right, k₀.left, inv k₀.hom⟩ hk₀_l.symm
          have hw₁_lim : Tendsto (fun qp : PairQP ↦ (lActP qp.1.1).1.1) (𝒬 : Filter _) (𝓝 w₁₀) := by
            let rIn : PairQP → RightActionPair K E₁.right.anchor := fun qp ↦
              ⟨(qp.1.2.1.1, ⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩),
                by rw [← hkOf_1 qp, E₁.right.anchor_smul]⟩
            have hrIn_lim : Tendsto rIn (𝒬 : Filter _)
                (𝓝 ⟨(p₁.1.1, ⟨k₀.right, k₀.left, inv k₀.hom⟩), hk₀_l.symm⟩) :=
              tendsto_subtype_rng.mpr
                (((continuous_fst.comp continuous_subtype_val).tendsto p₁ |>.comp hq_p1).prodMk_nhds
                  (TauCeti.IsTopologicalGroupoid.continuous_inverse.tendsto k₀ |>.comp hk_lim))
            refine (E₁.right.continuous_act.tendsto _).comp hrIn_lim |>.congr' ?_
            filter_upwards with qp
            change E₁.right.smul qp.1.2.1.1 ⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩ _ =
              (lActP qp.1.1).1.1
            simp only [← hkOf_1 qp]
            exact E₁.right.smul_inv_smul _ _ _
          let toPair₁ : PairQP → LeftActionPair G E₁.left.anchor := fun qp ↦
            ⟨(qp.1.1.1.1, qp.1.1.1.2.1.1), qp.1.1.2⟩
          have hlim₁ : Tendsto (fun q : LeftActionPair G E₁.left.anchor ↦
              (E₁.left.act q, q.1.2))
              (𝒬.map toPair₁ : Filter _) (𝓝 (w₁₀, p₂.1.1)) :=
            hw₁_lim.prodMk_nhds
              ((continuous_fst.comp continuous_subtype_val).tendsto p₂ |>.comp hq_p2)
          obtain ⟨⟨⟨a₀, z₁₀'⟩, ha₀⟩, _, hle_a0⟩ :=
            (isProperMap_iff_ultrafilter.mp E₁.left_proper).2 hlim₁
          have hz₁₀'_eq : z₁₀' = p₂.1.1 := tendsto_nhds_unique
            (continuous_snd.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle_a0))
            ((continuous_fst.comp continuous_subtype_val).tendsto p₂ |>.comp hq_p2)
          have ha₀' : a₀.left = lAncP p₂ := ha₀.trans (congrArg E₁.left.anchor hz₁₀'_eq)
          have hproj_lim : Tendsto (projL ∘ fun qp : PairQP ↦ qp.1.1) (𝒬 : Filter _)
              (𝓝 ⟨(a₀, Quotient.mk (balancedSetoid E₁ E₂) p₂), ha₀'⟩) := by
            refine tendsto_subtype_rng.mpr
              ((continuous_fst.tendsto _ |>.comp
                (continuous_subtype_val.tendsto _ |>.comp hle_a0)).prodMk_nhds
                (continuous_quotient_mk'.tendsto p₂ |>.comp hq_p2))
          have hmap_eq : Filter.map (projL ∘ fun qp : PairQP ↦ qp.1.1) 𝒬 = 𝒰 := by
            rw [← Filter.map_map, hq_q, hw_proj]
          refine ⟨⟨(a₀, Quotient.mk (balancedSetoid E₁ E₂) p₂), ha₀'⟩, ?_, ?_⟩
          · refine Prod.ext (tendsto_nhds_unique
              ((hqL_cont.tendsto _).comp hproj_lim)
              ((continuous_quotient_mk'.tendsto p₁ |>.comp hq_p1).congr'
                (Eventually.of_forall fun qp ↦
                  (Quotient.sound qp.2).symm.trans (hqL_eq qp.1.1).symm))) rfl
          · rwa [← hmap_eq]
      right_free := fun z b hzb hact ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change qR (projR ⟨(p, b), hzb⟩) = Quotient.mk _ p at hact
        rw [hqR_eq] at hact
        obtain ⟨k, hk, hw₁, hw₂⟩ := Quotient.exact hact
        have hk_id := E₁.right_free p.1.1 k hk hw₁
        have hkinv : (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K) =
            ⟨E₂.left.anchor p.1.2, E₂.left.anchor p.1.2, 𝟙 (E₂.left.anchor p.1.2)⟩ := by
          obtain ⟨y₁, y₂, ψ⟩ := k
          simp only [Quiver.Total.mk.injEq] at hk_id
          rcases hk_id with ⟨rfl, rfl, hψ⟩
          obtain rfl : ψ = 𝟙 _ := eq_of_heq hψ
          simp only [IsIso.inv_id]
          have hobj : E₁.right.anchor p.1.1 = E₂.left.anchor p.1.2 := p.2
          generalize E₁.right.anchor p.1.1 = u at hobj ⊢
          subst hobj; rfl
        have hw₂' : E₂.right.smul p.1.2 b hzb = p.1.2 := by
          have := hw₂
          simp only [hkinv] at this
          have h1 : E₂.left.smul
              ⟨E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
               E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
               𝟙 (E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2)⟩
              (rActP ⟨(p, b), hzb⟩).1.2 rfl =
              (rActP ⟨(p, b), hzb⟩).1.2 :=
            E₂.left.one_act (rActP ⟨(p, b), hzb⟩).1.2
          have h2 : E₂.left.smul
              ⟨E₂.left.anchor p.1.2, E₂.left.anchor p.1.2, 𝟙 (E₂.left.anchor p.1.2)⟩
              (rActP ⟨(p, b), hzb⟩).1.2 ((rActP ⟨(p, b), hzb⟩).2.symm.trans p.2).symm =
              E₂.left.smul
              ⟨E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
               E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
               𝟙 (E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2)⟩
              (rActP ⟨(p, b), hzb⟩).1.2 rfl := by
            have hanc : E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2 = E₂.left.anchor p.1.2 :=
              (rActP ⟨(p, b), hzb⟩).2.symm.trans p.2
            have hmk : (⟨E₂.left.anchor p.1.2, E₂.left.anchor p.1.2,
                𝟙 (E₂.left.anchor p.1.2)⟩ : Quiver.Total K) =
                ⟨E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
                 E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2,
                 𝟙 (E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2)⟩ := by
              generalize E₂.left.anchor (rActP ⟨(p, b), hzb⟩).1.2 = u₁ at hanc ⊢
              generalize E₂.left.anchor p.1.2 = u₂ at hanc ⊢
              subst hanc; rfl
            congr 1
          exact (h2.trans h1).symm.trans this
        exact E₂.right_free p.1.2 b hzb hw₂'
      right_proper := by
        rw [RightGroupoidAction.isProper_iff, isProperMap_iff_ultrafilter]
        refine ⟨?_, fun 𝒰 ⟨z₁, z₂⟩ hlim ↦ ?_⟩
        · exact (continuous_fst.comp continuous_subtype_val).prodMk hqR_cont
        · induction z₁ using Quotient.inductionOn with | h p₁ =>
          induction z₂ using Quotient.inductionOn with | h p₂ =>
          have hp1_lim : Tendsto (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦
              q.1.1) (𝒰 : Filter _) (𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₁)) :=
            continuous_fst.tendsto _ |>.comp hlim
          let 𝒱₀ : Filter P :=
            𝓝 p₁ ⊓ Filter.comap (Quotient.mk (balancedSetoid E₁ E₂))
              (Filter.map (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦ q.1.1) 𝒰)
          have h𝒱₀_ne : 𝒱₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hA, B, hB, hAB⟩ :=
              Filter.mem_inf_iff.mp (hemp.symm ▸ (Filter.mem_bot : (∅ : Set P) ∈ ⊥))
            obtain ⟨S, hSU, hSB⟩ := Filter.mem_comap.mp hB
            have h1 : Quotient.mk (balancedSetoid E₁ E₂) '' A ∈
                𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₁) :=
              isOpenMap_iff_nhds_le.mp hπ_open p₁ (Filter.image_mem_map hA)
            obtain ⟨z, ⟨p', hp'A, hqp'⟩, ⟨q, hqS, rfl⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot
                (Filter.inter_mem (hp1_lim h1) (Filter.image_mem_map hSU))
            have hmem : p' ∈ (∅ : Set P) := by
              rw [hAB]
              refine ⟨hp'A, hSB ?_⟩
              change Quotient.mk (balancedSetoid E₁ E₂) p' ∈ S
              rw [hqp']; exact hqS
            exact hmem
          obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le 𝒱₀
          have hv_lim : Tendsto id (𝒱 : Filter P) (𝓝 p₁) := h𝒱.trans inf_le_left
          have hv_eq : Filter.map (Quotient.mk (balancedSetoid E₁ E₂)) 𝒱 =
              Filter.map (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦ q.1.1) 𝒰 :=
            Ultrafilter.unique
              (𝒰.map (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦ q.1.1))
              (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))
          let 𝒲₀ : Filter (RightActionPair H rAncP) :=
            Filter.comap projR 𝒰 ⊓ Filter.comap (fun q : RightActionPair H rAncP ↦ q.1.1) 𝒱
          have h𝒲₀_ne : 𝒲₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hAU, B, hBV, hAB⟩ := Filter.mem_inf_iff.mp
              (hemp.symm ▸ (Filter.mem_bot : (∅ : Set (RightActionPair H rAncP)) ∈ ⊥))
            obtain ⟨S₁, hS₁U, hS₁A⟩ := Filter.mem_comap.mp hAU
            obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
            have h1 : (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦ q.1.1) '' S₁ ∈
                Filter.map (fun q : RightActionPair H (Quotient.lift rAncP hrAnc_inv) ↦ q.1.1) 𝒰 :=
              Filter.image_mem_map hS₁U
            have h2 : Quotient.mk (balancedSetoid E₁ E₂) '' S₂ ∈
                Filter.map (Quotient.mk (balancedSetoid E₁ E₂)) 𝒱 := Filter.image_mem_map hS₂V
            rw [hv_eq] at h2
            obtain ⟨z, ⟨q, hqS₁, rfl⟩, ⟨p', hp'S₂, hqp'⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot (Filter.inter_mem h1 h2)
            rcases q with ⟨⟨z₀, b₀⟩, hzb₀⟩
            induction z₀ using Quotient.inductionOn with | h p₀ =>
            have hb_eq : rAncP p' = b₀.right :=
              (hrAnc_inv p' p₀ (Quotient.exact hqp')).trans (hzb₀ : rAncP p₀ = b₀.right)
            let q' : RightActionPair H rAncP := ⟨(p', b₀), hb_eq⟩
            have hproj_eq : projR q' = ⟨(Quotient.mk (balancedSetoid E₁ E₂) p₀, b₀), hzb₀⟩ :=
              Subtype.ext (Prod.ext hqp' rfl)
            have hmem : q' ∈ (∅ : Set (RightActionPair H rAncP)) := by
              rw [hAB]
              refine ⟨hS₁A ?_, hS₂B hp'S₂⟩
              rw [Set.mem_preimage, hproj_eq]; exact hqS₁
            exact hmem
          obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le 𝒲₀
          have hw_proj : Filter.map projR 𝒲 = 𝒰 :=
            Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_left))
          have hw_p1 : Tendsto (fun q : RightActionPair H rAncP ↦ q.1.1) (𝒲 : Filter _) (𝓝 p₁) :=
            hv_lim.comp (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_right))
          let PairQP := { qp : RightActionPair H rAncP × P //
            balancedSetoid E₁ E₂ (rActP qp.1) qp.2 }
          have hqR_lim : Tendsto (fun q : RightActionPair H rAncP ↦
              Quotient.mk (balancedSetoid E₁ E₂) (rActP q)) (𝒲 : Filter _)
              (𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₂)) := by
            have : (fun q : RightActionPair H rAncP ↦
                Quotient.mk (balancedSetoid E₁ E₂) (rActP q)) = qR ∘ projR :=
              funext fun q ↦ (hqR_eq q).symm
            rw [this, ← Filter.tendsto_map'_iff, hw_proj]
            exact continuous_snd.tendsto _ |>.comp hlim
          let 𝒬₀ : Filter PairQP :=
            Filter.comap (fun qp : PairQP ↦ qp.1.1) 𝒲 ⊓
              Filter.comap (fun qp : PairQP ↦ qp.1.2) (𝓝 p₂)
          have h𝒬₀_ne : 𝒬₀.NeBot := by
            rw [Filter.neBot_iff]; intro hemp
            obtain ⟨A, hAW, B, hBV, hAB⟩ :=
              Filter.mem_inf_iff.mp (hemp.symm ▸ (Filter.mem_bot : (∅ : Set PairQP) ∈ ⊥))
            obtain ⟨S₁, hS₁W, hS₁A⟩ := Filter.mem_comap.mp hAW
            obtain ⟨S₂, hS₂V, hS₂B⟩ := Filter.mem_comap.mp hBV
            have h1 : (fun q : RightActionPair H rAncP ↦
                Quotient.mk (balancedSetoid E₁ E₂) (rActP q)) '' S₁ ∈
                Filter.map (fun q ↦ Quotient.mk (balancedSetoid E₁ E₂) (rActP q)) 𝒲 :=
              Filter.image_mem_map hS₁W
            have h2 : Quotient.mk (balancedSetoid E₁ E₂) '' S₂ ∈
                𝓝 (Quotient.mk (balancedSetoid E₁ E₂) p₂) :=
              isOpenMap_iff_nhds_le.mp hπ_open p₂ (Filter.image_mem_map hS₂V)
            obtain ⟨z, ⟨p', hp'S₂, hqp'⟩, ⟨q, hqS₁, rfl⟩⟩ :=
              Filter.NeBot.nonempty_of_mem Filter.map_neBot (Filter.inter_mem (hqR_lim h2) h1)
            have hmem : (⟨(q, p'), Quotient.exact hqp'.symm⟩ : PairQP) ∈ (∅ : Set PairQP) := by
              rw [hAB]; exact ⟨hS₁A hqS₁, hS₂B hp'S₂⟩
            exact hmem
          obtain ⟨𝒬, h𝒬⟩ := Ultrafilter.exists_le 𝒬₀
          have hq_q : Filter.map (fun qp : PairQP ↦ qp.1.1) 𝒬 = 𝒲 :=
            Ultrafilter.unique 𝒲 (Filter.map_le_iff_le_comap.mpr (h𝒬.trans inf_le_left))
          have hq_p2 : Tendsto (fun qp : PairQP ↦ qp.1.2) (𝒬 : Filter _) (𝓝 p₂) :=
            Filter.tendsto_comap.mono_left (h𝒬.trans inf_le_right)
          have hq_p1 : Tendsto (fun qp : PairQP ↦ qp.1.1.1.1) (𝒬 : Filter _) (𝓝 p₁) := by
            have : (fun qp : PairQP ↦ qp.1.1.1.1) =
                (fun q : RightActionPair H rAncP ↦ q.1.1) ∘ (fun qp : PairQP ↦ qp.1.1) := rfl
            rw [this, ← Filter.tendsto_map'_iff, hq_q]; exact hw_p1
          let kOf : PairQP → Quiver.Total K := fun qp ↦ Classical.choose qp.2
          have hkOf_r : ∀ qp : PairQP, E₁.right.anchor qp.1.1.1.1.1.1 = (kOf qp).right :=
            fun qp ↦ (Classical.choose_spec qp.2).1
          have hkOf_1 : ∀ qp : PairQP,
              E₁.right.smul qp.1.1.1.1.1.1 (kOf qp) (hkOf_r qp) = qp.1.2.1.1 :=
            fun qp ↦ (Classical.choose_spec qp.2).2.1
          have hkOf_2 : ∀ qp : PairQP,
              E₂.left.smul ⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩
                (rActP qp.1.1).1.2 ((rActP qp.1.1).2.symm.trans (hkOf_r qp)).symm = qp.1.2.1.2 :=
            fun qp ↦ (Classical.choose_spec qp.2).2.2
          let toPair₁ : PairQP → RightActionPair K E₁.right.anchor := fun qp ↦
            ⟨(qp.1.1.1.1.1.1, kOf qp), hkOf_r qp⟩
          have hlim₁ : Tendsto (fun q : RightActionPair K E₁.right.anchor ↦
              (q.1.1, E₁.right.act q))
              (𝒬.map toPair₁ : Filter _) (𝓝 (p₁.1.1, p₂.1.1)) :=
            ((continuous_fst.comp continuous_subtype_val).tendsto p₁ |>.comp hq_p1).prodMk_nhds
              ((continuous_fst.comp continuous_subtype_val).tendsto p₂ |>.comp hq_p2 |>.congr'
                (Eventually.of_forall fun qp ↦ (hkOf_1 qp).symm))
          obtain ⟨⟨⟨z₁₀, k₀⟩, hk₀⟩, _, hle_k0⟩ :=
            (isProperMap_iff_ultrafilter.mp E₁.right_proper).2 hlim₁
          have hk_lim : Tendsto kOf (𝒬 : Filter _) (𝓝 k₀) :=
            continuous_snd.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle_k0)
          have hk₀_l : k₀.left = E₂.left.anchor p₂.1.2 := by
            have h1 : Tendsto (fun qp : PairQP ↦ (kOf qp).left) (𝒬 : Filter _) (𝓝 k₀.left) :=
              TauCeti.IsTopologicalGroupoid.continuous_source.tendsto k₀ |>.comp hk_lim
            have h2 : Tendsto (fun qp : PairQP ↦ E₂.left.anchor qp.1.2.1.2)
                (𝒬 : Filter _) (𝓝 (E₂.left.anchor p₂.1.2)) :=
              (E₂.left.continuous_anchor.comp (continuous_snd.comp
                continuous_subtype_val)).tendsto p₂ |>.comp hq_p2
            refine tendsto_nhds_unique (h1.congr' ?_) h2
            filter_upwards with qp
            rw [← hkOf_2 qp, E₂.left.anchor_smul]
          let w₂₀ : Z₂ := E₂.left.smul k₀ p₂.1.2 hk₀_l
          have hw₂_lim : Tendsto (fun qp : PairQP ↦ (rActP qp.1.1).1.2) (𝒬 : Filter _) (𝓝 w₂₀) := by
            let lIn : PairQP → LeftActionPair K E₂.left.anchor := fun qp ↦
              ⟨(kOf qp, qp.1.2.1.2), by rw [← hkOf_2 qp, E₂.left.anchor_smul]⟩
            have hlIn_lim : Tendsto lIn (𝒬 : Filter _) (𝓝 ⟨(k₀, p₂.1.2), hk₀_l⟩) :=
              tendsto_subtype_rng.mpr
                (hk_lim.prodMk_nhds
                  ((continuous_snd.comp continuous_subtype_val).tendsto p₂ |>.comp hq_p2))
            refine (E₂.left.continuous_act.tendsto _).comp hlIn_lim |>.congr' ?_
            filter_upwards with qp
            have hinv_inv : (⟨(⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩ :
                Quiver.Total K).right,
                (⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩ : Quiver.Total K).left,
                inv (⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩ : Quiver.Total K).hom⟩ :
                Quiver.Total K) = kOf qp := Quiver.Total.ext rfl rfl (by simp)
            have h1 := E₂.left.inv_smul_smul ⟨(kOf qp).right, (kOf qp).left, inv (kOf qp).hom⟩
              (rActP qp.1.1).1.2 ((rActP qp.1.1).2.symm.trans (hkOf_r qp)).symm
            simp only [hinv_inv, hkOf_2 qp] at h1
            exact h1
          let toPair₂ : PairQP → RightActionPair H E₂.right.anchor := fun qp ↦
            ⟨(qp.1.1.1.1.1.2, qp.1.1.1.2), qp.1.1.2⟩
          have hlim₂ : Tendsto (fun q : RightActionPair H E₂.right.anchor ↦
              (q.1.1, E₂.right.act q))
              (𝒬.map toPair₂ : Filter _) (𝓝 (p₁.1.2, w₂₀)) :=
            ((continuous_snd.comp continuous_subtype_val).tendsto p₁ |>.comp hq_p1).prodMk_nhds
              hw₂_lim
          obtain ⟨⟨⟨z₂₀', b₀⟩, hb₀⟩, _, hle_b0⟩ :=
            (isProperMap_iff_ultrafilter.mp E₂.right_proper).2 hlim₂
          have hz₂₀'_eq : z₂₀' = p₁.1.2 := tendsto_nhds_unique
            (continuous_fst.tendsto _ |>.comp (continuous_subtype_val.tendsto _ |>.comp hle_b0))
            ((continuous_snd.comp continuous_subtype_val).tendsto p₁ |>.comp hq_p1)
          have hb₀' : rAncP p₁ = b₀.right := (congrArg E₂.right.anchor hz₂₀'_eq.symm).trans hb₀
          have hproj_lim : Tendsto (projR ∘ fun qp : PairQP ↦ qp.1.1) (𝒬 : Filter _)
              (𝓝 ⟨(Quotient.mk (balancedSetoid E₁ E₂) p₁, b₀), hb₀'⟩) := by
            refine tendsto_subtype_rng.mpr
              ((continuous_quotient_mk'.tendsto p₁ |>.comp hq_p1).prodMk_nhds
                (continuous_snd.tendsto _ |>.comp
                  (continuous_subtype_val.tendsto _ |>.comp hle_b0)))
          have hmap_eq : Filter.map (projR ∘ fun qp : PairQP ↦ qp.1.1) 𝒬 = 𝒰 := by
            rw [← Filter.map_map, hq_q, hw_proj]
          refine ⟨⟨(Quotient.mk (balancedSetoid E₁ E₂) p₁, b₀), hb₀'⟩, ?_, ?_⟩
          · refine Prod.ext rfl (tendsto_nhds_unique
              ((hqR_cont.tendsto _).comp hproj_lim)
              ((continuous_quotient_mk'.tendsto p₂ |>.comp hq_p2).congr'
                (Eventually.of_forall fun qp ↦
                  (Quotient.sound qp.2).symm.trans (hqR_eq qp.1.1).symm)))
          · rwa [← hmap_eq]
      left_anchor_right_smul := fun z b hzb ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change Quotient.lift lAncP hlAnc_inv (qR (projR ⟨(p, b), hzb⟩)) = lAncP p
        rw [hqR_eq]; rfl
      right_anchor_left_smul := fun a z haz ↦ by
        induction z using Quotient.inductionOn with | h p =>
        change Quotient.lift rAncP hrAnc_inv (qL (projL ⟨(a, p), haz⟩)) = rAncP p
        rw [hqL_eq]; rfl
      smul_comm := fun a z b haz hzb ↦ by
        induction z using Quotient.inductionOn with | h p =>
        have hL : leftAct.smul a (Quotient.mk (balancedSetoid E₁ E₂) p) haz =
            Quotient.mk (balancedSetoid E₁ E₂) (lActP ⟨(a, p), haz⟩) := hqL_eq ⟨(a, p), haz⟩
        have hR : rightAct.smul (Quotient.mk (balancedSetoid E₁ E₂) p) b hzb =
            Quotient.mk (balancedSetoid E₁ E₂) (rActP ⟨(p, b), hzb⟩) := hqR_eq ⟨(p, b), hzb⟩
        have h1 : leftAct.smul a (rightAct.smul (Quotient.mk (balancedSetoid E₁ E₂) p) b hzb)
              (haz.trans (by
                change lAncP p = Quotient.lift lAncP hlAnc_inv (qR (projR ⟨(p, b), hzb⟩))
                rw [hqR_eq]; rfl)) =
            qL (projL ⟨(a, rActP ⟨(p, b), hzb⟩), haz⟩) := by
          change qL ⟨(a, rightAct.smul (Quotient.mk (balancedSetoid E₁ E₂) p) b hzb), _⟩ =
            qL ⟨(a, Quotient.mk (balancedSetoid E₁ E₂) (rActP ⟨(p, b), hzb⟩)), _⟩
          congr 1; exact Subtype.ext (Prod.ext rfl hR)
        have h2 : rightAct.smul (leftAct.smul a (Quotient.mk (balancedSetoid E₁ E₂) p) haz) b
              ((by
                rw [hqL_eq]; rfl :
                  Quotient.lift rAncP hrAnc_inv (qL (projL ⟨(a, p), haz⟩)) = rAncP p).trans hzb) =
            qR (projR ⟨(lActP ⟨(a, p), haz⟩, b), hzb⟩) := by
          change qR ⟨(leftAct.smul a (Quotient.mk (balancedSetoid E₁ E₂) p) haz, b), _⟩ =
            qR ⟨(Quotient.mk (balancedSetoid E₁ E₂) (lActP ⟨(a, p), haz⟩), b), _⟩
          congr 1; exact Subtype.ext (Prod.ext hL rfl)
        exact (h1.trans ((hqL_eq _).trans ((hqR_eq _).symm.trans h2.symm))).symm
      isOpenMap_left_anchor := by
        intro U hU
        have hsurj : Quotient.lift lAncP hlAnc_inv '' U =
            lAncP '' (Quotient.mk (balancedSetoid E₁ E₂) ⁻¹' U) := by
          ext g; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hzU, rfl⟩; induction z using Quotient.inductionOn with | h p =>
            exact ⟨p, hzU, rfl⟩
          · rintro ⟨p, hpU, rfl⟩; exact ⟨Quotient.mk _ p, hpU, rfl⟩
        rw [hsurj]
        have hlAnc_open : IsOpenMap lAncP := by
          rw [isOpenMap_iff_nhds_le]; intro p V hV
          obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val p ▸ hV)
          obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
          dsimp only [lAncP]
          refine Filter.mem_of_superset
            ((E₁.isOpenMap_left_anchor.image_mem_nhds
              (Filter.inter_mem hW₁ (E₁.right.continuous_anchor.continuousAt.preimage_mem_nhds
                (p.2 ▸ E₂.isOpenMap_left_anchor.image_mem_nhds hW₂))))) ?_
          rintro _ ⟨z₁, ⟨hz₁W₁, z₂, hz₂W₂, hz₁₂⟩, rfl⟩
          have hmemW : (⟨(z₁, z₂), hz₁₂.symm⟩ : P) ∈ Subtype.val ⁻¹' W :=
            hW₁₂ (⟨hz₁W₁, hz₂W₂⟩ : (z₁, z₂) ∈ W₁ ×ˢ W₂)
          exact hWV hmemW
        exact hlAnc_open _ (hU.preimage continuous_quotient_mk')
      bijective_left_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun u ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h z₁ =>
          induction q₂ using Quotient.inductionOn with | h z₂ =>
          induction z₁ using Quotient.inductionOn with | h p₁ =>
          induction z₂ using Quotient.inductionOn with | h p₂ =>
          apply Quotient.sound
          obtain ⟨k, hk, hact_k⟩ := (E₁.left_anchor_eq_iff p₁.1.1 p₂.1.1).mp h
          let w₂ : Z₂ := E₂.left.smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 (hk.symm.trans p₁.2)
          have hw₂_anc : E₂.left.anchor w₂ = E₂.left.anchor p₂.1.2 := by
            dsimp only [w₂]
            rw [E₂.left.anchor_smul, ← p₂.2, ← hact_k]
            exact (E₁.right.anchor_smul p₁.1.1 k hk).symm
          obtain ⟨b, hb, hact_b⟩ := (E₂.left_anchor_eq_iff w₂ p₂.1.2).mp hw₂_anc
          have hb' : rAncP p₁ = b.right :=
            (E₂.right_anchor_left_smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 _).symm.trans hb
          refine ⟨b, hb', ?_⟩
          change qR (projR ⟨(p₁, b), hb'⟩) = Quotient.mk (balancedSetoid E₁ E₂) p₂
          rw [hqR_eq]
          exact Quotient.sound ⟨k, hk, hact_k, (E₂.smul_comm ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 b
            (hk.symm.trans p₁.2) hb').symm.trans hact_b⟩
        · obtain ⟨z₁, hz₁⟩ := E₁.surjective_left_anchor u
          obtain ⟨z₂, hz₂⟩ := E₂.surjective_left_anchor (E₁.right.anchor z₁)
          exact ⟨Quotient.mk _ (Quotient.mk _ ⟨(z₁, z₂), hz₂.symm⟩), hz₁⟩
      isOpenMap_right_anchor := by
        intro U hU
        have hsurj : Quotient.lift rAncP hrAnc_inv '' U =
            rAncP '' (Quotient.mk (balancedSetoid E₁ E₂) ⁻¹' U) := by
          ext h; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hzU, rfl⟩; induction z using Quotient.inductionOn with | h p =>
            exact ⟨p, hzU, rfl⟩
          · rintro ⟨p, hpU, rfl⟩; exact ⟨Quotient.mk _ p, hpU, rfl⟩
        rw [hsurj]
        have hrAnc_open : IsOpenMap rAncP := by
          rw [isOpenMap_iff_nhds_le]; intro p V hV
          obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val p ▸ hV)
          obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := mem_nhds_prod_iff.mp hW
          dsimp only [rAncP]
          refine Filter.mem_of_superset
            ((E₂.isOpenMap_right_anchor.image_mem_nhds
              (Filter.inter_mem hW₂ (E₂.left.continuous_anchor.continuousAt.preimage_mem_nhds
                (p.2.symm ▸ E₁.isOpenMap_right_anchor.image_mem_nhds hW₁))))) ?_
          rintro _ ⟨z₂, ⟨hz₂W₂, z₁, hz₁W₁, hz₂₁⟩, rfl⟩
          have hmemW : (⟨(z₁, z₂), hz₂₁⟩ : P) ∈ Subtype.val ⁻¹' W :=
            hW₁₂ (⟨hz₁W₁, hz₂W₂⟩ : (z₁, z₂) ∈ W₁ ×ˢ W₂)
          exact hWV hmemW
        exact hrAnc_open _ (hU.preimage continuous_quotient_mk')
      bijective_right_quotient := by
        refine ⟨fun q₁ q₂ h ↦ ?_, fun v ↦ ?_⟩
        · induction q₁ using Quotient.inductionOn with | h z₁ =>
          induction q₂ using Quotient.inductionOn with | h z₂ =>
          induction z₁ using Quotient.inductionOn with | h p₁ =>
          induction z₂ using Quotient.inductionOn with | h p₂ =>
          symm; apply Quotient.sound
          obtain ⟨k, hk, hact_k⟩ := (E₂.right_anchor_eq_iff p₁.1.2 p₂.1.2).mp h
          have hk_r : E₂.left.anchor p₁.1.2 = k.right :=
            (congrArg E₂.left.anchor hact_k).symm.trans (E₂.left.anchor_smul k p₂.1.2 hk)
          let w₁ : Z₁ := E₁.right.smul p₂.1.1 ⟨k.right, k.left, inv k.hom⟩
            (p₂.2.trans hk.symm)
          have hw₁_anc : E₁.right.anchor w₁ = E₁.right.anchor p₁.1.1 := by
            dsimp only [w₁]
            rw [E₁.right.anchor_smul, p₁.2, hk_r]
          obtain ⟨a, ha, hact_a⟩ := (E₁.right_anchor_eq_iff w₁ p₁.1.1).mp hw₁_anc
          have ha' : a.left = lAncP p₁ := ha
          refine ⟨a, ha', ?_⟩
          change qL (projL ⟨(a, p₁), ha'⟩) = Quotient.mk (balancedSetoid E₁ E₂) p₂
          rw [hqL_eq]
          refine Quotient.sound ⟨k,
            (E₁.right_anchor_left_smul a p₁.1.1 ha').trans (p₁.2.trans hk_r), ?_, ?_⟩
          · have hinv_inv : (⟨(⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).right,
                (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).left,
                inv (⟨k.right, k.left, inv k.hom⟩ : Quiver.Total K).hom⟩ : Quiver.Total K) = k :=
              Quiver.Total.ext rfl rfl (by simp)
            have h1 := E₁.right.smul_inv_smul p₂.1.1 ⟨k.right, k.left, inv k.hom⟩
              (p₂.2.trans hk.symm)
            simp only [hinv_inv] at h1
            calc E₁.right.smul (E₁.left.smul a p₁.1.1 ha') k
                  ((E₁.right_anchor_left_smul a p₁.1.1 ha').trans (p₁.2.trans hk_r))
                _ = E₁.right.smul w₁ k ((congrArg E₁.right.anchor hact_a.symm).trans
                    ((E₁.right_anchor_left_smul a p₁.1.1 ha').trans (p₁.2.trans hk_r))) := by
                  congr 1
                _ = p₂.1.1 := h1
          · change E₂.left.smul ⟨k.right, k.left, inv k.hom⟩ p₁.1.2 _ = p₂.1.2
            simp only [← hact_k]
            exact E₂.left.inv_smul_smul k p₂.1.2 hk
        · obtain ⟨z₂, hz₂⟩ := E₂.surjective_right_anchor v
          obtain ⟨z₁, hz₁⟩ := E₁.surjective_right_anchor (E₂.left.anchor z₂)
          exact ⟨Quotient.mk _ (Quotient.mk _ ⟨(z₁, z₂), hz₁⟩), hz₂⟩ }

end Composition

end GroupoidEquivalence

/-! ### 3. Blow-Up Isomorphism Theorem (`thm-main-tool`) -/

private theorem homOfEq_comp_homOfEq {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    Quiver.homOfEq (f ≫ g) hX hZ = Quiver.homOfEq f hX hY ≫ Quiver.homOfEq g hY hZ := by
  subst hX hY hZ; rfl

private theorem homOfEq_id_eq_id {C : Type*} [Category C] {X X' : C} (hX : X = X') :
    Quiver.homOfEq (𝟙 X) hX hX = 𝟙 X' := by
  subst hX; rfl

/-- **Blow-up isomorphism criterion (`\label{thm-main-tool}`, Williams *Tool Kit* Theorem 2.52)**:
two locally compact Hausdorff groupoids `G : Type u` and `H : Type v` with open range and source
maps are equivalent if and only if there exist continuous open surjections `f : X → G` and
`g : Y → H` from locally compact Hausdorff spaces `X, Y : Type (max u v uG uH)` such that the
blow-ups `BlowUp G f` and `BlowUp H g` are isomorphic as topological groupoids. -/
theorem equivalentGroupoids_iff_exists_blowUp_iso.{u, v, uG, uH} {G : Type u} {H : Type v}
    [Category.{uG, u} G] [IsGroupoid G] [Category.{uH, v} H] [IsGroupoid H]
    [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [IsOpenGroupoid G] [IsOpenGroupoid H] :
    EquivalentGroupoids G H ↔
      ∃ (X Y : Type (max u v uG uH)) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
        (_ : LocallyCompactSpace X) (_ : T2Space X)
        (_ : LocallyCompactSpace Y) (_ : T2Space Y)
        (f : X → G) (g : Y → H),
        Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧
        Continuous g ∧ IsOpenMap g ∧ Function.Surjective g ∧
        Nonempty (TopGroupoidIso (BlowUp G f) (BlowUp H g)) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := H)
  have := IsOpenGroupoid.t2Space_obj (G := H)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := H)
  have := IsOpenGroupoid.t2Space_total (G := H)
  constructor
  · rintro ⟨Z, tZ, ⟨E⟩⟩
    have := E.locallyCompactSpace; have := E.t2Space
    have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
    have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
    let fwdPair : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
        { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun {z w} γhom ↦
      ⟨(w, E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl),
        (E.left_anchor_eq_iff w _).mp
          (E.left.anchor_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl).symm⟩
    have hfwd_l : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
        (E.right.trans (fwdPair γhom)).left = E.right.anchor z := fun {z w} γhom ↦
      (E.right.anchor_smul w _ (E.right.trans_right (fwdPair γhom))).symm.trans
        ((congrArg E.right.anchor (E.right.trans_smul (fwdPair γhom))).trans
          (E.right_anchor_left_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl))
    let fwdMap : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
        (E.right.anchor z ⟶ E.right.anchor w) := fun {z w} γhom ↦
      Quiver.homOfEq (E.right.trans (fwdPair γhom)).hom (hfwd_l γhom)
        (E.right.trans_right (fwdPair γhom)).symm
    let bwdPair : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
        { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun {z w} ηhom ↦
      ⟨(E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl, z),
        (E.right_anchor_eq_iff _ z).mp
          (E.right.anchor_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl)⟩
    have hbwd_r : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
        (E.left.trans (bwdPair ηhom)).right = E.left.anchor w := fun {z w} ηhom ↦
      (E.left.anchor_smul _ z (E.left.trans_left (bwdPair ηhom))).symm.trans
        ((congrArg E.left.anchor (E.left.trans_smul (bwdPair ηhom))).trans
          (E.left_anchor_right_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl))
    let bwdMap : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
        (E.left.anchor z ⟶ E.left.anchor w) := fun {z w} ηhom ↦
      Quiver.homOfEq (E.left.trans (bwdPair ηhom)).hom (E.left.trans_left (bwdPair ηhom))
        (hbwd_r ηhom)
    have hfwd_spec : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
          E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl := fun {z w} γhom ↦ by
      have heq : (⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ : Quiver.Total H) =
          E.right.trans (fwdPair γhom) :=
        Quiver.Total.ext (hfwd_l γhom).symm (E.right.trans_right (fwdPair γhom))
          (Quiver.homOfEq_heq (hfwd_l γhom) (E.right.trans_right (fwdPair γhom)).symm _)
      exact (by congr 1 : E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
        E.right.smul w (E.right.trans (fwdPair γhom)) (E.right.trans_right (fwdPair γhom))).trans
          (E.right.trans_smul (fwdPair γhom))
    have hbwd_spec : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
          E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl := fun {z w} ηhom ↦ by
      have heq : (⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ : Quiver.Total G) =
          E.left.trans (bwdPair ηhom) :=
        Quiver.Total.ext (E.left.trans_left (bwdPair ηhom)).symm (hbwd_r ηhom).symm
          (Quiver.homOfEq_heq (E.left.trans_left (bwdPair ηhom)) (hbwd_r ηhom) _)
      exact (by congr 1 : E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
        E.left.smul (E.left.trans (bwdPair ηhom)) z (E.left.trans_left (bwdPair ηhom))).trans
          (E.left.trans_smul (bwdPair ηhom))
    have hfwd_unique : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w)
        (ηhom : E.right.anchor z ⟶ E.right.anchor w),
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl =
          E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl → fwdMap γhom = ηhom :=
      fun {z w} γhom ηhom hsmul ↦ by
        have heq := E.right.eq_of_smul_eq E.right_free rfl rfl ((hfwd_spec γhom).trans hsmul.symm)
        exact eq_of_heq (Quiver.Total.mk.inj heq).2.2
    have hbwd_unique : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w)
        (γhom : E.left.anchor z ⟶ E.left.anchor w),
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl =
          E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl → bwdMap ηhom = γhom :=
      fun {z w} ηhom γhom hsmul ↦ by
        have heq := E.left.eq_of_smul_eq E.left_free rfl rfl ((hbwd_spec ηhom).trans hsmul.symm)
        exact eq_of_heq (Quiver.Total.mk.inj heq).2.2
    let F : BlowUp G E.left.anchor ⥤ BlowUp H E.right.anchor :=
      { obj := fun z ↦ (InducedCategory.objectHomeomorph E.right.anchor).symm
          (InducedCategory.objectHomeomorph E.left.anchor z)
        map := fun {z w} γ ↦ InducedCategory.homMk (F := E.right.anchor)
          (X := (InducedCategory.objectHomeomorph E.right.anchor).symm
            (InducedCategory.objectHomeomorph E.left.anchor z))
          (Y := (InducedCategory.objectHomeomorph E.right.anchor).symm
            (InducedCategory.objectHomeomorph E.left.anchor w))
          (Quiver.homOfEq (fwdMap γ.hom)
            ((congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_apply E.left.anchor z)).symm.trans
              (congrArg E.right.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                  (InducedCategory.objectHomeomorph E.left.anchor z)).symm))
            ((congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_apply E.left.anchor w)).symm.trans
              (congrArg E.right.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                  (InducedCategory.objectHomeomorph E.left.anchor w)).symm)))
        map_id := fun z ↦ InducedCategory.hom_ext (by
          have hid : fwdMap (𝟙 (E.left.anchor z)) = 𝟙 (E.right.anchor z) :=
            hfwd_unique (𝟙 _) (𝟙 _) ((E.right.act_one z).trans (E.left.one_act z).symm)
          simp only [InducedCategory.homMk_hom, InducedCategory.id_hom]
          rw [hid]
          have hX : E.right.anchor z = E.right.anchor
              ((InducedCategory.objectHomeomorph E.right.anchor).symm
                (InducedCategory.objectHomeomorph E.left.anchor z)) :=
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_apply E.left.anchor z)).symm.trans
              (congrArg E.right.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                  (InducedCategory.objectHomeomorph E.left.anchor z)).symm)
          convert homOfEq_id_eq_id hX)
        map_comp := fun {z₁ z₂ z₃} γ₁ γ₂ ↦ InducedCategory.hom_ext (by
          simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
          have hcomp : fwdMap (γ₁.hom ≫ γ₂.hom) = fwdMap γ₁.hom ≫ fwdMap γ₂.hom := by
            refine hfwd_unique (γ₁ ≫ γ₂).hom (fwdMap γ₁.hom ≫ fwdMap γ₂.hom) ?_
            let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, γ₁.hom⟩
            let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, γ₂.hom⟩
            let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, fwdMap γ₁.hom⟩
            let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, fwdMap γ₂.hom⟩
            calc E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃,
                    fwdMap γ₁.hom ≫ fwdMap γ₂.hom⟩ rfl
                = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm := by
                    congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
              _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁ (E.right.anchor_smul z₃ h₂ rfl) :=
                    E.right.act_comp z₃ h₁ h₂ rfl rfl
              _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                    ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) := by
                    congr 1; exact hfwd_spec γ₂.hom
              _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                    (E.left_anchor_right_smul z₂ h₁ rfl).symm :=
                    E.smul_comm g₂ z₂ h₁ rfl rfl
              _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm := by
                    congr 1; exact hfwd_spec γ₁.hom
              _ = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) :=
                    (E.left.comp_act g₁ g₂ z₁ rfl rfl).symm
              _ = E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃, (γ₁ ≫ γ₂).hom⟩ z₁ rfl := by
                    congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
          simp only [hcomp]
          convert homOfEq_comp_homOfEq _ _ _ _ _) }
    let Finv : BlowUp H E.right.anchor ⥤ BlowUp G E.left.anchor :=
      { obj := fun z ↦ (InducedCategory.objectHomeomorph E.left.anchor).symm
          (InducedCategory.objectHomeomorph E.right.anchor z)
        map := fun {z w} η ↦ InducedCategory.homMk (F := E.left.anchor)
          (X := (InducedCategory.objectHomeomorph E.left.anchor).symm
            (InducedCategory.objectHomeomorph E.right.anchor z))
          (Y := (InducedCategory.objectHomeomorph E.left.anchor).symm
            (InducedCategory.objectHomeomorph E.right.anchor w))
          (Quiver.homOfEq (bwdMap η.hom)
            ((congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_apply E.right.anchor z)).symm.trans
              (congrArg E.left.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                  (InducedCategory.objectHomeomorph E.right.anchor z)).symm))
            ((congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_apply E.right.anchor w)).symm.trans
              (congrArg E.left.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                  (InducedCategory.objectHomeomorph E.right.anchor w)).symm)))
        map_id := fun z ↦ InducedCategory.hom_ext (by
          have hid : bwdMap (𝟙 (E.right.anchor z)) = 𝟙 (E.left.anchor z) :=
            hbwd_unique (𝟙 _) (𝟙 _) ((E.left.one_act z).trans (E.right.act_one z).symm)
          simp only [InducedCategory.homMk_hom, InducedCategory.id_hom]
          rw [hid]
          have hX : E.left.anchor z = E.left.anchor
              ((InducedCategory.objectHomeomorph E.left.anchor).symm
                (InducedCategory.objectHomeomorph E.right.anchor z)) :=
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_apply E.right.anchor z)).symm.trans
              (congrArg E.left.anchor
                (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                  (InducedCategory.objectHomeomorph E.right.anchor z)).symm)
          convert homOfEq_id_eq_id hX)
        map_comp := fun {z₁ z₂ z₃} η₁ η₂ ↦ InducedCategory.hom_ext (by
          simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
          have hcomp : bwdMap (η₁.hom ≫ η₂.hom) = bwdMap η₁.hom ≫ bwdMap η₂.hom := by
            refine hbwd_unique (η₁ ≫ η₂).hom (bwdMap η₁.hom ≫ bwdMap η₂.hom) ?_
            let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, η₁.hom⟩
            let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, η₂.hom⟩
            let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, bwdMap η₁.hom⟩
            let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, bwdMap η₂.hom⟩
            calc E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃,
                    bwdMap η₁.hom ≫ bwdMap η₂.hom⟩ z₁ rfl
                = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) := by
                    congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
              _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm :=
                    E.left.comp_act g₁ g₂ z₁ rfl rfl
              _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                    (E.left_anchor_right_smul z₂ h₁ rfl).symm := by
                    congr 1; exact hbwd_spec η₁.hom
              _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                    ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) :=
                    (E.smul_comm g₂ z₂ h₁ rfl rfl).symm
              _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁
                    (E.right.anchor_smul z₃ h₂ rfl) := by
                    congr 1; exact hbwd_spec η₂.hom
              _ = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm :=
                    (E.right.act_comp z₃ h₁ h₂ rfl rfl).symm
              _ = E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃, (η₁ ≫ η₂).hom⟩ rfl := by
                    congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
          simp only [hcomp]
          convert homOfEq_comp_homOfEq _ _ _ _ _) }
    have hF_Finv : F ⋙ Finv = 𝟭 (BlowUp G E.left.anchor) :=
      CategoryTheory.Functor.ext (fun _ ↦ by simp [F, Finv]) (fun {z w} γ ↦
        InducedCategory.hom_ext (by
          simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
          have h1 : bwdMap (fwdMap γ.hom) = γ.hom :=
            hbwd_unique (fwdMap γ.hom) γ.hom (hfwd_spec γ.hom).symm
          have hbwd_heq : ∀ (fz fw : Z) (hfz : fz = z) (hfw : fw = w)
              (g : E.right.anchor fz ⟶ E.right.anchor fw),
              g ≍ fwdMap γ.hom →
                bwdMap (z := fz) (w := fw) g ≍ bwdMap (z := z) (w := w) (fwdMap γ.hom) := by
            rintro _ _ rfl rfl g hg
            obtain rfl := eq_of_heq hg
            exact HEq.rfl
          have hrhs_heq : ∀ (z' w' : BlowUp G E.left.anchor) (hz : z' = z) (hw : w' = w),
              (eqToHom hz ≫ γ ≫ eqToHom hw.symm).hom ≍ γ.hom := by
            rintro _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
          have hfz : (F.obj z : Z) = (z : Z) := by simp [F]
          have hfw : (F.obj w : Z) = (w : Z) := by simp [F]
          exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
            ((hbwd_heq (F.obj z) (F.obj w) hfz hfw _ (Quiver.homOfEq_heq _ _ _)).trans
              ((heq_of_eq h1).trans
                (hrhs_heq (Finv.obj (F.obj z)) (Finv.obj (F.obj w))
                  (by simp [F, Finv]) (by simp [F, Finv])).symm)))))
    have hFinv_F : Finv ⋙ F = 𝟭 (BlowUp H E.right.anchor) :=
      CategoryTheory.Functor.ext (fun _ ↦ by simp [F, Finv]) (fun {z w} η ↦
        InducedCategory.hom_ext (by
          simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
          have h1 : fwdMap (bwdMap η.hom) = η.hom :=
            hfwd_unique (bwdMap η.hom) η.hom (hbwd_spec η.hom).symm
          have hfwd_heq : ∀ (fz fw : Z) (hfz : fz = z) (hfw : fw = w)
              (g : E.left.anchor fz ⟶ E.left.anchor fw),
              g ≍ bwdMap η.hom →
                fwdMap (z := fz) (w := fw) g ≍ fwdMap (z := z) (w := w) (bwdMap η.hom) := by
            rintro _ _ rfl rfl g hg
            obtain rfl := eq_of_heq hg
            exact HEq.rfl
          have hrhs_heq : ∀ (z' w' : BlowUp H E.right.anchor) (hz : z' = z) (hw : w' = w),
              (eqToHom hz ≫ η ≫ eqToHom hw.symm).hom ≍ η.hom := by
            rintro _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
          have hfz : (Finv.obj z : Z) = (z : Z) := by simp [Finv]
          have hfw : (Finv.obj w : Z) = (w : Z) := by simp [Finv]
          exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
            ((hfwd_heq (Finv.obj z) (Finv.obj w) hfz hfw _ (Quiver.homOfEq_heq _ _ _)).trans
              ((heq_of_eq h1).trans
                (hrhs_heq (F.obj (Finv.obj z)) (F.obj (Finv.obj w))
                  (by simp [F, Finv]) (by simp [F, Finv])).symm)))))
    have hF_obj_cont : Continuous F.obj := (InducedCategory.objectHomeomorph E.right.anchor).symm
      |>.continuous.comp (InducedCategory.objectHomeomorph E.left.anchor).continuous
    have hFinv_obj_cont : Continuous Finv.obj :=
      (InducedCategory.objectHomeomorph E.left.anchor).symm.continuous.comp
        (InducedCategory.objectHomeomorph E.right.anchor).continuous
    have hF_cont : F.IsTopologicallyContinuous := by
      rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
        InducedCategory.continuous_total_iff]
      refine ⟨hF_obj_cont.comp InducedCategory.continuous_source,
        hF_obj_cont.comp InducedCategory.continuous_target, ?_⟩
      let toOrb : Quiver.Total (BlowUp G E.left.anchor) →
          { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun a ↦
        let γa : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩
        ⟨(a.right, E.left.smul γa a.left rfl),
          (E.left_anchor_eq_iff a.right _).mp (E.left.anchor_smul γa a.left rfl).symm⟩
      have htoOrb : Continuous toOrb :=
        continuous_induced_rng.mpr (Continuous.prodMk InducedCategory.continuous_target
          (E.left.continuous_act.comp
            (((InducedCategory.continuous_mapTotal_inducedFunctor E.left.anchor).prodMk
              InducedCategory.continuous_source).subtype_mk _)))
      refine ((E.right.continuous_trans E.right_free E.right_proper).comp htoOrb).congr fun a ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show toOrb a = fwdPair a.hom.hom from Subtype.ext (Prod.ext rfl rfl)]
      apply Quiver.Total.ext
      · simp only [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj, inducedFunctor_obj]
        exact (hfwd_l a.hom.hom).trans
          ((congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_apply E.left.anchor a.left)).symm.trans
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                (InducedCategory.objectHomeomorph E.left.anchor a.left)).symm))
      · simp only [Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, inducedFunctor_obj]
        exact (E.right.trans_right (fwdPair a.hom.hom)).symm.trans
          ((congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_apply E.left.anchor a.right)).symm.trans
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                (InducedCategory.objectHomeomorph E.left.anchor a.right)).symm))
      · simp only [Prefunctor.mapTotal, F, fwdMap]
        exact ((Quiver.homOfEq_heq _ _ _).trans (Quiver.homOfEq_heq _ _ _)).symm
    have hFinv_cont : Finv.IsTopologicallyContinuous := by
      rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
        InducedCategory.continuous_total_iff]
      refine ⟨hFinv_obj_cont.comp InducedCategory.continuous_source,
        hFinv_obj_cont.comp InducedCategory.continuous_target, ?_⟩
      let toOrb : Quiver.Total (BlowUp H E.right.anchor) →
          { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun b ↦
        let ηb : Quiver.Total H := ⟨E.right.anchor b.left, E.right.anchor b.right, b.hom.hom⟩
        ⟨(E.right.smul b.right ηb rfl, b.left),
          (E.right_anchor_eq_iff _ b.left).mp (E.right.anchor_smul b.right ηb rfl)⟩
      have htoOrb : Continuous toOrb :=
        continuous_induced_rng.mpr (Continuous.prodMk
          (E.right.continuous_act.comp
            ((InducedCategory.continuous_target.prodMk
              (InducedCategory.continuous_mapTotal_inducedFunctor E.right.anchor)).subtype_mk _))
          InducedCategory.continuous_source)
      refine ((E.left.continuous_trans E.left_free E.left_proper).comp htoOrb).congr fun b ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show toOrb b = bwdPair b.hom.hom from Subtype.ext (Prod.ext rfl rfl)]
      apply Quiver.Total.ext
      · simp only [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj, inducedFunctor_obj]
        exact (E.left.trans_left (bwdPair b.hom.hom)).trans
          ((congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_apply E.right.anchor b.left)).symm.trans
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                (InducedCategory.objectHomeomorph E.right.anchor b.left)).symm))
      · simp only [Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, inducedFunctor_obj]
        exact (hbwd_r b.hom.hom).trans
          ((congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_apply E.right.anchor b.right)).symm.trans
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                (InducedCategory.objectHomeomorph E.right.anchor b.right)).symm))
      · simp only [Prefunctor.mapTotal, Finv, bwdMap]
        exact ((Quiver.homOfEq_heq _ _ _).trans (Quiver.homOfEq_heq _ _ _)).symm
    exact ⟨Z, Z, tZ, tZ, E.locallyCompactSpace, E.t2Space, E.locallyCompactSpace, E.t2Space,
      E.left.anchor, E.right.anchor, E.left.continuous_anchor, E.isOpenMap_left_anchor,
      E.surjective_left_anchor, E.right.continuous_anchor, E.isOpenMap_right_anchor,
      E.surjective_right_anchor, ⟨⟨F, Finv, hF_Finv, hFinv_F, hF_cont, hFinv_cont⟩⟩⟩
  · rintro ⟨X, Y, tX, tY, lcX, t2X, lcY, t2Y, f, g, hf_cont, hf_open, hf_surj,
      hg_cont, hg_open, hg_surj, ⟨φ⟩⟩
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    have := InducedCategory.isTopologicalGroupoid_of_continuous hg_cont
    have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
    have := BlowUp.isOpenGroupoid (G := H) hg_cont hg_open
    let E₁ := ((BlowUp.equivalence hf_cont hf_open hf_surj).symm).pullbackRight φ
    exact ⟨GroupoidEquivalence.BalancedQuotient E₁ (BlowUp.equivalence hg_cont hg_open hg_surj),
      inferInstance, ⟨E₁.trans (BlowUp.equivalence hg_cont hg_open hg_surj)⟩⟩

end Papers.arxiv_2203_15620
