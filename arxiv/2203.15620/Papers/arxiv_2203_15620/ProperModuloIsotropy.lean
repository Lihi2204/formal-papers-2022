module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.OrbitSpace
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Continuity of Isotropy and Properness Modulo Isotropy

This module formalizes the second part of Section 4 (`\label{sec:orbits-isotropy}`,
`main.tex:1101–1315`) of van Wyk and Williams (*Properties preserved by groupoid equivalence*,
`arXiv:2203.15620v1`):

1. **Conjugation action of the orbit relation and properness modulo isotropy
   (`main.tex:1197–1205`, `\cite{wykwil:iumj22}*{\S9}`)**:
   `OrbitRelActionPair`, `totalConjAutIso`, `totalConjAutIso_eq_of_abelian`,
   `orbitRelActSubgroup`, `orbitRelAct`, and `IsProperModuloIsotropy`.
2. **Blow-up subgroup projection, Fell convergence, and continuity of isotropy
   (`\label{lem-conv}`, `\eqref{eq:3}`, `\label{lem-rho-phi-prop}`, `\label{lem-cts-iso}`,
   `\label{prop-cts-iso}`, `\label{cor-cts-iso}`)**:
   `blowUpSubgroupProj`, `blowUp_subgroup_arrowSet_eq`, `tendsto_closedSubgroupSpace_blowUp_iff`,
   `isOpenMap_rho_and_proj`, `isContinuousIsotropyAt_blowUp_iff`,
   `isContinuousIsotropyAt_iff_of_equivalence`, and `continuous_isotropy_iff_of_equivalence`.
3. **Permanence of properness modulo isotropy under groupoid equivalence
   (`\eqref{eq:7a}`, `\label{prop-key}`, `\label{thm-proper-mod-iso}`)**:
   `blowUp_conj_eq`, `continuous_orbitRelAct_iff_blowUp`,
   `TopGroupoidIso.isProperModuloIsotropy_iff`, and `properModuloIsotropy_iff_of_equivalence`.

## Source correspondence

- `\label{lem-cts-iso}`: `Papers.«arxiv-2203.15620».isContinuousIsotropyAt_blowUp_iff`.
- `\label{prop-cts-iso}`: `Papers.«arxiv-2203.15620».isContinuousIsotropyAt_iff_of_equivalence`.
- `\label{cor-cts-iso}`: `Papers.«arxiv-2203.15620».continuous_isotropy_iff_of_equivalence`.
- `\label{lem-conv}`, `\eqref{eq:3}`: `Papers.«arxiv-2203.15620».blowUp_subgroup_arrowSet_eq`,
  `Papers.«arxiv-2203.15620».tendsto_closedSubgroupSpace_blowUp_iff`.
- `\label{lem-rho-phi-prop}`: `Papers.«arxiv-2203.15620».isOpenMap_rho_and_proj`.
- `\label{prop-key}`, `\eqref{eq:7a}`: `Papers.«arxiv-2203.15620».blowUp_conj_eq`,
  `Papers.«arxiv-2203.15620».continuous_orbitRelAct_iff_blowUp`.
- `\label{thm-proper-mod-iso}`: `Papers.«arxiv-2203.15620».IsProperModuloIsotropy`,
  `Papers.«arxiv-2203.15620».properModuloIsotropy_iff_of_equivalence`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

section UltrafilterHelpers

private lemma inf_principal_compl_neBot {α : Type*} {ℱ : Filter α} {S : Set α}
    (h : Sᶜ ∉ ℱ) : (ℱ ⊓ Filter.principal S).NeBot :=
  Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h (Filter.mem_of_superset hA fun i hiA hiS ↦
      Set.eq_empty_iff_forall_notMem.mp hemp i ⟨hiA, hiS⟩)

private lemma exists_ultrafilter_nhds_comap_of_isOpenMap {X G α : Type*} [TopologicalSpace X]
    [TopologicalSpace G] {f : X → G} (hf_open : IsOpenMap f) {x : X} {𝒰 : Ultrafilter α}
    {p : α → G} (hp : Tendsto p (𝒰 : Filter α) (𝓝 (f x))) :
    ∃ 𝒱 : Ultrafilter X, Tendsto id (𝒱 : Filter X) (𝓝 x) ∧ Filter.map f 𝒱 = Filter.map p 𝒰 := by
  have : (𝓝 x ⊓ Filter.comap f (Filter.map p 𝒰)).NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A, hA, B, hB, hempty⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨U, hU, hUB⟩ := Filter.mem_comap.mp hB
    have : (Filter.map p 𝒰).NeBot := Filter.map_neBot
    obtain ⟨_, ⟨y, hyA, rfl⟩, hyU⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (hp (hf_open.image_mem_nhds hA)) hU)
    exact Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hyA, hUB hyU⟩
  obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝 x ⊓ Filter.comap f (Filter.map p 𝒰))
  exact ⟨𝒱, h𝒱.trans inf_le_left,
    Ultrafilter.unique (𝒰.map p) (Filter.map_le_iff_le_comap.mpr (h𝒱.trans inf_le_right))⟩

private lemma exists_ultrafilter_fiber_prod {X α G : Type*} {f : X → G} {p : α → G}
    (𝒱 : Ultrafilter X) (𝒰 : Ultrafilter α) (heq : Filter.map f 𝒱 = Filter.map p 𝒰) :
    ∃ 𝒲 : Ultrafilter { q : X × α // f q.1 = p q.2 },
      Filter.map (fun q : { q : X × α // f q.1 = p q.2 } ↦ q.1.1) 𝒲 = 𝒱 ∧
      Filter.map (fun q : { q : X × α // f q.1 = p q.2 } ↦ q.1.2) 𝒲 = 𝒰 := by
  let FP := { q : X × α // f q.1 = p q.2 }
  have : (Filter.comap (fun q : FP ↦ q.1.1) 𝒱 ⊓ Filter.comap (fun q : FP ↦ q.1.2) 𝒰).NeBot := by
    rw [Filter.neBot_iff]; intro hemp
    obtain ⟨A, hA, B, hB, hempty⟩ := Filter.inf_eq_bot_iff.mp hemp
    obtain ⟨S₁, hS₁V, hS₁A⟩ := Filter.mem_comap.mp hA
    obtain ⟨S₂, hS₂U, hS₂B⟩ := Filter.mem_comap.mp hB
    have h1 : f '' S₁ ∈ Filter.map f 𝒱 := Filter.image_mem_map hS₁V; rw [heq] at h1
    have : (Filter.map p 𝒰).NeBot := Filter.map_neBot
    obtain ⟨_, ⟨x, hxS₁, rfl⟩, ⟨a, haS₂, hpa⟩⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem h1 (Filter.image_mem_map hS₂U))
    exact Set.eq_empty_iff_forall_notMem.mp hempty ⟨(x, a), hpa.symm⟩ ⟨hS₁A hxS₁, hS₂B haS₂⟩
  obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le
    (Filter.comap (fun q : FP ↦ q.1.1) 𝒱 ⊓ Filter.comap (fun q : FP ↦ q.1.2) 𝒰)
  exact ⟨𝒲, Ultrafilter.unique 𝒱 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_left)),
    Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_right))⟩

end UltrafilterHelpers

/-! ### 1. Conjugation Action of the Orbit Relation (`main.tex:1197–1205`) -/

/-- Composable pairs `(r, H)` for the conjugation action of `OrbitRel G` on
`ClosedSubgroupSpace G`, where `r = (v, u) ∈ OrbitRel G` and `u = H.obj` (`main.tex:1198–1199`). -/
abbrev OrbitRelActionPair (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Type _ :=
  { q : OrbitRel G × ClosedSubgroupSpace G // q.1.1.2 = q.2.obj }

section OrbitRelAction

variable {G : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

/-- Conjugation isomorphism `Aut u ≃* Aut v` along an arrow `a : Quiver.Total G` with `a.left = v`
and `a.right = u` (`h ↦ a.hom ≫ h.hom ≫ inv a.hom`). -/
noncomputable def totalConjAutIso (a : Quiver.Total G) {v u : G} (hl : a.left = v)
    (hr : a.right = u) : Aut u ≃* Aut v :=
  let f : v ⟶ u := eqToHom hl.symm ≫ a.hom ≫ eqToHom hr
  { toFun := fun h ↦ Aut.of (asIso (f ≫ h.asIso.hom ≫ inv f))
    invFun := fun k ↦ Aut.of (asIso (inv f ≫ k.asIso.hom ≫ f))
    left_inv := fun _ ↦ Aut.ext (Iso.ext (by simp))
    right_inv := fun _ ↦ Aut.ext (Iso.ext (by simp))
    map_mul' := fun _ _ ↦ Aut.ext (Iso.ext (by simp)) }

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] in
@[simp]
theorem totalConjAutIso_hom (a : Quiver.Total G) {v u : G} (hl : a.left = v)
    (hr : a.right = u) (h : Aut u) :
    (totalConjAutIso a hl hr h).asIso.hom =
      (eqToHom hl.symm ≫ a.hom ≫ eqToHom hr) ≫ h.asIso.hom ≫
        inv (eqToHom hl.symm ≫ a.hom ≫ eqToHom hr) := by
  simp [totalConjAutIso]

omit [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] in
theorem totalConjAutIso_eq_of_abelian (hab : HasAbelianIsotropy G) (a b : Quiver.Total G)
    {v u : G} (hal : a.left = v) (har : a.right = u) (hbl : b.left = v) (hbr : b.right = u) :
    totalConjAutIso a hal har = totalConjAutIso b hbl hbr := by
  ext h
  let f : v ⟶ u := eqToHom hal.symm ≫ a.hom ≫ eqToHom har
  let g : v ⟶ u := eqToHom hbl.symm ≫ b.hom ≫ eqToHom hbr
  have hcomm_hom : (inv g ≫ f) ≫ h.asIso.hom = h.asIso.hom ≫ (inv g ≫ f) :=
    (congrArg (fun x : Aut u ↦ x.asIso.hom) ((hab u).comm (Aut.of (asIso (inv g ≫ f))) h)).symm
  change f ≫ h.asIso.hom ≫ inv f = g ≫ h.asIso.hom ≫ inv g
  calc f ≫ h.asIso.hom ≫ inv f
      = (g ≫ (inv g ≫ f)) ≫ h.asIso.hom ≫ inv f := by simp
    _ = g ≫ ((inv g ≫ f) ≫ h.asIso.hom) ≫ inv f := by simp only [Category.assoc]
    _ = g ≫ (h.asIso.hom ≫ (inv g ≫ f)) ≫ inv f := by rw [hcomm_hom]
    _ = g ≫ h.asIso.hom ≫ ((inv g ≫ f) ≫ inv f) := by simp only [Category.assoc]
    _ = g ≫ h.asIso.hom ≫ inv g := by simp

theorem isClosed_subgroupArrowSet_map_totalConjAutIso [TauCeti.IsTopologicalGroupoid G]
    [T2Space G] (a : Quiver.Total G) {v u : G} (hl : a.left = v) (hr : a.right = u)
    (H : Subgroup (Aut u)) (hH : IsClosed (subgroupArrowSet u H)) :
    IsClosed (subgroupArrowSet v (Subgroup.map (totalConjAutIso a hl hr).toMonoidHom H)) := by
  obtain ⟨v₀, u₀, f₀⟩ := a; dsimp only at hl hr; subst v₀; subst u₀
  let Fv := { c : Quiver.Total G // c.left = v ∧ c.right = v }
  let a : Quiver.Total G := ⟨v, u, f₀⟩; let ainv : Quiver.Total G := ⟨u, v, inv f₀⟩
  let compPair : { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } →
      Quiver.Total G := fun p ↦ p.1.1.comp p.1.2 p.2
  have hcomp_cont : Continuous compPair := TauCeti.IsTopologicalGroupoid.continuous_comp
  let conjBack : Fv → Quiver.Total G := fun c ↦
    compPair ⟨(compPair ⟨(ainv, c.1), c.2.1.symm⟩, a),
      (Quiver.Total.comp_right ainv c.1 c.2.1.symm).trans c.2.2⟩
  have hconjBack_cont : Continuous conjBack :=
    hcomp_cont.comp (Continuous.subtype_mk
      ((hcomp_cont.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val)
        fun c : Fv ↦ c.2.1.symm)).prodMk continuous_const)
      fun c : Fv ↦ (Quiver.Total.comp_right ainv c.1 c.2.1.symm).trans c.2.2)
  have himg : subgroupArrowSet v (Subgroup.map (totalConjAutIso a rfl rfl).toMonoidHom H) =
      Subtype.val '' (conjBack ⁻¹' subgroupArrowSet u H) := by
    ext d; constructor
    · rintro ⟨k, ⟨h, hhH, rfl⟩, rfl⟩
      let c₀ : Fv := ⟨⟨v, v, f₀ ≫ h.asIso.hom ≫ inv f₀⟩, rfl, rfl⟩
      have h1 := Quiver.Total.comp_def ainv c₀.1 rfl
      refine ⟨c₀, ⟨h, hhH, ?_⟩, by simp [totalConjAutIso, a, c₀]⟩
      change (ainv.comp c₀.1 rfl).comp a _ = ⟨u, u, h.asIso.hom⟩
      simp only [h1, ainv, a, c₀, eqToHom_refl, Category.id_comp]; simp [Category.assoc]
    · rintro ⟨⟨⟨w₁, w₂, g⟩, hw₁, hw₂⟩, ⟨h, hhH, hconj⟩, rfl⟩
      dsimp only at hw₁ hw₂; subst w₁; subst w₂
      have h1 := Quiver.Total.comp_def ainv ⟨v, v, g⟩ rfl
      change (ainv.comp ⟨v, v, g⟩ rfl).comp a _ = ⟨u, u, h.asIso.hom⟩ at hconj
      simp only [h1] at hconj
      have h2 := Quiver.Total.comp_def { left := u, right := v, hom := inv f₀ ≫ g } a rfl
      simp only [h2, ainv, a, eqToHom_refl, Category.id_comp, Category.assoc,
        Quiver.Total.mk.injEq, heq_eq_eq, true_and] at hconj
      have hg : g = f₀ ≫ h.asIso.hom ≫ inv f₀ := by
        calc g = (f₀ ≫ inv f₀) ≫ g ≫ (f₀ ≫ inv f₀) := by simp
          _ = f₀ ≫ (inv f₀ ≫ g ≫ f₀) ≫ inv f₀ := by simp only [Category.assoc]
          _ = f₀ ≫ h.asIso.hom ≫ inv f₀ := by rw [hconj]
      exact ⟨totalConjAutIso a rfl rfl h, ⟨h, hhH, rfl⟩, by simp [totalConjAutIso, a, hg]⟩
  rw [himg]
  have hcl_emb : IsClosedEmbedding (Subtype.val : Fv → Quiver.Total G) :=
    ((isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_source continuous_const).inter
      (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_target
        continuous_const)).isClosedEmbedding_subtypeVal
  exact hcl_emb.isClosedMap _ (hH.preimage hconjBack_cont)

/-- Canonical conjugate subgroup `γ H γ⁻¹ ≤ Aut v` for `q : OrbitRelActionPair G` under abelian
isotropy, defined without arbitrary arrow choice (`main.tex:1197–1199`). -/
noncomputable def orbitRelActSubgroup (hab : HasAbelianIsotropy G)
    (q : OrbitRelActionPair G) : Subgroup (Aut q.1.1.1.1) where
  carrier := { k : Aut q.1.1.1.1 | ∃ (a : Quiver.Total G) (hal : a.left = q.1.1.1.1)
    (har : a.right = q.1.2.obj),
    k ∈ Subgroup.map (totalConjAutIso a hal har).toMonoidHom q.1.2.subgroup }
  one_mem' := by
    obtain ⟨a, ha⟩ := q.1.1.2
    exact ⟨a, (Prod.mk.inj ha).1, (Prod.mk.inj ha).2.trans q.2,
      (Subgroup.map _ q.1.2.subgroup).one_mem⟩
  mul_mem' := by
    rintro k₁ k₂ ⟨a₁, hal₁, har₁, hk₁⟩ ⟨a₂, hal₂, har₂, hk₂⟩
    rw [totalConjAutIso_eq_of_abelian hab a₂ a₁ hal₂ har₂ hal₁ har₁] at hk₂
    exact ⟨a₁, hal₁, har₁, (Subgroup.map _ q.1.2.subgroup).mul_mem hk₁ hk₂⟩
  inv_mem' := by
    rintro k ⟨a, hal, har, hk⟩
    exact ⟨a, hal, har, (Subgroup.map _ q.1.2.subgroup).inv_mem hk⟩

theorem orbitRelActSubgroup_eq_of_arrow (hab : HasAbelianIsotropy G)
    (q : OrbitRelActionPair G) (b : Quiver.Total G)
    (hbl : b.left = q.1.1.1.1) (hbr : b.right = q.1.2.obj) :
    orbitRelActSubgroup hab q =
      Subgroup.map (totalConjAutIso b hbl hbr).toMonoidHom q.1.2.subgroup := by
  ext k; constructor
  · rintro ⟨a, hal, har, hk⟩
    rwa [totalConjAutIso_eq_of_abelian hab a b hal har hbl hbr] at hk
  · intro hk; exact ⟨b, hbl, hbr, hk⟩

/-- Well-defined conjugation action of `OrbitRel G` on `ClosedSubgroupSpace G` when `G` has
abelian isotropy (`π(γ) · H = γ H γ⁻¹`, `main.tex:1197–1199`). -/
noncomputable def orbitRelAct [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (hab : HasAbelianIsotropy G) (q : OrbitRelActionPair G) : ClosedSubgroupSpace G where
  obj := q.1.1.1.1
  subgroup := orbitRelActSubgroup hab q
  isClosed' := by
    obtain ⟨a, ha⟩ := q.1.1.2
    have hal : a.left = q.1.1.1.1 := (Prod.mk.inj ha).1
    have har : a.right = q.1.2.obj := (Prod.mk.inj ha).2.trans q.2
    rw [orbitRelActSubgroup_eq_of_arrow hab q a hal har]
    exact isClosed_subgroupArrowSet_map_totalConjAutIso a hal har q.1.2.subgroup q.1.2.isClosed'

@[simp]
theorem orbitRelAct_obj [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (hab : HasAbelianIsotropy G) (q : OrbitRelActionPair G) :
    (orbitRelAct hab q).obj = q.1.1.1.1 := rfl

theorem orbitRelAct_eq_of_arrow [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (hab : HasAbelianIsotropy G) (q : OrbitRelActionPair G) (b : Quiver.Total G)
    (hbl : b.left = q.1.1.1.1) (hbr : b.right = q.1.2.obj) :
    (orbitRelAct hab q).subgroup =
      Subgroup.map (totalConjAutIso b hbl hbr).toMonoidHom q.1.2.subgroup :=
  orbitRelActSubgroup_eq_of_arrow hab q b hbl hbr

end OrbitRelAction

/-- A topological groupoid `G` is *proper modulo its isotropy* (`main.tex:1200–1202`,
`\cite{wykwil:iumj22}*{\S9}`) if `G` has abelian isotropy, `OrbitSpace G` is Hausdorff, and
`OrbitRel G` acts continuously on `ClosedSubgroupSpace G`. -/
def IsProperModuloIsotropy (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [TauCeti.IsTopologicalGroupoid G] [T2Space G] : Prop :=
  HasAbelianIsotropy G ∧ T2Space (OrbitSpace G) ∧
    ∀ hab : HasAbelianIsotropy G, Continuous (orbitRelAct hab)

/-! ### 2. Blow-Up Subgroup Projection, Continuity of Isotropy, and Permanence -/

section ProperModIsotropy

variable {G : Type*} [Category G] [IsGroupoid G]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]

section BlowUpProper

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → G}

omit [T2Space X] in
/-- Projection `ρ : ClosedSubgroupSpace (BlowUp G f) → ClosedSubgroupSpace G` (`\eqref{eq:3}`,
`main.tex:1234–1239`) sending `H'` at `x` to `H` at `f(x)` with `H' = { (x, γ, x) : γ ∈ H }`. -/
def blowUpSubgroupProj [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (S' : ClosedSubgroupSpace (BlowUp G f)) : ClosedSubgroupSpace G where
  obj := f S'.obj
  subgroup := Subgroup.map (blowUpAutIso f S'.obj).toMonoidHom S'.subgroup
  isClosed' := by
    let Fx := { b : Quiver.Total G // b.left = f S'.obj ∧ b.right = f S'.obj }
    let lift : Fx → Quiver.Total (BlowUp G f) := fun b ↦
      ⟨S'.obj, S'.obj, InducedCategory.homMk (Quiver.homOfEq b.1.hom b.2.1 b.2.2)⟩
    have hlift_cont : Continuous lift := by
      rw [InducedCategory.continuous_total_iff (f := f)]
      exact ⟨continuous_const, continuous_const,
        continuous_subtype_val.congr fun b ↦ (Quiver.Total.mk_homOfEq b.1 b.2.1 b.2.2).symm⟩
    have himg : subgroupArrowSet (f S'.obj)
        (Subgroup.map (blowUpAutIso f S'.obj).toMonoidHom S'.subgroup) =
        Subtype.val '' (lift ⁻¹' subgroupArrowSet S'.obj S'.subgroup) := by
      ext d; constructor
      · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
        refine ⟨⟨⟨f S'.obj, f S'.obj, φ.asIso.hom.hom⟩, rfl, rfl⟩, ⟨φ, hφ, ?_⟩, rfl⟩
        apply Quiver.Total.ext rfl rfl; simp [lift]
      · rintro ⟨⟨⟨u₁, u₂, g⟩, hu₁, hu₂⟩, ⟨φ, hφ, hlift_eq⟩, rfl⟩
        dsimp only at hu₁ hu₂; subst u₁; subst u₂
        have hhom : InducedCategory.homMk (Quiver.homOfEq g rfl rfl) = φ.asIso.hom :=
          eq_of_heq (Quiver.Total.mk.inj hlift_eq).2.2
        have hφ_eq : φ = Aut.of
            { hom := InducedCategory.homMk (F := f) g
              inv := InducedCategory.homMk (F := f) (inv g)
              hom_inv_id := InducedCategory.hom_ext (IsIso.hom_inv_id g)
              inv_hom_id := InducedCategory.hom_ext (IsIso.inv_hom_id g) } :=
          Aut.ext (Iso.ext hhom.symm)
        refine ⟨blowUpAutIso f S'.obj φ, ⟨φ, hφ, rfl⟩, ?_⟩
        rw [hφ_eq]; simp [blowUpAutIso_hom]
    rw [himg]
    have hcl_emb : IsClosedEmbedding (Subtype.val : Fx → Quiver.Total G) :=
      ((isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_source continuous_const).inter
        (isClosed_eq TauCeti.IsTopologicalGroupoid.continuous_target
          continuous_const)).isClosedEmbedding_subtypeVal
    exact hcl_emb.isClosedMap _ (S'.isClosed'.preimage hlift_cont)

omit [T2Space X] in
@[simp]
theorem blowUpSubgroupProj_obj [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (S' : ClosedSubgroupSpace (BlowUp G f)) :
    (blowUpSubgroupProj S').obj = f S'.obj := rfl

omit [T2Space X] in
theorem blowUpSubgroupProj_subgroup [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (S' : ClosedSubgroupSpace (BlowUp G f)) :
    (blowUpSubgroupProj S').subgroup =
      Subgroup.map (blowUpAutIso f S'.obj).toMonoidHom S'.subgroup := rfl

omit [TopologicalSpace G] in
/-- Lift of a closed subgroup `H ≤ Aut (f x)` at `f x` to `ClosedSubgroupSpace (BlowUp G f)` at
`x`. -/
def blowUpSubgroupLiftAt (x : BlowUp G f) (H : Subgroup (Aut (f x)))
    (hH : IsClosed (subgroupArrowSet (f x) H)) : ClosedSubgroupSpace (BlowUp G f) where
  obj := x
  subgroup := Subgroup.comap (blowUpAutIso f x).toMonoidHom H
  isClosed' := by
    have heq : subgroupArrowSet x (Subgroup.comap (blowUpAutIso f x).toMonoidHom H) =
        { a : Quiver.Total (BlowUp G f) | a.left = x ∧ a.right = x } ∩
          ((inducedFunctor f).toPrefunctor.mapTotal ⁻¹' subgroupArrowSet (f x) H) := by
      ext ⟨x₁, x₂, φ⟩
      simp only [mem_subgroupArrowSet, Subgroup.mem_comap, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_preimage]
      refine ⟨fun ⟨ψ, hψH, h⟩ ↦ ?_, fun ⟨⟨hl, hr⟩, ⟨h, hhH, hmap⟩⟩ ↦ ?_⟩
      · obtain ⟨hx₁, hx₂, hφ⟩ := Quiver.Total.mk.inj h; subst x₁; subst x₂
        obtain rfl := eq_of_heq hφ; exact ⟨⟨rfl, rfl⟩, ⟨blowUpAutIso f x ψ, hψH, rfl⟩⟩
      · subst x₁; subst x₂
        let ψ₀ : Aut x := (blowUpAutIso f x).symm h
        have hφ_hom : φ = ψ₀.asIso.hom :=
          InducedCategory.hom_ext (eq_of_heq (Quiver.Total.mk.inj hmap).2.2)
        have hψ₀ : blowUpAutIso f x ψ₀ = h := (blowUpAutIso f x).apply_symm_apply h
        exact ⟨ψ₀, hψ₀.symm ▸ hhH, Quiver.Total.ext rfl rfl (heq_of_eq hφ_hom)⟩
    rw [heq]
    exact ((isClosed_eq InducedCategory.continuous_source continuous_const).inter
      (isClosed_eq InducedCategory.continuous_target continuous_const)).inter
      (hH.preimage (InducedCategory.continuous_mapTotal_inducedFunctor f))

@[simp]
theorem blowUpSubgroupProj_liftAt [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (x : BlowUp G f) (H : Subgroup (Aut (f x)))
    (hH : IsClosed (subgroupArrowSet (f x) H)) :
    blowUpSubgroupProj (blowUpSubgroupLiftAt x H hH) = ⟨f x, H, hH⟩ := by
  apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
  change subgroupArrowSet (f x)
    (Subgroup.map (blowUpAutIso f x).toMonoidHom
      (Subgroup.comap (blowUpAutIso f x).toMonoidHom H)) = subgroupArrowSet (f x) H
  rw [Subgroup.map_comap_eq_self_of_surjective (blowUpAutIso f x).surjective]

/-- Lift of `S : ClosedSubgroupSpace G` along `f x = S.obj` in `BlowUp G f`. -/
def blowUpSubgroupLift (x : BlowUp G f) (S : ClosedSubgroupSpace G) (hx : f x = S.obj) :
    ClosedSubgroupSpace (BlowUp G f) := by
  rcases S with ⟨u, H, hH⟩; dsimp only at hx; subst hx; exact blowUpSubgroupLiftAt x H hH

@[simp]
theorem blowUpSubgroupLift_obj (x : BlowUp G f) (S : ClosedSubgroupSpace G) (hx : f x = S.obj) :
    (blowUpSubgroupLift x S hx).obj = x := by
  rcases S with ⟨u, H, hH⟩; dsimp only at hx; subst hx; rfl

@[simp]
theorem blowUpSubgroupProj_lift [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (x : BlowUp G f) (S : ClosedSubgroupSpace G) (hx : f x = S.obj) :
    blowUpSubgroupProj (blowUpSubgroupLift x S hx) = S := by
  rcases S with ⟨u, H, hH⟩; dsimp only at hx; subst hx
  exact blowUpSubgroupProj_liftAt x H hH

omit [T2Space X] in
/-- **Equation (`\eqref{eq:3}`, `main.tex:1236–1239`)**: for `H' ∈ Σ_0(G[X])` with base `x`,
`H' = { (x, γ, x) : γ ∈ ρ(H') }`. -/
theorem blowUp_subgroup_arrowSet_eq [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (S' : ClosedSubgroupSpace (BlowUp G f)) :
    (S'.toChabautyCloseds : Set (Quiver.Total (BlowUp G f))) =
      { a : Quiver.Total (BlowUp G f) | a.left = S'.obj ∧ a.right = S'.obj ∧
        (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total G) ∈
          ((blowUpSubgroupProj S').toChabautyCloseds : Set (Quiver.Total G)) } := by
  ext ⟨x₁, x₂, ψ⟩
  simp only [ClosedSubgroupSpace.coe_toChabautyCloseds, blowUpSubgroupProj, mem_subgroupArrowSet,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨φ, hφ, h⟩ ↦ ?_, fun ⟨hl, hr, ⟨_, ⟨φ, hφ, rfl⟩, hmap⟩⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl, hψ⟩ := Quiver.Total.mk.inj h; obtain rfl := eq_of_heq hψ
    exact ⟨rfl, rfl, ⟨blowUpAutIso f S'.obj φ, ⟨φ, hφ, rfl⟩, rfl⟩⟩
  · subst x₁; subst x₂
    have hψ : ψ = φ.asIso.hom :=
      InducedCategory.hom_ext (eq_of_heq (Quiver.Total.mk.inj hmap).2.2)
    exact ⟨φ, hφ, Quiver.Total.ext rfl rfl (heq_of_eq hψ)⟩

/-- **Lemma (`\label{lem-conv}`, `main.tex:1244–1248`)**: a net/filter `H'_i → H'` in
`ClosedSubgroupSpace (BlowUp G f)` if and only if `ρ(H'_i) → ρ(H')` in `ClosedSubgroupSpace G`
and `p'_0(H'_i) → p'_0(H')` in `BlowUp G f`. -/
theorem tendsto_closedSubgroupSpace_blowUp_iff [IsOpenGroupoid G] [T2Space G]
    [LocallyCompactSpace X] (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    {ι : Type*} {ℱ : Filter ι} (H' : ι → ClosedSubgroupSpace (BlowUp G f))
    (H₀' : ClosedSubgroupSpace (BlowUp G f)) :
    Tendsto H' ℱ (𝓝 H₀') ↔
      Tendsto (fun i ↦ blowUpSubgroupProj (H' i)) ℱ
        (𝓝 (blowUpSubgroupProj H₀')) ∧
      Tendsto (fun i ↦ (H' i).obj) ℱ (𝓝 H₀'.obj) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := G) hf_cont hf_open
  have := IsOpenGroupoid.locallyCompactSpace_total (G := BlowUp G f)
  rw [(ClosedSubgroupSpace.isEmbedding_toProd (BlowUp G f)).tendsto_nhds_iff,
    (ClosedSubgroupSpace.isEmbedding_toProd G).tendsto_nhds_iff]
  simp only [Function.comp_def, ClosedSubgroupSpace.toProd_def, nhds_prod_eq, tendsto_prod_iff']
  rw [tendsto_chabautyCloseds_iff_ultrafilter (fun i ↦ (H' i).toChabautyCloseds)
        H₀'.toChabautyCloseds,
    tendsto_chabautyCloseds_iff_ultrafilter
      (fun i ↦ (blowUpSubgroupProj (H' i)).toChabautyCloseds)
      (blowUpSubgroupProj H₀').toChabautyCloseds]
  constructor
  · rintro ⟨hobj, ⟨ha_GX, hb_GX⟩⟩
    refine ⟨⟨(hf_cont.tendsto H₀'.obj).comp hobj, ⟨fun 𝒰 h𝒰 g b hg_mem hb_lim ↦ ?_,
      fun b hb V hV hbV ↦ ?_⟩⟩, hobj⟩
    · have hobj_𝒰 : Tendsto (fun i ↦ (H' i).obj) (𝒰 : Filter ι) (𝓝 H₀'.obj) := hobj.comp h𝒰
      have hbl : b.left = f H₀'.obj := tendsto_nhds_unique
        ((TauCeti.IsTopologicalGroupoid.continuous_source.tendsto b).comp hb_lim)
        (((hf_cont.tendsto H₀'.obj).comp hobj_𝒰).congr'
          (Filter.mem_of_superset hg_mem fun i ⟨_, _, hh⟩ ↦ (congrArg Quiver.Total.left hh).symm))
      have hbr : b.right = f H₀'.obj := tendsto_nhds_unique
        ((TauCeti.IsTopologicalGroupoid.continuous_target.tendsto b).comp hb_lim)
        (((hf_cont.tendsto H₀'.obj).comp hobj_𝒰).congr'
          (Filter.mem_of_superset hg_mem fun i ⟨_, _, hh⟩ ↦ (congrArg Quiver.Total.right hh).symm))
      classical
      let g' : ι → Quiver.Total (BlowUp G f) := fun i ↦
        if h : g i ∈ (blowUpSubgroupProj (H' i)).toChabautyCloseds then
          let hi_eq := (Classical.choose_spec h).2
          ⟨(H' i).obj, (H' i).obj, InducedCategory.homMk (Quiver.homOfEq (g i).hom
            (congrArg Quiver.Total.left hi_eq) (congrArg Quiver.Total.right hi_eq))⟩
        else ⟨(H' i).obj, (H' i).obj, 𝟙 (H' i).obj⟩
      have hg'_mem :
          ∀ᶠ i in 𝒰, g' i ∈ ((H' i).toChabautyCloseds : Set (Quiver.Total (BlowUp G f))) :=
        Filter.mem_of_superset hg_mem fun i hi ↦ by
          have hi' : g i ∈ (blowUpSubgroupProj (H' i)).toChabautyCloseds := hi
          change g' i ∈ ((H' i).toChabautyCloseds : Set (Quiver.Total (BlowUp G f)))
          dsimp only [g']
          rw [dite_eq_left hi', blowUp_subgroup_arrowSet_eq]
          let hi_eq := (Classical.choose_spec hi').2
          have heq : (⟨f (H' i).obj, f (H' i).obj, (InducedCategory.homMk (Quiver.homOfEq (g i).hom
              (congrArg Quiver.Total.left hi_eq)
              (congrArg Quiver.Total.right hi_eq)) : (H' i).obj ⟶ (H' i).obj).hom⟩ :
              Quiver.Total G) = g i :=
            Quiver.Total.ext (congrArg Quiver.Total.left hi_eq).symm
              (congrArg Quiver.Total.right hi_eq).symm (Quiver.homOfEq_heq _ _ _)
          exact ⟨rfl, rfl, heq.symm ▸ hi⟩
      let a₀ : Quiver.Total (BlowUp G f) :=
        ⟨H₀'.obj, H₀'.obj, InducedCategory.homMk (Quiver.homOfEq b.hom hbl hbr)⟩
      have hg'_lim : Tendsto g' (𝒰 : Filter ι) (𝓝 a₀) := by
        rw [(InducedCategory.isEmbedding_total f).tendsto_nhds_iff]
        have ha₀_eq : (⟨f a₀.left, f a₀.right, a₀.hom.hom⟩ : Quiver.Total G) = b :=
          Quiver.Total.mk_homOfEq b hbl hbr
        change Tendsto _ _
          (𝓝 ((H₀'.obj, H₀'.obj), (⟨f a₀.left, f a₀.right, a₀.hom.hom⟩ : Quiver.Total G)))
        rw [ha₀_eq]
        have hstep1 : Tendsto (fun i ↦ (((H' i).obj, (H' i).obj), g i)) (𝒰 : Filter ι)
            (𝓝 ((H₀'.obj, H₀'.obj), b)) :=
          (hobj_𝒰.prodMk_nhds hobj_𝒰).prodMk_nhds hb_lim
        refine hstep1.congr' (Filter.mem_of_superset hg_mem fun i hi ↦ ?_)
        have hi' : g i ∈ (blowUpSubgroupProj (H' i)).toChabautyCloseds := hi
        change (((H' i).obj, (H' i).obj), g i) =
          (((g' i).left, (g' i).right),
            (⟨f (g' i).left, f (g' i).right, (g' i).hom.hom⟩ : Quiver.Total G))
        dsimp only [g']; rw [dite_eq_left hi']; simp only [InducedCategory.homMk_hom]
        let hi_eq := (Classical.choose_spec hi').2
        have hl_i : f (H' i).obj = (g i).left := (congrArg Quiver.Total.left hi_eq).symm
        have hr_i : f (H' i).obj = (g i).right := (congrArg Quiver.Total.right hi_eq).symm
        have htot_eq : g i =
            (⟨f (H' i).obj, f (H' i).obj,
              (InducedCategory.homMk (Quiver.homOfEq (g i).hom hl_i.symm hr_i.symm) :
                (H' i).obj ⟶ (H' i).obj).hom⟩ : Quiver.Total G) :=
          Quiver.Total.ext hl_i.symm hr_i.symm (Quiver.homOfEq_heq _ _ _).symm
        exact Prod.ext rfl htot_eq
      have ha₀_mem := ha_GX 𝒰 h𝒰 g' a₀ hg'_mem hg'_lim
      rw [blowUp_subgroup_arrowSet_eq] at ha₀_mem
      exact (Quiver.Total.mk_homOfEq b hbl hbr).symm ▸ ha₀_mem.2.2
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩ := hb
      have hev := hb_GX ⟨H₀'.obj, H₀'.obj, φ.asIso.hom⟩ ⟨φ, hφ, rfl⟩ _
        (hV.preimage (InducedCategory.continuous_mapTotal_inducedFunctor f)) hbV
      refine Filter.mem_of_superset hev fun i ⟨a, ha_mem, haV⟩ ↦ ?_
      rw [blowUp_subgroup_arrowSet_eq] at ha_mem
      exact ⟨(inducedFunctor f).toPrefunctor.mapTotal a, ha_mem.2.2, haV⟩
  · rintro ⟨⟨_, ⟨ha_G, hb_G⟩⟩, hobj⟩
    refine ⟨hobj, ⟨fun 𝒰 h𝒰 g a hg_mem ha_lim ↦ ?_, fun a ha W hW haW ↦ ?_⟩⟩
    · have hobj_𝒰 : Tendsto (fun i ↦ (H' i).obj) (𝒰 : Filter ι) (𝓝 H₀'.obj) := hobj.comp h𝒰
      have hal : a.left = H₀'.obj := tendsto_nhds_unique
        ((InducedCategory.continuous_source.tendsto a).comp ha_lim)
        (hobj_𝒰.congr' (Filter.mem_of_superset hg_mem fun i ⟨_, _, hφ⟩ ↦
          (congrArg Quiver.Total.left hφ).symm))
      have har : a.right = H₀'.obj := tendsto_nhds_unique
        ((InducedCategory.continuous_target.tendsto a).comp ha_lim)
        (hobj_𝒰.congr' (Filter.mem_of_superset hg_mem fun i ⟨_, _, hφ⟩ ↦
          (congrArg Quiver.Total.right hφ).symm))
      let cphi := (inducedFunctor f).toPrefunctor.mapTotal
      have hb_mem : cphi a ∈ (blowUpSubgroupProj H₀').toChabautyCloseds :=
        ha_G 𝒰 h𝒰 (cphi ∘ g) (cphi a)
          (Filter.mem_of_superset hg_mem fun i ⟨φ, hφ, hφ_eq⟩ ↦ by
            dsimp only [Set.mem_ofPred_eq, Function.comp_apply, cphi]
            rw [hφ_eq]; exact ⟨blowUpAutIso f (H' i).obj φ, ⟨φ, hφ, rfl⟩, rfl⟩)
          (((InducedCategory.continuous_mapTotal_inducedFunctor f).tendsto a).comp ha_lim)
      rw [blowUp_subgroup_arrowSet_eq]; exact ⟨hal, har, hb_mem⟩
    · obtain ⟨φ, hφ, rfl⟩ := ha
      let a₀ : Quiver.Total (BlowUp G f) := ⟨H₀'.obj, H₀'.obj, φ.asIso.hom⟩
      have hW' : W ∈ 𝓝 a₀ := hW.mem_nhds haW
      rw [(InducedCategory.isEmbedding_total f).nhds_eq_comap, Filter.mem_comap] at hW'
      obtain ⟨P, hP, hPW⟩ := hW'; obtain ⟨U₁₂, hU₁₂, V, hV, hProd⟩ := mem_nhds_prod_iff.mp hP
      obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂_sub⟩ := mem_nhds_prod_iff.mp hU₁₂
      have hb₀_mem : (⟨f H₀'.obj, f H₀'.obj, φ.asIso.hom.hom⟩ : Quiver.Total G) ∈
          (blowUpSubgroupProj H₀').toChabautyCloseds :=
        ⟨blowUpAutIso f H₀'.obj φ, ⟨φ, hφ, rfl⟩, rfl⟩
      obtain ⟨W_G, hWG_sub, hWG_open, hbWG⟩ := mem_nhds_iff.mp hV
      refine Filter.mem_of_superset
        (Filter.inter_mem (Filter.inter_mem (hobj hU₁) (hobj hU₂))
          (hb_G _ hb₀_mem W_G hWG_open hbWG)) ?_
      rintro i ⟨⟨hiU₁, hiU₂⟩, _, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩, hbWG⟩
      exact ⟨⟨(H' i).obj, (H' i).obj, ψ.asIso.hom⟩, ⟨ψ, hψ, rfl⟩,
        hPW (hProd (Set.mk_mem_prod (hU₁₂_sub (Set.mk_mem_prod hiU₁ hiU₂)) (hWG_sub hbWG)))⟩

/-- **Lemma (`\label{lem-rho-phi-prop}`, `main.tex:1252–1267`)**: if `f : X → G^{(0)}` is a
continuous, open surjection, then `ρ : ClosedSubgroupSpace (BlowUp G f) → ClosedSubgroupSpace G`
and `cphi : Quiver.Total (BlowUp G f) → Quiver.Total G` are continuous, open surjections. -/
theorem isOpenMap_rho_and_proj [IsOpenGroupoid G] [T2Space G] [LocallyCompactSpace X]
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    (Continuous (blowUpSubgroupProj (f := f)) ∧ IsOpenMap (blowUpSubgroupProj (f := f)) ∧
      Function.Surjective (blowUpSubgroupProj (f := f))) ∧
    (Continuous (inducedFunctor f).toPrefunctor.mapTotal ∧
      IsOpenMap (inducedFunctor f).toPrefunctor.mapTotal ∧
      Function.Surjective (inducedFunctor f).toPrefunctor.mapTotal) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have hrho_cont : Continuous (blowUpSubgroupProj (f := f)) :=
    continuous_iff_continuousAt.mpr fun S' ↦
      ((tendsto_closedSubgroupSpace_blowUp_iff hf_cont hf_open id S').mp tendsto_id).1
  have hrho_surj : Function.Surjective (blowUpSubgroupProj (f := f)) := by
    rintro ⟨u, H, hH⟩; obtain ⟨x, rfl⟩ := hf_surj u
    exact ⟨blowUpSubgroupLiftAt (x : BlowUp G f) H hH,
      blowUpSubgroupProj_liftAt (x : BlowUp G f) H hH⟩
  have hrho_open : IsOpenMap (blowUpSubgroupProj (f := f)) := by
    rw [isOpenMap_iff_nhds_le]; intro S' W hW; by_contra hnot
    let ℱ₀ := 𝓝 (blowUpSubgroupProj S') ⊓ Filter.principal Wᶜ
    have : ℱ₀.NeBot := inf_principal_compl_neBot (by simpa only [compl_compl] using hnot)
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le ℱ₀
    have hU_lim : Tendsto id (𝒰 : Filter _) (𝓝 (blowUpSubgroupProj S')) :=
      h𝒰.trans inf_le_left
    let objProj : ClosedSubgroupSpace G → G := ClosedSubgroupSpace.obj
    have hobj_cont : Continuous objProj := ClosedSubgroupSpace.continuous_obj
    obtain ⟨𝒱, hv_lim, hv_eq⟩ := exists_ultrafilter_nhds_comap_of_isOpenMap hf_open
      (p := objProj) ((hobj_cont.tendsto _).comp hU_lim)
    let FP := { q : X × ClosedSubgroupSpace G // f q.1 = objProj q.2 }
    obtain ⟨𝒲, hw_x, hw_u⟩ := exists_ultrafilter_fiber_prod (f := f) (p := objProj) 𝒱 𝒰 hv_eq
    have hw_S : Tendsto (fun p : FP ↦ p.1.2) (𝒲 : Filter FP) (𝓝 (blowUpSubgroupProj S')) :=
      hU_lim.comp (by rw [← hw_u]; exact Filter.tendsto_map (f := fun p : FP ↦ p.1.2))
    let liftFP : FP → ClosedSubgroupSpace (BlowUp G f) := fun p ↦
      blowUpSubgroupLift (p.1.1 : BlowUp G f) p.1.2 p.2
    have hx_lim : Tendsto (fun p : FP ↦ (p.1.1 : BlowUp G f)) (𝒲 : Filter FP) (𝓝 S'.obj) := by
      have hsymm := (InducedCategory.objectHomeomorph f).symm.continuous.tendsto (S'.obj : X)
      have hlim' := hsymm.comp
        (hv_lim.comp (by rw [← hw_x]; exact Filter.tendsto_map (f := fun p : FP ↦ p.1.1)))
      have heq_obj : (InducedCategory.objectHomeomorph f).symm (S'.obj : X) = S'.obj :=
        InducedCategory.objectHomeomorph_symm_apply f (S'.obj : X)
      rw [heq_obj] at hlim'
      exact hlim'.congr fun p ↦ InducedCategory.objectHomeomorph_symm_apply f p.1.1
    have hlift_lim : Tendsto liftFP (𝒲 : Filter FP) (𝓝 S') :=
      (tendsto_closedSubgroupSpace_blowUp_iff hf_cont hf_open liftFP S').mpr
        ⟨hw_S.congr fun p ↦ (blowUpSubgroupProj_lift _ _ p.2).symm,
          hx_lim.congr fun p ↦ (blowUpSubgroupLift_obj _ _ _).symm⟩
    have hev_W : ∀ᶠ p : FP in 𝒲, p.1.2 ∈ W := Filter.mem_of_superset (hlift_lim hW) fun p hp ↦ by
      have hp' : blowUpSubgroupProj (liftFP p) ∈ W := hp
      rwa [blowUpSubgroupProj_lift] at hp'
    have hWc : (fun p : FP ↦ p.1.2) ⁻¹' Wᶜ ∈ (𝒲 : Filter FP) := by
      rw [← Filter.mem_map, hw_u]; exact (h𝒰.trans inf_le_right) (Filter.mem_principal_self Wᶜ)
    obtain ⟨p, hpW, hpWc⟩ := Filter.nonempty_of_mem (Filter.inter_mem hev_W hWc)
    exact hpWc hpW
  have hcphi_surj : Function.Surjective (inducedFunctor f).toPrefunctor.mapTotal := fun b ↦
    let ⟨x, hx⟩ := hf_surj b.left; let ⟨y, hy⟩ := hf_surj b.right
    ⟨⟨x, y, InducedCategory.homMk (Quiver.homOfEq b.hom hx.symm hy.symm)⟩,
      Quiver.Total.mk_homOfEq b hx.symm hy.symm⟩
  have hcphi_open : IsOpenMap (inducedFunctor f).toPrefunctor.mapTotal := by
    intro W hW; rw [isOpen_iff_mem_nhds]; rintro _ ⟨a, haW, rfl⟩
    have hW' : W ∈ 𝓝 a := hW.mem_nhds haW
    rw [(InducedCategory.isEmbedding_total f).nhds_eq_comap, Filter.mem_comap] at hW'
    obtain ⟨P, hP, hPW⟩ := hW'; obtain ⟨U₁₂, hU₁₂, V, hV, hProd⟩ := mem_nhds_prod_iff.mp hP
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂_sub⟩ := mem_nhds_prod_iff.mp hU₁₂
    refine Filter.mem_of_superset
      (Filter.inter_mem (Filter.inter_mem hV
        (TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds
          (hf_open.image_mem_nhds hU₁)))
        (TauCeti.IsTopologicalGroupoid.continuous_target.continuousAt.preimage_mem_nhds
          (hf_open.image_mem_nhds hU₂))) ?_
    rintro b ⟨⟨hbV, x, hxU₁, hfx⟩, y, hyU₂, hfy⟩
    let a' : Quiver.Total (BlowUp G f) :=
      ⟨x, y, InducedCategory.homMk (Quiver.homOfEq b.hom hfx.symm hfy.symm)⟩
    have ha'_proj : (inducedFunctor f).toPrefunctor.mapTotal a' = b :=
      Quiver.Total.mk_homOfEq b hfx.symm hfy.symm
    exact ⟨a', hPW (hProd (Set.mk_mem_prod (hU₁₂_sub (Set.mk_mem_prod hxU₁ hyU₂))
      (by change (inducedFunctor f).toPrefunctor.mapTotal a' ∈ V; rw [ha'_proj]; exact hbV))),
      ha'_proj⟩
  exact ⟨⟨hrho_cont, hrho_open, hrho_surj⟩,
    ⟨InducedCategory.continuous_mapTotal_inducedFunctor f, hcphi_open, hcphi_surj⟩⟩

/-- Projection `ρ` sends the full isotropy subgroup `G[X](x)` to `G(f(x))`. -/
theorem blowUpSubgroupProj_isotropy [TauCeti.IsTopologicalGroupoid G] [T2Space G]
    (hf_cont : Continuous f) (x : BlowUp G f) :
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    blowUpSubgroupProj (isotropyClosedSubgroup x) = isotropyClosedSubgroup (f x) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
  change subgroupArrowSet (f x) (Subgroup.map (blowUpAutIso f x).toMonoidHom ⊤) =
    subgroupArrowSet (f x) ⊤
  rw [Subgroup.map_top_of_surjective _ (blowUpAutIso f x).surjective]

/-- **Lemma (`\label{lem-cts-iso}`, `main.tex:1115–1154`)**: if `f : X → G^{(0)}` is a continuous
open surjection, then the isotropy of `G` is continuous at `f(x)` if and only if the isotropy of
`BlowUp G f` is continuous at `x`. -/
theorem isContinuousIsotropyAt_blowUp_iff [IsOpenGroupoid G] [T2Space G] [LocallyCompactSpace X]
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (x : BlowUp G f) :
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    IsContinuousIsotropyAt (BlowUp G f) x ↔ IsContinuousIsotropyAt G (f x) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have hcomp : (fun y : BlowUp G f ↦ blowUpSubgroupProj (isotropyClosedSubgroup y)) =
      (fun u : G ↦ isotropyClosedSubgroup u) ∘ f :=
    funext fun y ↦ blowUpSubgroupProj_isotropy hf_cont y
  refine ⟨fun hGX ↦ ?_, fun hG ↦ ?_⟩
  · rw [isContinuousIsotropyAt_iff, ContinuousAt]
    have h1 : Tendsto ((fun u : G ↦ isotropyClosedSubgroup u) ∘ f) (𝓝 (x : X))
        (𝓝 (isotropyClosedSubgroup (f x))) := by
      rw [← hcomp, ← blowUpSubgroupProj_isotropy hf_cont x]
      exact ((isOpenMap_rho_and_proj hf_cont hf_open hf_surj).1.1.tendsto _).comp hGX
    intro W hW
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (hf_open.image_mem_nhds (h1 hW)) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hy
  · rw [isContinuousIsotropyAt_iff, ContinuousAt,
      tendsto_closedSubgroupSpace_blowUp_iff hf_cont hf_open]
    refine ⟨?_, tendsto_id⟩
    have h1 : Tendsto ((fun u : G ↦ isotropyClosedSubgroup u) ∘ f)
        (𝓝 (x : X)) (𝓝 (isotropyClosedSubgroup (f x))) := hG.comp (hf_cont.tendsto (x : X))
    rw [← hcomp, ← blowUpSubgroupProj_isotropy hf_cont x] at h1; exact h1

/-- **Equation (`\eqref{eq:7a}`, `main.tex:1269–1276`)**: conjugation in `BlowUp G f` commutes
with `ρ = blowUpSubgroupProj` via `ρ(α · H') = \tilde{φ}(α) · ρ(H')`. -/
theorem blowUp_conj_eq [IsOpenGroupoid G] [T2Space G]
    (hf_cont : Continuous f) (hab : HasAbelianIsotropy G)
    (α : Quiver.Total (BlowUp G f)) (H' : ClosedSubgroupSpace (BlowUp G f))
    (hα : α.right = H'.obj) :
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    let r' : OrbitRel (BlowUp G f) := ⟨(α.left, α.right), ⟨α, rfl⟩⟩
    let cα : Quiver.Total G := (inducedFunctor f).toPrefunctor.mapTotal α
    let r : OrbitRel G := ⟨(cα.left, cα.right), ⟨cα, rfl⟩⟩
    blowUpSubgroupProj (orbitRelAct (hab.blowUp f) ⟨(r', H'), hα⟩) =
      orbitRelAct hab ⟨(r, blowUpSubgroupProj H'), congrArg f hα⟩ := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  obtain ⟨y, x, φ⟩ := α
  dsimp only at hα; subst hα
  apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
  let r' : OrbitRel (BlowUp G f) := ⟨(y, H'.obj), ⟨⟨y, H'.obj, φ⟩, rfl⟩⟩
  let cα : Quiver.Total G := ⟨f y, f H'.obj, φ.hom⟩
  let r : OrbitRel G := ⟨(f y, f H'.obj), ⟨cα, rfl⟩⟩
  have hsub' := orbitRelAct_eq_of_arrow (hab.blowUp f) ⟨(r', H'), rfl⟩ ⟨y, H'.obj, φ⟩ rfl rfl
  have hsub := orbitRelAct_eq_of_arrow hab ⟨(r, blowUpSubgroupProj H'), rfl⟩ cα rfl rfl
  change subgroupArrowSet (f y) (Subgroup.map (blowUpAutIso f y).toMonoidHom
      (orbitRelAct (hab.blowUp f) ⟨(r', H'), rfl⟩).subgroup) =
    subgroupArrowSet (f y)
      (orbitRelAct hab ⟨(r, blowUpSubgroupProj H'), rfl⟩).subgroup
  rw [hsub', hsub]; congr 1; ext k
  simp only [blowUpSubgroupProj, Subgroup.mem_map]
  have hmap_inv : (inv φ).hom = inv φ.hom := Functor.map_inv (inducedFunctor f) φ
  have hcalc : ∀ ψ : Aut H'.obj,
      ((totalConjAutIso cα rfl rfl).toMonoidHom ((blowUpAutIso f H'.obj).toMonoidHom ψ)) =
        (blowUpAutIso f y).toMonoidHom ((totalConjAutIso ⟨y, H'.obj, φ⟩ rfl rfl).toMonoidHom ψ) :=
    fun ψ ↦ Aut.ext (Iso.ext (by
      change (totalConjAutIso cα rfl rfl (blowUpAutIso f H'.obj ψ)).asIso.hom =
        (blowUpAutIso f y (totalConjAutIso ⟨y, H'.obj, φ⟩ rfl rfl ψ)).asIso.hom
      simp only [cα, totalConjAutIso_hom, blowUpAutIso_hom, InducedCategory.comp_hom, hmap_inv,
        eqToHom_refl, Category.id_comp, Category.comp_id]))
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨(blowUpAutIso f H'.obj).toMonoidHom ψ, ⟨ψ, hψ, rfl⟩, hcalc ψ⟩
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    exact ⟨(totalConjAutIso ⟨y, H'.obj, φ⟩ rfl rfl).toMonoidHom ψ, ⟨ψ, hψ, rfl⟩, (hcalc ψ).symm⟩

/-- **Proposition (`\label{prop-key}`, `main.tex:1222–1314`)**: if `f : X → G^{(0)}` is a
continuous, open surjection, then `OrbitRel G` acts continuously on `ClosedSubgroupSpace G` if and
only if `OrbitRel (BlowUp G f)` acts continuously on `ClosedSubgroupSpace (BlowUp G f)`. -/
theorem continuous_orbitRelAct_iff_blowUp [IsOpenGroupoid G] [T2Space G] [LocallyCompactSpace X]
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hab : HasAbelianIsotropy G) :
    have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    Continuous (orbitRelAct hab) ↔ Continuous (orbitRelAct (hab.blowUp f)) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have hrho_cont : Continuous (blowUpSubgroupProj (f := f)) :=
    (isOpenMap_rho_and_proj hf_cont hf_open hf_surj).1.1
  constructor
  · intro hactG; rw [continuous_iff_continuousAt]; intro q₀
    change Tendsto (orbitRelAct (hab.blowUp f)) (𝓝 q₀) (𝓝 (orbitRelAct (hab.blowUp f) q₀))
    rw [tendsto_iff_ultrafilter]; intro 𝒰 h𝒰
    rw [tendsto_closedSubgroupSpace_blowUp_iff hf_cont hf_open]
    refine ⟨?_, ((by fun_prop : Continuous fun q : OrbitRelActionPair (BlowUp G f) ↦
      q.1.1.1.1).tendsto q₀).mono_left h𝒰⟩
    let mapPair : OrbitRelActionPair (BlowUp G f) → OrbitRelActionPair G := fun q ↦
      let α : Quiver.Total (BlowUp G f) := Classical.choose q.1.1.2
      have hα : (α.left, α.right) = q.1.1.1 := Classical.choose_spec q.1.1.2
      ⟨(⟨(f q.1.1.1.1, f q.1.1.1.2), ⟨(inducedFunctor f).toPrefunctor.mapTotal α, Prod.ext
        (congrArg f (Prod.mk.inj hα).1) (congrArg f (Prod.mk.inj hα).2)⟩⟩,
        blowUpSubgroupProj q.1.2), congrArg f q.2⟩
    have hmapPair_cont : Continuous mapPair := by dsimp only [mapPair]; fun_prop
    have hcomp_eq : (fun q : OrbitRelActionPair (BlowUp G f) ↦
          blowUpSubgroupProj (orbitRelAct (hab.blowUp f) q)) =
        orbitRelAct hab ∘ mapPair := by
      funext q; let α := Classical.choose q.1.1.2; have hα := Classical.choose_spec q.1.1.2
      have hq_eq : q = ⟨(⟨(α.left, α.right), ⟨α, rfl⟩⟩, q.1.2), (Prod.mk.inj hα).2.trans q.2⟩ :=
        Subtype.ext (Prod.ext (Subtype.ext hα.symm) rfl)
      have hmap_eq : mapPair q =
          ⟨(⟨(((inducedFunctor f).toPrefunctor.mapTotal α).left,
              ((inducedFunctor f).toPrefunctor.mapTotal α).right),
            ⟨(inducedFunctor f).toPrefunctor.mapTotal α, rfl⟩⟩,
            blowUpSubgroupProj q.1.2),
          congrArg f ((Prod.mk.inj hα).2.trans q.2)⟩ :=
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext
          (congrArg f (Prod.mk.inj hα).1).symm (congrArg f (Prod.mk.inj hα).2).symm)) rfl)
      have h1 := blowUp_conj_eq hf_cont hab α q.1.2 ((Prod.mk.inj hα).2.trans q.2)
      dsimp only at h1; rw [← hq_eq, ← hmap_eq] at h1; exact h1
    rw [hcomp_eq, congrFun hcomp_eq q₀]
    exact ((hactG.comp hmapPair_cont).tendsto q₀).mono_left h𝒰
  · intro hactGX; rw [continuous_iff_continuousAt]; intro q₀
    change Tendsto (orbitRelAct hab) (𝓝 q₀) (𝓝 (orbitRelAct hab q₀))
    rw [tendsto_iff_ultrafilter]; intro 𝒰 h𝒰
    obtain ⟨x₀, hx₀⟩ := hf_surj q₀.1.1.1.2; obtain ⟨y₀, hy₀⟩ := hf_surj q₀.1.1.1.1
    let P := { p : (X × X) × OrbitRelActionPair G //
      f p.1.1 = p.2.1.1.1.1 ∧ f p.1.2 = p.2.1.1.1.2 }
    have hv_lim : Tendsto (fun q : OrbitRelActionPair G ↦ q.1.1.1.1)
        (𝒰 : Filter _) (𝓝 q₀.1.1.1.1) :=
      ((by fun_prop : Continuous fun q : OrbitRelActionPair G ↦ q.1.1.1.1).tendsto q₀).mono_left h𝒰
    have hu_lim : Tendsto (fun q : OrbitRelActionPair G ↦ q.1.1.1.2)
        (𝒰 : Filter _) (𝓝 q₀.1.1.1.2) :=
      ((by fun_prop : Continuous fun q : OrbitRelActionPair G ↦ q.1.1.1.2).tendsto q₀).mono_left h𝒰
    let ℱ_P : Filter P := Filter.comap (fun p : P ↦ p.1.1.1) (𝓝 y₀) ⊓
      Filter.comap (fun p : P ↦ p.1.1.2) (𝓝 x₀) ⊓ Filter.comap (fun p : P ↦ p.1.2) (𝒰 : Filter _)
    have : ℱ_P.NeBot := by
      rw [Filter.neBot_iff]; intro hemp
      obtain ⟨A₁₂, hA₁₂, C, hC, hempty⟩ := Filter.inf_eq_bot_iff.mp hemp
      obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := Filter.mem_inf_iff.mp hA₁₂
      obtain ⟨U₁, hU₁, hU₁A₁⟩ := Filter.mem_comap.mp hA₁
      obtain ⟨U₂, hU₂, hU₂A₂⟩ := Filter.mem_comap.mp hA₂
      obtain ⟨B, hB, hBC⟩ := Filter.mem_comap.mp hC
      obtain ⟨q, ⟨hqB, y, hyU₁, hfy⟩, x, hxU₂, hfx⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (Filter.inter_mem hB (hv_lim (hy₀ ▸ hf_open.image_mem_nhds hU₁)))
          (hu_lim (hx₀ ▸ hf_open.image_mem_nhds hU₂)))
      exact Set.eq_empty_iff_forall_notMem.mp hempty
        ⟨((y, x), q), ⟨hfy, hfx⟩⟩ ⟨⟨hU₁A₁ hyU₁, hU₂A₂ hxU₂⟩, hBC hqB⟩
    obtain ⟨𝒲, h𝒲⟩ := Ultrafilter.exists_le ℱ_P
    have hy_lim : Tendsto (fun p : P ↦ p.1.1.1) (𝒲 : Filter P) (𝓝 y₀) :=
      Filter.tendsto_comap.mono_left (h𝒲.trans (inf_le_left.trans inf_le_left))
    have hx_lim : Tendsto (fun p : P ↦ p.1.1.2) (𝒲 : Filter P) (𝓝 x₀) :=
      Filter.tendsto_comap.mono_left (h𝒲.trans (inf_le_left.trans inf_le_right))
    have hq_eq : Filter.map (fun p : P ↦ p.1.2) 𝒲 = 𝒰 :=
      Ultrafilter.unique 𝒰 (Filter.map_le_iff_le_comap.mpr (h𝒲.trans inf_le_right))
    have hq_lim : Tendsto (fun p : P ↦ p.1.2) (𝒲 : Filter P) (𝓝 q₀) :=
      (Filter.tendsto_comap.mono_left (h𝒲.trans inf_le_right)).mono_right h𝒰
    let mkArrow : ∀ {y x : X} {r : OrbitRel G}, f y = r.1.1 → f x = r.1.2 →
        Quiver.Total (BlowUp G f) := fun {y x r} hfy hfx ↦
      let γ := Classical.choose r.2; have hγ := Classical.choose_spec r.2
      ⟨(y : BlowUp G f), (x : BlowUp G f), InducedCategory.homMk (Quiver.homOfEq γ.hom
        ((Prod.mk.inj hγ).1.trans hfy.symm) ((Prod.mk.inj hγ).2.trans hfx.symm))⟩
    let liftPair : P → OrbitRelActionPair (BlowUp G f) := fun p ↦
      ⟨(⟨((p.1.1.1 : BlowUp G f), (p.1.1.2 : BlowUp G f)), ⟨mkArrow p.2.1 p.2.2, rfl⟩⟩,
        blowUpSubgroupLift (p.1.1.2 : BlowUp G f) p.1.2.1.2 (p.2.2.trans p.1.2.2)),
        (blowUpSubgroupLift_obj _ _ _).symm⟩
    let q₀' : OrbitRelActionPair (BlowUp G f) :=
      ⟨(⟨((y₀ : BlowUp G f), (x₀ : BlowUp G f)), ⟨mkArrow hy₀ hx₀, rfl⟩⟩,
        blowUpSubgroupLift (x₀ : BlowUp G f) q₀.1.2 (hx₀.trans q₀.2)),
        (blowUpSubgroupLift_obj _ _ _).symm⟩
    have hlift_lim : Tendsto liftPair (𝒲 : Filter P) (𝓝 q₀') := by
      rw [tendsto_subtype_rng]
      refine (tendsto_subtype_rng.mpr (hy_lim.prodMk_nhds hx_lim)).prodMk_nhds ?_
      rw [tendsto_closedSubgroupSpace_blowUp_iff hf_cont hf_open]
      refine ⟨?_, by
        rw [blowUpSubgroupLift_obj]
        exact hx_lim.congr fun p ↦ (blowUpSubgroupLift_obj _ _ _).symm⟩
      have hS_lim : Tendsto (fun p : P ↦ p.1.2.1.2) (𝒲 : Filter P) (𝓝 q₀.1.2) :=
        ((continuous_snd.comp continuous_subtype_val).tendsto q₀).comp hq_lim
      rw [blowUpSubgroupProj_lift]
      exact hS_lim.congr fun p ↦ (blowUpSubgroupProj_lift _ _ _).symm
    have hact_lim := ((hrho_cont.comp hactGX).tendsto q₀').comp hlift_lim
    dsimp only [Function.comp_apply] at hact_lim
    have hconj_gen : ∀ {y x : X} (q : OrbitRelActionPair G) (hfy : f y = q.1.1.1.1)
        (hfx : f x = q.1.1.1.2),
        blowUpSubgroupProj (orbitRelAct (hab.blowUp f)
          ⟨(⟨((y : BlowUp G f), (x : BlowUp G f)), ⟨mkArrow hfy hfx, rfl⟩⟩,
            blowUpSubgroupLift (x : BlowUp G f) q.1.2 (hfx.trans q.2)),
            (blowUpSubgroupLift_obj _ _ _).symm⟩) = orbitRelAct hab q := by
      intro y x q hfy hfx
      have h1 := blowUp_conj_eq hf_cont hab (mkArrow hfy hfx)
        (blowUpSubgroupLift (x : BlowUp G f) q.1.2 (hfx.trans q.2))
        (blowUpSubgroupLift_obj _ _ _).symm
      have hγ := Classical.choose_spec q.1.1.2
      have hcα : (inducedFunctor f).toPrefunctor.mapTotal (mkArrow hfy hfx) =
          Classical.choose q.1.1.2 := Quiver.Total.mk_homOfEq _
        ((Prod.mk.inj hγ).1.trans hfy.symm) ((Prod.mk.inj hγ).2.trans hfx.symm)
      rw [h1]; congr 1; apply Subtype.ext
      refine Prod.ext (Subtype.ext ?_) (blowUpSubgroupProj_lift _ _ _)
      exact Prod.ext ((congrArg Quiver.Total.left hcα).trans (Prod.mk.inj hγ).1)
        ((congrArg Quiver.Total.right hcα).trans (Prod.mk.inj hγ).2)
    rw [hconj_gen q₀ hy₀ hx₀] at hact_lim
    have hact_lim' : Tendsto (orbitRelAct hab ∘ fun p : P ↦ p.1.2) (𝒲 : Filter P)
        (𝓝 (orbitRelAct hab q₀)) := hact_lim.congr fun p ↦ hconj_gen p.1.2 p.2.1 p.2.2
    rw [← Filter.tendsto_map'_iff, hq_eq] at hact_lim'; exact hact_lim'

end BlowUpProper

section TwoGroupoidsEquiv

variable {H : Type*} [Category H] [IsGroupoid H]
  [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)] [IsOpenGroupoid G] [IsOpenGroupoid H]

private noncomputable def equivalenceBlowUpPair {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (a : Quiver.Total (BlowUp G E.left.anchor)) :
    { p : Z × Z // E.right.orbitSetoid p.1 p.2 } :=
  let γ : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩
  ⟨(a.right, E.left.smul γ a.left rfl),
    (E.left_anchor_eq_iff a.right _).mp (E.left.anchor_smul γ a.left rfl).symm⟩

omit [IsOpenGroupoid G] [IsOpenGroupoid H] in
private lemma equivalenceBlowUpTotalToFun_hl {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (a : Quiver.Total (BlowUp G E.left.anchor)) :
    (E.right.trans (equivalenceBlowUpPair E a)).left = E.right.anchor a.left :=
  (E.right.anchor_smul a.right _ (E.right.trans_right (equivalenceBlowUpPair E a))).symm.trans
    ((congrArg E.right.anchor (E.right.trans_smul (equivalenceBlowUpPair E a))).trans
      (E.right_anchor_left_smul _ a.left rfl))

private noncomputable def equivalenceBlowUpTotalToFun {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (a : Quiver.Total (BlowUp G E.left.anchor)) :
    Quiver.Total (BlowUp H E.right.anchor) :=
  ⟨a.left, a.right, InducedCategory.homMk
    (Quiver.homOfEq (E.right.trans (equivalenceBlowUpPair E a)).hom
      (equivalenceBlowUpTotalToFun_hl E a) (E.right.trans_right (equivalenceBlowUpPair E a)).symm)⟩

omit [IsOpenGroupoid G] [IsOpenGroupoid H] in
private theorem equivalenceBlowUpTotalToFun_spec {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (a : Quiver.Total (BlowUp G E.left.anchor)) :
    E.right.smul a.right ⟨E.right.anchor a.left, E.right.anchor a.right,
      (equivalenceBlowUpTotalToFun E a).hom.hom⟩ rfl =
      E.left.smul ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩ a.left rfl := by
  have heq : (⟨E.right.anchor a.left, E.right.anchor a.right,
      (equivalenceBlowUpTotalToFun E a).hom.hom⟩ : Quiver.Total H) =
      E.right.trans (equivalenceBlowUpPair E a) :=
    Quiver.Total.ext (equivalenceBlowUpTotalToFun_hl E a).symm
      (E.right.trans_right (equivalenceBlowUpPair E a)) (Quiver.homOfEq_heq _ _ _)
  calc E.right.smul a.right ⟨E.right.anchor a.left, E.right.anchor a.right,
          (equivalenceBlowUpTotalToFun E a).hom.hom⟩ rfl
      = E.right.smul a.right (E.right.trans (equivalenceBlowUpPair E a))
          (E.right.trans_right (equivalenceBlowUpPair E a)) := by congr 1
    _ = E.left.smul _ a.left rfl := E.right.trans_smul (equivalenceBlowUpPair E a)

private theorem continuous_equivalenceBlowUpTotalToFun {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) : Continuous (equivalenceBlowUpTotalToFun E) := by
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := G)
  have := IsOpenGroupoid.t2Space_obj (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := G)
  have := IsOpenGroupoid.t2Space_total (G := G)
  have := IsOpenGroupoid.locallyCompactSpace_obj (G := H)
  have := IsOpenGroupoid.t2Space_obj (G := H)
  have := IsOpenGroupoid.locallyCompactSpace_total (G := H)
  have := IsOpenGroupoid.t2Space_total (G := H)
  have := E.locallyCompactSpace; have := E.t2Space
  have hfwdP_cont : Continuous (equivalenceBlowUpPair E) :=
    continuous_induced_rng.mpr (Continuous.prodMk InducedCategory.continuous_target
      (E.left.continuous_act.comp
        (((InducedCategory.continuous_mapTotal_inducedFunctor E.left.anchor).prodMk
          InducedCategory.continuous_source).subtype_mk _)))
  have hmap_eq : (inducedFunctor E.right.anchor).toPrefunctor.mapTotal ∘
      equivalenceBlowUpTotalToFun E = E.right.trans ∘ equivalenceBlowUpPair E := funext fun a ↦
    Quiver.Total.ext (equivalenceBlowUpTotalToFun_hl E a).symm
      (E.right.trans_right (equivalenceBlowUpPair E a)) (Quiver.homOfEq_heq _ _ _)
  rw [InducedCategory.continuous_total_iff, hmap_eq]
  exact ⟨InducedCategory.continuous_source, InducedCategory.continuous_target,
    (E.right.continuous_trans E.right_free E.right_proper).comp hfwdP_cont⟩

private theorem equivalenceBlowUpTotalToFun_left_inv {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (a : Quiver.Total (BlowUp G E.left.anchor)) :
    equivalenceBlowUpTotalToFun E.symm (equivalenceBlowUpTotalToFun E a) = a := by
  let b := equivalenceBlowUpTotalToFun E a; let c := equivalenceBlowUpTotalToFun E.symm b
  let γ : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩
  let γ' : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, c.hom.hom⟩
  let δ : Quiver.Total H := ⟨E.right.anchor a.left, E.right.anchor a.right, b.hom.hom⟩
  have h1 : E.left.smul ⟨γ'.right, γ'.left, inv γ'.hom⟩ a.right rfl =
      E.right.smul a.left ⟨δ.right, δ.left, inv δ.hom⟩ rfl :=
    equivalenceBlowUpTotalToFun_spec E.symm b
  have h2 : E.right.smul a.right δ rfl = E.left.smul γ a.left rfl :=
    equivalenceBlowUpTotalToFun_spec E a
  have h3 : E.right.smul a.left ⟨δ.right, δ.left, inv δ.hom⟩ rfl =
      E.left.smul ⟨γ.right, γ.left, inv γ.hom⟩ a.right rfl := by
    let γinv : Quiver.Total G := ⟨γ.right, γ.left, inv γ.hom⟩
    have hcomm := E.smul_comm γinv a.right δ rfl rfl
    have hcancel : E.left.smul γinv (E.right.smul a.right δ rfl)
        (E.left_anchor_right_smul a.right δ rfl).symm = a.left := by
      calc E.left.smul γinv (E.right.smul a.right δ rfl)
              (E.left_anchor_right_smul a.right δ rfl).symm
          = E.left.smul γinv (E.left.smul γ a.left rfl)
              (E.left.anchor_smul γ a.left rfl).symm := by congr 1
        _ = a.left := E.left.inv_smul_smul γ a.left rfl
    calc E.right.smul a.left ⟨δ.right, δ.left, inv δ.hom⟩ rfl
        = E.right.smul (E.right.smul (E.left.smul γinv a.right rfl) δ
            (E.right_anchor_left_smul γinv a.right rfl)) ⟨δ.right, δ.left, inv δ.hom⟩
            (E.right.anchor_smul (E.left.smul γinv a.right rfl) δ
              (E.right_anchor_left_smul γinv a.right rfl)) := by
          congr 1; exact hcancel.symm.trans hcomm.symm
      _ = E.left.smul γinv a.right rfl :=
          E.right.smul_inv_smul _ δ (E.right_anchor_left_smul γinv a.right rfl)
  have hinv_eq : inv γ'.hom = inv γ.hom :=
    eq_of_heq (Quiver.Total.mk.inj (E.left.eq_of_smul_eq E.left_free rfl rfl (h1.trans h3))).2.2
  exact Quiver.Total.ext rfl rfl (heq_of_eq (InducedCategory.hom_ext
    (IsIso.inv_eq_inv.mp hinv_eq)))

private theorem equivalenceBlowUpTotalToFun_right_inv {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) (b : Quiver.Total (BlowUp H E.right.anchor)) :
    equivalenceBlowUpTotalToFun E (equivalenceBlowUpTotalToFun E.symm b) = b := by
  let c := equivalenceBlowUpTotalToFun E.symm b; let d := equivalenceBlowUpTotalToFun E c
  let δ : Quiver.Total H := ⟨E.right.anchor b.left, E.right.anchor b.right, b.hom.hom⟩
  let δ' : Quiver.Total H := ⟨E.right.anchor b.left, E.right.anchor b.right, d.hom.hom⟩
  let γ : Quiver.Total G := ⟨E.left.anchor b.left, E.left.anchor b.right, c.hom.hom⟩
  let γinv : Quiver.Total G := ⟨γ.right, γ.left, inv γ.hom⟩
  let δinv : Quiver.Total H := ⟨δ.right, δ.left, inv δ.hom⟩
  have h1 : E.right.smul b.right δ' rfl = E.left.smul γ b.left rfl :=
    equivalenceBlowUpTotalToFun_spec E c
  have h2 : E.left.smul γinv b.right rfl = E.right.smul b.left δinv rfl :=
    equivalenceBlowUpTotalToFun_spec E.symm b
  have h3 : E.left.smul γ b.left rfl = E.right.smul b.right δ rfl := by
    have hcomm := E.smul_comm γinv b.right δ rfl rfl
    have hδinv_inv : (⟨δinv.right, δinv.left, inv δinv.hom⟩ : Quiver.Total H) = δ :=
      Quiver.Total.ext rfl rfl (heq_of_eq IsIso.inv_inv)
    have hδ_step : E.right.smul (E.right.smul b.left δinv rfl) δ
        (E.right.anchor_smul b.left δinv rfl) = b.left := by
      have hs := E.right.smul_inv_smul b.left δinv rfl
      simp only [hδinv_inv] at hs; exact hs
    have hcancel : E.left.smul γinv (E.right.smul b.right δ rfl)
        (E.left_anchor_right_smul b.right δ rfl).symm = b.left := by
      calc E.left.smul γinv (E.right.smul b.right δ rfl)
              (E.left_anchor_right_smul b.right δ rfl).symm
          = E.right.smul (E.left.smul γinv b.right rfl) δ
              (E.right_anchor_left_smul γinv b.right rfl) := hcomm.symm
        _ = E.right.smul (E.right.smul b.left δinv rfl) δ
              (E.right.anchor_smul b.left δinv rfl) := by congr 1
        _ = b.left := hδ_step
    have hγinv_inv : (⟨γinv.right, γinv.left, inv γinv.hom⟩ : Quiver.Total G) = γ :=
      Quiver.Total.ext rfl rfl (heq_of_eq IsIso.inv_inv)
    have hγ_step : E.left.smul γ (E.left.smul γinv (E.right.smul b.right δ rfl)
        (E.left_anchor_right_smul b.right δ rfl).symm)
        (E.left.anchor_smul γinv (E.right.smul b.right δ rfl)
          (E.left_anchor_right_smul b.right δ rfl).symm).symm = E.right.smul b.right δ rfl := by
      have hs := E.left.inv_smul_smul γinv (E.right.smul b.right δ rfl)
        (E.left_anchor_right_smul b.right δ rfl).symm
      simp only [hγinv_inv] at hs; exact hs
    calc E.left.smul γ b.left rfl
        = E.left.smul γ (E.left.smul γinv (E.right.smul b.right δ rfl)
            (E.left_anchor_right_smul b.right δ rfl).symm)
            (E.left.anchor_smul γinv (E.right.smul b.right δ rfl)
              (E.left_anchor_right_smul b.right δ rfl).symm).symm := by
          congr 1; exact hcancel.symm
      _ = E.right.smul b.right δ rfl := hγ_step
  exact Quiver.Total.ext rfl rfl (heq_of_eq (InducedCategory.hom_ext
    (eq_of_heq (Quiver.Total.mk.inj
      (E.right.eq_of_smul_eq E.right_free rfl rfl (h1.trans h3))).2.2)))

private noncomputable def equivalenceBlowUpTotalHomeomorph {Z : Type*} [TopologicalSpace Z]
    (E : GroupoidEquivalence G H Z) :
    Quiver.Total (BlowUp G E.left.anchor) ≃ₜ Quiver.Total (BlowUp H E.right.anchor) where
  toFun := equivalenceBlowUpTotalToFun E
  invFun := equivalenceBlowUpTotalToFun E.symm
  left_inv := equivalenceBlowUpTotalToFun_left_inv E
  right_inv := equivalenceBlowUpTotalToFun_right_inv E
  continuous_toFun := continuous_equivalenceBlowUpTotalToFun E
  continuous_invFun := continuous_equivalenceBlowUpTotalToFun E.symm

private theorem isContinuousIsotropyAt_mp_of_equivalence [T2Space G] [T2Space H] {Z : Type*}
    [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) (z : Z)
    (hG : IsContinuousIsotropyAt G (E.left.anchor z)) :
    IsContinuousIsotropyAt H (E.right.anchor z) := by
  have := E.locallyCompactSpace; have := E.t2Space
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
  let zG : BlowUp G E.left.anchor := (InducedCategory.objectHomeomorph E.left.anchor).symm z
  let zH : BlowUp H E.right.anchor := (InducedCategory.objectHomeomorph E.right.anchor).symm z
  have hzG : E.left.anchor zG = E.left.anchor z :=
    congrArg E.left.anchor (InducedCategory.objectHomeomorph_symm_apply E.left.anchor z)
  have hzH : E.right.anchor zH = E.right.anchor z :=
    congrArg E.right.anchor (InducedCategory.objectHomeomorph_symm_apply E.right.anchor z)
  let eTot := equivalenceBlowUpTotalHomeomorph E; let eC := chabautyClosedsHomeomorph eTot
  let eObj : BlowUp G E.left.anchor ≃ₜ BlowUp H E.right.anchor :=
    (InducedCategory.objectHomeomorph E.left.anchor).trans
      (InducedCategory.objectHomeomorph E.right.anchor).symm
  have heObj_zG : eObj zG = zH := by
    dsimp only [eObj, zG, zH]; simp [InducedCategory.objectHomeomorph_apply]
  have himg_iso : ∀ w : BlowUp G E.left.anchor,
      eC (isotropyClosedSubgroup w).toChabautyCloseds =
        (isotropyClosedSubgroup (eObj w)).toChabautyCloseds := by
    intro w; apply SetLike.coe_injective; ext b
    simp only [eC, SetLike.mem_coe, mem_chabautyClosedsHomeomorph,
      ClosedSubgroupSpace.mem_toChabautyCloseds, isotropyClosedSubgroup_obj,
      isotropyClosedSubgroup_subgroup]
    constructor
    · rintro ⟨_, ⟨φ, _, rfl⟩, rfl⟩
      have hl : (eTot ⟨w, w, φ.asIso.hom⟩).left = eObj w := by
        dsimp only [eTot, eObj, equivalenceBlowUpTotalHomeomorph, equivalenceBlowUpTotalToFun]
        exact (InducedCategory.objectHomeomorph_symm_apply E.right.anchor _).symm.trans
          (congrArg (InducedCategory.objectHomeomorph E.right.anchor).symm
            (InducedCategory.objectHomeomorph_apply E.left.anchor w).symm)
      let gH : E.right.anchor (eObj w) ⟶ E.right.anchor (eObj w) :=
        (Quiver.homOfEq (eTot ⟨w, w, φ.asIso.hom⟩).hom hl hl).hom
      let ψ₀ : Aut (eObj w) := (blowUpAutIso E.right.anchor (eObj w)).symm (Aut.of (asIso gH))
      have hψ₀ : ψ₀.asIso.hom = Quiver.homOfEq (eTot ⟨w, w, φ.asIso.hom⟩).hom hl hl :=
        InducedCategory.hom_ext rfl
      refine ⟨ψ₀, trivial, Quiver.Total.ext hl hl ?_⟩
      rw [hψ₀]; exact (Quiver.homOfEq_heq hl hl _).symm
    · rintro ⟨ψ, _, rfl⟩
      have hl : (eTot.symm ⟨eObj w, eObj w, ψ.asIso.hom⟩).left = w := by
        dsimp only [eTot, eObj, equivalenceBlowUpTotalHomeomorph, equivalenceBlowUpTotalToFun]
        exact (InducedCategory.objectHomeomorph_symm_apply E.right.anchor _).trans
          (InducedCategory.objectHomeomorph_apply E.left.anchor w)
      let gG : E.left.anchor w ⟶ E.left.anchor w :=
        (Quiver.homOfEq (eTot.symm ⟨eObj w, eObj w, ψ.asIso.hom⟩).hom hl hl).hom
      let φ₀ : Aut w := (blowUpAutIso E.left.anchor w).symm (Aut.of (asIso gG))
      have hφ₀ : φ₀.asIso.hom =
          Quiver.homOfEq (eTot.symm ⟨eObj w, eObj w, ψ.asIso.hom⟩).hom hl hl :=
        InducedCategory.hom_ext rfl
      refine ⟨eTot.symm ⟨eObj w, eObj w, ψ.asIso.hom⟩,
        ⟨φ₀, trivial, Quiver.Total.ext hl hl
          (by rw [hφ₀]; exact (Quiver.homOfEq_heq hl hl _).symm)⟩,
        eTot.apply_symm_apply _⟩
  have hblowG : IsContinuousIsotropyAt (BlowUp G E.left.anchor) zG :=
    (isContinuousIsotropyAt_blowUp_iff E.left.continuous_anchor
      E.isOpenMap_left_anchor E.surjective_left_anchor zG).mpr (hzG.symm ▸ hG)
  have hblowH : IsContinuousIsotropyAt (BlowUp H E.right.anchor) zH := by
    rw [isContinuousIsotropyAt_iff, ContinuousAt] at hblowG ⊢
    rw [(ClosedSubgroupSpace.isEmbedding_toChabautyCloseds
      (BlowUp G E.left.anchor)).tendsto_nhds_iff] at hblowG
    rw [(ClosedSubgroupSpace.isEmbedding_toChabautyCloseds
      (BlowUp H E.right.anchor)).tendsto_nhds_iff]
    have heObj_symm : eObj.symm zH = zG := eObj.injective (by simp [heObj_zG])
    have hblowG' : Tendsto (fun w ↦ (isotropyClosedSubgroup w).toChabautyCloseds)
        (𝓝 (eObj.symm zH)) (𝓝 (isotropyClosedSubgroup zG).toChabautyCloseds) := by
      rw [heObj_symm]; exact hblowG
    have h1 := (eC.continuous.tendsto _).comp (hblowG'.comp (eObj.symm.continuous.tendsto zH))
    rw [himg_iso zG, heObj_zG] at h1
    exact h1.congr fun w ↦ by
      dsimp only [Function.comp_apply]; rw [himg_iso, eObj.apply_symm_apply]
  rw [← hzH]
  exact (isContinuousIsotropyAt_blowUp_iff E.right.continuous_anchor
    E.isOpenMap_right_anchor E.surjective_right_anchor zH).mp hblowH

/-- **Proposition (`\label{prop-cts-iso}`, `main.tex:1101–1105, 1156–1173`)**: if `Z` is a
`(G, H)`-equivalence, then the isotropy of `G` is continuous at `r(z)` if and only if the
isotropy of `H` is continuous at `s(z)`. -/
theorem isContinuousIsotropyAt_iff_of_equivalence [T2Space G] [T2Space H] {Z : Type*}
    [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) (z : Z) :
    IsContinuousIsotropyAt G (E.left.anchor z) ↔ IsContinuousIsotropyAt H (E.right.anchor z) :=
  ⟨isContinuousIsotropyAt_mp_of_equivalence E z, isContinuousIsotropyAt_mp_of_equivalence E.symm z⟩

/-- **Corollary (`\label{cor-cts-iso}`, `main.tex:1175–1179`)**: if `G` and `H` are equivalent
groupoids, then `u ↦ G(u)` is continuous on `G^{(0)}` if and only if `v ↦ H(v)` is continuous on
`H^{(0)}`. -/
theorem continuous_isotropy_iff_of_equivalence [T2Space G] [T2Space H]
    (heq : EquivalentGroupoids G H) :
    Continuous (fun u : G ↦ isotropyClosedSubgroup u) ↔
      Continuous (fun v : H ↦ isotropyClosedSubgroup v) := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
  refine ⟨fun hG v ↦ ?_, fun hH u ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := E.surjective_right_anchor v
    exact (isContinuousIsotropyAt_iff_of_equivalence E z).mp (hG (E.left.anchor z))
  · obtain ⟨z, rfl⟩ := E.surjective_left_anchor u
    exact (isContinuousIsotropyAt_iff_of_equivalence E z).mpr (hH (E.right.anchor z))

end TwoGroupoidsEquiv

section IsoProper

variable {H : Type*} [Category H] [IsGroupoid H]
  [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)]

private def TopGroupoidIso.orbitRelHomeomorph (φ : TopGroupoidIso G H) :
    OrbitRel G ≃ₜ OrbitRel H where
  toFun r := ⟨(φ.objHomeomorph r.1.1, φ.objHomeomorph r.1.2), let ⟨a, ha⟩ := r.2
    ⟨φ.totalHomeomorph a, Prod.ext
      ((φ.objHomeomorph_left a).symm.trans (congrArg φ.objHomeomorph (Prod.mk.inj ha).1))
      ((φ.objHomeomorph_right a).symm.trans (congrArg φ.objHomeomorph (Prod.mk.inj ha).2))⟩⟩
  invFun r := ⟨(φ.symm.objHomeomorph r.1.1, φ.symm.objHomeomorph r.1.2), let ⟨b, hb⟩ := r.2
    ⟨φ.symm.totalHomeomorph b, Prod.ext
      ((φ.symm.objHomeomorph_left b).symm.trans (congrArg φ.symm.objHomeomorph (Prod.mk.inj hb).1))
      ((φ.symm.objHomeomorph_right b).symm.trans
        (congrArg φ.symm.objHomeomorph (Prod.mk.inj hb).2))⟩⟩
  left_inv r := Subtype.ext (Prod.ext (Functor.congr_obj φ.left_inv r.1.1)
    (Functor.congr_obj φ.left_inv r.1.2))
  right_inv r := Subtype.ext (Prod.ext (Functor.congr_obj φ.right_inv r.1.1)
    (Functor.congr_obj φ.right_inv r.1.2))
  continuous_toFun := continuous_induced_rng.mpr (by fun_prop)
  continuous_invFun := continuous_induced_rng.mpr (by fun_prop)

private def TopGroupoidIso.orbitRelActionPairHomeomorph (φ : TopGroupoidIso G H) :
    OrbitRelActionPair G ≃ₜ OrbitRelActionPair H where
  toFun q :=
    ⟨(φ.orbitRelHomeomorph q.1.1, φ.closedSubgroupHomeomorph q.1.2), congrArg φ.objHomeomorph q.2⟩
  invFun q := ⟨(φ.symm.orbitRelHomeomorph q.1.1, φ.symm.closedSubgroupHomeomorph q.1.2),
    congrArg φ.symm.objHomeomorph q.2⟩
  left_inv q := Subtype.ext (Prod.ext (φ.orbitRelHomeomorph.left_inv q.1.1)
    (φ.closedSubgroupHomeomorph.left_inv q.1.2))
  right_inv q := Subtype.ext (Prod.ext (φ.orbitRelHomeomorph.right_inv q.1.1)
    (φ.closedSubgroupHomeomorph.right_inv q.1.2))
  continuous_toFun := continuous_induced_rng.mpr
    ((φ.orbitRelHomeomorph.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (φ.closedSubgroupHomeomorph.continuous.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr
    ((φ.symm.orbitRelHomeomorph.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (φ.symm.closedSubgroupHomeomorph.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))

/-- Topological groupoid isomorphism preserves `IsProperModuloIsotropy`. -/
theorem TopGroupoidIso.isProperModuloIsotropy_iff [TauCeti.IsTopologicalGroupoid G]
    [TauCeti.IsTopologicalGroupoid H] [T2Space G] [T2Space H] (φ : TopGroupoidIso G H) :
    IsProperModuloIsotropy G ↔ IsProperModuloIsotropy H := by
  let pairHomeo := φ.orbitRelActionPairHomeomorph
  have hcomm : ∀ (habG : HasAbelianIsotropy G) (habH : HasAbelianIsotropy H)
      (q : OrbitRelActionPair G),
      φ.closedSubgroupHomeomorph (orbitRelAct habG q) = orbitRelAct habH (pairHomeo q) := by
    intro habG habH ⟨⟨⟨⟨v₁, u₁⟩, hr⟩, S⟩, hq⟩
    dsimp only at hq; subst u₁
    obtain ⟨⟨v₀, u₀, f⟩, ha⟩ := hr
    have hal : v₀ = v₁ := (Prod.mk.inj ha).1
    have har : u₀ = S.obj := (Prod.mk.inj ha).2
    subst u₀; subst v₁
    let q : OrbitRelActionPair G := ⟨⟨⟨⟨v₀, S.obj⟩, ⟨⟨v₀, S.obj, f⟩, ha⟩⟩, S⟩, rfl⟩
    have h1 := orbitRelAct_eq_of_arrow habG q ⟨v₀, S.obj, f⟩ rfl rfl
    have h2 := orbitRelAct_eq_of_arrow habH (pairHomeo q) (φ.totalHomeomorph ⟨v₀, S.obj, f⟩) rfl rfl
    apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
    change subgroupArrowSet (φ.objHomeomorph v₀)
      (Subgroup.map (φ.autIso v₀).toMonoidHom (orbitRelAct habG q).subgroup) =
      subgroupArrowSet (φ.objHomeomorph v₀) (orbitRelAct habH (pairHomeo q)).subgroup
    rw [h1, h2]; ext b; simp only [mem_subgroupArrowSet]
    have heq : ∀ h : Aut S.obj,
        φ.autIso v₀ (totalConjAutIso ⟨v₀, S.obj, f⟩ rfl rfl h) =
          totalConjAutIso (φ.totalHomeomorph ⟨v₀, S.obj, f⟩) rfl rfl (φ.autIso S.obj h) := by
      intro h; apply Aut.ext; apply Iso.ext
      have lhs_eq :
          (φ.autIso v₀ (totalConjAutIso ⟨v₀, S.obj, f⟩ rfl rfl h)).asIso.hom =
            φ.toFun.map f ≫ φ.toFun.map h.asIso.hom ≫ inv (φ.toFun.map f) := by
        change φ.toFun.map (totalConjAutIso ⟨v₀, S.obj, f⟩ rfl rfl h).asIso.hom = _
        rw [totalConjAutIso_hom]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp,
          Functor.map_inv]
      have rhs_eq :
          (totalConjAutIso (φ.toFun.toPrefunctor.mapTotal ⟨v₀, S.obj, f⟩) rfl rfl
            (φ.autIso S.obj h)).asIso.hom =
            φ.toFun.map f ≫ φ.toFun.map h.asIso.hom ≫ inv (φ.toFun.map f) := by
        let h' : Aut (φ.toFun.obj S.obj) := φ.autIso S.obj h
        change (totalConjAutIso ⟨φ.toFun.obj v₀, φ.toFun.obj S.obj, φ.toFun.map f⟩ rfl rfl
          h').asIso.hom = _
        rw [totalConjAutIso_hom]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
      exact lhs_eq.trans rhs_eq.symm
    refine ⟨fun ⟨_, hmem, hb⟩ ↦ ?_, fun ⟨_, hmem, hb⟩ ↦ ?_⟩
    · dsimp only [q] at hmem
      obtain ⟨_, ⟨h, hh, rfl⟩, rfl⟩ := Subgroup.mem_map.mp hmem
      refine ⟨_, Subgroup.mem_map.mpr ⟨φ.autIso S.obj h,
        Subgroup.mem_map.mpr ⟨(h : Aut q.1.2.obj), hh, rfl⟩, rfl⟩,
        hb.trans (congrArg (fun k : Aut (φ.objHomeomorph v₀) ↦
          (⟨φ.objHomeomorph v₀, φ.objHomeomorph v₀, k.asIso.hom⟩ : Quiver.Total H)) (heq h))⟩
    · dsimp only [q] at hmem
      obtain ⟨_, hmem', rfl⟩ := Subgroup.mem_map.mp hmem
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hmem'
      refine ⟨φ.autIso v₀ (totalConjAutIso ⟨v₀, S.obj, f⟩ rfl rfl (h : Aut q.1.2.obj)),
        Subgroup.mem_map.mpr ⟨totalConjAutIso ⟨v₀, S.obj, f⟩ rfl rfl (h : Aut q.1.2.obj),
          Subgroup.mem_map.mpr ⟨(h : Aut q.1.2.obj), hh, rfl⟩, rfl⟩,
        hb.trans (congrArg (fun k : Aut (φ.objHomeomorph v₀) ↦
          (⟨φ.objHomeomorph v₀, φ.objHomeomorph v₀, k.asIso.hom⟩ : Quiver.Total H))
          (heq h).symm)⟩
  refine ⟨fun ⟨habG, ht2G, hcontG⟩ ↦ ⟨φ.hasAbelianIsotropy_iff.mp habG,
      φ.orbitSpaceHomeomorph.t2Space, fun habH ↦ ?_⟩,
    fun ⟨habH, ht2H, hcontH⟩ ↦ ⟨φ.hasAbelianIsotropy_iff.mpr habH,
      φ.orbitSpaceHomeomorph.symm.t2Space, fun habG ↦ ?_⟩⟩
  · have hcomp : orbitRelAct habH =
        ⇑φ.closedSubgroupHomeomorph ∘ orbitRelAct habG ∘ ⇑pairHomeo.symm := funext fun q ↦ by
      rw [Function.comp_apply, Function.comp_apply, hcomm habG habH, pairHomeo.apply_symm_apply]
    rw [hcomp]
    exact φ.closedSubgroupHomeomorph.continuous.comp ((hcontG habG).comp pairHomeo.symm.continuous)
  · have hcomp : orbitRelAct habG =
        ⇑φ.closedSubgroupHomeomorph.symm ∘ orbitRelAct habH ∘ ⇑pairHomeo := funext fun q ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← hcomm habG habH,
        φ.closedSubgroupHomeomorph.symm_apply_apply]
    rw [hcomp]
    exact φ.closedSubgroupHomeomorph.symm.continuous.comp ((hcontH habH).comp pairHomeo.continuous)

private theorem isProperModuloIsotropy_mp_of_blowUp_iso [IsOpenGroupoid G] [IsOpenGroupoid H]
    [T2Space G] [T2Space H] (heq : EquivalentGroupoids G H) {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] {f : X → G} {g : Y → H}
    (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f)
    (hg_cont : Continuous g) (hg_open : IsOpenMap g) (hg_surj : Function.Surjective g)
    (φ : TopGroupoidIso (BlowUp G f) (BlowUp H g)) (hG : IsProperModuloIsotropy G) :
    IsProperModuloIsotropy H := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := InducedCategory.isTopologicalGroupoid_of_continuous hg_cont
  obtain ⟨habG, ht2G, hcontG⟩ := hG; have := ht2G
  have hpropHY : IsProperModuloIsotropy (BlowUp H g) := φ.isProperModuloIsotropy_iff.mp
    ⟨habG.blowUp f,
      (orbitSpaceHomeomorph (BlowUp.equivalence hf_cont hf_open hf_surj)).symm.t2Space,
      fun _ ↦ (continuous_orbitRelAct_iff_blowUp hf_cont hf_open hf_surj habG).mp (hcontG habG)⟩
  have := hpropHY.2.1
  exact ⟨(hasAbelianIsotropy_iff_of_equivalence heq).mp habG,
    (orbitSpaceHomeomorph (BlowUp.equivalence hg_cont hg_open hg_surj)).t2Space, fun habH' ↦
    (continuous_orbitRelAct_iff_blowUp hg_cont hg_open hg_surj habH').mpr
      (hpropHY.2.2 (habH'.blowUp g))⟩

/-- **Theorem (`\label{thm-proper-mod-iso}`, `main.tex:1211–1220`)**: if `G` and `H` are
equivalent locally compact Hausdorff groupoids with open range and source maps, then `G` is
proper modulo its isotropy if and only if `H` is proper modulo its isotropy. -/
theorem properModuloIsotropy_iff_of_equivalence [IsOpenGroupoid G] [IsOpenGroupoid H]
    [T2Space G] [T2Space H] (heq : EquivalentGroupoids G H) :
    IsProperModuloIsotropy G ↔ IsProperModuloIsotropy H := by
  obtain ⟨X, Y, tX, tY, lcX, t2X, lcY, t2Y, f, g, hf_cont, hf_open, hf_surj,
    hg_cont, hg_open, hg_surj, ⟨φ⟩⟩ := equivalentGroupoids_iff_exists_blowUp_iso.mp heq
  exact ⟨isProperModuloIsotropy_mp_of_blowUp_iso heq hf_cont hf_open hf_surj hg_cont hg_open
    hg_surj φ, isProperModuloIsotropy_mp_of_blowUp_iso heq.symm hg_cont hg_open hg_surj hf_cont
      hf_open hf_surj φ.symm⟩

end IsoProper

end ProperModIsotropy

/-! ### 3. Non-Vacuity Witness with Nontrivial Isotropy -/

section NonVacuityWitness

private lemma totalConjAutIso_id_of_abelian {G : Type*} [Category G] [IsGroupoid G]
    (hab : HasAbelianIsotropy G) {u : G} (b : Quiver.Total G) (hl : b.left = u) (hr : b.right = u)
    (h : Aut u) : (totalConjAutIso b hl hr).toMonoidHom h = h := by
  apply Aut.ext; apply Iso.ext
  change (totalConjAutIso b hl hr h).asIso.hom = h.asIso.hom
  rw [totalConjAutIso_hom]
  let g : Aut u := Aut.of (asIso (eqToHom hl.symm ≫ b.hom ≫ eqToHom hr))
  have hcomm := congrArg (fun k : Aut u ↦ k.asIso.hom) ((hab u).comm h g)
  simp only [Aut.mul_asIso, Iso.trans_hom] at hcomm
  change g.asIso.hom ≫ h.asIso.hom ≫ inv g.asIso.hom = h.asIso.hom
  calc g.asIso.hom ≫ h.asIso.hom ≫ inv g.asIso.hom
      = (g.asIso.hom ≫ h.asIso.hom) ≫ inv g.asIso.hom := (Category.assoc _ _ _).symm
    _ = (h.asIso.hom ≫ g.asIso.hom) ≫ inv g.asIso.hom := by rw [hcomm]
    _ = h.asIso.hom ≫ (g.asIso.hom ≫ inv g.asIso.hom) := Category.assoc _ _ _
    _ = h.asIso.hom := by simp

private theorem quotient_circle_top_isOpenGroupoid :
    IsOpenGroupoid (ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))) :=
  have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
    rw [Subgroup.coe_top]; exact isClosed_univ
  actionGroupoid_isOpenGroupoid Circle (Circle ⧸ (⊤ : Subgroup Circle))

private theorem quotient_circle_top_isProperModuloIsotropy :
    have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
      rw [Subgroup.coe_top]; exact isClosed_univ
    have := quotient_circle_top_isOpenGroupoid
    IsProperModuloIsotropy (ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))) := by
  have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
    rw [Subgroup.coe_top]; exact isClosed_univ
  have := quotient_circle_top_isOpenGroupoid
  let E₀ := ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))
  have : Subsingleton (Circle ⧸ (⊤ : Subgroup Circle)) := QuotientGroup.subsingleton_quotient_top
  have : Subsingleton E₀ :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle _).toEquiv.subsingleton
  have hab : HasAbelianIsotropy E₀ := fun u ↦ ⟨fun a b ↦ by
    apply Aut.ext; apply Iso.ext; apply Functor.Elements.Hom.ext
    rw [Aut.mul_asIso, Iso.trans_hom, Aut.mul_asIso, Iso.trans_hom,
      ActionCategory.comp_hom, ActionCategory.comp_hom]
    exact mul_comm (G := Circle) a.asIso.hom.hom b.asIso.hom.hom⟩
  have ht2_orb : T2Space (OrbitSpace E₀) := by
    have : Subsingleton (OrbitSpace E₀) := ⟨fun x y ↦
      Quotient.inductionOn₂ x y fun a b ↦ congrArg _ (Subsingleton.elim a b)⟩
    exact ⟨fun {x y} h ↦ False.elim (h (Subsingleton.elim x y))⟩
  refine ⟨hab, ht2_orb, fun hab' ↦ ?_⟩
  have heq : orbitRelAct hab' = (fun q : OrbitRelActionPair E₀ ↦ q.1.2) := by
    funext q
    obtain ⟨⟨⟨⟨v, u⟩, horb⟩, S⟩, hS⟩ := q
    dsimp only at hS
    have hvu : v = S.obj := Subsingleton.elim v S.obj
    have haux : ∀ (w : E₀) (S' : ClosedSubgroupSpace E₀) (hw : w = S'.obj)
        (b : Quiver.Total E₀) (hl : b.left = w) (hr : b.right = S'.obj),
        subgroupArrowSet w (Subgroup.map (totalConjAutIso b hl hr).toMonoidHom S'.subgroup) =
          subgroupArrowSet S'.obj S'.subgroup := by
      rintro w S' rfl b hl hr
      ext d; simp only [mem_subgroupArrowSet, Subgroup.mem_map]
      constructor
      · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        exact ⟨h, hh, by rw [totalConjAutIso_id_of_abelian hab' b hl hr h]⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h, ⟨h, hh, totalConjAutIso_id_of_abelian hab' b hl hr h⟩, rfl⟩
    apply ClosedSubgroupSpace.ext_of_toChabautyCloseds
    obtain ⟨b, hb⟩ := horb
    have hbl : b.left = v := (Prod.mk.inj hb).1
    have hbr : b.right = S.obj := (Prod.mk.inj hb).2.trans hS
    change subgroupArrowSet v (orbitRelAct hab' ⟨⟨⟨(v, u), ⟨b, hb⟩⟩, S⟩, hS⟩).subgroup =
      subgroupArrowSet S.obj S.subgroup
    rw [orbitRelAct_eq_of_arrow hab' _ b hbl hbr]
    exact haux v S hvu b hbl hbr
  rw [heq]
  exact continuous_snd.comp continuous_subtype_val

/-- Concrete non-degenerate `IsProperModuloIsotropy` witness with unit space `Circle` and
nontrivial abelian isotropy `Circle` at every unit, obtained as the blow-up of
`ActionCategory Circle (Circle ⧸ ⊤)` along `Circle → Circle ⧸ ⊤`. -/
theorem blowUp_quotientCircleTop_isProperModuloIsotropy :
    let E₀ := ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))
    let f : Circle → E₀ := fun _ ↦ (TauCeti.ActionGroupoid.objectHomeomorph Circle _).symm 1
    have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
      rw [Subgroup.coe_top]; exact isClosed_univ
    have := actionGroupoid_isOpenGroupoid Circle (Circle ⧸ (⊤ : Subgroup Circle))
    have hf_cont : Continuous f := continuous_const
    have hf_open : IsOpenMap f := fun U _ ↦ by
      have : Subsingleton (Circle ⧸ (⊤ : Subgroup Circle)) :=
        QuotientGroup.subsingleton_quotient_top
      have : Subsingleton E₀ :=
        (TauCeti.ActionGroupoid.objectHomeomorph Circle _).toEquiv.subsingleton
      rcases (f '' U).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]; exact isOpen_empty
      · have huniv : f '' U = Set.univ := Set.eq_univ_of_forall fun x ↦ by
          obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim x y]
        rw [huniv]; exact isOpen_univ
    have := BlowUp.isOpenGroupoid (G := E₀) hf_cont hf_open
    IsProperModuloIsotropy (BlowUp E₀ f) := by
  have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
    rw [Subgroup.coe_top]; exact isClosed_univ
  have := quotient_circle_top_isOpenGroupoid
  let E₀ := ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))
  let f : Circle → E₀ := fun _ ↦ (TauCeti.ActionGroupoid.objectHomeomorph Circle _).symm 1
  have hf_cont : Continuous f := continuous_const
  have : Subsingleton (Circle ⧸ (⊤ : Subgroup Circle)) := QuotientGroup.subsingleton_quotient_top
  have : Subsingleton E₀ :=
    (TauCeti.ActionGroupoid.objectHomeomorph Circle _).toEquiv.subsingleton
  have hf_open : IsOpenMap f := fun U _ ↦ by
    rcases (f '' U).eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; exact isOpen_empty
    · have huniv : f '' U = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim x y]
      rw [huniv]; exact isOpen_univ
  have hf_surj : Function.Surjective f := fun x ↦ ⟨1, Subsingleton.elim _ x⟩
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := E₀) hf_cont hf_open
  have heq : EquivalentGroupoids E₀ (BlowUp E₀ f) :=
    EquivalentGroupoids.symm ⟨BlowUp.EquivSpace E₀ f, inferInstance,
      ⟨BlowUp.equivalence hf_cont hf_open hf_surj⟩⟩
  exact (properModuloIsotropy_iff_of_equivalence heq).mp quotient_circle_top_isProperModuloIsotropy

end NonVacuityWitness

end Papers.arxiv_2203_15620

