module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bert Lindenhovius, Thomas Vetterlein, "A
   characterisation of orthomodular spaces by Sasaki maps", arXiv:2207.09148,
   https://arxiv.org/abs/2207.09148, DOI: https://doi.org/10.1007/s10773-022-05261-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09148.DaceyLattice
public import PaperLib.LinearAlgebra.SesquilinearForm.PironSoler

import Mathlib.Data.Finset.Card

/-!
# Covering Property, AC Lattices, and Orthomodular-Space Representation

Formalizes Sections 3.7–3.13 (and the Main Theorem* of Section 1) of Bert Lindenhovius and
Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki maps* (`arXiv:2207.09148`,
*Int J Theor Phys* 62, 59 (2023), DOI `10.1007/s10773-022-05261-0`):

- Basic elements (`IsBasic`), Wilce's covering criterion (`\label{lem:Wilce}`), and the converse
  construction of Sasaki maps from point-closed Dacey spaces with the covering property
  (`\label{lem:point closed Dacey with covering property implies Sasaki space}`).
- Join invariance `sasaki_join_closure_singleton` (`\label{lem:Sasaki-and-join-with-atom}`),
  AC-lattice equivalence (`\label{lem:Sasaki-is-AC}`,
  `\label{prop:Sasaki-maps-are-Sasaki-projections}`), and the projection formula
  `{φ_A(e)} = ({e} ⊔ Aᶜ) ⊓ A`.
- Unconditional rank-to-height bounds (`rank_le_height_top`, `four_le_height_top_of_four_le_rank`),
  finite-4 projective rank (`four_le_rank_projective_of_orthogonal_fin4`,
  `four_le_rank_projective_hilbertForm_fin4`), subspace Sasaki projection formula
  (`span_orthoProj_eq_sup_compl_inf`, `sasakiMap_eq_projSasakiMap`,
  `sasakiMap_apply_submodule_eq`), full bidirectional Theorem 3.12
  (`\label{thm:hermitian-space}`, `hermitian_space_closedSubspace_char`), Theorem 3.13 / Main
  Theorem* (`\label{thm:Sasaki-spaces-Orthomodular-spaces}`,
  `sasakiSpace_characterizes_orthomodularSpace`), finite-4 Hilbert realizations, and
  `CompleteGraph (Fin 4)` irreducibility sharpness.
-/

@[expose] public section

namespace Papers.arxiv_2207_09148

open MulOpposite Order Order.Orthoset OrthomodularSpace StarAlgebra TauCeti
open scoped Order.Orthoset

/-! ### Basic Elements, Wilce's Criterion, and Point-Closed AC Equivalence (Sec 3.7–3.11) -/

section CoveringAndAC

/-- An element of a bounded poset is *basic* if it is either `⊥` or an atom. -/
def IsBasic {L : Type*} [PartialOrder L] [BoundedOrder L] (x : L) : Prop := x = ⊥ ∨ IsAtom x

lemma isBasic_def {L : Type*} [PartialOrder L] [BoundedOrder L] (x : L) :
    IsBasic x = (x = ⊥ ∨ IsAtom x) := rfl

@[simp, grind =] lemma isBasic_iff {L : Type*} [PartialOrder L] [BoundedOrder L] {x : L} :
    IsBasic x ↔ x = ⊥ ∨ IsAtom x := Iff.rfl

lemma isBasic_bot {L : Type*} [PartialOrder L] [BoundedOrder L] : IsBasic (⊥ : L) := Or.inl rfl

lemma isBasic_of_isAtom {L : Type*} [PartialOrder L] [BoundedOrder L] {a : L} (ha : IsAtom a) :
    IsBasic a := Or.inr ha

/-- **Lemma 3.7 (Wilce's covering criterion)**: an orthomodular lattice `L` has the covering
property if and only if every Sasaki projection maps basic elements (`⊥` or atoms) to basic
elements. -/
theorem wilce_covering_criterion (L : Type*) [ComplOrthomodularLattice L] :
    HasCoveringProperty L ↔ ∀ x a : L, IsBasic a → IsBasic (Ortholattice.sasakiProj x a) := by
  refine ⟨fun hcov x a ha ↦ ?_, fun hbasic ↦ ⟨fun x a ha hax ↦ ?_⟩⟩
  · rcases ha with rfl | ha
    · simp
    · by_cases hax : a ≤ xᶜ
      · rw [sasakiProj_eq_bot_iff.mpr hax]; exact isBasic_bot
      · refine Or.inr ⟨mt sasakiProj_eq_bot_iff.mp hax, fun z hz_lt ↦ ?_⟩
        have hcov' : xᶜ ⋖ xᶜ ⊔ a := hcov.covBy_sup_of_isAtom_not_le ha hax
        have hsup : xᶜ ⊔ a = xᶜ ⊔ Ortholattice.sasakiProj x a := by
          simpa only [Ortholattice.sasakiProj_def, Ortholattice.compl_compl, inf_comm] using
            ComplOrthomodularLattice.orthomodular (le_sup_left : xᶜ ≤ xᶜ ⊔ a)
        have hcx : ∀ w : L, w ≤ x → x ⊓ (xᶜ ⊔ w) = w := fun w hw ↦ by
          rw [Ortholattice.inf_sup_eq_of_commutes (Ortholattice.Commutes.refl x).compl_right
            (Ortholattice.Commutes.of_le hw).symm, Ortholattice.inf_compl_eq_bot, bot_sup_eq,
            inf_eq_right.mpr hw]
        by_contra hzbot
        have hle_sup : xᶜ ⊔ z ≤ xᶜ ⊔ a := hsup ▸ sup_le_sup_left hz_lt.le xᶜ
        have hxcz_eq : xᶜ ⊔ z = xᶜ ⊔ Ortholattice.sasakiProj x a := by
          rcases hcov'.eq_or_eq le_sup_left hle_sup with hbot | htop
          · exact absurd (eq_bot_iff.mpr ((le_inf (hz_lt.le.trans (Ortholattice.sasakiProj_le x a))
              (le_sup_right.trans hbot.le)).trans (Ortholattice.inf_compl_eq_bot x).le)) hzbot
          · rwa [hsup] at htop
        have hzx : z ≤ x := hz_lt.le.trans (Ortholattice.sasakiProj_le x a)
        exact hz_lt.ne <| calc z = x ⊓ (xᶜ ⊔ z) := (hcx z hzx).symm
          _ = x ⊓ (xᶜ ⊔ Ortholattice.sasakiProj x a) := by rw [hxcz_eq]
          _ = Ortholattice.sasakiProj x a :=
              hcx (Ortholattice.sasakiProj x a) (Ortholattice.sasakiProj_le x a)
  · let y := Ortholattice.sasakiProj xᶜ a
    have hyne : y ≠ ⊥ := mt sasakiProj_eq_bot_iff.mp
      (by simpa only [Ortholattice.compl_compl] using hax)
    have hyatom : IsAtom y := (hbasic xᶜ a (isBasic_of_isAtom ha)).resolve_left hyne
    have hsup : x ⊔ a = x ⊔ y := by
      simpa only [y, Ortholattice.sasakiProj_def, Ortholattice.compl_compl, inf_comm] using
        ComplOrthomodularLattice.orthomodular (le_sup_left : x ≤ x ⊔ a)
    rw [hsup]
    refine ⟨(le_sup_left : x ≤ x ⊔ y).lt_of_ne fun heq ↦ hyne ?_, fun c hxc hcy ↦ ?_⟩
    · exact eq_bot_iff.mpr ((le_inf (le_sup_right.trans heq.symm.le)
        (Ortholattice.sasakiProj_le xᶜ a)).trans (Ortholattice.inf_compl_eq_bot x).le)
    · have hxc_proj : xᶜ ⊓ (x ⊔ y) = y := by
        rw [Ortholattice.inf_sup_eq_of_commutes (Ortholattice.Commutes.refl x).symm.compl_left
          (Ortholattice.Commutes.of_le (Ortholattice.sasakiProj_le xᶜ a)).symm,
          Ortholattice.compl_inf_eq_bot, bot_sup_eq,
          inf_eq_right.mpr (Ortholattice.sasakiProj_le xᶜ a)]
      have hcy_le : c ⊓ xᶜ ≤ y := by rw [← hxc_proj, inf_comm c xᶜ]; exact inf_le_inf_left xᶜ hcy.le
      rcases hyatom.le_iff.mp hcy_le with hcbot | hcyeq
      · exact hxc.ne' (by rw [ComplOrthomodularLattice.orthomodular hxc.le, hcbot, sup_bot_eq])
      · exact hcy.ne (by rw [ComplOrthomodularLattice.orthomodular hxc.le, hcyeq])

/-- Lemma 3.8: any point-closed Dacey space whose orthoclosed lattice has the covering property is
a Sasaki space. -/
theorem pointClosed_dacey_covering_isSasakiSpace {X : Type*} [Orthoset X]
    (hpc : IsPointClosed X) (hD : IsDaceySpace X) (hcov : HasCoveringProperty (OrthoClosed X)) :
    IsSasakiSpace X := by
  let _inst : ComplOrthomodularLattice (OrthoClosed X) :=
    (IsDaceySpace.toCompleteOrthomodularLattice hD).toComplOrthomodularLattice
  intro A
  have hbasic : ∀ e : NonPerp A,
      IsAtom (Ortholattice.sasakiProj A (singletonClosed hpc e.1)) := fun e ↦ by
    have hb : IsBasic (Ortholattice.sasakiProj A (singletonClosed hpc e.1)) :=
      (wilce_covering_criterion (OrthoClosed X)).mp hcov A (singletonClosed hpc e.1)
        (isBasic_of_isAtom (isAtom_singletonClosed hpc e.1))
    refine hb.resolve_left fun hbot ↦ e.2 ?_
    rwa [sasakiProj_eq_bot_iff, singletonClosed_le_iff] at hbot
  let φ : NonPerp A → A := fun e ↦
    ⟨((isAtom_orthoClosed_iff hpc).mp (hbasic e)).choose, by
      have heq := ((isAtom_orthoClosed_iff hpc).mp (hbasic e)).choose_spec
      rw [← singletonClosed_le_iff hpc, ← heq]
      exact Ortholattice.sasakiProj_le A (singletonClosed hpc e.1)⟩
  have hφ_eq : ∀ e : NonPerp A,
      singletonClosed hpc (φ e : X) = Ortholattice.sasakiProj A (singletonClosed hpc e.1) :=
    fun e ↦ ((isAtom_orthoClosed_iff hpc).mp (hbasic e)).choose_spec.symm
  refine ⟨φ, ⟨fun e he ↦ singletonClosed_injective hpc ?_, fun e f ↦ ?_⟩⟩
  · rw [hφ_eq, sasakiProj_eq_of_le ((singletonClosed_le_iff hpc).mpr he)]
  · have hstep : ∀ u v : NonPerp A,
        (φ u : X) ⊥ₒ (v : X) ↔
          Ortholattice.sasakiProj A (singletonClosed hpc u.1) ≤ (singletonClosed hpc v.1)ᶜ :=
      fun u v ↦ by
        rw [← hφ_eq u, singletonClosed_le_iff hpc, OrthoClosed.mem_compl_iff]
        exact ⟨fun huv _ hz ↦ (mem_singletonClosed_iff hpc v.1 _).mp hz ▸ huv, fun h ↦ h v.1 rfl⟩
    rw [hstep e f, sasakiProj_le_compl_iff, Ortholattice.le_compl_iff_le_compl, ← hstep f e,
      Orthoset.perp_comm]

/-- Lemma 3.9: in any orthoset `X`, if `A : OrthoClosed X`, `e ∉ A`, and `φ` is a Sasaki map to
`Aᶜ`, then `A ⊔ closure {e} = A ⊔ closure {φ e}`. -/
theorem sasaki_join_closure_singleton {X : Type*} [Orthoset X]
    {A : OrthoClosed X} {φ : NonPerp (Aᶜ : OrthoClosed X) → ↥(Aᶜ : OrthoClosed X)}
    (hφ : IsSasakiMap (Aᶜ : OrthoClosed X) φ) {e : X} (he : e ∉ A) :
    A ⊔ closure {e} = A ⊔ closure {(φ ⟨e, by simpa only [mem_nonPerp_iff,
      Ortholattice.compl_compl] using he⟩ : X)} := by
  have henp : e ∈ NonPerp (Aᶜ : OrthoClosed X) := by
    simpa only [mem_nonPerp_iff, Ortholattice.compl_compl] using he
  have hperp_eq : perpSet ((A : Set X) ∪ {e}) =
      perpSet ((A : Set X) ∪ {(φ ⟨e, henp⟩ : X)}) := by
    ext x; simp only [perpSet_union, Set.mem_inter_iff, mem_perpSet_iff, Set.mem_singleton_iff,
      forall_eq]; refine and_congr_right fun hxA ↦ ?_
    have hxAc : x ∈ (Aᶜ : OrthoClosed X) := hxA
    have hxnp : x ∈ NonPerp (Aᶜ : OrthoClosed X) := mem_nonPerp_of_mem hxAc
    have heq : (φ ⟨x, hxnp⟩ : X) = x := hφ.apply_of_mem hxAc
    exact ⟨fun hxe ↦ (hφ.perp_iff ⟨x, hxnp⟩ ⟨e, henp⟩).mp (by rwa [heq]),
      fun hxp ↦ by rw [← heq]; exact (hφ.perp_iff ⟨x, hxnp⟩ ⟨e, henp⟩).mpr hxp⟩
  calc A ⊔ closure {e} = closure (A : Set X) ⊔ closure {e} := by rw [closure_coe A]
    _ = closure ((A : Set X) ∪ {e}) := (closure_union (A : Set X) {e}).symm
    _ = (perpClosed ((A : Set X) ∪ {e}))ᶜ := by
        rw [perpClosed_eq_compl_closure, Ortholattice.compl_compl]
    _ = (perpClosed ((A : Set X) ∪ {(φ ⟨e, henp⟩ : X)}))ᶜ :=
        congrArg Compl.compl (SetLike.coe_injective hperp_eq)
    _ = closure ((A : Set X) ∪ {(φ ⟨e, henp⟩ : X)}) := by
        rw [perpClosed_eq_compl_closure, Ortholattice.compl_compl]
    _ = closure (A : Set X) ⊔ closure {(φ ⟨e, henp⟩ : X)} := closure_union _ _
    _ = A ⊔ closure {(φ ⟨e, henp⟩ : X)} := by rw [closure_coe A]

/-- Lemma 3.10: if `X` is a point-closed Sasaki space, then `OrthoClosed X` is an AC lattice. -/
theorem pointClosed_sasakiSpace_isAC {X : Type*} [Orthoset X]
    (hpc : IsPointClosed X) (hX : IsSasakiSpace X) : IsACLattice (OrthoClosed X) := by
  let _inst : IsAtomistic (OrthoClosed X) := isAtomistic_orthoClosed hpc
  let _oml : CompleteOrthomodularLattice (OrthoClosed X) :=
    IsDaceySpace.toCompleteOrthomodularLattice (sasakiSpace_isDaceySpace hX)
  have hcov : HasCoveringProperty (OrthoClosed X) := ⟨fun A a ha ha_not_le ↦ by
    obtain ⟨e, rfl⟩ := (isAtom_orthoClosed_iff hpc).mp ha
    have he : e ∉ A := by rwa [singletonClosed_le_iff] at ha_not_le
    obtain ⟨φ, hφ⟩ := hX (Aᶜ : OrthoClosed X)
    have henp : e ∈ NonPerp (Aᶜ : OrthoClosed X) := by
      simpa only [mem_nonPerp_iff, Ortholattice.compl_compl] using he
    let b : OrthoClosed X := singletonClosed hpc (φ ⟨e, henp⟩ : X)
    have hsup : A ⊔ singletonClosed hpc e = A ⊔ b := by
      dsimp only [b]; rw [singletonClosed_eq_closure, singletonClosed_eq_closure]
      exact sasaki_join_closure_singleton hφ he
    have hb_atom : IsAtom b := isAtom_singletonClosed hpc _
    have hb_le_Ac : b ≤ Aᶜ := (singletonClosed_le_iff hpc).mpr (φ ⟨e, henp⟩).2
    have hb_not_le : ¬ b ≤ A := fun hle ↦
      not_perp_self _ ((φ ⟨e, henp⟩).2 _ ((singletonClosed_le_iff hpc).mp hle))
    rw [hsup]
    refine ⟨(le_sup_left : A ≤ A ⊔ b).lt_of_ne fun hEq ↦
      hb_not_le (le_sup_right.trans hEq.symm.le), fun C hAC hCb ↦ ?_⟩
    have hC_proj : Aᶜ ⊓ C ≤ b := by
      have heq : Aᶜ ⊓ (A ⊔ b) = b := by
        rw [Ortholattice.inf_sup_eq_of_commutes (Ortholattice.Commutes.refl A).symm.compl_left
          (Ortholattice.Commutes.of_le hb_le_Ac).symm, Ortholattice.compl_inf_eq_bot, bot_sup_eq,
          inf_eq_right.mpr hb_le_Ac]
      rw [← heq]; exact inf_le_inf_left Aᶜ hCb.le
    rcases hb_atom.le_iff.mp hC_proj with hcbot | hcb
    · exact hAC.ne' (by
        calc C = A ⊔ (C ⊓ Aᶜ) := ComplOrthomodularLattice.orthomodular hAC.le
          _ = A ⊔ (Aᶜ ⊓ C) := by rw [inf_comm]
          _ = A ⊔ ⊥ := by rw [hcbot]
          _ = A := sup_bot_eq A)
    · exact hCb.ne (by
        calc C = A ⊔ (C ⊓ Aᶜ) := ComplOrthomodularLattice.orthomodular hAC.le
          _ = A ⊔ (Aᶜ ⊓ C) := by rw [inf_comm]
          _ = A ⊔ b := by rw [hcb])⟩
  exact ⟨⟩

/-- Uniqueness / Sasaki-projection formula on point-closed Dacey spaces: every Sasaki map `φ` to
`A` maps singletons via `{φ e} = ({e} ⊔ Aᶜ) ⊓ A`. -/
theorem singletonClosed_sasakiMap_eq_sasakiProj {X : Type*} [Orthoset X] (hpc : IsPointClosed X)
    (hD : IsDaceySpace X) {A : OrthoClosed X} {φ : NonPerp A → A} (hφ : IsSasakiMap A φ)
    (e : NonPerp A) :
    singletonClosed hpc (φ e : X) = (singletonClosed hpc (e : X) ⊔ Aᶜ) ⊓ A := by
  let _oml : CompleteOrthomodularLattice (OrthoClosed X) :=
    IsDaceySpace.toCompleteOrthomodularLattice hD
  let Acc : OrthoClosed X := (Aᶜ : OrthoClosed X)ᶜ
  have hAcc : Acc = A := Ortholattice.compl_compl A
  have hmemA : ∀ u : NonPerp Acc, (u : X) ∈ NonPerp A := fun u ↦ by
    have hu := u.2; rw [mem_nonPerp_iff, show (Accᶜ : OrthoClosed X) = Aᶜ by rw [hAcc]] at hu
    exact hu
  let ψ : NonPerp Acc → ↥Acc := fun u ↦ ⟨(φ ⟨u.1, hmemA u⟩ : X),
    Eq.mpr (congrArg (fun S : OrthoClosed X ↦ (φ ⟨u.1, hmemA u⟩ : X) ∈ S) hAcc)
      (φ ⟨u.1, hmemA u⟩).2⟩
  have hψ : IsSasakiMap Acc ψ := ⟨fun u hu ↦ hφ.apply_of_mem
    (Eq.mp (congrArg (fun S : OrthoClosed X ↦ (u : X) ∈ S) hAcc) hu),
    fun u v ↦ hφ.perp_iff ⟨u.1, hmemA u⟩ ⟨v.1, hmemA v⟩⟩
  have hjoin : Aᶜ ⊔ singletonClosed hpc (e : X) = Aᶜ ⊔ singletonClosed hpc (φ e : X) := by
    have hcl := sasaki_join_closure_singleton hψ e.2
    dsimp only [ψ] at hcl; simpa only [singletonClosed_eq_closure] using hcl
  have hle : singletonClosed hpc (φ e : X) ≤ A := (singletonClosed_le_iff hpc).mpr (φ e).2
  rw [sup_comm, hjoin, inf_comm, Ortholattice.inf_sup_eq_of_commutes
    (Ortholattice.Commutes.refl A).compl_right (Ortholattice.Commutes.of_le hle).symm,
    Ortholattice.inf_compl_eq_bot, bot_sup_eq, inf_eq_right.mpr hle]

/-- **Proposition 3.11**: a point-closed orthoset `X` is a Sasaki space if and only if it is a
Dacey space with an AC orthoclosed lattice `OrthoClosed X`, in which case every Sasaki map `φ` to
`A` satisfies `{φ e} = ({e} ⊔ Aᶜ) ⊓ A`. -/
theorem pointClosed_sasaki_iff_dacey_ac_and_proj {X : Type*} [Orthoset X]
    (hpc : IsPointClosed X) :
    (IsSasakiSpace X ↔ IsDaceySpace X ∧ IsACLattice (OrthoClosed X)) ∧
    (IsSasakiSpace X → ∀ (A : OrthoClosed X) (φ : NonPerp A → A), IsSasakiMap A φ →
      ∀ e : NonPerp A, singletonClosed hpc (φ e : X) = (singletonClosed hpc (e : X) ⊔ Aᶜ) ⊓ A) :=
  ⟨⟨fun hX ↦ ⟨sasakiSpace_isDaceySpace hX, pointClosed_sasakiSpace_isAC hpc hX⟩,
    fun ⟨hD, hAC⟩ ↦ pointClosed_dacey_covering_isSasakiSpace hpc hD hAC.toHasCoveringProperty⟩,
   fun hX _ _ hφ e ↦
     singletonClosed_sasakiMap_eq_sasakiProj hpc (sasakiSpace_isDaceySpace hX) hφ e⟩

end CoveringAndAC

/-! ### Rank-to-Height Bounds, Projection Formulas, and Main Reduction (Sec 3.12–3.13) -/

section HermitianAndSasakiReduction

/-- The rank of an orthoset is at most the height of `⊤` in `OrthoClosed X`. -/
theorem rank_le_height_top {X : Type*} [Orthoset X] :
    Order.Orthoset.rank X ≤ Order.height (⊤ : OrthoClosed X) := by
  classical
  refine iSup₂_le fun s hs ↦ ?_
  let f := s.equivFin.symm
  let c : ℕ → OrthoClosed X := fun k ↦
    closure ((Finset.univ.filter fun j : Fin s.card ↦ j.1 < k).image fun j ↦ (f j : X))
  have hcmono : ∀ {a b : ℕ}, a ≤ b → c a ≤ c b := fun hab ↦ closure_mono <|
    Finset.coe_subset.mpr fun x hx ↦ by
      rw [Finset.mem_image] at hx ⊢; obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hab⟩, rfl⟩
  have hcmem : ∀ k : Fin s.card, (f k : X) ∈ c (k.1 + 1) := fun k ↦
    subset_closure _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩, rfl⟩))
  have hcnotmem : ∀ k : Fin s.card, (f k : X) ∉ c k.1 := fun k hkmem ↦ by
    have hperp : (f k : X) ∈ perpSet
        ((Finset.univ.filter fun j : Fin s.card ↦ j.1 < k.1).image fun j ↦ (f j : X)) := by
      rintro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨j, hj, rfl⟩ := hx
      have hne : (f k : X) ≠ (f j : X) := fun heq ↦ by
        have hkj := s.equivFin.symm.injective (Subtype.ext heq)
        exact Nat.lt_irrefl _ (hkj ▸ (Finset.mem_filter.mp hj).2)
      exact hs (f k).2 (f j).2 hne
    dsimp only [c] at hkmem; rw [← SetLike.mem_coe, coe_closure] at hkmem
    exact not_perp_self (f k : X) (hkmem _ hperp)
  let p : LTSeries (OrthoClosed X) :=
    { length := s.card, toFun := fun i ↦ c i.1
      step := fun i ↦ (hcmono (Nat.le_succ i.1)).lt_of_ne fun heq ↦ hcnotmem i (heq ▸ hcmem i) }
  simpa [p] using le_trans (Order.length_le_height_last (p := p))
    (Order.height_mono (le_top : p.last ≤ ⊤))

/-- Any orthoset of rank at least `4` has orthoclosed lattice of height at least `4`. -/
theorem four_le_height_top_of_four_le_rank {X : Type*} [Orthoset X]
    (hr : 4 ≤ Order.Orthoset.rank X) : 4 ≤ Order.height (⊤ : OrthoClosed X) :=
  hr.trans rank_le_height_top

/-- Four nonzero pairwise orthogonal vectors in `H` certify `4 ≤ rank (Projective h han)`. -/
theorem four_le_rank_projective_of_orthogonal_fin4 {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (v : Fin 4 → H) (hne : ∀ i, v i ≠ 0) (horth : Pairwise fun i j ↦ h (v i) (v j) = 0) :
    (4 : ℕ∞) ≤ Order.Orthoset.rank (Projective h han) := by
  classical
  have hinj : Function.Injective (fun i : Fin 4 ↦ Projective.mk h han (v i) (hne i)) :=
    fun i j hEq ↦ by
      by_contra hij
      dsimp only at hEq
      have h0 := (Projective.perp_mk_iff (h := h) (han := han) (hne i) (hne j)).mpr (horth hij)
      rw [hEq] at h0; exact not_perp_self _ h0
  let s : Finset (Projective h han) :=
    (Finset.univ : Finset (Fin 4)).image (fun i ↦ Projective.mk h han (v i) (hne i))
  refine coe_nat_le_rank_iff.mpr
    ⟨s, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], fun _ hp _ hq hpq ↦ ?_⟩
  simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
  obtain ⟨i, rfl⟩ := hp; obtain ⟨j, rfl⟩ := hq
  rw [Projective.perp_mk_iff]; exact horth fun hEq ↦ hpq (by rw [hEq])

/-- On `ι = Fin 4`, `Projective (hilbertForm k (Fin 4)) ...` has rank at least `4`. -/
theorem four_le_rank_projective_hilbertForm_fin4 (k : RealDivKind) :
    (4 : ℕ∞) ≤ Order.Orthoset.rank
      (Projective (hilbertForm k (Fin 4)) (hilbertForm_isAnisotropic k (Fin 4))) :=
  four_le_rank_projective_of_orthogonal_fin4 (hilbertForm_isAnisotropic k (Fin 4))
    (fun i : Fin 4 ↦ lp.single 2 i (1 : k.Carrier)) (single_one_ne_zero k)
    (hilbertForm_single_one_pairwise k).1

/-- Characterization of orthomodularity of `(K, H, h)` via `IsDaceySpace (Projective h han)`. -/
theorem isDaceySpace_projective_iff_isOrthomodular {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] (h : StarHermitianForm K H) (han : IsAnisotropic h) :
    IsDaceySpace (Projective h han) ↔ IsOrthomodular h := by
  let e := Projective.closedSubspaceOrderIsoOrthoClosed h han
  refine ⟨fun hD ↦ (ClosedSubspace.completeOrthomodularLattice_iff_isOrthomodular h han).mp
    fun M N hMN ↦ @OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso _
      (IsDaceySpace.toCompleteOrthomodularLattice hD).toComplOrthomodularLattice _ _ e _ _ hMN,
    fun hom A B hAB ↦ @OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso _
      (IsOrthomodular.toCompleteOrthomodularLattice hom).toComplOrthomodularLattice _ _
      e.symm _ _ hAB⟩

/-- **Sasaki-projection linear formula**: in an orthomodular space, for any closed subspace `M` and
`x : H`, `((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule = Kᵐᵒᵖ ∙ hom.orthoProj M x`. -/
theorem span_orthoProj_eq_sup_compl_inf {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic) (x : H) :
    ((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule = Kᵐᵒᵖ ∙ hom.orthoProj M x := by
  refine le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨?_, hom.orthoProj_mem M x⟩))
  · rintro _ ⟨hzsup, hzM⟩
    obtain ⟨_, huspan, w, hwMc, rfl⟩ := Submodule.mem_sup.mp hzsup
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp huspan
    have hproj := hom.orthoProj_apply_of_mem M hzM
    rw [map_add, map_smul, hom.orthoProj_apply_of_mem_compl M hwMc, add_zero] at hproj
    rw [← hproj]; exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  · rw [← sub_sub_cancel x (hom.orthoProj M x)]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (hom.sub_orthoProj_mem_compl M x))

/-- Every Sasaki map `φ` on `Projective h hom.isAnisotropic` equals `projSasakiMap hom A`. -/
theorem sasakiMap_eq_projSasakiMap {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    {A : OrthoClosed (Projective h hom.isAnisotropic)} {φ : NonPerp A → A}
    (hφ : IsSasakiMap A φ) (p : NonPerp A) : φ p = projSasakiMap hom A p := by
  have hpc := Projective.isPointClosed_projective h hom.isAnisotropic
  have hD := (isDaceySpace_projective_iff_isOrthomodular h hom.isAnisotropic).mpr hom
  have hs1 := singletonClosed_sasakiMap_eq_sasakiProj hpc hD hφ p
  have hs2 := singletonClosed_sasakiMap_eq_sasakiProj hpc hD (isSasakiMap_projSasakiMap hom A) p
  exact Subtype.ext (singletonClosed_injective hpc (hs1.trans hs2.symm))

private lemma sasakiMap_apply_submodule_aux {K H : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic)
    {B : OrthoClosed (Projective h hom.isAnisotropic)}
    (hBM : Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic M = B)
    (ψ : NonPerp B → B) (hψ : IsSasakiMap B ψ) (q : NonPerp B) {x : H} (hx : x ≠ 0)
    (hqx : q.1 = Projective.mk h hom.isAnisotropic x hx) :
    x ∉ Mᶜ ∧ (ψ q : Projective h hom.isAnisotropic).pt.submodule =
      ((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule := by
  subst hBM
  have hxnp : x ∉ Mᶜ := fun hmem ↦ q.2 <| by
    rw [hqx, ← (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).map_compl M]
    exact (Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff
      h hom.isAnisotropic (Mᶜ) x hx).mpr hmem
  have hproj_ne : hom.orthoProj M x ≠ 0 := fun h0 ↦ hxnp ((hom.orthoProj_eq_zero_iff M).mp h0)
  have hq_mk : q = ⟨Projective.mk h hom.isAnisotropic x hx, by
      rw [mem_nonPerp_iff,
        ← (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).map_compl M]
      exact mt (Projective.mk_mem_closedSubspaceOrderIsoOrthoClosed_iff
        h hom.isAnisotropic (Mᶜ) x hx).mp hxnp⟩ := Subtype.ext hqx
  have hsub : (ψ q : Projective h hom.isAnisotropic) =
      Projective.mk h hom.isAnisotropic (hom.orthoProj M x) hproj_ne := by
    rw [sasakiMap_eq_projSasakiMap hom hψ q]
    simpa only [hq_mk] using projSasakiMap_mk hom M hx hxnp
  refine ⟨hxnp, ?_⟩
  rw [hsub, Projective.submodule_mk, span_orthoProj_eq_sup_compl_inf hom M x]

/-- Under any orthoset isomorphism `e : X ≃⊥ₒ Projective h hom.isAnisotropic`, every Sasaki map
`φ` to `A : OrthoClosed X` realizes `((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule`. -/
theorem sasakiMap_apply_submodule_eq {K H X : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    [Orthoset X] (e : X ≃⊥ₒ Projective h hom.isAnisotropic)
    (A : OrthoClosed X) (φ : NonPerp A → A) (hφ : IsSasakiMap A φ)
    (p : NonPerp A) {x : H} (hx : x ≠ 0)
    (hx_eq : e p.1 = Projective.mk h hom.isAnisotropic x hx) :
    let M : ClosedSubspace h hom.isAnisotropic :=
      (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm
        (OrthoClosed.congr e A)
    x ∉ Mᶜ ∧ (e (φ p : X)).pt.submodule =
      ((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule := by
  intro M
  let iso := Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic
  have hBM : iso M = OrthoClosed.congr e A := iso.apply_symm_apply (OrthoClosed.congr e A)
  have hpB : e p.1 ∈ NonPerp (OrthoClosed.congr e A) := by
    rw [mem_nonPerp_congr_iff e, e.symm_apply_apply]; exact p.2
  have hmap := sasakiMap_apply_submodule_aux hom M hBM (mapSasakiMap e φ)
    (isSasakiMap_mapSasakiMap e hφ) ⟨e p.1, hpB⟩ hx hx_eq
  have hval : ((mapSasakiMap e φ ⟨e p.1, hpB⟩ : OrthoClosed.congr e A) :
      Projective h hom.isAnisotropic) = e (φ p : X) := by
    change e (φ ⟨e.symm (e p.1), _⟩ : X) = e (φ p : X)
    exact congrArg (fun q : NonPerp A ↦ e (φ q : X)) (Subtype.ext (e.symm_apply_apply p.1))
  rwa [hval] at hmap

/-- Forward direction of Theorem 3.12 (Maeda–Maeda): for any orthomodular space `(K, H, h)`,
`ClosedSubspace h hom.isAnisotropic` is a complete, product-irreducible, AC, orthomodular
lattice. -/
theorem orthomodularSpace_closedSubspace_is_complete_irreducible_ac_oml
    {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    {h : StarHermitianForm K H} (hom : IsOrthomodular h) :
    IsACLattice (ClosedSubspace h hom.isAnisotropic) ∧
    IsProductIrreducible (ClosedSubspace h hom.isAnisotropic) ∧
    (∀ ⦃M N : ClosedSubspace h hom.isAnisotropic⦄, M ≤ N → N = M ⊔ (N ⊓ Mᶜ)) :=
  ⟨ClosedSubspace.isACLattice h hom.isAnisotropic,
    Projective.isProductIrreducible_closedSubspace h hom.isAnisotropic,
    fun _ _ hMN ↦ (IsOrthomodular.toCompleteOrthomodularLattice hom).orthomodular hMN⟩

/-- Unconditional lattice-theoretic reduction for Theorem 3.13: every irreducible, point-closed
Sasaki space `X` of rank `≥ 4` yields a complete, product-irreducible, AC, orthomodular lattice
`OrthoClosed X` of height `≥ 4`, and `X ≃⊥ₒ Projective h han` reduces to
`OrthoClosed X ≃ₒ⊥ ClosedSubspace h han`. -/
theorem sasakiSpace_rank4_lattice_reduction {X : Type*} [Orthoset X]
    (hirr : IsIrreducible X) (hpc : IsPointClosed X) (hS : IsSasakiSpace X)
    (hrank : 4 ≤ Order.Orthoset.rank X) :
    IsDaceySpace X ∧
    IsACLattice (OrthoClosed X) ∧
    IsProductIrreducible (OrthoClosed X) ∧
    4 ≤ Order.height (⊤ : OrthoClosed X) ∧
    (∀ {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
      (h : StarHermitianForm K H) (han : IsAnisotropic h),
      Nonempty (X ≃⊥ₒ Projective h han) ↔ Nonempty (OrthoClosed X ≃ₒ⊥ ClosedSubspace h han)) := by
  refine ⟨sasakiSpace_isDaceySpace hS, pointClosed_sasakiSpace_isAC hpc hS,
    isProductIrreducible_orthoClosed_of_isPointClosed hpc hirr,
    four_le_height_top_of_four_le_rank hrank, fun {K H} _ _ _ _ h han ↦ ?_⟩
  rw [orthoEquiv_iff_orthoClosed_orthoLatticeIso hpc (Projective.isPointClosed_projective h han)]
  let e := Projective.closedSubspaceOrderIsoOrthoClosed h han
  exact ⟨fun ⟨iso⟩ ↦ ⟨iso.trans e.symm⟩, fun ⟨iso⟩ ↦ ⟨iso.trans e⟩⟩

/-- Subspace Sasaki projection formula in Theorem 3.13. -/
theorem sasakiSpace_subspace_proj_formula {K H X : Type*} [DivisionRing K] [StarRing K]
    [AddCommGroup H] [Module Kᵐᵒᵖ H] {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    [Orthoset X] (e : X ≃⊥ₒ Projective h hom.isAnisotropic) (A : OrthoClosed X)
    (φ : NonPerp A → A) (hφ : IsSasakiMap A φ) (p : NonPerp A) {x : H} (hx : x ≠ 0)
    (hx_eq : e p.1 = Projective.mk h hom.isAnisotropic x hx) :
    let M : ClosedSubspace h hom.isAnisotropic :=
      (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm
        (OrthoClosed.congr e A)
    x ∉ Mᶜ ∧ (e (φ p : X)).pt.submodule =
      ((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule :=
  sasakiMap_apply_submodule_eq hom e A φ hφ p hx hx_eq

/-- **Theorem 3.12** (`\label{thm:hermitian-space}`, Maeda–Maeda):
the ortholattice `ClosedSubspace h hom.isAnisotropic` of any orthomodular space is a complete,
product-irreducible, AC orthomodular lattice; conversely, every complete, product-irreducible, AC
orthomodular lattice of height at least `4` is ortholattice-isomorphic to
`ClosedSubspace h hom.isAnisotropic` for some orthomodular space `(K, H, h)` over a division
`*`-ring `K`. Depends on `OrthomodularSpace.maeda_maeda_representation`. -/
theorem hermitian_space_closedSubspace_char.{u, v, w} :
    (∀ {K : Type v} {H : Type w} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
        {h : StarHermitianForm K H} (hom : IsOrthomodular h),
      IsACLattice (ClosedSubspace h hom.isAnisotropic) ∧
      IsProductIrreducible (ClosedSubspace h hom.isAnisotropic) ∧
      ∀ ⦃M N : ClosedSubspace h hom.isAnisotropic⦄, M ≤ N → N = M ⊔ (N ⊓ Mᶜ)) ∧
    (∀ (L : Type u) [CompleteOrthomodularLattice L] [IsACLattice L],
      IsProductIrreducible L → 4 ≤ Order.height (⊤ : L) →
        ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
          (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : StarHermitianForm K H)
          (hom : IsOrthomodular h),
          Nonempty (L ≃ₒ⊥ ClosedSubspace h hom.isAnisotropic)) :=
  ⟨fun hom ↦ orthomodularSpace_closedSubspace_is_complete_irreducible_ac_oml hom,
    fun L _ _ hirr hht ↦
      @maeda_maeda_representation L _ _ hirr hht⟩

/-- **Main Theorem\* & Theorem 3.13** (`\label{thm:Sasaki-spaces-Orthomodular-spaces}`):
every irreducible, point-closed Sasaki space `X` of rank at least `4` is isomorphic as an orthoset
to `Projective h hom.isAnisotropic` for some orthomodular space `(K, H, h)` over a division
`*`-ring `K`, and under any such isomorphism `e` every Sasaki map realizes the subspace projection
`([x] ⊔ Mᶜ) ⊓ M`. Depends on `OrthomodularSpace.maeda_maeda_representation`. -/
theorem sasakiSpace_characterizes_orthomodularSpace.{u} {X : Type u} [Orthoset X]
    (hirr : IsIrreducible X) (hpc : IsPointClosed X) (hS : IsSasakiSpace X)
    (hrank : 4 ≤ Order.Orthoset.rank X) :
    ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
      (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : StarHermitianForm K H)
      (hom : IsOrthomodular h) (e : X ≃⊥ₒ Projective h hom.isAnisotropic),
      ∀ (A : OrthoClosed X) (φ : NonPerp A → A), IsSasakiMap A φ →
        let M : ClosedSubspace h hom.isAnisotropic :=
          (Projective.closedSubspaceOrderIsoOrthoClosed h hom.isAnisotropic).symm
            (OrthoClosed.congr e A)
        ∀ (p : NonPerp A) {x : H} (hx : x ≠ 0),
          e p.1 = Projective.mk h hom.isAnisotropic x hx →
            x ∉ Mᶜ ∧ (e (φ p : X)).pt.submodule =
              ((Kᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule := by
  have _ac : IsACLattice (OrthoClosed X) := pointClosed_sasakiSpace_isAC hpc hS
  have hD : IsDaceySpace X := sasakiSpace_isDaceySpace hS
  have hht : 4 ≤ Order.height (⊤ : OrthoClosed X) := four_le_height_top_of_four_le_rank hrank
  obtain ⟨K, H, _, _, _, _, h, hom, ⟨e⟩⟩ :=
    exists_projective_orthoEquiv_of_isPointClosed hpc hirr (fun _ _ hAB ↦ hD hAB) hht
  exact ⟨K, H, inferInstance, inferInstance, inferInstance, inferInstance, h, hom, e,
    fun A φ hφ p x hx hpx ↦ sasakiSpace_subspace_proj_formula hom e A φ hφ p hx hpx⟩

/-- Concrete non-degenerate `Fin 4` Hilbert realization of Theorem 3.13 over `ℝ`, `ℂ`, and `ℍ[ℝ]`.
-/
theorem hilbertForm_fin4_sasaki_char_realization (k : RealDivKind) :
    let h := hilbertForm k (Fin 4)
    let han := hilbertForm_isAnisotropic k (Fin 4)
    let X := Projective h han
    IsPointClosed X ∧ IsIrreducible X ∧ IsSasakiSpace X ∧ (4 : ℕ∞) ≤ Order.Orthoset.rank X ∧
      IsACLattice (ClosedSubspace h han) ∧ IsProductIrreducible (ClosedSubspace h han) ∧
      4 ≤ Order.height (⊤ : ClosedSubspace h han) ∧
      (∀ ⦃M N : ClosedSubspace h han⦄, M ≤ N → N = M ⊔ (N ⊓ Mᶜ)) ∧
      (∀ (A : OrthoClosed X) (φ : NonPerp A → A), IsSasakiMap A φ →
        let M : ClosedSubspace h han :=
          (Projective.closedSubspaceOrderIsoOrthoClosed h han).symm A
        ∀ (p : NonPerp A) {x : lp (fun _ : Fin 4 ↦ k.Carrier) 2} (hx : x ≠ 0),
          p.1 = Projective.mk h han x hx →
            x ∉ Mᶜ ∧ (φ p : X).pt.submodule =
              ((k.Carrierᵐᵒᵖ ∙ x) ⊔ (Mᶜ).toSubmodule) ⊓ M.toSubmodule) := by
  intro h han X
  let hom := hilbertForm_isOrthomodular k (Fin 4)
  have hrank : (4 : ℕ∞) ≤ Order.Orthoset.rank X := four_le_rank_projective_hilbertForm_fin4 k
  have hhtC : 4 ≤ Order.height (⊤ : ClosedSubspace h han) := by
    let e := (Projective.closedSubspaceOrderIsoOrthoClosed h han).symm
    calc (4 : ℕ∞) ≤ Order.height (⊤ : OrthoClosed X) := four_le_height_top_of_four_le_rank hrank
      _ = Order.height (e ⊤) := (Order.height_orderIso e.toRelIso ⊤).symm
      _ = Order.height (⊤ : ClosedSubspace h han) := by rw [e.map_top]
  refine ⟨Projective.isPointClosed_projective h han, Projective.isIrreducible_projective h han,
    (projective_isSasakiSpace_of_isOrthomodular hom).1, hrank,
    ClosedSubspace.isACLattice h han, Projective.isProductIrreducible_closedSubspace h han,
    hhtC, fun _ _ hMN ↦ (IsOrthomodular.toCompleteOrthomodularLattice hom).orthomodular hMN,
    fun A φ hφ ↦ ?_⟩
  intro M p x hx hpx
  have hcongr : OrthoClosed.congr (OrthoEquiv.refl X) A = A := by
    ext y; rw [OrthoClosed.mem_congr_iff]; rfl
  have hres := sasakiMap_apply_submodule_eq hom (OrthoEquiv.refl X) A φ hφ p hx hpx
  dsimp only at hres
  rwa [show (Projective.closedSubspaceOrderIsoOrthoClosed h han).symm
    (OrthoClosed.congr (OrthoEquiv.refl X) A) = M from by rw [hcongr],
    OrthoEquiv.refl_apply] at hres

/-- Irreducibility sharpness counterexample: `CompleteGraph (Fin 4)` satisfies point-closedness,
the Sasaki-space property, and `rank ≥ 4`, yet is reducible and cannot coordinatize any anisotropic
Hermitian space. -/
theorem completeGraph_fin4_irreducibility_sharpness :
    let X := CompleteGraph (Fin 4)
    IsPointClosed X ∧ IsSasakiSpace X ∧ (4 : ℕ∞) ≤ Order.Orthoset.rank X ∧
      IsDaceySpace X ∧ IsACLattice (OrthoClosed X) ∧
      4 ≤ Order.height (⊤ : OrthoClosed X) ∧ ¬ IsProductIrreducible (OrthoClosed X) ∧
      ¬ IsIrreducible X ∧
      (∀ {K H : Type*} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
        (h : StarHermitianForm K H) (han : IsAnisotropic h),
        ¬ Nonempty (X ≃⊥ₒ Projective h han) ∧
          ¬ Nonempty (OrthoClosed X ≃ₒ⊥ ClosedSubspace h han)) := by
  intro X; classical
  have hpc : IsPointClosed X := isPointClosed_completeGraph (Fin 4)
  have hS : IsSasakiSpace X := isSasakiSpace_completeGraph (Fin 4)
  have hrank : (4 : ℕ∞) ≤ Order.Orthoset.rank X := by
    let s : Finset (CompleteGraph (Fin 4)) := Finset.univ.image CompleteGraph.mk
    have hinj : Function.Injective (CompleteGraph.mk : Fin 4 → CompleteGraph (Fin 4)) :=
      fun _ _ hab ↦ congrArg CompleteGraph.val hab
    refine (coe_nat_le_rank_iff (n := 4)).mpr ⟨s, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · intro x _ y _ hab
      rw [completeGraph_perp_iff]
      exact fun hval ↦ hab (CompleteGraph.ext hval)
  have hnot_irr : ¬ IsIrreducible X := fun hirr ↦
    hirr ⟨{x : X | x.val = 0}, {x : X | x.val ≠ 0}, ⟨⟨0⟩, rfl⟩, ⟨⟨1⟩, by decide⟩,
      by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ eq_or_ne x.val 0⟩,
      Set.disjoint_left.mpr fun _ hx0 hxne ↦ hxne hx0,
      fun _ ha _ hb hEq ↦ hb (hEq ▸ ha)⟩
  have hnot_pirr : ¬ IsProductIrreducible (OrthoClosed X) := by
    intro hirrO
    let L₁ := Set {i : Fin 4 // i = 0}; let L₂ := Set {i : Fin 4 // i ≠ 0}
    have _ : Nontrivial L₁ := ⟨⟨⊥, ⊤, fun hEq ↦ by
      have h0 : (⟨0, rfl⟩ : {i : Fin 4 // i = 0}) ∈ (⊤ : L₁) := trivial
      rw [← hEq] at h0; exact h0⟩⟩
    have _ : Nontrivial L₂ := ⟨⟨⊥, ⊤, fun hEq ↦ by
      have h1 : (⟨1, by decide⟩ : {i : Fin 4 // i ≠ 0}) ∈ (⊤ : L₂) := trivial
      rw [← hEq] at h1; exact h1⟩⟩
    let splitIso : Set (Fin 4) ≃o L₁ × L₂ :=
      { toFun := fun S ↦ ({i | i.1 ∈ S}, {i | i.1 ∈ S})
        invFun := fun p ↦ Subtype.val '' p.1 ∪ Subtype.val '' p.2
        left_inv := fun S ↦ by
          ext i; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
          refine ⟨by rintro (⟨_, _, hS, rfl⟩ | ⟨_, _, hS, rfl⟩) <;> exact hS, fun hiS ↦ ?_⟩
          by_cases h0 : i = 0
          · exact Or.inl ⟨i, h0, hiS, rfl⟩
          · exact Or.inr ⟨i, h0, hiS, rfl⟩
        right_inv := fun p ↦ by
          ext i <;> simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Subtype.exists]
          · refine ⟨?_, fun hi1 ↦ Or.inl ⟨i.1, i.2, hi1, rfl⟩⟩
            rintro (⟨_, _, h1, hEq⟩ | ⟨_, haNe, _, hEq⟩)
            · exact (show (⟨_, _⟩ : {i : Fin 4 // i = 0}) = i from Subtype.ext hEq) ▸ h1
            · exact absurd (hEq.trans i.2) haNe
          · refine ⟨?_, fun hi2 ↦ Or.inr ⟨i.1, i.2, hi2, rfl⟩⟩
            rintro (⟨_, ha0, _, hEq⟩ | ⟨_, _, h2, hEq⟩)
            · exact absurd (hEq.symm.trans ha0) i.2
            · exact (show (⟨_, _⟩ : {i : Fin 4 // i ≠ 0}) = i from Subtype.ext hEq) ▸ h2
        map_rel_iff' := fun {S T} ↦ by
          change ({i : {i : Fin 4 // i = 0} | i.1 ∈ S} ⊆ {i | i.1 ∈ T} ∧
            {i : {i : Fin 4 // i ≠ 0} | i.1 ∈ S} ⊆ {i | i.1 ∈ T}) ↔ S ⊆ T
          refine ⟨fun ⟨h1, h2⟩ i hiS ↦ ?_, fun hST ↦ ⟨fun _ hiS ↦ hST hiS, fun _ hiS ↦ hST hiS⟩⟩
          by_cases h0 : i = 0
          · exact @h1 ⟨i, h0⟩ hiS
          · exact @h2 ⟨i, h0⟩ hiS }
    exact hirrO ⟨L₁, L₂, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨(orthoClosedCompleteGraphEquivSet (Fin 4)).toRelIso.trans splitIso⟩⟩
  refine ⟨hpc, hS, hrank, sasakiSpace_isDaceySpace hS, pointClosed_sasakiSpace_isAC hpc hS,
    four_le_height_top_of_four_le_rank hrank, hnot_pirr, hnot_irr, fun {K H} _ _ _ _ h han ↦ ?_⟩
  have hno_ortho : ¬ Nonempty (X ≃⊥ₒ Projective h han) := fun ⟨e⟩ ↦
    hnot_irr ((e.isIrreducible_iff).mpr (Projective.isIrreducible_projective h han))
  exact ⟨hno_ortho, fun ⟨eL⟩ ↦ hno_ortho ((orthoEquiv_iff_orthoClosed_orthoLatticeIso hpc
    (Projective.isPointClosed_projective h han)).mpr
      ⟨eL.trans (Projective.closedSubspaceOrderIsoOrthoClosed h han)⟩)⟩

end HermitianAndSasakiReduction

end Papers.arxiv_2207_09148
