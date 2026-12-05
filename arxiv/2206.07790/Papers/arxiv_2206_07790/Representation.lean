module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Kötters, Stefan E. Schmidt, "Orbital
   Semilattices", arXiv:2206.07790 (v1), https://arxiv.org/abs/2206.07790v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07790.Defs
public import Papers.arxiv_2206_07790.Labelings
public import Papers.arxiv_2206_07790.PartialTrans
public import Papers.arxiv_2206_07790.Table
public import Papers.arxiv_2206_07790.ValidTerms
import Papers.arxiv_2206_07790.Derived
import Papers.arxiv_2206_07790.Foldings
import Papers.arxiv_2206_07790.GroundTerms

/-!
# Canonical Quasi-Labeling and the Representation Theorem for Orbital Semilattices

Formalization of Section 6.1 (final part: Proposition `\label{lplus0}` and Proposition
`\label{quasi2}`) and Section 6.2 (Theorem "Representation Theorem") of Jens Kötters and
Stefan E. Schmidt, *Orbital Semilattices* (`arXiv:2206.07790v1`), proved under standard Lean
axioms.

Using the projection-reduction and nonzeroness properties from `ValidTerms.lean`, we prove that
`validAlpha` satisfies axioms (L1), (L2), and the strong extension property ($\text{L3}^+$),
giving the canonical quasi-labeling `validQuasiLabeling V : QuasiLabeling V (ValidTerm V)` onto
`V \ {⊥}`. Passing to the quotient tuple labeling `OrbitalSemilattice.canonicalLabeling V` on
`OrbitalSemilattice.Carrier V` and taking its extent homomorphism yields the Representation
Theorem: every orbital semilattice embeds via an injective `OrbitalHom` into an orbital table
semilattice `Table G` over a nonempty carrier `G`.

## Main declarations

* `dom_validAlpha`, `validAlpha_ne_bot`, `validAlpha_comp`, `validAlpha_extend_eq`: axioms (L1),
  (L2), and strong extension ($\text{L3}^+$) for $\alpha : \mathrm{NTup}(H) \to V$.
* `validQuasiLabeling`, `range_validQuasiLabeling`: the canonical quasi-labeling on `ValidTerm V`
  with range `V \ {⊥}`.
* `OrbitalSemilattice.Carrier`, `OrbitalSemilattice.canonicalLabeling`,
  `OrbitalSemilattice.range_canonicalLabeling`: canonical quotient carrier $G = H / {\sim}$ and
  induced tuple labeling $\bar{\alpha}$.
* `OrbitalSemilattice.representationHom`, `OrbitalSemilattice.representationHom_injective`,
  `OrbitalSemilattice.exists_table_embedding`: the canonical embedding $\mathrm{ext}_{\bar{\alpha}}
  : V \to \mathrm{Tab}(G)$ and existential Representation Theorem.
* `representationHom_table_bool_nontrivial`: concrete intended-domain specialization check on
  `Table Bool`.

## Source correspondence

* `arxiv.tex` Section 6.1 (Proposition `\label{lplus0}`): `dom_validAlpha`, `validAlpha_comp`,
  `validAlpha_extend_eq`.
* `arxiv.tex` Section 6.1 (Proposition `\label{quasi2}`): `validQuasiLabeling`,
  `range_validQuasiLabeling`.
* `arxiv.tex` Section 6.2 (Theorem "Representation Theorem"):
  `OrbitalSemilattice.representationHom`, `OrbitalSemilattice.representationHom_injective`,
  `OrbitalSemilattice.exists_table_embedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

universe u

open NamedTuple OrbitalSemilattice

section

variable {V : Type u} [OrbitalSemilattice V]

/-! ### Proposition `\label{lplus0}`: (L1), (L2), and ($\text{L3}^+$) -/

/-- Axiom (L1) for `validAlpha` (`arxiv.tex`, Proposition `\label{lplus0}`):
$\mathrm{dom}(\alpha(t)) = \mathrm{def}(t)$ for all $t \in \mathrm{NTup}(H)$. -/
@[simp]
theorem dom_validAlpha (t : NamedTuple (ValidTerm V)) :
    OrbitalSemilattice.dom (validAlpha t) = t.dom := by
  set tG : NamedTuple (GroundTerm V) := ValidTerm.toGroundTuple t
  set b : NamedTuple (GroundTerm V) := baseTupleOf tG
  have hb_base : IsBaseTuple b := isBaseTuple_baseTupleOf tG
  have hb_valid : b.ran ⊆ validTermSet V := by
    rw [ran_baseTupleOf]
    exact subtermClosure_minimal (ValidTerm.ran_toGroundTuple_subset_validTermSet t)
      isSubtermClosed_validTermSet
  have hkb_ne : tildeKappa b ≠ ⊥ := tildeKappa_ne_bot hb_base hb_valid
  have htG_sub_b : tG.ran ⊆ b.ran := by
    rw [ran_baseTupleOf]
    exact subset_subtermClosure tG.ran
  rw [validAlpha_def, tildeAlpha_def, dom_rmul _ hkb_ne, dom_tildeKappa hb_base hkb_ne]
  calc
    (b.rightInvComp tG).preimage b.dom
        = (b.rightInvComp tG).dom := by
          apply Set.Subset.antisymm (preimage_subset_dom _ _)
          intro x hx
          obtain ⟨y, hy⟩ := NamedTuple.mem_dom_iff.1 hx
          obtain ⟨s, _, hys⟩ := (mem_toPFun_rightInvComp b tG x y).1 hy
          exact mem_preimage_iff.2 ⟨y,
            NamedTuple.mem_dom_iff.2 ⟨s, mem_toPFun_of_mem_rightInv hys⟩, hy⟩
    _ = tG.dom := dom_rightInvComp_of_ran_subset htG_sub_b
    _ = t.dom := ValidTerm.dom_toGroundTuple t

/-- Every value of `validAlpha` is nonzero. -/
@[simp]
theorem validAlpha_ne_bot (t : NamedTuple (ValidTerm V)) : validAlpha t ≠ ⊥ := by
  rw [ne_bot_iff_dom_finite, dom_validAlpha, NamedTuple.dom_def]
  exact t.dom_finite

/-- Axiom (L2) for `validAlpha` (`arxiv.tex`, Proposition `\label{lplus0}`):
$\alpha(t \circ \lambda) = \alpha(t) \cdot \lambda$. -/
@[simp]
theorem validAlpha_comp (t : NamedTuple (ValidTerm V)) (f : NamedTuple ℕ) :
    validAlpha (t.comp f) = OrbitalSemilattice.rmul (validAlpha t) f := by
  set tG : NamedTuple (GroundTerm V) := ValidTerm.toGroundTuple t
  set b : NamedTuple (GroundTerm V) := baseTupleOf tG
  have hb_base : IsBaseTuple b := isBaseTuple_baseTupleOf tG
  have hb_valid : b.ran ⊆ validTermSet V := by
    rw [ran_baseTupleOf]
    exact subtermClosure_minimal (ValidTerm.ran_toGroundTuple_subset_validTermSet t)
      isSubtermClosed_validTermSet
  have htG_sub : tG.ran ⊆ b.ran := by
    rw [ran_baseTupleOf]
    exact subset_subtermClosure tG.ran
  have hcomp_sub : (tG.comp f).ran ⊆ b.ran := (ran_comp_subset tG f).trans htG_sub
  calc
    validAlpha (t.comp f)
        = tildeAlpha (tG.comp f) := by
          rw [validAlpha_def, ValidTerm.toGroundTuple_comp]
    _ = OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp (tG.comp f)) :=
          tildeAlpha_eq_of_ran_subset hb_base hb_valid hcomp_sub
    _ = OrbitalSemilattice.rmul (tildeKappa b) ((b.rightInvComp tG).comp f) := by
          rw [rightInvComp_comp]
    _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp tG)) f :=
          (rmul_comp _ _ _).symm
    _ = OrbitalSemilattice.rmul (validAlpha t) f := by
          rw [validAlpha_def, tildeAlpha_def]

private theorem extend_eq_special (k : ℕ) :
    ∀ {n : ℕ} {t : NamedTuple (ValidTerm V)} {v : V},
      t.Injective →
      t.dom = (Finset.range n : Set ℕ) →
      OrbitalSemilattice.dom v = (Finset.range (n + k) : Set ℕ) →
      validAlpha t = OrbitalSemilattice.rmul v (partialId t.domFinset) →
      ∃ t' : NamedTuple (ValidTerm V), t ≤ t' ∧ validAlpha t' = v := by
  induction k with
  | zero =>
    intro n t v _ ht_dom hv_dom heq
    refine ⟨t, le_rfl, ?_⟩
    have hv_eq : (t.domFinset : Set ℕ) = OrbitalSemilattice.dom v := by
      rw [NamedTuple.coe_domFinset, ht_dom, hv_dom, Nat.add_zero]
    rw [heq, rmul_partialId_dom hv_eq]
  | succ k ih =>
    intro n t v ht_inj ht_dom hv_dom heq
    have hv_ne : v ≠ ⊥ :=
      ne_bot_iff_dom_finite.2 (hv_dom ▸ (Finset.range (n + (k + 1))).finite_toSet)
    have ht_domFin : t.domFinset = Finset.range n := by
      ext x
      rw [NamedTuple.mem_domFinset, ht_dom, Finset.mem_coe]
    let u : V := OrbitalSemilattice.rmul v (partialId (Finset.range (n + 1)))
    have hsub_u_v : (Finset.range (n + 1) : Set ℕ) ⊆ OrbitalSemilattice.dom v := by
      rw [hv_dom]
      intro x hx
      rw [Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    have hu_dom : OrbitalSemilattice.dom u = (Finset.range (n + 1) : Set ℕ) := by
      rw [dom_rmul _ hv_ne, preimage_partialId, Set.inter_eq_left.2 hsub_u_v]
    have hi_dom : ∀ i : Fin n, (t.toPFun i.1).Dom := by
      intro i
      have hmem : i.1 ∈ t.dom := by
        rw [ht_dom, Finset.mem_coe, Finset.mem_range]
        exact i.2
      exact Part.dom_iff_mem.2 (NamedTuple.mem_dom_iff.1 hmem)
    let argsV : Fin n → ValidTerm V := fun i ↦ (t.toPFun i.1).get (hi_dom i)
    have ht_eq_ofFin : t = NamedTuple.ofFin argsV := by
      apply ext_mem
      intro x s
      rw [mem_toPFun_ofFin]
      constructor
      · intro hs
        have hx : x < n := by
          have hxd : x ∈ t.dom := NamedTuple.mem_dom_iff.2 ⟨s, hs⟩
          rwa [ht_dom, Finset.mem_coe, Finset.mem_range] at hxd
        exact ⟨hx, NamedTuple.mem_unique (Part.get_mem (hi_dom ⟨x, hx⟩)) hs⟩
      · rintro ⟨hx, rfl⟩
        exact Part.get_mem (hi_dom ⟨x, hx⟩)
    have hargsV_inj : Function.Injective argsV :=
      injective_ofFin_iff.1 (ht_eq_ofFin ▸ ht_inj)
    let argsG : Fin n → GroundTerm V := fun i ↦ (argsV i).1
    have hargsG_inj : Function.Injective argsG := fun i j hij ↦
      hargsV_inj (Subtype.ext hij)
    have htoG_eq : ValidTerm.toGroundTuple t = NamedTuple.ofFin argsG := by
      rw [ht_eq_ofFin]
      apply ext_mem
      intro x g
      rw [ValidTerm.mem_toPFun_toGroundTuple, mem_toPFun_ofFin]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [mem_toPFun_ofFin] at hs
        obtain ⟨hx, rfl⟩ := hs
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨argsV ⟨x, hx⟩, (mem_toPFun_ofFin argsV x _).2 ⟨hx, rfl⟩, rfl⟩
    have hu_proj :
        OrbitalSemilattice.rmul u (partialId (Finset.range n)) =
          tildeAlpha (NamedTuple.ofFin argsG) := by
      have hinter : Finset.range (n + 1) ∩ Finset.range n = Finset.range n :=
        Finset.inter_eq_right.2 (Finset.range_mono (Nat.le_succ n))
      calc
        OrbitalSemilattice.rmul u (partialId (Finset.range n))
            = OrbitalSemilattice.rmul v
                ((partialId (Finset.range (n + 1))).comp (partialId (Finset.range n))) :=
              rmul_comp v _ _
        _ = OrbitalSemilattice.rmul v (partialId (Finset.range n)) := by
              rw [partialId_comp_partialId, hinter]
        _ = validAlpha t := by rw [← ht_domFin, heq]
        _ = tildeAlpha (NamedTuple.ofFin argsG) := by rw [validAlpha_def, htoG_eq]
    have hterm_valid : GroundTerm.app n u hu_dom argsG ∈ validTermSet V :=
      mem_validTermSet_iff.2 ⟨fun i ↦ (argsV i).2, hargsG_inj, hu_proj⟩
    let wTerm : ValidTerm V := ⟨GroundTerm.app n u hu_dom argsG, hterm_valid⟩
    let t₁ : NamedTuple (ValidTerm V) := ValidTerm.etaTuple wTerm
    have ht_le_t₁ : t ≤ t₁ := by
      rw [ValidTerm.le_iff_toGroundTuple_le, ValidTerm.toGroundTuple_etaTuple, htoG_eq,
        le_iff_restrict, dom_ofFin]
      exact etaTuple_restrict_range n u hu_dom argsG
    have ht₁_inj : t₁.Injective := by
      rw [← ValidTerm.injective_toGroundTuple_iff, ValidTerm.toGroundTuple_etaTuple]
      exact injective_etaTuple_of_mem_validTermSet hterm_valid
    have ht₁_dom : t₁.dom = (Finset.range (n + 1) : Set ℕ) := by
      rw [← ValidTerm.dom_toGroundTuple, ValidTerm.toGroundTuple_etaTuple, dom_etaTuple,
        GroundTerm.arity_app]
    have ht₁_domFin : t₁.domFinset = Finset.range (n + 1) := by
      ext x
      rw [NamedTuple.mem_domFinset, ht₁_dom, Finset.mem_coe]
    have ht₁_alpha : validAlpha t₁ = OrbitalSemilattice.rmul v (partialId t₁.domFinset) := by
      rw [validAlpha_etaTuple, GroundTerm.head_app, ht₁_domFin]
    have hv_dom' : OrbitalSemilattice.dom v = (Finset.range ((n + 1) + k) : Set ℕ) := by
      have hnk : n + (k + 1) = (n + 1) + k := by omega
      rwa [hnk] at hv_dom
    obtain ⟨t', ht₁_le_t', ht'_alpha⟩ := ih ht₁_inj ht₁_dom hv_dom' ht₁_alpha
    exact ⟨t', le_trans ht_le_t₁ ht₁_le_t', ht'_alpha⟩

private theorem extend_eq_injective {t : NamedTuple (ValidTerm V)} {v : V}
    (ht_inj : t.Injective)
    (heq : validAlpha t = OrbitalSemilattice.rmul v (partialId t.domFinset)) :
    ∃ t' : NamedTuple (ValidTerm V), t ≤ t' ∧ validAlpha t' = v := by
  have hv_le : v ≤ validAlpha t := heq ▸ le_rmul_partialId v t.domFinset
  have ht_sub_v : t.dom ⊆ OrbitalSemilattice.dom v := by
    rw [← dom_validAlpha t]
    exact dom_anti hv_le
  have hv_ne : v ≠ ⊥ := by
    intro hbot
    rw [hbot, bot_rmul] at heq
    exact validAlpha_ne_bot t heq
  let A : Finset ℕ := t.domFinset
  let B : Finset ℕ := domFinset v hv_ne
  have hAB : A ⊆ B := by
    intro x hx
    rw [OrbitalSemilattice.mem_domFinset]
    exact ht_sub_v ((NamedTuple.mem_domFinset t x).1 hx)
  obtain ⟨ξ, hξ_inj, hξ_dom, hξ_ran⟩ := exists_bijection_range A
  obtain ⟨ξ', hξ'_inj, hξ_le_ξ', hξ'_dom, hξ'_ran⟩ :=
    exists_bijection_extend hAB hξ_inj hξ_dom hξ_ran
  let n : ℕ := A.card
  let k : ℕ := B.card - A.card
  have hBcard : B.card = n + k := (Nat.add_sub_of_le (Finset.card_le_card hAB)).symm
  let s : NamedTuple (ValidTerm V) := t.comp ξ
  have hs_inj : s.Injective := injective_comp ht_inj hξ_inj
  have hs_dom : s.dom = (Finset.range n : Set ℕ) := by
    rw [dom_comp, ← NamedTuple.coe_domFinset t, ← hξ_ran, preimage_ran, hξ_dom]
  have hs_domFin : s.domFinset = Finset.range n := by
    ext x
    rw [NamedTuple.mem_domFinset, hs_dom, Finset.mem_coe]
  have hvξ'_dom :
      OrbitalSemilattice.dom (OrbitalSemilattice.rmul v ξ') = (Finset.range (n + k) : Set ℕ) := by
    rw [dom_rmul _ hv_ne, ← coe_domFinset v hv_ne, ← hξ'_ran, preimage_ran, hξ'_dom, hBcard]
  have hξ'_comp_range : ξ'.comp (partialId (Finset.range n)) = (partialId A).comp ξ := by
    have hξ'_res : ξ'.comp (partialId (Finset.range n)) = ξ := by
      rw [comp_partialId_eq_restrict, ← hξ_dom]
      exact le_iff_restrict.1 hξ_le_ξ'
    rw [hξ'_res, partialId_comp_eq_astrict, astrict_eq_self_of_ran_subset hξ_ran.subset]
  have hs_eq :
      validAlpha s =
        OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v ξ') (partialId s.domFinset) := by
    rw [hs_domFin, rmul_comp, hξ'_comp_range, ← rmul_comp]
    calc
      validAlpha (t.comp ξ) = OrbitalSemilattice.rmul (validAlpha t) ξ := validAlpha_comp t ξ
      _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v (partialId A)) ξ := by rw [heq]
  obtain ⟨s', hs_le_s', hs'_alpha⟩ := extend_eq_special k hs_inj hs_dom hvξ'_dom hs_eq
  let t' : NamedTuple (ValidTerm V) := s'.comp ξ'.rightInvTrans
  have hξ'_ranFin : (ξ'.ranFinset : Set ℕ) = OrbitalSemilattice.dom v := by
    rw [coe_ranFinset, hξ'_ran, coe_domFinset v hv_ne]
  have ht'_alpha : validAlpha t' = v := by
    calc
      validAlpha (s'.comp ξ'.rightInvTrans)
          = OrbitalSemilattice.rmul (validAlpha s') ξ'.rightInvTrans :=
            validAlpha_comp s' ξ'.rightInvTrans
      _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v ξ') ξ'.rightInvTrans := by
            rw [hs'_alpha]
      _ = OrbitalSemilattice.rmul v (ξ'.comp ξ'.rightInvTrans) := rmul_comp _ _ _
      _ = OrbitalSemilattice.rmul v (partialId ξ'.ranFinset) := by rw [comp_rightInvTrans]
      _ = v := rmul_partialId_dom hξ'_ranFin
  have hinv_comp :
      ξ'.rightInvTrans.comp (partialId A) = (partialId (Finset.range n)).comp ξ.rightInvTrans := by
    apply ext_mem
    intro x y
    rw [mem_toPFun_comp, mem_toPFun_comp]
    simp only [mem_toPFun_partialId, mem_toPFun_rightInvTrans,
      mem_rightInv_iff_of_injective hξ'_inj, mem_rightInv_iff_of_injective hξ_inj]
    constructor
    · rintro ⟨_, ⟨hxA, rfl⟩, hxξ'⟩
      obtain ⟨y', hy'ξ⟩ := mem_ran_iff.1 (show x ∈ ξ.ran from hξ_ran.symm ▸ hxA)
      obtain rfl := injective_iff.1 hξ'_inj y y' x hxξ' (hξ_le_ξ' y' x hy'ξ)
      have hy_lt : y ∈ Finset.range n := by
        rw [← Finset.mem_coe, ← hξ_dom]
        exact NamedTuple.mem_dom_iff.2 ⟨x, hy'ξ⟩
      exact ⟨y, hy'ξ, hy_lt, rfl⟩
    · rintro ⟨z, hxξ, _, rfl⟩
      have hxA : x ∈ A := by
        rw [← Finset.mem_coe, ← hξ_ran]
        exact mem_ran_iff.2 ⟨z, hxξ⟩
      exact ⟨x, ⟨hxA, rfl⟩, hξ_le_ξ' z x hxξ⟩
  have ht_le_t' : t ≤ t' := by
    rw [le_iff_comp_partialId]
    change (s'.comp ξ'.rightInvTrans).comp (partialId A) = t
    have hs'_res : s'.comp (partialId (Finset.range n)) = s := by
      rw [← hs_domFin]
      exact le_iff_comp_partialId.1 hs_le_s'
    have hξ_ranFin : ξ.ranFinset = A := by
      ext x
      rw [mem_ranFinset, hξ_ran, Finset.mem_coe]
    calc
      (s'.comp ξ'.rightInvTrans).comp (partialId A)
          = s'.comp (ξ'.rightInvTrans.comp (partialId A)) := comp_assoc _ _ _
      _ = s'.comp ((partialId (Finset.range n)).comp ξ.rightInvTrans) := by rw [hinv_comp]
      _ = (s'.comp (partialId (Finset.range n))).comp ξ.rightInvTrans := (comp_assoc _ _ _).symm
      _ = (t.comp ξ).comp ξ.rightInvTrans := by rw [hs'_res]
      _ = t.comp (ξ.comp ξ.rightInvTrans) := comp_assoc _ _ _
      _ = t.comp (partialId A) := by rw [comp_rightInvTrans, hξ_ranFin]
      _ = t := comp_partialId_domFinset t
  exact ⟨t', ht_le_t', ht'_alpha⟩

/-- Strong extension property ($\text{L3}^+$) for `validAlpha` (`arxiv.tex`, Proposition
`\label{lplus0}`): if $\alpha(t) = v \cdot \pi_{\mathrm{def}(t)}$, then there exists
$\tilde{t} \in \mathrm{NTup}(H)$ extending $t$ with $\alpha(\tilde{t}) = v$. -/
theorem validAlpha_extend_eq {t : NamedTuple (ValidTerm V)} {v : V}
    (heq : validAlpha t = OrbitalSemilattice.rmul v (partialId t.domFinset)) :
    ∃ t' : NamedTuple (ValidTerm V), t ≤ t' ∧ validAlpha t' = v := by
  classical
  have hv_le : v ≤ validAlpha t := heq ▸ le_rmul_partialId v t.domFinset
  have ht_sub_v : t.dom ⊆ OrbitalSemilattice.dom v := by
    rw [← dom_validAlpha t]
    exact dom_anti hv_le
  have hv_ne : v ≠ ⊥ := by
    intro hbot
    rw [hbot, bot_rmul] at heq
    exact validAlpha_ne_bot t heq
  let δ : NamedTuple ℕ := t.rightInvComp t
  have hδ_fold : δ.IsFolding := isFolding_iff.2 (rightInvComp_self_isFolding t)
  have hδ_dom : δ.dom = t.dom := dom_rightInvComp_of_ran_subset Set.Subset.rfl
  let s : NamedTuple (ValidTerm V) := t.comp (partialId δ.ranFinset)
  have ht_rec : s.comp δ = t := by
    dsimp only [s]
    rw [comp_assoc, partialId_comp_eq_astrict, coe_ranFinset,
      astrict_eq_self_of_ran_subset Set.Subset.rfl]
    exact comp_rightInvComp_self t
  have hδ_ran_sub : δ.ran ⊆ t.dom := hδ_dom ▸ ran_subset_dom_of_isFolding hδ_fold
  have hs_dom : s.dom = δ.ran := by
    rw [dom_comp, preimage_partialId, coe_ranFinset, Set.inter_eq_left.2 hδ_ran_sub]
  have hs_domFin : s.domFinset = δ.ranFinset := by
    ext x
    rw [NamedTuple.mem_domFinset, hs_dom, mem_ranFinset]
  have hs_inj : s.Injective := by
    rw [injective_iff]
    intro x₁ x₂ a h₁ h₂
    obtain ⟨y₁, hy₁_id, ha₁⟩ := (mem_toPFun_comp t _ x₁ a).1 h₁
    obtain ⟨y₂, hy₂_id, ha₂⟩ := (mem_toPFun_comp t _ x₂ a).1 h₂
    obtain ⟨hx₁, rfl⟩ := (mem_toPFun_partialId _ _ _).1 hy₁_id
    obtain ⟨hx₂, rfl⟩ := (mem_toPFun_partialId _ _ _).1 hy₂_id
    obtain ⟨z₁, hz₁_δ⟩ := mem_ran_iff.1 ((mem_ranFinset δ x₁).1 hx₁)
    obtain ⟨z₂, hz₂_δ⟩ := mem_ran_iff.1 ((mem_ranFinset δ x₂).1 hx₂)
    obtain ⟨a₁', _, hz₁_inv⟩ := (mem_toPFun_rightInvComp t t z₁ x₁).1 hz₁_δ
    obtain ⟨a₂', _, hz₂_inv⟩ := (mem_toPFun_rightInvComp t t z₂ x₂).1 hz₂_δ
    have ha₁_eq : a₁' = a := NamedTuple.mem_unique (mem_toPFun_of_mem_rightInv hz₁_inv) ha₁
    have ha₂_eq : a₂' = a := NamedTuple.mem_unique (mem_toPFun_of_mem_rightInv hz₂_inv) ha₂
    subst ha₁_eq
    obtain rfl : a₂' = a₁' := ha₂_eq
    exact Part.mem_unique hz₁_inv hz₂_inv
  have halpha_le_δ : validAlpha t ≤ foldingDiag V δ := by
    have hcomp_t : t.comp δ = t := comp_rightInvComp_self t
    calc
      validAlpha t = validAlpha (t.comp δ) := by rw [hcomp_t]
      _ = OrbitalSemilattice.rmul (validAlpha t) δ := validAlpha_comp t δ
      _ ≤ foldingDiag V δ :=
            rmul_le_foldingDiag hδ_fold (by rw [dom_validAlpha]; exact hδ_ran_sub)
  have hv_le_δ : v ≤ foldingDiag V δ := hv_le.trans halpha_le_δ
  let D : Finset ℕ := domFinset v hv_ne \ t.domFinset
  have hcompat_δ : ∀ x y₁ y₂, y₁ ∈ δ.toPFun x → y₂ ∈ (partialId D).toPFun x → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have hxt : x ∈ t.domFinset :=
      (NamedTuple.mem_domFinset t x).2 (hδ_dom ▸ NamedTuple.mem_dom_iff.2 ⟨y₁, h₁⟩)
    have hxD : x ∈ D := ((mem_toPFun_partialId D x y₂).1 h₂).1
    exact ((Finset.mem_sdiff.1 hxD).2 hxt).elim
  let δ' : NamedTuple ℕ := unionLeft δ (partialId D)
  have hδ'_dom : δ'.dom = OrbitalSemilattice.dom v := by
    rw [dom_unionLeft, hδ_dom, dom_partialId]
    ext x
    simp only [Set.mem_union, Finset.mem_coe, D, Finset.mem_sdiff,
      OrbitalSemilattice.mem_domFinset, NamedTuple.mem_domFinset]
    constructor
    · rintro (hxt | ⟨hxv, _⟩)
      · exact ht_sub_v hxt
      · exact hxv
    · intro hxv
      by_cases hxt : x ∈ t.dom
      · exact Or.inl hxt
      · exact Or.inr ⟨hxv, hxt⟩
  have hδ'_fold : δ'.IsFolding := by
    rw [isFolding_iff]
    apply ext_mem
    intro x y
    simp only [mem_toPFun_comp, δ', mem_toPFun_unionLeft hcompat_δ, mem_toPFun_partialId]
    constructor
    · rintro ⟨z, hxz | ⟨hxD, rfl⟩, hyz | ⟨hzD, rfl⟩⟩
      · have hcomp_xy : y ∈ (δ.comp δ).toPFun x := (mem_toPFun_comp δ δ x y).2 ⟨z, hxz, hyz⟩
        rw [isFolding_iff.1 hδ_fold] at hcomp_xy
        exact Or.inl hcomp_xy
      · have hzt : z ∈ t.domFinset :=
          (NamedTuple.mem_domFinset t z).2 (hδ_ran_sub (mem_ran_iff.2 ⟨x, hxz⟩))
        exact ((Finset.mem_sdiff.1 hzD).2 hzt).elim
      · have hxt : x ∈ t.domFinset :=
          (NamedTuple.mem_domFinset t x).2 (hδ_dom ▸ NamedTuple.mem_dom_iff.2 ⟨y, hyz⟩)
        exact ((Finset.mem_sdiff.1 hxD).2 hxt).elim
      · exact Or.inr ⟨hxD, rfl⟩
    · rintro (hxy | ⟨hxD, rfl⟩)
      · have hcomp_xy : y ∈ (δ.comp δ).toPFun x := by rwa [isFolding_iff.1 hδ_fold]
        obtain ⟨z, hxz, hyz⟩ := (mem_toPFun_comp δ δ x y).1 hcomp_xy
        exact ⟨z, Or.inl hxz, Or.inl hyz⟩
      · exact ⟨x, Or.inr ⟨hxD, rfl⟩, Or.inr ⟨hxD, rfl⟩⟩
  have hv_le_δ' : v ≤ foldingDiag V δ' := by
    rw [le_foldingDiag_iff]
    intro x y hxy
    dsimp only [δ'] at hxy
    rw [mem_toPFun_unionLeft hcompat_δ, mem_toPFun_partialId] at hxy
    rcases hxy with hxy | ⟨hxD, rfl⟩
    · exact (le_foldingDiag_iff.1 hv_le_δ) x y hxy
    · exact OrbitalSemilattice.mem_dom_iff.1
        ((OrbitalSemilattice.mem_domFinset v hv_ne x).1 (Finset.mem_sdiff.1 hxD).1)
  have hv_abs : v = OrbitalSemilattice.rmul v δ' :=
    eq_rmul_of_le_foldingDiag hδ'_fold hδ'_dom hv_le_δ'
  have hδ'_ran : δ'.ran = δ.ran ∪ (D : Set ℕ) := by
    ext y
    simp only [mem_ran_iff, δ', mem_toPFun_unionLeft hcompat_δ, mem_toPFun_partialId,
      Set.mem_union, Finset.mem_coe]
    constructor
    · rintro ⟨x, hxy | ⟨hxD, rfl⟩⟩
      · exact Or.inl ⟨x, hxy⟩
      · exact Or.inr hxD
    · rintro (⟨x, hxy⟩ | hyD)
      · exact ⟨x, Or.inl hxy⟩
      · exact ⟨y, Or.inr ⟨hyD, rfl⟩⟩
  have hinter_eq : δ'.ranFinset ∩ s.domFinset = t.domFinset ∩ δ.ranFinset := by
    ext x
    simp only [Finset.mem_inter, mem_ranFinset, hs_domFin, NamedTuple.mem_domFinset, hδ'_ran,
      Set.mem_union, Finset.mem_coe]
    constructor
    · rintro ⟨_, hx_ran⟩
      exact ⟨hδ_ran_sub hx_ran, hx_ran⟩
    · rintro ⟨_, hx_ran⟩
      exact ⟨Or.inl hx_ran, hx_ran⟩
  have hs_eq :
      validAlpha s =
        OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v (partialId δ'.ranFinset))
          (partialId s.domFinset) := by
    calc
      validAlpha s = OrbitalSemilattice.rmul (validAlpha t) (partialId δ.ranFinset) :=
        validAlpha_comp t (partialId δ.ranFinset)
      _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v (partialId t.domFinset))
            (partialId δ.ranFinset) := by rw [heq]
      _ = OrbitalSemilattice.rmul v (partialId (t.domFinset ∩ δ.ranFinset)) := by
            rw [rmul_comp, partialId_comp_partialId]
      _ = OrbitalSemilattice.rmul v (partialId (δ'.ranFinset ∩ s.domFinset)) := by
            rw [hinter_eq]
      _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v (partialId δ'.ranFinset))
            (partialId s.domFinset) := by
            rw [← partialId_comp_partialId, ← rmul_comp]
  obtain ⟨s', hs_le_s', hs'_alpha⟩ := extend_eq_injective hs_inj hs_eq
  let t' : NamedTuple (ValidTerm V) := s'.comp δ'
  have ht'_alpha : validAlpha t' = v := by
    calc
      validAlpha (s'.comp δ') = OrbitalSemilattice.rmul (validAlpha s') δ' := validAlpha_comp s' δ'
      _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul v (partialId δ'.ranFinset)) δ' := by
            rw [hs'_alpha]
      _ = OrbitalSemilattice.rmul v ((partialId δ'.ranFinset).comp δ') := rmul_comp _ _ _
      _ = OrbitalSemilattice.rmul v δ' := by
            rw [partialId_comp_eq_astrict, coe_ranFinset,
              astrict_eq_self_of_ran_subset Set.Subset.rfl]
      _ = v := hv_abs.symm
  have hδ'_res_t : δ'.comp (partialId t.domFinset) = δ := by
    apply ext_mem
    intro x y
    simp only [mem_toPFun_comp, mem_toPFun_partialId, δ', mem_toPFun_unionLeft hcompat_δ]
    constructor
    · rintro ⟨_, ⟨hxt, rfl⟩, hxy | ⟨hxD, _⟩⟩
      · exact hxy
      · exact ((Finset.mem_sdiff.1 hxD).2 hxt).elim
    · intro hxy
      have hxt : x ∈ t.domFinset :=
        (NamedTuple.mem_domFinset t x).2 (hδ_dom ▸ NamedTuple.mem_dom_iff.2 ⟨y, hxy⟩)
      exact ⟨x, ⟨hxt, rfl⟩, Or.inl hxy⟩
  have hs'_comp_δ : s'.comp δ = s.comp δ := by
    have hs'_res : s'.comp (partialId δ.ranFinset) = s := by
      rw [← hs_domFin]
      exact le_iff_comp_partialId.1 hs_le_s'
    have hδ_astr : (partialId δ.ranFinset).comp δ = δ := by
      rw [partialId_comp_eq_astrict, coe_ranFinset]
      exact astrict_eq_self_of_ran_subset Set.Subset.rfl
    rw [← hs'_res, comp_assoc, hδ_astr]
  have ht_le_t' : t ≤ t' := by
    rw [le_iff_comp_partialId]
    calc
      (s'.comp δ').comp (partialId t.domFinset)
          = s'.comp (δ'.comp (partialId t.domFinset)) := comp_assoc _ _ _
      _ = s'.comp δ := by rw [hδ'_res_t]
      _ = s.comp δ := hs'_comp_δ
      _ = t := ht_rec
  exact ⟨t', ht_le_t', ht'_alpha⟩

end

/-! ### Proposition `\label{quasi2}`: Canonical quasi-labeling onto `V \ {⊥}` -/

/-- The canonical quasi-labeling $\alpha : \mathrm{NTup}(H) \to V$ on valid ground terms
(`arxiv.tex`, Proposition `\label{quasi2}`). -/
noncomputable def validQuasiLabeling (V : Type u) [OrbitalSemilattice V] :
    QuasiLabeling V (ValidTerm V) where
  toFun := validAlpha
  dom_apply' := dom_validAlpha
  map_comp' := validAlpha_comp
  extend_le' t v hdom hle := by
    let w : V := v ⊓ validAlpha t
    have ht_dom_sub : OrbitalSemilattice.dom (validAlpha t) ⊆ (t.domFinset : Set ℕ) := by
      rw [dom_validAlpha, NamedTuple.coe_domFinset]
    have hw_proj : OrbitalSemilattice.rmul w (partialId t.domFinset) = validAlpha t := by
      calc
        OrbitalSemilattice.rmul (v ⊓ validAlpha t) (partialId t.domFinset)
            = OrbitalSemilattice.rmul (validAlpha t ⊓ v) (partialId t.domFinset) := by rw [inf_comm]
        _ = validAlpha t ⊓ OrbitalSemilattice.rmul v (partialId t.domFinset) :=
              inf_rmul_partialId ht_dom_sub
        _ = validAlpha t := inf_eq_left.2 hle
    obtain ⟨t', ht_le_t', ht'_alpha⟩ := validAlpha_extend_eq hw_proj.symm
    have hw_ne : w ≠ ⊥ := ht'_alpha ▸ validAlpha_ne_bot t'
    have ht'_dom : t'.dom = OrbitalSemilattice.dom v := by
      rw [← dom_validAlpha t', ht'_alpha, dom_inf hw_ne, dom_validAlpha,
        Set.union_eq_left.2 hdom]
    exact ⟨t', ht'_dom, ht_le_t', ht'_alpha.le.trans inf_le_left⟩

@[simp]
theorem validQuasiLabeling_apply {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) :
    validQuasiLabeling V t = validAlpha t := by
  rfl

/-- The canonical quasi-labeling on `ValidTerm V` has range `V \ {⊥}` (`arxiv.tex`, Proposition
`\label{quasi2}`). -/
theorem range_validQuasiLabeling (V : Type u) [OrbitalSemilattice V] :
    Set.range (validQuasiLabeling V) = {v : V | v ≠ ⊥} := by
  ext v
  simp only [Set.mem_range, Set.mem_ofPred_eq, validQuasiLabeling_apply]
  constructor
  · rintro ⟨t, rfl⟩
    exact validAlpha_ne_bot t
  · intro hv
    let eV : NamedTuple (ValidTerm V) := NamedTuple.empty
    have hemp :
        validAlpha eV = OrbitalSemilattice.rmul v (partialId eV.domFinset) := by
      rw [validAlpha_empty, domFinset_empty, rmul_empty hv]
    obtain ⟨t', _, ht'⟩ := validAlpha_extend_eq hemp
    exact ⟨t', ht'⟩

/-! ### Section 6.2: The Representation Theorem -/

namespace OrbitalSemilattice

/-- Canonical carrier $G = H / {\sim}$ on which an orbital semilattice `V` is represented by tables
(`arxiv.tex`, Section 6.2). -/
abbrev Carrier (V : Type u) [OrbitalSemilattice V] : Type u :=
  Quotient (validQuasiLabeling V).setoid

instance instNonemptyCarrier (V : Type u) [OrbitalSemilattice V] : Nonempty (Carrier V) :=
  (validQuasiLabeling V).nonempty_quotient

/-- Canonical quotient tuple labeling $\bar{\alpha} : \mathrm{NTup}(G) \to V$ onto `V \ {⊥}`
(`arxiv.tex`, Section 6.2). -/
noncomputable def canonicalLabeling (V : Type u) [OrbitalSemilattice V] :
    TupleLabeling V (Carrier V) :=
  (validQuasiLabeling V).quotientLabeling

/-- The canonical tuple labeling has range `V \ {⊥}`. -/
theorem range_canonicalLabeling (V : Type u) [OrbitalSemilattice V] :
    Set.range (canonicalLabeling V) = {v : V | v ≠ ⊥} := by
  change Set.range (validQuasiLabeling V).quotientLabeling = {v : V | v ≠ ⊥}
  rw [QuasiLabeling.range_quotientLabeling, range_validQuasiLabeling V]

/-- Canonical representation homomorphism $\mathrm{ext}_{\bar{\alpha}} : V \to \mathrm{Tab}(G)$
embedding `V` into the orbital table semilattice `Table (Carrier V)`. -/
noncomputable def representationHom (V : Type u) [OrbitalSemilattice V] :
    OrbitalHom V (Table (Carrier V)) :=
  (canonicalLabeling V).extentHom (range_canonicalLabeling V)

@[simp]
theorem representationHom_apply {V : Type u} [OrbitalSemilattice V] (u : V) :
    representationHom V u = (canonicalLabeling V).extent u := by
  change (canonicalLabeling V).extentHom (range_canonicalLabeling V) u =
    (canonicalLabeling V).extent u
  exact TupleLabeling.extentHom_apply _ _ u

/-- The canonical representation homomorphism `representationHom V` is injective. -/
theorem representationHom_injective (V : Type u) [OrbitalSemilattice V] :
    Function.Injective (representationHom V) :=
  (canonicalLabeling V).extentHom_injective (range_canonicalLabeling V)

/-- Representation Theorem (`arxiv.tex`, Section 6.2, Theorem "Representation Theorem"):
every orbital semilattice `V` embeds via an injective `OrbitalHom` into an orbital table
semilattice `Table G` over a nonempty carrier `G`. -/
theorem exists_table_embedding (V : Type u) [OrbitalSemilattice V] :
    ∃ (G : Type u) (_ : Nonempty G) (φ : OrbitalHom V (Table G)), Function.Injective φ :=
  ⟨Carrier V, inferInstance, representationHom V, representationHom_injective V⟩

end OrbitalSemilattice

/-! ### Intended-domain specialization check -/

/-- Concrete intended-domain verification of the Representation Theorem on `Table Bool`:
`representationHom (Table Bool)` embeds `Table Bool` faithfully into `Table (Carrier (Table Bool))`,
preserving the strict separation `d_{01} < d_{00} ⊓ d_{11}` and nonzeroness of `d_{01}`. -/
theorem representationHom_table_bool_nontrivial :
    let φ := OrbitalSemilattice.representationHom (Table Bool)
    φ (OrbitalSemilattice.diag 0 1) <
      φ (OrbitalSemilattice.diag 0 0) ⊓ φ (OrbitalSemilattice.diag 1 1) ∧
    φ (OrbitalSemilattice.diag 0 1) ≠ ⊥ := by
  intro φ
  obtain ⟨hlt, hne⟩ := table_bool_nontrivial_diag
  obtain ⟨hle, hneq⟩ := lt_iff_le_and_ne.1 hlt
  have hinj := OrbitalSemilattice.representationHom_injective (Table Bool)
  refine ⟨lt_iff_le_and_ne.2 ⟨?_, ?_⟩, ?_⟩
  · rw [← φ.map_inf]
    exact φ.map_mono hle
  · rw [← φ.map_inf]
    exact fun h ↦ hneq (hinj h)
  · intro h
    rw [← φ.map_bot] at h
    exact hne (hinj h)

end Papers.arxiv_2206_07790
