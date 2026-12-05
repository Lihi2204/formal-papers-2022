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
public import Papers.arxiv_2206_07790.GroundTerms
public import Papers.arxiv_2206_07790.PartialTrans
import Mathlib.Data.Finset.Max
import Papers.arxiv_2206_07790.Derived
import Papers.arxiv_2206_07790.Foldings

/-!
# Valid Ground Terms and Projection Reduction for Base-Tuple Valuations

Formalization of Section 6.1 (middle part: `\eqref{defa1}`–`\eqref{defk1}` and Lemma
`\label{core0}` through Proposition `\label{sane0}`) of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), proved under standard Lean axioms.

Restricting the valuation $\tilde{\kappa}$ and pre-labeling $\tilde{\alpha}$ of `GroundTerms.lean`
to the nonempty subtype `ValidTerm V = ↑(validTermSet V)` of valid ground terms yields the
valuation $\kappa : \mathrm{NTup}(H) \to V$ (`validKappa`) and labeling map
$\alpha : \mathrm{NTup}(H) \to V$ (`validAlpha`). For base tuples in $\mathrm{BTup}(H)$, we prove
the Core Lemma, recovery $\alpha(\eta_t) = v$, projection
reduction $\kappa(b) \cdot \pi_{\mathrm{def}(a)} = \kappa(a)$ for $a \leq b$,
relaxed base-tuple evaluation, and nonzeroness $\kappa(b) \neq \bot$.

## Main declarations

* `ValidTerm`: the nonempty subtype `{t : GroundTerm V // t ∈ validTermSet V}` of valid ground
  terms $H$.
* `IsValidBaseTuple`, `validKappa`, `validAlpha`, `validKappa_eq_inf_inv`: base tuples in
  $\mathrm{BTup}(H)$, the restricted valuation $\kappa$, the labeling map $\alpha$, and the
  inverse-based formula `\eqref{defk1}`.
* `tildeKappa_rmul_partialId_etaTuple`, `tildeKappa_rmul_partialId_args`,
  `validKappa_rmul_partialId_etaTuple`, `validKappa_rmul_partialId_args`: Core Lemma parts (i)
  and (ii).
* `tildeAlpha_etaTuple`, `validAlpha_etaTuple`: recovery $\alpha(\eta_{vt_1\dots t_n}) = v$.
* `tildeKappa_rmul_partialId_of_le`, `validKappa_rmul_partialId_of_le`: projection reduction
  $\kappa(b) \cdot \pi_{\mathrm{def}(a)} = \kappa(a)$ for $a \leq b$ in $\mathrm{BTup}(H)$.
* `tildeAlpha_eq_of_ran_subset`, `validAlpha_eq_of_ran_subset`: relaxed base-tuple evaluation
  $\alpha(t) = \kappa(b) \cdot (b^{-1} \circ t)$ whenever $\mathrm{rng}(t) \subseteq
  \mathrm{rng}(b)$.
* `tildeKappa_ne_bot`, `validKappa_ne_bot`: nonzeroness $\kappa(b) \neq \bot$.

## Source correspondence

* `arxiv.tex` Section 6.1: `ValidTerm`, `IsValidBaseTuple`,
  `validKappa`, `validAlpha`, `validKappa_eq_inf_inv`.
* `arxiv.tex` Section 6.1 (Lemma `\label{core0}`):
  `tildeKappa_rmul_partialId_etaTuple`, `tildeKappa_rmul_partialId_args`,
  `validKappa_rmul_partialId_etaTuple`, `validKappa_rmul_partialId_args`.
* `arxiv.tex` Section 6.1 (Proposition `\label{catch0}`): `tildeAlpha_etaTuple`,
  `validAlpha_etaTuple`.
* `arxiv.tex` Section 6.1 (Proposition `\label{reduce0}`): `tildeKappa_rmul_partialId_of_le`,
  `validKappa_rmul_partialId_of_le`.
* `arxiv.tex` Section 6.1 (Proposition `\label{welldef3}`): `tildeAlpha_eq_of_ran_subset`,
  `validAlpha_eq_of_ran_subset`.
* `arxiv.tex` Section 6.1 (Proposition `\label{sane0}`): `tildeKappa_ne_bot`, `validKappa_ne_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

universe u

open NamedTuple OrbitalSemilattice

/-! ### Valid ground terms $H$, $\mathrm{BTup}(H)$, $\kappa$, and $\alpha$ -/

/-- The carrier type $H \subseteq \mathrm{GT}(S^V)$ of valid ground terms over an orbital
semilattice `V`. -/
abbrev ValidTerm (V : Type u) [OrbitalSemilattice V] : Type u :=
  {t : GroundTerm V // t ∈ validTermSet V}

namespace ValidTerm

instance instNonempty (V : Type u) [OrbitalSemilattice V] : Nonempty (ValidTerm V) :=
  (validTermSet_nonempty (V := V)).to_subtype

/-- Embed a named tuple over `ValidTerm V` into `NamedTuple (GroundTerm V)` via `Subtype.val`. -/
def toGroundTuple {V : Type u} [OrbitalSemilattice V] (t : NamedTuple (ValidTerm V)) :
    NamedTuple (GroundTerm V) :=
  t.map Subtype.val

theorem toGroundTuple_def {V : Type u} [OrbitalSemilattice V] (t : NamedTuple (ValidTerm V)) :
    toGroundTuple t = t.map Subtype.val := by
  rfl

@[simp]
theorem mem_toPFun_toGroundTuple {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) (x : ℕ) (g : GroundTerm V) :
    g ∈ (toGroundTuple t).toPFun x ↔ ∃ s : ValidTerm V, s ∈ t.toPFun x ∧ s.1 = g := by
  exact mem_toPFun_map Subtype.val t x g

@[simp]
theorem dom_toGroundTuple {V : Type u} [OrbitalSemilattice V] (t : NamedTuple (ValidTerm V)) :
    (toGroundTuple t).dom = t.dom :=
  dom_map Subtype.val t

@[simp]
theorem domFinset_toGroundTuple {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) :
    (toGroundTuple t).domFinset = t.domFinset :=
  domFinset_map Subtype.val t

@[simp]
theorem ran_toGroundTuple {V : Type u} [OrbitalSemilattice V] (t : NamedTuple (ValidTerm V)) :
    (toGroundTuple t).ran = Subtype.val '' t.ran :=
  ran_map Subtype.val t

@[simp]
theorem toGroundTuple_empty {V : Type u} [OrbitalSemilattice V] :
    toGroundTuple (NamedTuple.empty : NamedTuple (ValidTerm V)) = NamedTuple.empty := by
  rw [eq_empty_iff_dom_empty, dom_toGroundTuple, dom_empty]

theorem toGroundTuple_comp {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) (f : NamedTuple ℕ) :
    toGroundTuple (t.comp f) = (toGroundTuple t).comp f :=
  (NamedTuple.map_comp Subtype.val t f).symm

theorem toGroundTuple_restrict {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) (Z : Set ℕ) :
    toGroundTuple (t.restrict Z) = (toGroundTuple t).restrict Z :=
  (NamedTuple.map_restrict Subtype.val t Z).symm

theorem toGroundTuple_astrict_preimage {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) (S : Set (GroundTerm V)) :
    toGroundTuple (t.astrict (Subtype.val ⁻¹' S)) = (toGroundTuple t).astrict S := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_toGroundTuple, mem_toPFun_astrict, Set.mem_preimage]
  constructor
  · rintro ⟨s, ⟨hsS, hst⟩, rfl⟩
    exact ⟨hsS, s, hst, rfl⟩
  · rintro ⟨hgS, s, hst, rfl⟩
    exact ⟨s, ⟨hgS, hst⟩, rfl⟩

theorem ran_toGroundTuple_subset_validTermSet {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (ValidTerm V)) : (toGroundTuple t).ran ⊆ validTermSet V := by
  intro g hg
  rw [ran_toGroundTuple] at hg
  obtain ⟨s, _, rfl⟩ := hg
  exact s.2

theorem injective_toGroundTuple_iff {V : Type u} [OrbitalSemilattice V]
    {t : NamedTuple (ValidTerm V)} :
    (toGroundTuple t).Injective ↔ t.Injective := by
  rw [injective_iff, injective_iff]
  constructor
  · intro hinj x₁ x₂ s h₁ h₂
    exact hinj x₁ x₂ s.1
      ((mem_toPFun_toGroundTuple t x₁ s.1).2 ⟨s, h₁, rfl⟩)
      ((mem_toPFun_toGroundTuple t x₂ s.1).2 ⟨s, h₂, rfl⟩)
  · intro hinj x₁ x₂ g h₁ h₂
    obtain ⟨s₁, hs₁, rfl⟩ := (mem_toPFun_toGroundTuple t x₁ g).1 h₁
    obtain ⟨s₂, hs₂, heq⟩ := (mem_toPFun_toGroundTuple t x₂ s₁.1).1 h₂
    obtain rfl : s₁ = s₂ := Subtype.ext heq.symm
    exact hinj x₁ x₂ s₁ hs₁ hs₂

theorem le_iff_toGroundTuple_le {V : Type u} [OrbitalSemilattice V]
    {t₁ t₂ : NamedTuple (ValidTerm V)} :
    t₁ ≤ t₂ ↔ toGroundTuple t₁ ≤ toGroundTuple t₂ := by
  constructor
  · intro h x g hg
    obtain ⟨s, hs, rfl⟩ := (mem_toPFun_toGroundTuple t₁ x g).1 hg
    exact (mem_toPFun_toGroundTuple t₂ x s.1).2 ⟨s, h x s hs, rfl⟩
  · intro h x s hs
    have hg : s.1 ∈ (toGroundTuple t₂).toPFun x :=
      h x s.1 ((mem_toPFun_toGroundTuple t₁ x s.1).2 ⟨s, hs, rfl⟩)
    obtain ⟨s', hs', heq⟩ := (mem_toPFun_toGroundTuple t₂ x s.1).1 hg
    exact Subtype.ext heq ▸ hs'

theorem rightInvComp_toGroundTuple {V : Type u} [OrbitalSemilattice V]
    (s t : NamedTuple (ValidTerm V)) :
    (toGroundTuple s).rightInvComp (toGroundTuple t) = s.rightInvComp t := by
  classical
  have hrightInv : ∀ a : ValidTerm V, (toGroundTuple s).rightInv a.1 = s.rightInv a := by
    intro a
    apply Part.ext
    intro y
    rw [mem_rightInv_iff, mem_rightInv_iff]
    have hran_iff : a.1 ∈ (toGroundTuple s).ran ↔ a ∈ s.ran := by
      rw [ran_toGroundTuple]
      exact ⟨fun ⟨a', ha', h⟩ ↦ Subtype.ext h ▸ ha', fun ha ↦ ⟨a, ha, rfl⟩⟩
    have hmem_iff : ∀ z, a.1 ∈ (toGroundTuple s).toPFun z ↔ a ∈ s.toPFun z := by
      intro z
      rw [mem_toPFun_toGroundTuple]
      exact ⟨fun ⟨a', ha', h⟩ ↦ Subtype.ext h ▸ ha', fun ha ↦ ⟨a, ha, rfl⟩⟩
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨hran_iff.1 h1, Nat.find_congr' (hmem_iff _).symm⟩
    · rintro ⟨h2, rfl⟩
      exact ⟨hran_iff.2 h2, Nat.find_congr' (hmem_iff _)⟩
  apply ext_mem
  intro x y
  simp only [mem_toPFun_rightInvComp, mem_toPFun_toGroundTuple]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hy⟩
    exact ⟨a, ha, hrightInv a ▸ hy⟩
  · rintro ⟨a, ha, hy⟩
    exact ⟨a.1, ⟨a, ha, rfl⟩, (hrightInv a).symm ▸ hy⟩

/-- Lift a ground-term named tuple whose range lies in `validTermSet V` to `ValidTerm V`. -/
noncomputable def ofGroundTuple {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (GroundTerm V)) (ht : t.ran ⊆ validTermSet V) : NamedTuple (ValidTerm V) where
  toPFun := fun x ↦
    ⟨(t.toPFun x).Dom, fun hx ↦
      ⟨(t.toPFun x).get hx, ht (mem_ran_iff.2 ⟨x, Part.get_mem hx⟩)⟩⟩
  dom_finite := t.dom_finite

@[simp]
theorem toGroundTuple_ofGroundTuple {V : Type u} [OrbitalSemilattice V]
    (t : NamedTuple (GroundTerm V)) (ht : t.ran ⊆ validTermSet V) :
    toGroundTuple (ofGroundTuple t ht) = t := by
  apply ext_mem
  intro x g
  rw [mem_toPFun_toGroundTuple]
  constructor
  · rintro ⟨s, hs, rfl⟩
    change s ∈ (⟨(t.toPFun x).Dom, fun hx ↦
      ⟨(t.toPFun x).get hx, ht (mem_ran_iff.2 ⟨x, Part.get_mem hx⟩)⟩⟩ : Part (ValidTerm V)) at hs
    rw [Part.mem_mk_iff] at hs
    obtain ⟨hx, rfl⟩ := hs
    exact Part.get_mem hx
  · intro hg
    have hx : (t.toPFun x).Dom := Part.dom_iff_mem.2 ⟨g, hg⟩
    refine ⟨⟨(t.toPFun x).get hx, ht (mem_ran_iff.2 ⟨x, Part.get_mem hx⟩)⟩, ?_,
      NamedTuple.mem_unique (Part.get_mem hx) hg⟩
    change _ ∈ (⟨(t.toPFun x).Dom, fun hx ↦
      ⟨(t.toPFun x).get hx, ht (mem_ran_iff.2 ⟨x, Part.get_mem hx⟩)⟩⟩ : Part (ValidTerm V))
    exact Part.mem_mk_iff.2 ⟨hx, rfl⟩

/-- The structural named tuple $\eta_t \in \mathrm{NTup}(H)$ of a valid ground term
`t : ValidTerm V`. -/
noncomputable def etaTuple {V : Type u} [OrbitalSemilattice V] (t : ValidTerm V) :
    NamedTuple (ValidTerm V) :=
  ofGroundTuple (Papers.arxiv_2206_07790.etaTuple t.1)
    (ran_etaTuple_subset_of_isSubtermClosed isSubtermClosed_validTermSet t.2)

@[simp]
theorem toGroundTuple_etaTuple {V : Type u} [OrbitalSemilattice V] (t : ValidTerm V) :
    toGroundTuple (etaTuple t) = Papers.arxiv_2206_07790.etaTuple t.1 :=
  toGroundTuple_ofGroundTuple _ _

end ValidTerm

section

variable {V : Type u} [OrbitalSemilattice V]

/-- A named tuple `b : NamedTuple (ValidTerm V)` is a base tuple in $\mathrm{BTup}(H)$ if its
underlying ground-term tuple is a base tuple. -/
def IsValidBaseTuple (b : NamedTuple (ValidTerm V)) : Prop :=
  IsBaseTuple (ValidTerm.toGroundTuple b)

theorem isValidBaseTuple_iff {b : NamedTuple (ValidTerm V)} :
    IsValidBaseTuple b ↔ IsBaseTuple (ValidTerm.toGroundTuple b) := Iff.rfl

/-- Restricted valuation $\kappa : \mathrm{NTup}(H) \to V$ induced by $\tilde{\kappa}$. -/
noncomputable def validKappa (b : NamedTuple (ValidTerm V)) : V :=
  tildeKappa (ValidTerm.toGroundTuple b)

theorem validKappa_def (b : NamedTuple (ValidTerm V)) :
    validKappa b = tildeKappa (ValidTerm.toGroundTuple b) := by
  rfl

@[simp]
theorem validKappa_empty : validKappa (NamedTuple.empty : NamedTuple (ValidTerm V)) = ⊤ := by
  rw [validKappa_def, ValidTerm.toGroundTuple_empty, tildeKappa_empty]

/-- Restricted labeling $\alpha : \mathrm{NTup}(H) \to V$ induced by $\tilde{\alpha}$. -/
noncomputable def validAlpha (t : NamedTuple (ValidTerm V)) : V :=
  tildeAlpha (ValidTerm.toGroundTuple t)

theorem validAlpha_def (t : NamedTuple (ValidTerm V)) :
    validAlpha t = tildeAlpha (ValidTerm.toGroundTuple t) := by
  rfl

@[simp]
theorem validAlpha_empty : validAlpha (NamedTuple.empty : NamedTuple (ValidTerm V)) = ⊤ := by
  rw [validAlpha_def, ValidTerm.toGroundTuple_empty, tildeAlpha_empty]

/-- For every valid ground term `t ∈ H`, its structural tuple $\eta_t$ is injective. -/
theorem injective_etaTuple_of_mem_validTermSet {t : GroundTerm V} (ht : t ∈ validTermSet V) :
    (etaTuple t).Injective := by
  cases t with
  | app n v hv args =>
    exact (injective_etaTuple_iff n v hv args).2 (mem_validTermSet_iff.1 ht).2.1

/-- Explicit formula `\eqref{defk1}` for $\kappa(b)$ on `NamedTuple (ValidTerm V)`. -/
theorem validKappa_eq_inf_inv (b : NamedTuple (ValidTerm V)) :
    validKappa b =
      b.ranFinset.inf (fun t ↦
        OrbitalSemilattice.rmul t.1.head ((ValidTerm.etaTuple t).rightInvComp b)) := by
  classical
  rw [validKappa_def, tildeKappa_def]
  have hran : (ValidTerm.toGroundTuple b).ranFinset = b.ranFinset.image Subtype.val := by
    ext g
    simp [ValidTerm.ran_toGroundTuple]
  rw [hran, Finset.inf_image]
  refine Finset.inf_congr rfl fun t _ ↦ ?_
  dsimp only [Function.comp_def]
  have hcomp :
      (etaTuple t.1).rightInvComp (ValidTerm.toGroundTuple b) =
        (ValidTerm.etaTuple t).rightInvComp b := by
    rw [← ValidTerm.toGroundTuple_etaTuple t, ValidTerm.rightInvComp_toGroundTuple]
  rw [hcomp]

/-! ### Core Lemma and Proposition -/

private theorem rightInvComp_eq_partialId_of_le_injective {G : Type*}
    {a u : NamedTuple G} (ha : a.Injective) (hle : u ≤ a) :
    a.rightInvComp u = partialId u.domFinset := by
  apply ext_mem
  intro x y
  rw [mem_toPFun_rightInvComp_of_injective ha, mem_toPFun_partialId,
    NamedTuple.mem_domFinset, NamedTuple.mem_dom_iff]
  constructor
  · rintro ⟨g, hgu, hga⟩
    obtain rfl := injective_iff.1 ha x y g (hle x g hgu) hga
    exact ⟨⟨g, hgu⟩, rfl⟩
  · rintro ⟨⟨g, hgu⟩, rfl⟩
    exact ⟨g, hgu, hle x g hgu⟩

private theorem core_lemma_aux {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V}
    (ht : GroundTerm.app n v hv args ∈ validTermSet V)
    {b : NamedTuple (GroundTerm V)} (hb : IsBaseTuple b)
    (hran : b.ran = subtermClosure {GroundTerm.app n v hv args})
    (heta : etaTuple (GroundTerm.app n v hv args) ≤ b) :
    OrbitalSemilattice.rmul (tildeKappa b) (partialId (Finset.range (n + 1))) = v ∧
    OrbitalSemilattice.rmul (tildeKappa b)
      (partialId (b.astrict (subtermClosure (Set.range args))).domFinset) =
      tildeKappa (b.astrict (subtermClosure (Set.range args))) := by
  classical
  obtain ⟨hb_inj, _⟩ := isBaseTuple_iff.1 hb
  set t₀ : GroundTerm V := GroundTerm.app n v hv args
  set S : Set (GroundTerm V) := subtermClosure (Set.range args)
  set a : NamedTuple (GroundTerm V) := b.astrict S
  have ha_base : IsBaseTuple a := isBaseTuple_astrict hb (isSubtermClosed_subtermClosure _)
  obtain ⟨ha_inj, ha_closed⟩ := isBaseTuple_iff.1 ha_base
  have hS_sub : S ⊆ b.ran := by
    rw [hran, subtermClosure_app]
    exact Set.subset_insert t₀ S
  have ha_ran : a.ran = S := by
    rw [ran_astrict, Set.inter_eq_right.2 hS_sub]
  have ht₀_not_S : t₀ ∉ S := not_mem_subtermClosure_args n v hv args
  have ht₀_b_n : t₀ ∈ b.toPFun n := heta n t₀ (mem_toPFun_etaTuple_last n v hv args)
  have ha_dom : a.dom = b.dom \ {n} := by
    ext x
    simp only [a, dom_astrict, mem_preimage_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      NamedTuple.mem_dom_iff]
    constructor
    · rintro ⟨s, hsS, hsb⟩
      refine ⟨⟨s, hsb⟩, ?_⟩
      rintro rfl
      obtain rfl := NamedTuple.mem_unique hsb ht₀_b_n
      exact ht₀_not_S hsS
    · rintro ⟨⟨s, hsb⟩, hxn⟩
      have hs_ran : s ∈ b.ran := mem_ran_iff.2 ⟨x, hsb⟩
      rw [hran, subtermClosure_app] at hs_ran
      rcases hs_ran with rfl | hsS
      · exact (hxn (injective_iff.1 hb_inj x n _ hsb ht₀_b_n)).elim
      · exact ⟨s, hsS, hsb⟩
  have hb_ran_app : b.ran = insert t₀ S := hran.trans (subtermClosure_app n v hv args)
  have hranFin : b.ranFinset = insert t₀ a.ranFinset := by
    ext s
    simp only [mem_ranFinset, hb_ran_app, ha_ran, Finset.mem_insert, Set.mem_insert_iff]
  have heta_inj : (etaTuple t₀).Injective := injective_etaTuple_of_mem_validTermSet ht
  have ht₀_arity : t₀.arity = n := GroundTerm.arity_app n v hv args
  have heta_comp_b : (etaTuple t₀).rightInvComp b = partialId (Finset.range (n + 1)) := by
    have h := rightInvComp_of_le_injective heta_inj heta hb_inj
    rwa [domFinset_etaTuple, ht₀_arity] at h
  have hv_dom_coe : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) = OrbitalSemilattice.dom v :=
    hv.symm
  have hkappa_b : tildeKappa b = tildeKappa a ⊓ v := by
    rw [tildeKappa_def, hranFin, Finset.inf_insert]
    have hhead : t₀.head = v := GroundTerm.head_app n v hv args
    have hfirst : OrbitalSemilattice.rmul t₀.head ((etaTuple t₀).rightInvComp b) = v := by
      rw [hhead, heta_comp_b, OrbitalSemilattice.rmul_partialId_dom hv_dom_coe]
    have hrest :
        a.ranFinset.inf (fun s ↦ OrbitalSemilattice.rmul s.head ((etaTuple s).rightInvComp b)) =
          tildeKappa a := by
      rw [tildeKappa_def]
      refine Finset.inf_congr rfl fun s hs ↦ ?_
      rw [rightInvComp_etaTuple_eq_of_le hb_inj ha_closed (astrict_le b S)
        ((mem_ranFinset a s).1 hs)]
    rw [hfirst, hrest, inf_comm]
  have hvalid := mem_validTermSet_iff.1 ht
  have hargs_le_a : NamedTuple.ofFin args ≤ a := by
    intro x s hxs
    rw [mem_toPFun_ofFin] at hxs
    obtain ⟨hx, rfl⟩ := hxs
    have hs_eta : args ⟨x, hx⟩ ∈ (etaTuple t₀).toPFun x :=
      (mem_toPFun_etaTuple n v hv args x (args ⟨x, hx⟩)).2 (Or.inl ⟨hx, rfl⟩)
    have hs_S : args ⟨x, hx⟩ ∈ S :=
      subset_subtermClosure (Set.range args) ⟨⟨x, hx⟩, rfl⟩
    exact (mem_toPFun_astrict b S x _).2 ⟨hs_S, heta x _ hs_eta⟩
  have ha_comp_args : a.rightInvComp (NamedTuple.ofFin args) = partialId (Finset.range n) := by
    simpa [domFinset_ofFin] using rightInvComp_eq_partialId_of_le_injective ha_inj hargs_le_a
  have hcore4 :
      OrbitalSemilattice.rmul v (partialId (Finset.range n)) =
        OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range n)) := by
    rw [hvalid.2.2, tildeAlpha_eq_of_ran_eq ha_base (by rw [ha_ran, ran_ofFin]), ha_comp_args]
  have hrange_sub_a : (Finset.range n : Set ℕ) ⊆ a.dom := by
    rw [← dom_ofFin args]
    exact dom_subset_of_le hargs_le_a
  have hn_not_a : n ∉ a.dom := by
    rw [ha_dom]
    intro hn
    exact hn.2 rfl
  have ha_inter_range :
      (Finset.range (n + 1) : Set ℕ) ∩ a.dom = (Finset.range n : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hx, hxa⟩
      by_cases hlt : x < n
      · exact hlt
      · have hxn : x = n := by omega
        exact (hn_not_a (hxn ▸ hxa)).elim
    · intro hx
      exact ⟨Nat.lt_succ_of_lt hx, hrange_sub_a (Finset.mem_coe.2 (Finset.mem_range.2 hx))⟩
  have hka_proj :
      OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range (n + 1))) =
        OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range n)) := by
    by_cases hka : tildeKappa a = ⊥
    · rw [hka, bot_rmul, bot_rmul]
    · have hdom_ka : OrbitalSemilattice.dom (tildeKappa a) = a.dom :=
        dom_tildeKappa ha_base hka
      have hastr :
          (partialId (Finset.range (n + 1))).astrict (OrbitalSemilattice.dom (tildeKappa a)) =
            partialId (Finset.range n) :=
        astrict_partialId (Finset.range (n + 1)) _ (Finset.range n)
          (by rw [hdom_ka, ha_inter_range])
      rw [rmul_astrict_dom (tildeKappa a) (partialId (Finset.range (n + 1))), hastr]
  have hv_proj_a :
      OrbitalSemilattice.rmul v (partialId a.domFinset) =
        OrbitalSemilattice.rmul v (partialId (Finset.range n)) := by
    have hastr :
        (partialId a.domFinset).astrict (OrbitalSemilattice.dom v) =
          partialId (Finset.range n) :=
      astrict_partialId a.domFinset _ (Finset.range n) (by
        rw [NamedTuple.coe_domFinset, hv, Set.inter_comm]
        exact ha_inter_range.symm)
    rw [rmul_astrict_dom v (partialId a.domFinset), hastr]
  constructor
  · calc
      OrbitalSemilattice.rmul (tildeKappa b) (partialId (Finset.range (n + 1)))
          = OrbitalSemilattice.rmul (v ⊓ tildeKappa a) (partialId (Finset.range (n + 1))) := by
            rw [hkappa_b, inf_comm]
      _ = v ⊓ OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range (n + 1))) :=
            inf_rmul_partialId hv.subset
      _ = v ⊓ OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range n)) := by
            rw [hka_proj]
      _ = v ⊓ OrbitalSemilattice.rmul v (partialId (Finset.range n)) := by
            rw [← hcore4]
      _ = v := inf_eq_left.2 (le_rmul_partialId v (Finset.range n))
  · by_cases hka : tildeKappa a = ⊥
    · rw [hkappa_b, hka, bot_inf_eq, bot_rmul]
    · have hdom_ka : OrbitalSemilattice.dom (tildeKappa a) ⊆ (a.domFinset : Set ℕ) := by
        rw [dom_tildeKappa ha_base hka, NamedTuple.coe_domFinset]
      calc
        OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset)
            = OrbitalSemilattice.rmul (tildeKappa a ⊓ v) (partialId a.domFinset) := by
              rw [hkappa_b]
        _ = tildeKappa a ⊓ OrbitalSemilattice.rmul v (partialId a.domFinset) :=
              inf_rmul_partialId hdom_ka
        _ = tildeKappa a ⊓ OrbitalSemilattice.rmul v (partialId (Finset.range n)) := by
              rw [hv_proj_a]
        _ = tildeKappa a ⊓ OrbitalSemilattice.rmul (tildeKappa a) (partialId (Finset.range n)) := by
              rw [hcore4]
        _ = tildeKappa a := inf_eq_left.2 (le_rmul_partialId (tildeKappa a) (Finset.range n))

/-- Core Lemma part (i) (`arxiv.tex`, Lemma `\label{core0}` `\label{core1}`): if $b$ is a base
tuple with $\mathrm{rng}(b) = \{vt_1\dots t_n\}^\downarrow$ extending $\eta_{vt_1\dots t_n}$ for
$vt_1\dots t_n \in H$, then $\kappa(b) \cdot \pi_{\{x_1, \dots, x_{n+1}\}} = v$. -/
theorem tildeKappa_rmul_partialId_etaTuple {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V}
    (ht : GroundTerm.app n v hv args ∈ validTermSet V)
    {b : NamedTuple (GroundTerm V)} (hb : IsBaseTuple b)
    (hran : b.ran = subtermClosure {GroundTerm.app n v hv args})
    (heta : etaTuple (GroundTerm.app n v hv args) ≤ b) :
    OrbitalSemilattice.rmul (tildeKappa b) (partialId (Finset.range (n + 1))) = v :=
  (core_lemma_aux ht hb hran heta).1

/-- Core Lemma part (ii) (`arxiv.tex`, Lemma `\label{core0}` `\label{core2}`): under the same
assumptions, $\kappa(b) \cdot \pi_{\mathrm{def}(a)} = \kappa(a)$ where
$a := b|^{\{t_1, \dots, t_n\}^\downarrow}$. -/
theorem tildeKappa_rmul_partialId_args {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V}
    (ht : GroundTerm.app n v hv args ∈ validTermSet V)
    {b : NamedTuple (GroundTerm V)} (hb : IsBaseTuple b)
    (hran : b.ran = subtermClosure {GroundTerm.app n v hv args})
    (heta : etaTuple (GroundTerm.app n v hv args) ≤ b) :
    OrbitalSemilattice.rmul (tildeKappa b)
      (partialId (b.astrict (subtermClosure (Set.range args))).domFinset) =
      tildeKappa (b.astrict (subtermClosure (Set.range args))) :=
  (core_lemma_aux ht hb hran heta).2

/-- Core Lemma part (i) stated directly on `ValidTerm V` (`arxiv.tex`). -/
theorem validKappa_rmul_partialId_etaTuple (t : ValidTerm V)
    {b : NamedTuple (ValidTerm V)} (hb : IsValidBaseTuple b)
    (hran : (ValidTerm.toGroundTuple b).ran = subtermClosure {t.1})
    (heta : ValidTerm.etaTuple t ≤ b) :
    OrbitalSemilattice.rmul (validKappa b) (partialId (Finset.range (t.1.arity + 1))) =
      t.1.head := by
  rcases t with ⟨⟨n, v, hv, args⟩, ht⟩
  rw [GroundTerm.arity_app, GroundTerm.head_app, validKappa_def]
  have heta' : etaTuple (GroundTerm.app n v hv args) ≤ ValidTerm.toGroundTuple b := by
    have h := ValidTerm.le_iff_toGroundTuple_le.1 heta
    rwa [ValidTerm.toGroundTuple_etaTuple] at h
  exact tildeKappa_rmul_partialId_etaTuple ht hb hran heta'

/-- Core Lemma part (ii) stated directly on `ValidTerm V` (`arxiv.tex`). -/
theorem validKappa_rmul_partialId_args {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V}
    (ht : GroundTerm.app n v hv args ∈ validTermSet V)
    {b : NamedTuple (ValidTerm V)} (hb : IsValidBaseTuple b)
    (hran : (ValidTerm.toGroundTuple b).ran = subtermClosure {GroundTerm.app n v hv args})
    (heta : ValidTerm.etaTuple ⟨GroundTerm.app n v hv args, ht⟩ ≤ b) :
    let a := b.astrict (Subtype.val ⁻¹' subtermClosure (Set.range args))
    OrbitalSemilattice.rmul (validKappa b) (partialId a.domFinset) = validKappa a := by
  intro a
  have heta' : etaTuple (GroundTerm.app n v hv args) ≤ ValidTerm.toGroundTuple b := by
    have h := ValidTerm.le_iff_toGroundTuple_le.1 heta
    rwa [ValidTerm.toGroundTuple_etaTuple] at h
  have ha_eq : ValidTerm.toGroundTuple a =
      (ValidTerm.toGroundTuple b).astrict (subtermClosure (Set.range args)) :=
    ValidTerm.toGroundTuple_astrict_preimage b _
  have hdom_a : a.domFinset =
      ((ValidTerm.toGroundTuple b).astrict (subtermClosure (Set.range args))).domFinset := by
    rw [← ValidTerm.domFinset_toGroundTuple a, ha_eq]
  rw [validKappa_def, validKappa_def, ha_eq, hdom_a]
  exact tildeKappa_rmul_partialId_args ht hb hran heta'

/-- Proposition `\label{catch0}` (`arxiv.tex` lines 1041–1050): for every valid ground term
$vt_1\dots t_n \in H$, $\tilde{\alpha}(\eta_{vt_1\dots t_n}) = v$. -/
theorem tildeAlpha_etaTuple {t : GroundTerm V} (ht : t ∈ validTermSet V) :
    tildeAlpha (etaTuple t) = t.head := by
  cases t with
  | app n v hv args =>
    set t₀ : GroundTerm V := GroundTerm.app n v hv args
    have heta_inj : (etaTuple t₀).Injective := injective_etaTuple_of_mem_validTermSet ht
    have heta_sub : (etaTuple t₀).ran ⊆ subtermClosure {t₀} :=
      ran_etaTuple_subset_of_isSubtermClosed (isSubtermClosed_subtermClosure {t₀})
        (subset_subtermClosure {t₀} (Set.mem_singleton t₀))
    obtain ⟨b, hb_inj, heta_le, hb_ran⟩ :=
      exists_injective_extend heta_inj (subtermClosure_finite (Set.finite_singleton t₀)) heta_sub
    have hb_base : IsBaseTuple b :=
      isBaseTuple_iff.2 ⟨hb_inj, hb_ran ▸ isSubtermClosed_subtermClosure {t₀}⟩
    have hsub_eq : subtermClosure (etaTuple t₀).ran = subtermClosure {t₀} := by
      apply Set.Subset.antisymm
      · exact subtermClosure_minimal heta_sub (isSubtermClosed_subtermClosure {t₀})
      · exact subtermClosure_mono (by
          rw [ran_etaTuple]
          exact Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    have ht₀_arity : t₀.arity = n := GroundTerm.arity_app n v hv args
    have hb_comp : b.rightInvComp (etaTuple t₀) = partialId (Finset.range (n + 1)) := by
      have h := rightInvComp_eq_partialId_of_le_injective hb_inj heta_le
      rwa [domFinset_etaTuple, ht₀_arity] at h
    rw [GroundTerm.head_app, tildeAlpha_eq_of_ran_eq hb_base (hb_ran.trans hsub_eq.symm), hb_comp]
    exact tildeKappa_rmul_partialId_etaTuple ht hb_base hb_ran heta_le

/-- Proposition `\label{catch0}` stated on `ValidTerm V`: $\alpha(\eta_t) = v$ for every
`t : ValidTerm V`. -/
@[simp]
theorem validAlpha_etaTuple (t : ValidTerm V) :
    validAlpha (ValidTerm.etaTuple t) = t.1.head := by
  rw [validAlpha_def, ValidTerm.toGroundTuple_etaTuple]
  exact tildeAlpha_etaTuple t.2

/-! ### Projection reduction, relaxed evaluation, and
nonzeroness -/

private theorem reduce_special_case {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V}
    (ht : GroundTerm.app n v hv args ∈ validTermSet V)
    {b : NamedTuple (GroundTerm V)} (hb : IsBaseTuple b)
    (hran : b.ran = subtermClosure {GroundTerm.app n v hv args}) :
    let a := b.astrict (subtermClosure (Set.range args))
    OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset) = tildeKappa a := by
  intro a
  obtain ⟨hb_inj, _⟩ := isBaseTuple_iff.1 hb
  set t₀ : GroundTerm V := GroundTerm.app n v hv args
  set S : Set (GroundTerm V) := subtermClosure (Set.range args)
  have heta_inj : (etaTuple t₀).Injective := injective_etaTuple_of_mem_validTermSet ht
  have heta_sub : (etaTuple t₀).ran ⊆ subtermClosure {t₀} :=
    ran_etaTuple_subset_of_isSubtermClosed (isSubtermClosed_subtermClosure {t₀})
      (subset_subtermClosure {t₀} (Set.mem_singleton t₀))
  obtain ⟨bHat, hbHat_inj, heta_le, hbHat_ran⟩ :=
    exists_injective_extend heta_inj (subtermClosure_finite (Set.finite_singleton t₀)) heta_sub
  have hbHat_base : IsBaseTuple bHat :=
    isBaseTuple_iff.2 ⟨hbHat_inj, hbHat_ran ▸ isSubtermClosed_subtermClosure {t₀}⟩
  set aHat : NamedTuple (GroundTerm V) := bHat.astrict S
  have ha_base : IsBaseTuple a := isBaseTuple_astrict hb (isSubtermClosed_subtermClosure _)
  obtain ⟨ha_inj, _⟩ := isBaseTuple_iff.1 ha_base
  have haHat_base : IsBaseTuple aHat :=
    isBaseTuple_astrict hbHat_base (isSubtermClosed_subtermClosure _)
  obtain ⟨haHat_inj, _⟩ := isBaseTuple_iff.1 haHat_base
  have hS_sub : S ⊆ subtermClosure {t₀} := by
    rw [subtermClosure_app]
    exact Set.subset_insert t₀ S
  have ha_ran : a.ran = S := by
    change (b.astrict S).ran = S
    rw [ran_astrict, hran, Set.inter_eq_right.2 hS_sub]
  have haHat_ran : aHat.ran = S := by
    rw [ran_astrict, hbHat_ran, Set.inter_eq_right.2 hS_sub]
  have h_ran_b : bHat.ran = b.ran := hbHat_ran.trans hran.symm
  have h_ran_a : aHat.ran = a.ran := haHat_ran.trans ha_ran.symm
  let ξb : NamedTuple ℕ := bHat.rightInvComp b
  let ξa : NamedTuple ℕ := aHat.rightInvComp a
  have hξb_inj : ξb.Injective := injective_rightInvComp hb_inj
  have hξb_ran : ξb.ran = bHat.dom := ran_rightInvComp_of_injective_eq_ran hbHat_inj h_ran_b
  have hb_eq : bHat.comp ξb = b := comp_rightInvComp_of_ran_subset h_ran_b.symm.subset
  have hξa_inj : ξa.Injective := injective_rightInvComp ha_inj
  have hξa_ran : ξa.ran = aHat.dom := ran_rightInvComp_of_injective_eq_ran haHat_inj h_ran_a
  have ha_eq : aHat.comp ξa = a := comp_rightInvComp_of_ran_subset h_ran_a.symm.subset
  have ha_le_b : a ≤ b := astrict_le b S
  have hb_res_a : b.restrict a.dom = a := le_iff_restrict.1 ha_le_b
  have hswitch1 : ξb.comp (partialId a.domFinset) = ξa := by
    change (bHat.rightInvComp b).comp (partialId a.domFinset) = aHat.rightInvComp a
    rw [rightInvComp_comp, comp_partialId_eq_restrict, NamedTuple.coe_domFinset, hb_res_a]
    apply ext_mem
    intro x y
    rw [mem_toPFun_rightInvComp_of_injective hbHat_inj,
      mem_toPFun_rightInvComp_of_injective haHat_inj]
    constructor
    · rintro ⟨s, hsa, hsbHat⟩
      have hsS : s ∈ S := ha_ran ▸ mem_ran_iff.2 ⟨x, hsa⟩
      exact ⟨s, hsa, (mem_toPFun_astrict bHat S y s).2 ⟨hsS, hsbHat⟩⟩
    · rintro ⟨s, hsa, hsaHat⟩
      exact ⟨s, hsa, (astrict_le bHat S) y s hsaHat⟩
  have hswitch :
      ξb.comp (partialId a.domFinset) = (partialId aHat.domFinset).comp ξa := by
    rw [hswitch1, partialId_comp_eq_astrict, NamedTuple.coe_domFinset,
      astrict_eq_self_of_ran_subset hξa_ran.subset]
  calc
    OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset)
        = OrbitalSemilattice.rmul (tildeKappa (bHat.comp ξb)) (partialId a.domFinset) := by
          rw [hb_eq]
    _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul (tildeKappa bHat) ξb)
          (partialId a.domFinset) := by
          rw [tildeKappa_comp_bijection hbHat_base hξb_inj hξb_ran]
    _ = OrbitalSemilattice.rmul (tildeKappa bHat) (ξb.comp (partialId a.domFinset)) :=
          rmul_comp _ _ _
    _ = OrbitalSemilattice.rmul (tildeKappa bHat) ((partialId aHat.domFinset).comp ξa) := by
          rw [hswitch]
    _ = OrbitalSemilattice.rmul
          (OrbitalSemilattice.rmul (tildeKappa bHat) (partialId aHat.domFinset)) ξa :=
          (rmul_comp _ _ _).symm
    _ = OrbitalSemilattice.rmul (tildeKappa aHat) ξa := by
          rw [tildeKappa_rmul_partialId_args ht hbHat_base hbHat_ran heta_le]
    _ = tildeKappa (aHat.comp ξa) :=
          (tildeKappa_comp_bijection haHat_base hξa_inj hξa_ran).symm
    _ = tildeKappa a := by rw [ha_eq]

private theorem reduce_extended_case {a b : NamedTuple (GroundTerm V)}
    (ha : IsBaseTuple a) (hb : IsBaseTuple b) (hb_valid : b.ran ⊆ validTermSet V)
    {t₀ : GroundTerm V} (ht₀_b : t₀ ∈ b.ran) (ht₀_na : t₀ ∉ a.ran)
    (ha_eq : a = b.astrict (b.ran \ {t₀})) :
    OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset) = tildeKappa a := by
  obtain ⟨_, ha_closed⟩ := isBaseTuple_iff.1 ha
  obtain ⟨_, hb_closed⟩ := isBaseTuple_iff.1 hb
  have ht₀_valid : t₀ ∈ validTermSet V := hb_valid ht₀_b
  cases t₀ with
  | app n v hv args =>
    set t₀ : GroundTerm V := GroundTerm.app n v hv args
    set S_t : Set (GroundTerm V) := subtermClosure {t₀}
    set S_args : Set (GroundTerm V) := subtermClosure (Set.range args)
    set bStar : NamedTuple (GroundTerm V) := b.astrict S_t
    set aStar : NamedTuple (GroundTerm V) := a.astrict S_args
    have hbStar_base : IsBaseTuple bStar :=
      isBaseTuple_astrict hb (isSubtermClosed_subtermClosure _)
    have haStar_base : IsBaseTuple aStar :=
      isBaseTuple_astrict ha (isSubtermClosed_subtermClosure _)
    have hSt_eq : S_t = insert t₀ S_args := subtermClosure_app n v hv args
    have hSt_sub_b : S_t ⊆ b.ran :=
      subtermClosure_minimal (Set.singleton_subset_iff.2 ht₀_b) hb_closed
    have hbStar_ran : bStar.ran = S_t := by
      rw [ran_astrict, Set.inter_eq_right.2 hSt_sub_b]
    have hargs_sub_a : Set.range args ⊆ a.ran := by
      rintro _ ⟨i, rfl⟩
      rw [ha_eq, ran_astrict]
      exact ⟨isSubtermClosed_iff.1 hb_closed ht₀_b i, isSubtermClosed_iff.1 hb_closed ht₀_b i,
        fun h ↦ GroundTerm.ne_arg n v hv args i (Set.mem_singleton_iff.1 h).symm⟩
    have hSargs_sub_a : S_args ⊆ a.ran := subtermClosure_minimal hargs_sub_a ha_closed
    have haStar_ran : aStar.ran = S_args := by
      rw [ran_astrict, Set.inter_eq_right.2 hSargs_sub_a]
    have ha_le_b : a ≤ b := ha_eq ▸ astrict_le b _
    have haStar_eq_bStar : aStar = bStar.astrict S_args := by
      change a.astrict S_args = (b.astrict S_t).astrict S_args
      rw [ha_eq, astrict_astrict, astrict_astrict]
      congr 1
      ext s
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, _⟩, hs_args⟩
        exact ⟨hSt_eq ▸ Or.inr hs_args, hs_args⟩
      · rintro ⟨hsSt, hs_args⟩
        refine ⟨⟨hSt_sub_b hsSt, ?_⟩, hs_args⟩
        rintro rfl
        exact not_mem_subtermClosure_args n v hv args hs_args
    have hoplus_b : NamedTuple.IsOplus b a bStar := by
      rw [isOplus_iff]
      refine ⟨ha_le_b, astrict_le b S_t, ?_⟩
      ext s
      simp only [Set.mem_union, ha_eq, ran_astrict, hbStar_ran, Set.mem_inter_iff,
        Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hsb
        by_cases hst : s = t₀
        · exact Or.inr (hst ▸ subset_subtermClosure {t₀} (Set.mem_singleton t₀))
        · exact Or.inl ⟨hsb, hsb, hst⟩
      · rintro (⟨hsb, _⟩ | hsSt)
        · exact hsb
        · exact hSt_sub_b hsSt
    have hoplus_a : NamedTuple.IsOplus a a aStar :=
      isOplus_iff.2 ⟨le_rfl, astrict_le a S_args, by
        rw [haStar_ran]
        exact (Set.union_eq_left.2 hSargs_sub_a).symm⟩
    have hkb_eq : tildeKappa b = tildeKappa a ⊓ tildeKappa bStar :=
      tildeKappa_of_isOplus hb ha hbStar_base hoplus_b
    have hka_eq : tildeKappa a = tildeKappa a ⊓ tildeKappa aStar :=
      tildeKappa_of_isOplus ha ha haStar_base hoplus_a
    have hspec :
        OrbitalSemilattice.rmul (tildeKappa bStar) (partialId aStar.domFinset) =
          tildeKappa aStar := by
      rw [haStar_eq_bStar]
      exact reduce_special_case ht₀_valid hbStar_base hbStar_ran
    by_cases hka_bot : tildeKappa a = ⊥
    · rw [hkb_eq, hka_bot, bot_inf_eq, bot_rmul]
    · have hdom_ka : OrbitalSemilattice.dom (tildeKappa a) ⊆ (a.domFinset : Set ℕ) := by
        rw [dom_tildeKappa ha hka_bot, NamedTuple.coe_domFinset]
      have ha_inter_bStar : a.dom ∩ bStar.dom = aStar.dom := by
        ext x
        simp only [aStar, bStar, dom_astrict, mem_preimage_iff, Set.mem_inter_iff,
          NamedTuple.mem_dom_iff]
        constructor
        · rintro ⟨⟨s₁, hs₁a⟩, ⟨s₂, hs₂St, hs₂b⟩⟩
          obtain rfl : s₁ = s₂ := NamedTuple.mem_unique (ha_le_b x s₁ hs₁a) hs₂b
          rw [hSt_eq] at hs₂St
          rcases hs₂St with hst | hs_args
          · exact (ht₀_na (mem_ran_iff.2 ⟨x, hst ▸ hs₁a⟩)).elim
          · exact ⟨s₁, hs_args, hs₁a⟩
        · rintro ⟨s, hs_args, hsa⟩
          exact ⟨⟨s, hsa⟩, ⟨s, hSt_eq ▸ Or.inr hs_args, ha_le_b x s hsa⟩⟩
      have hbStar_proj :
          OrbitalSemilattice.rmul (tildeKappa bStar) (partialId a.domFinset) =
            OrbitalSemilattice.rmul (tildeKappa bStar) (partialId aStar.domFinset) := by
        by_cases hkbStar : tildeKappa bStar = ⊥
        · rw [hkbStar, bot_rmul, bot_rmul]
        · have hdom_kbStar : OrbitalSemilattice.dom (tildeKappa bStar) = bStar.dom :=
            dom_tildeKappa hbStar_base hkbStar
          have hastr :
              (partialId a.domFinset).astrict (OrbitalSemilattice.dom (tildeKappa bStar)) =
                partialId aStar.domFinset :=
            astrict_partialId a.domFinset _ aStar.domFinset (by
              rw [NamedTuple.coe_domFinset, NamedTuple.coe_domFinset, hdom_kbStar, ha_inter_bStar])
          rw [rmul_astrict_dom (tildeKappa bStar) (partialId a.domFinset), hastr]
      calc
        OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset)
            = OrbitalSemilattice.rmul (tildeKappa a ⊓ tildeKappa bStar)
                (partialId a.domFinset) := by
              rw [hkb_eq]
        _ = tildeKappa a ⊓ OrbitalSemilattice.rmul (tildeKappa bStar) (partialId a.domFinset) :=
              inf_rmul_partialId hdom_ka
        _ = tildeKappa a ⊓ OrbitalSemilattice.rmul (tildeKappa bStar)
              (partialId aStar.domFinset) := by
              rw [hbStar_proj]
        _ = tildeKappa a ⊓ tildeKappa aStar := by rw [hspec]
        _ = tildeKappa a := hka_eq.symm

private theorem exists_min_height_sdiff {D : Finset (GroundTerm V)} (hD : D.Nonempty) :
    ∃ t ∈ D, ∀ s ∈ D, t.height ≤ s.height := by
  obtain ⟨t₀, ht₀⟩ := hD
  have himg : (D.image GroundTerm.height).Nonempty := ⟨t₀.height, Finset.mem_image_of_mem _ ht₀⟩
  let m : ℕ := (D.image GroundTerm.height).min' himg
  have hm : m ∈ D.image GroundTerm.height := Finset.min'_mem _ himg
  obtain ⟨t, htD, htm⟩ := Finset.mem_image.1 hm
  refine ⟨t, htD, fun s hsD ↦ ?_⟩
  rw [htm]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsD)

/-- Proposition `\label{reduce0}` (`arxiv.tex` lines 1051–1088): for any base tuples
$a, b \in \mathrm{BTup}(H)$ with $a \leq b$, $\kappa(b) \cdot \pi_{\mathrm{def}(a)} = \kappa(a)$. -/
theorem tildeKappa_rmul_partialId_of_le {a b : NamedTuple (GroundTerm V)}
    (ha : IsBaseTuple a) (hb : IsBaseTuple b) (hb_valid : b.ran ⊆ validTermSet V)
    (hle : a ≤ b) :
    OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset) = tildeKappa a := by
  classical
  suffices ∀ k (a b : NamedTuple (GroundTerm V)),
      (b.ranFinset \ a.ranFinset).card = k →
      IsBaseTuple a → IsBaseTuple b → b.ran ⊆ validTermSet V → a ≤ b →
      OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset) = tildeKappa a from
    this (b.ranFinset \ a.ranFinset).card a b rfl ha hb hb_valid hle
  intro k
  induction k with
  | zero =>
    intro a b hcard ha hb _ hle
    obtain ⟨hb_inj, _⟩ := isBaseTuple_iff.1 hb
    have hran_sub : b.ranFinset ⊆ a.ranFinset :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hcard)
    have hdom_eq : a.dom = b.dom := by
      apply Set.Subset.antisymm (dom_subset_of_le hle)
      intro x hxb
      obtain ⟨s, hsb⟩ := NamedTuple.mem_dom_iff.1 hxb
      have hsa_ran : s ∈ a.ran :=
        (mem_ranFinset a s).1 (hran_sub ((mem_ranFinset b s).2 (mem_ran_iff.2 ⟨x, hsb⟩)))
      obtain ⟨x', hsx'⟩ := mem_ran_iff.1 hsa_ran
      obtain rfl := injective_iff.1 hb_inj x x' s hsb (hle x' s hsx')
      exact NamedTuple.mem_dom_iff.2 ⟨s, hsx'⟩
    have hab : a = b := by
      rw [← le_iff_restrict.1 hle, hdom_eq, restrict_dom]
    subst hab
    by_cases hka : tildeKappa a = ⊥
    · rw [hka, bot_rmul]
    · exact rmul_partialId_dom ((NamedTuple.coe_domFinset a).trans (dom_tildeKappa ha hka).symm)
  | succ k ih =>
    intro a b hcard ha hb hb_valid hle
    obtain ⟨_, ha_closed⟩ := isBaseTuple_iff.1 ha
    obtain ⟨hb_inj, hb_closed⟩ := isBaseTuple_iff.1 hb
    have hne : (b.ranFinset \ a.ranFinset).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := exists_min_height_sdiff hne
    obtain ⟨ht₀_bF, ht₀_naF⟩ := Finset.mem_sdiff.1 ht₀_mem
    have ht₀_b : t₀ ∈ b.ran := (mem_ranFinset b t₀).1 ht₀_bF
    have ht₀_na : t₀ ∉ a.ran := fun h ↦ ht₀_naF ((mem_ranFinset a t₀).2 h)
    have hinsert_closed : IsSubtermClosed (a.ran ∪ {t₀}) := by
      rw [isSubtermClosed_iff]
      intro m w hw args' h_app i
      rcases h_app with h_in_a | h_eq_t₀
      · exact Or.inl (isSubtermClosed_iff.1 ha_closed h_in_a i)
      · rw [Set.mem_singleton_iff] at h_eq_t₀
        subst h_eq_t₀
        have hi_b : args' i ∈ b.ran := isSubtermClosed_iff.1 hb_closed ht₀_b i
        by_cases hi_a : args' i ∈ a.ran
        · exact Or.inl hi_a
        · exfalso
          have hi_sdiff : args' i ∈ b.ranFinset \ a.ranFinset :=
            Finset.mem_sdiff.2 ⟨(mem_ranFinset b _).2 hi_b, fun h ↦ hi_a ((mem_ranFinset a _).1 h)⟩
          exact not_lt_of_ge (ht₀_min (args' i) hi_sdiff)
            (GroundTerm.height_arg_lt m w hw args' i)
    set aTilde : NamedTuple (GroundTerm V) := b.astrict (a.ran ∪ {t₀})
    have haTilde_base : IsBaseTuple aTilde := isBaseTuple_astrict hb hinsert_closed
    have ha_sub_b : a.ran ⊆ b.ran := ran_subset_of_le hle
    have haTilde_ran : aTilde.ran = a.ran ∪ {t₀} := by
      rw [ran_astrict, Set.inter_eq_right.2
        (Set.union_subset ha_sub_b (Set.singleton_subset_iff.2 ht₀_b))]
    have ha_le_aTilde : a ≤ aTilde := by
      intro x s hsa
      exact (mem_toPFun_astrict b (a.ran ∪ {t₀}) x s).2
        ⟨Or.inl (mem_ran_iff.2 ⟨x, hsa⟩), hle x s hsa⟩
    have ha_eq_astrict : a = aTilde.astrict (aTilde.ran \ {t₀}) := by
      have hdiff : aTilde.ran \ {t₀} = a.ran := by
        rw [haTilde_ran]
        ext s
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, fun h' ↦ ht₀_na (h' ▸ h)⟩⟩
      rw [hdiff]
      dsimp only [aTilde]
      rw [astrict_astrict, Set.inter_eq_right.2 Set.subset_union_left]
      apply ext_mem
      intro x s
      rw [mem_toPFun_astrict]
      constructor
      · intro hsa
        exact ⟨mem_ran_iff.2 ⟨x, hsa⟩, hle x s hsa⟩
      · rintro ⟨hsa_ran, hsb⟩
        obtain ⟨x', hsx'⟩ := mem_ran_iff.1 hsa_ran
        obtain rfl := injective_iff.1 hb_inj x x' s hsb (hle x' s hsx')
        exact hsx'
    have haTilde_le_b : aTilde ≤ b := astrict_le b _
    have haTilde_valid : aTilde.ran ⊆ validTermSet V :=
      (ran_subset_of_le haTilde_le_b).trans hb_valid
    have hcard' : (b.ranFinset \ aTilde.ranFinset).card = k := by
      have hsdiff_eq : b.ranFinset \ aTilde.ranFinset = (b.ranFinset \ a.ranFinset).erase t₀ := by
        ext s
        simp [haTilde_ran, and_left_comm]
      rw [hsdiff_eq, Finset.card_erase_of_mem ht₀_mem, hcard]
      omega
    have hdom_sub : a.domFinset ⊆ aTilde.domFinset := by
      intro x hx
      rw [NamedTuple.mem_domFinset] at hx ⊢
      exact dom_subset_of_le ha_le_aTilde hx
    have hcomp_id :
        (partialId aTilde.domFinset).comp (partialId a.domFinset) = partialId a.domFinset := by
      rw [partialId_comp_partialId, Finset.inter_eq_right.2 hdom_sub]
    have ht₀_aTilde : t₀ ∈ aTilde.ran := by
      rw [haTilde_ran]
      exact Or.inr rfl
    calc
      OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset)
          = OrbitalSemilattice.rmul (tildeKappa b)
              ((partialId aTilde.domFinset).comp (partialId a.domFinset)) := by rw [hcomp_id]
      _ = OrbitalSemilattice.rmul
            (OrbitalSemilattice.rmul (tildeKappa b) (partialId aTilde.domFinset))
            (partialId a.domFinset) := (rmul_comp _ _ _).symm
      _ = OrbitalSemilattice.rmul (tildeKappa aTilde) (partialId a.domFinset) := by
            rw [ih aTilde b hcard' haTilde_base hb hb_valid haTilde_le_b]
      _ = tildeKappa a :=
            reduce_extended_case ha haTilde_base haTilde_valid ht₀_aTilde ht₀_na ha_eq_astrict

/-- Proposition `\label{reduce0}` stated on `ValidTerm V`: if `a ≤ b` are base tuples in
$\mathrm{BTup}(H)$, then $\kappa(b) \cdot \pi_{\mathrm{def}(a)} = \kappa(a)$. -/
theorem validKappa_rmul_partialId_of_le {a b : NamedTuple (ValidTerm V)}
    (ha : IsValidBaseTuple a) (hb : IsValidBaseTuple b) (hle : a ≤ b) :
    OrbitalSemilattice.rmul (validKappa b) (partialId a.domFinset) = validKappa a := by
  rw [validKappa_def, validKappa_def, ← ValidTerm.domFinset_toGroundTuple a]
  exact tildeKappa_rmul_partialId_of_le ha hb
    (ValidTerm.ran_toGroundTuple_subset_validTermSet b)
    (ValidTerm.le_iff_toGroundTuple_le.1 hle)

/-- Proposition `\label{welldef3}` (`arxiv.tex` lines 1089–1099): for any base tuple
$b \in \mathrm{BTup}(H)$ and named tuple $t \in \mathrm{NTup}(H)$ with
$\mathrm{rng}(t) \subseteq \mathrm{rng}(b)$, $\tilde{\alpha}(t) = \tilde{\kappa}(b) \cdot
(b^{-1} \circ t)$. -/
theorem tildeAlpha_eq_of_ran_subset {t b : NamedTuple (GroundTerm V)}
    (hb : IsBaseTuple b) (hb_valid : b.ran ⊆ validTermSet V) (hran : t.ran ⊆ b.ran) :
    tildeAlpha t = OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp t) := by
  obtain ⟨hb_inj, hb_closed⟩ := isBaseTuple_iff.1 hb
  have hsub : subtermClosure t.ran ⊆ b.ran := subtermClosure_minimal hran hb_closed
  set a : NamedTuple (GroundTerm V) := b.astrict (subtermClosure t.ran)
  have ha_base : IsBaseTuple a := isBaseTuple_astrict hb (isSubtermClosed_subtermClosure _)
  obtain ⟨ha_inj, _⟩ := isBaseTuple_iff.1 ha_base
  have ha_ran : a.ran = subtermClosure t.ran := by
    rw [ran_astrict, Set.inter_eq_right.2 hsub]
  have ha_le_b : a ≤ b := astrict_le b _
  have hcomp : (partialId a.domFinset).comp (a.rightInvComp t) = b.rightInvComp t := by
    rw [partialId_comp_eq_astrict, NamedTuple.coe_domFinset]
    apply ext_mem
    intro x y
    rw [mem_toPFun_astrict, mem_toPFun_rightInvComp_of_injective ha_inj,
      mem_toPFun_rightInvComp_of_injective hb_inj]
    constructor
    · rintro ⟨_, s, hst, hsa⟩
      exact ⟨s, hst, ha_le_b y s hsa⟩
    · rintro ⟨s, hst, hsb⟩
      have hs_sub : s ∈ subtermClosure t.ran :=
        subset_subtermClosure t.ran (mem_ran_iff.2 ⟨x, hst⟩)
      have hsa : s ∈ a.toPFun y := (mem_toPFun_astrict b _ y s).2 ⟨hs_sub, hsb⟩
      exact ⟨NamedTuple.mem_dom_iff.2 ⟨s, hsa⟩, s, hst, hsa⟩
  calc
    tildeAlpha t = OrbitalSemilattice.rmul (tildeKappa a) (a.rightInvComp t) :=
      tildeAlpha_eq_of_ran_eq ha_base ha_ran
    _ = OrbitalSemilattice.rmul
          (OrbitalSemilattice.rmul (tildeKappa b) (partialId a.domFinset))
          (a.rightInvComp t) := by
        rw [tildeKappa_rmul_partialId_of_le ha_base hb hb_valid ha_le_b]
    _ = OrbitalSemilattice.rmul (tildeKappa b)
          ((partialId a.domFinset).comp (a.rightInvComp t)) := rmul_comp _ _ _
    _ = OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp t) := by rw [hcomp]

/-- Proposition `\label{welldef3}` stated on `ValidTerm V`: if `b` is a valid base tuple and
`t.ran ⊆ b.ran`, then $\alpha(t) = \kappa(b) \cdot (b^{-1} \circ t)$. -/
theorem validAlpha_eq_of_ran_subset {t b : NamedTuple (ValidTerm V)}
    (hb : IsValidBaseTuple b) (hran : t.ran ⊆ b.ran) :
    validAlpha t = OrbitalSemilattice.rmul (validKappa b) (b.rightInvComp t) := by
  rw [validAlpha_def, validKappa_def, ← ValidTerm.rightInvComp_toGroundTuple]
  exact tildeAlpha_eq_of_ran_subset hb
    (ValidTerm.ran_toGroundTuple_subset_validTermSet b) (by
      rw [ValidTerm.ran_toGroundTuple, ValidTerm.ran_toGroundTuple]
      exact Set.image_mono hran)

/-- Proposition `\label{sane0}` (`arxiv.tex` lines 1100–1108): for every base tuple
$b \in \mathrm{BTup}(H)$, $\tilde{\kappa}(b) \neq \bot$. -/
theorem tildeKappa_ne_bot {b : NamedTuple (GroundTerm V)}
    (hb : IsBaseTuple b) (hb_valid : b.ran ⊆ validTermSet V) : tildeKappa b ≠ ⊥ := by
  intro hbot
  let eG : NamedTuple (GroundTerm V) := NamedTuple.empty
  have h1 : OrbitalSemilattice.rmul (tildeKappa b) (partialId eG.domFinset) = ⊤ := by
    rw [tildeKappa_rmul_partialId_of_le isBaseTuple_empty hb hb_valid (empty_le b),
      tildeKappa_empty]
  rw [hbot, bot_rmul] at h1
  exact OrbitalSemilattice.bot_ne_top h1

/-- Proposition `\label{sane0}` stated on `ValidTerm V`: $\kappa(b) \neq \bot$ for every valid
base tuple `b`. -/
theorem validKappa_ne_bot {b : NamedTuple (ValidTerm V)} (hb : IsValidBaseTuple b) :
    validKappa b ≠ ⊥ :=
  tildeKappa_ne_bot hb (ValidTerm.ran_toGroundTuple_subset_validTermSet b)

end

end Papers.arxiv_2206_07790
