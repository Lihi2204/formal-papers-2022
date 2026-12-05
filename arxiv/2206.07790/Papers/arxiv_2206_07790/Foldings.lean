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

public import Papers.arxiv_2206_07790.PartialTrans
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card

/-!
# Injectivity, Right Inverses, Foldings, and the Decomposition Lemma

Formalization of right inverses, foldings, Proposition `\label{folding0}`, and Lemma
`\label{decomp0}` (Decomposition Lemma) from Section 2.1 of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), together with finite bijection and fresh-variable
extension lemmas on `ℕ`.

## Main declarations

* `NamedTuple.Injective`: injectivity of a named tuple.
* `NamedTuple.rightInv`, `NamedTuple.rightInvComp`, `NamedTuple.rightInvTrans`: canonical right
  inverse $t^{-r}$ choosing the least variable in each fiber.
* `NamedTuple.IsFolding`: idempotent finite partial transformations ($f \circ f = f$).
* `NamedTuple.isFolding_iff_comp_partialId_ran`: characterization of foldings.
* `NamedTuple.decomposition_lemma`: Decomposition Lemma ($f = \pi \circ \sigma \circ \delta$).
* `NamedTuple.exists_disjoint_bijection`, `NamedTuple.exists_bijection_range`,
  `NamedTuple.exists_bijection_extend`, `NamedTuple.exists_injective_extend`,
  `NamedTuple.exists_injective_with_ran`: finite bijection and injective-extension lemmas.

## Source correspondence

* `arxiv.tex` Section 2.1: `NamedTuple.isFolding_iff_comp_partialId_ran`.
* `arxiv.tex` Section 2.1: `NamedTuple.decomposition_lemma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

namespace NamedTuple

variable {G : Type*}

/-! ### Injectivity, right inverses, and inverses -/

/-- A named tuple `t` is injective if distinct variables map to distinct values. -/
def Injective (t : NamedTuple G) : Prop :=
  ∀ x₁ x₂ g, g ∈ t.toPFun x₁ → g ∈ t.toPFun x₂ → x₁ = x₂

theorem injective_iff {t : NamedTuple G} :
    t.Injective ↔ ∀ x₁ x₂ g, g ∈ t.toPFun x₁ → g ∈ t.toPFun x₂ → x₁ = x₂ := by
  rfl

theorem injective_empty : (empty : NamedTuple G).Injective := by
  intro x₁ _ g hg
  exact (mem_toPFun_empty x₁ g hg).elim

theorem injective_partialId (X : Finset ℕ) : (partialId X).Injective := by
  intro x₁ x₂ g h₁ h₂
  simp only [mem_toPFun_partialId] at h₁ h₂
  exact h₁.2.trans h₂.2.symm

theorem injective_of_le {t₁ t₂ : NamedTuple G} (h : t₁ ≤ t₂) (h₂ : t₂.Injective) :
    t₁.Injective :=
  fun x₁ x₂ g hg₁ hg₂ ↦ h₂ x₁ x₂ g (h x₁ g hg₁) (h x₂ g hg₂)

theorem injective_comp {t : NamedTuple G} {f : NamedTuple ℕ}
    (ht : t.Injective) (hf : f.Injective) : (t.comp f).Injective := by
  intro x₁ x₂ g h₁ h₂
  rw [mem_toPFun_comp] at h₁ h₂
  obtain ⟨y₁, hy₁, hg₁⟩ := h₁
  obtain ⟨y₂, hy₂, hg₂⟩ := h₂
  obtain rfl := ht y₁ y₂ g hg₁ hg₂
  exact hf x₁ x₂ y₁ hy₁ hy₂

theorem injective_ofFin_iff {n : ℕ} {f : Fin n → G} :
    (ofFin f).Injective ↔ Function.Injective f := by
  constructor
  · intro hinj i j hij
    have h1 : f i ∈ (ofFin f).toPFun i.1 := (mem_toPFun_ofFin f i.1 (f i)).2 ⟨i.2, rfl⟩
    have h2 : f i ∈ (ofFin f).toPFun j.1 :=
      (mem_toPFun_ofFin f j.1 (f i)).2 ⟨j.2, hij.symm⟩
    exact Fin.ext (hinj i.1 j.1 (f i) h1 h2)
  · intro hinj x₁ x₂ g h₁ h₂
    rw [mem_toPFun_ofFin] at h₁ h₂
    obtain ⟨hx₁, rfl⟩ := h₁
    obtain ⟨hx₂, heq⟩ := h₂
    exact congrArg Fin.val (hinj heq.symm)

theorem card_domFinset_eq_card_ranFinset_of_injective {t : NamedTuple G} (ht : t.Injective) :
    t.domFinset.card = t.ranFinset.card := by
  classical
  refine Finset.card_bij'
    (fun x hx ↦ (t.toPFun x).get (Part.dom_iff_mem.2 (mem_dom_iff.1 ((mem_domFinset t x).1 hx))))
    (fun g hg ↦ Nat.find (mem_ran_iff.1 ((mem_ranFinset t g).1 hg))) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_ranFinset, mem_ran_iff]
    exact ⟨x, Part.get_mem (Part.dom_iff_mem.2 (mem_dom_iff.1 ((mem_domFinset t x).1 hx)))⟩
  · intro g hg
    rw [mem_domFinset, mem_dom_iff]
    exact ⟨g, Nat.find_spec (mem_ran_iff.1 ((mem_ranFinset t g).1 hg))⟩
  · intro x hx
    have hdx : (t.toPFun x).Dom := Part.dom_iff_mem.2 (mem_dom_iff.1 ((mem_domFinset t x).1 hx))
    have hran : (t.toPFun x).get hdx ∈ t.ran := mem_ran_iff.2 ⟨x, Part.get_mem hdx⟩
    have hspec := Nat.find_spec (mem_ran_iff.1 hran)
    exact ht _ x _ hspec (Part.get_mem hdx)
  · intro g hg
    have hspec := Nat.find_spec (mem_ran_iff.1 ((mem_ranFinset t g).1 hg))
    exact mem_unique (Part.get_mem _) hspec

/-- Canonical right inverse $t^{-r} : G \rightharpoonup \mathbb{N}$ sending each $g \in
\mathrm{rng}(t)$ to the least variable $x \in \mathbb{N}$ with $g \in t(x)$. -/
noncomputable def rightInv (t : NamedTuple G) : G →. ℕ := fun g ↦
  ⟨g ∈ t.ran, fun hg ↦ by classical exact Nat.find (mem_ran_iff.1 hg)⟩

theorem mem_rightInv_iff {t : NamedTuple G} {g : G} {x : ℕ} :
    x ∈ t.rightInv g ↔ ∃ hg : g ∈ t.ran, (by classical exact Nat.find (mem_ran_iff.1 hg)) = x := by
  exact Part.mem_mk_iff

theorem mem_toPFun_of_mem_rightInv {t : NamedTuple G} {g : G} {x : ℕ}
    (h : x ∈ t.rightInv g) : g ∈ t.toPFun x := by
  classical
  rw [mem_rightInv_iff] at h
  obtain ⟨hg, rfl⟩ := h
  exact Nat.find_spec (mem_ran_iff.1 hg)

theorem dom_rightInv (t : NamedTuple G) : t.rightInv.Dom = t.ran := by
  ext g
  simp [rightInv, PFun.Dom]

theorem mem_rightInv_iff_of_injective {t : NamedTuple G} (ht : t.Injective) {g : G} {x : ℕ} :
    x ∈ t.rightInv g ↔ g ∈ t.toPFun x := by
  classical
  constructor
  · exact mem_toPFun_of_mem_rightInv
  · intro hg
    have hran : g ∈ t.ran := mem_ran_iff.2 ⟨x, hg⟩
    refine mem_rightInv_iff.2 ⟨hran, ?_⟩
    exact ht _ x g (Nat.find_spec (mem_ran_iff.1 hran)) hg

/-- Composition $s^{-r} \circ t \in \mathcal{T}_{\mathrm{fp}}(\mathbf{var})$ of the canonical
right inverse of `s` with a named tuple `t`. When `s` is injective, this is $s^{-1} \circ t$. -/
noncomputable def rightInvComp (s t : NamedTuple G) : NamedTuple ℕ where
  toPFun := s.rightInv.comp t.toPFun
  dom_finite := by
    rw [PFun.dom_comp]
    exact t.dom_finite.subset (PFun.preimage_subset_dom t.toPFun _)

@[simp]
theorem mem_toPFun_rightInvComp (s t : NamedTuple G) (x y : ℕ) :
    y ∈ (s.rightInvComp t).toPFun x ↔ ∃ g, g ∈ t.toPFun x ∧ y ∈ s.rightInv g := by
  exact Part.mem_bind_iff

theorem mem_toPFun_rightInvComp_of_injective {s : NamedTuple G} (hs : s.Injective)
    (t : NamedTuple G) (x y : ℕ) :
    y ∈ (s.rightInvComp t).toPFun x ↔ ∃ g, g ∈ t.toPFun x ∧ g ∈ s.toPFun y := by
  simp only [mem_toPFun_rightInvComp, mem_rightInv_iff_of_injective hs]

@[simp]
theorem dom_rightInvComp (s t : NamedTuple G) :
    (s.rightInvComp t).dom = t.preimage s.ran := by
  ext x
  simp only [mem_dom_iff, mem_toPFun_rightInvComp, mem_preimage_iff]
  constructor
  · rintro ⟨y, g, hg, hy⟩
    exact ⟨g, mem_ran_iff.2 ⟨y, mem_toPFun_of_mem_rightInv hy⟩, hg⟩
  · rintro ⟨g, hgs, hg⟩
    exact ⟨_, g, hg, mem_rightInv_iff.2 ⟨hgs, rfl⟩⟩

theorem dom_rightInvComp_of_ran_subset {s t : NamedTuple G} (h : t.ran ⊆ s.ran) :
    (s.rightInvComp t).dom = t.dom := by
  rw [dom_rightInvComp]
  ext x
  simp only [mem_preimage_iff, mem_dom_iff]
  exact ⟨fun ⟨g, _, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, h (mem_ran_iff.2 ⟨x, hg⟩), hg⟩⟩

theorem rightInvComp_comp (s t : NamedTuple G) (f : NamedTuple ℕ) :
    (s.rightInvComp t).comp f = s.rightInvComp (t.comp f) := by
  apply ext_mem
  intro x z
  simp only [mem_toPFun_comp, mem_toPFun_rightInvComp]
  constructor
  · rintro ⟨y, hy, g, hg, hz⟩
    exact ⟨g, ⟨y, hy, hg⟩, hz⟩
  · rintro ⟨g, ⟨y, hy, hg⟩, hz⟩
    exact ⟨y, hy, g, hg, hz⟩

theorem comp_rightInvComp_of_ran_subset {s t : NamedTuple G} (h : t.ran ⊆ s.ran) :
    s.comp (s.rightInvComp t) = t := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_comp, mem_toPFun_rightInvComp]
  constructor
  · rintro ⟨y, ⟨g', hg', hy⟩, hgs⟩
    have := mem_toPFun_of_mem_rightInv hy
    obtain rfl := mem_unique this hgs
    exact hg'
  · intro hg
    have hgs : g ∈ s.ran := h (mem_ran_iff.2 ⟨x, hg⟩)
    refine ⟨_, ⟨g, hg, mem_rightInv_iff.2 ⟨hgs, rfl⟩⟩, ?_⟩
    exact mem_toPFun_of_mem_rightInv (mem_rightInv_iff.2 ⟨hgs, rfl⟩)

theorem comp_rightInvComp_self (t : NamedTuple G) :
    t.comp (t.rightInvComp t) = t :=
  comp_rightInvComp_of_ran_subset Set.Subset.rfl

theorem rightInvComp_self_isFolding (t : NamedTuple G) :
    (t.rightInvComp t).comp (t.rightInvComp t) = t.rightInvComp t := by
  rw [rightInvComp_comp, comp_rightInvComp_self]

theorem injective_rightInvComp {s t : NamedTuple G} (ht : t.Injective) :
    (s.rightInvComp t).Injective := by
  intro x₁ x₂ y h₁ h₂
  rw [mem_toPFun_rightInvComp] at h₁ h₂
  obtain ⟨g₁, hg₁, hy₁⟩ := h₁
  obtain ⟨g₂, hg₂, hy₂⟩ := h₂
  obtain rfl := mem_unique (mem_toPFun_of_mem_rightInv hy₁) (mem_toPFun_of_mem_rightInv hy₂)
  exact ht x₁ x₂ g₁ hg₁ hg₂

theorem rightInvComp_of_le_injective {s t : NamedTuple G}
    (hs : s.Injective) (h : s ≤ t) (ht : t.Injective) :
    s.rightInvComp t = partialId s.domFinset := by
  apply ext_mem
  intro x y
  rw [mem_toPFun_rightInvComp_of_injective hs, mem_toPFun_partialId, mem_domFinset, mem_dom_iff]
  constructor
  · rintro ⟨g, hgt, hgs⟩
    obtain rfl := ht x y g hgt (h y g hgs)
    exact ⟨⟨g, hgs⟩, rfl⟩
  · rintro ⟨⟨g, hgs⟩, rfl⟩
    exact ⟨g, h x g hgs, hgs⟩

theorem rightInvComp_self_of_injective {s : NamedTuple G} (hs : s.Injective) :
    s.rightInvComp s = partialId s.domFinset :=
  rightInvComp_of_le_injective hs le_rfl hs

theorem ran_rightInvComp_of_injective_eq_ran {s t : NamedTuple G}
    (hs : s.Injective) (h : s.ran = t.ran) :
    (s.rightInvComp t).ran = s.dom := by
  ext y
  simp only [mem_ran_iff, mem_toPFun_rightInvComp_of_injective hs, mem_dom_iff]
  constructor
  · rintro ⟨x, g, _, hgs⟩
    exact ⟨g, hgs⟩
  · rintro ⟨g, hgs⟩
    have hgt : g ∈ t.ran := h ▸ mem_ran_iff.2 ⟨y, hgs⟩
    obtain ⟨x, hgx⟩ := mem_ran_iff.1 hgt
    exact ⟨x, g, hgx, hgs⟩

theorem rightInvComp_comp_rightInvComp {a b t : NamedTuple G}
    (ha : a.Injective) (hb : b.Injective) (h : b.ran = a.ran) :
    (a.rightInvComp b).comp (b.rightInvComp t) = a.rightInvComp t := by
  apply ext_mem
  intro x z
  simp only [mem_toPFun_comp, mem_toPFun_rightInvComp_of_injective ha,
    mem_toPFun_rightInvComp_of_injective hb]
  constructor
  · rintro ⟨y, ⟨g₁, hg₁, hgb⟩, g₂, hgb', hga⟩
    obtain rfl := mem_unique hgb hgb'
    exact ⟨g₁, hg₁, hga⟩
  · rintro ⟨g, hgt, hga⟩
    have hgb : g ∈ b.ran := h.symm ▸ mem_ran_iff.2 ⟨z, hga⟩
    obtain ⟨y, hy⟩ := mem_ran_iff.1 hgb
    exact ⟨y, ⟨g, hgt, hy⟩, g, hy, hga⟩

/-- The canonical right inverse $f^{-r} \in \mathcal{T}_{\mathrm{fp}}(\mathbf{var})$ of a finite
partial transformation `f : NamedTuple ℕ`. -/
noncomputable def rightInvTrans (f : NamedTuple ℕ) : NamedTuple ℕ where
  toPFun := f.rightInv
  dom_finite := by
    rw [dom_rightInv]
    exact f.ran_finite

@[simp]
theorem mem_toPFun_rightInvTrans (f : NamedTuple ℕ) (x y : ℕ) :
    y ∈ f.rightInvTrans.toPFun x ↔ y ∈ f.rightInv x := by
  rfl

@[simp]
theorem dom_rightInvTrans (f : NamedTuple ℕ) : f.rightInvTrans.dom = f.ran := by
  rw [dom_def]
  exact dom_rightInv f

theorem comp_rightInvTrans (f : NamedTuple ℕ) :
    f.comp f.rightInvTrans = partialId f.ranFinset := by
  apply ext_mem
  intro x y
  simp only [mem_toPFun_comp, mem_toPFun_rightInvTrans, mem_toPFun_partialId, mem_ranFinset]
  constructor
  · rintro ⟨z, hz, hfy⟩
    have hfx := mem_toPFun_of_mem_rightInv hz
    obtain rfl := mem_unique hfx hfy
    exact ⟨mem_ran_iff.2 ⟨z, hfx⟩, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨_, mem_rightInv_iff.2 ⟨hx, rfl⟩,
      mem_toPFun_of_mem_rightInv (mem_rightInv_iff.2 ⟨hx, rfl⟩)⟩

theorem injective_rightInvTrans (f : NamedTuple ℕ) : f.rightInvTrans.Injective := by
  intro x₁ x₂ y h₁ h₂
  exact mem_unique (mem_toPFun_of_mem_rightInv h₁) (mem_toPFun_of_mem_rightInv h₂)

theorem rightInvTrans_comp_eq_rightInvComp (f g : NamedTuple ℕ) :
    f.rightInvTrans.comp g = f.rightInvComp g := by
  apply ext_mem
  intro x y
  simp

theorem rightInvTrans_comp_of_injective {f : NamedTuple ℕ} (hf : f.Injective) :
    f.rightInvTrans.comp f = partialId f.domFinset := by
  rw [rightInvTrans_comp_eq_rightInvComp, rightInvComp_self_of_injective hf]

theorem ran_rightInvTrans_of_injective {f : NamedTuple ℕ} (hf : f.Injective) :
    f.rightInvTrans.ran = f.dom := by
  ext y
  simp only [mem_ran_iff, mem_toPFun_rightInvTrans, mem_rightInv_iff_of_injective hf, mem_dom_iff]

theorem rightInvTrans_rightInvTrans_of_injective {f : NamedTuple ℕ} (hf : f.Injective) :
    f.rightInvTrans.rightInvTrans = f := by
  apply ext_mem
  intro x y
  rw [mem_toPFun_rightInvTrans, mem_rightInv_iff_of_injective (injective_rightInvTrans f),
    mem_toPFun_rightInvTrans, mem_rightInv_iff_of_injective hf]

/-! ### Foldings and the Decomposition Lemma (Section 2.1) -/

/-- A finite partial transformation `f` is a folding if $f \circ f = f$. -/
def IsFolding (f : NamedTuple ℕ) : Prop := f.comp f = f

theorem isFolding_iff {f : NamedTuple ℕ} : f.IsFolding ↔ f.comp f = f := by rfl

/-- Characterization of foldings (`arxiv.tex`, Proposition `\label{folding0}`):
a finite partial transformation `f` is a folding if and only if
$f \circ \pi_{\mathrm{rng}(f)} = \pi_{\mathrm{rng}(f)}$. -/
theorem isFolding_iff_comp_partialId_ran (f : NamedTuple ℕ) :
    f.IsFolding ↔ f.comp (partialId f.ranFinset) = partialId f.ranFinset := by
  constructor
  · intro hf
    calc
      f.comp (partialId f.ranFinset) = f.comp (f.comp f.rightInvTrans) := by
        rw [comp_rightInvTrans]
      _ = (f.comp f).comp f.rightInvTrans := (comp_assoc f f f.rightInvTrans).symm
      _ = f.comp f.rightInvTrans := by rw [isFolding_iff.1 hf]
      _ = partialId f.ranFinset := comp_rightInvTrans f
  · intro h
    have hpr : (partialId f.ranFinset).comp f = f := by
      rw [partialId_comp_eq_astrict, coe_ranFinset]
      exact astrict_eq_self_of_ran_subset Set.Subset.rfl
    rw [isFolding_iff]
    calc
      f.comp f = f.comp ((partialId f.ranFinset).comp f) := by rw [hpr]
      _ = (f.comp (partialId f.ranFinset)).comp f := (comp_assoc f _ f).symm
      _ = (partialId f.ranFinset).comp f := by rw [h]
      _ = f := hpr

theorem ran_subset_dom_of_isFolding {f : NamedTuple ℕ} (hf : f.IsFolding) :
    f.ran ⊆ f.dom := by
  intro y hy
  have hmem : y ∈ (partialId f.ranFinset).toPFun y :=
    (mem_toPFun_partialId _ _ _).2 ⟨(mem_ranFinset f y).2 hy, rfl⟩
  rw [← (isFolding_iff_comp_partialId_ran f).1 hf] at hmem
  obtain ⟨z, hz, hfy⟩ := (mem_toPFun_comp _ _ _ _).1 hmem
  simp only [mem_toPFun_partialId] at hz
  exact mem_dom_iff.2 ⟨y, hz.2 ▸ hfy⟩

theorem mem_toPFun_self_of_isFolding {f : NamedTuple ℕ} (hf : f.IsFolding)
    {y : ℕ} (hy : y ∈ f.ran) : y ∈ f.toPFun y := by
  have hmem : y ∈ (partialId f.ranFinset).toPFun y :=
    (mem_toPFun_partialId _ _ _).2 ⟨(mem_ranFinset f y).2 hy, rfl⟩
  rw [← (isFolding_iff_comp_partialId_ran f).1 hf] at hmem
  obtain ⟨z, hz, hfy⟩ := (mem_toPFun_comp _ _ _ _).1 hmem
  simp only [mem_toPFun_partialId] at hz
  exact hz.2 ▸ hfy

/-- Decomposition Lemma (`arxiv.tex`, Lemma `\label{decomp0}`):
every finite partial transformation $f : A \to D$ decomposes as $f = \pi_C \circ \sigma \circ
\delta$, where $\delta : A \twoheadrightarrow B$ is a folding, $\sigma : B \twoheadrightarrow C$
is a bijection, and $\pi_C : C \to D$ is a partial identity with $C \subseteq D$. -/
theorem decomposition_lemma (f : NamedTuple ℕ) {D : Set ℕ} (hfD : f.ran ⊆ D) :
    ∃ (B C : Finset ℕ) (δ σ : NamedTuple ℕ),
      δ.IsFolding ∧ δ.dom = f.dom ∧ δ.ran = (B : Set ℕ) ∧
      σ.Injective ∧ σ.dom = (B : Set ℕ) ∧ σ.ran = (C : Set ℕ) ∧
      (C : Set ℕ) ⊆ D ∧ f = ((partialId C).comp σ).comp δ := by
  refine ⟨f.rightInvTrans.ranFinset, f.ranFinset,
    f.rightInvTrans.comp f, f.rightInvTrans.rightInvTrans, ?_⟩
  have hinj : f.rightInvTrans.Injective := injective_rightInvTrans f
  have hδ_fold : (f.rightInvTrans.comp f).IsFolding := by
    rw [isFolding_iff, comp_assoc, ← comp_assoc f f.rightInvTrans f, comp_rightInvTrans,
      partialId_comp_eq_astrict, coe_ranFinset, astrict_eq_self_of_ran_subset Set.Subset.rfl]
  have hδ_dom : (f.rightInvTrans.comp f).dom = f.dom := by
    rw [dom_comp, dom_rightInvTrans, preimage_ran]
  have hδ_ran : (f.rightInvTrans.comp f).ran = (f.rightInvTrans.ranFinset : Set ℕ) := by
    rw [coe_ranFinset]
    ext y
    simp only [mem_ran_iff, mem_toPFun_comp, mem_toPFun_rightInvTrans]
    constructor
    · rintro ⟨x, z, _, hy⟩
      exact ⟨z, hy⟩
    · rintro ⟨z, hy⟩
      exact ⟨y, z, mem_toPFun_of_mem_rightInv hy, hy⟩
  have hσ_inj : f.rightInvTrans.rightInvTrans.Injective :=
    injective_rightInvTrans f.rightInvTrans
  have hσ_dom : f.rightInvTrans.rightInvTrans.dom = (f.rightInvTrans.ranFinset : Set ℕ) := by
    rw [dom_rightInvTrans, coe_ranFinset]
  have hσ_ran : f.rightInvTrans.rightInvTrans.ran = (f.ranFinset : Set ℕ) := by
    rw [ran_rightInvTrans_of_injective hinj, dom_rightInvTrans, coe_ranFinset]
  have hC_sub : (f.ranFinset : Set ℕ) ⊆ D := by
    rw [coe_ranFinset]
    exact hfD
  have hcomp : ((partialId f.ranFinset).comp f.rightInvTrans.rightInvTrans).comp
      (f.rightInvTrans.comp f) = f := by
    rw [comp_assoc, ← comp_assoc f.rightInvTrans.rightInvTrans f.rightInvTrans f,
      rightInvTrans_comp_of_injective hinj]
    have hdom_eq : f.rightInvTrans.domFinset = f.ranFinset := by
      ext z
      simp
    rw [hdom_eq, ← comp_assoc, partialId_comp_partialId, Finset.inter_self,
      partialId_comp_eq_astrict, coe_ranFinset, astrict_eq_self_of_ran_subset Set.Subset.rfl]
  exact ⟨hδ_fold, hδ_dom, hδ_ran, hσ_inj, hσ_dom, hσ_ran, hC_sub, hcomp.symm⟩

/-! ### Finite bijection and variable-extension helpers on `ℕ` -/

/-- For any finite variable set `X`, there exist a disjoint finite variable set `Y` and a
bijection `ξ : Y ↠ X`. -/
theorem exists_disjoint_bijection (X : Finset ℕ) :
    ∃ (Y : Finset ℕ) (ξ : NamedTuple ℕ),
      Disjoint X Y ∧ ξ.Injective ∧ ξ.dom = (Y : Set ℕ) ∧ ξ.ran = (X : Set ℕ) := by
  let N : ℕ := X.sup id + 1
  let Y : Finset ℕ := X.image (· + N)
  refine ⟨Y, ofFinset Y (· - N), ?_, ?_, dom_ofFinset Y _, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxY
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 hxY
    have hle : x ≤ X.sup id := Finset.le_sup (f := id) hx
    omega
  · intro y₁ y₂ x h₁ h₂
    rw [mem_toPFun_ofFinset] at h₁ h₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.1 h₁.1
    obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.1 h₂.1
    have h1 : a₁ = x := by omega
    have h2 : a₂ = x := by omega
    omega
  · rw [ran_ofFinset]
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Y]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨x + N, ⟨x, hx, rfl⟩, Nat.add_sub_cancel x N⟩

/-- Any finite set of variables `A` admits a bijection from `Finset.range A.card` onto `A`. -/
theorem exists_bijection_range (A : Finset ℕ) :
    ∃ ξ : NamedTuple ℕ,
      ξ.Injective ∧ ξ.dom = (Finset.range A.card : Set ℕ) ∧ ξ.ran = (A : Set ℕ) := by
  classical
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨ofFin (fun i ↦ (e i).1), ?_, dom_ofFin _, ?_⟩
  · rw [injective_ofFin_iff]
    intro i j hij
    exact e.injective (Subtype.ext hij)
  · rw [ran_ofFin]
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- A bijection `ξ : range A.card ↠ A` extends to a bijection `ξ' : range B.card ↠ B` for any
finite superset `A ⊆ B`. -/
theorem exists_bijection_extend {A B : Finset ℕ} (hAB : A ⊆ B)
    {ξ : NamedTuple ℕ} (hξ : ξ.Injective)
    (hdom : ξ.dom = (Finset.range A.card : Set ℕ)) (hran : ξ.ran = (A : Set ℕ)) :
    ∃ ξ' : NamedTuple ℕ,
      ξ'.Injective ∧ ξ ≤ ξ' ∧
      ξ'.dom = (Finset.range B.card : Set ℕ) ∧ ξ'.ran = (B : Set ℕ) := by
  classical
  let C : Finset ℕ := B \ A
  have hcard : B.card = A.card + C.card := by
    have hsum : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
    change B.card = A.card + (B \ A).card
    omega
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let η : NamedTuple ℕ :=
    ofFinset ((Finset.range C.card).image (· + A.card))
      (fun x ↦ if h : x - A.card < C.card then (e ⟨x - A.card, h⟩).1 else 0)
  have hcompat : ∀ x y₁ y₂, y₁ ∈ ξ.toPFun x → y₂ ∈ η.toPFun x → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have hx₁ : x ∈ (Finset.range A.card : Set ℕ) := hdom ▸ mem_dom_iff.2 ⟨y₁, h₁⟩
    rw [Finset.mem_coe, Finset.mem_range] at hx₁
    rw [mem_toPFun_ofFinset] at h₂
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h₂.1
    omega
  refine ⟨unionLeft ξ η, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y h₁ h₂
    rw [mem_toPFun_unionLeft hcompat] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hξ x₁ x₂ y h₁ h₂
    · exfalso
      have hyA : y ∈ (A : Set ℕ) := hran ▸ mem_ran_iff.2 ⟨x₁, h₁⟩
      rw [mem_toPFun_ofFinset] at h₂
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h₂.1
      rw [Finset.mem_range] at hj
      have hlt : j + A.card - A.card < C.card := by omega
      simp only [hlt, ↓reduceDIte] at h₂
      have hyC : y ∈ C := h₂.2 ▸ (e ⟨j + A.card - A.card, hlt⟩).2
      exact (Finset.mem_sdiff.1 hyC).2 hyA
    · exfalso
      have hyA : y ∈ (A : Set ℕ) := hran ▸ mem_ran_iff.2 ⟨x₂, h₂⟩
      rw [mem_toPFun_ofFinset] at h₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h₁.1
      rw [Finset.mem_range] at hj
      have hlt : j + A.card - A.card < C.card := by omega
      simp only [hlt, ↓reduceDIte] at h₁
      have hyC : y ∈ C := h₁.2 ▸ (e ⟨j + A.card - A.card, hlt⟩).2
      exact (Finset.mem_sdiff.1 hyC).2 hyA
    · rw [mem_toPFun_ofFinset] at h₁ h₂
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.1 h₁.1
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 h₂.1
      rw [Finset.mem_range] at hj₁ hj₂
      have hlt₁ : j₁ + A.card - A.card < C.card := by omega
      have hlt₂ : j₂ + A.card - A.card < C.card := by omega
      simp only [hlt₁, hlt₂, ↓reduceDIte] at h₁ h₂
      have heq := e.injective (Subtype.ext (h₁.2.trans h₂.2.symm))
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
  · intro x y h
    exact (mem_toPFun_unionLeft hcompat).2 (Or.inl h)
  · rw [dom_unionLeft, hdom, dom_ofFinset]
    ext x
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
    · intro hx
      by_cases hlt : x < A.card
      · exact Or.inl hlt
      · exact Or.inr ⟨x - A.card, by omega, by omega⟩
  · ext y
    simp only [mem_ran_iff, mem_toPFun_unionLeft hcompat, Finset.mem_coe]
    constructor
    · rintro ⟨x, h | h⟩
      · have hyA : y ∈ (A : Set ℕ) := hran ▸ mem_ran_iff.2 ⟨x, h⟩
        exact hAB hyA
      · rw [mem_toPFun_ofFinset] at h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h.1
        rw [Finset.mem_range] at hj
        have hlt : j + A.card - A.card < C.card := by omega
        simp only [hlt, ↓reduceDIte] at h
        exact (Finset.mem_sdiff.1 (h.2 ▸ (e ⟨j + A.card - A.card, hlt⟩).2)).1
    · intro hyB
      by_cases hyA : y ∈ A
      · obtain ⟨x, hx⟩ := mem_ran_iff.1 (show y ∈ ξ.ran from hran ▸ hyA)
        exact ⟨x, Or.inl hx⟩
      · have hyC : y ∈ C := Finset.mem_sdiff.2 ⟨hyB, hyA⟩
        let i := e.symm ⟨y, hyC⟩
        refine ⟨i.1 + A.card, Or.inr ?_⟩
        rw [mem_toPFun_ofFinset]
        refine ⟨Finset.mem_image.2 ⟨i.1, Finset.mem_range.2 i.2, rfl⟩, ?_⟩
        have hlt : i.1 + A.card - A.card < C.card := by omega
        simp only [hlt, ↓reduceDIte]
        have hi : (⟨i.1 + A.card - A.card, hlt⟩ : Fin C.card) = i := by
          ext; dsimp; omega
        rw [hi]
        simp [i]

/-- Any injective named tuple `t` whose range is contained in a finite set `S` extends to an
injective named tuple `b` with range `S`. -/
theorem exists_injective_extend {t : NamedTuple G} (ht : t.Injective)
    {S : Set G} (hS : S.Finite) (htS : t.ran ⊆ S) :
    ∃ b : NamedTuple G, b.Injective ∧ t ≤ b ∧ b.ran = S := by
  classical
  let D : Finset G := hS.toFinset \ t.ranFinset
  let e : Fin D.card ≃ D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let N : ℕ := t.domFinset.sup id + 1
  let X : Finset ℕ := (Finset.range D.card).image (· + N)
  by_cases hD : D.card = 0
  · refine ⟨t, ht, le_rfl, ?_⟩
    have hDe : D = ∅ := Finset.card_eq_zero.1 hD
    ext g
    constructor
    · exact fun hg ↦ htS hg
    · intro hgS
      by_contra hgt
      have : g ∈ D := Finset.mem_sdiff.2 ⟨hS.mem_toFinset.2 hgS, by simpa using hgt⟩
      rw [hDe] at this
      exact Finset.notMem_empty g this
  · have hDpos : 0 < D.card := Nat.pos_of_ne_zero hD
    let η' : NamedTuple G :=
      ofFinset X (fun x ↦ if h : x - N < D.card then (e ⟨x - N, h⟩).1 else (e ⟨0, hDpos⟩).1)
    have hcompat : ∀ x g₁ g₂, g₁ ∈ t.toPFun x → g₂ ∈ η'.toPFun x → g₁ = g₂ := by
      intro x g₁ g₂ h₁ h₂
      have hx : x ∈ t.domFinset := (mem_domFinset t x).2 (mem_dom_iff.2 ⟨g₁, h₁⟩)
      have hle : x ≤ t.domFinset.sup id := Finset.le_sup (f := id) hx
      rw [mem_toPFun_ofFinset] at h₂
      obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h₂.1
      omega
    refine ⟨unionLeft t η', ?_, ?_, ?_⟩
    · intro x₁ x₂ g h₁ h₂
      rw [mem_toPFun_unionLeft hcompat] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ht x₁ x₂ g h₁ h₂
      · exfalso
        have hgt : g ∈ t.ranFinset := (mem_ranFinset t g).2 (mem_ran_iff.2 ⟨x₁, h₁⟩)
        rw [mem_toPFun_ofFinset] at h₂
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h₂.1
        rw [Finset.mem_range] at hj
        have hlt : j + N - N < D.card := by omega
        simp only [hlt, ↓reduceDIte] at h₂
        exact (Finset.mem_sdiff.1 (h₂.2 ▸ (e ⟨j + N - N, hlt⟩).2)).2 hgt
      · exfalso
        have hgt : g ∈ t.ranFinset := (mem_ranFinset t g).2 (mem_ran_iff.2 ⟨x₂, h₂⟩)
        rw [mem_toPFun_ofFinset] at h₁
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h₁.1
        rw [Finset.mem_range] at hj
        have hlt : j + N - N < D.card := by omega
        simp only [hlt, ↓reduceDIte] at h₁
        exact (Finset.mem_sdiff.1 (h₁.2 ▸ (e ⟨j + N - N, hlt⟩).2)).2 hgt
      · rw [mem_toPFun_ofFinset] at h₁ h₂
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.1 h₁.1
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 h₂.1
        rw [Finset.mem_range] at hj₁ hj₂
        have hlt₁ : j₁ + N - N < D.card := by omega
        have hlt₂ : j₂ + N - N < D.card := by omega
        simp only [hlt₁, hlt₂, ↓reduceDIte] at h₁ h₂
        have heq := e.injective (Subtype.ext (h₁.2.trans h₂.2.symm))
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
    · intro x g hg
      exact (mem_toPFun_unionLeft hcompat).2 (Or.inl hg)
    · ext g
      simp only [mem_ran_iff, mem_toPFun_unionLeft hcompat]
      constructor
      · rintro ⟨x, h | h⟩
        · exact htS (mem_ran_iff.2 ⟨x, h⟩)
        · rw [mem_toPFun_ofFinset] at h
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h.1
          rw [Finset.mem_range] at hj
          have hlt : j + N - N < D.card := by omega
          simp only [hlt, ↓reduceDIte] at h
          exact hS.mem_toFinset.1 (Finset.mem_sdiff.1 (h.2 ▸ (e ⟨j + N - N, hlt⟩).2)).1
      · intro hgS
        by_cases hgt : g ∈ t.ran
        · obtain ⟨x, hx⟩ := mem_ran_iff.1 hgt
          exact ⟨x, Or.inl hx⟩
        · have hgD : g ∈ D := Finset.mem_sdiff.2 ⟨hS.mem_toFinset.2 hgS, by simpa using hgt⟩
          let i := e.symm ⟨g, hgD⟩
          refine ⟨i.1 + N, Or.inr ?_⟩
          rw [mem_toPFun_ofFinset]
          refine ⟨Finset.mem_image.2 ⟨i.1, Finset.mem_range.2 i.2, rfl⟩, ?_⟩
          have hlt : i.1 + N - N < D.card := by omega
          simp only [hlt, ↓reduceDIte]
          have hi : (⟨i.1 + N - N, hlt⟩ : Fin D.card) = i := by ext; dsimp; omega
          rw [hi]
          simp [i]

/-- Any finite subset `S ⊆ G` is the range of some injective named tuple. -/
theorem exists_injective_with_ran {S : Set G} (hS : S.Finite) :
    ∃ b : NamedTuple G, b.Injective ∧ b.ran = S := by
  obtain ⟨b, hb, _, hran⟩ := exists_injective_extend (t := (empty : NamedTuple G))
    injective_empty hS (by simp)
  exact ⟨b, hb, hran⟩

end NamedTuple

end Papers.arxiv_2206_07790
