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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Range

/-!
# Finite Partial Transformations and Named Tuples

Core partial-function and named-tuple infrastructure for Section 2.1 ("Functions, Partial
Transformations and Named Tuples") of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`).

Variables $\mathbf{var} = \{x_1, x_2, \dots\}$ are modeled canonically by `ℕ` (with `0`
corresponding to $x_1$, `1` to $x_2$, and `Finset.range n` to $\{x_1, \dots, x_n\}$).
Named tuples `NamedTuple G` are partial functions `ℕ →. G` with finite domain of definition;
finite partial transformations on variables are `NamedTuple ℕ`.

## Main declarations

* `NamedTuple`: named tuples over `G` (partial functions `ℕ →. G` with finite domain).
* `NamedTuple.dom`, `NamedTuple.ran`, `NamedTuple.preimage`: domain, range, and preimage.
* `NamedTuple.empty`, `NamedTuple.ofFinset`, `NamedTuple.partialId`, `NamedTuple.single`,
  `NamedTuple.pair`, `NamedTuple.constPair`, `NamedTuple.ofFin`, `NamedTuple.unionLeft`:
  constructors for empty tuple, partial identities $\pi_X$, finite maps, and compatible gluings.
* `NamedTuple.comp`, `NamedTuple.restrict`, `NamedTuple.astrict`, `NamedTuple.map`: composition,
  restriction, astriction, and post-composition by a total function.
* `NamedTuple.instPartialOrder`, `NamedTuple.IsOplus`: extension order $t \leq \tilde{t}$ and
  decomposition $t = t_1 \oplus t_2$.

## Source correspondence

* `arxiv.tex` Section 2.1 (definitions of $\mathcal{T}_{\mathrm{fp}}(\mathbf{var})$, $\pi_X$,
  $\lambda|_Z$, $\lambda|^Z$, $\mathrm{NTup}(G)$, $\langle\rangle$, $t \leq \tilde{t}$,
  $t = t_1 \oplus t_2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

/-- A named tuple over `G`: a partial function `ℕ →. G` with finite domain of definition.
When `G = ℕ`, this is a finite partial transformation on variables $\mathcal{T}_{\mathrm{fp}}$. -/
@[ext]
structure NamedTuple (G : Type*) where
  /-- The underlying partial function from variables `ℕ` to `G`. -/
  toPFun : ℕ →. G
  /-- The domain of definition is finite. -/
  dom_finite : toPFun.Dom.Finite

namespace NamedTuple

variable {G H : Type*}

/-! ### Basic domain, range, and preimage API -/

/-- The domain of definition $\mathrm{def}(t)$ of a named tuple. -/
def dom (t : NamedTuple G) : Set ℕ := t.toPFun.Dom

/-- The range $\mathrm{rng}(t)$ of a named tuple. -/
def ran (t : NamedTuple G) : Set G := t.toPFun.ran

/-- The preimage $t^{-1}(Z)$ of a set `Z` under a named tuple `t`. -/
def preimage (t : NamedTuple G) (Z : Set G) : Set ℕ := t.toPFun.preimage Z

theorem dom_def (t : NamedTuple G) : t.dom = t.toPFun.Dom := by rfl

theorem ran_def (t : NamedTuple G) : t.ran = t.toPFun.ran := by rfl

theorem preimage_def (t : NamedTuple G) (Z : Set G) :
    t.preimage Z = t.toPFun.preimage Z := by rfl

@[simp]
theorem mem_dom_iff {t : NamedTuple G} {x : ℕ} :
    x ∈ t.dom ↔ ∃ g, g ∈ t.toPFun x := by
  exact PFun.mem_dom t.toPFun x

@[simp]
theorem mem_ran_iff {t : NamedTuple G} {g : G} :
    g ∈ t.ran ↔ ∃ x, g ∈ t.toPFun x := by
  rfl

@[simp]
theorem mem_preimage_iff {t : NamedTuple G} {Z : Set G} {x : ℕ} :
    x ∈ t.preimage Z ↔ ∃ g ∈ Z, g ∈ t.toPFun x := by
  exact PFun.mem_preimage t.toPFun Z x

theorem ext_mem {t₁ t₂ : NamedTuple G}
    (h : ∀ x g, g ∈ t₁.toPFun x ↔ g ∈ t₂.toPFun x) : t₁ = t₂ :=
  NamedTuple.ext (PFun.ext h)

theorem mem_unique {t : NamedTuple G} {x : ℕ} {g₁ g₂ : G}
    (h₁ : g₁ ∈ t.toPFun x) (h₂ : g₂ ∈ t.toPFun x) : g₁ = g₂ :=
  Part.mem_unique h₁ h₂

/-- The finite domain of a named tuple as a `Finset ℕ`. -/
noncomputable def domFinset (t : NamedTuple G) : Finset ℕ := t.dom_finite.toFinset

@[simp]
theorem coe_domFinset (t : NamedTuple G) : (t.domFinset : Set ℕ) = t.dom := by
  exact t.dom_finite.coe_toFinset

@[simp]
theorem mem_domFinset (t : NamedTuple G) (x : ℕ) : x ∈ t.domFinset ↔ x ∈ t.dom := by
  exact t.dom_finite.mem_toFinset

/-- The range of a named tuple is finite. -/
theorem ran_finite (t : NamedTuple G) : t.ran.Finite := by
  have hsub : t.ran = Set.range t.toPFun.asSubtype := by
    ext g
    simp only [mem_ran_iff, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨x, hx⟩
      have hdom : x ∈ t.toPFun.Dom := (PFun.mem_dom _ _).2 ⟨g, hx⟩
      exact ⟨x, hdom, PFun.asSubtype_eq_of_mem hx hdom⟩
    · rintro ⟨x, hdom, rfl⟩
      exact ⟨x, Part.get_mem hdom⟩
  rw [hsub]
  have : Finite t.toPFun.Dom := t.dom_finite.to_subtype
  exact Set.finite_range _

/-- The finite range of a named tuple as a `Finset G`. -/
noncomputable def ranFinset (t : NamedTuple G) : Finset G := t.ran_finite.toFinset

@[simp]
theorem coe_ranFinset (t : NamedTuple G) : (t.ranFinset : Set G) = t.ran := by
  exact t.ran_finite.coe_toFinset

@[simp]
theorem mem_ranFinset (t : NamedTuple G) (g : G) : g ∈ t.ranFinset ↔ g ∈ t.ran := by
  exact t.ran_finite.mem_toFinset

theorem preimage_subset_dom (t : NamedTuple G) (Z : Set G) : t.preimage Z ⊆ t.dom := by
  exact PFun.preimage_subset_dom t.toPFun Z

theorem preimage_finite (t : NamedTuple G) (Z : Set G) : (t.preimage Z).Finite :=
  t.dom_finite.subset (t.preimage_subset_dom Z)

@[simp]
theorem preimage_ran (t : NamedTuple G) : t.preimage t.ran = t.dom := by
  ext x
  simp only [mem_preimage_iff, mem_ran_iff, mem_dom_iff]
  exact ⟨fun ⟨g, _, h⟩ ↦ ⟨g, h⟩, fun ⟨g, h⟩ ↦ ⟨g, ⟨x, h⟩, h⟩⟩

@[simp]
theorem preimage_univ (t : NamedTuple G) : t.preimage Set.univ = t.dom := by
  ext x
  simp

@[simp]
theorem preimage_empty (t : NamedTuple G) : t.preimage ∅ = ∅ := by
  ext x
  simp

theorem preimage_union (t : NamedTuple G) (Z₁ Z₂ : Set G) :
    t.preimage (Z₁ ∪ Z₂) = t.preimage Z₁ ∪ t.preimage Z₂ := by
  ext x
  simp only [mem_preimage_iff, Set.mem_union]
  constructor
  · rintro ⟨g, h | h, hg⟩
    · exact Or.inl ⟨g, h, hg⟩
    · exact Or.inr ⟨g, h, hg⟩
  · rintro (⟨g, h, hg⟩ | ⟨g, h, hg⟩)
    · exact ⟨g, Or.inl h, hg⟩
    · exact ⟨g, Or.inr h, hg⟩

theorem preimage_inter (t : NamedTuple G) (Z₁ Z₂ : Set G) :
    t.preimage (Z₁ ∩ Z₂) = t.preimage Z₁ ∩ t.preimage Z₂ := by
  ext x
  simp only [mem_preimage_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨g, ⟨h₁, h₂⟩, hg⟩
    exact ⟨⟨g, h₁, hg⟩, ⟨g, h₂, hg⟩⟩
  · rintro ⟨⟨g₁, h₁, hg₁⟩, ⟨g₂, h₂, hg₂⟩⟩
    obtain rfl := mem_unique hg₁ hg₂
    exact ⟨g₁, ⟨h₁, h₂⟩, hg₁⟩

theorem preimage_mono {t : NamedTuple G} {Z₁ Z₂ : Set G} (h : Z₁ ⊆ Z₂) :
    t.preimage Z₁ ⊆ t.preimage Z₂ := by
  rintro x hx
  rw [mem_preimage_iff] at hx ⊢
  obtain ⟨g, hg, hgx⟩ := hx
  exact ⟨g, h hg, hgx⟩

/-! ### Constructors: empty tuple, partial identity, finite maps, and gluing -/

/-- The empty named tuple $\langle\rangle$ with empty domain of definition. -/
def empty : NamedTuple G where
  toPFun := fun _ ↦ Part.none
  dom_finite := by
    have : (PFun.Dom (fun _ : ℕ ↦ (Part.none : Part G))) = ∅ := by
      ext x
      simp
    rw [this]
    exact Set.finite_empty

@[simp]
theorem mem_toPFun_empty (x : ℕ) (g : G) : ¬ g ∈ (empty : NamedTuple G).toPFun x := by
  simp [empty]

@[simp]
theorem dom_empty : (empty : NamedTuple G).dom = ∅ := by
  ext x
  simp

@[simp]
theorem domFinset_empty : (empty : NamedTuple G).domFinset = ∅ := by
  ext x
  simp

@[simp]
theorem ran_empty : (empty : NamedTuple G).ran = ∅ := by
  ext g
  simp

theorem eq_empty_iff_dom_empty {t : NamedTuple G} : t = empty ↔ t.dom = ∅ := by
  constructor
  · rintro rfl
    exact dom_empty
  · intro h
    apply ext_mem
    intro x g
    simp only [mem_toPFun_empty, iff_false]
    intro hg
    have hx : x ∈ t.dom := mem_dom_iff.2 ⟨g, hg⟩
    rw [h] at hx
    exact hx

/-- Construct a named tuple from a finite variable set `X` and a total function `f : ℕ → G`. -/
def ofFinset (X : Finset ℕ) (f : ℕ → G) : NamedTuple G where
  toPFun := PFun.res f (X : Set ℕ)
  dom_finite := by
    have : (PFun.res f (X : Set ℕ)).Dom = (X : Set ℕ) := by
      ext x
      simp [PFun.mem_res]
    rw [this]
    exact X.finite_toSet

@[simp]
theorem mem_toPFun_ofFinset (X : Finset ℕ) (f : ℕ → G) (x : ℕ) (g : G) :
    g ∈ (ofFinset X f).toPFun x ↔ x ∈ X ∧ f x = g := by
  exact PFun.mem_res f (X : Set ℕ) x g

@[simp]
theorem dom_ofFinset (X : Finset ℕ) (f : ℕ → G) : (ofFinset X f).dom = (X : Set ℕ) := by
  ext x
  simp

@[simp]
theorem domFinset_ofFinset (X : Finset ℕ) (f : ℕ → G) : (ofFinset X f).domFinset = X := by
  ext x
  simp

@[simp]
theorem ran_ofFinset (X : Finset ℕ) (f : ℕ → G) :
    (ofFinset X f).ran = f '' (X : Set ℕ) := by
  ext g
  simp

/-- The partial identity $\pi_X$ on a finite set of variables `X`. -/
def partialId (X : Finset ℕ) : NamedTuple ℕ := ofFinset X id

theorem partialId_def (X : Finset ℕ) : partialId X = ofFinset X id := by rfl

@[simp]
theorem mem_toPFun_partialId (X : Finset ℕ) (x y : ℕ) :
    y ∈ (partialId X).toPFun x ↔ x ∈ X ∧ x = y := by
  exact mem_toPFun_ofFinset X id x y

@[simp]
theorem dom_partialId (X : Finset ℕ) : (partialId X).dom = (X : Set ℕ) := by
  exact dom_ofFinset X id

@[simp]
theorem domFinset_partialId (X : Finset ℕ) : (partialId X).domFinset = X := by
  exact domFinset_ofFinset X id

@[simp]
theorem ran_partialId (X : Finset ℕ) : (partialId X).ran = (X : Set ℕ) := by
  simp [partialId]

@[simp]
theorem partialId_empty : partialId ∅ = (empty : NamedTuple ℕ) := by
  apply ext_mem
  simp

@[simp]
theorem preimage_partialId (X : Finset ℕ) (Z : Set ℕ) :
    (partialId X).preimage Z = (X : Set ℕ) ∩ Z := by
  ext x
  simp only [mem_preimage_iff, mem_toPFun_partialId, Set.mem_inter_iff, Finset.mem_coe]
  constructor
  · rintro ⟨y, hy, hx, rfl⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hZ⟩
    exact ⟨x, hZ, hx, rfl⟩

/-- Singleton named tuple $\langle x : g \rangle$. -/
def single (x : ℕ) (g : G) : NamedTuple G := ofFinset {x} (fun _ ↦ g)

@[simp]
theorem mem_toPFun_single (x y : ℕ) (g h : G) :
    h ∈ (single x g).toPFun y ↔ y = x ∧ g = h := by
  simp [single]

@[simp]
theorem dom_single (x : ℕ) (g : G) : (single x g).dom = {x} := by
  ext y
  simp [single]

@[simp]
theorem ran_single (x : ℕ) (g : G) : (single x g).ran = {g} := by
  ext h
  simp [single, eq_comm]

/-- Pair named tuple $\langle x : g, y : h \rangle$ (with `x` taking precedence if `x = y`). -/
def pair (x y : ℕ) (g h : G) : NamedTuple G :=
  ofFinset {x, y} (fun z ↦ if z = x then g else h)

theorem mem_toPFun_pair {x y : ℕ} (hxy : x ≠ y) (g h : G) (z : ℕ) (a : G) :
    a ∈ (pair x y g h).toPFun z ↔ (z = x ∧ g = a) ∨ (z = y ∧ h = a) := by
  simp only [pair, mem_toPFun_ofFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, ha⟩
    · simp only [↓reduceIte] at ha
      exact Or.inl ⟨rfl, ha⟩
    · simp only [hxy.symm, ↓reduceIte] at ha
      exact Or.inr ⟨rfl, ha⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, by simp⟩
    · exact ⟨Or.inr rfl, by simp [hxy.symm]⟩

@[simp]
theorem dom_pair (x y : ℕ) (g h : G) : (pair x y g h).dom = {x, y} := by
  ext z
  simp [pair]

/-- Constant pair transformation $\tfrac{xx}{xy}$ mapping $\{x, y\}$ constantly to `x`. -/
def constPair (x y : ℕ) : NamedTuple ℕ := ofFinset {x, y} (fun _ ↦ x)

@[simp]
theorem mem_toPFun_constPair (x y z w : ℕ) :
    w ∈ (constPair x y).toPFun z ↔ (z = x ∨ z = y) ∧ x = w := by
  simp [constPair]

@[simp]
theorem dom_constPair (x y : ℕ) : (constPair x y).dom = {x, y} := by
  ext z
  simp [constPair]

@[simp]
theorem preimage_constPair {x y : ℕ} {Z : Set ℕ} (hx : x ∈ Z) :
    (constPair x y).preimage Z = {x, y} := by
  ext z
  simp only [mem_preimage_iff, mem_toPFun_constPair, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, _, hz, _⟩
    exact hz
  · intro hz
    exact ⟨x, hx, hz, rfl⟩

/-- Construct a named tuple $\langle x_1 : f(0), \dots, x_n : f(n-1) \rangle$ on
`Finset.range n`. -/
def ofFin {n : ℕ} (f : Fin n → G) : NamedTuple G where
  toPFun := fun x ↦ ⟨x < n, fun h ↦ f ⟨x, h⟩⟩
  dom_finite := by
    have : (PFun.Dom (fun x : ℕ ↦ (⟨x < n, fun h ↦ f ⟨x, h⟩⟩ : Part G))) =
        (Finset.range n : Set ℕ) := by
      ext x
      simp [PFun.Dom]
    rw [this]
    exact (Finset.range n).finite_toSet

@[simp]
theorem mem_toPFun_ofFin {n : ℕ} (f : Fin n → G) (x : ℕ) (g : G) :
    g ∈ (ofFin f).toPFun x ↔ ∃ h : x < n, f ⟨x, h⟩ = g := by
  exact Part.mem_mk_iff

@[simp]
theorem dom_ofFin {n : ℕ} (f : Fin n → G) :
    (ofFin f).dom = (Finset.range n : Set ℕ) := by
  ext x
  simp [dom, ofFin, PFun.Dom]

@[simp]
theorem domFinset_ofFin {n : ℕ} (f : Fin n → G) :
    (ofFin f).domFinset = Finset.range n := by
  ext x
  simp

@[simp]
theorem ran_ofFin {n : ℕ} (f : Fin n → G) : (ofFin f).ran = Set.range f := by
  ext g
  simp only [mem_ran_iff, mem_toPFun_ofFin, Set.mem_range]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩, fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩⟩

@[simp]
theorem ofFin_zero (f : Fin 0 → G) : ofFin f = empty := by
  apply ext_mem
  intro x g
  simp

/-- Left-biased union of two named tuples on `t₁.dom ∪ t₂.dom`; when `t₁` and `t₂` agree on
overlapping variables, this is their compatible gluing. -/
noncomputable def unionLeft (t₁ t₂ : NamedTuple G) : NamedTuple G where
  toPFun := fun x ↦
    ⟨x ∈ t₁.dom ∪ t₂.dom, fun hx ↦ by
      classical
      exact if h₁ : x ∈ t₁.dom then (t₁.toPFun x).get h₁
        else (t₂.toPFun x).get (hx.resolve_left h₁)⟩
  dom_finite := by
    have : (PFun.Dom (fun x ↦
        (⟨x ∈ t₁.dom ∪ t₂.dom, fun hx ↦ by
          classical
          exact if h₁ : x ∈ t₁.dom then (t₁.toPFun x).get h₁
            else (t₂.toPFun x).get (hx.resolve_left h₁)⟩ : Part G))) = t₁.dom ∪ t₂.dom := rfl
    rw [this]
    exact t₁.dom_finite.union t₂.dom_finite

theorem mem_toPFun_unionLeft {t₁ t₂ : NamedTuple G}
    (hcompat : ∀ x g₁ g₂, g₁ ∈ t₁.toPFun x → g₂ ∈ t₂.toPFun x → g₁ = g₂)
    {x : ℕ} {g : G} :
    g ∈ (unionLeft t₁ t₂).toPFun x ↔ g ∈ t₁.toPFun x ∨ g ∈ t₂.toPFun x := by
  classical
  simp only [unionLeft, Part.mem_mk_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    by_cases h₁ : x ∈ t₁.dom
    · simp only [h₁, ↓reduceDIte]
      exact Or.inl (Part.get_mem h₁)
    · simp only [h₁, ↓reduceDIte]
      exact Or.inr (Part.get_mem (hx.resolve_left h₁))
  · rintro (h₁ | h₂)
    · have hd : x ∈ t₁.dom := mem_dom_iff.2 ⟨g, h₁⟩
      refine ⟨Or.inl hd, ?_⟩
      simp only [hd, ↓reduceDIte]
      exact Part.mem_unique (Part.get_mem hd) h₁
    · have hd₂ : x ∈ t₂.dom := mem_dom_iff.2 ⟨g, h₂⟩
      refine ⟨Or.inr hd₂, ?_⟩
      by_cases h₁ : x ∈ t₁.dom
      · simp only [h₁, ↓reduceDIte]
        exact hcompat x _ g (Part.get_mem h₁) h₂
      · simp only [h₁, ↓reduceDIte]
        exact Part.mem_unique (Part.get_mem hd₂) h₂

@[simp]
theorem dom_unionLeft (t₁ t₂ : NamedTuple G) :
    (unionLeft t₁ t₂).dom = t₁.dom ∪ t₂.dom := by
  ext x
  simp [dom, unionLeft, PFun.Dom]

/-! ### Composition, restriction, astriction, and post-composition -/

/-- Composition $t \circ f$ of a named tuple `t : NamedTuple G` with a finite partial
transformation `f : NamedTuple ℕ`. -/
def comp (t : NamedTuple G) (f : NamedTuple ℕ) : NamedTuple G where
  toPFun := t.toPFun.comp f.toPFun
  dom_finite := by
    rw [PFun.dom_comp]
    exact f.dom_finite.subset (PFun.preimage_subset_dom f.toPFun t.toPFun.Dom)

@[simp]
theorem mem_toPFun_comp (t : NamedTuple G) (f : NamedTuple ℕ) (x : ℕ) (g : G) :
    g ∈ (t.comp f).toPFun x ↔ ∃ y, y ∈ f.toPFun x ∧ g ∈ t.toPFun y := by
  exact Part.mem_bind_iff

@[simp]
theorem dom_comp (t : NamedTuple G) (f : NamedTuple ℕ) :
    (t.comp f).dom = f.preimage t.dom := by
  ext x
  simp only [mem_dom_iff, mem_toPFun_comp, mem_preimage_iff]
  exact ⟨fun ⟨g, y, hy, hg⟩ ↦ ⟨y, ⟨g, hg⟩, hy⟩, fun ⟨y, ⟨g, hg⟩, hy⟩ ↦ ⟨g, y, hy, hg⟩⟩

@[simp]
theorem preimage_comp (t : NamedTuple G) (f : NamedTuple ℕ) (Z : Set G) :
    (t.comp f).preimage Z = f.preimage (t.preimage Z) := by
  exact PFun.preimage_comp t.toPFun f.toPFun Z

theorem ran_comp_subset (t : NamedTuple G) (f : NamedTuple ℕ) :
    (t.comp f).ran ⊆ t.ran := by
  intro g hg
  rw [mem_ran_iff] at hg ⊢
  obtain ⟨x, hx⟩ := hg
  rw [mem_toPFun_comp] at hx
  obtain ⟨y, _, hgy⟩ := hx
  exact ⟨y, hgy⟩

theorem comp_assoc (t : NamedTuple G) (f g : NamedTuple ℕ) :
    (t.comp f).comp g = t.comp (f.comp g) :=
  NamedTuple.ext (PFun.comp_assoc t.toPFun f.toPFun g.toPFun)

@[simp]
theorem comp_empty (t : NamedTuple G) : t.comp empty = empty := by
  apply ext_mem
  simp

@[simp]
theorem empty_comp (f : NamedTuple ℕ) : (empty : NamedTuple G).comp f = empty := by
  apply ext_mem
  simp

@[simp]
theorem partialId_comp_partialId (X Y : Finset ℕ) :
    (partialId X).comp (partialId Y) = partialId (X ∩ Y) := by
  apply ext_mem
  intro x y
  simp only [mem_toPFun_comp, mem_toPFun_partialId, Finset.mem_inter]
  constructor
  · rintro ⟨z, ⟨hy, rfl⟩, hx, rfl⟩
    exact ⟨⟨hx, hy⟩, rfl⟩
  · rintro ⟨⟨hx, hy⟩, rfl⟩
    exact ⟨x, ⟨hy, rfl⟩, hx, rfl⟩

/-- Restriction $t|_Z$ of a named tuple to an arbitrary set of variables `Z ⊆ ℕ`. -/
def restrict (t : NamedTuple G) (Z : Set ℕ) : NamedTuple G where
  toPFun := t.toPFun.comp (PFun.res id Z)
  dom_finite := by
    have hsub : (t.toPFun.comp (PFun.res id Z)).Dom ⊆ t.toPFun.Dom := by
      intro x hx
      rw [PFun.dom_comp, PFun.mem_preimage] at hx
      obtain ⟨y, hy, hres⟩ := hx
      rw [PFun.mem_res] at hres
      have hxy : x = y := hres.2
      exact hxy ▸ hy
    exact t.dom_finite.subset hsub

@[simp]
theorem mem_toPFun_restrict (t : NamedTuple G) (Z : Set ℕ) (x : ℕ) (g : G) :
    g ∈ (t.restrict Z).toPFun x ↔ x ∈ Z ∧ g ∈ t.toPFun x := by
  refine Part.mem_bind_iff.trans ?_
  constructor
  · rintro ⟨y, hy, hg⟩
    rw [PFun.mem_res] at hy
    have hxy : x = y := hy.2
    exact ⟨hy.1, hxy ▸ hg⟩
  · rintro ⟨hx, hg⟩
    exact ⟨x, (PFun.mem_res id Z x x).2 ⟨hx, rfl⟩, hg⟩

@[simp]
theorem dom_restrict (t : NamedTuple G) (Z : Set ℕ) :
    (t.restrict Z).dom = t.dom ∩ Z := by
  ext x
  simp only [mem_dom_iff, mem_toPFun_restrict, Set.mem_inter_iff]
  exact ⟨fun ⟨g, hZ, hg⟩ ↦ ⟨⟨g, hg⟩, hZ⟩, fun ⟨⟨g, hg⟩, hZ⟩ ↦ ⟨g, hZ, hg⟩⟩

theorem restrict_coe (t : NamedTuple G) (Y : Finset ℕ) :
    t.restrict (Y : Set ℕ) = t.comp (partialId Y) := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_restrict, Finset.mem_coe, mem_toPFun_comp, mem_toPFun_partialId]
  constructor
  · rintro ⟨hY, hg⟩
    exact ⟨x, ⟨hY, rfl⟩, hg⟩
  · rintro ⟨y, ⟨hY, rfl⟩, hg⟩
    exact ⟨hY, hg⟩

theorem comp_partialId_eq_restrict (t : NamedTuple G) (Y : Finset ℕ) :
    t.comp (partialId Y) = t.restrict (Y : Set ℕ) :=
  (restrict_coe t Y).symm

@[simp]
theorem restrict_dom (t : NamedTuple G) : t.restrict t.dom = t := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_restrict, mem_dom_iff, and_iff_right_iff_imp]
  exact fun h ↦ ⟨g, h⟩

theorem restrict_eq_self_of_dom_subset {t : NamedTuple G} {Z : Set ℕ} (h : t.dom ⊆ Z) :
    t.restrict Z = t := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_restrict, and_iff_right_iff_imp]
  exact fun hg ↦ h (mem_dom_iff.2 ⟨g, hg⟩)

@[simp]
theorem comp_partialId_domFinset (t : NamedTuple G) :
    t.comp (partialId t.domFinset) = t := by
  rw [comp_partialId_eq_restrict, coe_domFinset, restrict_dom]

theorem restrict_restrict (t : NamedTuple G) (Z₁ Z₂ : Set ℕ) :
    (t.restrict Z₁).restrict Z₂ = t.restrict (Z₁ ∩ Z₂) := by
  apply ext_mem
  intro x g
  simp [and_assoc, and_left_comm]

theorem restrict_univ (t : NamedTuple G) : t.restrict Set.univ = t := by
  apply ext_mem
  simp

/-- Astriction $t|^Z$ of a named tuple to a codomain subset `Z ⊆ G`. -/
def astrict (t : NamedTuple G) (Z : Set G) : NamedTuple G where
  toPFun := (PFun.res id Z).comp t.toPFun
  dom_finite := by
    rw [PFun.dom_comp]
    exact t.dom_finite.subset (PFun.preimage_subset_dom t.toPFun _)

@[simp]
theorem mem_toPFun_astrict (t : NamedTuple G) (Z : Set G) (x : ℕ) (g : G) :
    g ∈ (t.astrict Z).toPFun x ↔ g ∈ Z ∧ g ∈ t.toPFun x := by
  refine Part.mem_bind_iff.trans ?_
  constructor
  · rintro ⟨y, hy, hg⟩
    rw [PFun.mem_res] at hg
    have hyg : y = g := hg.2
    exact ⟨hyg ▸ hg.1, hyg ▸ hy⟩
  · rintro ⟨hZ, hg⟩
    exact ⟨g, hg, (PFun.mem_res id Z g g).2 ⟨hZ, rfl⟩⟩

@[simp]
theorem dom_astrict (t : NamedTuple G) (Z : Set G) :
    (t.astrict Z).dom = t.preimage Z := by
  ext x
  simp

@[simp]
theorem ran_astrict (t : NamedTuple G) (Z : Set G) :
    (t.astrict Z).ran = t.ran ∩ Z := by
  ext g
  simp only [mem_ran_iff, mem_toPFun_astrict, Set.mem_inter_iff]
  exact ⟨fun ⟨x, hZ, hg⟩ ↦ ⟨⟨x, hg⟩, hZ⟩, fun ⟨⟨x, hg⟩, hZ⟩ ↦ ⟨x, hZ, hg⟩⟩

theorem astrict_coe (f : NamedTuple ℕ) (Y : Finset ℕ) :
    f.astrict (Y : Set ℕ) = (partialId Y).comp f := by
  apply ext_mem
  intro x y
  simp only [mem_toPFun_astrict, Finset.mem_coe, mem_toPFun_comp, mem_toPFun_partialId]
  constructor
  · rintro ⟨hY, hy⟩
    exact ⟨y, hy, hY, rfl⟩
  · rintro ⟨z, hz, hY, rfl⟩
    exact ⟨hY, hz⟩

theorem partialId_comp_eq_astrict (Y : Finset ℕ) (f : NamedTuple ℕ) :
    (partialId Y).comp f = f.astrict (Y : Set ℕ) :=
  (astrict_coe f Y).symm

theorem comp_astrict_dom (t : NamedTuple G) (f : NamedTuple ℕ) :
    t.comp (f.astrict t.dom) = t.comp f := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_comp, mem_toPFun_astrict, mem_dom_iff]
  constructor
  · rintro ⟨y, ⟨_, hy⟩, hg⟩
    exact ⟨y, hy, hg⟩
  · rintro ⟨y, hy, hg⟩
    exact ⟨y, ⟨⟨g, hg⟩, hy⟩, hg⟩

theorem astrict_eq_self_of_ran_subset {t : NamedTuple G} {Z : Set G} (h : t.ran ⊆ Z) :
    t.astrict Z = t := by
  apply ext_mem
  intro x g
  simp only [mem_toPFun_astrict, and_iff_right_iff_imp]
  exact fun hg ↦ h ⟨x, hg⟩

@[simp]
theorem astrict_univ (t : NamedTuple G) : t.astrict Set.univ = t :=
  astrict_eq_self_of_ran_subset (Set.subset_univ _)

theorem astrict_astrict (t : NamedTuple G) (Z₁ Z₂ : Set G) :
    (t.astrict Z₁).astrict Z₂ = t.astrict (Z₁ ∩ Z₂) := by
  apply ext_mem
  intro x g
  simp [and_assoc, and_left_comm]

theorem astrict_partialId (Y : Finset ℕ) (Z : Set ℕ) (W : Finset ℕ)
    (hW : (W : Set ℕ) = (Y : Set ℕ) ∩ Z) :
    (partialId Y).astrict Z = partialId W := by
  apply ext_mem
  intro x y
  simp only [mem_toPFun_astrict, mem_toPFun_partialId]
  constructor
  · rintro ⟨hyZ, hxY, rfl⟩
    have hxW : x ∈ (W : Set ℕ) := hW ▸ ⟨hxY, hyZ⟩
    exact ⟨hxW, rfl⟩
  · rintro ⟨hxW, rfl⟩
    have hxYZ : x ∈ (Y : Set ℕ) ∩ Z := hW ▸ hxW
    exact ⟨hxYZ.2, hxYZ.1, rfl⟩

/-- Post-composition $q \circ t$ of a named tuple `t : NamedTuple G` by a total map `q : G → H`. -/
def map (q : G → H) (t : NamedTuple G) : NamedTuple H where
  toPFun := PFun.map q t.toPFun
  dom_finite := by
    rw [PFun.dom_map]
    exact t.dom_finite

@[simp]
theorem mem_toPFun_map (q : G → H) (t : NamedTuple G) (x : ℕ) (h : H) :
    h ∈ (t.map q).toPFun x ↔ ∃ g, g ∈ t.toPFun x ∧ q g = h := by
  exact PFun.mem_map q t.toPFun x h

@[simp]
theorem dom_map (q : G → H) (t : NamedTuple G) : (t.map q).dom = t.dom := by
  exact PFun.dom_map q t.toPFun

@[simp]
theorem domFinset_map (q : G → H) (t : NamedTuple G) : (t.map q).domFinset = t.domFinset := by
  ext x
  simp

@[simp]
theorem ran_map (q : G → H) (t : NamedTuple G) : (t.map q).ran = q '' t.ran := by
  exact PFun.ran_map q t.toPFun

theorem map_comp (q : G → H) (t : NamedTuple G) (f : NamedTuple ℕ) :
    (t.map q).comp f = (t.comp f).map q := by
  apply ext_mem
  intro x h
  simp only [mem_toPFun_comp, mem_toPFun_map]
  constructor
  · rintro ⟨y, hy, g, hg, rfl⟩
    exact ⟨g, ⟨y, hy, hg⟩, rfl⟩
  · rintro ⟨g, ⟨y, hy, hg⟩, rfl⟩
    exact ⟨y, hy, g, hg, rfl⟩

theorem map_restrict (q : G → H) (t : NamedTuple G) (Z : Set ℕ) :
    (t.map q).restrict Z = (t.restrict Z).map q := by
  apply ext_mem
  intro x h
  simp only [mem_toPFun_restrict, mem_toPFun_map]
  exact ⟨fun ⟨hZ, g, hg, hq⟩ ↦ ⟨g, ⟨hZ, hg⟩, hq⟩, fun ⟨g, ⟨hZ, hg⟩, hq⟩ ↦ ⟨hZ, g, hg, hq⟩⟩

theorem exists_map_eq_of_surjective {q : G → H} (hq : Function.Surjective q)
    (s : NamedTuple H) : ∃ t : NamedTuple G, t.map q = s := by
  choose r hr using hq
  refine ⟨s.map r, ?_⟩
  apply ext_mem
  intro x h
  simp only [mem_toPFun_map]
  constructor
  · rintro ⟨g, ⟨h', hh', rfl⟩, rfl⟩
    rwa [hr h']
  · intro hh
    exact ⟨r h, ⟨h, hh, rfl⟩, hr h⟩

/-! ### Extension order and `⊕`-decomposition -/

/-- Extension partial order on named tuples: $t_1 \leq t_2$ iff $t_2$ extends $t_1$. -/
instance instPartialOrder : PartialOrder (NamedTuple G) where
  le t₁ t₂ := ∀ x g, g ∈ t₁.toPFun x → g ∈ t₂.toPFun x
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ x g h := h₂₃ x g (h₁₂ x g h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_mem fun x g ↦ ⟨h₁₂ x g, h₂₁ x g⟩

theorem le_iff {t₁ t₂ : NamedTuple G} :
    t₁ ≤ t₂ ↔ ∀ x g, g ∈ t₁.toPFun x → g ∈ t₂.toPFun x := by
  rfl

theorem le_iff_restrict {t₁ t₂ : NamedTuple G} :
    t₁ ≤ t₂ ↔ t₂.restrict t₁.dom = t₁ := by
  constructor
  · intro h
    apply ext_mem
    intro x g
    simp only [mem_toPFun_restrict, mem_dom_iff]
    constructor
    · rintro ⟨⟨g', hg'⟩, hg⟩
      have := mem_unique (h x g' hg') hg
      rwa [← this]
    · intro hg
      exact ⟨⟨g, hg⟩, h x g hg⟩
  · intro h x g hg
    have hg' : g ∈ (t₂.restrict t₁.dom).toPFun x := h.symm ▸ hg
    exact (mem_toPFun_restrict _ _ _ _).1 hg' |>.2

theorem le_iff_comp_partialId {t₁ t₂ : NamedTuple G} :
    t₁ ≤ t₂ ↔ t₂.comp (partialId t₁.domFinset) = t₁ := by
  rw [comp_partialId_eq_restrict, coe_domFinset, le_iff_restrict]

theorem dom_subset_of_le {t₁ t₂ : NamedTuple G} (h : t₁ ≤ t₂) : t₁.dom ⊆ t₂.dom := by
  intro x hx
  rw [mem_dom_iff] at hx ⊢
  obtain ⟨g, hg⟩ := hx
  exact ⟨g, h x g hg⟩

theorem ran_subset_of_le {t₁ t₂ : NamedTuple G} (h : t₁ ≤ t₂) : t₁.ran ⊆ t₂.ran := by
  intro g hg
  rw [mem_ran_iff] at hg ⊢
  obtain ⟨x, hx⟩ := hg
  exact ⟨x, h x g hx⟩

@[simp]
theorem empty_le (t : NamedTuple G) : empty ≤ t := by
  intro x g hg
  exact (mem_toPFun_empty x g hg).elim

theorem restrict_le (t : NamedTuple G) (Z : Set ℕ) : t.restrict Z ≤ t := by
  intro x g hg
  exact (mem_toPFun_restrict t Z x g).1 hg |>.2

theorem astrict_le (t : NamedTuple G) (Z : Set G) : t.astrict Z ≤ t := by
  intro x g hg
  exact (mem_toPFun_astrict t Z x g).1 hg |>.2

/-- The relation $t = t_1 \oplus t_2$: $t_1, t_2 \leq t$ and $\mathrm{rng}(t) =
\mathrm{rng}(t_1) \cup \mathrm{rng}(t_2)$. -/
def IsOplus (t t₁ t₂ : NamedTuple G) : Prop :=
  t₁ ≤ t ∧ t₂ ≤ t ∧ t.ran = t₁.ran ∪ t₂.ran

theorem isOplus_iff {t t₁ t₂ : NamedTuple G} :
    IsOplus t t₁ t₂ ↔ t₁ ≤ t ∧ t₂ ≤ t ∧ t.ran = t₁.ran ∪ t₂.ran := by
  rfl

end NamedTuple

end Papers.arxiv_2206_07790
