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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2206_07790.Defs
public import Papers.arxiv_2206_07790.Foldings

/-!
# Derived Properties of Orbital Semilattices

Formalization of Section 4 ("Derived Results") of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), proved under standard Lean axioms from the
axioms of an `OrbitalSemilattice`.

## Main declarations

* `OrbitalSemilattice.dom_anti`, `dom_diag`, `dom_diag_self`, `diag_ne_bot`, `dom_bot`,
  `ne_bot_iff_dom_finite`, `dom_top`, `eq_top_iff_dom_empty`, `bot_ne_top`, `nontrivial`,
  `top_rmul`, `rmul_astrict_dom`, `rmul_partialId_of_dom_subset`, `dom_inf`, `dom_finset_inf`,
  `le_iff_rmul_partialId`, `le_iff_rmul_partialId_domFinset`: basic domain, top/bottom,
  astriction, and projection properties.
* `OrbitalSemilattice.finset_inf_rmul`, `fin_inf_rmul`, `inf_rmul`: distributivity of right
  multiplication by injective partial transformations over finite meets.
* `OrbitalSemilattice.diag_self_rmul_single`, `diag_rmul_pair`, `diag_symm`: action of singletons
  and pairs on diagonal elements, and symmetry $d_{xy} = d_{yx}$.
* `OrbitalSemilattice.foldingDiag`, `foldingDiag_le`, `le_foldingDiag_iff`, `foldingDiag_empty`,
  `foldingDiag_anti`: the $\delta$-diagonal $e_\delta = \bigwedge_{x \in \mathrm{def}(\delta)}
  d_{x,\delta(x)}$ and its order API.
* `OrbitalSemilattice.rmul_le_foldingDiag`, `eq_rmul_ran_inf_foldingDiag`,
  `eq_rmul_of_le_foldingDiag`: duplication and absorption laws for foldings.

## Source correspondence

* `arxiv.tex` Section 4 (`\label{props1}`, `\label{domain0}`–`\label{proj2}`):
  `dom_anti`, `dom_diag`, `dom_bot`, `ne_bot_iff_dom_finite`, `eq_top_iff_dom_empty`,
  `bot_ne_top`, `top_rmul`, `rmul_astrict_dom`, `dom_inf`, `le_iff_rmul_partialId`.
* `arxiv.tex` Section 4: `finset_inf_rmul`, `fin_inf_rmul`.
* `arxiv.tex` Section 4:
  `diag_self_rmul_single`, `diag_rmul_pair`.
* `arxiv.tex` Section 4: `diag_symm`.
* `arxiv.tex` Section 4: `foldingDiag`.
* `arxiv.tex` Section 4: `rmul_le_foldingDiag`.
* `arxiv.tex` Section 4: `eq_rmul_ran_inf_foldingDiag`.
* `arxiv.tex` Section 4: `eq_rmul_of_le_foldingDiag`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

open NamedTuple

namespace OrbitalSemilattice

section

variable {V : Type*} [OrbitalSemilattice V]

/-! ### Basic domain, top/bottom, astriction, and projection properties -/

/-- The domain map is antitone:
if $u \leq v$, then $\mathrm{dom}(v) \subseteq \mathrm{dom}(u)$. -/
theorem dom_anti {u v : V} (h : u ≤ v) : dom v ⊆ dom u := by
  intro x hx
  rw [mem_dom_iff] at hx ⊢
  exact le_trans h hx

/-- The domain of a diagonal element $d_{xy}$ is $\{x, y\}$. -/
theorem dom_diag (x y : ℕ) : dom (diag x y : V) = {x, y} := by
  have hx : x ∈ dom (diag x x : V) := mem_dom_iff.2 le_rfl
  rw [diag_eq_rmul, dom_rmul _ (diag_self_ne_bot x), preimage_constPair hx]

/-- The domain of a self-diagonal $d_{xx}$ is $\{x\}$. -/
@[simp]
theorem dom_diag_self (x : ℕ) : dom (diag x x : V) = {x} := by
  rw [dom_diag, Set.pair_eq_singleton]

/-- Every diagonal element $d_{xy}$ is nonzero. -/
theorem diag_ne_bot (x y : ℕ) : (diag x y : V) ≠ ⊥ := by
  rw [diag_eq_rmul]
  exact rmul_ne_bot (diag_self_ne_bot x) (constPair x y)

/-- The domain of the bottom element is the set of all variables. -/
@[simp]
theorem dom_bot : dom (⊥ : V) = Set.univ := by
  ext x
  simp [mem_dom_iff]

/-- An element is nonzero if and only if its domain is finite. -/
theorem ne_bot_iff_dom_finite {u : V} : u ≠ ⊥ ↔ (dom u).Finite := by
  constructor
  · exact dom_finite
  · intro hfin hbot
    rw [hbot, dom_bot] at hfin
    exact Set.infinite_univ hfin

/-- The domain of the top element is empty. -/
@[simp]
theorem dom_top : dom (⊤ : V) = ∅ := by
  have htop : (⊤ : V) = rmul (diag 0 0) (partialId ∅) :=
    (rmul_empty (diag_self_ne_bot 0)).symm
  rw [htop, dom_rmul _ (diag_self_ne_bot 0), preimage_partialId]
  simp

/-- An element equals top if and only if its domain is empty. -/
theorem eq_top_iff_dom_empty {u : V} : u = ⊤ ↔ dom u = ∅ := by
  constructor
  · rintro rfl
    exact dom_top
  · intro hempty
    have hu : u ≠ ⊥ := ne_bot_iff_dom_finite.2 (hempty ▸ Set.finite_empty)
    have hY : ((∅ : Finset ℕ) : Set ℕ) = dom u := by simp [hempty]
    calc
      u = rmul u (partialId ∅) := (rmul_partialId_dom hY).symm
      _ = ⊤ := rmul_empty hu

/-- Bottom and top are distinct in every orbital semilattice. -/
theorem bot_ne_top : (⊥ : V) ≠ ⊤ := by
  intro h
  have hdom : dom (⊥ : V) = dom (⊤ : V) := congrArg dom h
  rw [dom_bot, dom_top] at hdom
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := hdom ▸ Set.mem_univ 0
  exact h0

/-- Every orbital semilattice is nontrivial. -/
theorem nontrivial : Nontrivial V :=
  ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

/-- Right multiplication fixes the top element: $\top \cdot \lambda = \top$. -/
@[simp]
theorem top_rmul (f : NamedTuple ℕ) : rmul (⊤ : V) f = ⊤ := by
  have htop : (⊤ : V) ≠ ⊥ := bot_ne_top.symm
  have hcomp : (partialId ∅).comp f = partialId ∅ := by simp
  calc
    rmul (⊤ : V) f = rmul (rmul (⊤ : V) (partialId ∅)) f := by rw [rmul_empty htop]
    _ = rmul (⊤ : V) ((partialId ∅).comp f) := rmul_comp ⊤ (partialId ∅) f
    _ = rmul (⊤ : V) (partialId ∅) := by rw [hcomp]
    _ = ⊤ := rmul_empty htop

/-- Right multiplication depends only on the astriction to the domain:
$u \cdot \lambda = u \cdot \lambda|^{\mathrm{dom}(u)}$. -/
theorem rmul_astrict_dom (u : V) (f : NamedTuple ℕ) :
    rmul u f = rmul u (f.astrict (dom u)) := by
  by_cases hu : u = ⊥
  · subst hu
    rw [bot_rmul, bot_rmul]
  · calc
      rmul u f = rmul (rmul u (partialId (domFinset u hu))) f := by
        rw [rmul_partialId_domFinset hu]
      _ = rmul u ((partialId (domFinset u hu)).comp f) := rmul_comp u _ f
      _ = rmul u (f.astrict (dom u)) := by
        rw [partialId_comp_eq_astrict, coe_domFinset]

/-- Right multiplication by a partial identity $\pi_X$ fixes $u$ whenever
$\mathrm{dom}(u) \subseteq X$. -/
theorem rmul_partialId_of_dom_subset {u : V} {X : Finset ℕ} (h : dom u ⊆ (X : Set ℕ)) :
    rmul u (partialId X) = u := by
  have hu : u ≠ ⊥ := ne_bot_iff_dom_finite.2 (X.finite_toSet.subset h)
  have hastr : (partialId X).astrict (dom u) = partialId (domFinset u hu) := by
    refine astrict_partialId X (dom u) (domFinset u hu) ?_
    rw [coe_domFinset, Set.inter_eq_right.2 h]
  calc
    rmul u (partialId X) = rmul u ((partialId X).astrict (dom u)) :=
      rmul_astrict_dom u (partialId X)
    _ = rmul u (partialId (domFinset u hu)) := by rw [hastr]
    _ = u := rmul_partialId_domFinset hu

/-- The domain of a nonzero meet is the union of the domains: if $u \wedge v \neq \bot$, then
$\mathrm{dom}(u \wedge v) = \mathrm{dom}(u) \cup \mathrm{dom}(v)$. -/
theorem dom_inf {u v : V} (h : u ⊓ v ≠ ⊥) : dom (u ⊓ v) = dom u ∪ dom v := by
  have hu : u ≠ ⊥ := by
    intro hbot
    rw [hbot, bot_inf_eq] at h
    exact h rfl
  have hv : v ≠ ⊥ := by
    intro hbot
    rw [hbot, inf_bot_eq] at h
    exact h rfl
  let X : Finset ℕ := domFinset u hu ∪ domFinset v hv
  have hX : (X : Set ℕ) = dom u ∪ dom v := by
    simp only [X, Finset.coe_union, coe_domFinset]
  have hsub₁ : (X : Set ℕ) ⊆ dom (u ⊓ v) := by
    rw [hX]
    exact Set.union_subset (dom_anti inf_le_left) (dom_anti inf_le_right)
  have hle_u : rmul (u ⊓ v) (partialId X) ≤ u := by
    calc
      rmul (u ⊓ v) (partialId X) ≤ rmul u (partialId X) := rmul_mono (partialId X) inf_le_left
      _ = u := rmul_partialId_of_dom_subset (hX ▸ Set.subset_union_left)
  have hle_v : rmul (u ⊓ v) (partialId X) ≤ v := by
    calc
      rmul (u ⊓ v) (partialId X) ≤ rmul v (partialId X) := rmul_mono (partialId X) inf_le_right
      _ = v := rmul_partialId_of_dom_subset (hX ▸ Set.subset_union_right)
  have heq : u ⊓ v = rmul (u ⊓ v) (partialId X) :=
    le_antisymm (le_rmul_partialId (u ⊓ v) X) (le_inf hle_u hle_v)
  have hsub₂ : dom (u ⊓ v) ⊆ (X : Set ℕ) := by
    have hdom_eq : dom (u ⊓ v) = (X : Set ℕ) ∩ dom (u ⊓ v) := by
      calc
        dom (u ⊓ v) = dom (rmul (u ⊓ v) (partialId X)) := congrArg dom heq
        _ = (partialId X).preimage (dom (u ⊓ v)) := dom_rmul (partialId X) h
        _ = (X : Set ℕ) ∩ dom (u ⊓ v) := preimage_partialId X (dom (u ⊓ v))
    rw [hdom_eq]
    exact Set.inter_subset_left
  rw [← hX]
  exact Set.Subset.antisymm hsub₂ hsub₁

/-- The domain of a nonzero finite meet is the union of the domains. -/
theorem dom_finset_inf {ι : Type*} (s : Finset ι) (g : ι → V) (h : s.inf g ≠ ⊥) :
    dom (s.inf g) = ⋃ i ∈ s, dom (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.inf_insert] at h ⊢
    have hs : s.inf g ≠ ⊥ := by
      intro hbot
      rw [hbot, inf_bot_eq] at h
      exact h rfl
    rw [dom_inf h, ih hs]
    ext x
    simp

/-- Order characterization via projection onto the domain of the upper bound:
$u \leq v \iff u \cdot \pi_{\mathrm{dom}(v)} \leq v$. -/
theorem le_iff_rmul_partialId {u v : V} {Y : Finset ℕ} (hY : (Y : Set ℕ) = dom v) :
    u ≤ v ↔ rmul u (partialId Y) ≤ v := by
  constructor
  · intro h
    calc
      rmul u (partialId Y) ≤ rmul v (partialId Y) := rmul_mono (partialId Y) h
      _ = v := rmul_partialId_dom hY
  · intro h
    exact le_trans (le_rmul_partialId u Y) h

/-- Order characterization via projection onto `domFinset v hv`. -/
theorem le_iff_rmul_partialId_domFinset {u v : V} (hv : v ≠ ⊥) :
    u ≤ v ↔ rmul u (partialId (domFinset v hv)) ≤ v :=
  le_iff_rmul_partialId (coe_domFinset v hv)

/-! ### Distributivity over finite meets for injective transformations -/

/-- Right multiplication by an injective transformation whose range contains the domains of all
factors distributes over finite meets. -/
theorem finset_inf_rmul {ι : Type*} (s : Finset ι) (g : ι → V) {f : NamedTuple ℕ}
    (hf : f.Injective) (hdom : ∀ i ∈ s, dom (g i) ⊆ f.ran) :
    rmul (s.inf g) f = s.inf (fun i ↦ rmul (g i) f) := by
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro i hi
    exact rmul_mono f (Finset.inf_le hi)
  · set w : V := s.inf (fun i ↦ rmul (g i) f)
    by_cases hw : w = ⊥
    · rw [hw]
      exact bot_le
    · have hgi : ∀ i ∈ s, g i ≠ ⊥ := by
        intro i hi hbot
        have hle : w ≤ rmul (g i) f := Finset.inf_le hi
        rw [hbot, bot_rmul, le_bot_iff] at hle
        exact hw hle
      have hw_dom : dom w ⊆ (f.domFinset : Set ℕ) := by
        rw [dom_finset_inf s (fun i ↦ rmul (g i) f) hw, NamedTuple.coe_domFinset]
        intro x hx
        simp only [Set.mem_iUnion] at hx
        obtain ⟨i, hi, hx⟩ := hx
        rw [dom_rmul f (hgi i hi)] at hx
        exact f.preimage_subset_dom (dom (g i)) hx
      have hw_eq : rmul w (partialId f.domFinset) = w :=
        rmul_partialId_of_dom_subset hw_dom
      have hw_le : rmul w f.rightInvTrans ≤ s.inf g := by
        rw [Finset.le_inf_iff]
        intro i hi
        have hdom_i : dom (g i) ⊆ (f.ranFinset : Set ℕ) := by
          rw [coe_ranFinset]
          exact hdom i hi
        calc
          rmul w f.rightInvTrans ≤ rmul (rmul (g i) f) f.rightInvTrans :=
            rmul_mono f.rightInvTrans (Finset.inf_le hi)
          _ = rmul (g i) (f.comp f.rightInvTrans) := rmul_comp (g i) f f.rightInvTrans
          _ = rmul (g i) (partialId f.ranFinset) := by rw [comp_rightInvTrans]
          _ = g i := rmul_partialId_of_dom_subset hdom_i
      calc
        w = rmul w (partialId f.domFinset) := hw_eq.symm
        _ = rmul w (f.rightInvTrans.comp f) := by rw [rightInvTrans_comp_of_injective hf]
        _ = rmul (rmul w f.rightInvTrans) f := (rmul_comp w f.rightInvTrans f).symm
        _ ≤ rmul (s.inf g) f := rmul_mono f hw_le

/-- Right multiplication by an injective transformation distributes over finite `Fin`-indexed
meets whose domains lie in its range. -/
theorem fin_inf_rmul {n : ℕ} (v : Fin n → V) {f : NamedTuple ℕ}
    (hf : f.Injective) (hdom : ∀ i : Fin n, dom (v i) ⊆ f.ran) :
    rmul (Finset.univ.inf v) f = Finset.univ.inf (fun i ↦ rmul (v i) f) :=
  finset_inf_rmul Finset.univ v hf (fun i _ ↦ hdom i)

/-- Binary distributivity of right multiplication by an injective transformation whose range
contains both domains. -/
theorem inf_rmul {u v : V} {f : NamedTuple ℕ} (hf : f.Injective)
    (hu : dom u ⊆ f.ran) (hv : dom v ⊆ f.ran) :
    rmul (u ⊓ v) f = rmul u f ⊓ rmul v f := by
  have h := finset_inf_rmul ({true, false} : Finset Bool) (fun b ↦ if b then u else v) hf (by
    intro b _
    cases b <;> assumption)
  simpa using h

/-! ### Action on diagonals and symmetry -/

private theorem diag_self_rmul_single_le (y z : ℕ) :
    rmul (diag y y : V) (single z y) ≤ diag z z := by
  have hdom : dom (rmul (diag y y : V) (single z y)) = {z} := by
    rw [dom_rmul _ (diag_self_ne_bot y), dom_diag_self]
    ext w
    simp
  have hz : z ∈ dom (rmul (diag y y : V) (single z y)) := by
    rw [hdom]
    exact Set.mem_singleton z
  exact mem_dom_iff.1 hz

/-- Renaming a self-diagonal via a singleton partial transformation:
$d_{yy} \cdot \tfrac{y}{z} = d_{zz}$. -/
theorem diag_self_rmul_single (y z : ℕ) :
    rmul (diag y y : V) (single z y) = diag z z := by
  apply le_antisymm (diag_self_rmul_single_le y z)
  have hcomp : (single y z).comp (single z y) = partialId {z} := by
    apply ext_mem
    intro x w
    simp only [mem_toPFun_comp, mem_toPFun_single, mem_toPFun_partialId, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨y, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hdom_z : (({z} : Finset ℕ) : Set ℕ) = dom (diag z z : V) := by
    simp
  calc
    (diag z z : V) = rmul (diag z z) (partialId {z}) := (rmul_partialId_dom hdom_z).symm
    _ = rmul (diag z z) ((single y z).comp (single z y)) := by rw [hcomp]
    _ = rmul (rmul (diag z z) (single y z)) (single z y) := (rmul_comp _ _ _).symm
    _ ≤ rmul (diag y y) (single z y) := rmul_mono (single z y) (diag_self_rmul_single_le z y)

/-- Renaming a diagonal via a pair partial transformation:
$d_{z_1 z_2} \cdot \tfrac{z_1 z_2}{y_1 y_2} = d_{y_1 y_2}$ for $y_1 \neq y_2$. -/
theorem diag_rmul_pair {y₁ y₂ z₁ z₂ : ℕ} (hy : y₁ ≠ y₂) :
    rmul (diag z₁ z₂ : V) (pair y₁ y₂ z₁ z₂) = diag y₁ y₂ := by
  have hcomp :
      ((single z₁ y₁).comp (constPair z₁ z₂)).comp (pair y₁ y₂ z₁ z₂) = constPair y₁ y₂ := by
    apply ext_mem
    intro x w
    simp only [mem_toPFun_comp, mem_toPFun_pair hy, mem_toPFun_constPair, mem_toPFun_single]
    constructor
    · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, b, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
    · rintro ⟨rfl | rfl, rfl⟩
      · exact ⟨z₁, Or.inl ⟨rfl, rfl⟩, z₁, ⟨Or.inl rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · exact ⟨z₂, Or.inr ⟨rfl, rfl⟩, z₁, ⟨Or.inr rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  calc
    rmul (diag z₁ z₂ : V) (pair y₁ y₂ z₁ z₂)
        = rmul (rmul (diag z₁ z₁) (constPair z₁ z₂)) (pair y₁ y₂ z₁ z₂) := by
          rw [diag_eq_rmul]
    _ = rmul (rmul (rmul (diag y₁ y₁) (single z₁ y₁)) (constPair z₁ z₂)) (pair y₁ y₂ z₁ z₂) := by
          rw [diag_self_rmul_single y₁ z₁]
    _ = rmul (diag y₁ y₁) (((single z₁ y₁).comp (constPair z₁ z₂)).comp (pair y₁ y₂ z₁ z₂)) := by
          rw [rmul_comp, rmul_comp, ← comp_assoc]
    _ = rmul (diag y₁ y₁) (constPair y₁ y₂) := by rw [hcomp]
    _ = diag y₁ y₂ := (diag_eq_rmul y₁ y₂).symm

/-- Diagonals are symmetric: $d_{xy} = d_{yx}$. -/
theorem diag_symm (x y : ℕ) : (diag x y : V) = diag y x := by
  have hcomp : (single x y).comp (constPair x y) = constPair y x := by
    apply ext_mem
    intro z w
    simp only [mem_toPFun_comp, mem_toPFun_constPair, mem_toPFun_single]
    constructor
    · rintro ⟨a, ⟨hz, rfl⟩, _, rfl⟩
      exact ⟨hz.symm, rfl⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨x, ⟨hz.symm, rfl⟩, rfl, rfl⟩
  calc
    (diag x y : V) = rmul (diag x x) (constPair x y) := diag_eq_rmul x y
    _ = rmul (rmul (diag y y) (single x y)) (constPair x y) := by
      rw [diag_self_rmul_single y x]
    _ = rmul (diag y y) ((single x y).comp (constPair x y)) := rmul_comp _ _ _
    _ = rmul (diag y y) (constPair y x) := by rw [hcomp]
    _ = diag y x := (diag_eq_rmul y x).symm

end

/-! ### Folding diagonals and duplication laws -/

/-- The $\delta$-diagonal $e_\delta := \bigwedge_{x \in \mathrm{def}(\delta)} d_{x,\delta(x)}$. -/
noncomputable def foldingDiag (V : Type*) [OrbitalSemilattice V] (δ : NamedTuple ℕ) : V := by
  classical
  exact δ.domFinset.inf (fun x ↦ if h : (δ.toPFun x).Dom then diag x ((δ.toPFun x).get h) else ⊤)

section

variable {V : Type*} [OrbitalSemilattice V]

/-- Each pair $(x, y)$ in the graph of $\delta$ gives an upper bound $e_\delta \leq d_{xy}$. -/
theorem foldingDiag_le {δ : NamedTuple ℕ} {x y : ℕ} (hxy : y ∈ δ.toPFun x) :
    foldingDiag V δ ≤ diag x y := by
  classical
  have hx : x ∈ δ.domFinset :=
    (NamedTuple.mem_domFinset δ x).2 (NamedTuple.mem_dom_iff.2 ⟨y, hxy⟩)
  have hdom : (δ.toPFun x).Dom := Part.dom_iff_mem.2 ⟨y, hxy⟩
  have hget : (δ.toPFun x).get hdom = y := mem_unique (Part.get_mem hdom) hxy
  calc
    foldingDiag V δ
        ≤ if h : (δ.toPFun x).Dom then diag x ((δ.toPFun x).get h) else ⊤ :=
          Finset.inf_le hx
    _ = diag x y := by simp [hdom, hget]

/-- Order characterization of the $\delta$-diagonal: $v \leq e_\delta$ if and only if
$v \leq d_{xy}$ for every $(x, y)$ in the graph of $\delta$. -/
theorem le_foldingDiag_iff {v : V} {δ : NamedTuple ℕ} :
    v ≤ foldingDiag V δ ↔ ∀ x y, y ∈ δ.toPFun x → v ≤ diag x y := by
  classical
  constructor
  · intro h x y hxy
    exact le_trans h (foldingDiag_le hxy)
  · intro h
    rw [foldingDiag, Finset.le_inf_iff]
    intro x hx
    have hdom : (δ.toPFun x).Dom :=
      Part.dom_iff_mem.2 (NamedTuple.mem_dom_iff.1 ((NamedTuple.mem_domFinset δ x).1 hx))
    simp only [hdom, ↓reduceDIte]
    exact h x ((δ.toPFun x).get hdom) (Part.get_mem hdom)

/-- The diagonal of the empty transformation is the top element. -/
@[simp]
theorem foldingDiag_empty : foldingDiag V empty = ⊤ := by
  apply le_antisymm le_top
  rw [le_foldingDiag_iff]
  intro x y h
  exact (mem_toPFun_empty x y h).elim

/-- The $\delta$-diagonal is antitone in the extension order on partial transformations. -/
theorem foldingDiag_anti {δ₁ δ₂ : NamedTuple ℕ} (h : δ₁ ≤ δ₂) :
    foldingDiag V δ₂ ≤ foldingDiag V δ₁ := by
  rw [le_foldingDiag_iff]
  intro x y hxy
  exact foldingDiag_le (h x y hxy)

/-- Right multiplication by a folding $\delta$ with
$\mathrm{rng}(\delta) \subseteq \mathrm{dom}(v)$ lands below the $\delta$-diagonal:
$v \cdot \delta \leq e_\delta$. -/
theorem rmul_le_foldingDiag {v : V} {δ : NamedTuple ℕ}
    (hδ : δ.IsFolding) (hran : δ.ran ⊆ dom v) :
    rmul v δ ≤ foldingDiag V δ := by
  rw [le_foldingDiag_iff]
  intro x y hxy
  have hy_ran : y ∈ δ.ran := mem_ran_iff.2 ⟨x, hxy⟩
  have hyy : y ∈ δ.toPFun y := mem_toPFun_self_of_isFolding hδ hy_ran
  have hv_le : v ≤ diag y y := mem_dom_iff.1 (hran hy_ran)
  have hcomp : δ.comp (partialId {y, x}) = constPair y x := by
    apply ext_mem
    intro z w
    simp only [mem_toPFun_comp, mem_toPFun_partialId, Finset.mem_insert, Finset.mem_singleton,
      mem_toPFun_constPair]
    constructor
    · rintro ⟨a, ⟨rfl | rfl, rfl⟩, hwa⟩
      · exact ⟨Or.inl rfl, mem_unique hyy hwa⟩
      · exact ⟨Or.inr rfl, mem_unique hxy hwa⟩
    · rintro ⟨hz | hz, hw⟩
      · exact ⟨y, ⟨Or.inl hz, hz⟩, hw ▸ hyy⟩
      · exact ⟨x, ⟨Or.inr hz, hz⟩, hw ▸ hxy⟩
  calc
    rmul v δ ≤ rmul (rmul v δ) (partialId {y, x}) := le_rmul_partialId (rmul v δ) {y, x}
    _ = rmul v (δ.comp (partialId {y, x})) := rmul_comp v δ (partialId {y, x})
    _ = rmul v (constPair y x) := by rw [hcomp]
    _ ≤ rmul (diag y y) (constPair y x) := rmul_mono (constPair y x) hv_le
    _ = diag y x := (diag_eq_rmul y x).symm
    _ = diag x y := diag_symm y x

private theorem foldingDiag_restrict_erase_inf_diag {δ : NamedTuple ℕ} {y z : ℕ}
    (hyz : z ∈ δ.toPFun y) :
    foldingDiag V (δ.restrict ((δ.domFinset.erase y : Finset ℕ) : Set ℕ)) ⊓ diag y z =
      foldingDiag V δ := by
  apply le_antisymm
  · rw [le_foldingDiag_iff]
    intro x w hxw
    by_cases hxy : x = y
    · subst hxy
      obtain rfl := mem_unique hxw hyz
      exact inf_le_right
    · have hxX : x ∈ ((δ.domFinset.erase y : Finset ℕ) : Set ℕ) := by
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨hxy, (NamedTuple.mem_domFinset δ x).2 (NamedTuple.mem_dom_iff.2 ⟨w, hxw⟩)⟩
      have hxw' : w ∈ (δ.restrict ((δ.domFinset.erase y : Finset ℕ) : Set ℕ)).toPFun x :=
        (mem_toPFun_restrict _ _ _ _).2 ⟨hxX, hxw⟩
      exact inf_le_left.trans (foldingDiag_le hxw')
  · exact le_inf (foldingDiag_anti (restrict_le δ _)) (foldingDiag_le hyz)

/-- Decomposition of an element below a folding diagonal: if $\delta$ is a folding with
$\mathrm{def}(\delta) = \mathrm{dom}(v)$ and $v \leq e_\delta$, then
$v = (v \cdot \pi_{\mathrm{rng}(\delta)}) \wedge e_\delta$. -/
theorem eq_rmul_ran_inf_foldingDiag {v : V} {δ : NamedTuple ℕ}
    (hδ : δ.IsFolding) (hdom : δ.dom = dom v) (hle : v ≤ foldingDiag V δ) :
    v = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ := by
  suffices ∀ n (v : V) (δ : NamedTuple ℕ),
      (δ.domFinset \ δ.ranFinset).card = n →
      δ.IsFolding → δ.dom = dom v → v ≤ foldingDiag V δ →
      v = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ from
    this (δ.domFinset \ δ.ranFinset).card v δ rfl hδ hdom hle
  intro n
  induction n with
  | zero =>
    intro v δ hcard hδ hdom hle
    have hsub₁ : δ.domFinset ⊆ δ.ranFinset :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hcard)
    have hsub₂ : δ.ranFinset ⊆ δ.domFinset := by
      intro x hx
      rw [NamedTuple.mem_domFinset]
      exact ran_subset_dom_of_isFolding hδ ((mem_ranFinset δ x).1 hx)
    have heq : δ.ranFinset = δ.domFinset := Finset.Subset.antisymm hsub₂ hsub₁
    have hran_dom : (δ.ranFinset : Set ℕ) = dom v := by
      rw [heq, NamedTuple.coe_domFinset, hdom]
    calc
      v = v ⊓ foldingDiag V δ := (inf_eq_left.2 hle).symm
      _ = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ := by
        rw [rmul_partialId_dom hran_dom]
  | succ n ih =>
    intro v δ hcard hδ hdom hle
    have hδ_fin : δ.dom.Finite := δ.coe_domFinset ▸ δ.domFinset.finite_toSet
    have hv : v ≠ ⊥ := ne_bot_iff_dom_finite.2 (hdom ▸ hδ_fin)
    have hne : (δ.domFinset \ δ.ranFinset).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_sdiff, NamedTuple.mem_domFinset, mem_ranFinset] at hy
    obtain ⟨hy_dom, hy_nran⟩ := hy
    obtain ⟨z, hyz⟩ := NamedTuple.mem_dom_iff.1 hy_dom
    have hz_ran : z ∈ δ.ran := mem_ran_iff.2 ⟨y, hyz⟩
    have hzy_ne : z ≠ y := fun h ↦ hy_nran (h ▸ hz_ran)
    let X : Finset ℕ := δ.domFinset.erase y
    let δ' : NamedTuple ℕ := δ.restrict (X : Set ℕ)
    have hX_sub_dom : (X : Set ℕ) ⊆ δ.dom := by
      intro x hx
      rw [Finset.mem_coe] at hx
      exact (NamedTuple.mem_domFinset δ x).1 (Finset.erase_subset y δ.domFinset hx)
    have hran_sub_X : δ.ranFinset ⊆ X := by
      intro w hw
      have hw_ran : w ∈ δ.ran := (mem_ranFinset δ w).1 hw
      rw [Finset.mem_erase]
      exact ⟨fun h ↦ hy_nran (h ▸ hw_ran),
        (NamedTuple.mem_domFinset δ w).2 (ran_subset_dom_of_isFolding hδ hw_ran)⟩
    have hle_zy : v ≤ diag z y := by
      rw [diag_symm z y]
      exact hle.trans (foldingDiag_le hyz)
    have hstep : v = rmul v (partialId X) ⊓ diag y z := by
      have h := eq_rmul_erase_inf_diag hv hle_zy hzy_ne (by rw [NamedTuple.coe_domFinset, hdom])
      simpa [X, diag_symm z y] using h
    have hδ'_dom : δ'.dom = (X : Set ℕ) := by
      rw [dom_restrict]
      exact Set.inter_eq_right.2 hX_sub_dom
    have hδ'_domFinset : δ'.domFinset = X := by
      ext x
      rw [NamedTuple.mem_domFinset, hδ'_dom, Finset.mem_coe]
    have hδ'_ran : δ'.ran = δ.ran := by
      apply Set.Subset.antisymm (ran_subset_of_le (restrict_le δ _))
      intro w hw
      have hwX : w ∈ (X : Set ℕ) := hran_sub_X ((mem_ranFinset δ w).2 hw)
      exact mem_ran_iff.2 ⟨w, (mem_toPFun_restrict _ _ _ _).2
        ⟨hwX, mem_toPFun_self_of_isFolding hδ hw⟩⟩
    have hδ'_ranFinset : δ'.ranFinset = δ.ranFinset := by
      ext w
      rw [mem_ranFinset, mem_ranFinset, hδ'_ran]
    have hX_inter : X ∩ δ.ranFinset = δ.ranFinset := Finset.inter_eq_right.2 hran_sub_X
    have hδ'_fold : δ'.IsFolding := by
      rw [isFolding_iff_comp_partialId_ran, hδ'_ranFinset]
      calc
        δ'.comp (partialId δ.ranFinset)
            = (δ.comp (partialId X)).comp (partialId δ.ranFinset) := by
              rw [show δ' = δ.comp (partialId X) from restrict_coe δ X]
        _ = δ.comp ((partialId X).comp (partialId δ.ranFinset)) := comp_assoc _ _ _
        _ = δ.comp (partialId (X ∩ δ.ranFinset)) := by rw [partialId_comp_partialId]
        _ = δ.comp (partialId δ.ranFinset) := by rw [hX_inter]
        _ = partialId δ.ranFinset := (isFolding_iff_comp_partialId_ran δ).1 hδ
    have hcard' : (δ'.domFinset \ δ'.ranFinset).card = n := by
      rw [hδ'_domFinset, hδ'_ranFinset]
      have hsdiff : X \ δ.ranFinset = (δ.domFinset \ δ.ranFinset).erase y := by
        ext w
        simp [X, and_assoc]
      have hy_mem : y ∈ δ.domFinset \ δ.ranFinset :=
        Finset.mem_sdiff.2 ⟨(NamedTuple.mem_domFinset δ y).2 hy_dom, by simpa using hy_nran⟩
      rw [hsdiff, Finset.card_erase_of_mem hy_mem, hcard]
      omega
    have hdom' : δ'.dom = dom (rmul v (partialId X)) := by
      rw [dom_rmul _ hv, preimage_partialId, hδ'_dom, ← hdom]
      exact (Set.inter_eq_left.2 hX_sub_dom).symm
    have hle' : rmul v (partialId X) ≤ foldingDiag V δ' := by
      rw [le_foldingDiag_iff]
      intro x w hxw
      rw [mem_toPFun_restrict] at hxw
      obtain ⟨hxX, hxw_δ⟩ := hxw
      have hwX : w ∈ (X : Set ℕ) :=
        hran_sub_X ((mem_ranFinset δ w).2 (mem_ran_iff.2 ⟨x, hxw_δ⟩))
      have hdom_xw : dom (diag x w : V) ⊆ (X : Set ℕ) := by
        rw [dom_diag]
        intro a ha
        rcases ha with rfl | rfl
        · exact hxX
        · exact hwX
      calc
        rmul v (partialId X) ≤ rmul (diag x w) (partialId X) :=
          rmul_mono (partialId X) (hle.trans (foldingDiag_le hxw_δ))
        _ = diag x w := rmul_partialId_of_dom_subset hdom_xw
    have hrmul_ran :
        rmul (rmul v (partialId X)) (partialId δ'.ranFinset) =
          rmul v (partialId δ.ranFinset) := by
      rw [hδ'_ranFinset, rmul_comp, partialId_comp_partialId, hX_inter]
    have hih : rmul v (partialId X) = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ' := by
      rw [← hrmul_ran]
      exact ih (rmul v (partialId X)) δ' hcard' hδ'_fold hdom' hle'
    calc
      v = rmul v (partialId X) ⊓ diag y z := hstep
      _ = (rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ') ⊓ diag y z := by rw [hih]
      _ = rmul v (partialId δ.ranFinset) ⊓ (foldingDiag V δ' ⊓ diag y z) := inf_assoc _ _ _
      _ = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ := by
          rw [foldingDiag_restrict_erase_inf_diag hyz]

/-- Absorption law for foldings: if $\delta$ is a folding with $\mathrm{def}(\delta) =
\mathrm{dom}(v)$ and $v \leq e_\delta$, then $v = v \cdot \delta$. -/
theorem eq_rmul_of_le_foldingDiag {v : V} {δ : NamedTuple ℕ}
    (hδ : δ.IsFolding) (hdom : δ.dom = dom v) (hle : v ≤ foldingDiag V δ) :
    v = rmul v δ := by
  have hδ_fin : δ.dom.Finite := δ.coe_domFinset ▸ δ.domFinset.finite_toSet
  have hv : v ≠ ⊥ := ne_bot_iff_dom_finite.2 (hdom ▸ hδ_fin)
  have hran : δ.ran ⊆ dom v := hdom ▸ ran_subset_dom_of_isFolding hδ
  have hrmul_le : rmul v δ ≤ foldingDiag V δ := rmul_le_foldingDiag hδ hran
  have hdom_rmul : δ.dom = dom (rmul v δ) := by
    rw [dom_rmul δ hv]
    apply Set.Subset.antisymm
    · rw [← preimage_ran δ]
      exact preimage_mono hran
    · exact preimage_subset_dom δ (dom v)
  calc
    v = rmul v (partialId δ.ranFinset) ⊓ foldingDiag V δ :=
      eq_rmul_ran_inf_foldingDiag hδ hdom hle
    _ = rmul v (δ.comp (partialId δ.ranFinset)) ⊓ foldingDiag V δ := by
      rw [(isFolding_iff_comp_partialId_ran δ).1 hδ]
    _ = rmul (rmul v δ) (partialId δ.ranFinset) ⊓ foldingDiag V δ := by
      rw [rmul_comp]
    _ = rmul v δ := (eq_rmul_ran_inf_foldingDiag hδ hdom_rmul hrmul_le).symm

end

end OrbitalSemilattice

end Papers.arxiv_2206_07790
