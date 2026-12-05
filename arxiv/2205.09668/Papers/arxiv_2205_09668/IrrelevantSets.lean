module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Novi H. Bong, Joshua Carlson, Bryan Curtis,
Ruth Haas, and Leslie Hogben, "Isomorphisms and properties of TAR reconfiguration graphs for
zero forcing and other X-set parameters", arXiv:2205.09668 (v1),
https://arxiv.org/abs/2205.09668v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2205_09668.UniversalTar
public import Papers.arxiv_2205_09668.Families
public import Papers.arxiv_2205_09668.PosetIntervals

/-!
# Irrelevant Sets and TAR Graph Isomorphisms (`arXiv:2205.09668`, Section 2.1)

This module formalizes Section 2.1 (following the poset-interval lemmas in `PosetIntervals`) and
Corollary 1.9 of Bong, Carlson, Curtis, Haas, and Hogben, *Isomorphisms and properties of TAR
reconfiguration graphs for zero forcing and other $X$-set parameters* (`arXiv:2205.09668v1`):

1. **$X$-irrelevant vertices and symmetric-difference automorphisms $\nu_R$
   (Definitions 2.4 & 2.6, Examples 2.5 & 2.7, Theorem 2.8, Corollary 2.9)**:
   - Characterization of $\nu_R(S) = S \ominus R$ as an automorphism of $\mathscr{X}^{\mathrm{TAR}}$
     if and only if $R$ is $X$-irrelevant, and center irrelevance on $K_{1,r}$ ($r \ge 2$).
2. **Cardinality-preserving TAR isomorphisms and vertex bijections
   (Theorems 2.10 & 2.12, Corollaries 1.9, 2.11, 2.13)**:
   - Existence of cardinality-preserving TAR isomorphisms on isolate-free graphs, invariance of
     $|V(G)|$, $Z(G)$, and $\overline{Z}(G)$ (`ztar_iso_props`), and vertex-bijection inducement
     (`exists_equiv_isZeroForcingSet_iff_of_ztar_iso`).
3. **Minimal $X$-set mappings (Proposition 2.14, Theorem 2.15, Example 2.16)**:
   - Preservation of minimal $X$-sets under cardinality-preserving TAR isomorphisms, induced TAR
     embeddings/isomorphisms from minimal-set mappings, and the $K_{1,3}$-to-paw non-surjective
     example.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09668

open SimpleGraph

universe u

/-! ### 1. $X$-Irrelevant Sets and Symmetric-Difference Automorphisms $\nu_R$ -/

section IrrelevantAndNu

namespace XSetParam

variable (X : XSetParam.{u}) {V : Type u}

/-- **Definition 2.4** (`\label{d:irrelevant}`, `main.tex:390–393`): a vertex `v` is
**$X$-irrelevant** in `G` if `v ∉ S` for every minimal $X$-set `S` of `G`. -/
def IsXIrrelevantVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ S : Set V, X.IsMinimalXSet G S → v ∉ S

lemma isXIrrelevantVertex_def (G : SimpleGraph V) (v : V) :
    X.IsXIrrelevantVertex G v = (∀ S : Set V, X.IsMinimalXSet G S → v ∉ S) := by exact rfl

@[simp, grind =]
lemma isXIrrelevantVertex_iff (G : SimpleGraph V) (v : V) :
    X.IsXIrrelevantVertex G v ↔ ∀ S : Set V, X.IsMinimalXSet G S → v ∉ S := by exact Iff.rfl

/-- **Definition 2.4** (`\label{d:irrelevant}`, `main.tex:390–393`): a vertex subset `R` is an
**$X$-irrelevant set** of `G` if every vertex of `R` is $X$-irrelevant in `G`. -/
def IsXIrrelevantSet (G : SimpleGraph V) (R : Set V) : Prop :=
  ∀ v ∈ R, X.IsXIrrelevantVertex G v

lemma isXIrrelevantSet_def (G : SimpleGraph V) (R : Set V) :
    X.IsXIrrelevantSet G R = (∀ v ∈ R, X.IsXIrrelevantVertex G v) := by exact rfl

@[simp, grind =]
lemma isXIrrelevantSet_iff (G : SimpleGraph V) (R : Set V) :
    X.IsXIrrelevantSet G R ↔ ∀ v ∈ R, X.IsXIrrelevantVertex G v := by exact Iff.rfl

lemma isXIrrelevantSet_empty (G : SimpleGraph V) : X.IsXIrrelevantSet G ∅ := by simp

lemma IsXIrrelevantSet.anti {G : SimpleGraph V} {R R' : Set V}
    (hR : X.IsXIrrelevantSet G R) (hsub : R' ⊆ R) : X.IsXIrrelevantSet G R' :=
  fun v hv ↦ hR v (hsub hv)

lemma isXIrrelevantSet_iff_disjoint (G : SimpleGraph V) (R : Set V) :
    X.IsXIrrelevantSet G R ↔ ∀ S : Set V, X.IsMinimalXSet G S → Disjoint S R := by
  simp only [isXIrrelevantSet_iff, isXIrrelevantVertex_iff, Set.disjoint_left]
  exact ⟨fun h S hS v hvS hvR ↦ h v hvR S hS hvS, fun h v hvR S hS hvS ↦ h S hS hvS hvR⟩

end XSetParam

section IrrelevantSpecializations

variable {V : Type u}

/-- A vertex `v` is **$Z$-irrelevant** in `G` if no minimal zero forcing set of `G` contains `v`. -/
def IsZIrrelevantVertex (G : SimpleGraph V) (v : V) : Prop :=
  zeroForcingParam.IsXIrrelevantVertex G v

lemma isZIrrelevantVertex_def (G : SimpleGraph V) (v : V) :
    IsZIrrelevantVertex G v = zeroForcingParam.IsXIrrelevantVertex G v := by exact rfl

@[simp, grind =]
lemma isZIrrelevantVertex_iff (G : SimpleGraph V) (v : V) :
    IsZIrrelevantVertex G v ↔ ∀ S : Set V, G.IsMinimalZeroForcingSet S → v ∉ S := by
  rw [isZIrrelevantVertex_def, XSetParam.isXIrrelevantVertex_iff]
  simp only [zeroForcingParam_isMinimalXSet]

/-- A subset `R` is a **$Z$-irrelevant set** of `G` if every vertex in `R` is $Z$-irrelevant. -/
def IsZIrrelevantSet (G : SimpleGraph V) (R : Set V) : Prop :=
  zeroForcingParam.IsXIrrelevantSet G R

lemma isZIrrelevantSet_def (G : SimpleGraph V) (R : Set V) :
    IsZIrrelevantSet G R = zeroForcingParam.IsXIrrelevantSet G R := by exact rfl

@[simp, grind =]
lemma isZIrrelevantSet_iff (G : SimpleGraph V) (R : Set V) :
    IsZIrrelevantSet G R ↔ ∀ v ∈ R, IsZIrrelevantVertex G v := by exact Iff.rfl

/-- A subset `R` is a **$\gamma_P$-irrelevant set** of `G` (power domination). -/
def IsPdIrrelevantSet (G : SimpleGraph V) (R : Set V) : Prop :=
  powerDominationParam.IsXIrrelevantSet G R

lemma isPdIrrelevantSet_def (G : SimpleGraph V) (R : Set V) :
    IsPdIrrelevantSet G R = powerDominationParam.IsXIrrelevantSet G R := by exact rfl

@[simp, grind =]
lemma isPdIrrelevantSet_iff (G : SimpleGraph V) (R : Set V) :
    IsPdIrrelevantSet G R ↔
      ∀ v ∈ R, ∀ S : Set V, G.IsMinimalPowerDominatingSet S → v ∉ S := by
  rw [isPdIrrelevantSet_def, XSetParam.isXIrrelevantSet_iff]
  simp only [XSetParam.isXIrrelevantVertex_iff, powerDominationParam_isMinimalXSet]

/-- A subset `R` is a **$\gamma$-irrelevant set** of `G` (domination). -/
def IsDomIrrelevantSet (G : SimpleGraph V) (R : Set V) : Prop :=
  dominationParam.IsXIrrelevantSet G R

lemma isDomIrrelevantSet_def (G : SimpleGraph V) (R : Set V) :
    IsDomIrrelevantSet G R = dominationParam.IsXIrrelevantSet G R := by exact rfl

@[simp, grind =]
lemma isDomIrrelevantSet_iff (G : SimpleGraph V) (R : Set V) :
    IsDomIrrelevantSet G R ↔
      ∀ v ∈ R, ∀ S : Set V, dominationParam.IsMinimalXSet G S → v ∉ S := by exact Iff.rfl

/-- A subset `R` is a **$Z_+$-irrelevant set** of `G` (PSD zero forcing). -/
def IsPsdZIrrelevantSet (G : SimpleGraph V) (R : Set V) : Prop :=
  psdZeroForcingParam.IsXIrrelevantSet G R

lemma isPsdZIrrelevantSet_def (G : SimpleGraph V) (R : Set V) :
    IsPsdZIrrelevantSet G R = psdZeroForcingParam.IsXIrrelevantSet G R := by exact rfl

@[simp, grind =]
lemma isPsdZIrrelevantSet_iff (G : SimpleGraph V) (R : Set V) :
    IsPsdZIrrelevantSet G R ↔
      ∀ v ∈ R, ∀ S : Set V, G.IsMinimalPsdZeroForcingSet S → v ∉ S := by
  rw [isPsdZIrrelevantSet_def, XSetParam.isXIrrelevantSet_iff]
  simp only [XSetParam.isXIrrelevantVertex_iff, psdZeroForcingParam_isMinimalXSet]

end IrrelevantSpecializations

/-- **Example 2.5** (`\label{star-irrelevant-center}`, `main.tex:396–398`): for `2 ≤ r`, the center
`none` is the unique $Z$-irrelevant vertex of `starGraph (none : Option (Fin r))`. -/
theorem isZIrrelevantVertex_starGraph_iff {r : ℕ} (hr : 2 ≤ r) (v : Option (Fin r)) :
    IsZIrrelevantVertex (starGraph (none : Option (Fin r))) v ↔ v = none := by
  rw [isZIrrelevantVertex_iff]
  cases v with
  | none =>
    simp only [iff_true]
    intro S hS hnone
    have hzf : (starGraph (none : Option (Fin r))).IsZeroForcingSet (S \ {none}) := by
      rw [isZeroForcingSet_starGraph_none_iff hr]
      have hpre : Option.some ⁻¹' (S \ {none}) = Option.some ⁻¹' S := by ext i; simp
      rw [hpre]
      exact (isZeroForcingSet_starGraph_none_iff hr).mp hS.1
    exact hS.2 (S \ {none}) ⟨Set.sdiff_subset, fun h ↦ (h hnone).2 rfl⟩ hzf
  | some i =>
    simp only [reduceCtorEq, iff_false, not_forall, Classical.not_not]
    let j : Fin r := if i.1 = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := Fin.ne_of_val_ne (by by_cases h0 : i.1 = 0 <;> simp [j, h0])
    let S : Set (Option (Fin r)) := Option.some '' ({j}ᶜ : Set (Fin r))
    have hpreS : Option.some ⁻¹' S = ({j}ᶜ : Set (Fin r)) :=
      Set.preimage_image_eq _ (Option.some_injective _)
    have hcard_j : ({j}ᶜ : Set (Fin r)).ncard = r - 1 := by
      have hsum := Set.ncard_add_ncard_compl ({j} : Set (Fin r))
      rw [Set.ncard_singleton, Nat.card_fin] at hsum; omega
    have hSzf : (starGraph (none : Option (Fin r))).IsZeroForcingSet S :=
      (isZeroForcingSet_starGraph_none_iff hr).mpr (by rw [hpreS, hcard_j])
    refine ⟨S, ⟨hSzf, fun T hTS hTzf ↦ ?_⟩, ⟨i, hij, rfl⟩⟩
    have hpre_ss : Option.some ⁻¹' T ⊂ ({j}ᶜ : Set (Fin r)) := by
      refine ⟨hpreS ▸ Set.preimage_mono hTS.1, fun hsub ↦ hTS.2 fun x hxS ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := hxS
      exact hsub hk
    have hlt : (Option.some ⁻¹' T).ncard < r - 1 :=
      hcard_j ▸ Set.ncard_lt_ncard hpre_ss (Set.toFinite _)
    have hge := (isZeroForcingSet_starGraph_none_iff hr).mp hTzf
    omega

/-- **Definition 2.6** (`\label{d:nuR}`, `main.tex:400–404`): the symmetric-difference toggle map
$\nu_R(S) = S \ominus R$. -/
def nuSet {V : Type*} (R S : Set V) : Set V := symmDiff S R

lemma nuSet_def {V : Type*} (R S : Set V) : nuSet R S = symmDiff S R := by exact rfl

@[simp, grind =]
lemma mem_nuSet {V : Type*} (R S : Set V) (x : V) :
    x ∈ nuSet R S ↔ x ∈ symmDiff S R := by exact Iff.rfl

@[simp]
lemma nuSet_nuSet {V : Type*} (R S : Set V) : nuSet R (nuSet R S) = S :=
  symmDiff_symmDiff_cancel_right R S

@[simp]
lemma symmDiff_nuSet_nuSet {V : Type*} (R S₁ S₂ : Set V) :
    symmDiff (nuSet R S₁) (nuSet R S₂) = symmDiff S₁ S₂ := by
  ext x
  by_cases hxR : x ∈ R <;> by_cases hx₁ : x ∈ S₁ <;> by_cases hx₂ : x ∈ S₂ <;>
    simp [Set.mem_symmDiff, hxR, hx₁, hx₂]

@[simp]
lemma nuSet_univ {V : Type*} (R : Set V) : nuSet R Set.univ = Set.univ \ R := by
  ext x; by_cases hxR : x ∈ R <;> simp [Set.mem_symmDiff, hxR]

namespace XSetParam

variable (X : XSetParam.{u}) {V : Type u}

/-- If `R` is $X$-irrelevant on `[Finite V]`, `nuSet R` preserves $X$-sets. -/
theorem isXSet_nuSet_of_isXIrrelevantSet [Finite V] {G : SimpleGraph V} {R S : Set V}
    (hR : X.IsXIrrelevantSet G R) (hS : X.IsXSet G S) :
    X.IsXSet G (nuSet R S) := by
  obtain ⟨T, hTS, hTmin⟩ := X.exists_subset_isMinimalXSet hS
  refine X.mono ((X.isMinimalXSet_iff G T).mp hTmin).1 fun x hxT ↦ ?_
  have hxR : x ∉ R := fun hvR ↦ hR x hvR T hTmin hxT
  exact Set.mem_symmDiff.mpr (Or.inl ⟨hTS hxT, hxR⟩)

/-- Automorphism $\nu_R : \mathscr{X}^{\mathrm{TAR}}(G) \simeq_g \mathscr{X}^{\mathrm{TAR}}(G)$
associated to an $X$-irrelevant set `R` (`Theorem 2.8`). -/
def nuAut [Finite V] {G : SimpleGraph V} {R : Set V} (hR : X.IsXIrrelevantSet G R) :
    X.xtar G ≃g X.xtar G where
  toFun S := ⟨nuSet R S.1, X.isXSet_nuSet_of_isXIrrelevantSet hR S.2⟩
  invFun S := ⟨nuSet R S.1, X.isXSet_nuSet_of_isXIrrelevantSet hR S.2⟩
  left_inv S := Subtype.ext (nuSet_nuSet R S.1)
  right_inv S := Subtype.ext (nuSet_nuSet R S.1)
  map_rel_iff' {S₁ S₂} := by
    change (X.xtar G).Adj ⟨nuSet R S₁.1, _⟩ ⟨nuSet R S₂.1, _⟩ ↔ (X.xtar G).Adj S₁ S₂
    rw [X.xtar_adj, X.xtar_adj, symmDiff_nuSet_nuSet]

@[simp]
lemma nuAut_val [Finite V] {G : SimpleGraph V} {R : Set V} (hR : X.IsXIrrelevantSet G R)
    (S : {A : Set V // X.IsXSet G A}) :
    (X.nuAut hR S).1 = nuSet R S.1 := by exact rfl

@[simp]
lemma nuAut_symm [Finite V] {G : SimpleGraph V} {R : Set V} (hR : X.IsXIrrelevantSet G R) :
    (X.nuAut hR).symm = X.nuAut hR := by exact rfl

@[simp]
lemma nuAut_trans_self [Finite V] {G : SimpleGraph V} {R : Set V} (hR : X.IsXIrrelevantSet G R) :
    (X.nuAut hR).trans (X.nuAut hR) = Iso.refl :=
  RelIso.ext fun S ↦ Subtype.ext (nuSet_nuSet R S.1)

/-- **Theorem 2.8** (`\label{irrel_isom}`, `main.tex:412–419`, automorphism form): on `[Finite V]`,
`nuSet R` defines a graph automorphism of `X.xtar G` if and only if `R` is $X$-irrelevant. -/
theorem exists_xtar_aut_eq_nuSet_iff_isXIrrelevantSet [Finite V] (G : SimpleGraph V) (R : Set V) :
    (∃ φ : X.xtar G ≃g X.xtar G, ∀ S : {A : Set V // X.IsXSet G A}, (φ S).1 = nuSet R S.1) ↔
      X.IsXIrrelevantSet G R := by
  refine ⟨fun ⟨φ, hφ⟩ v hvR S hSmin hvS ↦ ?_, fun hR ↦ ⟨X.nuAut hR, fun _ ↦ rfl⟩⟩
  have hsub := X.subset_image_univ_of_isMinimalXSet φ hSmin
  rw [hφ ⟨Set.univ, X.isXSet_univ G⟩, nuSet_univ] at hsub
  exact (hsub hvS).2 hvR

/-- **Theorem 2.8** (`\label{irrel_isom}`, `main.tex:412–419`, set-preservation form): on
`[Finite V]`, `nuSet R` maps $X$-sets of `G` to $X$-sets of `G` if and only if `R` is
$X$-irrelevant. -/
theorem forall_isXSet_nuSet_iff_isXIrrelevantSet [Finite V] (G : SimpleGraph V) (R : Set V) :
    (∀ S : Set V, X.IsXSet G S → X.IsXSet G (nuSet R S)) ↔ X.IsXIrrelevantSet G R := by
  rw [← X.exists_xtar_aut_eq_nuSet_iff_isXIrrelevantSet G R]
  refine ⟨fun h ↦ ⟨{
    toFun := fun S ↦ ⟨nuSet R S.1, h S.1 S.2⟩
    invFun := fun S ↦ ⟨nuSet R S.1, h S.1 S.2⟩
    left_inv := fun S ↦ Subtype.ext (nuSet_nuSet R S.1)
    right_inv := fun S ↦ Subtype.ext (nuSet_nuSet R S.1)
    map_rel_iff' := fun {S₁ S₂} ↦ by
      change (X.xtar G).Adj ⟨nuSet R S₁.1, _⟩ ⟨nuSet R S₂.1, _⟩ ↔ (X.xtar G).Adj S₁ S₂
      rw [X.xtar_adj, X.xtar_adj, symmDiff_nuSet_nuSet] }, fun _ ↦ rfl⟩,
    fun ⟨φ, hφ⟩ S hS ↦ hφ ⟨S, hS⟩ ▸ (φ ⟨S, hS⟩).2⟩

end XSetParam

/-- **Example 2.7** (`\label{star-irrelevant-center2}`, `main.tex:408–410`): on
`starGraph (none : Option (Fin r))` (`2 ≤ r`), `R = {none}` is $Z$-irrelevant and `nuAut` toggles
membership of `none`, preserving all leaves `some i` and changing cardinality by `± 1`. -/
theorem isZIrrelevantSet_starGraph_singleton_none_and_nuAut {r : ℕ} (hr : 2 ≤ r) :
    ∃ hR : zeroForcingParam.IsXIrrelevantSet (starGraph (none : Option (Fin r))) {none},
      ∀ S : {A : Set (Option (Fin r)) // (starGraph none).IsZeroForcingSet A},
        let φ : ztar (starGraph (none : Option (Fin r))) ≃g
            ztar (starGraph (none : Option (Fin r))) := zeroForcingParam.nuAut hR
        (none ∈ (φ S).1 ↔ none ∉ S.1) ∧
          (∀ i : Fin r, some i ∈ (φ S).1 ↔ some i ∈ S.1) ∧
          (φ S).1.ncard ≠ S.1.ncard := by
  have hR : zeroForcingParam.IsXIrrelevantSet (starGraph (none : Option (Fin r))) {none} := by
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact (isZIrrelevantVertex_starGraph_iff hr none).mpr rfl
  refine ⟨hR, fun S ↦ ?_⟩
  let φ : ztar (starGraph (none : Option (Fin r))) ≃g
      ztar (starGraph (none : Option (Fin r))) := zeroForcingParam.nuAut hR
  have hval : (φ S).1 = symmDiff S.1 {none} := rfl
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · rw [hval]; simp [Set.mem_symmDiff]
  · rw [hval]; simp [Set.mem_symmDiff]
  · rw [hval]
    by_cases hnone : none ∈ S.1
    · have heq : symmDiff S.1 ({none} : Set (Option (Fin r))) = S.1 \ {none} := by
        ext x; cases x <;> simp [Set.mem_symmDiff, hnone]
      have h1 := Set.ncard_sdiff_singleton_add_one hnone (Set.toFinite S.1)
      rw [heq]; omega
    · have heq : symmDiff S.1 ({none} : Set (Option (Fin r))) = insert none S.1 := by
        ext x; cases x <;> simp [Set.mem_symmDiff, hnone]
      rw [heq, Set.ncard_insert_of_notMem hnone (Set.toFinite S.1)]
      omega

/-- **Corollary 2.9** (`\label{irrel_isom_cor}`, `main.tex:423–425`): on `[Finite V]`, `nuSet R`
defines a graph automorphism of `ztar G` if and only if `R` is $Z$-irrelevant. -/
theorem exists_ztar_aut_eq_nuSet_iff_isZIrrelevantSet {V : Type u} [Finite V]
    (G : SimpleGraph V) (R : Set V) :
    (∃ φ : ztar G ≃g ztar G, ∀ S : {A : Set V // G.IsZeroForcingSet A}, (φ S).1 = nuSet R S.1) ↔
      IsZIrrelevantSet G R :=
  zeroForcingParam.exists_xtar_aut_eq_nuSet_iff_isXIrrelevantSet G R

end IrrelevantAndNu

/-! ### 3. Cardinality-Preserving TAR Isomorphisms and Vertex Bijections (Theorems 2.10 & 2.12) -/

section CardinalityAndBijection

namespace XSetParam

variable (X : XSetParam.{u}) {V W : Type u}

/-- For any TAR isomorphism `φ₀ : X.xtar G ≃g X.xtar G'` on finite graphs, the complement
`Set.univ \ (φ₀ ⟨Set.univ, _⟩).1` is $X$-irrelevant in `G'`. -/
theorem isXIrrelevantSet_univ_sdiff_image_univ [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (φ₀ : X.xtar G ≃g X.xtar G') :
    X.IsXIrrelevantSet G' (Set.univ \ (φ₀ ⟨Set.univ, X.isXSet_univ G⟩).1) :=
  fun _ hw _ hY' hwY' ↦ hw.2 (X.subset_image_univ_of_isMinimalXSet φ₀ hY' hwY')

/-- Any TAR isomorphism between finite isolate-free graphs that maps `Set.univ` to `Set.univ`
preserves the cardinality of every $X$-set. -/
theorem ncard_eq_of_xtar_iso_of_map_univ [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : X.xtar G ≃g X.xtar G')
    (hUniv : (φ ⟨Set.univ, X.isXSet_univ G⟩).1 = Set.univ)
    (S : {A : Set V // X.IsXSet G A}) :
    (φ S).1.ncard = S.1.ncard := by
  have hn : Nat.card V = Nat.card W :=
    (X.natCard_and_upperXNumber_eq_of_xtar_iso hG hG' φ).1
  let uUniv : {A : Set V // X.IsXSet G A} := ⟨Set.univ, X.isXSet_univ G⟩
  have hd₁ : (X.xtar G).dist S uUniv = (Set.univ \ S.1).ncard :=
    X.dist_xtar_of_subset (Set.subset_univ S.1)
  have hd₂ : (X.xtar G').dist (φ S) (φ uUniv) = (Set.univ \ (φ S).1).ncard := by
    have hsub : (φ S).1 ⊆ (φ uUniv).1 := by rw [hUniv]; exact Set.subset_univ (φ S).1
    have h := X.dist_xtar_of_subset hsub
    rwa [hUniv] at h
  have hd_eq : (Set.univ \ (φ S).1).ncard = (Set.univ \ S.1).ncard := by
    rw [← hd₂, ← hd₁, φ.dist_eq]
  have hs₁ : S.1.ncard + S.1ᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl S.1
  have hs₂ : (φ S).1.ncard + (φ S).1ᶜ.ncard = Nat.card W := Set.ncard_add_ncard_compl (φ S).1
  rw [← Set.compl_eq_univ_sdiff, ← Set.compl_eq_univ_sdiff] at hd_eq
  omega

/-- **Theorem 2.10** (`\label{isomorph-isometry-u}`, `main.tex:429–442`): for finite isolate-free
graphs `G` and `G'` and `φ₀ : X.xtar G ≃g X.xtar G'`, `R' := Set.univ \ (φ₀ ⟨Set.univ, _⟩).1` is
$X$-irrelevant in `G'` and `φ := φ₀.trans (X.nuAut hR')` satisfies `(φ ⟨Set.univ, _⟩).1 = Set.univ`
and `∀ S, (φ S).1.ncard = S.1.ncard`. -/
theorem isXIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ₀ : X.xtar G ≃g X.xtar G') :
    ∃ hR' : X.IsXIrrelevantSet G' (Set.univ \ (φ₀ ⟨Set.univ, X.isXSet_univ G⟩).1),
      let φ := φ₀.trans (X.nuAut hR')
      (φ ⟨Set.univ, X.isXSet_univ G⟩).1 = Set.univ ∧
        ∀ S : {A : Set V // X.IsXSet G A}, (φ S).1.ncard = S.1.ncard := by
  have hR' := X.isXIrrelevantSet_univ_sdiff_image_univ φ₀
  refine ⟨hR', ?_⟩
  let φ := φ₀.trans (X.nuAut hR')
  have hUniv : (φ ⟨Set.univ, X.isXSet_univ G⟩).1 = Set.univ := by
    ext w
    change w ∈ nuSet _ (φ₀ ⟨Set.univ, X.isXSet_univ G⟩).1 ↔ True
    simp
  exact ⟨hUniv, X.ncard_eq_of_xtar_iso_of_map_univ hG hG' φ hUniv⟩

/-- Isomorphic `X.xtar` graphs on finite isolate-free graphs have equal $X$-numbers (`X(G) =
X(G')`). -/
theorem xNumber_eq_of_xtar_iso [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (e : X.xtar G ≃g X.xtar G') :
    X.xNumber G = X.xNumber G' := by
  obtain ⟨hR', _, hcard⟩ := X.isXIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp hG hG' e
  let φ := e.trans (X.nuAut hR')
  apply le_antisymm
  · rw [X.le_xNumber_iff]
    intro T hT
    have hc := hcard (φ.symm ⟨T, hT⟩)
    rw [φ.apply_symm_apply] at hc
    exact hc ▸ X.xNumber_le_of_isXSet (φ.symm ⟨T, hT⟩).2
  · rw [X.le_xNumber_iff]
    intro S hS
    exact (hcard ⟨S, hS⟩).symm ▸ X.xNumber_le_of_isXSet (φ ⟨S, hS⟩).2

/-- **Theorem 2.12** (`\label{isomorph-same-zfs}`, `main.tex:450–466`): for finite isolate-free
graphs `G` and `G'` and `φ : X.xtar G ≃g X.xtar G'`, `φ` preserves the cardinality of every $X$-set
if and only if `φ` is induced by a vertex bijection `ψ : V ≃ W`. -/
theorem forall_ncard_eq_iff_exists_equiv [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : X.xtar G ≃g X.xtar G') :
    (∀ S : {A : Set V // X.IsXSet G A}, (φ S).1.ncard = S.1.ncard) ↔
      ∃ ψ : V ≃ W, ∀ S : {A : Set V // X.IsXSet G A}, (φ S).1 = ψ '' S.1 := by
  refine ⟨fun hcard ↦ ?_, fun ⟨ψ, hψ⟩ S ↦ by
    rw [hψ S, Set.ncard_image_of_injective S.1 ψ.injective]⟩
  have hn : Nat.card V = Nat.card W :=
    (X.natCard_and_upperXNumber_eq_of_xtar_iso hG hG' φ).1
  rcases isEmpty_or_nonempty V with hEV | hNEV
  · have hW0 : Nat.card W = 0 := hn.symm.trans (@Nat.card_of_isEmpty V hEV)
    have hEW : IsEmpty W := by
      by_contra hNEW
      rw [not_isEmpty_iff] at hNEW
      have := @Nat.card_pos W hNEW _
      omega
    exact ⟨Equiv.equivOfIsEmpty V W, fun _ ↦ Set.ext fun w ↦ (hEW.false w).elim⟩
  · have hposV : 1 ≤ Nat.card V := Nat.card_pos
    have hposW : 1 ≤ Nat.card W := hn ▸ hposV
    let sv : V → {A : Set V // X.IsXSet G A} :=
      fun v ↦ ⟨{v}ᶜ, X.isXSet_compl_singleton_of_not_isIsolated (hG v)⟩
    let sw : W → {B : Set W // X.IsXSet G' B} :=
      fun w ↦ ⟨{w}ᶜ, X.isXSet_compl_singleton_of_not_isIsolated (hG' w)⟩
    have hex_w : ∀ v : V, ∃ w : W, (φ (sv v)).1 = {w}ᶜ := fun v ↦ by
      have hc_sv : (sv v).1.ncard = Nat.card V - 1 := by
        have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
        change ({v} : Set V).ncard + (sv v).1.ncard = Nat.card V at hsum
        rw [Set.ncard_singleton] at hsum; omega
      have hcompl1 : (φ (sv v)).1ᶜ.ncard = 1 := by
        have hsum := Set.ncard_add_ncard_compl (φ (sv v)).1
        have hc_img : (φ (sv v)).1.ncard = Nat.card W - 1 := by rw [hcard (sv v), hc_sv, hn]
        omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcompl1
      exact ⟨w, by rw [← compl_compl (φ (sv v)).1, hw]⟩
    have hex_v : ∀ w : W, ∃ v : V, (φ.symm (sw w)).1 = {v}ᶜ := fun w ↦ by
      have hc_sw : (sw w).1.ncard = Nat.card W - 1 := by
        have hsum := Set.ncard_add_ncard_compl ({w} : Set W)
        change ({w} : Set W).ncard + (sw w).1.ncard = Nat.card W at hsum
        rw [Set.ncard_singleton] at hsum; omega
      have hcompl1 : (φ.symm (sw w)).1ᶜ.ncard = 1 := by
        have hsum := Set.ncard_add_ncard_compl (φ.symm (sw w)).1
        have h1 := hcard (φ.symm (sw w))
        rw [φ.apply_symm_apply, hc_sw, ← hn] at h1
        omega
      obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hcompl1
      exact ⟨v, by rw [← compl_compl (φ.symm (sw w)).1, hv]⟩
    classical
    let toF : V → W := fun v ↦ Classical.choose (hex_w v)
    let invF : W → V := fun w ↦ Classical.choose (hex_v w)
    let ψ : V ≃ W :=
      { toFun := toF
        invFun := invF
        left_inv := fun v ↦ by
          have hw : φ (sv v) = sw (toF v) := Subtype.ext (Classical.choose_spec (hex_w v))
          have hv : (φ.symm (sw (toF v))).1 = {invF (toF v)}ᶜ :=
            Classical.choose_spec (hex_v (toF v))
          have heq : (sv v).1 = {invF (toF v)}ᶜ := by
            rw [← φ.symm_apply_apply (sv v), hw]
            exact hv
          exact Set.singleton_eq_singleton_iff.mp (compl_injective heq.symm)
        right_inv := fun w ↦ by
          have hv : φ.symm (sw w) = sv (invF w) := Subtype.ext (Classical.choose_spec (hex_v w))
          have hw : (φ (sv (invF w))).1 = {toF (invF w)}ᶜ :=
            Classical.choose_spec (hex_w (invF w))
          have heq : (sw w).1 = {toF (invF w)}ᶜ := by
            rw [← φ.apply_symm_apply (sw w), hv]
            exact hw
          exact Set.singleton_eq_singleton_iff.mp (compl_injective heq.symm) }
    have hind : ∀ (d : ℕ) (S : {A : Set V // X.IsXSet G A}),
        S.1ᶜ.ncard = d → (φ S).1 = ψ '' S.1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro S hd
        rcases d with _ | _ | m
        · have hS_univ : S.1 = Set.univ :=
            compl_injective (by simpa using (Set.ncard_eq_zero (Set.toFinite S.1ᶜ)).mp hd)
          have hc : (φ S).1.ncard = (Set.univ : Set W).ncard := by
            rw [hcard S, hS_univ, Set.ncard_univ, Set.ncard_univ, hn]
          have hφ_univ : (φ S).1 = Set.univ :=
            Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hc.ge (Set.toFinite _)
          rw [hφ_univ, hS_univ, Set.image_univ, ψ.surjective.range_eq]
        · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hd
          have hS_eq : S = sv v := Subtype.ext (by rw [← compl_compl S.1, hv])
          have hφ_eq : (φ (sv v)).1 = {ψ v}ᶜ := Classical.choose_spec (hex_w v)
          rw [hS_eq, hφ_eq]
          ext w
          obtain ⟨u, rfl⟩ := ψ.surjective w
          simp [sv, ψ.injective.eq_iff]
        · obtain ⟨a, haS, b, hbS, hab⟩ :=
            (Set.one_lt_ncard (Set.toFinite S.1ᶜ)).mp (by omega : 1 < S.1ᶜ.ncard)
          let Sa : {A : Set V // X.IsXSet G A} :=
            ⟨insert a S.1, X.mono S.2 (Set.subset_insert a S.1)⟩
          let Sb : {A : Set V // X.IsXSet G A} :=
            ⟨insert b S.1, X.mono S.2 (Set.subset_insert b S.1)⟩
          have hSa_c : Sa.1ᶜ.ncard = m + 1 := by
            have heq : Sa.1ᶜ = S.1ᶜ \ {a} := by ext z; simp [Sa, and_comm]
            have h1 := Set.ncard_sdiff_singleton_add_one haS (Set.toFinite S.1ᶜ)
            rw [heq]; omega
          have hSb_c : Sb.1ᶜ.ncard = m + 1 := by
            have heq : Sb.1ᶜ = S.1ᶜ \ {b} := by ext z; simp [Sb, and_comm]
            have h1 := Set.ncard_sdiff_singleton_add_one hbS (Set.toFinite S.1ᶜ)
            rw [heq]; omega
          have hφSa : (φ Sa).1 = ψ '' Sa.1 := ih (m + 1) (by omega) Sa hSa_c
          have hφSb : (φ Sb).1 = ψ '' Sb.1 := ih (m + 1) (by omega) Sb hSb_c
          have hadj_a : (X.xtar G').Adj (φ S) (φ Sa) :=
            φ.map_adj_iff.mpr (X.xtar_adj_iff_insert.mpr (Or.inl ⟨a, haS, rfl⟩))
          have hadj_b : (X.xtar G').Adj (φ S) (φ Sb) :=
            φ.map_adj_iff.mpr (X.xtar_adj_iff_insert.mpr (Or.inl ⟨b, hbS, rfl⟩))
          have hc_a : (φ Sa).1.ncard = (φ S).1.ncard + 1 := by
            rw [hcard Sa, hcard S, Set.ncard_insert_of_notMem haS (Set.toFinite S.1)]
          have hc_b : (φ Sb).1.ncard = (φ S).1.ncard + 1 := by
            rw [hcard Sb, hcard S, Set.ncard_insert_of_notMem hbS (Set.toFinite S.1)]
          obtain ⟨a', _, hSa_ins⟩ : ∃ a' ∉ (φ S).1, (φ Sa).1 = insert a' (φ S).1 := by
            rcases X.xtar_adj_iff_insert.mp hadj_a with ha' | ⟨z, hz, hS_ins⟩
            · exact ha'
            · have := Set.ncard_insert_of_notMem hz (Set.toFinite (φ Sa).1)
              rw [← hS_ins] at this; omega
          obtain ⟨b', _, hSb_ins⟩ : ∃ b' ∉ (φ S).1, (φ Sb).1 = insert b' (φ S).1 := by
            rcases X.xtar_adj_iff_insert.mp hadj_b with hb' | ⟨z, hz, hS_ins⟩
            · exact hb'
            · have := Set.ncard_insert_of_notMem hz (Set.toFinite (φ Sb).1)
              rw [← hS_ins] at this; omega
          have hSa_ne_Sb : Sa ≠ Sb := fun h ↦ by
            have hmem : a ∈ Sb.1 := congrArg Subtype.val h ▸ Set.mem_insert a S.1
            rcases hmem with rfl | haS'
            · exact hab rfl
            · exact haS haS'
          have ha'_ne_b' : a' ≠ b' := fun heq ↦
            hSa_ne_Sb (φ.injective (Subtype.ext (by rw [hSa_ins, hSb_ins, heq])))
          have hint₁ : (φ Sa).1 ∩ (φ Sb).1 = (φ S).1 := by
            rw [hSa_ins, hSb_ins]; ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff]
            refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hw ↦ ⟨Or.inr hw, Or.inr hw⟩⟩
            rcases h1 with rfl | hw
            · exact h2.resolve_left ha'_ne_b'
            · exact hw
          have hint₂ : (ψ '' Sa.1) ∩ (ψ '' Sb.1) = ψ '' S.1 := by
            rw [← Set.image_inter ψ.injective]; congr 1; ext u
            simp only [Sa, Sb, Set.mem_inter_iff, Set.mem_insert_iff]
            refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hu ↦ ⟨Or.inr hu, Or.inr hu⟩⟩
            rcases h1 with rfl | hu
            · exact h2.resolve_left hab
            · exact hu
          rw [← hint₁, hφSa, hφSb, hint₂]
    exact ⟨ψ, fun S ↦ hind S.1ᶜ.ncard S rfl⟩

/-- Combined consequence of Theorems 2.10 and 2.12: if `X.xtar G` and `X.xtar G'` are isomorphic on
finite isolate-free graphs, there is a bijection `ψ : V ≃ W` identifying their $X$-sets. -/
theorem exists_equiv_isXSet_iff_of_xtar_iso [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (h : Nonempty (X.xtar G ≃g X.xtar G')) :
    ∃ ψ : V ≃ W, ∀ S : Set V, X.IsXSet G S ↔ X.IsXSet G' (ψ '' S) := by
  obtain ⟨φ₀⟩ := h
  obtain ⟨hR', _, hcard⟩ := X.isXIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp hG hG' φ₀
  let φ := φ₀.trans (X.nuAut hR')
  obtain ⟨ψ, hψ⟩ := (X.forall_ncard_eq_iff_exists_equiv hG hG' φ).mp hcard
  refine ⟨ψ, fun S ↦ ⟨fun hS ↦ hψ ⟨S, hS⟩ ▸ (φ ⟨S, hS⟩).2, fun hS' ↦ ?_⟩⟩
  let T := φ.symm ⟨ψ '' S, hS'⟩
  have hT : ψ '' T.1 = ψ '' S := by rw [← hψ T, φ.apply_symm_apply]
  exact ((Set.image_injective.mpr ψ.injective) hT) ▸ T.2

end XSetParam

private noncomputable def finGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    Σ' (G₀ : SimpleGraph (Fin (Nat.card V))), G ≃g G₀ :=
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  ⟨G.comap eV.symm, { toEquiv := eV, map_rel_iff' := by simp [eV.symm_apply_apply] }⟩

private lemma not_isIsolated_of_iso {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : ∀ v : V, ¬ G.IsIsolated v) (w : W) : ¬ H.IsIsolated w :=
  fun hw ↦ hG (e.symm w) fun v hv ↦
    hw (e v) (by simpa [e.apply_symm_apply] using e.map_adj_iff.mpr hv)

private def ztarCongrAcrossUniv {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : ztar G ≃g ztar H where
  toFun S := ⟨e '' S.1, (e.isZeroForcingSet_image_iff S.1).mpr S.2⟩
  invFun T := ⟨e.symm '' T.1, (e.symm.isZeroForcingSet_image_iff T.1).mpr T.2⟩
  left_inv S := Subtype.ext (by ext x; simp)
  right_inv T := Subtype.ext (by ext y; simp)
  map_rel_iff' {S₁ S₂} := by
    change (ztar H).Adj ⟨e '' S₁.1, _⟩ ⟨e '' S₂.1, _⟩ ↔ (ztar G).Adj S₁ S₂
    rw [ztar_adj, ztar_adj]
    have hsd : symmDiff (e '' S₁.1) (e '' S₂.1) = e '' symmDiff S₁.1 S₂.1 := by
      ext y; obtain ⟨x, rfl⟩ := e.surjective y
      simp [Set.mem_symmDiff, e.injective.mem_set_image]
    rw [hsd, e.injective.injOn.encard_image]

/-- **Corollary 1.9** (`\label{c:z-iso-props}`, `main.tex:328–335`): if `ztar G ≃g ztar G'` on
finite isolate-free graphs, then `|V(G)| = |V(G')|`, `Z(G) = Z(G')`, and
`\overline{Z}(G) = \overline{Z}(G')`. -/
theorem ztar_iso_props {V : Type*} {W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (e : ztar G ≃g ztar G') :
    Nat.card V = Nat.card W ∧
      G.zeroForcingNumber = G'.zeroForcingNumber ∧
      G.upperZeroForcingNumber = G'.upperZeroForcingNumber := by
  obtain ⟨G₀, eG⟩ := finGraphIso G
  obtain ⟨G'₀, eG'⟩ := finGraphIso G'
  have hG₀ := not_isIsolated_of_iso eG hG
  have hG'₀ := not_isIsolated_of_iso eG' hG'
  let e₀ : zeroForcingParam.xtar G₀ ≃g zeroForcingParam.xtar G'₀ :=
    ((ztarCongrAcrossUniv eG).symm.trans e).trans (ztarCongrAcrossUniv eG')
  obtain ⟨hn₀, hbar₀⟩ := zeroForcingParam.natCard_and_upperXNumber_eq_of_xtar_iso hG₀ hG'₀ e₀
  have hZ₀ := zeroForcingParam.xNumber_eq_of_xtar_iso hG₀ hG'₀ e₀
  rw [Nat.card_fin, Nat.card_fin] at hn₀
  rw [zeroForcingParam_xNumber, zeroForcingParam_xNumber,
    ← eG.zeroForcingNumber_eq, ← eG'.zeroForcingNumber_eq] at hZ₀
  rw [zeroForcingParam_upperXNumber, zeroForcingParam_upperXNumber,
    ← eG.upperZeroForcingNumber_eq, ← eG'.upperZeroForcingNumber_eq] at hbar₀
  exact ⟨hn₀, hZ₀, hbar₀⟩

/-- **Corollary 2.11** (`\label{cor:isomorph-isometry-u}`, `main.tex:445–446`): zero-forcing
specialization of Theorem 2.10 on `ztar G ≃g ztar G'`. -/
theorem isZIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp {V W : Type u} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ₀ : ztar G ≃g ztar G') :
    ∃ hR' : zeroForcingParam.IsXIrrelevantSet G'
        (Set.univ \ (φ₀ ⟨Set.univ, G.isZeroForcingSet_univ⟩).1),
      let φ : ztar G ≃g ztar G' := φ₀.trans (zeroForcingParam.nuAut hR')
      (φ ⟨Set.univ, G.isZeroForcingSet_univ⟩).1 = Set.univ ∧
        ∀ S : {A : Set V // G.IsZeroForcingSet A}, (φ S).1.ncard = S.1.ncard :=
  zeroForcingParam.isXIrrelevantSet_sdiff_univ_and_ncard_nuAut_comp hG hG' φ₀

/-- **Corollary 2.13** (`\label{cor:isomorph-same-zfs}`, `main.tex:469–471`): zero-forcing
specialization of Theorem 2.12 on `ztar G ≃g ztar G'`. -/
theorem forall_ncard_eq_iff_exists_equiv_ztar {V W : Type u} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : ztar G ≃g ztar G') :
    (∀ S : {A : Set V // G.IsZeroForcingSet A}, (φ S).1.ncard = S.1.ncard) ↔
      ∃ ψ : V ≃ W, ∀ S : {A : Set V // G.IsZeroForcingSet A}, (φ S).1 = ψ '' S.1 :=
  zeroForcingParam.forall_ncard_eq_iff_exists_equiv hG hG' φ

/-- Combined zero-forcing isomorphism theorem: if `Nonempty (ztar G ≃g ztar G')` on finite
isolate-free graphs, then there exists a vertex bijection `ψ : V ≃ W` identifying the zero forcing
sets of `G` and `G'`. -/
theorem exists_equiv_isZeroForcingSet_iff_of_ztar_iso {V : Type*} {W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (h : Nonempty (ztar G ≃g ztar G')) :
    ∃ ψ : V ≃ W, ∀ S : Set V, G.IsZeroForcingSet S ↔ G'.IsZeroForcingSet (ψ '' S) := by
  obtain ⟨e⟩ := h
  obtain ⟨G₀, eG⟩ := finGraphIso G
  obtain ⟨G'₀, eG'⟩ := finGraphIso G'
  let e₀ : zeroForcingParam.xtar G₀ ≃g zeroForcingParam.xtar G'₀ :=
    ((ztarCongrAcrossUniv eG).symm.trans e).trans (ztarCongrAcrossUniv eG')
  obtain ⟨ψ₀, hψ₀⟩ := zeroForcingParam.exists_equiv_isXSet_iff_of_xtar_iso
    (not_isIsolated_of_iso eG hG) (not_isIsolated_of_iso eG' hG') ⟨e₀⟩
  refine ⟨(eG.toEquiv.trans ψ₀).trans eG'.symm.toEquiv, fun S ↦ ?_⟩
  have himg : ((eG.toEquiv.trans ψ₀).trans eG'.symm.toEquiv) '' S =
      eG'.symm '' (ψ₀ '' (eG '' S)) := by
    rw [Set.image_image, Set.image_image]; rfl
  rw [himg, eG'.symm.isZeroForcingSet_image_iff]
  exact (eG.isZeroForcingSet_image_iff S).symm.trans (hψ₀ (eG '' S))

end CardinalityAndBijection

/-! ### 4. Minimal $X$-Set Mappings (Proposition 2.14, Theorem 2.15, Example 2.16) -/

section MinimalSetMappings

namespace XSetParam

variable (X : XSetParam.{u}) {V W : Type u}

/-- **Proposition 2.14** (`\label{minimal-u}`, `main.tex:477–481`): a TAR isomorphism
`φ : X.xtar G ≃g X.xtar G'` between finite isolate-free graphs that preserves `(φ S).1.ncard =
S.1.ncard` maps minimal $X$-sets to minimal $X$-sets. -/
theorem isMinimalXSet_map_iff_of_ncard_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hG' : ∀ w : W, ¬ G'.IsIsolated w)
    (φ : X.xtar G ≃g X.xtar G')
    {S : {A : Set V // X.IsXSet G A}} (hcard : (φ S).1.ncard = S.1.ncard) :
    X.IsMinimalXSet G' (φ S).1 ↔ X.IsMinimalXSet G S.1 := by
  have hn : Nat.card V = Nat.card W :=
    (X.natCard_and_upperXNumber_eq_of_xtar_iso hG hG' φ).1
  have hdeg : ((X.xtar G).neighborSet S).ncard = ((X.xtar G').neighborSet (φ S)).ncard := by
    have himg : φ '' (X.xtar G).neighborSet S = (X.xtar G').neighborSet (φ S) := by
      ext y; obtain ⟨x, rfl⟩ := φ.surjective y
      simp only [φ.injective.mem_set_image, mem_neighborSet]
      exact φ.map_adj_iff.symm
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  refine ⟨fun hmin' ↦ ?_, fun hmin ↦ ?_⟩
  · by_contra hnot
    have hgt := X.ncard_neighborSet_xtar_gt_of_not_isMinimalXSet hnot
    have heq' := X.ncard_neighborSet_xtar_of_isMinimalXSet hmin'
    omega
  · by_contra hnot'
    have hgt' := X.ncard_neighborSet_xtar_gt_of_not_isMinimalXSet hnot'
    have heq := X.ncard_neighborSet_xtar_of_isMinimalXSet hmin
    omega

/-- **Theorem 2.15(1)** (`\label{isomorph-minimal-u}\eqref{c3}`, `main.tex:486`): if a bijection
`ψ : V ≃ W` maps $X$-sets of `G` to $X$-sets of `G'`, then `ψ` induces an induced-subgraph embedding
`X.xtar G ↪g X.xtar G'`. -/
def xtarMapEmbedding {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hψ : ∀ S : Set V, X.IsXSet G S → X.IsXSet G' (ψ '' S)) :
    X.xtar G ↪g X.xtar G' where
  toFun S := ⟨ψ '' S.1, hψ S.1 S.2⟩
  inj' S₁ S₂ h := Subtype.ext ((Set.image_injective.mpr ψ.injective) (Subtype.mk.inj h))
  map_rel_iff' {S₁ S₂} := by
    change (X.xtar G').Adj ⟨ψ '' S₁.1, hψ S₁.1 S₁.2⟩ ⟨ψ '' S₂.1, hψ S₂.1 S₂.2⟩ ↔
      (X.xtar G).Adj S₁ S₂
    rw [X.xtar_adj, X.xtar_adj]
    have hsd : symmDiff (ψ '' S₁.1) (ψ '' S₂.1) = ψ '' symmDiff S₁.1 S₂.1 := by
      ext w; obtain ⟨v, rfl⟩ := ψ.surjective w
      simp [Set.mem_symmDiff]
    rw [hsd, ψ.injective.injOn.encard_image]

@[simp]
lemma xtarMapEmbedding_val {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hψ : ∀ S : Set V, X.IsXSet G S → X.IsXSet G' (ψ '' S))
    (S : {A : Set V // X.IsXSet G A}) :
    (X.xtarMapEmbedding ψ hψ S).1 = ψ '' S.1 := by exact rfl

/-- **Theorem 2.15(1)** (`\label{isomorph-minimal-u}\eqref{c3}`, image isomorphism): isomorphism
from `X.xtar G` onto `(X.xtar G').induce {T' | ∃ S, T'.1 = ψ '' S.1}`. -/
def xtarMapInduceIso {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hψ : ∀ S : Set V, X.IsXSet G S → X.IsXSet G' (ψ '' S)) :
    X.xtar G ≃g (X.xtar G').induce {T' : {B : Set W // X.IsXSet G' B} |
      ∃ S : {A : Set V // X.IsXSet G A}, T'.1 = ψ '' S.1} where
  toFun S := ⟨X.xtarMapEmbedding ψ hψ S, ⟨S, rfl⟩⟩
  invFun T' := ⟨ψ.symm '' T'.1.1, by
    obtain ⟨S, hS⟩ := T'.2
    have heq : ψ.symm '' T'.1.1 = S.1 := by rw [hS]; ext v; simp
    exact heq ▸ S.2⟩
  left_inv S := Subtype.ext (by
    change ψ.symm '' (X.xtarMapEmbedding ψ hψ S).1 = S.1
    rw [X.xtarMapEmbedding_val]; ext v; simp)
  right_inv T' := Subtype.ext (Subtype.ext (by
    change (X.xtarMapEmbedding ψ hψ _).1 = T'.1.1
    rw [X.xtarMapEmbedding_val]; ext w; simp))
  map_rel_iff' := (X.xtarMapEmbedding ψ hψ).map_rel_iff

/-- **Theorem 2.15(1)** (`\label{isomorph-minimal-u}\eqref{c3}`, surjective case): if `ψ : V ≃ W`
identifies the $X$-sets of `G` and `G'`, it induces an isomorphism `X.xtar G ≃g X.xtar G'`. -/
def xtarMapIso {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hψ : ∀ S : Set V, X.IsXSet G S ↔ X.IsXSet G' (ψ '' S)) :
    X.xtar G ≃g X.xtar G' where
  toFun S := ⟨ψ '' S.1, (hψ S.1).mp S.2⟩
  invFun T' := ⟨ψ.symm '' T'.1, by
    rw [hψ]
    have heq : ψ '' (ψ.symm '' T'.1) = T'.1 := by ext w; simp
    rw [heq]; exact T'.2⟩
  left_inv S := Subtype.ext (by ext v; simp)
  right_inv T' := Subtype.ext (by ext w; simp)
  map_rel_iff' := (X.xtarMapEmbedding ψ fun S hS ↦ (hψ S).mp hS).map_rel_iff

@[simp]
lemma xtarMapIso_val {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hψ : ∀ S : Set V, X.IsXSet G S ↔ X.IsXSet G' (ψ '' S))
    (S : {A : Set V // X.IsXSet G A}) :
    (X.xtarMapIso ψ hψ S).1 = ψ '' S.1 := by exact rfl

/-- **Theorem 2.15(2)** (`\label{isomorph-minimal-u}\eqref{c2}`, `main.tex:487`): on `[Finite V]`,
if `ψ : V ≃ W` maps minimal $X$-sets of `G` to minimal $X$-sets of `G'`, then `ψ` maps all $X$-sets
of `G` to $X$-sets of `G'`. -/
theorem isXSet_image_of_maps_minimal [Finite V] {G : SimpleGraph V} {G' : SimpleGraph W}
    (ψ : V ≃ W) (hmin : ∀ M : Set V, X.IsMinimalXSet G M → X.IsMinimalXSet G' (ψ '' M))
    {S : Set V} (hS : X.IsXSet G S) :
    X.IsXSet G' (ψ '' S) := by
  obtain ⟨M, hMS, hMmin⟩ := X.exists_subset_isMinimalXSet hS
  exact X.mono (((X.isMinimalXSet_iff G' (ψ '' M)).mp (hmin M hMmin)).1) (Set.image_mono hMS)

/-- **Theorem 2.15(2)** (`\label{isomorph-minimal-u}\eqref{c2}`, surjective case, `main.tex:488`):
if `ψ : V ≃ W` maps minimal $X$-sets of `G` surjectively onto minimal $X$-sets of `G'`, then `ψ`
identifies the $X$-sets of `G` and `G'`. -/
theorem isXSet_image_iff_of_maps_minimal_surj [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hmin : ∀ M : Set V, X.IsMinimalXSet G M → X.IsMinimalXSet G' (ψ '' M))
    (hsurj : ∀ M' : Set W, X.IsMinimalXSet G' M' →
      ∃ M : Set V, X.IsMinimalXSet G M ∧ M' = ψ '' M)
    (S : Set V) :
    X.IsXSet G S ↔ X.IsXSet G' (ψ '' S) := by
  refine ⟨X.isXSet_image_of_maps_minimal ψ hmin, fun hS' ↦ ?_⟩
  obtain ⟨M', hM'sub, hM'min⟩ := X.exists_subset_isMinimalXSet hS'
  obtain ⟨M, hMmin, rfl⟩ := hsurj M' hM'min
  exact X.mono ((X.isMinimalXSet_iff G M).mp hMmin).1
    ((Set.image_subset_image_iff ψ.injective).mp hM'sub)

/-- **Theorem 2.15(3)** (`\label{isomorph-minimal-u}\eqref{c4}`, `main.tex:489`, image isomorphism):
a bijection `ψ : V ≃ W` mapping minimal $X$-sets of `G` to minimal $X$-sets of `G'` induces an
isomorphism from `X.xtar G` onto `ψ(X.xtar G)`. -/
def xtarMapMinimalInduceIso [Finite V] {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hmin : ∀ M : Set V, X.IsMinimalXSet G M → X.IsMinimalXSet G' (ψ '' M)) :
    X.xtar G ≃g (X.xtar G').induce {T' : {B : Set W // X.IsXSet G' B} |
      ∃ S : {A : Set V // X.IsXSet G A}, T'.1 = ψ '' S.1} :=
  X.xtarMapInduceIso ψ fun _ hS ↦ X.isXSet_image_of_maps_minimal ψ hmin hS

/-- **Theorem 2.15(3)** (`\label{isomorph-minimal-u}\eqref{c4}`, `main.tex:489`, surjective case):
a bijection `ψ : V ≃ W` mapping minimal $X$-sets of `G` surjectively onto minimal $X$-sets of `G'`
induces an isomorphism `X.xtar G ≃g X.xtar G'`. -/
def xtarMapMinimalIso [Finite V] [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W} (ψ : V ≃ W)
    (hmin : ∀ M : Set V, X.IsMinimalXSet G M → X.IsMinimalXSet G' (ψ '' M))
    (hsurj : ∀ M' : Set W, X.IsMinimalXSet G' M' →
      ∃ M : Set V, X.IsMinimalXSet G M ∧ M' = ψ '' M) :
    X.xtar G ≃g X.xtar G' :=
  X.xtarMapIso ψ (X.isXSet_image_iff_of_maps_minimal_surj ψ hmin hsurj)

@[simp]
lemma xtarMapMinimalIso_val [Finite V] [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (ψ : V ≃ W) (hmin : ∀ M : Set V, X.IsMinimalXSet G M → X.IsMinimalXSet G' (ψ '' M))
    (hsurj : ∀ M' : Set W, X.IsMinimalXSet G' M' →
      ∃ M : Set V, X.IsMinimalXSet G M ∧ M' = ψ '' M)
    (S : {A : Set V // X.IsXSet G A}) :
    (X.xtarMapMinimalIso ψ hmin hsurj S).1 = ψ '' S.1 := by exact rfl

end XSetParam

/-- Minimal zero forcing sets of $K_{1,3}$ (`starGraph (none : Option (Fin 3))`):
`{some 0, some 1}`, `{some 0, some 2}`, and `{some 1, some 2}`. -/
theorem isMinimalZeroForcingSet_starGraph_three_iff {S : Set (Option (Fin 3))} :
    (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet S ↔
      S = {some 0, some 1} ∨ S = {some 0, some 2} ∨ S = {some 1, some 2} := by
  have hpair_min : ∀ a b : Fin 3, a ≠ b →
      (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet {some a, some b} := by
    intro a b hab
    have hpre : Option.some ⁻¹' ({some a, some b} : Set (Option (Fin 3))) = {a, b} := by
      ext k; simp
    have hzf : (starGraph (none : Option (Fin 3))).IsZeroForcingSet {some a, some b} := by
      rw [isZeroForcingSet_starGraph_none_iff (by decide), hpre, Set.ncard_pair hab]
    refine ⟨hzf, fun T hTS hTzf ↦ ?_⟩
    have hlt : T.ncard < 2 :=
      Set.ncard_pair (Option.some_injective _ |>.ne hab) ▸ Set.ncard_lt_ncard hTS (Set.toFinite _)
    have hpreT : (Option.some ⁻¹' T).ncard ≤ T.ncard := by
      rw [← Set.ncard_image_of_injective _ (Option.some_injective _)]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite T)
    have hge := (isZeroForcingSet_starGraph_none_iff (by decide)).mp hTzf
    omega
  refine ⟨fun hS ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl | rfl <;> exact hpair_min _ _ (by decide)⟩
  have hge := (isZeroForcingSet_starGraph_none_iff (by decide)).mp hS.1
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (Set.one_lt_ncard (Set.toFinite (Option.some ⁻¹' S))).mp (by omega)
  have hsub : ({some a, some b} : Set (Option (Fin 3))) ⊆ S := Set.pair_subset ha hb
  have heq : S = {some a, some b} := by_contra fun hne ↦
    hS.2 {some a, some b} ⟨hsub, fun h ↦ hne (Set.Subset.antisymm h hsub)⟩ (hpair_min a b hab).1
  subst heq
  fin_cases a <;> fin_cases b <;>
    first | exact (hab rfl).elim | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl) | exact Or.inl (Set.pair_comm _ _) |
      exact Or.inr (Or.inl (Set.pair_comm _ _)) | exact Or.inr (Or.inr (Set.pair_comm _ _))

/-- Minimal zero forcing sets of `pawGraph` (`Option (Fin 3)`): `{none, some 1}`, `{none, some 2}`,
`{some 0, some 1}`, `{some 0, some 2}`, and `{some 1, some 2}`. -/
theorem isMinimalZeroForcingSet_pawGraph_iff {S : Set (Option (Fin 3))} :
    pawGraph.IsMinimalZeroForcingSet S ↔
      S = {none, some 1} ∨ S = {none, some 2} ∨
        S = {some 0, some 1} ∨ S = {some 0, some 2} ∨ S = {some 1, some 2} := by
  let P : Set (Set (Option (Fin 3))) :=
    {{none, some 1}, {none, some 2}, {some 0, some 1}, {some 0, some 2}, {some 1, some 2}}
  have hpaw_iff : ∀ A : Set (Option (Fin 3)), pawGraph.IsZeroForcingSet A ↔ ∃ M ∈ P, M ⊆ A := by
    intro A
    rw [isZeroForcingSet_pawGraph_iff]
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  have hP_card : ∀ M ∈ P, M.ncard = 2 := by
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
      exact Set.ncard_pair (by decide)
  change pawGraph.IsMinimalZeroForcingSet S ↔ S ∈ P
  refine ⟨fun hS ↦ ?_, fun hSP ↦ ⟨(hpaw_iff S).mpr ⟨S, hSP, le_rfl⟩, fun T hTS hTzf ↦ ?_⟩⟩
  · obtain ⟨M, hMP, hMS⟩ := (hpaw_iff S).mp hS.1
    have heq : S = M := by_contra fun hne ↦
      hS.2 M ⟨hMS, fun h ↦ hne (Set.Subset.antisymm h hMS)⟩ ((hpaw_iff M).mpr ⟨M, hMP, le_rfl⟩)
    exact heq ▸ hMP
  · obtain ⟨M, hMP, hMT⟩ := (hpaw_iff T).mp hTzf
    have hlt : T.ncard < 2 := hP_card S hSP ▸ Set.ncard_lt_ncard hTS (Set.toFinite _)
    have hge : 2 ≤ T.ncard := hP_card M hMP ▸ Set.ncard_le_ncard hMT (Set.toFinite _)
    omega

/-- **Example 2.16** (`main.tex:503–504`): `Equiv.refl (Option (Fin 3))` maps every minimal zero
forcing set of $K_{1,3}$ (`starGraph (none : Option (Fin 3))`) to a minimal zero forcing set of
`pawGraph`, while `{none, some 1}` and `{none, some 2}` are minimal zero forcing sets of `pawGraph`
that are not minimal zero forcing sets of `starGraph (none : Option (Fin 3))`. -/
theorem example_starGraph_pawGraph_maps_minimal :
    (∀ S : Set (Option (Fin 3)),
      (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet S →
        pawGraph.IsMinimalZeroForcingSet (Equiv.refl (Option (Fin 3)) '' S)) ∧
      pawGraph.IsMinimalZeroForcingSet {none, some 1} ∧
      ¬ (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet {none, some 1} ∧
      pawGraph.IsMinimalZeroForcingSet {none, some 2} ∧
      ¬ (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet {none, some 2} := by
  have hnot : ∀ i : Fin 3, ¬ (starGraph (none : Option (Fin 3))).IsMinimalZeroForcingSet
      {none, some i} := by
    intro i hmin
    have hmem : (none : Option (Fin 3)) ∈ ({none, some i} : Set (Option (Fin 3))) := by simp
    rcases isMinimalZeroForcingSet_starGraph_three_iff.mp hmin with h | h | h <;>
      · rw [h] at hmem; simp at hmem
  refine ⟨fun S hS ↦ ?_,
    isMinimalZeroForcingSet_pawGraph_iff.mpr (Or.inl rfl), hnot 1,
    isMinimalZeroForcingSet_pawGraph_iff.mpr (Or.inr (Or.inl rfl)), hnot 2⟩
  have himg : Equiv.refl (Option (Fin 3)) '' S = S := by simp
  rw [himg, isMinimalZeroForcingSet_pawGraph_iff]
  rcases isMinimalZeroForcingSet_starGraph_three_iff.mp hS with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end MinimalSetMappings

end Papers.arxiv_2205_09668
