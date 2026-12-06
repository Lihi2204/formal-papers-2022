module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13946.TechnicalLemma
public import PaperLib.GroupTheory.RightAngledArtin.Centralizer
public import PaperLib.GroupTheory.RightAngledArtin.Functoriality

/-!
# Weak Modules, Centralizers, and Direct-Product Decompositions of RAAGs

Formalizes the first half of Section 6 of Ciobanu--Garreta (`arxiv:2204.13946`):
1. The closed-star preorder `starLE`, weak pairs `IsWeakPair`, and weak modules `IsWeakModule`,
   establishing their basic properties (`\label{lem:weakmod}`: `S ⊆ closedStar Γ v = ⋂ u ∈ S,
   closedStar Γ u`, `Γ.IsClique S`, and pairwise disjointness).
2. Bridges to Servatius's centralizer theorems (`\label{p: centralizers_RAAGs}`,
   `\label{t: centralizers_RAAGS}`) and the root-generator necessity counterexample.
3. Positive-existential definability of `R_S` in `(A(Γ), ab)` for any weak module `S`
   (`\label{l: R_s2_PE_interp_in_RAAGS}`).
4. The two-modules / direct-product decomposition lemma (`\label{lem:two_modules}`), together
   with a compiling disproof on `Fin 1` showing why `¬ IsMulCommutative Γ.RightAngledArtinGroup`
   (or `2 ≤ Fintype.card V`) is needed in Part 2.

## Main declarations

- `CiobanuGarreta.RAAGs.closedStar`, `CiobanuGarreta.RAAGs.starLE`,
  `CiobanuGarreta.RAAGs.IsStarMinimal`, `CiobanuGarreta.RAAGs.IsWeakPair`,
  `CiobanuGarreta.RAAGs.IsWeakModule`,
  `CiobanuGarreta.RAAGs.IsWeakModule.subset_closedStar`,
  `CiobanuGarreta.RAAGs.IsWeakModule.closedStar_eq_iInter`,
  `CiobanuGarreta.RAAGs.IsWeakModule.isClique`,
  `CiobanuGarreta.RAAGs.IsWeakModule.disjoint_of_ne`.
- `CiobanuGarreta.RAAGs.expSumHom`, `CiobanuGarreta.RAAGs.isAbelianPrimitive_raagGen`,
  `CiobanuGarreta.RAAGs.centralizer_raagGen_eq_closedStar`,
  `CiobanuGarreta.RAAGs.centralizerRaagGenEquivProd`,
  `CiobanuGarreta.RAAGs.centralizer_raag_eq_closure_sup_parabolicSubgroup`,
  `CiobanuGarreta.RAAGs.exists_centralizer_raag_equiv_prod`.
- `CiobanuGarreta.RAAGs.isPEDefinableIn_relSet_weakModule`.
- `CiobanuGarreta.RAAGs.rightAngledArtinGroup_equiv_prod_minimal_of_adj`,
  `CiobanuGarreta.RAAGs.two_modules_unguarded_counterexample_fin_one`,
  `CiobanuGarreta.RAAGs.exists_two_disjoint_nonadj_weakModules_of_not_prod`,
  `CiobanuGarreta.RAAGs.weakModules_or_join_split`.

## Source correspondence

- `main__1_.tex`:
  - `\label{lem:weakmod}`: `IsWeakPair`, `IsWeakModule`, `IsWeakModule.subset_closedStar`,
    `IsWeakModule.closedStar_eq_iInter`, `IsWeakModule.isClique`, `IsWeakModule.disjoint_of_ne`.
  - `\label{p: centralizers_RAAGs}`: `centralizer_raagGen_eq_closedStar`,
    `centralizerRaagGenEquivProd`.
  - `\label{t: centralizers_RAAGS}`: `centralizer_raag_eq_closure_sup_parabolicSubgroup`,
    `exists_centralizer_raag_equiv_prod`, `centralizer_zpow_needs_roots_witness`.
  - `\label{l: R_s2_PE_interp_in_RAAGS}`: `isPEDefinableIn_relSet_weakModule`.
  - `\label{lem:two_modules}`: `rightAngledArtinGroup_equiv_prod_minimal_of_adj`,
    `exists_two_disjoint_nonadj_weakModules_of_not_prod`, `weakModules_or_join_split`.

## Formalization notes

1. In `\label{t: centralizers_RAAGS}`, Servatius's centralizer theorem requires root block
   elements `b_i` rather than `b_i ^ t_i` (`centralizer_zpow_needs_roots_witness`).
2. In `\label{lem:two_modules}` Part 2, the unguarded implication "if `A(Γ)` is not a nontrivial
   direct product then `Γ` has at least two distinct weak modules" fails on `|V| ≤ 1` (`Fin 1`,
   where `A(Γ) ≃* Multiplicative ℤ` is indecomposable yet `Γ` has only one weak module; see
   `two_modules_unguarded_counterexample_fin_one`). Adding `¬ IsMulCommutative A(Γ)` repairs Part 2
   (`exists_two_disjoint_nonadj_weakModules_of_not_prod`).
-/

@[expose] public section

namespace Papers.arxiv_2204_13946.RAAGs

open SimpleGraph SimpleGraph.RightAngledArtinGroup
open Papers.arxiv_2204_13946 Papers.arxiv_2204_13946.Technical

/-! ### 1. Closed Stars, Star Preorder, and Weak Modules (`\label{lem:weakmod}`) -/

section WeakModules

variable {V : Type*} (Γ : SimpleGraph V)

/-- Closed star `star(v) = {v} ∪ link(v)` of a vertex `v` in `Γ`. -/
def closedStar (v : V) : Set V := insert v (Γ.neighborSet v)

/-- Definitional unfolding of `closedStar`. -/
theorem closedStar_def (v : V) : closedStar Γ v = insert v (Γ.neighborSet v) := rfl

@[simp, grind =] theorem mem_closedStar_iff (v u : V) :
    u ∈ closedStar Γ v ↔ u = v ∨ Γ.Adj v u := Iff.rfl

theorem mem_closedStar_self (v : V) : v ∈ closedStar Γ v := Set.mem_insert v _

/-- Closed-star preorder `u ≤_Γ v ↔ star(u) ⊆ star(v)`. -/
def starLE (u v : V) : Prop := closedStar Γ u ⊆ closedStar Γ v

/-- Definitional unfolding of `starLE`. -/
theorem starLE_def (u v : V) : starLE Γ u v = (closedStar Γ u ⊆ closedStar Γ v) := rfl

theorem starLE_refl (v : V) : starLE Γ v v := Set.Subset.rfl

theorem starLE_trans {u v w : V} (huv : starLE Γ u v) (hvw : starLE Γ v w) : starLE Γ u w :=
  huv.trans hvw

/-- A vertex `v` is minimal with respect to `starLE` if `star(u) ⊆ star(v)` implies
`star(u) = star(v)`. -/
def IsStarMinimal (v : V) : Prop := ∀ u : V, starLE Γ u v → closedStar Γ u = closedStar Γ v

/-- Definitional unfolding of `IsStarMinimal`. -/
theorem isStarMinimal_def (v : V) :
    IsStarMinimal Γ v = (∀ u : V, starLE Γ u v → closedStar Γ u = closedStar Γ v) := rfl

/-- In a finite graph, every vertex lies above at least one `starLE`-minimal vertex. -/
theorem exists_isStarMinimal_starLE [Finite V] (u : V) :
    ∃ v : V, IsStarMinimal Γ v ∧ starLE Γ v u := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun w ↦ starLE Γ w u
  have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, starLE_refl Γ u⟩⟩
  let f : V → ℕ := fun w ↦ (Finset.univ.filter fun z ↦ z ∈ closedStar Γ w).card
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image f hS
  have hvu : starLE Γ v u := (Finset.mem_filter.mp hvS).2
  refine ⟨v, fun w hwv ↦ ?_, hvu⟩
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, starLE_trans Γ hwv hvu⟩
  have hsub : Finset.univ.filter (fun z ↦ z ∈ closedStar Γ w) ⊆
      Finset.univ.filter (fun z ↦ z ∈ closedStar Γ v) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hwv hz
  have hcard : f v ≤ f w := hvmin w hwS
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  ext z
  have hz := Finset.ext_iff.mp heq z
  simpa using hz

/-- Two vertices `u, v` form a *weak pair* if both are minimal and `star(u) = star(v)`. -/
def IsWeakPair (u v : V) : Prop :=
  IsStarMinimal Γ u ∧ IsStarMinimal Γ v ∧ closedStar Γ u = closedStar Γ v

/-- Definitional unfolding of `IsWeakPair`. -/
theorem isWeakPair_def (u v : V) :
    IsWeakPair Γ u v = (IsStarMinimal Γ u ∧ IsStarMinimal Γ v ∧ closedStar Γ u = closedStar Γ v) :=
  rfl

/-- A set `S : Set V` is a *weak module* if it is a nonempty inclusion-maximal set of pairwise
weak-pair minimal vertices. -/
def IsWeakModule (S : Set V) : Prop :=
  S.Nonempty ∧
  (∀ u ∈ S, IsStarMinimal Γ u) ∧
  (∀ u ∈ S, ∀ v ∈ S, closedStar Γ u = closedStar Γ v) ∧
  (∀ T : Set V, (∀ u ∈ T, IsStarMinimal Γ u) →
    (∀ u ∈ T, ∀ v ∈ T, closedStar Γ u = closedStar Γ v) → S ⊆ T → T = S)

/-- Definitional unfolding of `IsWeakModule`. -/
theorem isWeakModule_def (S : Set V) :
    IsWeakModule Γ S = (S.Nonempty ∧
      (∀ u ∈ S, IsStarMinimal Γ u) ∧
      (∀ u ∈ S, ∀ v ∈ S, closedStar Γ u = closedStar Γ v) ∧
      (∀ T : Set V, (∀ u ∈ T, IsStarMinimal Γ u) →
        (∀ u ∈ T, ∀ v ∈ T, closedStar Γ u = closedStar Γ v) → S ⊆ T → T = S)) :=
  rfl

variable {Γ}

/-- A set `S` is a weak module iff for some minimal vertex `v ∈ S`, `S` equals the equivalence
class `{u | IsStarMinimal Γ u ∧ closedStar Γ u = closedStar Γ v}`. -/
theorem isWeakModule_iff_exists_eq_class {S : Set V} :
    IsWeakModule Γ S ↔
      ∃ v : V, IsStarMinimal Γ v ∧
        S = {u : V | IsStarMinimal Γ u ∧ closedStar Γ u = closedStar Γ v} := by
  constructor
  · rintro ⟨⟨v, hvS⟩, hmin, hstar, hmax⟩
    refine ⟨v, hmin v hvS, ?_⟩
    let T : Set V := {u : V | IsStarMinimal Γ u ∧ closedStar Γ u = closedStar Γ v}
    have hST : S ⊆ T := fun u hu ↦ ⟨hmin u hu, hstar u hu v hvS⟩
    exact (hmax T (fun _ hu ↦ hu.1) (fun a ha b hb ↦ ha.2.trans hb.2.symm) hST).symm
  · rintro ⟨v, hvmin, rfl⟩
    refine ⟨⟨v, hvmin, rfl⟩, fun _ hu ↦ hu.1, fun a ha b hb ↦ ha.2.trans hb.2.symm, ?_⟩
    intro T hTmin hTstar hsub
    refine Set.Subset.antisymm (fun w hwT ↦ ⟨hTmin w hwT, ?_⟩) hsub
    exact hTstar w hwT v (hsub ⟨hvmin, rfl⟩)

/-- Every minimal vertex `v` belongs to a canonical weak module. -/
theorem exists_isWeakModule_of_isStarMinimal {v : V} (hv : IsStarMinimal Γ v) :
    ∃ S : Set V, IsWeakModule Γ S ∧ v ∈ S :=
  ⟨{u : V | IsStarMinimal Γ u ∧ closedStar Γ u = closedStar Γ v},
    isWeakModule_iff_exists_eq_class.mpr ⟨v, hv, rfl⟩, ⟨hv, rfl⟩⟩

/-- Part (i) of `\label{lem:weakmod}`: `S ⊆ closedStar Γ v` for every `v ∈ S`. -/
theorem IsWeakModule.subset_closedStar {S : Set V} (hS : IsWeakModule Γ S) {v : V} (hv : v ∈ S) :
    S ⊆ closedStar Γ v := fun u hu ↦ by
  rw [← hS.2.2.1 u hu v hv]
  exact mem_closedStar_self Γ u

/-- Part (i) of `\label{lem:weakmod}`: `closedStar Γ v = ⋂ u ∈ S, closedStar Γ u` for `v ∈ S`. -/
theorem IsWeakModule.closedStar_eq_iInter {S : Set V} (hS : IsWeakModule Γ S) {v : V}
    (hv : v ∈ S) : closedStar Γ v = ⋂ u ∈ S, closedStar Γ u := by
  ext w
  simp only [Set.mem_iInter]
  exact ⟨fun hw u hu ↦ hS.2.2.1 u hu v hv ▸ hw, fun h ↦ h v hv⟩

/-- Part (ii) of `\label{lem:weakmod}`: every weak module is a clique in `Γ`. -/
theorem IsWeakModule.isClique {S : Set V} (hS : IsWeakModule Γ S) : Γ.IsClique S := by
  intro u hu v hv huv
  have hmem : u ∈ closedStar Γ v := hS.subset_closedStar hv hu
  rw [mem_closedStar_iff] at hmem
  exact (hmem.resolve_left huv).symm

/-- Part (iii) of `\label{lem:weakmod}`: distinct weak modules are disjoint. -/
theorem IsWeakModule.disjoint_of_ne {S T : Set V} (hS : IsWeakModule Γ S) (hT : IsWeakModule Γ T)
    (hne : S ≠ T) : Disjoint S T := by
  rw [Set.disjoint_left]
  intro v hvS hvT
  obtain ⟨u₁, hu₁min, rfl⟩ := isWeakModule_iff_exists_eq_class.mp hS
  obtain ⟨u₂, hu₂min, rfl⟩ := isWeakModule_iff_exists_eq_class.mp hT
  apply hne
  ext w
  simp only [Set.mem_ofPred_eq]
  have heq : closedStar Γ u₁ = closedStar Γ u₂ := hvS.2.symm.trans hvT.2
  simp [heq]

/-- A vertex outside a weak module `S` is adjacent to one vertex of `S` iff it is adjacent to all
vertices of `S`. -/
theorem IsWeakModule.adj_forall_iff {S : Set V} (hS : IsWeakModule Γ S) {v w : V} (hv : v ∈ S)
    (hw : w ∉ S) : (∃ u ∈ S, Γ.Adj u w) ↔ ∀ u ∈ S, Γ.Adj u w := by
  refine ⟨fun ⟨u₀, hu₀, hadj⟩ u hu ↦ ?_, fun h ↦ ⟨v, hv, h v hv⟩⟩
  have hmem : w ∈ closedStar Γ u := by
    rw [hS.2.2.1 u hu u₀ hu₀, mem_closedStar_iff]
    exact Or.inr hadj
  rw [mem_closedStar_iff] at hmem
  exact hmem.resolve_left fun hweq ↦ hw (hweq ▸ hu)

end WeakModules

/-! ### 2. Exponent Sums and Centralizers (`\label{p: centralizers_RAAGs}`,
`\label{t: centralizers_RAAGS}`) -/

section Centralizers

variable {V : Type*}

/-- Canonical exponent-sum homomorphism `|·|_v : A(Γ) →* Multiplicative ℤ` at vertex `v`. -/
noncomputable def expSumHom (Γ : SimpleGraph V) (v : V) :
    Γ.RightAngledArtinGroup →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd (Γ.toFinsuppInt g) v)
  map_one' := by simp
  map_mul' x y := by simp [ofAdd_add]

/-- Definitional unfolding of `expSumHom`. -/
theorem expSumHom_def (Γ : SimpleGraph V) (v : V) (g : Γ.RightAngledArtinGroup) :
    expSumHom Γ v g = Multiplicative.ofAdd (Multiplicative.toAdd (Γ.toFinsuppInt g) v) := rfl

@[simp, grind =] theorem expSumHom_raagGen (Γ : SimpleGraph V) (v u : V) :
    expSumHom Γ v (Γ.raagGen u) =
      by classical exact if u = v then Multiplicative.ofAdd 1 else 1 := by
  classical
  rw [expSumHom_def, SimpleGraph.toFinsuppInt_raagGen, toAdd_ofAdd, Finsupp.single_apply]
  split_ifs <;> simp

/-- Every vertex generator `Γ.raagGen v` is abelian-primitive in `Γ.RightAngledArtinGroup`. -/
theorem isAbelianPrimitive_raagGen (Γ : SimpleGraph V) (v : V) :
    IsAbelianPrimitive (Γ.raagGen v) :=
  (isAbelianPrimitive_iff_exists_hom_int (Γ.raagGen v)).mpr ⟨expSumHom Γ v, by simp⟩

/-- If `v ∉ support g`, then `expSumHom Γ v g = 1`. -/
theorem expSumHom_eq_one_of_notMem_support {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    {v : V} (hv : v ∉ support g) : expSumHom Γ v g = 1 := by
  obtain ⟨U, hU⟩ := mem_parabolicSubgroup_def.mp
    (mem_parabolicSubgroup_iff_support_subset.mpr (Set.Subset.rfl : (support g : Set V) ⊆ _))
  have hhom : (expSumHom Γ v).comp (induceHom Γ (support g : Set V)) = 1 := by
    apply (Γ.induce (support g : Set V)).raag_hom_ext
    intro ⟨w, hw⟩
    classical
    simp only [MonoidHom.comp_apply, induceHom_raagGen, expSumHom_raagGen, MonoidHom.one_apply]
    split_ifs with h
    · subst h; exact absurd hw hv
    · rfl
  rw [← hU]
  exact DFunLike.congr_fun hhom U

/-- Evaluating `Γ.abelianizationEquiv` on `Abelianization.of x` yields `Γ.toFinsuppInt x`. -/
theorem abelianizationEquiv_of (Γ : SimpleGraph V) (x : Γ.RightAngledArtinGroup) :
    Γ.abelianizationEquiv (Group.Abelianization.of x) = Γ.toFinsuppInt x := by
  have hhom : Γ.abelianizationEquiv.toMonoidHom.comp (Group.Abelianization.of) = Γ.toFinsuppInt :=
    Γ.raag_hom_ext fun v ↦ by simp
  exact DFunLike.congr_fun hhom x

/-- Two elements of `A(Γ)` have equal abelianization iff they have equal `toFinsuppInt`
(equivalently, equal `expSumHom Γ v` for every vertex `v`). -/
theorem abelianization_of_eq_iff_toFinsuppInt_eq (Γ : SimpleGraph V)
    (x y : Γ.RightAngledArtinGroup) :
    Group.Abelianization.of x = Group.Abelianization.of y ↔
      Γ.toFinsuppInt x = Γ.toFinsuppInt y := by
  rw [← abelianizationEquiv_of Γ x, ← abelianizationEquiv_of Γ y]
  exact Γ.abelianizationEquiv.injective.eq_iff.symm

/-- **Vertex Centralizer** (`\label{p: centralizers_RAAGs}`): `C_{A(Γ)}(v)` equals
`parabolicSubgroup Γ (closedStar Γ v)`. -/
theorem centralizer_raagGen_eq_closedStar (Γ : SimpleGraph V) (v : V) :
    Subgroup.centralizer {Γ.raagGen v} = parabolicSubgroup Γ (closedStar Γ v) :=
  centralizer_raagGen v

/-- **Vertex Centralizer Product Isomorphism** (`\label{p: centralizers_RAAGs}`):
`C_{A(Γ)}(v) ≃* Multiplicative ℤ × A(Γ[link(v)])`. -/
noncomputable def centralizerRaagGenEquivProd (Γ : SimpleGraph V) (v : V) :
    Subgroup.centralizer {Γ.raagGen v} ≃*
      Multiplicative ℤ × (Γ.induce (Γ.neighborSet v)).RightAngledArtinGroup :=
  (MulEquiv.subgroupCongr (by simp)).trans
    (centralizerRaagGenZpowEquivProd (Γ := Γ) (w := v) Int.one_ne_zero)

/-- **Servatius's Centralizer Theorem** (`\label{t: centralizers_RAAGS}`): subgroup equality
for cyclically reduced block decompositions. -/
theorem centralizer_raag_eq_closure_sup_parabolicSubgroup {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g)
    {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support g : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : g = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Subgroup.centralizer {g} =
      Subgroup.closure (Set.range b) ⊔ parabolicSubgroup Γ (centralizerVerts Γ g) :=
  centralizer_eq_closure_sup_parabolicSubgroup hg ht hb_root hb_conn hb_disj hb_supp hb_adj hb_comm
    hg_eq

/-- **Servatius's Centralizer Theorem** (`\label{t: centralizers_RAAGS}`): arbitrary-element
conjugate product decomposition. -/
theorem exists_centralizer_raag_equiv_prod (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) :
    ∃ (h : Γ.RightAngledArtinGroup) (ℓ : ℕ),
      IsCyclicallyReduced Γ (h⁻¹ * g * h) ∧
      Nonempty (Subgroup.centralizer {g} ≃*
        (Fin ℓ → Multiplicative ℤ) ×
          (Γ.induce (centralizerVerts Γ (h⁻¹ * g * h))).RightAngledArtinGroup) :=
  exists_centralizer_equiv_prod Γ g

/-- Witness showing why root elements `b_i` (not `b_i ^ t_i`) are needed in
`\label{t: centralizers_RAAGS}`. -/
theorem centralizer_zpow_needs_roots_witness :
    let Γ : SimpleGraph (Fin 2) := ⊥
    Γ.raagGen 0 ∈ Subgroup.centralizer {Γ.raagGen 0 ^ (2 : ℤ)} ∧
    Γ.raagGen 0 ∉ Subgroup.zpowers (Γ.raagGen 0 ^ (2 : ℤ)) ⊔
      parabolicSubgroup Γ (centralizerVerts Γ (Γ.raagGen 0 ^ (2 : ℤ))) :=
  raagGen_mem_centralizer_zpow_notMem_zpowers_sup_parabolicSubgroup

/-- Total letter length `∑ |e_i|` of a syllable word `W`. -/
def wordLetterLength (W : List (Syllable V)) : ℕ :=
  (W.map fun s ↦ s.2.1.natAbs).sum

@[simp] private lemma wordLetterLength_nil : wordLetterLength ([] : List (Syllable V)) = 0 := rfl

@[simp] private lemma wordLetterLength_cons (s : Syllable V) (W : List (Syllable V)) :
    wordLetterLength (s :: W) = s.2.1.natAbs + wordLetterLength W := rfl

@[simp] private lemma wordLetterLength_append (W₁ W₂ : List (Syllable V)) :
    wordLetterLength (W₁ ++ W₂) = wordLetterLength W₁ + wordLetterLength W₂ := by
  simp [wordLetterLength]

private lemma wordLetterLength_eq_of_shuffleEquiv {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)} (h : SyllableShuffleEquiv Γ W₁ W₂) :
    wordLetterLength W₁ = wordLetterLength W₂ :=
  (h.perm.map fun s : Syllable V ↦ s.2.1.natAbs).sum_eq

/-- Well-defined letter length `|g|` of an element `g ∈ A(Γ)`, given by the sum of `|e_i|` over
any `Γ`-reduced syllable word representing `g`. -/
noncomputable def letterLength (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) : ℕ :=
  wordLetterLength (exists_isReducedSyllableWord_evalSyllableWord_eq g).choose

/-- On any `Γ`-reduced syllable word `W`, `letterLength Γ (evalSyllableWord Γ W)` equals
`wordLetterLength W`. -/
theorem letterLength_evalSyllableWord_of_isReducedSyllableWord {Γ : SimpleGraph V}
    {W : List (Syllable V)} (hW : IsReducedSyllableWord Γ W) :
    letterLength Γ (evalSyllableWord Γ W) = wordLetterLength W := by
  have hspec :=
    (exists_isReducedSyllableWord_evalSyllableWord_eq (evalSyllableWord Γ W)).choose_spec
  exact wordLetterLength_eq_of_shuffleEquiv
    ((evalSyllableWord_eq_evalSyllableWord_iff hspec.1 hW).mp hspec.2)

private lemma commute_raagGen_zpow_evalSyllableWord {Γ : SimpleGraph V} {v : V} {n : ℤ}
    {M : List (Syllable V)} (hadj : ∀ a ∈ M, Γ.Adj v a.1) :
    Commute (Γ.raagGen v ^ n) (evalSyllableWord Γ M) := by
  induction M with
  | nil => simp
  | cons a M ih =>
    rw [evalSyllableWord_cons]
    exact ((Γ.commute_raagGen_of_adj (hadj a List.mem_cons_self)).zpow_zpow n a.2.1).mul_right
      (ih fun b hb ↦ hadj b (List.mem_cons_of_mem _ hb))

/-- For any syllable word `W` (not necessarily reduced), `letterLength Γ (evalSyllableWord Γ W)`
is at most `wordLetterLength W`. -/
theorem letterLength_evalSyllableWord_le {Γ : SimpleGraph V} (W : List (Syllable V)) :
    letterLength Γ (evalSyllableWord Γ W) ≤ wordLetterLength W := by
  suffices ∀ n : ℕ, ∀ U : List (Syllable V), U.length ≤ n →
      letterLength Γ (evalSyllableWord Γ U) ≤ wordLetterLength U from
    this W.length W le_rfl
  intro n
  induction n with
  | zero =>
    intro U hU
    have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hU)
    subst hnil
    rw [letterLength_evalSyllableWord_of_isReducedSyllableWord (isReducedSyllableWord_nil Γ)]
  | succ n ih =>
    intro U hU
    by_cases hred : IsReducedSyllableWord Γ U
    · rw [letterLength_evalSyllableWord_of_isReducedSyllableWord hred]
    · rw [isReducedSyllableWord_iff] at hred
      push Not at hred
      obtain ⟨i, j, hij, hv, hadj⟩ := hred
      let pre := U.take i.1
      let mid := (U.drop (i.1 + 1)).take (j.1 - i.1 - 1)
      let suf := U.drop (j.1 + 1)
      have hij_nat : i.1 < j.1 := hij
      have hU_eq : U = pre ++ U[i.1] :: mid ++ U[j.1] :: suf := by
        have h1 : U = U.take i.1 ++ U[i.1] :: U.drop (i.1 + 1) := by
          have := (List.take_append_drop i.1 U).symm
          rwa [← List.cons_getElem_drop_succ (h := i.2)] at this
        have hlen_drop : j.1 - i.1 - 1 < (U.drop (i.1 + 1)).length := by
          simp only [List.length_drop]; omega
        have h2 : U.drop (i.1 + 1) =
            mid ++ (U.drop (i.1 + 1))[j.1 - i.1 - 1]'hlen_drop ::
              (U.drop (i.1 + 1)).drop (j.1 - i.1 - 1 + 1) := by
          have := (List.take_append_drop (j.1 - i.1 - 1) (U.drop (i.1 + 1))).symm
          rwa [← List.cons_getElem_drop_succ (h := hlen_drop)] at this
        have hget : (U.drop (i.1 + 1))[j.1 - i.1 - 1]'hlen_drop = U[j.1] := by
          rw [List.getElem_drop]; congr 1; omega
        have hdrop2 : (U.drop (i.1 + 1)).drop (j.1 - i.1 - 1 + 1) = suf := by
          rw [List.drop_drop]; congr 1; omega
        rw [hget, hdrop2] at h2
        conv_lhs => rw [h1, h2]
        simp [pre, List.append_assoc]
      have hmid_adj : ∀ a ∈ mid, Γ.Adj (U[i.1]).1 a.1 := fun a ha ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ha
        have hr_lt : r < j.1 - i.1 - 1 := by
          simp only [mid, List.length_take, List.length_drop] at hr; omega
        have hidx : i.1 + 1 + r < U.length := by omega
        have hget : mid[r] = U[i.1 + 1 + r]'hidx := by
          simp [mid, List.getElem_take, List.getElem_drop]
        rw [hget]
        exact hadj ⟨i.1 + 1 + r, hidx⟩ (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
      have hcomm : Commute (Γ.raagGen (U[i.1]).1 ^ (U[i.1]).2.1) (evalSyllableWord Γ mid) :=
        commute_raagGen_zpow_evalSyllableWord hmid_adj
      have hv' : (U[j.1]).1 = (U[i.1]).1 := hv.symm
      have hsum_eval : evalSyllableWord Γ U =
          evalSyllableWord Γ pre * evalSyllableWord Γ mid *
            (Γ.raagGen (U[i.1]).1 ^ ((U[i.1]).2.1 + (U[j.1]).2.1)) *
            evalSyllableWord Γ suf := by
        conv_lhs => rw [hU_eq]
        simp only [evalSyllableWord_append, evalSyllableWord_cons, zpow_add]
        rw [hv']
        calc evalSyllableWord Γ pre *
              (Γ.raagGen (U[i.1]).1 ^ (U[i.1]).2.1 * evalSyllableWord Γ mid) *
              (Γ.raagGen (U[i.1]).1 ^ (U[j.1]).2.1 * evalSyllableWord Γ suf)
            = evalSyllableWord Γ pre *
                (evalSyllableWord Γ mid * Γ.raagGen (U[i.1]).1 ^ (U[i.1]).2.1) *
                (Γ.raagGen (U[i.1]).1 ^ (U[j.1]).2.1 * evalSyllableWord Γ suf) := by
              rw [hcomm.eq]
          _ = evalSyllableWord Γ pre * evalSyllableWord Γ mid *
                (Γ.raagGen (U[i.1]).1 ^ (U[i.1]).2.1 * Γ.raagGen (U[i.1]).1 ^ (U[j.1]).2.1) *
                evalSyllableWord Γ suf := by group
      have hU_len : U.length = pre.length + 1 + mid.length + 1 + suf.length := by
        have := congrArg List.length hU_eq
        simp only [List.length_append, List.length_cons] at this; omega
      have hU_wlen : wordLetterLength U = wordLetterLength pre + (U[i.1]).2.1.natAbs +
          wordLetterLength mid + (U[j.1]).2.1.natAbs + wordLetterLength suf := by
        conv_lhs => rw [hU_eq]
        simp only [wordLetterLength_append, wordLetterLength_cons]; omega
      by_cases hzero : (U[i.1]).2.1 + (U[j.1]).2.1 = 0
      · let U' := pre ++ mid ++ suf
        have hlen' : U'.length ≤ n := by simp only [U', List.length_append]; omega
        have heval' : evalSyllableWord Γ U = evalSyllableWord Γ U' := by
          rw [hsum_eval, hzero, zpow_zero, mul_one]; simp [U', mul_assoc]
        have hwle : wordLetterLength U' ≤ wordLetterLength U := by
          simp only [U', wordLetterLength_append]; omega
        exact (heval' ▸ ih U' hlen').trans hwle
      · let s' : Syllable V := ((U[i.1]).1, ⟨(U[i.1]).2.1 + (U[j.1]).2.1, hzero⟩)
        let U' := pre ++ mid ++ s' :: suf
        have hlen' : U'.length ≤ n := by
          simp only [U', List.length_append, List.length_cons]; omega
        have heval' : evalSyllableWord Γ U = evalSyllableWord Γ U' := by
          rw [hsum_eval]; simp [U', s', mul_assoc]
        have habs := Int.natAbs_add_le (U[i.1]).2.1 (U[j.1]).2.1
        have hwle : wordLetterLength U' ≤ wordLetterLength U := by
          simp only [U', s', wordLetterLength_append, wordLetterLength_cons]; omega
        exact (heval' ▸ ih U' hlen').trans hwle

/-- **Letter-level cyclically reduced element** (matching `main__1_.tex` line 903): an element
`g ∈ A(Γ)` whose letter length cannot be shortened by conjugation in `A(Γ)`. -/
def IsLetterCyclicallyReduced (Γ : SimpleGraph V) (g : Γ.RightAngledArtinGroup) : Prop :=
  ∀ h : Γ.RightAngledArtinGroup, letterLength Γ g ≤ letterLength Γ (h⁻¹ * g * h)

private lemma isReducedSyllableWord_change_last_exp {Γ : SimpleGraph V}
    {M : List (Syllable V)} {t u : Syllable V} (hv : t.1 = u.1)
    (hred : IsReducedSyllableWord Γ (M ++ [t])) :
    IsReducedSyllableWord Γ (M ++ [u]) := by
  have hlen : (M ++ [u]).length = (M ++ [t]).length := by simp
  have hfst : ∀ (idx : ℕ) (hidx : idx < (M ++ [u]).length),
      ((M ++ [u])[idx]'hidx).1 = ((M ++ [t])[idx]'(hlen ▸ hidx)).1 := by
    intro idx hidx
    by_cases hlt : idx < M.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · have heq : idx = M.length := by
        simp only [List.length_append, List.length_singleton] at hidx; omega
      subst heq; simp [hv]
  rw [isReducedSyllableWord_iff] at hred ⊢
  intro i j hij hveq
  have hi' : i.1 < (M ++ [t]).length := hlen ▸ i.2
  have hj' : j.1 < (M ++ [t]).length := hlen ▸ j.2
  have hveq' : ((M ++ [t])[i.1]'hi').1 = ((M ++ [t])[j.1]'hj').1 :=
    (hfst i.1 i.2).symm.trans (hveq.trans (hfst j.1 j.2))
  obtain ⟨k, hik, hkj, hna⟩ := hred ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hij hveq'
  refine ⟨⟨k.1, hlen.symm ▸ k.2⟩, hik, hkj, ?_⟩
  change ¬ Γ.Adj ((M ++ [u])[i.1]'i.2).1 ((M ++ [u])[k.1]'(hlen.symm ▸ k.2)).1
  rw [hfst i.1 i.2, hfst k.1 (hlen.symm ▸ k.2)]
  exact hna

/-- Every letter-cyclically-reduced element `g ∈ A(Γ)` conjugates by an element
`p ∈ parabolicSubgroup Γ (support g)` to a syllable-cyclically-reduced element `p⁻¹ * g * p`
with the exact same vertex support `support (p⁻¹ * g * p) = support g`. -/
theorem exists_parabolic_conj_isCyclicallyReduced_of_isLetterCyclicallyReduced
    {Γ : SimpleGraph V} {g : Γ.RightAngledArtinGroup}
    (hg : IsLetterCyclicallyReduced Γ g) :
    ∃ p : Γ.RightAngledArtinGroup,
      p ∈ parabolicSubgroup Γ (support g : Set V) ∧
      IsCyclicallyReduced Γ (p⁻¹ * g * p) ∧
      support (p⁻¹ * g * p) = support g := by
  suffices ∀ n : ℕ, ∀ x : Γ.RightAngledArtinGroup,
      syllableLength x ≤ n → IsLetterCyclicallyReduced Γ x →
      ∃ p : Γ.RightAngledArtinGroup,
        p ∈ parabolicSubgroup Γ (support x : Set V) ∧
        IsCyclicallyReduced Γ (p⁻¹ * x * p) ∧
        support (p⁻¹ * x * p) = support x from
    this (syllableLength g) g le_rfl hg
  intro n
  induction n with
  | zero =>
    intro x hx _
    obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq x
    rw [syllableLength_evalSyllableWord_of_isReducedSyllableWord hW] at hx
    have hnil : W = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)
    subst hnil
    exact ⟨1, Subgroup.one_mem _, by simp [isCyclicallyReduced_one], by simp⟩
  | succ n ih =>
    intro x hx hlcr
    by_cases hcyc : IsCyclicallyReduced Γ x
    · exact ⟨1, Subgroup.one_mem _, by simpa using hcyc, by simp⟩
    · obtain ⟨W, hW, hWx⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq x
      rw [← hWx, isCyclicallyReduced_iff_of_isReducedSyllableWord hW,
        isCyclicallyReducedSyllableWord_iff] at hcyc
      push Not at hcyc
      obtain ⟨W', hsh, s, t, M, hW', hst⟩ := hcyc hW
      have hW'_red : IsReducedSyllableWord Γ W' := hsh.isReducedSyllableWord_iff.mp hW
      have hW'_eval : evalSyllableWord Γ W' = x := hsh.evalSyllableWord_eq.symm.trans hWx
      let p₁ : Γ.RightAngledArtinGroup := Γ.raagGen s.1 ^ s.2.1
      have hp₁_mem : p₁ ∈ parabolicSubgroup Γ (support x : Set V) := by
        refine Subgroup.zpow_mem _ (raagGen_mem_parabolicSubgroup_iff.mpr ?_) _
        rw [← hW'_eval]
        exact (mem_support_evalSyllableWord_of_isReducedSyllableWord hW'_red).mpr
          ⟨s, hW' ▸ List.mem_cons_self, rfl⟩
      have hconj_eval : p₁⁻¹ * x * p₁ =
          evalSyllableWord Γ M * Γ.raagGen s.1 ^ (t.2.1 + s.2.1) := by
        rw [← hW'_eval, hW']
        simp only [evalSyllableWord_cons, evalSyllableWord_append, evalSyllableWord_nil,
          mul_one, p₁, hst, zpow_add]
        group
      have hx_llen : letterLength Γ x = s.2.1.natAbs + wordLetterLength M + t.2.1.natAbs := by
        rw [← hW'_eval, letterLength_evalSyllableWord_of_isReducedSyllableWord hW'_red, hW']
        simp only [wordLetterLength_cons, wordLetterLength_append, wordLetterLength_nil]
        omega
      have hsum_ne : t.2.1 + s.2.1 ≠ 0 := by
        intro h0
        have hle := hlcr p₁
        rw [hconj_eval, h0, zpow_zero, mul_one] at hle
        have hle2 := hle.trans (letterLength_evalSyllableWord_le M)
        have hs_pos : 0 < s.2.1.natAbs := Int.natAbs_pos.mpr s.2.2
        omega
      let u : Syllable V := (s.1, ⟨t.2.1 + s.2.1, hsum_ne⟩)
      let U : List (Syllable V) := M ++ [u]
      have hU_eval : evalSyllableWord Γ U = p₁⁻¹ * x * p₁ := by
        rw [hconj_eval]; simp [U, u, evalSyllableWord_append]
      have hU_red : IsReducedSyllableWord Γ U :=
        isReducedSyllableWord_change_last_exp hst.symm
          (hW'_red.of_suffix ⟨[s], by rw [hW']; rfl⟩)
      have hlen_eq : letterLength Γ (p₁⁻¹ * x * p₁) = letterLength Γ x := by
        have hle1 : letterLength Γ x ≤ letterLength Γ (p₁⁻¹ * x * p₁) := hlcr p₁
        have hU_llen : letterLength Γ (p₁⁻¹ * x * p₁) = wordLetterLength U := by
          rw [← hU_eval, letterLength_evalSyllableWord_of_isReducedSyllableWord hU_red]
        have habs := Int.natAbs_add_le t.2.1 s.2.1
        have hle2 : wordLetterLength U ≤ letterLength Γ x := by
          simp only [U, u, wordLetterLength_append, wordLetterLength_cons, wordLetterLength_nil,
            hx_llen]
          omega
        omega
      have hlcr' : IsLetterCyclicallyReduced Γ (p₁⁻¹ * x * p₁) := fun q ↦ by
        rw [hlen_eq]; simpa [mul_assoc] using hlcr (p₁ * q)
      have hsyl' : syllableLength (p₁⁻¹ * x * p₁) ≤ n := by
        rw [← hU_eval, syllableLength_evalSyllableWord_of_isReducedSyllableWord hU_red]
        rw [← hW'_eval, syllableLength_evalSyllableWord_of_isReducedSyllableWord hW'_red, hW'] at hx
        simp only [U, List.length_append, List.length_cons, List.length_nil] at hx ⊢
        omega
      have hsupp' : support (p₁⁻¹ * x * p₁) = support x := by
        ext v
        rw [← hU_eval, ← hW'_eval,
          mem_support_evalSyllableWord_of_isReducedSyllableWord hU_red,
          mem_support_evalSyllableWord_of_isReducedSyllableWord hW'_red, hW']
        simp only [U, u, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨a, ha | rfl, rfl⟩
          · exact ⟨a, Or.inl (Or.inr ha), rfl⟩
          · exact ⟨s, Or.inl (Or.inl rfl), rfl⟩
        · rintro ⟨a, (rfl | ha) | rfl, rfl⟩
          · exact ⟨u, Or.inr rfl, rfl⟩
          · exact ⟨a, Or.inl ha, rfl⟩
          · exact ⟨u, Or.inr rfl, hst⟩
      obtain ⟨p₂, hp₂_mem, hp₂_cyc, hp₂_supp⟩ := ih (p₁⁻¹ * x * p₁) hsyl' hlcr'
      refine ⟨p₁ * p₂, Subgroup.mul_mem _ hp₁_mem (hsupp' ▸ hp₂_mem), ?_, ?_⟩
      · simpa [mul_assoc] using hp₂_cyc
      · rw [← hsupp']; simpa [mul_assoc] using hp₂_supp

/-- Concrete separation between letter-level cyclic reduction (`main__1_.tex` line 903) and
syllable-level cyclic reduction: in `F₂ = A(⊥ : SimpleGraph (Fin 2))`, the word `a * b * a` is
letter-cyclically-reduced (`IsLetterCyclicallyReduced`) yet not syllable-cyclically-reduced
(`¬ IsCyclicallyReduced`). -/
theorem isLetterCyclicallyReduced_aba_fin2 :
    let Γ : SimpleGraph (Fin 2) := ⊥
    let g : Γ.RightAngledArtinGroup := Γ.raagGen 0 * Γ.raagGen 1 * Γ.raagGen 0
    IsLetterCyclicallyReduced Γ g ∧ ¬ IsCyclicallyReduced Γ g := by
  intro Γ g
  let s0 : Syllable (Fin 2) := (0, ⟨1, one_ne_zero⟩)
  let s1 : Syllable (Fin 2) := (1, ⟨1, one_ne_zero⟩)
  let W : List (Syllable (Fin 2)) := [s0, s1, s0]
  have hW_red : IsReducedSyllableWord Γ W := by
    rw [isReducedSyllableWord_iff]
    intro i j hij hv
    fin_cases i <;> fin_cases j <;> simp [W, s0, s1] at hij hv
    exact ⟨⟨1, by decide⟩, by decide, by decide, by simp [Γ]⟩
  have hW_eval : evalSyllableWord Γ W = g := by simp [W, s0, s1, g, mul_assoc]
  have hbound : ∀ y : Γ.RightAngledArtinGroup,
      (Multiplicative.toAdd (expSumHom Γ 0 y)).natAbs +
        (Multiplicative.toAdd (expSumHom Γ 1 y)).natAbs ≤ letterLength Γ y := by
    intro y
    obtain ⟨U, hU, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq y
    rw [letterLength_evalSyllableWord_of_isReducedSyllableWord hU]
    clear hU
    induction U with
    | nil => simp
    | cons a U ih =>
      rw [evalSyllableWord_cons, wordLetterLength_cons]
      simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, expSumHom_raagGen]
      have h0 := Int.natAbs_add_le
        (a.2.1 • Multiplicative.toAdd (if a.1 = 0 then Multiplicative.ofAdd (1 : ℤ) else 1))
        (Multiplicative.toAdd (expSumHom Γ 0 (evalSyllableWord Γ U)))
      have h1 := Int.natAbs_add_le
        (a.2.1 • Multiplicative.toAdd (if a.1 = 1 then Multiplicative.ofAdd (1 : ℤ) else 1))
        (Multiplicative.toAdd (expSumHom Γ 1 (evalSyllableWord Γ U)))
      have ha : a.1 = 0 ∨ a.1 = 1 := by
        rcases a with ⟨v, e⟩; fin_cases v <;> simp
      rcases ha with ha | ha <;> simp [ha] at h0 h1 ⊢ <;> omega
  constructor
  · intro h
    have hg_len : letterLength Γ g = 3 := by
      rw [← hW_eval, letterLength_evalSyllableWord_of_isReducedSyllableWord hW_red]; decide
    have hconj_exp : ∀ v : Fin 2, expSumHom Γ v (h⁻¹ * g * h) = expSumHom Γ v g := fun v ↦ by
      simp [map_mul, map_inv, mul_comm (expSumHom Γ v h)⁻¹, mul_assoc]
    have he0 : Multiplicative.toAdd (expSumHom Γ 0 (h⁻¹ * g * h)) = 2 := by
      rw [hconj_exp 0]; simp [g]
    have he1 : Multiplicative.toAdd (expSumHom Γ 1 (h⁻¹ * g * h)) = 1 := by
      rw [hconj_exp 1]; simp [g]
    have hle := hbound (h⁻¹ * g * h)
    rw [he0, he1] at hle
    omega
  · intro hcyc
    rw [← hW_eval, isCyclicallyReduced_iff_of_isReducedSyllableWord hW_red,
      isCyclicallyReducedSyllableWord_iff] at hcyc
    exact hcyc.2 W (.refl _) s0 s0 [s1] rfl rfl

private lemma support_conj_subset_block {Γ : SimpleGraph V} {ℓ : ℕ}
    {b : Fin ℓ → Γ.RightAngledArtinGroup}
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    {p : Γ.RightAngledArtinGroup}
    (hp : (support p : Set V) ⊆ ⋃ j : Fin ℓ, (support (b j) : Set V))
    (i : Fin ℓ) :
    ∀ x : Γ.RightAngledArtinGroup, (support x : Set V) ⊆ support (b i) →
      (support (p⁻¹ * x * p) : Set V) ⊆ support (b i) := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq p
  induction W with
  | nil => intro x hx; simpa using hx
  | cons s W ih =>
    intro x hx
    have hW_tail : IsReducedSyllableWord Γ W := hW.of_suffix ⟨[s], rfl⟩
    have hs_mem : s.1 ∈ ⋃ j : Fin ℓ, (support (b j) : Set V) :=
      hp ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr
        ⟨s, List.mem_cons_self, rfl⟩)
    have htail_sub : (support (evalSyllableWord Γ W) : Set V) ⊆
        ⋃ j : Fin ℓ, (support (b j) : Set V) := fun v hv ↦ by
      obtain ⟨t, htW, rfl⟩ :=
        (mem_support_evalSyllableWord_of_isReducedSyllableWord hW_tail).mp (Finset.mem_coe.mp hv)
      exact hp ((mem_support_evalSyllableWord_of_isReducedSyllableWord hW).mpr
        ⟨t, List.mem_cons_of_mem _ htW, rfl⟩)
    have hs_conj : (support ((Γ.raagGen s.1 ^ s.2.1)⁻¹ * x * (Γ.raagGen s.1 ^ s.2.1)) : Set V) ⊆
        support (b i) := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs_mem
      by_cases hji : j = i
      · subst hji
        refine mem_parabolicSubgroup_iff_support_subset.mp ?_
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
        · exact Subgroup.inv_mem _
            (Subgroup.zpow_mem _ (raagGen_mem_parabolicSubgroup_iff.mpr hj) _)
        · exact mem_parabolicSubgroup_iff_support_subset.mpr hx
        · exact Subgroup.zpow_mem _ (raagGen_mem_parabolicSubgroup_iff.mpr hj) _
      · have hcomm : Commute (Γ.raagGen s.1 ^ s.2.1) x := by
          refine commute_of_support_adj fun u hu v hv ↦ ?_
          have hu' : u = s.1 := by simpa [support_raagGen_zpow s.2.2] using hu
          subst hu'
          exact hb_adj j i hji s.1 (Finset.mem_coe.mp hj) v (hx hv)
        have hEq : (Γ.raagGen s.1 ^ s.2.1)⁻¹ * x * (Γ.raagGen s.1 ^ s.2.1) = x := by
          rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
        rwa [hEq]
    have hrew : (evalSyllableWord Γ (s :: W))⁻¹ * x * evalSyllableWord Γ (s :: W) =
        (evalSyllableWord Γ W)⁻¹ * ((Γ.raagGen s.1 ^ s.2.1)⁻¹ * x * (Γ.raagGen s.1 ^ s.2.1)) *
          evalSyllableWord Γ W := by
      simp [evalSyllableWord_cons, mul_assoc]
    rw [hrew]
    exact ih hW_tail htail_sub _ hs_conj

private lemma centralizer_map_conj {G : Type*} [Group G] (g h : G) :
    (Subgroup.centralizer {h⁻¹ * g * h}).map (MulAut.conj h).toMonoidHom =
      Subgroup.centralizer {g} := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 := congrArg (fun z ↦ h * z * h⁻¹) hy
    simpa [mul_assoc] using h1
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    have h1 := congrArg (fun z ↦ h⁻¹ * z * h) hx
    simpa [mul_assoc] using h1

/-- **Full Conjugated Servatius's Centralizer Theorem** (`\label{t: centralizers_RAAGS}`):
for any `g, h ∈ A(Γ)` such that `h⁻¹ * g * h` is cyclically reduced in the letter-level sense of
`main__1_.tex` line 903 (`IsLetterCyclicallyReduced`) with root-block decomposition
`h⁻¹ * g * h = ∏ i, b i ^ t i`, the centralizer `C_{A(Γ)}(g)` equals the `h`-conjugate
`(⟨b₀, ..., b_{ℓ-1}⟩ ⊔ A_Γ(Z(h⁻¹ * g * h)))^(h⁻¹)` (mapped by `MulAut.conj h : x ↦ h * x * h⁻¹`).
-/
theorem centralizer_raag_eq_map_conj_of_isLetterCyclicallyReduced {Γ : SimpleGraph V}
    {g h : Γ.RightAngledArtinGroup}
    (hg : IsLetterCyclicallyReduced Γ (h⁻¹ * g * h))
    {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support (h⁻¹ * g * h) : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : h⁻¹ * g * h = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Subgroup.centralizer {g} =
      (Subgroup.closure (Set.range b) ⊔
        parabolicSubgroup Γ (centralizerVerts Γ (h⁻¹ * g * h))).map
          (MulAut.conj h).toMonoidHom := by
  let g₀ : Γ.RightAngledArtinGroup := h⁻¹ * g * h
  obtain ⟨p, hp_mem, hp_cyc, hp_supp⟩ :=
    exists_parabolic_conj_isCyclicallyReduced_of_isLetterCyclicallyReduced hg
  have hp_sub : (support p : Set V) ⊆ ⋃ j : Fin ℓ, (support (b j) : Set V) := by
    rw [hb_supp]; exact mem_parabolicSubgroup_iff_support_subset.mp hp_mem
  let b' : Fin ℓ → Γ.RightAngledArtinGroup := fun i ↦ p⁻¹ * b i * p
  have hb'_sub : ∀ i, (support (b' i) : Set V) ⊆ support (b i) := fun i ↦
    support_conj_subset_block hb_adj hp_sub i (b i) Set.Subset.rfl
  have hprod_conj : p⁻¹ * g₀ * p = ((List.finRange ℓ).map (fun i ↦ b' i ^ t i)).prod := by
    change p⁻¹ * (h⁻¹ * g * h) * p = _
    rw [hg_eq]
    have hmul : ∀ L : List (Fin ℓ),
        p⁻¹ * (L.map (fun i ↦ b i ^ t i)).prod * p = (L.map (fun i ↦ b' i ^ t i)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons i L ih =>
        simp only [List.map_cons, List.prod_cons]
        have hz : p⁻¹ * b i ^ t i * p = b' i ^ t i := by
          simpa [b', inv_inv] using (conj_zpow (a := p⁻¹) (b := b i) (i := t i)).symm
        calc p⁻¹ * (b i ^ t i * (L.map (fun i ↦ b i ^ t i)).prod) * p
            = (p⁻¹ * b i ^ t i * p) * (p⁻¹ * (L.map (fun i ↦ b i ^ t i)).prod * p) := by group
          _ = b' i ^ t i * (L.map (fun i ↦ b' i ^ t i)).prod := by rw [hz, ih]
    exact hmul (List.finRange ℓ)
  have hb'_supp_union :
      (support (p⁻¹ * g₀ * p) : Set V) ⊆ ⋃ i : Fin ℓ, (support (b' i) : Set V) := by
    rw [hprod_conj]
    refine mem_parabolicSubgroup_iff_support_subset.mp (Subgroup.list_prod_mem _ fun x hx ↦ ?_)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.zpow_mem _ (mem_parabolicSubgroup_iff_support_subset.mpr
      (Set.subset_iUnion (fun j ↦ (support (b' j) : Set V)) i)) _
  have hb'_supp_eq : ∀ i, support (b' i) = support (b i) := fun i ↦ by
    apply Finset.Subset.antisymm (Finset.coe_subset.mp (hb'_sub i))
    intro v hv
    have hv_g₀ : v ∈ (support (p⁻¹ * g₀ * p) : Set V) := by
      rw [hp_supp, ← hb_supp]; exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hv⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hb'_supp_union hv_g₀)
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hb_disj j i hne) (hb'_sub j hj) hv
    subst hji; exact Finset.mem_coe.mp hj
  have hcent_p : Subgroup.centralizer {p⁻¹ * g₀ * p} =
      Subgroup.closure (Set.range b') ⊔ parabolicSubgroup Γ (centralizerVerts Γ (p⁻¹ * g₀ * p)) :=
    centralizer_eq_closure_sup_parabolicSubgroup hp_cyc ht
      (fun i ↦ (hb_root i).conj)
      (fun i ↦ hb'_supp_eq i ▸ hb_conn i)
      (fun i j hij ↦ by simpa [hb'_supp_eq i, hb'_supp_eq j] using hb_disj i j hij)
      (by simpa [hb'_supp_eq, hp_supp] using hb_supp)
      (fun i j hij u hu v hv ↦ hb_adj i j hij u (hb'_supp_eq i ▸ hu) v (hb'_supp_eq j ▸ hv))
      (fun i j ↦ by
        simp only [b', Commute, SemiconjBy]
        calc p⁻¹ * b i * p * (p⁻¹ * b j * p) = p⁻¹ * (b i * b j) * p := by group
          _ = p⁻¹ * (b j * b i) * p := by rw [(hb_comm i j).eq]
          _ = p⁻¹ * b j * p * (p⁻¹ * b i * p) := by group)
      hprod_conj
  have hcv_eq : centralizerVerts Γ (p⁻¹ * g₀ * p) = centralizerVerts Γ g₀ := by
    have hs : support (p⁻¹ * g₀ * p) = support g₀ := hp_supp
    ext v; simp [mem_centralizerVerts_iff, hs]
  have hcent_g₀ : Subgroup.centralizer {g₀} =
      Subgroup.closure (Set.range b) ⊔ parabolicSubgroup Γ (centralizerVerts Γ g₀) := by
    rw [← centralizer_map_conj g₀ p, hcent_p, hcv_eq, Subgroup.map_sup]
    congr 1
    · rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 1
      congr 1
      funext i
      simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, b']
      group
    · ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hcomm_py : Commute p y := commute_of_support_adj fun u hu v hv ↦
          (mem_centralizerVerts_iff.mp (mem_parabolicSubgroup_iff_support_subset.mp hy hv) u
            (mem_parabolicSubgroup_iff_support_subset.mp hp_mem hu))
        rwa [hcomm_py.eq, mul_inv_cancel_right]
      · intro hx
        have hcomm_px : Commute p x := commute_of_support_adj fun u hu v hv ↦
          (mem_centralizerVerts_iff.mp (mem_parabolicSubgroup_iff_support_subset.mp hx hv) u
            (mem_parabolicSubgroup_iff_support_subset.mp hp_mem hu))
        exact ⟨x, hx, by rw [hcomm_px.eq, mul_inv_cancel_right]⟩
  rw [← centralizer_map_conj g h]
  exact congrArg (Subgroup.map (MulAut.conj h).toMonoidHom) hcent_g₀

/-- **Conjugated Servatius's Centralizer Theorem** (`\label{t: centralizers_RAAGS}`,
syllable-cyclically-reduced specialization): for any `g, h ∈ A(Γ)` with
`IsCyclicallyReduced Γ (h⁻¹ * g * h)` and root-block decomposition `h⁻¹ * g * h = ∏ i, b i ^ t i`,
`C_{A(Γ)}(g) = (⟨b₀, ..., b_{ℓ-1}⟩ ⊔ A_Γ(Z(h⁻¹ * g * h)))^(h⁻¹)`. -/
theorem centralizer_raag_eq_map_conj_closure_sup_parabolicSubgroup {Γ : SimpleGraph V}
    {g h : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ (h⁻¹ * g * h))
    {ℓ : ℕ} {b : Fin ℓ → Γ.RightAngledArtinGroup} {t : Fin ℓ → ℤ} (ht : ∀ i, t i ≠ 0)
    (hb_root : ∀ i, IsRootElement Γ (b i))
    (hb_conn : ∀ i, ((Γᶜ).induce (support (b i) : Set V)).Connected)
    (hb_disj : ∀ i j, i ≠ j → Disjoint (support (b i)) (support (b j)))
    (hb_supp : (⋃ i : Fin ℓ, (support (b i) : Set V)) = (support (h⁻¹ * g * h) : Set V))
    (hb_adj : ∀ i j, i ≠ j → ∀ u ∈ support (b i), ∀ v ∈ support (b j), Γ.Adj u v)
    (hb_comm : ∀ i j, Commute (b i) (b j))
    (hg_eq : h⁻¹ * g * h = ((List.finRange ℓ).map (fun i ↦ b i ^ t i)).prod) :
    Subgroup.centralizer {g} =
      (Subgroup.closure (Set.range b) ⊔
        parabolicSubgroup Γ (centralizerVerts Γ (h⁻¹ * g * h))).map
          (MulAut.conj h).toMonoidHom := by
  rw [← centralizer_map_conj g h,
    centralizer_eq_closure_sup_parabolicSubgroup hg ht hb_root hb_conn hb_disj hb_supp hb_adj
      hb_comm hg_eq]

end Centralizers

/-! ### 3. PE-Definability of `R_S` for Weak Modules (`\label{l: R_s2_PE_interp_in_RAAGS}`) -/

section RelSetWeakModule

/-- For any weak module `S` of a finite graph `Γ` and any `v ∈ S`, the complement `Sᶜ` is the
union of `closedStar Γ u` over `u ∈ (closedStar Γ v)ᶜ`. -/
theorem compl_weakModule_eq_iUnion_closedStar {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} (hS : IsWeakModule Γ S) {v : V} (hv : v ∈ S) :
    Sᶜ = ⋃ u ∈ (closedStar Γ v)ᶜ, closedStar Γ u := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hwS
    by_cases hw_star : w ∈ closedStar Γ v
    · have hw_ne : w ≠ v := fun h ↦ hwS (h ▸ hv)
      have hw_adj : Γ.Adj v w := (mem_closedStar_iff Γ v w).mp hw_star |>.resolve_left hw_ne
      have hnot_sub : ¬ closedStar Γ w ⊆ closedStar Γ v := by
        intro hsub
        have hwmin : IsStarMinimal Γ w := fun z hz ↦ by
          have hz_v : starLE Γ z v := starLE_trans Γ hz hsub
          have heqv := hS.2.1 v hv z hz_v
          exact Set.Subset.antisymm hz (heqv ▸ hsub)
        have hweqv : closedStar Γ w = closedStar Γ v := hS.2.1 v hv w hsub
        obtain ⟨u₀, hu₀min, hS_eq⟩ := isWeakModule_iff_exists_eq_class.mp hS
        have hv_eq : closedStar Γ v = closedStar Γ u₀ := (hS_eq ▸ hv).2
        have hw_mem : w ∈ S := hS_eq ▸ ⟨hwmin, hweqv.trans hv_eq⟩
        exact hwS hw_mem
      obtain ⟨u, hu_w, hu_notv⟩ := Set.not_subset.mp hnot_sub
      have hu_ne : u ≠ w := fun h ↦ hu_notv (h ▸ hw_star)
      have hadj_wu : Γ.Adj w u := ((mem_closedStar_iff Γ w u).mp hu_w).resolve_left hu_ne
      exact Set.mem_iUnion₂.mpr ⟨u, hu_notv, Or.inr hadj_wu.symm⟩
    · exact Set.mem_iUnion₂.mpr ⟨w, hw_star, mem_closedStar_self Γ w⟩
  · intro w hw
    obtain ⟨u, hu_notv, hw_u⟩ := Set.mem_iUnion₂.mp hw
    intro hwS
    have hstar_eq := hS.2.2.1 w hwS v hv
    rcases (mem_closedStar_iff Γ u w).mp hw_u with rfl | huw
    · exact hu_notv (hS.subset_closedStar hv hwS)
    · have hmem : u ∈ closedStar Γ w := Or.inr huw.symm
      rw [hstar_eq] at hmem
      exact hu_notv hmem

private lemma toFinsuppInt_list_prod {V α : Type*} {Γ : SimpleGraph V}
    (M : List α) (f : α → Γ.RightAngledArtinGroup) (w : V) :
    Multiplicative.toAdd (Γ.toFinsuppInt (M.map f).prod) w =
      (M.map fun a ↦ Multiplicative.toAdd (Γ.toFinsuppInt (f a)) w).sum := by
  induction M with
  | nil => simp
  | cons a M ih => simp [ih]

private lemma ker_expSumHom_weakModule_iff {V : Type*} [Finite V] {Γ : SimpleGraph V}
    {S : Set V} (hS : IsWeakModule Γ S) {v : V} (hv : v ∈ S)
    (L : List V) (hL : ∀ u : V, u ∈ L ↔ u ∉ closedStar Γ v)
    (x : Γ.RightAngledArtinGroup) :
    (∀ s ∈ S, expSumHom Γ s x = 1) ↔
      ∃ y : Fin L.length → Γ.RightAngledArtinGroup,
        (∀ i : Fin L.length, y i ∈ Subgroup.centralizer {Γ.raagGen L[i.1]}) ∧
        Group.Abelianization.of x =
          Group.Abelianization.of (((List.finRange L.length).map y).prod) := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  have hcompl := compl_weakModule_eq_iUnion_closedStar hS hv
  constructor
  · intro hx
    have hw_cov : ∀ w : V, w ∉ S → ∃ i : Fin L.length, w ∈ closedStar Γ L[i.1] := by
      intro w hwS
      have hw' : w ∈ ⋃ u ∈ (closedStar Γ v)ᶜ, closedStar Γ u := hcompl ▸ hwS
      obtain ⟨u, hu, hwu⟩ := Set.mem_iUnion₂.mp hw'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp ((hL u).mpr hu)
      exact ⟨⟨i, hi.1⟩, hi.2 ▸ hwu⟩
    choose idx hidx using hw_cov
    let idxOpt : V → Option (Fin L.length) :=
      fun w ↦ if hw : w ∉ S then some (idx w hw) else none
    let allV : List V := Finset.univ.toList
    let y : Fin L.length → Γ.RightAngledArtinGroup := fun i ↦
      ((allV.filter fun w ↦ idxOpt w == some i).map fun w ↦
        Γ.raagGen w ^ Multiplicative.toAdd (expSumHom Γ w x)).prod
    refine ⟨y, fun i ↦ ?_, ?_⟩
    · rw [centralizer_raagGen_eq_closedStar]
      refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
      refine Subgroup.zpow_mem _ ?_ _
      obtain ⟨_, hwi⟩ := List.mem_filter.mp hw
      have hopt : idxOpt w = some i := beq_iff_eq.mp hwi
      rw [raagGen_mem_parabolicSubgroup_iff]
      by_cases hwS : w ∉ S
      · simp only [idxOpt, hwS] at hopt
        exact (Option.some.inj hopt) ▸ hidx w hwS
      · simp only [idxOpt, hwS, ↓reduceDIte, reduceCtorEq] at hopt
    · rw [abelianization_of_eq_iff_toFinsuppInt_eq]
      apply Multiplicative.toAdd.injective
      ext w
      rw [toFinsuppInt_list_prod (List.finRange L.length) y w]
      have hterm : ∀ i : Fin L.length,
          Multiplicative.toAdd (Γ.toFinsuppInt (y i)) w =
            if hwS : w ∉ S then if idx w hwS = i then
              Multiplicative.toAdd (expSumHom Γ w x) else 0 else 0 := by
        intro i
        dsimp only [y]
        rw [toFinsuppInt_list_prod]
        have hnodup : (allV.filter fun z ↦ idxOpt z == some i).Nodup :=
          (Finset.nodup_toList Finset.univ).filter _
        suffices ∀ (K : List V), K.Nodup →
            (K.map fun z ↦ Multiplicative.toAdd
              (Γ.toFinsuppInt (Γ.raagGen z ^ Multiplicative.toAdd (expSumHom Γ z x))) w).sum =
              if w ∈ K then Multiplicative.toAdd (expSumHom Γ w x) else 0 by
          have hsub := this (allV.filter fun z ↦ idxOpt z == some i) hnodup
          have hmem : w ∈ allV.filter (fun z ↦ idxOpt z == some i) ↔
              ∃ hwS : w ∉ S, idx w hwS = i := by
            simp only [allV, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
              beq_iff_eq]
            by_cases hwS : w ∉ S
            · simp [idxOpt, hwS]
            · simp [idxOpt, hwS]
          rw [hsub]
          by_cases hwS : w ∉ S
          · by_cases hidx_eq : idx w hwS = i <;> simp [hmem, hwS, hidx_eq]
          · simp [hmem, hwS]
        intro K hK
        induction K with
        | nil => simp
        | cons z K ih =>
          obtain ⟨hzK, hK'⟩ := List.nodup_cons.mp hK
          rw [List.map_cons, List.sum_cons, ih hK']
          simp only [map_zpow, toAdd_zpow, smul_eq_mul, SimpleGraph.toFinsuppInt_raagGen,
            toAdd_ofAdd, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply]
          by_cases hzw : z = w
          · subst hzw
            simp [hzK]
          · simp [hzw, Ne.symm hzw, List.mem_cons]
      have hmap_sum : ((List.finRange L.length).map
            (fun i ↦ Multiplicative.toAdd (Γ.toFinsuppInt (y i)) w)).sum =
          ∑ i : Fin L.length, Multiplicative.toAdd (Γ.toFinsuppInt (y i)) w := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by simp
      rw [hmap_sum]
      simp_rw [hterm]
      by_cases hwS : w ∉ S
      · simp [hwS, expSumHom_def]
      · have hwS' : w ∈ S := not_not.mp hwS
        have hx0 : Multiplicative.toAdd (expSumHom Γ w x) = 0 := by
          simpa using congrArg Multiplicative.toAdd (hx w hwS')
        simpa [hwS, expSumHom_def] using hx0
  · rintro ⟨y, hy, heq⟩ s hs
    have hxy := (abelianization_of_eq_iff_toFinsuppInt_eq Γ x _).mp heq
    have hcoord := congrArg (fun m : Multiplicative (V →₀ ℤ) ↦ Multiplicative.toAdd m s) hxy
    have hcoord' : Multiplicative.toAdd (expSumHom Γ s x) =
        Multiplicative.toAdd (expSumHom Γ s ((List.finRange L.length).map y).prod) := hcoord
    have hprod_one : expSumHom Γ s ((List.finRange L.length).map y).prod = 1 := by
      suffices ∀ M : List (Fin L.length), expSumHom Γ s (M.map y).prod = 1 from this _
      intro M
      induction M with
      | nil => simp
      | cons i M ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
        apply expSumHom_eq_one_of_notMem_support
        have hyi : (support (y i) : Set V) ⊆ closedStar Γ L[i.1] :=
          mem_parabolicSubgroup_iff_support_subset.mp
            ((centralizer_raagGen_eq_closedStar Γ L[i.1]).symm ▸ hy i)
        intro hsupp
        have hs_cov : s ∈ ⋃ u ∈ (closedStar Γ v)ᶜ, closedStar Γ u :=
          Set.mem_iUnion₂.mpr ⟨L[i.1], (hL _).mp (List.getElem_mem i.2), hyi hsupp⟩
        rw [← hcompl] at hs_cov
        exact hs_cov hs
    apply Multiplicative.toAdd.injective
    simpa [hprod_one] using hcoord'

/-- **PE-Definability of `R_S` in `(A(Γ), ab)`** (`\label{l: R_s2_PE_interp_in_RAAGS}`):
for any weak module `S` of a finite graph `Γ`, the binary relation `R_S` is PE-definable in
`(Γ.RightAngledArtinGroup, ab)`. -/
theorem isPEDefinableIn_relSet_weakModule {V ι : Type*} [Finite V] [Primcodable ι]
    {Γ : SimpleGraph V} (P : Group.Generators Γ.RightAngledArtinGroup ι)
    {S : Set V} (hS : IsWeakModule Γ S) :
    Set.IsPEDefinableIn P (abelianPredSpec Γ.RightAngledArtinGroup) 2
      (relSet (expSumHom Γ) S) := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := hS.1
  let L : List V := (Finset.univ.filter (fun u ↦ u ∉ closedStar Γ v)).toList
  have hL : ∀ u : V, u ∈ L ↔ u ∉ closedStar Γ v := fun u ↦ by simp [L]
  let R := abelianPredSpec Γ.RightAngledArtinGroup
  let m := L.length
  let G := Γ.RightAngledArtinGroup
  let prodWord : GroupEqWord ι :=
    ((List.finRange m).map fun i : Fin m ↦ FreeGroup.of (.inr (i.1 + 1))).prod
  let Φ_prod : GroupEqFormula ι :=
    [⟨[FreeGroup.of (.inr (m + 1)) * prodWord⁻¹], []⟩]
  let S_prod : Set (Fin (m + 2) → G) :=
    {b | b ⟨m + 1, by omega⟩ =
      ((List.finRange m).map fun i : Fin m ↦ b ⟨i.1 + 1, by omega⟩).prod}
  have hS_prod : ∀ b : Fin (m + 2) → G, b ∈ S_prod ↔
      ∃ σ : ℕ → G, (∀ i : Fin (m + 2), σ i.1 = b i) ∧ Φ_prod.Satisfies P R σ := by
    intro b
    have hprod_eval : ∀ (σ : ℕ → G),
        GroupEqWord.eval P σ prodWord =
          ((List.finRange m).map fun i : Fin m ↦ σ (i.1 + 1)).prod := fun σ ↦ by
      suffices ∀ (M : List (Fin m)),
          GroupEqWord.eval P σ ((M.map fun i : Fin m ↦ FreeGroup.of (.inr (i.1 + 1))).prod) =
            (M.map fun i : Fin m ↦ σ (i.1 + 1)).prod from this _
      intro M
      induction M with
      | nil => simp
      | cons i M ih => simp [ih]
    simp only [S_prod, Set.mem_ofPred_eq, Φ_prod, GroupEqFormula.satisfies_def,
      List.mem_singleton, exists_eq_left, GroupEqClause.satisfies_def, forall_eq,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, GroupEqWord.eval_mul,
      GroupEqWord.eval_inv, GroupEqWord.eval_of_inr, hprod_eval]
    constructor
    · intro hb
      refine ⟨fun k ↦ if hk : k < m + 2 then b ⟨k, hk⟩ else 1, fun i ↦ by simp [i.2], ?_⟩
      have hm1 : m + 1 < m + 2 := by omega
      simp only [hm1, ↓reduceDIte]
      have hmap : List.map (fun i : Fin m ↦
          if hk : i.1 + 1 < m + 2 then b ⟨i.1 + 1, hk⟩ else 1) (List.finRange m) =
          List.map (fun i : Fin m ↦ b ⟨i.1 + 1, by omega⟩) (List.finRange m) :=
        List.map_congr_left fun i _ ↦ by simp [show i.1 + 1 < m + 2 by omega]
      rw [hmap, hb, mul_inv_cancel]
    · rintro ⟨σ, hσ, hEq⟩
      have hm1 := hσ ⟨m + 1, by omega⟩
      have hmap : List.map (fun i : Fin m ↦ σ (i.1 + 1)) (List.finRange m) =
          List.map (fun i : Fin m ↦ b ⟨i.1 + 1, by omega⟩) (List.finRange m) :=
        List.map_congr_left fun i _ ↦ hσ ⟨i.1 + 1, by omega⟩
      rw [← hmap, ← hm1]
      exact eq_of_mul_inv_eq_one hEq
  let Φ_cent : Fin m → GroupEqFormula ι :=
    fun i ↦ (Set.isPEDefinableIn_centralizer P R (Γ.raagGen L[i.1])).choose
  have hΦ_cent : ∀ (i : Fin m) (a : Fin 1 → G),
      a ∈ {a : Fin 1 → G | a 0 * Γ.raagGen L[i.1] = Γ.raagGen L[i.1] * a 0} ↔
        ∃ σ : ℕ → G, (∀ j : Fin 1, σ j.1 = a j) ∧ (Φ_cent i).Satisfies P R σ :=
    fun i a ↦ (Set.isPEDefinableIn_centralizer P R (Γ.raagGen L[i.1])).choose_spec a
  let centConj : List (List ℕ × GroupEqFormula ι) :=
    (List.finRange m).map fun i : Fin m ↦ ([i.1 + 1], Φ_cent i)
  let Φ_ab := (isPEDefinableIn_abelian_eq P).choose
  have hΦ_ab : ∀ a : Fin 2 → G,
      a ∈ {a : Fin 2 → G | Group.Abelianization.of (a 0) = Group.Abelianization.of (a 1)} ↔
        ∃ σ : ℕ → G, (∀ i : Fin 2, σ i.1 = a i) ∧ Φ_ab.Satisfies P R σ :=
    fun a ↦ (isPEDefinableIn_abelian_eq P).choose_spec a
  let conjUnary : List (List ℕ × GroupEqFormula ι) :=
    ([0, m + 1], Φ_ab) :: (List.range (m + 2), Φ_prod) :: centConj
  have hUnary : Set.IsPEDefinableIn P R 1
      {a : Fin 1 → G | ∀ s ∈ S, expSumHom Γ s (a 0) = 1} := by
    refine isPEDefinableIn_exists_conjuncts P R 1 (m + 2) (by omega) conjUnary ?_ fun a ↦ ?_
    · intro p hp u hu
      simp only [conjUnary, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp_cent
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        omega
      · exact List.mem_range.mp hu
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp_cent
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        omega
    · rw [Set.mem_ofPred_eq, ker_expSumHom_weakModule_iff hS hv L hL (a 0)]
      dsimp only [conjUnary]
      simp_rw [conjSat_cons,
        conjSat_singleton_pred P R hΦ_ab [0, m + 1] rfl,
        conjSat_singleton_pred P R hS_prod (List.range (m + 2)) (List.length_range)]
      have hcent_iff : ∀ (σ : ℕ → G),
          ConjSat P R 1 σ centConj ↔
          (∀ i : Fin m, σ (i.1 + 1) ∈ Subgroup.centralizer {Γ.raagGen L[i.1]}) := by
        intro σ
        change (∀ p ∈ centConj, ∃ τ : ℕ → G,
          (∀ v < p.1.length * 1, τ v = σ (varMap 1 p.1.length p.1 0 v)) ∧
            p.2.Satisfies P R τ) ↔ _
        simp only [centConj, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff]
        refine forall_congr' fun i ↦ ?_
        rw [conjSat_singleton_pred P R (hΦ_cent i) [i.1 + 1] rfl]
        rw [Set.mem_ofPred_eq, Subgroup.mem_centralizer_singleton_iff]
        simp only [Fin.isValue, Fin.val_zero, List.getElem_cons_zero]
        exact Iff.rfl
      constructor
      · rintro ⟨y, hy, heq⟩
        let pVal : G := ((List.finRange m).map y).prod
        let σ₀ : ℕ → G := fun k ↦
          if k = 0 then a 0 else if hk : k - 1 < m then y ⟨k - 1, hk⟩ else pVal
        refine ⟨σ₀, fun i ↦ by fin_cases i; rfl, ?_, ?_, ?_⟩
        · change Group.Abelianization.of (σ₀ [0, m + 1][0]) =
          Group.Abelianization.of (σ₀ [0, m + 1][1])
          simpa [σ₀, m, pVal] using heq
        · change σ₀ ((List.range (m + 2))[m + 1]) =
            ((List.finRange m).map fun i : Fin m ↦ σ₀ ((List.range (m + 2))[i.1 + 1])).prod
          simp only [List.getElem_range]
          have hm1 : σ₀ (m + 1) = pVal := by simp [σ₀]
          rw [hm1]
          dsimp only [pVal]
          congr 1
          exact List.map_congr_left fun (i : Fin m) _ ↦ by simp [σ₀, i.isLt]
        · rw [hcent_iff σ₀]
          intro i
          have hσ_i : σ₀ (i.1 + 1) = y i := by simp [σ₀, i.isLt]
          rw [hσ_i]
          exact hy i
      · rintro ⟨σ, hσ, hab, hprod, hcent⟩
        rw [hcent_iff] at hcent
        refine ⟨fun i ↦ σ (i.1 + 1), hcent, ?_⟩
        change Group.Abelianization.of (σ [0, m + 1][0]) =
          Group.Abelianization.of (σ [0, m + 1][1]) at hab
        change σ ((List.range (m + 2))[m + 1]) =
          ((List.finRange m).map fun i : Fin m ↦ σ ((List.range (m + 2))[i.1 + 1])).prod at hprod
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab
        simp only [List.getElem_range] at hprod
        have h0 : σ 0 = a 0 := hσ 0
        rw [← h0, hab, hprod]
  obtain ⟨Φ_u, hΦ_u⟩ := hUnary
  let Φ_diff : GroupEqFormula ι :=
    [⟨[FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹ * (FreeGroup.of (.inr 2))⁻¹], []⟩]
  have hΦ_diff : ∀ a : Fin 3 → G, a ∈ {b : Fin 3 → G | b 0 * (b 1)⁻¹ = b 2} ↔
      ∃ σ : ℕ → G, (∀ i : Fin 3, σ i.1 = a i) ∧ Φ_diff.Satisfies P R σ := by
    intro a
    simp only [Set.mem_ofPred_eq, Φ_diff, GroupEqFormula.satisfies_def, List.mem_singleton,
      exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro ha
      refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      change a 0 * (a 1)⁻¹ * (a 2)⁻¹ = 1
      rw [ha, mul_inv_cancel]
    · rintro ⟨σ, hσ, hEq⟩
      rw [← hσ 0, ← hσ 1, ← hσ 2]
      exact eq_of_mul_inv_eq_one hEq
  let conjBin : List (List ℕ × GroupEqFormula ι) := [([0, 1, 2], Φ_diff), ([2], Φ_u)]
  refine isPEDefinableIn_exists_conjuncts P R 2 3 (by omega) conjBin ?_ fun a ↦ ?_
  · intro p hp u hu
    simp only [conjBin, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> omega
  · simp only [mem_relSet_iff, conjBin, conjSat_cons, conjSat_nil, and_true,
      conjSat_singleton_pred P R hΦ_diff [0, 1, 2] rfl,
      conjSat_singleton_pred P R hΦ_u [2] rfl]
    constructor
    · intro ha
      refine ⟨fun v ↦ match v with | 0 => a 0 | 1 => a 1 | _ => a 0 * (a 1)⁻¹,
        fun i ↦ by fin_cases i <;> rfl, ?_, ?_⟩
      · change a 0 * (a 1)⁻¹ = a 0 * (a 1)⁻¹; rfl
      · change ∀ s ∈ S, (expSumHom Γ s) (a 0 * (a 1)⁻¹) = 1
        intro s hs
        simp only [map_mul, map_inv]
        rw [ha s hs, mul_inv_cancel]
    · rintro ⟨σ, hσ, hdiff, hu⟩ s hs
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      change σ 0 * (σ 1)⁻¹ = σ 2 at hdiff
      change ∀ s ∈ S, (expSumHom Γ s) (σ 2) = 1 at hu
      rw [h0, h1] at hdiff
      have hs1 := hu s hs
      rw [← hdiff, map_mul, map_inv, mul_inv_eq_one] at hs1
      exact hs1

end RelSetWeakModule

/-! ### 4. Two-Modules Dichotomy and Direct-Product Decomposition (`\label{lem:two_modules}`) -/

section TwoModules

/-- **Two-Modules Lemma, Part 1** (`\label{lem:two_modules}`): if every pair of weak modules of
a finite graph `Γ` has an intersecting or adjacent pair of vertices, then the set `M` of
`starLE`-minimal vertices satisfies `A(Γ) ≃* A(Γ[M]) × A(Γ[Mᶜ])`. -/
theorem rightAngledArtinGroup_equiv_prod_minimal_of_adj {V : Type*} [Finite V]
    (Γ : SimpleGraph V)
    (hadj : ∀ S T : Set V, IsWeakModule Γ S → IsWeakModule Γ T →
      ∃ u ∈ S, ∃ v ∈ T, u = v ∨ Γ.Adj u v) :
    let M : Set V := {v : V | IsStarMinimal Γ v}
    Nonempty (Γ.RightAngledArtinGroup ≃*
      (Γ.induce M).RightAngledArtinGroup × (Γ.induce Mᶜ).RightAngledArtinGroup) := by
  classical
  intro M
  have hM_clique : Γ.IsClique M := by
    intro u hu v hv huv
    obtain ⟨S, hS, huS⟩ := exists_isWeakModule_of_isStarMinimal hu
    obtain ⟨T, hT, hvT⟩ := exists_isWeakModule_of_isStarMinimal hv
    obtain ⟨u', hu'S, v', hv'T, hrel⟩ := hadj S T hS hT
    rcases hrel with rfl | hu'v'
    · have hST : S = T := by
        by_contra hne
        exact Set.disjoint_left.mp (hS.disjoint_of_ne hT hne) hu'S hv'T
      subst hST
      exact hS.isClique huS hvT huv
    · by_cases hu_eq : u = v'
      · have hST : S = T := by
          by_contra hne
          exact Set.disjoint_left.mp (hS.disjoint_of_ne hT hne) huS (hu_eq ▸ hv'T)
        subst hST
        exact hS.isClique huS hvT huv
      · have hv'_star_u : v' ∈ closedStar Γ u := by
          rw [hS.2.2.1 u huS u' hu'S, mem_closedStar_iff]
          exact Or.inr hu'v'
        have huv' : Γ.Adj u v' := ((mem_closedStar_iff Γ u v').mp hv'_star_u).resolve_left
          (fun h ↦ hu_eq h.symm)
        have hu_star_v : u ∈ closedStar Γ v := by
          rw [hT.2.2.1 v hvT v' hv'T, mem_closedStar_iff]
          exact Or.inr huv'.symm
        exact ((mem_closedStar_iff Γ v u).mp hu_star_v).resolve_left huv |>.symm
  have hM_join : ∀ u : V, ∀ v ∈ M, u ≠ v → Γ.Adj u v := by
    intro u v hvM huv
    obtain ⟨w, hwM, hwu⟩ := exists_isStarMinimal_starLE Γ u
    have hv_w : v ∈ closedStar Γ w := by
      by_cases hvw : v = w
      · subst hvw; exact mem_closedStar_self Γ v
      · exact Or.inr (hM_clique hwM hvM (fun h ↦ hvw h.symm))
    have hv_u : v ∈ closedStar Γ u := hwu hv_w
    exact ((mem_closedStar_iff Γ u v).mp hv_u).resolve_left huv.symm
  let eEquiv : M ⊕ (Mᶜ : Set V) ≃ V := Equiv.Set.sumCompl M
  let eIso : SimpleGraph.join (Γ.induce M) (Γ.induce Mᶜ) ≃g Γ :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
        · simp [eEquiv, SimpleGraph.join_adj]
        · simp only [eEquiv, Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr,
            SimpleGraph.join_adj_inl_inr]
          exact iff_true_intro ((hM_join b a ha (fun h ↦ hb (h ▸ ha))).symm)
        · simp only [eEquiv, Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl,
            SimpleGraph.join_adj_inr_inl]
          exact iff_true_intro (hM_join a b hb (fun h ↦ ha (h ▸ hb)))
        · simp [eEquiv, SimpleGraph.join_adj] }
  exact ⟨(RightAngledArtinGroup.mapEquiv eIso.symm).trans
    (joinEquivProd (Γ.induce M) (Γ.induce Mᶜ))⟩

/-- **Counterexample to unguarded Part 2 of `\label{lem:two_modules}`**: on `Fin 1`, `A(⊥)` is
isomorphic to `Multiplicative ℤ` and does not decompose as a nontrivial direct product, yet `⊥`
has only one weak module. -/
theorem two_modules_unguarded_counterexample_fin_one :
    let Γ : SimpleGraph (Fin 1) := ⊥
    (¬ ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂),
        Nontrivial G₁ ∧ Nontrivial G₂ ∧ Nonempty (Γ.RightAngledArtinGroup ≃* G₁ × G₂)) ∧
      ¬ ∃ S T : Set (Fin 1), IsWeakModule Γ S ∧ IsWeakModule Γ T ∧ S ≠ T := by
  intro Γ
  constructor
  · rintro ⟨G₁, G₂, _, _, ⟨x₁, y₁, hxy₁⟩, ⟨x₂, y₂, hxy₂⟩, ⟨e⟩⟩
    let toInt : Γ.RightAngledArtinGroup →* Multiplicative ℤ := expSumHom Γ 0
    let ofInt : Multiplicative ℤ →* Γ.RightAngledArtinGroup :=
      { toFun := fun n ↦ Γ.raagGen 0 ^ Multiplicative.toAdd n
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [zpow_add] }
    have hleft_hom : ofInt.comp toInt = MonoidHom.id _ :=
      Γ.raag_hom_ext fun v ↦ by
        fin_cases v
        simp [ofInt, toInt]
    have hleft : ∀ g, ofInt (toInt g) = g := fun g ↦ DFunLike.congr_fun hleft_hom g
    let eInt : Multiplicative ℤ ≃* Γ.RightAngledArtinGroup :=
      MonoidHom.toMulEquiv ofInt toInt
        (MonoidHom.ext fun n ↦ by
          apply Multiplicative.toAdd.injective
          simp [ofInt, toInt])
        (MonoidHom.ext hleft)
    let f : Multiplicative ℤ ≃* G₁ × G₂ := eInt.trans e
    have hg₁_ne : x₁⁻¹ * y₁ ≠ 1 := fun h ↦ hxy₁ (inv_mul_eq_one.mp h)
    have hg₂_ne : x₂⁻¹ * y₂ ≠ 1 := fun h ↦ hxy₂ (inv_mul_eq_one.mp h)
    let a : ℤ := Multiplicative.toAdd (f.symm (x₁⁻¹ * y₁, 1))
    let b : ℤ := Multiplicative.toAdd (f.symm (1, x₂⁻¹ * y₂))
    have ha : a ≠ 0 := by
      intro h0
      have h1 : f.symm (x₁⁻¹ * y₁, 1) = 1 := Multiplicative.toAdd.injective h0
      exact hg₁_ne (congrArg Prod.fst (f.symm.injective (h1.trans (map_one f.symm).symm)))
    have hb : b ≠ 0 := by
      intro h0
      have h1 : f.symm (1, x₂⁻¹ * y₂) = 1 := Multiplicative.toAdd.injective h0
      exact hg₂_ne (congrArg Prod.snd (f.symm.injective (h1.trans (map_one f.symm).symm)))
    have hpow : (f.symm (x₁⁻¹ * y₁, 1)) ^ b = (f.symm (1, x₂⁻¹ * y₂)) ^ a := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_zpow, smul_eq_mul, a, b]
      exact mul_comm b a
    have hpow' := congrArg f hpow
    simp only [map_zpow, MulEquiv.apply_symm_apply] at hpow'
    have hfst := congrArg Prod.fst hpow'
    have hfst_pow : (x₁⁻¹ * y₁) ^ b = 1 := by
      simpa using hfst
    have hsym : f.symm ((x₁⁻¹ * y₁, (1 : G₂)) ^ b) = 1 := by
      have hpow_one : (x₁⁻¹ * y₁, (1 : G₂)) ^ b = (1, 1) := by
        ext
        · exact hfst_pow
        · simp
      rw [hpow_one]
      exact map_one f.symm
    have hzero : b * a = 0 := by
      have h1 := congrArg Multiplicative.toAdd hsym
      rw [map_zpow, toAdd_zpow, smul_eq_mul, toAdd_one] at h1
      exact h1
    exact mul_ne_zero hb ha hzero
  · rintro ⟨S, T, ⟨⟨u, huS⟩, -⟩, ⟨⟨v, hvT⟩, -⟩, hne⟩
    apply hne
    ext w
    have hwu : w = u := Subsingleton.elim w u
    have hwv : w = v := Subsingleton.elim w v
    exact ⟨fun _ ↦ hwv ▸ hvT, fun _ ↦ hwu ▸ huS⟩

/-- **Two-Modules Lemma, Repaired Part 2 & Dichotomy** (`\label{lem:two_modules}`):
for any finite graph `Γ` with non-abelian RAAG `¬ IsMulCommutative Γ.RightAngledArtinGroup`,
either `Γ` has two distinct non-adjacent weak modules `S₁, S₂`, or `M := {v | IsStarMinimal Γ v}`
is a nonempty proper subset giving a nontrivial direct-product decomposition
`A(Γ) ≃* A(Γ[M]) × A(Γ[Mᶜ])`. -/
theorem weakModules_or_join_split {V : Type*} [Finite V] (Γ : SimpleGraph V)
    (hnonab : ¬ IsMulCommutative Γ.RightAngledArtinGroup) :
    (∃ S₁ S₂ : Set V, IsWeakModule Γ S₁ ∧ IsWeakModule Γ S₂ ∧ S₁ ≠ S₂ ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) ∨
    (∃ M : Set V, M.Nonempty ∧ (Mᶜ).Nonempty ∧
      Nonempty (Γ.RightAngledArtinGroup ≃*
        (Γ.induce M).RightAngledArtinGroup × (Γ.induce Mᶜ).RightAngledArtinGroup)) := by
  by_cases hpair : ∃ S₁ S₂ : Set V, IsWeakModule Γ S₁ ∧ IsWeakModule Γ S₂ ∧ S₁ ≠ S₂ ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v
  · exact Or.inl hpair
  · refine Or.inr ⟨{v : V | IsStarMinimal Γ v}, ?_, ?_, ?_⟩
    · have hne_top : Γ ≠ ⊤ := fun htop ↦
        hnonab ((RightAngledArtinGroup.isMulCommutative_iff (Γ := Γ)).mpr htop)
      have hne_pair : ∃ u v : V, u ≠ v ∧ ¬ Γ.Adj u v := by
        by_contra h
        push Not at h
        exact hne_top (SimpleGraph.ext (funext₂ fun u v ↦ propext
          ⟨fun hadj ↦ SimpleGraph.ne_of_adj Γ hadj, fun huv ↦ h u v huv⟩))
      obtain ⟨u, _, -, -⟩ := hne_pair
      obtain ⟨v, hvmin, -⟩ := exists_isStarMinimal_starLE Γ u
      exact ⟨v, hvmin⟩
    · by_contra hMc
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hMc
      have htop : Γ = ⊤ := by
        ext u v
        simp only [top_adj]
        refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
        have huM : u ∈ ({w : V | IsStarMinimal Γ w} : Set V) := hMc ▸ Set.mem_univ u
        have hvM : v ∈ ({w : V | IsStarMinimal Γ w} : Set V) := hMc ▸ Set.mem_univ v
        obtain ⟨S, hS, huS⟩ := exists_isWeakModule_of_isStarMinimal huM
        obtain ⟨T, hT, hvT⟩ := exists_isWeakModule_of_isStarMinimal hvM
        by_cases hST : S = T
        · subst hST; exact hS.isClique huS hvT huv
        · by_contra hnadj
          apply hpair
          refine ⟨S, T, hS, hT, hST, fun a ha b hb hab ↦ ?_⟩
          have hab_mem : b ∈ closedStar Γ a := Or.inr hab
          rw [hS.2.2.1 a ha u huS] at hab_mem
          have hbu : b ≠ u := fun h ↦ by
            subst h
            exact Set.disjoint_left.mp (hS.disjoint_of_ne hT hST) huS hb
          have hub : Γ.Adj u b := ((mem_closedStar_iff Γ u b).mp hab_mem).resolve_left hbu
          have hu_star_b : u ∈ closedStar Γ b := Or.inr hub.symm
          rw [hT.2.2.1 b hb v hvT] at hu_star_b
          have huv_ne : u ≠ v := huv
          exact hnadj (((mem_closedStar_iff Γ v u).mp hu_star_b).resolve_left huv_ne |>.symm)
      exact hnonab ((RightAngledArtinGroup.isMulCommutative_iff (Γ := Γ)).mpr htop)
    · refine rightAngledArtinGroup_equiv_prod_minimal_of_adj Γ fun S T hS hT ↦ ?_
      by_cases hST : S = T
      · subst hST; obtain ⟨u, hu⟩ := hS.1; exact ⟨u, hu, u, hu, Or.inl rfl⟩
      · by_contra hno
        push Not at hno
        exact hpair ⟨S, T, hS, hT, hST, fun u hu v hv ↦ (hno u hu v hv).2⟩

universe u

/-- **Two-Modules Lemma, Repaired Part 2** (`\label{lem:two_modules}`): if `Γ` is finite,
`Γ.RightAngledArtinGroup` is non-abelian, and `Γ.RightAngledArtinGroup` does not decompose as
a direct product of two nontrivial groups, then `Γ` has two distinct non-adjacent weak modules. -/
theorem exists_two_disjoint_nonadj_weakModules_of_not_prod {V : Type u} [Finite V]
    (Γ : SimpleGraph V) (hnonab : ¬ IsMulCommutative Γ.RightAngledArtinGroup)
    (hnotprod : ¬ ∃ (G₁ G₂ : Type u) (_ : Group G₁) (_ : Group G₂),
      Nontrivial G₁ ∧ Nontrivial G₂ ∧ Nonempty (Γ.RightAngledArtinGroup ≃* G₁ × G₂)) :
    ∃ S₁ S₂ : Set V, IsWeakModule Γ S₁ ∧ IsWeakModule Γ S₂ ∧ S₁ ≠ S₂ ∧
      ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v := by
  rcases weakModules_or_join_split Γ hnonab with hpair | ⟨M, ⟨u, hu⟩, ⟨v, hv⟩, ⟨e⟩⟩
  · exact hpair
  · exfalso
    apply hnotprod
    refine ⟨(Γ.induce M).RightAngledArtinGroup, (Γ.induce Mᶜ).RightAngledArtinGroup,
      inferInstance, inferInstance, ?_, ?_, ⟨e⟩⟩
    · refine ⟨⟨(Γ.induce M).raagGen ⟨u, hu⟩, 1, fun h ↦ ?_⟩⟩
      have h1 := congrArg (fun x ↦ Multiplicative.toAdd ((Γ.induce M).toFinsuppInt x) ⟨u, hu⟩) h
      simp [SimpleGraph.toFinsuppInt_raagGen] at h1
    · refine ⟨⟨(Γ.induce Mᶜ).raagGen ⟨v, hv⟩, 1, fun h ↦ ?_⟩⟩
      have h1 := congrArg (fun x ↦ Multiplicative.toAdd ((Γ.induce Mᶜ).toFinsuppInt x) ⟨v, hv⟩) h
      simp [SimpleGraph.toFinsuppInt_raagGen] at h1

end TwoModules

end Papers.arxiv_2204_13946.RAAGs
