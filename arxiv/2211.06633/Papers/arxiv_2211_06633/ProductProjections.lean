module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasha Zusmanovich, "On the utility of
   Robinson-Amitsur ultrafilters. III", arXiv:2211.06633 (v1), https://arxiv.org/abs/2211.06633,
   DOI: https://doi.org/10.1007/s10998-021-00445-3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import Papers.arxiv_2211_06633.Defs

/-!
# Direct Product Projections, Partition Isomorphisms, and Factoring Sets

This module develops composition and isomorphism properties for the subproduct projections
`projSub` and `projSubLe`, singleton and universe subproduct isomorphisms (`piSingleton`,
`piUniv`), partition projection compatibility (`proj_comp_piPartition`), and the factoring set
`factoringSets` of an embedding `f : A ↪[L] ∀ i, B i` over an arbitrary first-order language `L`,
including its injectivity/relation-reflection characterization and upward closure, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_06633.projSubLe_comp_projSub`, `Papers.arxiv_2211_06633.projSubLe_rfl`,
  `Papers.arxiv_2211_06633.projSubLe_comp_projSubLe`: composition and identity laws for
  subproduct restriction homomorphisms $p_{\mathbb{I}, \mathbb{J}}$.
- `Papers.arxiv_2211_06633.piSingleton`, `Papers.arxiv_2211_06633.piSingleton_def`,
  `Papers.arxiv_2211_06633.piSingleton_apply`,
  `Papers.arxiv_2211_06633.piSingleton_symm_apply`,
  `Papers.arxiv_2211_06633.piSingleton_comp_projSub`,
  `Papers.arxiv_2211_06633.projSub_eq_proj_of_singleton`: singleton subproduct isomorphism and
  factorization through coordinate projections.
- `Papers.arxiv_2211_06633.piUniv`, `Papers.arxiv_2211_06633.piUniv_def`,
  `Papers.arxiv_2211_06633.piUniv_apply`, `Papers.arxiv_2211_06633.piUniv_symm_apply`,
  `Papers.arxiv_2211_06633.piUniv_symm_toHom`,
  `Papers.arxiv_2211_06633.proj_comp_piPartition`: full-subset isomorphism over `Set.univ` and
  partition projection compatibility.
- `Papers.arxiv_2211_06633.mem_factoringSets_iff_injective_and_reflects`,
  `Papers.arxiv_2211_06633.mem_factoringSets_iff_coords`,
  `Papers.arxiv_2211_06633.mem_factoringSets_iff_injective`,
  `Papers.arxiv_2211_06633.mem_factoringSets_iff_ker_eq_bot`,
  `Papers.arxiv_2211_06633.univ_mem_factoringSets`,
  `Papers.arxiv_2211_06633.not_empty_mem_factoringSets_of_nontrivial`,
  `Papers.arxiv_2211_06633.singleton_mem_factoringSets_iff`,
  `Papers.arxiv_2211_06633.mem_factoringSets_comp_piPartition_iff`,
  `Papers.arxiv_2211_06633.mem_factoringSets_projSub_iff`,
  `Papers.arxiv_2211_06633.mem_factoringSets_projSub_diff_iff`,
  `Papers.arxiv_2211_06633.isUpperSet_factoringSets`,
  `Papers.arxiv_2211_06633.mem_factoringSets_of_subset`: characterizations, reindexing invariance,
  and upward closure of $\mathscr{U}(f)$.

## Source correspondence

- Paper: P. Zusmanovich, *On the utility of Robinson--Amitsur ultrafilters. III*,
  `arXiv:2211.06633` (`main.tex`).
-  (`lines 96–133`): subproduct projections $p_{\mathbb{I}, \mathbb{J}}$ and
  product isomorphisms.
-  (`lines 137–180`): factoring sets $\mathscr{U}(f)$ and upward closure
  (`isUpperSet_factoringSets`, `mem_factoringSets_of_subset`).

## Formalization notes

- In `main.tex` (`lines 99–100, 170–172`, `arXiv:2211.06633v1`), the signature is stated to be
  arbitrary (allowing relation symbols), whereas the proof of the Lemma characterizes
  `J ∈ factoringSets f` solely by `Ker(f ∘ p_{I, J}) = Δ(A)`. Over an arbitrary first-order
  language `L`, the sharp criterion (`mem_factoringSets_iff_injective_and_reflects`) requires both
  injectivity and relation reflection (`mem_factoringSets_iff_ker_eq_bot` holds under
  `[L.IsAlgebraic]`). See `README.md` (`## Formalization Notes`) and `Witnesses.lean` for a
  compiling relational counterexample.
-/

public section

universe u v w wA w' wB

namespace Papers.arxiv_2211_06633

open FirstOrder FirstOrder.Language

/-! ### Subproduct Projections and Singleton Isomorphism -/

section SubproductProjections

section
variable {L : Language.{u, v}} {I : Type*} {B : I → Type*} [∀ i, L.Structure (B i)]

/-- Composing `projSubLe L B hJK` with `projSub L B K` recovers `projSub L B J`. -/
@[simp] theorem projSubLe_comp_projSub {J K : Set I} (hJK : J ⊆ K) :
    (projSubLe L B hJK).comp (projSub L B K) = projSub L B J := by
  ext x j; simp

/-- Restricting along the reflexive inclusion `J ⊆ J` is the identity homomorphism. -/
@[simp] theorem projSubLe_rfl (J : Set I) :
    projSubLe L B (Set.Subset.rfl : J ⊆ J) = Hom.id L (∀ j : J, B j.1) := by
  ext x j; simp

/-- Composition of relative subproduct restrictions along `J ⊆ K ⊆ M`. -/
@[simp] theorem projSubLe_comp_projSubLe {J K M : Set I} (hJK : J ⊆ K) (hKM : K ⊆ M) :
    (projSubLe L B hJK).comp (projSubLe L B hKM) = projSubLe L B (hJK.trans hKM) := by
  ext x j; simp

end

/-- Canonical `L`-isomorphism `(∀ j : ({i₀} : Set ι), C j.1) ≃[L] C i₀` identifying a
singleton subproduct with its single factor `C i₀`. -/
def piSingleton (L : Language.{u, v}) {ι : Type*} (C : ι → Type*) [∀ i, L.Structure (C i)]
    (i₀ : ι) : (∀ j : ({i₀} : Set ι), C j.1) ≃[L] C i₀ where
  toFun x := x ⟨i₀, Set.mem_singleton i₀⟩
  invFun c j := (Set.mem_singleton_iff.mp j.2).symm ▸ c
  left_inv _ := funext fun ⟨_, hj⟩ ↦ by obtain rfl : _ = i₀ := Set.mem_singleton_iff.mp hj; rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := ⟨fun h ⟨_, hj⟩ ↦ by
      obtain rfl : _ = i₀ := Set.mem_singleton_iff.mp hj; exact h,
    fun h ↦ h ⟨i₀, Set.mem_singleton i₀⟩⟩

/-- Underlying equivalence of the singleton subproduct isomorphism `piSingleton`. -/
theorem piSingleton_def (L : Language.{u, v}) {ι : Type*} (C : ι → Type*)
    [∀ i, L.Structure (C i)] (i₀ : ι) :
    (piSingleton L C i₀).toEquiv =
      ⟨fun x ↦ x ⟨i₀, Set.mem_singleton i₀⟩, fun c j ↦ (Set.mem_singleton_iff.mp j.2).symm ▸ c,
        fun _ ↦ funext fun ⟨_, hj⟩ ↦ by obtain rfl : _ = i₀ := Set.mem_singleton_iff.mp hj; rfl,
        fun _ ↦ rfl⟩ := by rfl

section
variable {L : Language.{u, v}} {ι : Type*} {C : ι → Type*} [∀ i, L.Structure (C i)]

/-- Forward evaluation of `piSingleton L C i₀` at the unique index `⟨i₀, _⟩`. -/
@[simp] theorem piSingleton_apply (i₀ : ι) (x : ∀ j : ({i₀} : Set ι), C j.1) :
    piSingleton L C i₀ x = x ⟨i₀, Set.mem_singleton i₀⟩ := by rfl

/-- Inverse evaluation of `piSingleton L C i₀` on `c : C i₀` at `j : ({i₀} : Set ι)`. -/
@[simp] theorem piSingleton_symm_apply (i₀ : ι) (c : C i₀) (j : ({i₀} : Set ι)) :
    (piSingleton L C i₀).symm c j = (Set.mem_singleton_iff.mp j.2).symm ▸ c := by rfl

end

section
variable {L : Language.{u, v}} {I : Type*} {B : I → Type*} [∀ i, L.Structure (B i)]

/-- Post-composing `projSub L B {i₀}` with `piSingleton L B i₀` recovers `Hom.proj`. -/
@[simp] theorem piSingleton_comp_projSub (i₀ : I) :
    (piSingleton L B i₀).toHom.comp (projSub L B {i₀}) = Hom.proj L B i₀ := by
  ext x; simp

/-- Singleton subproduct restriction `projSub L B {i₀}` factors through `Hom.proj L B i₀` via
`(piSingleton L B i₀).symm`. -/
theorem projSub_eq_proj_of_singleton (i₀ : I) :
    projSub L B {i₀} = (piSingleton L B i₀).symm.toHom.comp (Hom.proj L B i₀) := by
  ext x ⟨j, hj⟩; obtain rfl : j = i₀ := Set.mem_singleton_iff.mp hj; simp

end

end SubproductProjections

/-! ### Full-Subset and Partition Projection Compatibility -/

section ProductIsomorphisms

/-- Canonical `L`-isomorphism `(∀ j : (Set.univ : Set I), B j.1) ≃[L] (∀ i, B i)` identifying
the full subproduct over `Set.univ` with the direct product `∀ i, B i`. -/
def piUniv (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)] :
    (∀ j : (Set.univ : Set I), B j.1) ≃[L] (∀ i, B i) where
  toFun x i := x ⟨i, Set.mem_univ i⟩
  invFun x j := x j.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := ⟨fun h j ↦ h j.1, fun h i ↦ h ⟨i, Set.mem_univ i⟩⟩

/-- Definitional unfolding of `piUniv`. -/
theorem piUniv_def (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)] :
    (piUniv L B).toEquiv =
      ⟨fun x i ↦ x ⟨i, Set.mem_univ i⟩, fun x j ↦ x j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

section
variable {L : Language.{u, v}} {I : Type*} {B : I → Type*} [∀ i, L.Structure (B i)]

/-- Forward evaluation of `piUniv L B` at index `i : I`. -/
@[simp] theorem piUniv_apply (x : ∀ j : (Set.univ : Set I), B j.1) (i : I) :
    piUniv L B x i = x ⟨i, Set.mem_univ i⟩ := by rfl

/-- Inverse evaluation of `piUniv L B` at `j : (Set.univ : Set I)`. -/
@[simp] theorem piUniv_symm_apply (x : ∀ i, B i) (j : (Set.univ : Set I)) :
    (piUniv L B).symm x j = x j.1 := by rfl

/-- The underlying `L`-homomorphism of `(piUniv L B).symm` is `projSub L B Set.univ`. -/
theorem piUniv_symm_toHom : (piUniv L B).symm.toHom = projSub L B Set.univ :=
  Hom.ext fun x ↦ funext fun j ↦ by simp

end

/-- Post-composing `piPartition L B hdisj hcov` with the `j₀`-th product projection yields
the subproduct restriction `projSub L B (P j₀)`. -/
@[simp] theorem proj_comp_piPartition {L : Language.{u, v}} {I ι : Type*} {B : I → Type*}
    [∀ i, L.Structure (B i)] {P : ι → Set I} {hdisj : Pairwise (Function.onFun Disjoint P)}
    {hcov : (⋃ j, P j) = Set.univ} (j₀ : ι) :
    (Hom.proj L (fun j : ι ↦ ∀ p : P j, B p.1) j₀).comp
        (piPartition L B hdisj hcov).toHom =
      projSub L B (P j₀) := by
  ext x p; simp

end ProductIsomorphisms

/-! ### Factoring Sets of an Embedding into a Direct Product -/

section FactoringSets

variable {L : Language.{u, v}} {A : Type wA} {I : Type w'} {B : I → Type wB}
  [L.Structure A] [∀ i, L.Structure (B i)]

/-- For an arbitrary first-order language `L`, `J ∈ factoringSets f` if and only if
`(projSub L B J).comp f.toHom` is injective and reflects all relation symbols of `L`. -/
theorem mem_factoringSets_iff_injective_and_reflects {f : A ↪[L] ∀ i, B i} {J : Set I} :
    J ∈ factoringSets f ↔
      Function.Injective ((projSub L B J).comp f.toHom) ∧
        ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → A),
          Structure.RelMap r (((projSub L B J).comp f.toHom) ∘ x) → Structure.RelMap r x := by
  rw [mem_factoringSets_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨fJ, hfJ⟩
    have hcoe : ⇑((projSub L B J).comp f.toHom) = ⇑fJ := congrArg DFunLike.coe hfJ.symm
    rw [hcoe]
    exact ⟨fJ.injective, fun r x hr ↦ (fJ.map_rel r x).mp hr⟩
  · rintro ⟨hinj, hrel⟩
    let g : A →[L] ∀ j : J, B j.1 := (projSub L B J).comp f.toHom
    exact ⟨⟨⟨g, hinj⟩, g.map_fun', fun {n} r x ↦ ⟨hrel r x, g.map_rel r x⟩⟩, rfl⟩

/-- Coordinatewise characterization of `factoringSets f`: `J ∈ factoringSets f` iff `f` separates
distinct points of `A` on `J` and reflects every relation symbol of `L` on `J`. -/
theorem mem_factoringSets_iff_coords {f : A ↪[L] ∀ i, B i} {J : Set I} :
    J ∈ factoringSets f ↔
      (∀ a₁ a₂ : A, (∀ j ∈ J, f a₁ j = f a₂ j) → a₁ = a₂) ∧
        ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → A),
          (∀ j ∈ J, Structure.RelMap r fun k ↦ f (x k) j) → Structure.RelMap r x := by
  rw [mem_factoringSets_iff_injective_and_reflects]
  refine and_congr ?_ ?_
  · refine ⟨fun hinj a₁ a₂ h ↦ hinj (funext fun j ↦ ?_),
      fun h a₁ a₂ hfa ↦ h a₁ a₂ fun j hj ↦ ?_⟩
    · simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using h j.1 j.2
    · simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
        congr_fun hfa ⟨j, hj⟩
  · refine ⟨fun h n r x hr ↦ h r x ((pi_relMap r _).mpr fun j ↦ ?_),
      fun h n r x hr ↦ h r x fun j hj ↦ ?_⟩
    · simpa only [Function.comp_apply, Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
        hr j.1 j.2
    · simpa only [Function.comp_apply, Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
        (pi_relMap r _).mp hr ⟨j, hj⟩

/-- In an algebraic language `L`, `J ∈ factoringSets f` iff `(projSub L B J).comp f.toHom`
is injective. -/
theorem mem_factoringSets_iff_injective [L.IsAlgebraic] {f : A ↪[L] ∀ i, B i} {J : Set I} :
    J ∈ factoringSets f ↔ Function.Injective ((projSub L B J).comp f.toHom) := by
  rw [mem_factoringSets_iff_injective_and_reflects]
  exact ⟨And.left, fun h ↦ ⟨h, fun {_} r ↦ isEmptyElim r⟩⟩

/-- In an algebraic language `L`, `J ∈ factoringSets f` iff the kernel congruence of
`(projSub L B J).comp f.toHom` is `⊥`. -/
theorem mem_factoringSets_iff_ker_eq_bot [L.IsAlgebraic] {f : A ↪[L] ∀ i, B i} {J : Set I} :
    J ∈ factoringSets f ↔ Congruence.ker ((projSub L B J).comp f.toHom) = ⊥ := by
  rw [mem_factoringSets_iff_injective, Congruence.ker_eq_bot_iff]

/-- The full index set `Set.univ` always lies in `factoringSets f`. -/
theorem univ_mem_factoringSets (f : A ↪[L] ∀ i, B i) : Set.univ ∈ factoringSets f := by
  rw [mem_factoringSets_iff]
  exact ⟨(piUniv L B).symm.toEmbedding.comp f,
    by rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, piUniv_symm_toHom]⟩

/-- If `A` is nontrivial, the empty set `∅` cannot belong to `factoringSets f`. -/
theorem not_empty_mem_factoringSets_of_nontrivial [Nontrivial A] (f : A ↪[L] ∀ i, B i) :
    (∅ : Set I) ∉ factoringSets f := by
  rw [mem_factoringSets_iff]
  rintro ⟨f₀, _⟩
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
  exact hne (f₀.injective (funext fun j ↦ False.elim j.2))

/-- A singleton `{i₀}` lies in `factoringSets f` iff `f` factors through the coordinate projection
`Hom.proj L B i₀` via an `L`-embedding `A ↪[L] B i₀`. -/
theorem singleton_mem_factoringSets_iff {f : A ↪[L] ∀ i, B i} {i₀ : I} :
    ({i₀} : Set I) ∈ factoringSets f ↔
      ∃ f₀ : A ↪[L] B i₀, f₀.toHom = (Hom.proj L B i₀).comp f.toHom := by
  rw [mem_factoringSets_iff]
  refine ⟨fun ⟨fJ, hfJ⟩ ↦ ?_, fun ⟨f₀, hf₀⟩ ↦ ?_⟩
  · refine ⟨(piSingleton L B i₀).toEmbedding.comp fJ, ?_⟩
    rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, hfJ, ← Hom.comp_assoc,
      piSingleton_comp_projSub]
  · refine ⟨(piSingleton L B i₀).symm.toEmbedding.comp f₀, ?_⟩
    rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, hf₀, ← Hom.comp_assoc,
      projSub_eq_proj_of_singleton]

/-- For a partition `P : ι → Set I`, `{j₀}` lies in the factoring sets of the partitioned
embedding `(piPartition L B hdisj hcov).toEmbedding.comp f` iff `P j₀ ∈ factoringSets f`. -/
theorem mem_factoringSets_comp_piPartition_iff {ι : Type*} {f : A ↪[L] ∀ i, B i}
    {P : ι → Set I} {hdisj : Pairwise (Function.onFun Disjoint P)}
    {hcov : (⋃ j, P j) = Set.univ} {j₀ : ι} :
    ({j₀} : Set ι) ∈ factoringSets ((piPartition L B hdisj hcov).toEmbedding.comp f) ↔
      P j₀ ∈ factoringSets f := by
  rw [singleton_mem_factoringSets_iff, Embedding.comp_toHom, Equiv.toEmbedding_toHom,
    ← Hom.comp_assoc, proj_comp_piPartition, mem_factoringSets_iff]

/-- Restriction of factoring sets to a subproduct embedding `f₀ : A ↪[L] ∀ j : J₀, B j.1` with
`f₀.toHom = (projSub L B J₀).comp f.toHom`: `K ∈ factoringSets f₀` iff
`(Subtype.val '' K) ∈ factoringSets f`. -/
theorem mem_factoringSets_projSub_iff {f : A ↪[L] ∀ i, B i} {J₀ : Set I}
    {f₀ : A ↪[L] ∀ j : J₀, B j.1} (hf₀ : f₀.toHom = (projSub L B J₀).comp f.toHom)
    {K : Set J₀} : K ∈ factoringSets f₀ ↔ (Subtype.val '' K) ∈ factoringSets f := by
  have hf₀_apply (a : A) (j : J₀) : f₀ a j = f a j.1 := by
    simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
      congr_fun (DFunLike.congr_fun hf₀ a) j
  rw [mem_factoringSets_iff_coords, mem_factoringSets_iff_coords]
  refine and_congr
    ⟨fun h a₁ a₂ ha ↦ h a₁ a₂ fun j hj ↦ by rw [hf₀_apply, hf₀_apply]; exact ha j.1 ⟨j, hj, rfl⟩,
     fun h a₁ a₂ ha ↦ h a₁ a₂ (Set.forall_mem_image.mpr fun j hj ↦ by
       rw [← hf₀_apply, ← hf₀_apply]; exact ha j hj)⟩
    ⟨fun h n r x hx ↦ h r x fun j hj ↦ by simpa only [hf₀_apply] using hx j.1 ⟨j, hj, rfl⟩,
     fun h n r x hx ↦ h r x (Set.forall_mem_image.mpr fun j hj ↦ by
       simpa only [← hf₀_apply] using hx j hj)⟩

/-- Complement form of `mem_factoringSets_projSub_iff`: `Kᶜ ∈ factoringSets f₀` if and only if
`(J₀ \ Subtype.val '' K) ∈ factoringSets f`. -/
theorem mem_factoringSets_projSub_diff_iff {f : A ↪[L] ∀ i, B i} {J₀ : Set I}
    {f₀ : A ↪[L] ∀ j : J₀, B j.1} (hf₀ : f₀.toHom = (projSub L B J₀).comp f.toHom)
    {K : Set J₀} : Kᶜ ∈ factoringSets f₀ ↔ (J₀ \ (Subtype.val '' K)) ∈ factoringSets f := by
  have himg : (Subtype.val '' (Kᶜ : Set J₀)) = J₀ \ (Subtype.val '' K) := by
    ext i; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hi, hni⟩ ↦ ⟨hi, fun ⟨_, hj⟩ ↦ hni hj⟩, fun ⟨hi, hni⟩ ↦ ⟨hi, fun hj ↦ hni ⟨hi, hj⟩⟩⟩
  rw [mem_factoringSets_projSub_iff hf₀, himg]

/-- **Upward closure of factoring sets**: for any embedding `f : A ↪[L] ∀ i, B i`, `factoringSets f`
is an upper set in `Set I`. -/
theorem isUpperSet_factoringSets (f : A ↪[L] ∀ i, B i) : IsUpperSet (factoringSets f) := by
  intro J K hJK hJ; rw [mem_factoringSets_iff_coords] at hJ ⊢
  exact ⟨fun a₁ a₂ ha ↦ hJ.1 a₁ a₂ fun j hj ↦ ha j (hJK hj),
    fun r x hx ↦ hJ.2 r x fun j hj ↦ hx j (hJK hj)⟩

/-- If `J ∈ factoringSets f` and `J ⊆ K`, then `K ∈ factoringSets f`. -/
theorem mem_factoringSets_of_subset {f : A ↪[L] ∀ i, B i} {J K : Set I}
    (hJ : J ∈ factoringSets f) (hJK : J ⊆ K) : K ∈ factoringSets f :=
  isUpperSet_factoringSets f hJK hJ

end FactoringSets

end Papers.arxiv_2211_06633
