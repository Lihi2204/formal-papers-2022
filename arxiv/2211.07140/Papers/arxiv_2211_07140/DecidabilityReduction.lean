module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingReduction
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.RE
public import PaperLib.Computability.EffectiveAlgebra.Basic
public import PaperLib.Computability.EffectiveAlgebra.Congruence

/-!
# Algorithmic Decidability Reduction (Corollary 1.3)

Formalizes Corollary 1.3 of Meyerovitch,
Sanadhya, and Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.HasTiling`, `Papers.arxiv_2211_07140.HasTilingList`:
  tiling existence predicate $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$ on
  $k$-tuples of finite subsets (and list-encoded finite subsets) of $\Gamma$.
- `Papers.arxiv_2211_07140.tile_nonempty_iff_reducedTile_nonempty`: equivalence between tiling
  existence in $\Gamma$ and tiling existence in $\mathbb{Z}^d$ for the reduced tiles
  $\tilde F_1, \dots, \tilde F_k$.
- `Papers.arxiv_2211_07140.computableSection_isFundamentalDomain`: the image `Set.range s` of
  any right inverse $s : \Gamma \to M$ of a surjective homomorphism $\pi : M \to+ \Gamma$ is a
  fundamental domain for $\ker(\pi)$.
- `Papers.arxiv_2211_07140.manyOneReducible_hasTilingList_of_computable_section`,
  `Papers.arxiv_2211_07140.computablePred_hasTilingList_of_computable_section`,
  `computablePred_hasTilingList_of_computable`: **Corollary 1.3**, proving many-one reducibility
  `HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k` and algorithmic decidability transfer
  (`ComputablePred`).
- `Papers.arxiv_2211_07140.computablePred_hasTilingList_prod_zmod_uniform`,
  `Papers.arxiv_2211_07140.computablePred_hasTilingList_prod_zmod`: specializations of
  Corollary 1.3 to $\Gamma = \mathbb{Z}^{d-m} \times (\mathbb{Z}/N_0\mathbb{Z})^m$ and
  $\Gamma = \mathbb{Z}^{d-m} \times \prod_{i=1}^m \mathbb{Z}/M_i\mathbb{Z}$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 192–194, proof lines 440–442):
    `HasTiling`, `HasTilingList`, `manyOneReducible_hasTilingList_of_computable_section`,
    `computablePred_hasTilingList_of_computable_section`,
    `computablePred_hasTilingList_of_computable`, `computablePred_hasTilingList_prod_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Tiling Existence Predicate and Equivalence Under Reduction -/

section TilingExistence

/-- Existence of a translational tiling of $\Gamma$ by a $k$-tuple $(F_1, \dots, F_k)$ of finite
subsets: $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$. -/
def HasTiling (Γ : Type*) [AddCommGroup Γ] (k : ℕ) (F : Fin k → Finset Γ) : Prop :=
  (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty

theorem hasTiling_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) :
    HasTiling Γ k F ↔ (Tile (fun j ↦ (F j : Set Γ)) Set.univ).Nonempty :=
  Iff.rfl

/-- List-encoded version of `HasTiling` for effective inputs `L : Fin k → List Γ` over any
`Primcodable` abelian group $\Gamma$. -/
def HasTilingList (Γ : Type*) [AddCommGroup Γ] [DecidableEq Γ] (k : ℕ)
    (L : Fin k → List Γ) : Prop :=
  HasTiling Γ k (fun j ↦ (L j).toFinset)

theorem hasTilingList_def {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {k : ℕ}
    (L : Fin k → List Γ) :
    HasTilingList Γ k L ↔ HasTiling Γ k (fun j ↦ (L j).toFinset) :=
  Iff.rfl

/-- For any $k$-tuple $(F_1, \dots, F_k)$ of finite subsets of $\Gamma$ with $0 \in F_j$ for all
$j$, $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$ if and only if
$\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d) \neq \emptyset$. -/
theorem tile_nonempty_iff_reducedTile_nonempty {d k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    {N : ℕ} {T_tuple : Fin (2 * k) → Finset (Fin d → ℤ)}
    (hT0 : ∀ l : Fin (2 * k), (0 : Fin d → ℤ) ∈ T_tuple l)
    (hred : ∀ F : Fin k → Finset Γ, (∀ j : Fin k, (0 : Γ) ∈ F j) →
      TileZero (fun j ↦ (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ =
        (fun A ↦ scaleTuple N (preimageTuple π A)) ''
          TileZero (fun j ↦ (F j : Set Γ)) Set.univ)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) :
    HasTiling Γ k F ↔ HasTiling (Fin d → ℤ) k (reducedTile π hsurj hD N T_tuple F) := by
  have h0_tilde : ∀ j : Fin k, (0 : Fin d → ℤ) ∈
      (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ)) := by
    intro j; rw [coe_reducedTile]; exact Or.inr (hT0 ⟨k + j.1, by omega⟩)
  constructor
  · rintro ⟨A, hA⟩
    have h0_mem : (0 : Γ) ∈ ⋃ j : Fin k, (F j : Set Γ) + A j :=
      (mem_tile_iff.mp hA).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨j₀, rfl⟩, f, hf, a, ha, hfa⟩ := h0_mem
    have hA_zero : (fun j : Fin k ↦ (-a) +ᵥ A j) ∈
        TileZero (fun j ↦ (F j : Set Γ)) Set.univ := by
      rw [mem_tileZero_iff_of_zero_mem h0]
      refine ⟨Tile.vadd_univ hA (-a), Set.mem_iUnion.mpr ⟨j₀, ?_⟩⟩
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨a, ha, neg_add_cancel a⟩
    have htilde_mem : scaleTuple N (preimageTuple π (fun j ↦ (-a) +ᵥ A j)) ∈
        TileZero (fun j ↦
          (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ := by
      rw [hred F h0]
      exact Set.mem_image_of_mem _ hA_zero
    exact ⟨_, (mem_tileZero_iff_of_zero_mem h0_tilde).mp htilde_mem |>.1⟩
  · rintro ⟨A_tilde, hA_tilde⟩
    have h0_mem : (0 : Fin d → ℤ) ∈ ⋃ j : Fin k,
        (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ)) + A_tilde j :=
      (mem_tile_iff.mp hA_tilde).2.2 ▸ Set.mem_univ 0
    obtain ⟨_, ⟨j₀, rfl⟩, _, _, v, hv, _⟩ := h0_mem
    have hA_tilde_zero : (fun j : Fin k ↦ (-v) +ᵥ A_tilde j) ∈
        TileZero (fun j ↦
          (reducedTile π hsurj hD N T_tuple F j : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tileZero_iff_of_zero_mem h0_tilde]
      refine ⟨Tile.vadd_univ hA_tilde (-v), Set.mem_iUnion.mpr ⟨j₀, ?_⟩⟩
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨v, hv, neg_add_cancel v⟩
    rw [hred F h0] at hA_tilde_zero
    obtain ⟨A, hA, _⟩ := hA_tilde_zero
    exact ⟨A, (mem_tileZero_iff_of_zero_mem h0).mp hA |>.1⟩

/-- Translating each tile $F_j$ by a vector $c_j$ preserves tiling existence (`HasTiling`). -/
theorem hasTiling_shift_iff {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (c : Fin k → Γ) :
    HasTiling Γ k (fun j ↦ (F j).image (fun x ↦ x - c j)) ↔ HasTiling Γ k F := by
  have hcoe : ∀ j : Fin k,
      ((F j).image (fun x ↦ x - c j) : Set Γ) = (-c j) +ᵥ (F j : Set Γ) := by
    intro j; ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_neg_add]⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_neg_add]⟩⟩
  constructor <;> rintro ⟨A, hA⟩
  · refine ⟨fun j ↦ (-c j) +ᵥ A j, ?_⟩
    have hv := (vadd_mem_tile_iff (fun j ↦ c j)).mpr
      (by simpa only [hcoe] using hA :
        A ∈ Tile (fun j ↦ (-c j) +ᵥ (F j : Set Γ)) Set.univ)
    simpa only [vadd_vadd, add_neg_cancel, zero_vadd] using hv
  · refine ⟨fun j ↦ c j +ᵥ A j, ?_⟩
    have hv := (vadd_mem_tile_iff (fun j ↦ -c j)).mpr hA
    simpa only [hcoe, neg_neg] using hv

/-- Restricting a $k$-tuple of finite tiles to its nonempty components preserves tiling existence.
-/
theorem hasTiling_equiv_of_empty {Γ : Type*} [AddCommGroup Γ] {k m : ℕ}
    {F : Fin k → Finset Γ} {S_ne : Finset (Fin k)}
    (hS : ∀ j : Fin k, j ∈ S_ne ↔ (F j).Nonempty) (e : Fin m ≃ S_ne) :
    HasTiling Γ k F ↔ HasTiling Γ m (fun i ↦ F (e i).1) := by
  constructor
  · rintro ⟨A, hA⟩
    rw [mem_tile_iff] at hA
    refine ⟨fun i ↦ A (e i).1, ?_⟩
    rw [mem_tile_iff]
    refine ⟨fun i ↦ hA.1 (e i).1, fun i₁ i₂ h12 ↦
      hA.2.1 (fun heq ↦ h12 (e.injective (Subtype.ext heq))), ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ ⋃ j : Fin k, (F j : Set Γ) + A j := hA.2.2 ▸ Set.mem_univ x
    obtain ⟨_, ⟨j, rfl⟩, f, hf, a, ha, rfl⟩ := hx
    have hjS : j ∈ S_ne := (hS j).mpr ⟨f, hf⟩
    refine ⟨e.symm ⟨j, hjS⟩, ?_⟩
    have hej : (e (e.symm ⟨j, hjS⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
    rw [hej]
    exact ⟨f, hf, a, ha, rfl⟩
  · rintro ⟨A_sub, hA_sub⟩
    classical
    rw [mem_tile_iff] at hA_sub
    refine ⟨fun j ↦ if hj : j ∈ S_ne then A_sub (e.symm ⟨j, hj⟩) else ∅, ?_⟩
    rw [mem_tile_iff]
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hj12 ↦ ?_, ?_⟩
    · split_ifs with hj
      · have h1 := hA_sub.1 (e.symm ⟨j, hj⟩)
        have hej : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
        dsimp only at h1
        rwa [hej] at h1
      · have hFj : F j = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hne ↦ hj ((hS j).mpr hne))
        rw [hFj, Finset.coe_empty, Set.empty_add]
        exact isDirectSum_empty_left _
    · rw [Function.onFun]
      split_ifs with hj₁ hj₂
      · have h2 := hA_sub.2.1 (i := e.symm ⟨j₁, hj₁⟩) (j := e.symm ⟨j₂, hj₂⟩)
          (fun heq ↦ hj12 (congrArg Subtype.val (e.symm.injective heq)))
        dsimp only [Function.onFun] at h2
        have hej₁ : (e (e.symm ⟨j₁, hj₁⟩)).1 = j₁ := congrArg Subtype.val (e.apply_symm_apply _)
        have hej₂ : (e (e.symm ⟨j₂, hj₂⟩)).1 = j₂ := congrArg Subtype.val (e.apply_symm_apply _)
        rwa [hej₁, hej₂] at h2
      · have hFj₂ : F j₂ = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (fun hne ↦ hj₂ ((hS j₂).mpr hne))
        simp [hFj₂]
      · have hFj₁ : F j₁ = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (fun hne ↦ hj₁ ((hS j₁).mpr hne))
        simp [hFj₁]
      · have hFj₁ : F j₁ = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp (fun hne ↦ hj₁ ((hS j₁).mpr hne))
        simp [hFj₁]
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ i : Fin m, (F (e i).1 : Set Γ) + A_sub i :=
        hA_sub.2.2 ▸ Set.mem_univ x
      obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := hx
      refine ⟨(e i).1, ?_⟩
      simp only [(e i).2, ↓reduceDIte, e.symm_apply_apply]
      exact hxi

end TilingExistence

/-! ### Algorithmic Decidability Reduction (Corollary 1.3) -/

section AlgorithmicDecidability

/-- Any right inverse $s : \Gamma \to M$ of a surjective group homomorphism $\pi : M \to+ \Gamma$
has image `Set.range s` forming a fundamental domain for $\ker(\pi)$. -/
theorem computableSection_isFundamentalDomain {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    (π : M →+ Γ) (s : Γ → M) (hs : ∀ g : Γ, π (s g) = g) :
    IsFundamentalDomain (Set.range s) π.ker := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨g₁, rfl⟩ l₁ hl₁ _ ⟨g₂, rfl⟩ l₂ hl₂ heq
    have hg : g₁ = g₂ := by
      calc g₁ = π (s g₁) := (hs g₁).symm
        _ = π (s g₁) + π l₁ := by rw [AddMonoidHom.mem_ker.mp hl₁, add_zero]
        _ = π (s g₁ + l₁) := (map_add π _ _).symm
        _ = π (s g₂ + l₂) := by rw [heq]
        _ = π (s g₂) + π l₂ := map_add π _ _
        _ = π (s g₂) := by rw [AddMonoidHom.mem_ker.mp hl₂, add_zero]
        _ = g₂ := hs g₂
    subst hg
    exact ⟨rfl, add_left_cancel heq⟩
  · intro m _
    refine ⟨s (π m), ⟨π m, rfl⟩, m - s (π m), ?_, ?_⟩
    · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, hs (π m), sub_self]
    · exact add_sub_cancel (s (π m)) m

/-- On `D = Set.range s`, the coset lift `cosetLiftFinset` coincides with `S.image s`. -/
theorem cosetLiftFinset_range_eq_image {M Γ : Type*} [AddCommGroup M] [AddCommGroup Γ]
    [DecidableEq M] (π : M →+ Γ) (hsurj : Surjective π)
    (s : Γ → M) (hs : ∀ g : Γ, π (s g) = g) (S : Finset Γ) :
    cosetLiftFinset π hsurj (computableSection_isFundamentalDomain π s hs) S = S.image s := by
  ext x
  rw [mem_cosetLiftFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    have hmem : s g ∈ Set.range s := ⟨g, rfl⟩
    have heq := cosetRep_eq_of_mem_domain π hsurj
      (computableSection_isFundamentalDomain π s hs) hmem
    rw [hs g] at heq
    exact heq.symm
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    have hmem : s g ∈ Set.range s := ⟨g, rfl⟩
    have heq := cosetRep_eq_of_mem_domain π hsurj
      (computableSection_isFundamentalDomain π s hs) hmem
    rwa [hs g] at heq

private lemma computable_fin_curry {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} :
    Computable f ↔ ∀ i : Fin n, Computable (fun a ↦ f a i) := by
  constructor
  · intro hf i
    exact Primrec.fin_app.to_comp.comp hf (Computable.const i)
  · intro hf
    have hvec := Computable.vector_ofFn hf
    have hget : Computable (fun v : List.Vector σ n ↦ v.get) := Primrec.vector_get'.to_comp
    exact (hget.comp hvec).of_eq fun a ↦ by ext i; simp

private lemma computable_fin_int_add (d : ℕ) :
    Computable₂ ((· + ·) : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ)) := by
  rw [Computable₂, computable_fin_curry]
  intro i
  have hi₁ : Computable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ p.1 i) :=
    Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i)
  have hi₂ : Computable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ p.2 i) :=
    Primrec.fin_app.to_comp.comp Computable.snd (Computable.const i)
  exact Computable.add hi₁ hi₂

private lemma computable_fin_int_zsmul (d : ℕ) (c : ℤ) :
    Computable (fun v : Fin d → ℤ ↦ c • v) := by
  rw [computable_fin_curry]
  intro i
  have hi : Computable (fun v : Fin d → ℤ ↦ v i) :=
    Primrec.fin_app.to_comp.comp Computable.id (Computable.const i)
  exact Computable.zsmul (Computable.const c) hi

private lemma computable_list_filterMap {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → β → Option σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).filterMap (g a) := by
  let foldStep : Option σ → List σ → List σ := fun o acc ↦ Option.casesOn o acc (· :: acc)
  have hstep : Computable₂ foldStep :=
    Computable.option_casesOn Computable.fst Computable.snd
      (Computable.list_cons.comp Computable.snd (Computable.snd.comp Computable.fst))
  have hfold : Computable (fun l : List (Option σ) ↦ l.foldr foldStep []) :=
    Computable.list_foldr hstep []
  refine (hfold.comp (Computable.list_map hf hg)).of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons, List.filterMap_cons]
    cases g a b <;> simp [foldStep, ih]

private lemma computable_list_flatten {σ : Type*} [Primcodable σ] :
    Computable (@List.flatten σ) := by
  refine (Computable.list_foldr Computable.list_append []).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatten_cons, ih]

private lemma computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → β → List σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).flatMap (g a) := by
  refine (computable_list_flatten.comp (Computable.list_map hf hg)).of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih => simp [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private lemma computable_fin_branch {α β : Type*} [Primcodable α] [Primcodable β]
    {M : ℕ} (hM : 0 < M) (tag : α → Fin M) (htag : Computable tag)
    (f : Fin M → α → β) (hf : ∀ i : Fin M, Computable (f i)) :
    Computable (fun a ↦ f (tag a) a) := by
  let lfn : α → List β := fun a ↦ List.ofFn fun i : Fin M ↦ f i a
  have hlfn : Computable lfn := Computable.list_ofFn hf
  have hval : Computable (fun a ↦ (tag a).1) := Primrec.fin_val.to_comp.comp htag
  have hopt : Computable (fun a ↦ (lfn a)[(tag a).1]?) :=
    Computable.list_getElem?.comp hlfn hval
  have hget : Computable (fun a ↦ ((lfn a)[(tag a).1]?).getD (f ⟨0, hM⟩ a)) :=
    Computable.option_getD hopt (hf ⟨0, hM⟩)
  refine hget.of_eq fun a ↦ ?_
  simp [lfn]

private lemma list_sumset_toFinset {M : Type*} [AddCommGroup M] [DecidableEq M]
    (l₁ l₂ : List M) :
    (l₁.flatMap fun a ↦ l₂.map fun b ↦ a + b).toFinset = l₁.toFinset + l₂.toFinset := by
  ext x
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_add]

private lemma manyOneReducible_hasTilingList_of_computable_sub {d k : ℕ} {Γ : Type*}
    [Primcodable Γ] [AddCommGroup Γ] [DecidableEq Γ]
    (hsub : Computable₂ ((· - ·) : Γ → Γ → Γ))
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    (s : Γ → Fin d → ℤ) (hs_comp : Computable s) (hs : ∀ g : Γ, π (s g) = g) :
    HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k := by
  classical
  let hD : IsFundamentalDomain (Set.range s) π.ker :=
    computableSection_isFundamentalDomain π s hs
  let BoolTag := Fin k → Bool
  let M : ℕ := Fintype.card BoolTag
  have hM_pos : 0 < M := by
    have hcard : M = 2 ^ k := by simp [M, BoolTag]
    rw [hcard]; exact pow_pos (by omega) k
  let eTag : BoolTag ≃ Fin M := Fintype.equivFin BoolTag
  let tagOfList : (Fin k → List Γ) → Fin M := fun L ↦ eTag (fun j ↦ !(L j).isEmpty)
  have htag_comp : Computable tagOfList := by
    let eBool : (Fin k → Bool) → Fin M := eTag
    have heBool : Computable eBool := (Primrec.dom_finite eBool).to_comp
    have hfun : Computable (fun (L : Fin k → List Γ) (j : Fin k) ↦ !(L j).isEmpty) := by
      rw [computable_fin_curry]
      intro j
      have hLj : Computable (fun L : Fin k → List Γ ↦ L j) :=
        Primrec.fin_app.to_comp.comp Computable.id (Computable.const j)
      have hmap : Computable (fun l : List Γ ↦ Option.map (fun _ ↦ true) l.head?) :=
        Computable.option_map (Primrec.list_head?.to_comp.comp Computable.id)
          (Computable₂.mk (Computable.const true))
      have hhead : Computable (fun l : List Γ ↦ !l.isEmpty) :=
        (Computable.option_getD hmap (Computable.const false)).of_eq fun l ↦ by
          cases l <;> rfl
      exact hhead.comp hLj
    exact heBool.comp hfun
  have hbranch_data : ∀ t : Fin M,
      let b : BoolTag := eTag.symm t
      let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
      ∃ (m : ℕ) (e : Fin m ≃ S_ne) (N : ℕ) (T_tuple : Fin (2 * m) → Finset (Fin d → ℤ)),
        0 < N ∧ (∀ l : Fin (2 * m), (0 : Fin d → ℤ) ∈ T_tuple l) ∧
        ∀ F : Fin m → Finset Γ, (∀ i : Fin m, (0 : Γ) ∈ F i) →
          TileZero (fun i ↦ (reducedTile π hsurj hD N T_tuple F i : Set (Fin d → ℤ))) Set.univ =
            (fun A ↦ scaleTuple N (preimageTuple π A)) ''
              TileZero (fun i ↦ (F i : Set Γ)) Set.univ := by
    intro t
    let b : BoolTag := eTag.symm t
    let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
    let m : ℕ := S_ne.card
    let e : Fin m ≃ S_ne := (Fintype.equivFinOfCardEq (Fintype.card_coe S_ne)).symm
    obtain ⟨N, T_tuple, hN, hT0, hred⟩ := tiling_reduction (k := m) π hsurj hD
    exact ⟨m, e, N, T_tuple, hN, hT0, fun F h0 ↦ (hred F h0).2.2⟩
  let reduceBranch : Fin M → (Fin k → List Γ) → (Fin k → List (Fin d → ℤ)) :=
    fun t L j ↦
      let b : BoolTag := eTag.symm t
      let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
      if hj : b j = true then
        let m := (hbranch_data t).choose
        let e : Fin m ≃ S_ne := (hbranch_data t).choose_spec.choose
        let N := (hbranch_data t).choose_spec.choose_spec.choose
        let T_tuple := (hbranch_data t).choose_spec.choose_spec.choose_spec.choose
        let i := e.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        let f₀ : Γ := (L j).head?.getD 0
        let liftList : List (Fin d → ℤ) :=
          (L j).filterMap fun g ↦
            let g' := g - f₀
            if g' = 0 then none else some ((N : ℤ) • s g')
        let t1List : List (Fin d → ℤ) := (T_tuple ⟨i.1, by omega⟩).toList
        let t2List : List (Fin d → ℤ) := (T_tuple ⟨m + i.1, by omega⟩).toList
        (liftList.flatMap fun a ↦ t1List.map fun u ↦ a + u) ++ t2List
      else
        []
  have hbranch_comp : ∀ t : Fin M, Computable (reduceBranch t) := by
    intro t
    rw [computable_fin_curry]
    intro j
    by_cases hj : eTag.symm t j = true
    · simp only [reduceBranch, hj, ↓reduceDIte]
      set m := (hbranch_data t).choose
      set e := (hbranch_data t).choose_spec.choose
      set N := (hbranch_data t).choose_spec.choose_spec.choose
      set T_tuple := (hbranch_data t).choose_spec.choose_spec.choose_spec.choose
      set i := e.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let t1List : List (Fin d → ℤ) := (T_tuple ⟨i.1, by omega⟩).toList
      let t2List : List (Fin d → ℤ) := (T_tuple ⟨m + i.1, by omega⟩).toList
      have hLj : Computable (fun L : Fin k → List Γ ↦ L j) :=
        Primrec.fin_app.to_comp.comp Computable.id (Computable.const j)
      have hf0 : Computable (fun L : Fin k → List Γ ↦ (L j).head?.getD 0) :=
        Computable.option_getD (Primrec.list_head?.to_comp.comp hLj) (Computable.const 0)
      have hstep_opt : Computable₂ (fun (L : Fin k → List Γ) (g : Γ) ↦
          let g' := g - (L j).head?.getD 0
          if g' = 0 then (none : Option (Fin d → ℤ)) else some ((N : ℤ) • s g')) := by
        have hg' : Computable (fun p : (Fin k → List Γ) × Γ ↦ p.2 - (p.1 j).head?.getD 0) :=
          hsub.comp Computable.snd (hf0.comp Computable.fst)
        have hcond : Computable (fun p : (Fin k → List Γ) × Γ ↦
            decide (p.2 - (p.1 j).head?.getD 0 = 0)) :=
          (Primrec.eq.decide.to_comp.comp hg' (Computable.const 0)).of_eq fun _ ↦ rfl
        have hsome : Computable (fun p : (Fin k → List Γ) × Γ ↦
            some ((N : ℤ) • s (p.2 - (p.1 j).head?.getD 0))) :=
          Primrec.option_some.to_comp.comp
            ((computable_fin_int_zsmul d (N : ℤ)).comp (hs_comp.comp hg'))
        exact Computable₂.mk <|
          (Computable.cond hcond (Computable.const none) hsome).of_eq fun p ↦ by
            dsimp; by_cases h : p.2 - (p.1 j).head?.getD 0 = 0 <;> simp [h]
      have hlift : Computable (fun L : Fin k → List Γ ↦
          (L j).filterMap fun g ↦
            let g' := g - (L j).head?.getD 0
            if g' = 0 then none else some ((N : ℤ) • s g')) :=
        computable_list_filterMap hLj hstep_opt
      have hmap_add : Computable₂ (fun (_ : Fin k → List Γ) (a : Fin d → ℤ) ↦
          t1List.map fun u ↦ a + u) :=
        Computable₂.mk <|
          Computable.list_map (Computable.const t1List) <|
            Computable₂.mk ((computable_fin_int_add d).comp
              (Computable.snd.comp Computable.fst) Computable.snd)
      have hsum : Computable (fun L : Fin k → List Γ ↦
          ((L j).filterMap fun g ↦
            let g' := g - (L j).head?.getD 0
            if g' = 0 then none else some ((N : ℤ) • s g')).flatMap
            fun a ↦ t1List.map fun u ↦ a + u) :=
        computable_list_flatMap hlift hmap_add
      exact Computable.list_append.comp hsum (Computable.const t2List)
    · simp only [reduceBranch, hj]
      exact Computable.const []
  let f_red : (Fin k → List Γ) → (Fin k → List (Fin d → ℤ)) :=
    fun L ↦ reduceBranch (tagOfList L) L
  have hf_comp : Computable f_red :=
    computable_fin_branch hM_pos tagOfList htag_comp reduceBranch hbranch_comp
  refine ⟨f_red, hf_comp, fun L ↦ ?_⟩
  let t : Fin M := tagOfList L
  let b : BoolTag := eTag.symm t
  have hb : b = fun j ↦ !(L j).isEmpty := eTag.symm_apply_apply _
  let S_ne : Finset (Fin k) := Finset.univ.filter (fun j ↦ b j = true)
  have hS_spec : ∀ j : Fin k, j ∈ S_ne ↔ ((L j).toFinset).Nonempty := by
    intro j
    simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and, hb, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem, Finset.Nonempty, List.mem_toFinset]
  let m := (hbranch_data t).choose
  let e : Fin m ≃ S_ne := (hbranch_data t).choose_spec.choose
  let N := (hbranch_data t).choose_spec.choose_spec.choose
  let T_tuple := (hbranch_data t).choose_spec.choose_spec.choose_spec.choose
  have hspec := (hbranch_data t).choose_spec.choose_spec.choose_spec.choose_spec
  let f₀ : Fin k → Γ := fun j ↦ (L j).head?.getD 0
  let F : Fin k → Finset Γ := fun j ↦ (L j).toFinset
  let F_shift : Fin m → Finset Γ := fun i ↦ (F (e i).1).image (fun x ↦ x - f₀ (e i).1)
  have hF_shift_0 : ∀ i : Fin m, (0 : Γ) ∈ F_shift i := by
    intro i
    have hne : (F (e i).1).Nonempty := (hS_spec (e i).1).mp (e i).2
    have hLne : L (e i).1 ≠ [] := by
      intro hnil
      simp [F, hnil] at hne
    obtain ⟨x, xs, hcons⟩ := List.exists_cons_of_ne_nil hLne
    have hf₀_eq : f₀ (e i).1 = x := by simp [f₀, hcons]
    have hxF : x ∈ F (e i).1 := by simp [F, hcons]
    exact Finset.mem_image.mpr ⟨f₀ (e i).1, hf₀_eq ▸ hxF, sub_self _⟩
  have hred_eq : ∀ j : Fin k, (f_red L j).toFinset =
      if hj : j ∈ S_ne then
        reducedTile π hsurj hD N T_tuple F_shift (e.symm ⟨j, hj⟩)
      else ∅ := by
    intro j
    change (reduceBranch (tagOfList L) L j).toFinset = _
    by_cases hj : j ∈ S_ne
    · have hbj : eTag.symm (tagOfList L) j = true := (Finset.mem_filter.mp hj).2
      simp only [reduceBranch, hbj, hj, ↓reduceDIte]
      have hlift_eq :
          ((L j).filterMap fun g ↦
              let g' := g - (L j).head?.getD 0
              if g' = 0 then none else some ((N : ℤ) • s g')).toFinset =
            (cosetLiftFinset π hsurj hD (F_shift (e.symm ⟨j, hj⟩) \ {0})).image
              (fun v ↦ (N : ℤ) • v) := by
        rw [cosetLiftFinset_range_eq_image π hsurj s hs]
        have hej : (e (e.symm ⟨j, hj⟩)).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
        ext v
        simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_singleton, F_shift, F, f₀, hej]
        constructor
        · rintro ⟨g, hgL, hopt⟩
          by_cases h0 : g - (L j).head?.getD 0 = 0
          · simp [h0] at hopt
          · simp only [h0, ↓reduceIte, Option.some.injEq] at hopt
            exact ⟨s (g - (L j).head?.getD 0),
              ⟨g - (L j).head?.getD 0, ⟨⟨g, hgL, rfl⟩, h0⟩, rfl⟩, hopt⟩
        · rintro ⟨_, ⟨g', ⟨⟨g, hgL, rfl⟩, hne0⟩, rfl⟩, rfl⟩
          exact ⟨g, hgL, by simp [hne0]⟩
      have htoFin : ∀ S : Finset (Fin d → ℤ), S.toList.toFinset = S := fun S ↦ by ext x; simp
      rw [List.toFinset_append, list_sumset_toFinset, hlift_eq, htoFin, htoFin]
      ext x
      conv_lhs =>
        rw [← Finset.mem_coe, Finset.coe_union, Finset.coe_add, Finset.coe_image,
          coe_cosetLiftFinset, Finset.coe_sdiff, Finset.coe_singleton]
      conv_rhs =>
        rw [← Finset.mem_coe, coe_reducedTile]
      have hsc : (fun v : Fin d → ℤ ↦ (N : ℤ) • v) ''
          (π ⁻¹' ((F_shift (e.symm ⟨j, hj⟩) : Set Γ) \ {0}) ∩ Set.range s) =
          scaleSet N (π ⁻¹' ((F_shift (e.symm ⟨j, hj⟩) : Set Γ) \ {0}) ∩ Set.range s) := by
        ext y; simp [mem_scaleSet_iff]
      rw [hsc]
    · have hbj : eTag.symm (tagOfList L) j ≠ true :=
        fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hfalse : eTag.symm (tagOfList L) j = false := Bool.eq_false_iff.mpr hbj
      simp only [reduceBranch, hfalse, hj, Bool.false_eq_true, ↓reduceDIte, List.toFinset_nil]
  have hSne_tilde : ∀ j : Fin k, j ∈ S_ne ↔ ((f_red L j).toFinset).Nonempty := by
    intro j
    rw [hred_eq j]
    constructor
    · intro hj
      simp only [hj, ↓reduceDIte]
      refine ⟨0, ?_⟩
      rw [← Finset.mem_coe, coe_reducedTile]
      exact Or.inr (hspec.2.1 ⟨m + (e.symm ⟨j, hj⟩).1, by omega⟩)
    · intro hne
      by_contra hnj
      simp [hnj] at hne
  have h1 : HasTilingList Γ k L ↔ HasTiling Γ m (fun i ↦ F (e i).1) :=
    (hasTilingList_def L).trans (hasTiling_equiv_of_empty hS_spec e)
  have h2 : HasTiling Γ m (fun i ↦ F (e i).1) ↔ HasTiling Γ m F_shift :=
    (hasTiling_shift_iff (fun i ↦ F (e i).1) (fun i ↦ f₀ (e i).1)).symm
  have h3 : HasTiling Γ m F_shift ↔
      HasTiling (Fin d → ℤ) m (reducedTile π hsurj hD N T_tuple F_shift) :=
    tile_nonempty_iff_reducedTile_nonempty π hsurj hD hspec.2.1 hspec.2.2 hF_shift_0
  have h4 : HasTiling (Fin d → ℤ) m (reducedTile π hsurj hD N T_tuple F_shift) ↔
      HasTilingList (Fin d → ℤ) k (f_red L) := by
    rw [hasTilingList_def, hasTiling_equiv_of_empty hSne_tilde e]
    have heq : (fun i : Fin m ↦ (f_red L (e i).1).toFinset) =
        reducedTile π hsurj hD N T_tuple F_shift := by
      ext i v
      rw [hred_eq (e i).1]
      simp only [(e i).2, ↓reduceDIte, e.symm_apply_apply]
    rw [heq]
  exact h1.trans (h2.trans (h3.trans h4))

/-- **Corollary 1.3 — Many-one reduction**:
given a surjective group homomorphism $\pi : \mathbb{Z}^d \to+ \Gamma$ with a computable right
inverse $s : \Gamma \to \mathbb{Z}^d$, the list-encoded $k$-tile tiling problem in $\Gamma$
many-one reduces to the $k$-tile tiling problem in $\mathbb{Z}^d$:
`HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k`. -/
theorem manyOneReducible_hasTilingList_of_computable_section {d k : ℕ} {Γ : Type*}
    [Primcodable Γ] [AddCommGroup Γ] [DecidableEq Γ] [IsComputableAddGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    (s : Γ → Fin d → ℤ) (hs_comp : Computable s) (hs : ∀ g : Γ, π (s g) = g) :
    HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k :=
  manyOneReducible_hasTilingList_of_computable_sub computable₂_sub π hsurj s hs_comp hs

/-- **Corollary 1.3 — Decidability transfer**:
for every $k \in \mathbb{N}$, if tiling by $k$ tiles in $\mathbb{Z}^d$ is algorithmically
decidable (`ComputablePred (HasTilingList (Fin d → ℤ) k)`), and $\pi : \mathbb{Z}^d \to+ \Gamma$
admits a computable section, then tiling by $k$ tiles in $\Gamma$ is algorithmically decidable. -/
theorem computablePred_hasTilingList_of_computable_section {d k : ℕ} {Γ : Type*}
    [Primcodable Γ] [AddCommGroup Γ] [DecidableEq Γ] [IsComputableAddGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    (s : Γ → Fin d → ℤ) (hs_comp : Computable s) (hs : ∀ g : Γ, π (s g) = g)
    (hdec : ComputablePred (HasTilingList (Fin d → ℤ) k)) :
    ComputablePred (HasTilingList Γ k) :=
  hdec.computable_of_manyOneReducible
    (manyOneReducible_hasTilingList_of_computable_section π hsurj s hs_comp hs)

/-- **Corollary 1.3 — Computable quotient**:
if $\pi : \mathbb{Z}^d \to+ \Gamma$ is computable and surjective, then
`Computable.exists_computable_rightInverse_of_surjective` provides a computable section, so
`HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k`. -/
theorem manyOneReducible_hasTilingList_of_computable {d k : ℕ} {Γ : Type*}
    [Primcodable Γ] [AddCommGroup Γ] [DecidableEq Γ] [IsComputableAddGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hπ : Computable π) (hsurj : Surjective π) :
    HasTilingList Γ k ≤₀ HasTilingList (Fin d → ℤ) k := by
  obtain ⟨s, hs_comp, hs⟩ := Computable.exists_computable_rightInverse_of_surjective hπ hsurj
  exact manyOneReducible_hasTilingList_of_computable_section π hsurj s hs_comp hs

/-- **Corollary 1.3 — Computable quotient
decidability**: if $\pi : \mathbb{Z}^d \to+ \Gamma$ is computable and surjective, decidability
of $k$-tile tilings in $\mathbb{Z}^d$ implies decidability of $k$-tile tilings in $\Gamma$. -/
theorem computablePred_hasTilingList_of_computable {d k : ℕ} {Γ : Type*}
    [Primcodable Γ] [AddCommGroup Γ] [DecidableEq Γ] [IsComputableAddGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hπ : Computable π) (hsurj : Surjective π)
    (hdec : ComputablePred (HasTilingList (Fin d → ℤ) k)) :
    ComputablePred (HasTilingList Γ k) :=
  hdec.computable_of_manyOneReducible
    (manyOneReducible_hasTilingList_of_computable π hπ hsurj)

/-- Equivalence between `∀ i : Fin m, ZMod (M i)` and bounded `Fin m → ℕ` tuples, used for
effective encoding of inhomogeneous finite abelian quotients. -/
def zmodPiEquiv {m : ℕ} (M : Fin m → ℕ) [∀ i : Fin m, NeZero (M i)] :
    (∀ i : Fin m, ZMod (M i)) ≃ {y : Fin m → ℕ // ∀ i : Fin m, y i < M i} where
  toFun f := ⟨fun i ↦ (f i).val, fun i ↦ ZMod.val_lt (f i)⟩
  invFun y i := (y.1 i : ZMod (M i))
  left_inv f := funext fun i ↦ ZMod.natCast_zmod_val (f i)
  right_inv y := Subtype.ext <| funext fun i ↦ ZMod.val_natCast_of_lt (y.2 i)

theorem primrecPred_fin_lt {m : ℕ} (M : Fin m → ℕ) :
    PrimrecPred (fun y : Fin m → ℕ ↦ ∀ i : Fin m, y i < M i) := by
  have hpair : Primrec (fun y : Fin m → ℕ ↦ List.ofFn fun i : Fin m ↦ (y i, M i)) := by
    refine Primrec.list_ofFn fun i ↦ Primrec.pair ?_ (Primrec.const (M i))
    exact Primrec.fin_app.comp Primrec.id (Primrec.const i)
  have hrel : PrimrecPred (fun p : ℕ × ℕ ↦ p.1 < p.2) :=
    PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd
  exact (hrel.forall_mem_list.comp hpair).of_eq fun y ↦ by
    simp [List.mem_ofFn]

/-- Explicit `Primcodable` encoding of $\prod_{i=1}^m \mathbb{Z}/M_i\mathbb{Z}$ via bounded
residues. -/
@[instance_reducible]
def zmodPiPrimcodable {m : ℕ} (M : Fin m → ℕ) [∀ i : Fin m, NeZero (M i)] :
    Primcodable (∀ i : Fin m, ZMod (M i)) :=
  let _ : Primcodable {y : Fin m → ℕ // ∀ i : Fin m, y i < M i} :=
    Primcodable.subtype (primrecPred_fin_lt M)
  Primcodable.ofEquiv {y : Fin m → ℕ // ∀ i : Fin m, y i < M i} (zmodPiEquiv M)

/-- Specialization of Corollary 1.3 to uniform cyclic quotients
$\Gamma = \mathbb{Z}^{d-m} \times (\mathbb{Z}/N_0\mathbb{Z})^m$. -/
theorem computablePred_hasTilingList_prod_zmod_uniform {d m k N₀ : ℕ} (hmd : m ≤ d)
    [NeZero N₀]
    (hdec : ComputablePred (HasTilingList (Fin d → ℤ) k)) :
    ComputablePred (HasTilingList ((Fin (d - m) → ℤ) × (Fin m → ZMod N₀)) k) := by
  let eFin : Fin (d - m) ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let eSplit : (Fin d → ℤ) ≃+ (Fin (d - m) → ℤ) × (Fin m → ℤ) :=
    { toFun v := (fun i ↦ v (eFin (Sum.inl i)), fun i ↦ v (eFin (Sum.inr i)))
      invFun p j := match eFin.symm j with
        | Sum.inl i => p.1 i
        | Sum.inr i => p.2 i
      left_inv v := by
        ext j
        cases h : eFin.symm j with
        | inl i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
        | inr i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
      right_inv p := by ext i <;> simp
      map_add' _ _ := rfl }
  let πQuot : ((Fin (d - m) → ℤ) × (Fin m → ℤ)) →+
      (Fin (d - m) → ℤ) × (Fin m → ZMod N₀) :=
    AddMonoidHom.prodMap (AddMonoidHom.id _)
      (AddMonoidHom.pi fun i : Fin m ↦ (Int.castAddHom (ZMod N₀)).comp (Pi.evalAddMonoidHom _ i))
  let π : (Fin d → ℤ) →+ (Fin (d - m) → ℤ) × (Fin m → ZMod N₀) :=
    πQuot.comp eSplit.toAddMonoidHom
  let s : (Fin (d - m) → ℤ) × (Fin m → ZMod N₀) → (Fin d → ℤ) :=
    fun p ↦ eSplit.symm ⟨p.1, fun i ↦ ((p.2 i).val : ℤ)⟩
  have hs : ∀ g, π (s g) = g := by
    rintro ⟨x, y⟩
    simp only [π, s, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      AddEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    ext i
    simp [πQuot]
  have hsurj : Surjective π := fun g ↦ ⟨s g, hs g⟩
  have hs_comp : Computable s := by
    rw [computable_fin_curry]
    intro j
    cases h : eFin.symm j with
    | inl i =>
      have hi : Computable (fun p : (Fin (d - m) → ℤ) × (Fin m → ZMod N₀) ↦ p.1 i) :=
        Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i)
      exact hi.of_eq fun p ↦ by simp [s, eSplit, h]
    | inr i =>
      have hi : Computable (fun p : (Fin (d - m) → ℤ) × (Fin m → ZMod N₀) ↦ p.2 i) :=
        Primrec.fin_app.to_comp.comp Computable.snd (Computable.const i)
      have hval : Computable (fun z : ZMod N₀ ↦ (z.val : ℤ)) :=
        (Primrec.dom_finite (fun z : ZMod N₀ ↦ (z.val : ℤ))).to_comp
      exact (hval.comp hi).of_eq fun p ↦ by simp [s, eSplit, h]
  have hsub : Computable₂ ((· - ·) :
      ((Fin (d - m) → ℤ) × (Fin m → ZMod N₀)) →
      ((Fin (d - m) → ℤ) × (Fin m → ZMod N₀)) →
      ((Fin (d - m) → ℤ) × (Fin m → ZMod N₀))) := by
    have h1 : Computable₂ ((· - ·) : (Fin (d - m) → ℤ) → (Fin (d - m) → ℤ) →
        (Fin (d - m) → ℤ)) := by
      rw [Computable₂, computable_fin_curry]
      intro i
      exact Computable.sub
        (Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i))
        (Primrec.fin_app.to_comp.comp Computable.snd (Computable.const i))
    have h2 : Computable₂ ((· - ·) : (Fin m → ZMod N₀) → (Fin m → ZMod N₀) →
        (Fin m → ZMod N₀)) := by
      rw [Computable₂, computable_fin_curry]
      intro i
      exact Computable.sub
        (Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i))
        (Primrec.fin_app.to_comp.comp Computable.snd (Computable.const i))
    exact Computable₂.mk <|
      (h1.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
        (h2.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))
  exact hdec.computable_of_manyOneReducible
    (manyOneReducible_hasTilingList_of_computable_sub hsub π hsurj s hs_comp hs)

/-- Specialization of Corollary 1.3 to general products of finite cyclic groups
$\Gamma = \mathbb{Z}^{d-m} \times \prod_{i=1}^m \mathbb{Z}/M_i\mathbb{Z}$ ($m \le d$). -/
theorem computablePred_hasTilingList_prod_zmod {d m k : ℕ} (hmd : m ≤ d)
    (M : Fin m → ℕ) [∀ i : Fin m, NeZero (M i)]
    (hdec : ComputablePred (HasTilingList (Fin d → ℤ) k)) :
    @ComputablePred
      (Fin k → List ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i))))
      (@Primcodable.finArrow _
        (@Primcodable.list _
          (@Primcodable.prod _ _ _ (zmodPiPrimcodable M)))
        k)
      (HasTilingList ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i))) k) := by
  let instPi : Primcodable (∀ i : Fin m, ZMod (M i)) := zmodPiPrimcodable M
  let instProd : Primcodable ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i))) :=
    @Primcodable.prod _ _ _ instPi
  let instArr : Primcodable (Fin k → List ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)))) :=
    @Primcodable.finArrow _ (@Primcodable.list _ instProd) k
  let eFin : Fin (d - m) ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr (by omega))
  let eSplit : (Fin d → ℤ) ≃+ (Fin (d - m) → ℤ) × (Fin m → ℤ) :=
    { toFun v := (fun i ↦ v (eFin (Sum.inl i)), fun i ↦ v (eFin (Sum.inr i)))
      invFun p j := match eFin.symm j with
        | Sum.inl i => p.1 i
        | Sum.inr i => p.2 i
      left_inv v := by
        ext j
        cases h : eFin.symm j with
        | inl i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
        | inr i => dsimp; rw [h]; exact congrArg v (eFin.symm_apply_eq.mp h).symm
      right_inv p := by ext i <;> simp
      map_add' _ _ := rfl }
  let πQuot : ((Fin (d - m) → ℤ) × (Fin m → ℤ)) →+
      (Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)) :=
    AddMonoidHom.prodMap (AddMonoidHom.id _)
      (AddMonoidHom.pi fun i : Fin m ↦ (Int.castAddHom (ZMod (M i))).comp (Pi.evalAddMonoidHom _ i))
  let π : (Fin d → ℤ) →+ (Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)) :=
    πQuot.comp eSplit.toAddMonoidHom
  let s : (Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)) → (Fin d → ℤ) :=
    fun p ↦ eSplit.symm ⟨p.1, fun i ↦ ((p.2 i).val : ℤ)⟩
  have hs : ∀ g, π (s g) = g := by
    rintro ⟨x, y⟩
    simp only [π, s, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      AddEquiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    ext i
    simp [πQuot]
  have hsurj : Surjective π := fun g ↦ ⟨s g, hs g⟩
  let _ : DecidablePred (fun y : Fin m → ℕ ↦ ∀ i : Fin m, y i < M i) := fun _ ↦ inferInstance
  let instSub : Primcodable {y : Fin m → ℕ // ∀ i : Fin m, y i < M i} :=
    Primcodable.subtype (primrecPred_fin_lt M)
  have heqv_to : @Computable _ _ instPi instSub (zmodPiEquiv M) :=
    @Primrec.to_comp _ _ (Primcodable.ofEquiv _ (zmodPiEquiv M)) instSub _ Primrec.of_equiv
  have heqv_symm : @Computable _ _ instSub instPi (zmodPiEquiv M).symm :=
    @Primrec.to_comp _ _ instSub (Primcodable.ofEquiv _ (zmodPiEquiv M)) _ Primrec.of_equiv_symm
  have hs_comp : @Computable _ _ instProd _ s := by
    let _ : Primcodable (∀ i : Fin m, ZMod (M i)) := instPi
    rw [computable_fin_curry]
    intro j
    cases h : eFin.symm j with
    | inl i =>
      have hi : Computable (fun p : (Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)) ↦ p.1 i) :=
        Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i)
      exact hi.of_eq fun p ↦ by simp [s, eSplit, h]
    | inr i =>
      have hvec : Computable (fun f : ∀ i : Fin m, ZMod (M i) ↦ (zmodPiEquiv M f).1) :=
        (@Primrec.subtype_val (Fin m → ℕ) _ (fun y : Fin m → ℕ ↦ ∀ i : Fin m, y i < M i) _
          (primrecPred_fin_lt M)).to_comp.comp heqv_to
      have hnat : Computable (fun f : ∀ i : Fin m, ZMod (M i) ↦ (f i).val) :=
        Primrec.fin_app.to_comp.comp hvec (Computable.const i)
      have hint : Computable (fun f : ∀ i : Fin m, ZMod (M i) ↦ ((f i).val : ℤ)) :=
        Computable.natCast hnat
      exact (hint.comp Computable.snd).of_eq fun p ↦ by simp [s, eSplit, h]
  have hsub_pi : @Computable₂ _ _ _ instPi instPi instPi
      ((· - ·) : (∀ i : Fin m, ZMod (M i)) → (∀ i : Fin m, ZMod (M i)) →
        (∀ i : Fin m, ZMod (M i))) := by
    let _ : Primcodable (∀ i : Fin m, ZMod (M i)) := instPi
    have hnat_sub : Computable (fun p : (∀ i : Fin m, ZMod (M i)) ×
        (∀ i : Fin m, ZMod (M i)) ↦ fun i : Fin m ↦
        ((zmodPiEquiv M p.1).1 i + (M i - (zmodPiEquiv M p.2).1 i)) % M i) := by
      rw [computable_fin_curry]
      intro i
      have hvec₁ : Computable (fun f : ∀ i : Fin m, ZMod (M i) ↦ (zmodPiEquiv M f).1 i) :=
        Primrec.fin_app.to_comp.comp
          ((@Primrec.subtype_val (Fin m → ℕ) _ (fun y : Fin m → ℕ ↦ ∀ i : Fin m, y i < M i) _
            (primrecPred_fin_lt M)).to_comp.comp heqv_to)
          (Computable.const i)
      have ha : Computable (fun p : (∀ i : Fin m, ZMod (M i)) ×
          (∀ i : Fin m, ZMod (M i)) ↦ (zmodPiEquiv M p.1).1 i) := hvec₁.comp Computable.fst
      have hb : Computable (fun p : (∀ i : Fin m, ZMod (M i)) ×
          (∀ i : Fin m, ZMod (M i)) ↦ (zmodPiEquiv M p.2).1 i) := hvec₁.comp Computable.snd
      have hdiff : Computable (fun p : (∀ i : Fin m, ZMod (M i)) ×
          (∀ i : Fin m, ZMod (M i)) ↦ (zmodPiEquiv M p.1).1 i +
            (M i - (zmodPiEquiv M p.2).1 i)) :=
        Primrec.nat_add.to_comp.comp ha (Primrec.nat_sub.to_comp.comp (Computable.const (M i)) hb)
      exact Primrec.nat_mod.to_comp.comp hdiff (Computable.const (M i))
    have hlt_sub : ∀ p : (∀ i : Fin m, ZMod (M i)) × (∀ i : Fin m, ZMod (M i)),
        ∀ i : Fin m, ((zmodPiEquiv M p.1).1 i + (M i - (zmodPiEquiv M p.2).1 i)) % M i < M i :=
      fun _ i ↦ Nat.mod_lt _ (NeZero.pos (M i))
    let _ : Primcodable {y : Fin m → ℕ // ∀ i : Fin m, y i < M i} := instSub
    have hmk : Computable (fun p : (∀ i : Fin m, ZMod (M i)) × (∀ i : Fin m, ZMod (M i)) ↦
        (⟨fun i : Fin m ↦ ((zmodPiEquiv M p.1).1 i + (M i - (zmodPiEquiv M p.2).1 i)) % M i,
          hlt_sub p⟩ : {y : Fin m → ℕ // ∀ i : Fin m, y i < M i})) :=
      Computable.subtype_mk (primrecPred_fin_lt M) hnat_sub
    refine Computable₂.mk <| (heqv_symm.comp hmk).of_eq fun ⟨f, g⟩ ↦ ?_
    ext i
    dsimp [zmodPiEquiv]
    have hblt : (g i).val < M i := ZMod.val_lt (g i)
    have hmod : (((f i).val + (M i - (g i).val)) % M i : ZMod (M i)) =
        (((f i).val : ZMod (M i)) + ((M i - (g i).val : ℕ) : ZMod (M i))) := by
      rw [ZMod.natCast_mod, Nat.cast_add]
    rw [hmod]
    have hcast : ((M i - (g i).val : ℕ) : ZMod (M i)) = -(g i) := by
      rw [Nat.cast_sub hblt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.natCast_zmod_val, sub_eq_add_neg]
  have hsub : @Computable₂ _ _ _ instProd instProd instProd ((· - ·) :
      ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i))) →
      ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i))) →
      ((Fin (d - m) → ℤ) × (∀ i : Fin m, ZMod (M i)))) := by
    let _ : Primcodable (∀ i : Fin m, ZMod (M i)) := instPi
    have h1 : Computable₂ ((· - ·) : (Fin (d - m) → ℤ) → (Fin (d - m) → ℤ) →
        (Fin (d - m) → ℤ)) := by
      rw [Computable₂, computable_fin_curry]
      intro i
      exact Computable.sub
        (Primrec.fin_app.to_comp.comp Computable.fst (Computable.const i))
        (Primrec.fin_app.to_comp.comp Computable.snd (Computable.const i))
    exact Computable₂.mk <|
      (h1.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
        (hsub_pi.comp (Computable.snd.comp Computable.fst) (Computable.snd.comp Computable.snd))
  exact @ComputablePred.computable_of_manyOneReducible _ _ instArr _ _ _
    (@manyOneReducible_hasTilingList_of_computable_sub d k _ instProd _ _ hsub π hsurj s hs_comp hs)
    hdec

end AlgorithmicDecidability

end Papers.arxiv_2211_07140
