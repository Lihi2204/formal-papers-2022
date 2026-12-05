module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schmidhuber, Seth Lloyd,
   "Complexity-Theoretic Limitations on Quantum Algorithms for Topological Data Analysis",
   arXiv:2209.14286, https://arxiv.org/abs/2209.14286, DOI:
   https://doi.org/10.1103/PRXQuantum.4.040349. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14286.CombinatorialHomology
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Combinatorial Alexander Duality and the Co-Bipartite Suspension Isomorphism

Purely linear-algebraic proof of Combinatorial Alexander Duality and the co-bipartite suspension
isomorphism from Section 4 of Schmidhuber and Lloyd, *Complexity-Theoretic Limitations on Quantum
Algorithms for Topological Data Analysis* (`arXiv:2209.14286`, `main.tex:433-447`).

## Main definitions

* `Papers.arxiv_2209_14286.alexanderDual`: the combinatorial Alexander dual `A_K` of a
  simplicial complex `K` (`main.tex:434`).
* `Papers.arxiv_2209_14286.NonEdge`: ordered non-edges `u < v` with `¬G.Adj u v`.
* `Papers.arxiv_2209_14286.alexanderCoBipartiteGraph`: the dense co-bipartite graph `H̄` on
  `Fin n ⊕ NonEdge G` constructed from the maximal faces of `A_G` (`main.tex:441`).

## Main results

* `Papers.arxiv_2209_14286.reducedBettiNumber_alexanderDual`: Combinatorial Alexander Duality
  `β̃_{k-1}(K) = β̃_{n - k - 2}(A_K)` (`main.tex:436`).
* `Papers.arxiv_2209_14286.mem_alexanderDual_cliqueComplex_iff` and
  `Papers.arxiv_2209_14286.isMaximal_alexanderDual_cliqueComplex_iff`: maximal faces of `A_G`
  are complements of non-edges (`main.tex:439`).
* `Papers.arxiv_2209_14286.reducedBettiNumber_alexanderCoBipartite`: co-bipartite suspension
  isomorphism `β̃_k(Cl(H̄)) = β̃_{k-1}(A_G)` (`main.tex:442`).
* `Papers.arxiv_2209_14286.reducedBettiNumber_eq_alexanderCoBipartite` and
  `Papers.arxiv_2209_14286.simplicialBettiNumber_eq_alexanderCoBipartite`: combined homology
  equivalence `β_k(Cl(G)) = β_{n - k - 2}(Cl(H̄))` for `1 ≤ k ≤ n - 3` (`main.tex:445`), together
  with the exact off-by-one formulas at `k = 0` and `k = n - 2`.
-/

public section

namespace Papers.arxiv_2209_14286

section AlexanderDualDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The combinatorial Alexander dual `A_K` of a simplicial complex `K` on a finite vertex set `V`
(`main.tex:434`): nonempty proper subsets `s ⊂ V` whose complement `sᶜ` is not a face of `K`. -/
def alexanderDual (K : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ sᶜ.Nonempty ∧ sᶜ ∉ K}
  isRelLowerSet_faces := fun s ⟨hne, hcn, hnot⟩ =>
    ⟨hne, fun b hbs hbne => by
      have hsub : sᶜ ⊆ bᶜ := Finset.compl_subset_compl.mpr hbs
      refine ⟨hbne, hcn.mono hsub, fun hbK => hnot ((K.isRelLowerSet_faces hbK).2 hsub hcn)⟩⟩

/-- Membership in `alexanderDual K`. -/
theorem mem_alexanderDual_iff {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    s ∈ alexanderDual K ↔ s.Nonempty ∧ sᶜ.Nonempty ∧ sᶜ ∉ K :=
  Iff.rfl

/-- Characterization of faces of `alexanderDual (cliqueComplex G)`: a nonempty subset `s` lies in
`A_G` iff its complement contains a non-edge of `G`. -/
theorem mem_alexanderDual_cliqueComplex_iff {G : SimpleGraph V} {s : Finset V} :
    s ∈ alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex ↔
      s.Nonempty ∧ ∃ u v : V, u ≠ v ∧ ¬G.Adj u v ∧ u ∉ s ∧ v ∉ s := by
  rw [mem_alexanderDual_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, hcn, hnot⟩
    have hncl : ¬G.IsClique ((sᶜ : Finset V) : Set V) := fun hcl => hnot ⟨hcn, hcl⟩
    simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_compl,
      not_forall] at hncl
    obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hncl
    exact ⟨hne, u, v, huv, hnadj, hu, hv⟩
  · rintro ⟨hne, u, v, huv, hnadj, hu, hv⟩
    refine ⟨hne, ⟨u, Finset.mem_compl.mpr hu⟩, fun ⟨_, hcl⟩ =>
      hnadj (hcl (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr hv) huv)⟩

/-- Characterization of inclusion-maximal faces of `alexanderDual (cliqueComplex G)`
(`main.tex:439`): when `|V| ≥ 3`, the maximal faces are precisely `V \ {u, v}` for non-edges
`{u, v}` of `G`. -/
theorem isMaximal_alexanderDual_cliqueComplex_iff {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) {s : Finset V} :
    (s ∈ alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex ∧
        ∀ t ∈ alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex, s ⊆ t → t = s) ↔
      ∃ u v : V, u ≠ v ∧ ¬G.Adj u v ∧ s = ({u, v} : Finset V)ᶜ := by
  constructor
  · rintro ⟨hs, hmax⟩
    obtain ⟨_, u, v, huv, hnadj, hu, hv⟩ := mem_alexanderDual_cliqueComplex_iff.mp hs
    let t : Finset V := ({u, v} : Finset V)ᶜ
    have ht_ne : t.Nonempty := by
      have hct : t.card = Fintype.card V - 2 := by
        rw [Finset.card_compl, Finset.card_pair huv]
      exact Finset.card_pos.mp (by omega)
    have ht_mem : t ∈ alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex :=
      mem_alexanderDual_cliqueComplex_iff.mpr
        ⟨ht_ne, u, v, huv, hnadj, by simp [t], by simp [t]⟩
    have hst : s ⊆ t := fun x hx => by
      simp only [t, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hu (h ▸ hx), fun h => hv (h ▸ hx)⟩
    exact ⟨u, v, huv, hnadj, (hmax t ht_mem hst).symm⟩
  · rintro ⟨u, v, huv, hnadj, rfl⟩
    have hne : ({u, v} : Finset V)ᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Finset.card_pair huv]; omega)
    refine ⟨mem_alexanderDual_cliqueComplex_iff.mpr ⟨hne, u, v, huv, hnadj, by simp, by simp⟩,
      fun t ht hsub => ?_⟩
    obtain ⟨_, a, b, hab, _, ha, hb⟩ := mem_alexanderDual_cliqueComplex_iff.mp ht
    have ha_uv : a ∈ ({u, v} : Finset V) := by
      by_contra h; exact ha (hsub (Finset.mem_compl.mpr h))
    have hb_uv : b ∈ ({u, v} : Finset V) := by
      by_contra h; exact hb (hsub (Finset.mem_compl.mpr h))
    have hab_eq : ({a, b} : Finset V) = {u, v} :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset ha_uv (Finset.singleton_subset_iff.mpr hb_uv))
        (by rw [Finset.card_pair huv, Finset.card_pair hab])
    refine Finset.Subset.antisymm (fun x hx => Finset.mem_compl.mpr fun hxu => ?_) hsub
    rw [← hab_eq, Finset.mem_insert, Finset.mem_singleton] at hxu
    exact hxu.elim (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

end AlexanderDualDef

section RelativeQuotient

variable {V : Type*}

/-- Faces in `L \ K` of cardinality `m` (always nonempty since `∅` is excluded from both). -/
abbrev RelFace (K L : PreAbstractSimplicialComplex V) (m : ℕ) :=
  {s : Finset V // s ∈ L ∧ s ∉ K ∧ s.card = m}

/-- Finite-type instance on `RelFace K L m`. -/
noncomputable local instance instFintypeRelFace [Fintype V]
    (K L : PreAbstractSimplicialComplex V) (m : ℕ) : Fintype (RelFace K L m) := by
  classical
  exact Subtype.fintype _

/-- Relative chain space `C̃_{m-1}(L, K; 𝕜) = (RelFace K L m →₀ 𝕜)`. -/
abbrev RelChain (K L : PreAbstractSimplicialComplex V) (𝕜 : Type*) [Semiring 𝕜] (m : ℕ) :=
  RelFace K L m →₀ 𝕜

/-- Quotient projection `AugChain L 𝕜 m →ₗ[𝕜] RelChain K L 𝕜 m` killing faces in `K` and `∅`. -/
noncomputable def relProjLinear {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) : AugChain L 𝕜 m →ₗ[𝕜] RelChain K L 𝕜 m := by
  classical
  exact Finsupp.linearCombination 𝕜 fun s : AugFace L m =>
    if h : s.1 ∈ L ∧ s.1 ∉ K then Finsupp.single ⟨s.1, h.1, h.2, s.2.2⟩ (1 : 𝕜) else 0

/-- Evaluation of `relProjLinear` on a face in `L \ K`. -/
theorem relProjLinear_single_of_mem {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (s : AugFace L m) (c : 𝕜) (hsL : s.1 ∈ L) (hsK : s.1 ∉ K) :
    relProjLinear (K := K) 𝕜 m (Finsupp.single s c) =
      Finsupp.single ⟨s.1, hsL, hsK, s.2.2⟩ c := by
  classical
  unfold relProjLinear
  have h : s.1 ∈ L ∧ s.1 ∉ K := ⟨hsL, hsK⟩
  simp [h]

/-- Evaluation of `relProjLinear` on a face in `K` or empty. -/
theorem relProjLinear_single_of_notMem {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (s : AugFace L m) (c : 𝕜) (h : ¬(s.1 ∈ L ∧ s.1 ∉ K)) :
    relProjLinear (K := K) 𝕜 m (Finsupp.single s c) = 0 := by
  classical
  unfold relProjLinear
  simp [h]

/-- Coefficient extraction for `relProjLinear`. -/
theorem relProjLinear_apply {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (x : AugChain L 𝕜 m) (τ : RelFace K L m) :
    relProjLinear (K := K) 𝕜 m x τ = x ⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, Finsupp.add_apply, ih₁, ih₂]
  | single s c =>
    by_cases h : s.1 ∈ L ∧ s.1 ∉ K
    · rw [relProjLinear_single_of_mem 𝕜 s c h.1 h.2]
      by_cases hst : s.1 = τ.1
      · have h1 : (⟨s.1, h.1, h.2, s.2.2⟩ : RelFace K L m) = τ := Subtype.ext hst
        have h2 : s = ⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ := Subtype.ext hst
        rw [h1, h2, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have h1 : τ ≠ (⟨s.1, h.1, h.2, s.2.2⟩ : RelFace K L m) :=
          fun heq => hst (congrArg Subtype.val heq).symm
        have h2 : (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace L m) ≠ s :=
          fun heq => hst (congrArg Subtype.val heq).symm
        rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
    · rw [relProjLinear_single_of_notMem 𝕜 s c h, Finsupp.zero_apply]
      have hne : (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace L m) ≠ s := by
        intro heq
        have hst : τ.1 = s.1 := congrArg Subtype.val heq
        exact h (hst ▸ ⟨τ.2.1, τ.2.2.1⟩)
      rw [Finsupp.single_eq_of_ne hne]

/-- Surjectivity of `relProjLinear`. -/
theorem relProjLinear_surjective {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    Function.Surjective (relProjLinear (K := K) (L := L) 𝕜 m) := by
  intro y
  refine ⟨Finsupp.linearCombination 𝕜
    (fun τ : RelFace K L m => Finsupp.single (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace L m) (1 : 𝕜))
    y, ?_⟩
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single τ c =>
    simp only [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact relProjLinear_single_of_mem 𝕜 ⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ c τ.2.1 τ.2.2.1

/-- Relative boundary of a single face `τ ∈ L \ K`. -/
noncomputable def relBoundaryCell [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (τ : RelFace K L (m + 1)) : RelChain K L 𝕜 m :=
  relProjLinear (K := K) 𝕜 m (augBoundaryCell L 𝕜 ⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩)

/-- Relative boundary operator `∂_rel : RelChain K L 𝕜 (m + 1) →ₗ[𝕜] RelChain K L 𝕜 m`. -/
noncomputable def relBoundary [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) : RelChain K L 𝕜 (m + 1) →ₗ[𝕜] RelChain K L 𝕜 m :=
  Finsupp.linearCombination 𝕜 (relBoundaryCell (K := K) (L := L) 𝕜 (m := m))

/-- Action of `relBoundary` on a basis element. -/
@[simp]
theorem relBoundary_single [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (τ : RelFace K L (m + 1)) (c : 𝕜) :
    relBoundary (K := K) (L := L) 𝕜 m (Finsupp.single τ c) = c • relBoundaryCell 𝕜 τ := by
  simp [relBoundary]

/-- Coefficient of `ρ` in `relBoundaryCell 𝕜 τ`. -/
theorem relBoundaryCell_apply [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (𝕜 : Type*) [Ring 𝕜] {m : ℕ} (τ : RelFace K L (m + 1)) (ρ : RelFace K L m) :
    relBoundaryCell 𝕜 τ ρ =
      if h : ∃ a ∈ τ.1, τ.1.erase a = ρ.1 then posSign 𝕜 τ.1 h.choose else 0 := by
  unfold relBoundaryCell
  rw [relProjLinear_apply, augBoundaryCell_apply]

/-- `relProjLinear` commutes with `augBoundary` and `relBoundary`. -/
theorem relProjLinear_comm [LinearOrder V] {K L : PreAbstractSimplicialComplex V} (_hKL : K ≤ L)
    (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    (relBoundary (K := K) (L := L) 𝕜 m).comp (relProjLinear (K := K) 𝕜 (m + 1)) =
      (relProjLinear (K := K) 𝕜 m).comp (augBoundary L 𝕜 m) := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, augBoundary_single, one_smul]
  by_cases h : s.1 ∈ L ∧ s.1 ∉ K
  · rw [relProjLinear_single_of_mem 𝕜 s 1 h.1 h.2, relBoundary_single, one_smul]
    rfl
  · rw [relProjLinear_single_of_notMem 𝕜 s 1 h, map_zero]
    ext ρ
    rw [Finsupp.zero_apply, relProjLinear_apply, augBoundaryCell_apply]
    have hnot : ¬ ∃ a ∈ s.1, s.1.erase a = ρ.1 := by
      rintro ⟨a, ha, her⟩
      have hsL : s.1 ∈ L := s.2.1.resolve_left (Finset.ne_empty_of_mem ha)
      have hsK : s.1 ∈ K := by
        by_contra hnK
        exact h ⟨hsL, hnK⟩
      have hρne : ρ.1.Nonempty := (L.isRelLowerSet_faces ρ.2.1).1
      have hρK : ρ.1 ∈ K :=
        (K.isRelLowerSet_faces hsK).2 (her ▸ Finset.erase_subset a s.1) hρne
      exact ρ.2.2.1 hρK
    simp only [hnot, ↓reduceDIte]

/-- `relBoundary` squares to zero: `∂_rel ∘ ∂_rel = 0`. -/
theorem relBoundary_comp_relBoundary [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (hKL : K ≤ L) (𝕜 : Type*) [Ring 𝕜] (m : ℕ) :
    (relBoundary (K := K) (L := L) 𝕜 m).comp (relBoundary (K := K) (L := L) 𝕜 (m + 1)) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := relProjLinear_surjective (K := K) (L := L) 𝕜 (m + 2) y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have h1 := LinearMap.congr_fun (relProjLinear_comm hKL 𝕜 (m + 1)) x
  have h2 := LinearMap.congr_fun (relProjLinear_comm hKL 𝕜 m) (augBoundary L 𝕜 (m + 1) x)
  have h3 := LinearMap.congr_fun (augBoundary_comp_augBoundary L 𝕜 m) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3
  rw [h1, h2, h3, map_zero]

/-- The relative chain complex `C̃_*(L, K; 𝕜)` as a `FiniteChainComplex`. -/
noncomputable abbrev relChainComplex [Fintype V] [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Field 𝕜] : FiniteChainComplex 𝕜 where
  X m := RelChain K L 𝕜 m
  instAdd _ := inferInstance
  instMod _ := inferInstance
  instFin _ := Module.Finite.of_basis (Finsupp.basisSingleOne)
  d m := relBoundary (K := K) (L := L) 𝕜 m
  d_comp_d m := relBoundary_comp_relBoundary hKL 𝕜 m

/-- Short exact sequence `0 → C̃_*(K) → C̃_*(L) → C̃_*(L, K) → 0` for any `K ≤ L`. -/
noncomputable def relShortExactSeq [Fintype V] [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (𝕜 : Type*) [Field 𝕜] :
    FiniteChainComplex.ShortExactChainSeq
      (augChainComplex K 𝕜) (augChainComplex L 𝕜) (relChainComplex hKL 𝕜) where
  i := augInclusionMap hKL 𝕜
  p :=
    { f := relProjLinear (K := K) 𝕜
      comm := relProjLinear_comm hKL 𝕜 }
  hinj := augInclusionLinear_injective hKL 𝕜
  hsurj := relProjLinear_surjective 𝕜
  hexact := fun m => by
    classical
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      ext τ
      rw [Finsupp.zero_apply, relProjLinear_apply]
      have hnt : ¬(τ.1 = ∅ ∨ τ.1 ∈ K) :=
        not_or.mpr ⟨(L.isRelLowerSet_faces τ.2.1).1.ne_empty, τ.2.2.1⟩
      exact augInclusionLinear_apply_of_notMem hKL 𝕜 x ⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ hnt
    · intro hy
      let x : AugChain K 𝕜 m :=
        Finsupp.equivFunOnFinite.symm fun s => y ⟨s.1, s.2.1.imp id (fun h => hKL h), s.2.2⟩
      refine ⟨x, ?_⟩
      ext t
      change augInclusionLinear hKL 𝕜 m x t = y t
      by_cases htK : t.1 = ∅ ∨ t.1 ∈ K
      · rw [augInclusionLinear_apply_of_mem hKL 𝕜 x t htK]
        rfl
      · rw [augInclusionLinear_apply_of_notMem hKL 𝕜 x t htK]
        push Not at htK
        have htL : t.1 ∈ L := t.2.1.resolve_left htK.1.ne_empty
        have h0 := DFunLike.congr_fun hy ⟨t.1, htL, htK.2, t.2.2⟩
        rw [Finsupp.zero_apply, relProjLinear_apply] at h0
        exact h0.symm

end RelativeQuotient

section AlexanderDualityProof

/-- Parity sign `(-1)^{∑ x ∈ s, x.1}` on subsets of `Fin n`. -/
private def idxSumSign {n : ℕ} (𝕜 : Type*) [Ring 𝕜] (s : Finset (Fin n)) : 𝕜 :=
  (-1 : 𝕜) ^ (∑ x ∈ s, x.1)

private theorem idxSumSign_sq {n : ℕ} (𝕜 : Type*) [Ring 𝕜] (s : Finset (Fin n)) :
    idxSumSign 𝕜 s * idxSumSign 𝕜 s = 1 := by
  unfold idxSumSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Key combinatorial sign identity for Alexander duality on `Fin n`: if `a ∈ σ` and
`τ = insert a σᶜ`, then `posSign σ a * idxSumSign (σ.erase a) = posSign τ a * idxSumSign σ`. -/
private theorem alexander_sign_identity {n : ℕ} (𝕜 : Type*) [CommRing 𝕜]
    {σ τ : Finset (Fin n)} {a : Fin n} (ha : a ∈ σ) (hτ : τ = insert a σᶜ) :
    posSign 𝕜 σ a * idxSumSign 𝕜 (σ.erase a) = posSign 𝕜 τ a * idxSumSign 𝕜 σ := by
  have hsum : ∑ x ∈ σ, x.1 = a.1 + ∑ x ∈ σ.erase a, x.1 :=
    (Finset.add_sum_erase σ (fun x : Fin n => x.1) ha).symm
  have hdisj : Disjoint (σ.filter (· < a)) (τ.filter (· < a)) := by
    rw [Finset.disjoint_left]
    intro x hxσ hxτ
    have hx1 : x ∈ σ := (Finset.mem_filter.mp hxσ).1
    have hxlt : x < a := (Finset.mem_filter.mp hxσ).2
    have hx2 : x ∈ insert a σᶜ := hτ ▸ (Finset.mem_filter.mp hxτ).1
    rcases Finset.mem_insert.mp hx2 with rfl | hxc
    · exact lt_irrefl x hxlt
    · exact Finset.mem_compl.mp hxc hx1
  have hunion : σ.filter (· < a) ∪ τ.filter (· < a) = Finset.Iio a := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio, hτ, Finset.mem_insert,
      Finset.mem_compl]
    constructor
    · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩) <;> exact hlt
    · intro hlt
      by_cases hxσ : x ∈ σ
      · exact Or.inl ⟨hxσ, hlt⟩
      · exact Or.inr ⟨Or.inr hxσ, hlt⟩
  have hcard : (σ.filter (· < a)).card + (τ.filter (· < a)).card = a.1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Fin.card_Iio]
  have hprod : posSign 𝕜 σ a * posSign 𝕜 τ a = (-1 : 𝕜) ^ a.1 := by
    rw [posSign_eq_pow, posSign_eq_pow, ← pow_add, hcard]
  have hps : posSign 𝕜 τ a * posSign 𝕜 τ a = 1 := by
    rw [posSign_eq_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpos_eq : posSign 𝕜 σ a = posSign 𝕜 τ a * (-1 : 𝕜) ^ a.1 := by
    calc posSign 𝕜 σ a = posSign 𝕜 τ a * (posSign 𝕜 σ a * posSign 𝕜 τ a) := by
          rw [mul_left_comm, hps, mul_one]
      _ = posSign 𝕜 τ a * (-1 : 𝕜) ^ a.1 := by rw [hprod]
  rw [hpos_eq]
  unfold idxSumSign
  rw [hsum, pow_add]
  ring

/-- **Combinatorial Alexander Duality** (`main.tex:436`): for any simplicial complex `K` on `Fin n`
(`1 ≤ n`) with `Finset.univ ∉ K` and any `m < n`,
`β̃_{m-1}(K) = β̃_{n - m - 2}(A_K)` (i.e., `reducedBettiNumber K 𝕜 m =
reducedBettiNumber (alexanderDual K) 𝕜 (n - m - 1)`). -/
theorem reducedBettiNumber_alexanderDual {n : ℕ} (hn : 1 ≤ n)
    (K : PreAbstractSimplicialComplex (Fin n)) (hK : Finset.univ ∉ K)
    (𝕜 : Type*) [Field 𝕜] {m : ℕ} (hm : m < n) :
    reducedBettiNumber K 𝕜 m = reducedBettiNumber (alexanderDual K) 𝕜 (n - m - 1) := by
  classical
  have htop_acyc :
      ∀ r, reducedBettiNumber (⊤ : PreAbstractSimplicialComplex (Fin n)) 𝕜 r = 0 :=
    reducedBettiNumber_eq_zero_of_isCone
      ⟨Finset.singleton_nonempty ⟨0, by omega⟩, fun s _ => Finset.insert_nonempty _ s⟩ 𝕜
  have hseq := relShortExactSeq (K := K) (L := (⊤ : PreAbstractSimplicialComplex (Fin n))) le_top 𝕜
  have hquot_eq : (relChainComplex (K := K) (L := ⊤) le_top 𝕜).betti (m + 1) =
      reducedBettiNumber K 𝕜 m :=
    hseq.betti_succ_eq_of_acyclic_mid m (htop_acyc (m + 1)) (htop_acyc m)
  -- Establish `betti_eq_of_dual_iso` between `C = relChainComplex le_top 𝕜` and
  -- `D = augChainComplex (alexanderDual K) 𝕜` with `N = n`.
  let C := relChainComplex (K := K) (L := ⊤) le_top 𝕜
  let D := augChainComplex (alexanderDual K) 𝕜
  have hC_top : Subsingleton (C.X (n + 1)) := by
    have : IsEmpty (RelFace K (⊤ : PreAbstractSimplicialComplex (Fin n)) (n + 1)) :=
      ⟨fun τ => by
        have hle : τ.1.card ≤ n := by simpa using Finset.card_le_univ τ.1
        have heq := τ.2.2.2
        omega⟩
    exact Unique.instSubsingleton
  have hD_top : Subsingleton (D.X (n + 1)) := by
    have : IsEmpty (AugFace (alexanderDual K) (n + 1)) :=
      ⟨fun s => by
        have hle : s.1.card ≤ n := by simpa using Finset.card_le_univ s.1
        have heq := s.2.2
        omega⟩
    exact Unique.instSubsingleton
  let complEquiv : ∀ r, r ≤ n →
      AugFace (alexanderDual K) r ≃ RelFace K (⊤ : PreAbstractSimplicialComplex (Fin n)) (n - r) :=
    fun r hr =>
      { toFun := fun s =>
          ⟨s.1ᶜ, by
            have hcard : s.1ᶜ.card = n - r := by
              rw [Finset.card_compl, Fintype.card_fin, s.2.2]
            rcases s.2.1 with h0 | hdual
            · have hcu : s.1ᶜ = Finset.univ := by rw [h0]; simp
              have hne : s.1ᶜ.Nonempty := by
                rw [hcu]; exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
              exact ⟨hne, hcu ▸ hK, hcard⟩
            · exact ⟨hdual.2.1, hdual.2.2, hcard⟩⟩
        invFun := fun τ =>
          ⟨τ.1ᶜ, by
            have hcard : τ.1ᶜ.card = r := by
              rw [Finset.card_compl, Fintype.card_fin, τ.2.2.2]
              omega
            refine ⟨?_, hcard⟩
            by_cases hne : τ.1ᶜ.Nonempty
            · right
              rw [mem_alexanderDual_iff, compl_compl]
              exact ⟨hne, τ.2.1, τ.2.2.1⟩
            · left
              exact Finset.not_nonempty_iff_eq_empty.mp hne⟩
        left_inv := fun s => Subtype.ext (compl_compl s.1)
        right_inv := fun τ => Subtype.ext (compl_compl τ.1) }
  let e : ∀ r (hr : r ≤ n), D.X r ≃ₗ[𝕜] Module.Dual 𝕜 (C.X (n - r)) := fun r hr =>
    { toFun := fun y =>
        Finsupp.linearCombination 𝕜 fun τ : RelFace K ⊤ (n - r) =>
          y ((complEquiv r hr).symm τ) * idxSumSign 𝕜 ((complEquiv r hr).symm τ).1
      invFun := fun φ =>
        Finsupp.equivFunOnFinite.symm fun s =>
          idxSumSign 𝕜 s.1 * φ (Finsupp.single (complEquiv r hr s) 1)
      map_add' := fun y₁ y₂ => by
        refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          LinearMap.add_apply, smul_eq_mul, one_mul]
        exact add_mul (y₁ ((complEquiv r hr).symm τ)) (y₂ ((complEquiv r hr).symm τ)) _
      map_smul' := fun c y => by
        refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, one_mul]
        exact mul_assoc c (y ((complEquiv r hr).symm τ)) _
      left_inv := fun y => by
        ext s
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        change idxSumSign 𝕜 s.1 *
          (Finsupp.linearCombination 𝕜 (fun τ : RelFace K ⊤ (n - r) =>
            y ((complEquiv r hr).symm τ) * idxSumSign 𝕜 ((complEquiv r hr).symm τ).1)
            (Finsupp.single (complEquiv r hr s) 1)) = y s
        rw [Finsupp.linearCombination_single, one_smul, Equiv.symm_apply_apply]
        calc idxSumSign 𝕜 s.1 * (y s * idxSumSign 𝕜 s.1)
            = y s * (idxSumSign 𝕜 s.1 * idxSumSign 𝕜 s.1) := by ring
          _ = y s := by rw [idxSumSign_sq, mul_one]
      right_inv := fun φ => by
        refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
          smul_eq_mul, one_mul]
        change (idxSumSign 𝕜 ((complEquiv r hr).symm τ).1 *
            φ (Finsupp.single (complEquiv r hr ((complEquiv r hr).symm τ)) 1)) *
            idxSumSign 𝕜 ((complEquiv r hr).symm τ).1 = φ (Finsupp.single τ 1)
        rw [Equiv.apply_symm_apply]
        calc idxSumSign 𝕜 ((complEquiv r hr).symm τ).1 * φ (Finsupp.single τ 1) *
              idxSumSign 𝕜 ((complEquiv r hr).symm τ).1
            = φ (Finsupp.single τ 1) *
                (idxSumSign 𝕜 ((complEquiv r hr).symm τ).1 *
                  idxSumSign 𝕜 ((complEquiv r hr).symm τ).1) := by ring
          _ = φ (Finsupp.single τ 1) := by rw [idxSumSign_sq, mul_one] }
  have he_single : ∀ r (hr : r ≤ n) (s : AugFace (alexanderDual K) r)
      (τ : RelFace K ⊤ (n - r)),
      e r hr (Finsupp.single s 1) (Finsupp.single τ 1) =
        if s.1 = τ.1ᶜ then idxSumSign 𝕜 s.1 else 0 := by
    intro r hr s τ
    change Finsupp.linearCombination 𝕜
        (fun τ' : RelFace K ⊤ (n - r) =>
          (Finsupp.single s (1 : 𝕜)) ((complEquiv r hr).symm τ') *
            idxSumSign 𝕜 ((complEquiv r hr).symm τ').1)
        (Finsupp.single τ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    by_cases hst : s.1 = τ.1ᶜ
    · have hEq : (complEquiv r hr).symm τ = s := Subtype.ext hst.symm
      simp only [hst, ↓reduceIte, hEq, Finsupp.single_eq_same, one_mul]
    · have hne : (complEquiv r hr).symm τ ≠ s := fun h => hst (congrArg Subtype.val h).symm
      simp only [hst, ↓reduceIte, Finsupp.single_eq_of_ne hne, zero_mul]
  have hequivOfEq_single : ∀ {a b : ℕ} (hab : a = b) (τ : RelFace K ⊤ a),
      C.equivOfEq hab (Finsupp.single τ 1) =
        Finsupp.single ⟨τ.1, τ.2.1, τ.2.2.1, hab ▸ τ.2.2.2⟩ (1 : 𝕜) := by
    rintro a _ rfl τ
    exact C.equivOfEq_rfl (Finsupp.single τ 1)
  have hadj : ∀ (r : ℕ) (hr : r < n) (y : D.X (r + 1)) (x : C.X (n - (r + 1) + 1)),
      e r (Nat.le_of_lt hr) (D.d r y) (C.equivOfEq (by omega) x) =
        e (r + 1) hr y (C.d (n - (r + 1)) x) := by
    intro r hr y x
    have hEqIdx : n - (r + 1) + 1 = n - r := by omega
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | single σ c =>
      rw [← Finsupp.smul_single_one σ c]
      simp only [map_smul, LinearMap.smul_apply]
      refine congrArg (c • ·) ?_
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single τ d =>
        rw [← Finsupp.smul_single_one τ d]
        simp only [map_smul]
        refine congrArg (d • ·) ?_
        let τ' : RelFace K ⊤ (n - r) := ⟨τ.1, τ.2.1, τ.2.2.1, hEqIdx ▸ τ.2.2.2⟩
        rw [hequivOfEq_single hEqIdx τ]
        change e r (Nat.le_of_lt hr) (augBoundary (alexanderDual K) 𝕜 r (Finsupp.single σ 1))
            (Finsupp.single τ' 1) =
          e (r + 1) hr (Finsupp.single σ 1) (relBoundary 𝕜 (n - (r + 1)) (Finsupp.single τ 1))
        simp only [augBoundary_single, relBoundary_single, one_smul]
        have hLHS :
            e r (Nat.le_of_lt hr) (augBoundaryCell (alexanderDual K) 𝕜 σ) (Finsupp.single τ' 1) =
              augBoundaryCell (alexanderDual K) 𝕜 σ ((complEquiv r (Nat.le_of_lt hr)).symm τ') *
                idxSumSign 𝕜 ((complEquiv r (Nat.le_of_lt hr)).symm τ').1 := by
          change Finsupp.linearCombination 𝕜
              (fun τ₀ : RelFace K ⊤ (n - r) =>
                augBoundaryCell (alexanderDual K) 𝕜 σ ((complEquiv r (Nat.le_of_lt hr)).symm τ₀) *
                  idxSumSign 𝕜 ((complEquiv r (Nat.le_of_lt hr)).symm τ₀).1)
              (Finsupp.single τ' 1) = _
          rw [Finsupp.linearCombination_single, one_smul]
        have hRHS :
            e (r + 1) hr (Finsupp.single σ 1) (relBoundaryCell 𝕜 τ) =
              relBoundaryCell 𝕜 τ (complEquiv (r + 1) hr σ) * idxSumSign 𝕜 σ.1 := by
          have hlin : ∀ u : RelChain K ⊤ 𝕜 (n - (r + 1)),
              e (r + 1) hr (Finsupp.single σ 1) u =
                u (complEquiv (r + 1) hr σ) * idxSumSign 𝕜 σ.1 := by
            intro u
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add u₁ u₂ ih₁ ih₂ => simp only [map_add, Finsupp.add_apply, ih₁, ih₂, add_mul]
            | single ρ k =>
              rw [← Finsupp.smul_single_one ρ k, map_smul, Finsupp.smul_apply, smul_eq_mul,
                he_single (r + 1) hr σ ρ]
              by_cases hρ : σ.1 = ρ.1ᶜ
              · have hEq : complEquiv (r + 1) hr σ = ρ :=
                  Subtype.ext (by change σ.1ᶜ = ρ.1; rw [hρ, compl_compl])
                simp [hρ, hEq]
              · have hne : complEquiv (r + 1) hr σ ≠ ρ := by
                  intro h
                  apply hρ
                  have h1 : σ.1ᶜ = ρ.1 := congrArg Subtype.val h
                  rw [← h1, compl_compl]
                simp [hρ, Finsupp.single_eq_of_ne hne]
          exact hlin (relBoundaryCell 𝕜 τ)
        rw [hLHS, hRHS, augBoundaryCell_apply, relBoundaryCell_apply]
        have hiff :
            (∃ a ∈ σ.1, σ.1.erase a = τ.1ᶜ) ↔ (∃ a ∈ τ.1, τ.1.erase a = σ.1ᶜ) := by
          constructor
          · rintro ⟨a, haσ, her⟩
            have haτ : a ∈ τ.1 := by
              have hnot : a ∉ τ.1ᶜ := her ▸ Finset.notMem_erase a σ.1
              simpa using hnot
            refine ⟨a, haτ, ?_⟩
            ext x
            simp only [Finset.mem_erase, Finset.mem_compl]
            have hher := Finset.ext_iff.mp her x
            simp only [Finset.mem_erase, Finset.mem_compl] at hher
            by_cases hxa : x = a
            · subst hxa; simp [haσ]
            · simp only [ne_eq, hxa, not_false_eq_true, true_and] at hher ⊢
              exact (not_iff_comm.mp hher.symm).symm
          · rintro ⟨a, haτ, her⟩
            have haσ : a ∈ σ.1 := by
              have hnot : a ∉ σ.1ᶜ := her ▸ Finset.notMem_erase a τ.1
              simpa using hnot
            refine ⟨a, haσ, ?_⟩
            ext x
            simp only [Finset.mem_erase, Finset.mem_compl]
            have hher := Finset.ext_iff.mp her x
            simp only [Finset.mem_erase, Finset.mem_compl] at hher
            by_cases hxa : x = a
            · subst hxa; simp [haτ]
            · simp only [ne_eq, hxa, not_false_eq_true, true_and] at hher ⊢
              exact (not_iff_comm.mp hher.symm).symm
        have hc1 : ((complEquiv r (Nat.le_of_lt hr)).symm τ').1 = τ.1ᶜ := rfl
        have hc2 : (complEquiv (r + 1) hr σ).1 = σ.1ᶜ := rfl
        by_cases hex1 : ∃ a ∈ σ.1, σ.1.erase a = τ.1ᶜ
        · have hex2 : ∃ a ∈ τ.1, τ.1.erase a = σ.1ᶜ := hiff.mp hex1
          have hex1' : ∃ a ∈ σ.1, σ.1.erase a = ((complEquiv r (Nat.le_of_lt hr)).symm τ').1 :=
            hc1.symm ▸ hex1
          have hex2' : ∃ a ∈ τ.1, τ.1.erase a = (complEquiv (r + 1) hr σ).1 := hc2.symm ▸ hex2
          simp only [hex1', hex2', ↓reduceDIte]
          obtain ⟨ha1, her1⟩ := hex1'.choose_spec
          obtain ⟨ha2, her2⟩ := hex2'.choose_spec
          set a₁ := hex1'.choose
          set a₂ := hex2'.choose
          change posSign 𝕜 σ.1 a₁ * idxSumSign 𝕜 ((complEquiv r (Nat.le_of_lt hr)).symm τ').1 =
            posSign 𝕜 τ.1 a₂ * idxSumSign 𝕜 σ.1
          rw [hc1]
          rw [hc1] at her1; rw [hc2] at her2
          have hch_eq : a₂ = a₁ := by
            by_contra hne
            have hmem : a₁ ∈ τ.1.erase a₂ := by
              refine Finset.mem_erase.mpr ⟨Ne.symm hne, ?_⟩
              have : a₁ ∉ τ.1ᶜ := her1 ▸ Finset.notMem_erase _ _
              simpa using this
            rw [her2, Finset.mem_compl] at hmem
            exact hmem ha1
          rw [hch_eq, ← her1]
          have hτ_eq : τ.1 = insert a₁ σ.1ᶜ := by
            rw [← her2, hch_eq, Finset.insert_erase (by
              have : a₁ ∉ τ.1ᶜ := her1 ▸ Finset.notMem_erase _ _
              simpa using this)]
          exact alexander_sign_identity 𝕜 ha1 hτ_eq
        · have hex2 : ¬∃ a ∈ τ.1, τ.1.erase a = σ.1ᶜ := fun h => hex1 (hiff.mpr h)
          have hex1' : ¬∃ a ∈ σ.1, σ.1.erase a = ((complEquiv r (Nat.le_of_lt hr)).symm τ').1 :=
            fun h => hex1 (hc1 ▸ h)
          have hex2' : ¬∃ a ∈ τ.1, τ.1.erase a = (complEquiv (r + 1) hr σ).1 :=
            fun h => hex2 (hc2 ▸ h)
          simp only [hex1', hex2', ↓reduceDIte, zero_mul]
  have hdual := FiniteChainComplex.betti_eq_of_dual_iso hC_top hD_top e hadj (r := n - m - 1)
    (by omega)
  have hsub : n - (n - m - 1) = m + 1 := by omega
  rw [hsub, hquot_eq] at hdual
  exact hdual.symm

end AlexanderDualityProof

section CoBipartiteSuspension

/-- Ordered non-edges `u < v` with `¬G.Adj u v` of a graph `G` on `Fin n`. -/
abbrev NonEdge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ ¬G.Adj p.1 p.2}

/-- Finite-type instance on `NonEdge G`. -/
noncomputable local instance instFintypeNonEdge {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype (NonEdge G) := by
  classical
  exact Subtype.fintype _

/-- The dense co-bipartite graph `H̄` on `Fin n ⊕ NonEdge G` (`main.tex:441`):
both parts `Fin n` and `NonEdge G` are cliques, and `inl u` is adjacent to `inr e` iff
`u ∉ {e.1.1, e.1.2}` (equivalently `u ∈ F_e = V \ e`). -/
@[expose] def alexanderCoBipartiteGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n ⊕ NonEdge G) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => u ≠ v
    | Sum.inr e₁, Sum.inr e₂ => e₁ ≠ e₂
    | Sum.inl u, Sum.inr e => u ≠ e.1.1 ∧ u ≠ e.1.2
    | Sum.inr e, Sum.inl u => u ≠ e.1.1 ∧ u ≠ e.1.2
  symm := ⟨by rintro (u | e) (v | f) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (u | e) <;> simp⟩

/-- Left-left adjacency in `alexanderCoBipartiteGraph G`. -/
theorem alexanderCoBipartiteGraph_adj_inl_inl {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (alexanderCoBipartiteGraph G).Adj (Sum.inl u) (Sum.inl v) ↔ u ≠ v := Iff.rfl

/-- Right-right adjacency in `alexanderCoBipartiteGraph G`. -/
theorem alexanderCoBipartiteGraph_adj_inr_inr {n : ℕ} (G : SimpleGraph (Fin n))
    (e₁ e₂ : NonEdge G) :
    (alexanderCoBipartiteGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ e₁ ≠ e₂ := Iff.rfl

/-- Left-right adjacency in `alexanderCoBipartiteGraph G`. -/
theorem alexanderCoBipartiteGraph_adj_inl_inr {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (e : NonEdge G) :
    (alexanderCoBipartiteGraph G).Adj (Sum.inl u) (Sum.inr e) ↔ u ≠ e.1.1 ∧ u ≠ e.1.2 := Iff.rfl

/-- Right-left adjacency in `alexanderCoBipartiteGraph G`. -/
theorem alexanderCoBipartiteGraph_adj_inr_inl {n : ℕ} (G : SimpleGraph (Fin n)) (e : NonEdge G)
    (u : Fin n) :
    (alexanderCoBipartiteGraph G).Adj (Sum.inr e) (Sum.inl u) ↔ u ≠ e.1.1 ∧ u ≠ e.1.2 := Iff.rfl

/-- Canonical linear order on `Fin n ⊕ NonEdge G` placing all left vertices before all right
vertices, ordered canonically within each part. -/
@[instance_reducible]
def coBipLinearOrder {n : ℕ} (G : SimpleGraph (Fin n)) :
    LinearOrder (Fin n ⊕ NonEdge G) :=
  let lo := LinearOrder.lift'
    (fun x : Fin n ⊕ NonEdge G =>
      match x with
      | Sum.inl u => u.1
      | Sum.inr e => n + e.1.1.1 * n + e.1.2.1)
    (by
      rintro (u | e₁) (v | e₂) h <;> dsimp only at h
      · exact congrArg Sum.inl (Fin.ext h)
      · omega
      · omega
      · have hlt1 := e₁.1.2.2; have hlt2 := e₂.1.2.2
        have h1 : e₁.1.1.1 = e₂.1.1.1 := by nlinarith
        have h2 : e₁.1.2.1 = e₂.1.2.1 := by nlinarith
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))))
  { lo with
    toDecidableEq := inferInstance
    compare := fun a b => @compareOfLessAndEq _ a b lo.toLT (lo.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq := fun _ _ => rfl }

/-- Left projection `σ_L ⊆ Fin n` of a vertex subset `σ ⊆ Fin n ⊕ NonEdge G`. -/
noncomputable def leftPart {n : ℕ} {G : SimpleGraph (Fin n)} (σ : Finset (Fin n ⊕ NonEdge G)) :
    Finset (Fin n) :=
  σ.preimage Sum.inl Sum.inl_injective.injOn

private theorem mem_leftPart {n : ℕ} {G : SimpleGraph (Fin n)} {σ : Finset (Fin n ⊕ NonEdge G)}
    {u : Fin n} : u ∈ leftPart σ ↔ Sum.inl u ∈ σ :=
  Finset.mem_preimage

private theorem leftPart_subset_leftPart {n : ℕ} {G : SimpleGraph (Fin n)}
    {τ σ : Finset (Fin n ⊕ NonEdge G)} (h : τ ⊆ σ) : leftPart τ ⊆ leftPart σ :=
  fun _ hu => mem_leftPart.mpr (h (mem_leftPart.mp hu))

private theorem coBipLinearOrder_inl_lt_inl {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    @LT.lt _ (coBipLinearOrder G).toLT (Sum.inl u) (Sum.inl v) ↔ u < v := by
  change u.1 < v.1 ↔ u < v
  exact Fin.lt_def.symm

private theorem leftPart_insert_inr {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableEq (Fin n ⊕ NonEdge G)]
    (σ : Finset (Fin n ⊕ NonEdge G)) (e : NonEdge G) :
    leftPart (insert (Sum.inr e) σ) = leftPart σ := by
  ext u
  simp [mem_leftPart]

private theorem leftPart_erase_inr {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableEq (Fin n ⊕ NonEdge G)]
    (σ : Finset (Fin n ⊕ NonEdge G)) (e : NonEdge G) :
    leftPart (σ.erase (Sum.inr e)) = leftPart σ := by
  ext u
  simp [mem_leftPart]

private theorem leftPart_erase_inl {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableEq (Fin n ⊕ NonEdge G)]
    (σ : Finset (Fin n ⊕ NonEdge G)) (u : Fin n) :
    leftPart (σ.erase (Sum.inl u)) = (leftPart σ).erase u := by
  ext v
  simp [mem_leftPart]

/-- Characterization of cliques in `alexanderCoBipartiteGraph G`: a nonempty subset `σ` is a
clique iff no right-vertex `e ∈ σ` has an endpoint in `leftPart σ`. -/
theorem mem_cliqueComplex_alexanderCoBipartite_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {σ : Finset (Fin n ⊕ NonEdge G)} :
    σ ∈ cliqueComplex (alexanderCoBipartiteGraph G) ↔
      σ.Nonempty ∧ ∀ e : NonEdge G, Sum.inr e ∈ σ → e.1.1 ∉ leftPart σ ∧ e.1.2 ∉ leftPart σ := by
  rw [mem_cliqueComplex_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hcl e he
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hadj := hcl (mem_leftPart.mp h1) he (by simp)
      exact hadj.1 rfl
    · have hadj := hcl (mem_leftPart.mp h2) he (by simp)
      exact hadj.2 rfl
  · intro h x hx y hy hxy
    cases x with
    | inl u =>
      cases y with
      | inl v => exact fun heq => hxy (congrArg Sum.inl heq)
      | inr e =>
        have he := h e hy
        exact ⟨fun h1 => he.1 (mem_leftPart.mpr (h1 ▸ hx)),
          fun h2 => he.2 (mem_leftPart.mpr (h2 ▸ hx))⟩
    | inr e =>
      cases y with
      | inl u =>
        have he := h e hx
        exact ⟨fun h1 => he.1 (mem_leftPart.mpr (h1 ▸ hy)),
          fun h2 => he.2 (mem_leftPart.mpr (h2 ▸ hy))⟩
      | inr e' => exact fun heq => hxy (congrArg Sum.inr heq)

/-- Filtration subcomplex `Q_r = {σ ∈ Cl(H̄) | σ_L = ∅ ∨ (σ_L ∈ A_G ∧ |σ_L| ≤ r)}`. -/
private def coBipSubcomplex {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    PreAbstractSimplicialComplex (Fin n ⊕ NonEdge G) where
  faces := {σ ∈ (cliqueComplex (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex |
    leftPart σ = ∅ ∨
      (leftPart σ ∈ alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex ∧
        (leftPart σ).card ≤ r)}
  isRelLowerSet_faces := fun σ ⟨hσH, hσL⟩ =>
    ⟨((cliqueComplex
        (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex.isRelLowerSet_faces hσH).1,
      fun τ hτσ hτne => by
        refine ⟨((cliqueComplex
          (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex.isRelLowerSet_faces
          hσH).2 hτσ hτne, ?_⟩
        have hsubL : leftPart τ ⊆ leftPart σ := leftPart_subset_leftPart hτσ
        by_cases hτL : (leftPart τ).Nonempty
        · right
          rcases hσL with h0 | ⟨hAG, hle⟩
          · exfalso
            obtain ⟨u, hu⟩ := hτL
            exact Finset.notMem_empty u (h0 ▸ hsubL hu)
          · exact ⟨((alexanderDual
              (cliqueComplex G).toPreAbstractSimplicialComplex).isRelLowerSet_faces
              hAG).2 hsubL hτL, (Finset.card_le_card hsubL).trans hle⟩
        · left
          exact Finset.not_nonempty_iff_eq_empty.mp hτL⟩

private theorem coBipSubcomplex_le_succ {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) :
    coBipSubcomplex G r ≤ coBipSubcomplex G (r + 1) :=
  fun _ ⟨hH, hL⟩ => ⟨hH, hL.imp id fun ⟨hAG, hc⟩ => ⟨hAG, by omega⟩⟩

/-- Sign cancellation when inserting `v ∉ s` and erasing `a ∈ s`. -/
private theorem posSign_insert_cancel {V : Type*} [LinearOrder V] {𝕜 : Type*} [CommRing 𝕜]
    (s : Finset V) {v a : V} (hv : v ∉ s) (ha : a ∈ s) :
    posSign 𝕜 (insert v s) v * posSign 𝕜 (insert v s) a +
      posSign 𝕜 s a * posSign 𝕜 (insert v (s.erase a)) v = 0 := by
  have hne : a ≠ v := fun h => hv (h ▸ ha)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (insert v s).filter (· < a) = s.filter (· < a) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hya⟩ => ⟨hy.resolve_left (fun h => lt_asymm hlt (h ▸ hya)), hya⟩,
        fun ⟨hy, hya⟩ => ⟨Or.inr hy, hya⟩⟩
    have h2 : insert a ((insert v (s.erase a)).filter (· < v)) = (insert v s).filter (· < v) := by
      ext y; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      refine ⟨by rintro (rfl | ⟨hvy | ⟨_, hy⟩, hyv⟩)
                 · exact ⟨Or.inr ha, hlt⟩
                 · exact (lt_irrefl v (hvy ▸ hyv)).elim
                 · exact ⟨Or.inr hy, hyv⟩,
        by rintro ⟨hvy | hy, hyv⟩
           · exact (lt_irrefl v (hvy ▸ hyv)).elim
           · by_cases hya : y = a
             · exact Or.inl hya
             · exact Or.inr ⟨Or.inr ⟨hya, hy⟩, hyv⟩⟩
    have hcard : ((insert v s).filter (· < v)).card =
        ((insert v (s.erase a)).filter (· < v)).card + 1 := by
      rw [← h2, Finset.card_insert_of_notMem (by simp [hne])]
    rw [posSign_eq_pow, posSign_eq_pow, posSign_eq_pow, posSign_eq_pow, h1, hcard, pow_succ]
    ring
  · have h1 : (insert v s).filter (· < a) = insert v (s.filter (· < a)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hya⟩ => hy.imp id (fun h => ⟨h, hya⟩),
        fun hy => hy.elim (fun h => ⟨Or.inl h, h ▸ hgt⟩) (fun ⟨h, hya⟩ => ⟨Or.inr h, hya⟩)⟩
    have hcard : ((insert v s).filter (· < a)).card = (s.filter (· < a)).card + 1 := by
      rw [h1, Finset.card_insert_of_notMem (fun h => hv (Finset.mem_filter.mp h).1)]
    have h2 : (insert v (s.erase a)).filter (· < v) = (insert v s).filter (· < v) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨by rintro ⟨hvy | ⟨_, hy⟩, hyv⟩
                · exact (lt_irrefl v (hvy ▸ hyv)).elim
                · exact ⟨Or.inr hy, hyv⟩,
        by rintro ⟨hvy | hy, hyv⟩
           · exact (lt_irrefl v (hvy ▸ hyv)).elim
           · exact ⟨Or.inr ⟨ne_of_lt (lt_trans hyv hgt), hy⟩, hyv⟩⟩
    rw [posSign_eq_pow, posSign_eq_pow, posSign_eq_pow, posSign_eq_pow, h2, hcard, pow_succ]
    ring

/-- Inductive step: each filtration layer `coBipSubcomplex G r ≤ coBipSubcomplex G (r + 1)` has
acyclic relative chain complex. -/
private theorem coBipSubcomplex_rel_acyc {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    [LinearOrder (Fin n ⊕ NonEdge G)] (𝕜 : Type*) [Field 𝕜] (r : ℕ) :
    ∀ j, (relChainComplex (coBipSubcomplex_le_succ G r) 𝕜).betti j = 0 := by
  let AG := alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex
  let Hbar := (cliqueComplex (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex
  have hexists_nonEdge : ∀ τ : Finset (Fin n), (τ = ∅ ∨ τ ∈ AG) →
      ∃ e : NonEdge G, e.1.1 ∉ τ ∧ e.1.2 ∉ τ := by
    intro τ hτ
    rcases hτ with rfl | hmem
    · have hnot : ¬G.IsClique ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := fun hcl =>
        hG (mem_cliqueComplex_iff.mpr ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, hcl⟩)
      simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_univ,
        true_implies, not_forall] at hnot
      obtain ⟨u, v, huv, hnadj⟩ := hnot
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨⟨(u, v), hlt, hnadj⟩, by simp, by simp⟩
      · exact ⟨⟨(v, u), hgt, fun h => hnadj h.symm⟩, by simp, by simp⟩
    · obtain ⟨_, u, v, huv, hnadj, hu, hv⟩ := mem_alexanderDual_cliqueComplex_iff.mp hmem
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨⟨(u, v), hlt, hnadj⟩, hu, hv⟩
      · exact ⟨⟨(v, u), hgt, fun h => hnadj h.symm⟩, hv, hu⟩
  let Q := coBipSubcomplex G
  let R := relChainComplex (coBipSubcomplex_le_succ G r) 𝕜
  have hrel_char : ∀ {k} (σ : RelFace (Q r) (Q (r + 1)) k),
      leftPart σ.1 ∈ AG ∧ (leftPart σ.1).card = r + 1 := by
    intro k σ
    rcases σ.2.1.2 with h0 | ⟨hAG, hle1⟩
    · exact (σ.2.2.1 ⟨σ.2.1.1, Or.inl h0⟩).elim
    · have hgt : ¬(leftPart σ.1).card ≤ r := fun hc => σ.2.2.1 ⟨σ.2.1.1, Or.inr ⟨hAG, hc⟩⟩
      exact ⟨hAG, by omega⟩
  let apexOf : Finset (Fin n) → NonEdge G := fun τ => by
    classical
    exact if h : τ ∈ AG then (hexists_nonEdge τ (Or.inr h)).choose
      else (hexists_nonEdge ∅ (Or.inl rfl)).choose
  have hapex_spec : ∀ {τ : Finset (Fin n)} (hτ : τ ∈ AG),
      (apexOf τ).1.1 ∉ τ ∧ (apexOf τ).1.2 ∉ τ := by
    intro τ hτ
    classical
    simp only [apexOf, hτ, ↓reduceDIte]
    exact (hexists_nonEdge τ (Or.inr hτ)).choose_spec
  have hinsert : ∀ {k} (σ : RelFace (Q r) (Q (r + 1)) k),
      Sum.inr (apexOf (leftPart σ.1)) ∉ σ.1 →
        insert (Sum.inr (apexOf (leftPart σ.1))) σ.1 ∈ Q (r + 1) ∧
          insert (Sum.inr (apexOf (leftPart σ.1))) σ.1 ∉ Q r ∧
          (insert (Sum.inr (apexOf (leftPart σ.1))) σ.1).card = k + 1 := by
    intro k σ hns
    obtain ⟨hAG, hcardL⟩ := hrel_char σ
    have hspec := hapex_spec hAG
    have hH : insert (Sum.inr (apexOf (leftPart σ.1))) σ.1 ∈ Hbar := by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_cliqueComplex_alexanderCoBipartite_iff]
      refine ⟨Finset.insert_nonempty _ σ.1, fun e he => ?_⟩
      rw [leftPart_insert_inr]
      rcases Finset.mem_insert.mp he with hEq | heσ
      · cases Sum.inr.inj hEq
        exact hspec
      · exact (mem_cliqueComplex_alexanderCoBipartite_iff.mp σ.2.1.1).2 e heσ
    refine ⟨⟨hH, Or.inr ⟨by rw [leftPart_insert_inr]; exact hAG,
      by rw [leftPart_insert_inr]; omega⟩⟩, ?_,
      by rw [Finset.card_insert_of_notMem hns, σ.2.2.2]⟩
    rintro ⟨_, h0 | ⟨_, hle0⟩⟩
    · rw [leftPart_insert_inr] at h0
      have hne := (AG.isRelLowerSet_faces hAG).1
      rw [h0] at hne
      exact Finset.not_nonempty_empty hne
    · rw [leftPart_insert_inr] at hle0
      omega
  have herase_inr : ∀ {k} (σ : RelFace (Q r) (Q (r + 1)) (k + 1)) {e : NonEdge G},
      Sum.inr e ∈ σ.1 →
        σ.1.erase (Sum.inr e) ∈ Q (r + 1) ∧
          σ.1.erase (Sum.inr e) ∉ Q r ∧
          (σ.1.erase (Sum.inr e)).card = k := by
    intro k σ e he
    obtain ⟨hAG, hcardL⟩ := hrel_char σ
    have hne : (σ.1.erase (Sum.inr e)).Nonempty := by
      obtain ⟨u, hu⟩ := (AG.isRelLowerSet_faces hAG).1
      exact ⟨Sum.inl u, Finset.mem_erase.mpr ⟨Sum.inl_ne_inr, mem_leftPart.mp hu⟩⟩
    have hH : σ.1.erase (Sum.inr e) ∈ Hbar :=
      (Hbar.isRelLowerSet_faces σ.2.1.1).2 (Finset.erase_subset _ _) hne
    refine ⟨⟨hH, Or.inr ⟨by rw [leftPart_erase_inr]; exact hAG,
      by rw [leftPart_erase_inr]; omega⟩⟩, ?_,
      by rw [Finset.card_erase_of_mem he, σ.2.2.2]; omega⟩
    rintro ⟨_, h0 | ⟨_, hle0⟩⟩
    · rw [leftPart_erase_inr] at h0
      have hne' := (AG.isRelLowerSet_faces hAG).1
      rw [h0] at hne'
      exact Finset.not_nonempty_empty hne'
    · rw [leftPart_erase_inr] at hle0
      omega
  have herase_inl_mem : ∀ {k} (σ : RelFace (Q r) (Q (r + 1)) (k + 1)) {u : Fin n},
      Sum.inl u ∈ σ.1 →
        σ.1.erase (Sum.inl u) = ∅ ∨ σ.1.erase (Sum.inl u) ∈ Q r := by
    intro k σ u hu
    obtain ⟨hAG, hcardL⟩ := hrel_char σ
    by_cases hne : (σ.1.erase (Sum.inl u)).Nonempty
    · right
      have hH : σ.1.erase (Sum.inl u) ∈ Hbar :=
        (Hbar.isRelLowerSet_faces σ.2.1.1).2 (Finset.erase_subset _ _) hne
      refine ⟨hH, ?_⟩
      have huL : u ∈ leftPart σ.1 := mem_leftPart.mpr hu
      by_cases hneL : ((leftPart σ.1).erase u).Nonempty
      · right
        rw [leftPart_erase_inl]
        exact ⟨(AG.isRelLowerSet_faces hAG).2 (Finset.erase_subset u _) hneL,
          by rw [Finset.card_erase_of_mem huL, hcardL]; omega⟩
      · left
        rw [leftPart_erase_inl]
        exact Finset.not_nonempty_iff_eq_empty.mp hneL
    · left
      exact Finset.not_nonempty_iff_eq_empty.mp hne
  let coneCell : ∀ {k}, RelFace (Q r) (Q (r + 1)) k → RelChain (Q r) (Q (r + 1)) 𝕜 (k + 1) :=
    fun σ =>
      let v : Fin n ⊕ NonEdge G := Sum.inr (apexOf (leftPart σ.1))
      if h : v ∉ σ.1 then
        posSign 𝕜 (insert v σ.1) v • Finsupp.single ⟨insert v σ.1, hinsert σ h⟩ (1 : 𝕜)
      else 0
  let hmap : ∀ k, RelChain (Q r) (Q (r + 1)) 𝕜 k →ₗ[𝕜]
      RelChain (Q r) (Q (r + 1)) 𝕜 (k + 1) :=
    fun k => Finsupp.linearCombination 𝕜 (coneCell (k := k))
  let relTerm : ∀ {j} (τ : RelFace (Q r) (Q (r + 1)) (j + 1)),
      {x // x ∈ τ.1} → RelChain (Q r) (Q (r + 1)) 𝕜 j := fun {j} τ x =>
    match x with
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr e, he⟩ =>
      posSign 𝕜 τ.1 (Sum.inr e) •
        Finsupp.single (⟨τ.1.erase (Sum.inr e), herase_inr τ he⟩ : RelFace (Q r) (Q (r + 1)) j) 1
  have hrel_bdry_eq : ∀ {j} (τ : RelFace (Q r) (Q (r + 1)) (j + 1)),
      relBoundaryCell 𝕜 τ = ∑ x ∈ τ.1.attach, relTerm τ x := by
    intro j τ
    unfold relBoundaryCell
    rw [augBoundaryCell_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul]
    rcases x with ⟨u | e, hxmem⟩
    · have hmem := herase_inl_mem τ hxmem
      have hnot : ¬((augErase (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace (Q (r + 1)) (j + 1))
          hxmem).1 ∈ Q (r + 1) ∧
          (augErase (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace (Q (r + 1)) (j + 1))
          hxmem).1 ∉ Q r) := by
        rintro ⟨hQ1, hnQ0⟩
        have heq : (augErase (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace (Q (r + 1)) (j + 1))
            hxmem).1 = τ.1.erase (Sum.inl u) := by
          ext y; simp [augErase_val]
        rw [heq] at hQ1 hnQ0
        rcases hmem with h0 | hQr
        · exact (Finset.not_nonempty_empty (h0 ▸ ((Q (r + 1)).isRelLowerSet_faces hQ1).1))
        · exact hnQ0 hQr
      rw [relProjLinear_single_of_notMem 𝕜 _ 1 hnot, smul_zero]
    · have her := herase_inr τ hxmem
      have heq : (augErase (⟨τ.1, Or.inr τ.2.1, τ.2.2.2⟩ : AugFace (Q (r + 1)) (j + 1))
          hxmem).1 = τ.1.erase (Sum.inr e) := by
        ext y; simp [augErase_val]
      rw [relProjLinear_single_of_mem 𝕜 _ 1 (heq ▸ her.1) (heq ▸ her.2.1)]
      dsimp only [relTerm]
      congr 1
      exact congrArg (fun f => Finsupp.single f (1 : 𝕜)) (Subtype.ext heq)
  have hhom : ∀ {k} (σ : RelFace (Q r) (Q (r + 1)) k),
      relBoundary (K := Q r) (L := Q (r + 1)) 𝕜 k (hmap k (Finsupp.single σ 1)) +
        (match k, σ with
          | 0, _ => 0
          | j + 1, σ' =>
            hmap j (relBoundary (K := Q r) (L := Q (r + 1)) 𝕜 j (Finsupp.single σ' 1))) =
        Finsupp.single σ 1 := by
    intro k σ
    let v : Fin n ⊕ NonEdge G := Sum.inr (apexOf (leftPart σ.1))
    have hmap_single : ∀ {j} (u : RelFace (Q r) (Q (r + 1)) j) (c : 𝕜),
        hmap j (Finsupp.single u c) = c • coneCell u := fun u c => by simp [hmap]
    rw [hmap_single, one_smul]
    by_cases hvσ : v ∈ σ.1
    · have hcz : coneCell σ = 0 := by simp [coneCell, v, hvσ]
      rw [hcz, map_zero, zero_add]
      cases k with
      | zero =>
        exfalso
        have h0 : σ.1 = ∅ := Finset.card_eq_zero.mp σ.2.2.2
        exact Finset.notMem_empty v (h0 ▸ hvσ)
      | succ j =>
        dsimp only
        rw [relBoundary_single, one_smul, hrel_bdry_eq, map_sum]
        rw [Finset.sum_eq_single ⟨v, hvσ⟩]
        · dsimp only [relTerm]
          rw [map_smul, hmap_single, one_smul]
          let σ' : RelFace (Q r) (Q (r + 1)) j := ⟨σ.1.erase v, herase_inr σ hvσ⟩
          have hL_eq : leftPart σ'.1 = leftPart σ.1 := leftPart_erase_inr σ.1 _
          have hnv : v ∉ σ'.1 := Finset.notMem_erase v σ.1
          have hnv' : Sum.inr (apexOf (leftPart σ'.1)) ∉ σ'.1 := by rw [hL_eq]; exact hnv
          have hcs' : coneCell σ' =
              posSign 𝕜 (insert v σ'.1) v •
                Finsupp.single ⟨insert v σ'.1, by
                  have hi := hinsert σ' hnv'; rwa [hL_eq] at hi⟩ (1 : 𝕜) := by
            simp only [coneCell, hL_eq, v, hnv, not_false_eq_true, ↓reduceDIte]
          change posSign 𝕜 σ.1 v • coneCell σ' = Finsupp.single σ 1
          rw [hcs', smul_smul]
          have hins_eq : (⟨insert v σ'.1, by
            have hi := hinsert σ' hnv'; rwa [hL_eq] at hi⟩ : RelFace (Q r) (Q (r + 1)) (j + 1)) =
            σ := Subtype.ext (Finset.insert_erase hvσ)
          rw [hins_eq, show insert v σ'.1 = σ.1 from Finset.insert_erase hvσ]
          have hsq : posSign 𝕜 σ.1 v * posSign 𝕜 σ.1 v = 1 := by
            rw [posSign_eq_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hsq, one_smul]
        · intro x _ hne
          rcases x with ⟨u | e, hxmem⟩
          · simp [relTerm]
          · dsimp only [relTerm]
            rw [map_smul, hmap_single, one_smul]
            let σ' : RelFace (Q r) (Q (r + 1)) j := ⟨σ.1.erase (Sum.inr e), herase_inr σ hxmem⟩
            have hL_eq : leftPart σ'.1 = leftPart σ.1 := leftPart_erase_inr σ.1 e
            have hv_mem : Sum.inr (apexOf (leftPart σ'.1)) ∈ σ'.1 := by
              rw [hL_eq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hvσ⟩
            have hcz' : coneCell σ' = 0 := by simp [coneCell, hv_mem]
            change posSign 𝕜 σ.1 (Sum.inr e) • coneCell σ' = 0
            rw [hcz', smul_zero]
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    · have hcs : coneCell σ =
          posSign 𝕜 (insert v σ.1) v •
            Finsupp.single ⟨insert v σ.1, hinsert σ hvσ⟩ (1 : 𝕜) := by
        simp only [coneCell, v, hvσ, not_false_eq_true, ↓reduceDIte]
      rw [hcs, map_smul, relBoundary_single, one_smul]
      let σv : RelFace (Q r) (Q (r + 1)) (k + 1) := ⟨insert v σ.1, hinsert σ hvσ⟩
      have hterm_v : posSign 𝕜 σv.1 v • relTerm σv ⟨v, Finset.mem_insert_self v σ.1⟩ =
          Finsupp.single σ 1 := by
        dsimp only [relTerm]
        rw [smul_smul]
        have hsq : posSign 𝕜 σv.1 v * posSign 𝕜 σv.1 v = 1 := by
          rw [posSign_eq_pow, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have her : (⟨σv.1.erase v, herase_inr σv (Finset.mem_insert_self v σ.1)⟩ :
            RelFace (Q r) (Q (r + 1)) k) = σ := Subtype.ext (Finset.erase_insert hvσ)
        rw [hsq, one_smul, her]
      cases k with
      | zero =>
        exfalso
        have h0 : σ.1 = ∅ := Finset.card_eq_zero.mp σ.2.2.2
        exact Finset.not_nonempty_empty (h0 ▸ ((Q (r + 1)).isRelLowerSet_faces σ.2.1).1)
      | succ j =>
        dsimp only
        rw [relBoundary_single, one_smul]
        change posSign 𝕜 σv.1 v • relBoundaryCell 𝕜 σv + hmap j (relBoundaryCell 𝕜 σ) =
          Finsupp.single σ 1
        rw [hrel_bdry_eq σv, hrel_bdry_eq σ, Finset.smul_sum, map_sum]
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_attach σv.1 ⟨v, Finset.mem_insert_self v σ.1⟩)]
        have herased :
            ∑ x ∈ σv.1.attach.erase ⟨v, Finset.mem_insert_self v σ.1⟩,
                posSign 𝕜 σv.1 v • relTerm σv x =
              ∑ x ∈ σ.1.attach,
                posSign 𝕜 σv.1 v • relTerm σv ⟨x.1, Finset.mem_insert_of_mem x.2⟩ := by
          symm
          refine Finset.sum_bij
            (fun x _ => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ : {y // y ∈ σv.1}))
            (fun x _ => Finset.mem_erase.mpr
              ⟨fun h => by
                have hxv : x.1 = v := congrArg (Subtype.val : {y // y ∈ σv.1} → _) h
                exact hvσ (hxv ▸ x.2),
                Finset.mem_attach _ _⟩)
            (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {y // y ∈ σv.1} → _) h))
            (fun b hb => by
              have hne : b.1 ≠ v := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
              exact ⟨⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hne⟩,
                Finset.mem_attach _ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hterm_v, herased, add_assoc]
        suffices hcancel :
            ∑ x ∈ σ.1.attach, posSign 𝕜 σv.1 v • relTerm σv ⟨x.1, Finset.mem_insert_of_mem x.2⟩ +
              ∑ x ∈ σ.1.attach, hmap j (relTerm σ x) = 0 by
          rw [hcancel, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases x with ⟨u | e, hxmem⟩
        · simp [relTerm]
        · dsimp only [relTerm]
          rw [map_smul, hmap_single, one_smul]
          let σ' : RelFace (Q r) (Q (r + 1)) j := ⟨σ.1.erase (Sum.inr e), herase_inr σ hxmem⟩
          have hL_eq : leftPart σ'.1 = leftPart σ.1 := leftPart_erase_inr σ.1 e
          have hnv' : v ∉ σ'.1 := fun h => hvσ (Finset.erase_subset _ _ h)
          have hne_ev : (Sum.inr e : Fin n ⊕ NonEdge G) ≠ v := fun h => hvσ (h ▸ hxmem)
          have hcs' : coneCell σ' =
              posSign 𝕜 (insert v σ'.1) v •
                Finsupp.single ⟨insert v σ'.1, by
                  have hi := hinsert σ' (by rw [hL_eq]; exact hnv')
                  rwa [hL_eq] at hi⟩ (1 : 𝕜) := by
            simp only [coneCell, hL_eq, v, hnv', not_false_eq_true, ↓reduceDIte]
          change posSign 𝕜 σv.1 v • (posSign 𝕜 σv.1 (Sum.inr e) •
              Finsupp.single ⟨σv.1.erase (Sum.inr e), _⟩ 1) +
            posSign 𝕜 σ.1 (Sum.inr e) • coneCell σ' = 0
          rw [hcs', smul_smul, smul_smul]
          have hface_eq :
              (⟨insert v σ'.1, by
                have hi := hinsert σ' (by rw [hL_eq]; exact hnv')
                rwa [hL_eq] at hi⟩ : RelFace (Q r) (Q (r + 1)) (j + 1)) =
                ⟨σv.1.erase (Sum.inr e),
                  herase_inr σv (Finset.mem_insert_of_mem hxmem)⟩ := by
            apply Subtype.ext
            change insert v (σ.1.erase (Sum.inr e)) = (insert v σ.1).erase (Sum.inr e)
            rw [Finset.erase_insert_of_ne hne_ev.symm]
          rw [hface_eq, ← add_smul]
          have hsign :
              posSign 𝕜 σv.1 v * posSign 𝕜 σv.1 (Sum.inr e) +
                posSign 𝕜 σ.1 (Sum.inr e) * posSign 𝕜 (insert v (σ.1.erase (Sum.inr e))) v =
              0 := by
            convert posSign_insert_cancel (𝕜 := 𝕜) σ.1 hvσ hxmem using 2
            · congr 1 <;> exact congrArg (fun t => posSign 𝕜 t _) (by ext y; simp [σv])
            · congr 1
              exact congrArg (fun t => posSign 𝕜 t v) (by ext y; simp)
          rw [show σ'.1 = σ.1.erase (Sum.inr e) from rfl, hsign, zero_smul]
  intro j
  rw [FiniteChainComplex.betti_eq_zero_iff]
  intro x
  refine Quotient.inductionOn' x fun z => ?_
  rw [Submodule.Quotient.mk''_eq_mk, Submodule.Quotient.mk_eq_zero,
    FiniteChainComplex.mem_boundariesInCycles_iff]
  refine ⟨hmap j z.1, ?_⟩
  have hlin : ∀ u : RelChain (Q r) (Q (r + 1)) 𝕜 j,
      relBoundary (K := Q r) (L := Q (r + 1)) 𝕜 j (hmap j u) +
        (match j, u with
          | 0, _ => 0
          | l + 1, u' => hmap l (relBoundary (K := Q r) (L := Q (r + 1)) 𝕜 l u')) = u := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => cases j <;> simp
    | add u₁ u₂ ih₁ ih₂ =>
      cases j with
      | zero => simp only [map_add, add_zero] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
      | succ l => simp only [map_add] at ih₁ ih₂ ⊢; rw [add_add_add_comm, ih₁, ih₂]
    | single σ c =>
      rw [← Finsupp.smul_single_one]
      cases j with
      | zero => simpa only [map_smul, add_zero] using congrArg (c • ·) (hhom σ)
      | succ l => simpa only [map_smul, smul_add] using congrArg (c • ·) (hhom σ)
  have hz := hlin z.1
  cases j with
  | zero => dsimp only at hz; simpa only [add_zero] using hz
  | succ l =>
    dsimp only at hz
    have hdz : relBoundary (K := Q r) (L := Q (r + 1)) 𝕜 l z.1 = 0 := z.2
    rw [hdz, map_zero, add_zero] at hz
    exact hz

/-- **Co-Bipartite Suspension Isomorphism** (`main.tex:442`): for any non-complete graph `G` on
`Fin n` (`1 ≤ n`), equipped with `coBipLinearOrder G`,
`β̃_m(Cl(H̄)) = β̃_{m-1}(A_G)` (i.e., `reducedBettiNumber (Cl(H̄)) 𝕜 (m + 1) =
reducedBettiNumber (A_G) 𝕜 m`) for all `m : ℕ`. -/
theorem reducedBettiNumber_alexanderCoBipartite {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    let _ := coBipLinearOrder G
    reducedBettiNumber (cliqueComplex (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex
        𝕜 (m + 1) =
      reducedBettiNumber
        (alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex) 𝕜 m := by
  let _ : LinearOrder (Fin n ⊕ NonEdge G) := coBipLinearOrder G
  let AG := alexanderDual (cliqueComplex G).toPreAbstractSimplicialComplex
  let Hbar := (cliqueComplex (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex
  let P : PreAbstractSimplicialComplex (Fin n ⊕ NonEdge G) :=
    restrictComplex Hbar (Set.range Sum.inl)
  have hP_acyc : ∀ r, reducedBettiNumber P 𝕜 r = 0 := by
    have h0 : IsConeApex P (Sum.inl ⟨0, by omega⟩) := by
      refine ⟨mem_restrictComplex_iff.mpr
          ⟨(cliqueComplex (alexanderCoBipartiteGraph G)).singleton_mem _,
            fun w hw => ⟨⟨0, by omega⟩, (Finset.mem_singleton.mp hw).symm⟩⟩,
        fun σ hσP => ?_⟩
      obtain ⟨_, hσP⟩ := mem_restrictComplex_iff.mp hσP
      refine mem_restrictComplex_iff.mpr ⟨?_, fun w hw => ?_⟩
      · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_cliqueComplex_alexanderCoBipartite_iff]
        refine ⟨Finset.insert_nonempty _ σ, fun e he => ?_⟩
        rcases Finset.mem_insert.mp he with hEq | heσ
        · exact (Sum.inl_ne_inr hEq.symm).elim
        · obtain ⟨u, hu⟩ := hσP (Sum.inr e) heσ
          exact (Sum.inl_ne_inr hu).elim
      · rcases Finset.mem_insert.mp hw with rfl | hwσ
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact hσP w hwσ
    exact reducedBettiNumber_eq_zero_of_isCone h0 𝕜
  let Q := coBipSubcomplex G
  have hQ0_acyc : ∀ j, reducedBettiNumber (Q 0) 𝕜 j = 0 := by
    have hnot : ¬G.IsClique ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := fun hcl =>
      hG (mem_cliqueComplex_iff.mpr ⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, hcl⟩)
    simp only [SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, Finset.mem_univ,
      true_implies, not_forall] at hnot
    obtain ⟨u, v, huv, hnadj⟩ := hnot
    have he₀ : Nonempty (NonEdge G) :=
      (lt_or_gt_of_ne huv).elim (fun h => ⟨⟨(u, v), h, hnadj⟩⟩)
        (fun h => ⟨⟨(v, u), h, fun ha => hnadj ha.symm⟩⟩)
    obtain ⟨e₀⟩ := he₀
    have hcone : IsConeApex (Q 0) (Sum.inr e₀) := by
      refine ⟨⟨(cliqueComplex (alexanderCoBipartiteGraph G)).singleton_mem _, Or.inl (by
        ext w; simp [mem_leftPart])⟩, fun σ ⟨_, hσL⟩ => ?_⟩
      have hL0 : leftPart σ = ∅ := by
        rcases hσL with h0 | ⟨hAG, hle⟩
        · exact h0
        · exfalso
          have hpos : 0 < (leftPart σ).card := Finset.card_pos.mpr (AG.isRelLowerSet_faces hAG).1
          omega
      refine ⟨?_, Or.inl (by rw [leftPart_insert_inr, hL0])⟩
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_cliqueComplex_alexanderCoBipartite_iff]
      refine ⟨Finset.insert_nonempty _ σ, fun _ _ => ?_⟩
      rw [leftPart_insert_inr, hL0]; simp
    exact reducedBettiNumber_eq_zero_of_isCone hcone 𝕜
  have hQr_acyc : ∀ r j, reducedBettiNumber (Q r) 𝕜 j = 0 := by
    intro r
    induction r with
    | zero => exact hQ0_acyc
    | succ r ih =>
      intro j
      exact (relShortExactSeq (coBipSubcomplex_le_succ G r) 𝕜).betti_eq_zero_of_acyclic_ends j
        (ih j) (@coBipSubcomplex_rel_acyc n hn G hG (coBipLinearOrder G) 𝕜 _ r j)
  -- Now `P ⊔ Q n = Hbar`, and `P ⊓ Q n ≅ AG`!
  have hsup : P ⊔ Q n = Hbar := by
    apply le_antisymm
    · exact sup_le (fun _ h => (mem_restrictComplex_iff.mp h).1) (fun _ h => h.1)
    · intro σ hσ
      by_cases hR : ∃ e : NonEdge G, Sum.inr e ∈ σ
      · right
        obtain ⟨e, he⟩ := hR
        refine ⟨hσ, ?_⟩
        by_cases hneL : (leftPart σ).Nonempty
        · right
          have hcl := (mem_cliqueComplex_alexanderCoBipartite_iff.mp hσ).2 e he
          exact ⟨mem_alexanderDual_cliqueComplex_iff.mpr
              ⟨hneL, e.1.1, e.1.2, ne_of_lt e.2.1, e.2.2, hcl.1, hcl.2⟩,
            by simpa using Finset.card_le_univ (leftPart σ)⟩
        · left
          exact Finset.not_nonempty_iff_eq_empty.mp hneL
      · left
        refine mem_restrictComplex_iff.mpr ⟨hσ, fun x hx => ?_⟩
        cases x with
        | inl u => exact ⟨u, rfl⟩
        | inr e => exact (hR ⟨e, hx⟩).elim
  have hinter_eq : ∀ j, reducedBettiNumber (P ⊓ Q n) 𝕜 j = reducedBettiNumber AG 𝕜 j := by
    intro j
    let faceEquiv : ∀ k, AugFace AG k ≃ AugFace (P ⊓ Q n) k := fun k =>
      { toFun := fun s =>
          ⟨s.1.map ⟨Sum.inl, Sum.inl_injective⟩, by
            refine ⟨?_, by rw [Finset.card_map, s.2.2]⟩
            rcases s.2.1 with h0 | hAG
            · left; simp [h0]
            · right
              have hne :
                  (s.1.map ⟨(Sum.inl : Fin n → Fin n ⊕ NonEdge G), Sum.inl_injective⟩).Nonempty :=
                (AG.isRelLowerSet_faces hAG).1.map
              have hH : s.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∈ Hbar := by
                rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
                  mem_cliqueComplex_alexanderCoBipartite_iff]
                refine ⟨hne, fun e he => ?_⟩
                rw [Finset.mem_map] at he
                obtain ⟨_, _, hEq⟩ := he
                exact (Sum.inl_ne_inr hEq).elim
              have hL : leftPart
                  (s.1.map ⟨(Sum.inl : Fin n → Fin n ⊕ NonEdge G), Sum.inl_injective⟩) = s.1 := by
                ext u; simp [mem_leftPart]
              refine ⟨mem_restrictComplex_iff.mpr ⟨hH, fun x hx => ?_⟩,
                ⟨hH, Or.inr ⟨by rw [hL]; exact hAG,
                  by rw [hL]; simpa using Finset.card_le_univ s.1⟩⟩⟩
              rw [Finset.mem_map] at hx
              obtain ⟨u, _, rfl⟩ := hx
              exact ⟨u, rfl⟩⟩
        invFun := fun σ =>
          ⟨leftPart σ.1, by
            have hsub : ∀ x ∈ σ.1, ∃ u : Fin n, Sum.inl u = x := by
              intro x hx
              rcases σ.2.1 with h0 | hPQ
              · rw [h0] at hx; exact (Finset.notMem_empty x hx).elim
              · exact (mem_restrictComplex_iff.mp hPQ.1).2 x hx
            have hmap : (leftPart σ.1).map ⟨Sum.inl, Sum.inl_injective⟩ = σ.1 := by
              ext x
              simp only [Finset.mem_map, mem_leftPart, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨u, hu, rfl⟩; exact hu
              · intro hx
                obtain ⟨u, rfl⟩ := hsub x hx
                exact ⟨u, hx, rfl⟩
            have hcard : (leftPart σ.1).card = k := by
              rw [← Finset.card_map ⟨Sum.inl, Sum.inl_injective⟩, hmap, σ.2.2]
            refine ⟨?_, hcard⟩
            rcases σ.2.1 with h0 | hPQ
            · left; simp [leftPart, h0]
            · rcases hPQ.2.2 with hL0 | ⟨hAG, _⟩
              · left; exact hL0
              · right; exact hAG⟩
        left_inv := fun s => Subtype.ext (by ext u; simp [mem_leftPart])
        right_inv := fun σ => Subtype.ext (by
          ext x; simp only [Finset.mem_map, mem_leftPart, Function.Embedding.coeFn_mk]
          refine ⟨fun ⟨u, hu, hx⟩ => hx ▸ hu, fun hx => ?_⟩
          rcases σ.2.1 with h0 | hPQ
          · exact (Finset.notMem_empty x (h0 ▸ hx)).elim
          · obtain ⟨u, rfl⟩ := (mem_restrictComplex_iff.mp hPQ.1).2 x hx
            exact ⟨u, hx, rfl⟩) }
    let eqv : ∀ k, AugChain AG 𝕜 k ≃ₗ[𝕜] AugChain (P ⊓ Q n) 𝕜 k := fun k =>
      Finsupp.domLCongr (R := 𝕜) (M := 𝕜) (faceEquiv k)
    have hcomm : ∀ k x,
        augBoundary (P ⊓ Q n) 𝕜 k (eqv (k + 1) x) = eqv k (augBoundary AG 𝕜 k x) := by
      intro k x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single s c =>
        simp only [eqv, Finsupp.domLCongr_single, augBoundary_single, map_smul]
        congr 1
        rw [augBoundaryCell_eq_sum, augBoundaryCell_eq_sum, map_sum]
        symm
        refine Finset.sum_bij
          (fun a _ => ⟨Sum.inl a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun a₁ _ a₂ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
          (fun b _ => by
            obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp b.2
            exact ⟨⟨a, ha⟩, Finset.mem_attach _ _, Subtype.ext hab⟩)
          (fun a _ => ?_)
        simp only [map_smul, Finsupp.domLCongr_single]
        have hsign : posSign 𝕜 (faceEquiv (k + 1) s).1 (Sum.inl a.1) = posSign 𝕜 s.1 a.1 := by
          rw [posSign_eq_pow, posSign_eq_pow]
          congr 1
          have hEq :
              @Finset.filter _ (fun x => @LT.lt _ (coBipLinearOrder G).toLT x (Sum.inl a.1))
                (fun x => (coBipLinearOrder G).toDecidableLT x (Sum.inl a.1))
                (faceEquiv (k + 1) s).1 =
              (s.1.filter (· < a.1)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            ext x
            simp only [faceEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨⟨y, hy, hx⟩, hlt⟩ => ⟨y, ⟨hy,
                (coBipLinearOrder_inl_lt_inl G y a.1).mp (hx ▸ hlt)⟩, hx⟩,
              fun ⟨y, ⟨hy, hlt⟩, hx⟩ => ⟨⟨y, hy, hx⟩,
                hx ▸ (coBipLinearOrder_inl_lt_inl G y a.1).mpr hlt⟩⟩
          rw [hEq, Finset.card_map]
        have her :
            augErase (faceEquiv (k + 1) s) (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩) =
              faceEquiv k (augErase s a.2) := by
          apply Subtype.ext; ext x
          simp only [augErase_val, faceEquiv, Equiv.coe_fn_mk, Finset.mem_erase, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨hne, y, hy, hx⟩ => ⟨y, ⟨fun h => hne (hx ▸ congrArg Sum.inl h), hy⟩, hx⟩,
            fun ⟨y, ⟨hne, hy⟩, hx⟩ => ⟨fun h => hne (Sum.inl.inj (hx.trans h)), y, hy, hx⟩⟩
        rw [hsign, her]
    exact (FiniteChainComplex.betti_eq_of_iso
      (A := augChainComplex AG 𝕜) (B := augChainComplex (P ⊓ Q n) 𝕜) eqv hcomm j).symm
  change reducedBettiNumber Hbar 𝕜 (m + 1) = reducedBettiNumber AG 𝕜 m
  rw [← hsup, reducedBettiNumber_sup_eq_of_acyclic 𝕜 m
    (hP_acyc (m + 1)) (hP_acyc m) (hQr_acyc n (m + 1)) (hQr_acyc n m), hinter_eq m]

/-- **Combined Reduced Homology Equivalence** (`main.tex:445`, exact in reduced homology):
for any non-complete graph `G` on `Fin n` (`1 ≤ n`) and any `m < n`,
`β̃_{m-1}(Cl(G)) = β̃_{n - m - 1}(Cl(H̄))`. -/
theorem reducedBettiNumber_eq_alexanderCoBipartite {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    (𝕜 : Type*) [Field 𝕜] {m : ℕ} (hm : m < n) :
    let _ := coBipLinearOrder G
    reducedBettiNumber (cliqueComplex G).toPreAbstractSimplicialComplex 𝕜 m =
      reducedBettiNumber
        (cliqueComplex (alexanderCoBipartiteGraph G)).toPreAbstractSimplicialComplex 𝕜 (n - m) := by
  let _ := coBipLinearOrder G
  rw [reducedBettiNumber_alexanderDual hn (cliqueComplex G).toPreAbstractSimplicialComplex hG 𝕜 hm]
  have hsub : n - m = (n - m - 1) + 1 := by omega
  rw [hsub]
  exact (reducedBettiNumber_alexanderCoBipartite hn G hG 𝕜 (n - m - 1)).symm

/-- **Combined Unreduced Homology Equivalence** (`main.tex:445`):
for any non-complete graph `G` on `Fin n` (`1 ≤ n`) and any `1 ≤ k` with `k + 3 ≤ n`,
`β_k(Cl(G)) = β_{n - k - 2}(Cl(H̄))` (for any linear order on the vertices of `H̄`). -/
theorem simplicialBettiNumber_eq_alexanderCoBipartite {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    [LinearOrder (Fin n ⊕ NonEdge G)] (𝕜 : Type) [Field 𝕜]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 3 ≤ n) :
    simplicialBettiNumber (cliqueComplex G) 𝕜 k =
      simplicialBettiNumber (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 (n - k - 2) := by
  have hord := simplicialBettiNumber_congr_order
    (K := cliqueComplex (alexanderCoBipartiteGraph G)) (𝕜 := 𝕜)
    (o₁ := coBipLinearOrder G) (o₂ := ‹LinearOrder (Fin n ⊕ NonEdge G)›) (n - k - 2)
  refine Eq.trans ?_ hord
  let _ := coBipLinearOrder G
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : n - (j + 1) - 2 = (n - (j + 1) - 3) + 1 := by omega
  have h2 : n - (j + 2) = (n - (j + 1) - 3) + 2 := by omega
  rw [← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber (cliqueComplex G) 𝕜 j,
    reducedBettiNumber_eq_alexanderCoBipartite hn G hG 𝕜 (m := j + 2) (by omega), h2,
    @reducedBettiNumber_succ_succ_eq_simplicialBettiNumber _ _ (coBipLinearOrder G)
      (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 _ (n - (j + 1) - 3), ← h1]

/-- **Exact boundary relation at `k = 0`** (`## Formalization Notes` for `main.tex:445,447`):
for every non-complete graph `G` on `n ≥ 3` vertices, `β_0(Cl(G)) = β_{n - 2}(Cl(H̄)) + 1`, so the
unreduced identity `β_0(Cl(G)) = β_{n - 2}(Cl(H̄))` is always off by `1`. -/
theorem simplicialBettiNumber_zero_alexanderCoBipartite {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    [LinearOrder (Fin n ⊕ NonEdge G)] (𝕜 : Type) [Field 𝕜] :
    simplicialBettiNumber (cliqueComplex G) 𝕜 0 =
      simplicialBettiNumber (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 (n - 2) + 1 := by
  have hord := simplicialBettiNumber_congr_order
    (K := cliqueComplex (alexanderCoBipartiteGraph G)) (𝕜 := 𝕜)
    (o₁ := coBipLinearOrder G) (o₂ := ‹LinearOrder (Fin n ⊕ NonEdge G)›) (n - 2)
  refine Eq.trans ?_ (congrArg (· + 1) hord)
  let _ := coBipLinearOrder G
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : n - 1 = (n - 3) + 2 := by omega
  have h2 : n - 2 = (n - 3) + 1 := by omega
  rw [← reducedBettiNumber_one_add_one (cliqueComplex G) 𝕜,
    reducedBettiNumber_eq_alexanderCoBipartite (by omega) G hG 𝕜 (m := 1) (by omega), h1,
    @reducedBettiNumber_succ_succ_eq_simplicialBettiNumber _ _ (coBipLinearOrder G)
      (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 _ (n - 3), ← h2]

/-- **Exact boundary relation at `k = n - 2`** (`## Formalization Notes` for `main.tex:445,447`):
for every non-complete graph `G` on `n ≥ 3` vertices, `β_{n - 2}(Cl(G)) + 1 = β_0(Cl(H̄))`, so the
unreduced identity `β_{n - 2}(Cl(G)) = β_0(Cl(H̄))` is always off by `1`. -/
theorem simplicialBettiNumber_sub_two_alexanderCoBipartite {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : Finset.univ ∉ cliqueComplex G)
    [LinearOrder (Fin n ⊕ NonEdge G)] (𝕜 : Type) [Field 𝕜] :
    simplicialBettiNumber (cliqueComplex G) 𝕜 (n - 2) + 1 =
      simplicialBettiNumber (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 0 := by
  have hord := simplicialBettiNumber_congr_order
    (K := cliqueComplex (alexanderCoBipartiteGraph G)) (𝕜 := 𝕜)
    (o₁ := coBipLinearOrder G) (o₂ := ‹LinearOrder (Fin n ⊕ NonEdge G)›) 0
  refine Eq.trans ?_ hord
  let _ := coBipLinearOrder G
  have : Nonempty (Fin n ⊕ NonEdge G) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h1 : n - 2 = (n - 3) + 1 := by omega
  have h2 : n - ((n - 3) + 2) = 1 := by omega
  rw [h1, ← reducedBettiNumber_succ_succ_eq_simplicialBettiNumber (cliqueComplex G) 𝕜 (n - 3),
    reducedBettiNumber_eq_alexanderCoBipartite (by omega) G hG 𝕜 (m := (n - 3) + 2) (by omega),
    h2, @reducedBettiNumber_one_add_one _ _ (coBipLinearOrder G) _
      (cliqueComplex (alexanderCoBipartiteGraph G)) 𝕜 _]

end CoBipartiteSuspension

end Papers.arxiv_2209_14286
