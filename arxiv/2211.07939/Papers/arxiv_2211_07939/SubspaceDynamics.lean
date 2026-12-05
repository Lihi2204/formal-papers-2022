module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Basic

/-!
# Subspace Linear Dynamics

Formalizes Section 1 (*Introduction and Preliminaries*) of M. R. Azimi and Z. Naghdi,
*Subspace-hypercyclic conditional type operators on $L^p$-spaces* (`arXiv:2211.07939`,
`main.tex:98-137`), together with general linear-dynamics results for closed non-trivial
subspaces $M \le E$ with $T(E) \subseteq M$, including the subspace Bès–Peris theorem.

## Main declarations

- `Papers.arxiv_2211_07939.orbit`, `IsSubspaceHypercyclicVector`, `IsSubspaceHypercyclic`,
  `IsSubspaceTransitive`, `IsSubspaceTopologicallyMixing`, `IsSubspaceWeaklyMixing`,
  `SatisfiesSubspaceHypercyclicityCriterion`: Subspace linear dynamics notions (`main.tex:98-135`).
- `Papers.arxiv_2211_07939.IsSubspaceTransitive.isSubspaceHypercyclic`,
  `Papers.arxiv_2211_07939.SatisfiesSubspaceHypercyclicityCriterion.isSubspaceHypercyclic`:
  Madore–Martínez-Avendaño Baire category transitivity and criterion theorems (`main.tex:125-135`).
- `Papers.arxiv_2211_07939.noIsolatedPoints_of_nontrivial_submodule`,
  `Papers.arxiv_2211_07939.IsSubspaceHypercyclic.exists_mem_subspace_hypercyclic`,
  `Papers.arxiv_2211_07939.IsSubspaceHypercyclic.denseRange_on_subspace`,
  `Papers.arxiv_2211_07939.IsSubspaceTopologicallyMixing.denseRange_on_subspace`,
  `Papers.arxiv_2211_07939.IsSubspaceWeaklyMixing.satisfiesSubspaceHypercyclicityCriterion`,
  `Papers.arxiv_2211_07939.IsSubspaceHypercyclic.not_of_bounded_orbit`,
  `Papers.arxiv_2211_07939.not_isHypercyclic_of_range_subset_closed_proper_subspace`:
  Range-invariant subspace linear dynamics and subspace Bès–Peris theorem.
-/

public section

namespace Papers.arxiv_2211_07939

open Filter Topology Set TopologicalSpace

/-! ## Subspace Linear Dynamics (`main.tex:98-137`) -/

section SubspaceDynamics

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The orbit $\mathrm{orb}(T, x) := \{T^n x : n = 0, 1, 2, \dots\}$ of a vector $x \in E$ under
a continuous linear operator $T : E \to E$.

Source correspondence: Section 1 (`main.tex:99-103`). -/
def orbit (T : E →L[𝕜] E) (x : E) : Set E :=
  Set.range fun n : ℕ ↦ (T ^ n) x

lemma orbit_def (T : E →L[𝕜] E) (x : E) :
    orbit T x = Set.range fun n : ℕ ↦ (T ^ n) x := by rfl

@[simp]
lemma mem_orbit_iff {T : E →L[𝕜] E} {x y : E} :
    y ∈ orbit T x ↔ ∃ n : ℕ, (T ^ n) x = y := by rfl

lemma self_mem_orbit (T : E →L[𝕜] E) (x : E) : x ∈ orbit T x :=
  ⟨0, by simp⟩

lemma pow_apply_mem_orbit (T : E →L[𝕜] E) (x : E) (n : ℕ) : (T ^ n) x ∈ orbit T x :=
  ⟨n, rfl⟩

/-- A vector $x \in E$ is a subspace-hypercyclic vector for $T$ with respect to a subspace $M \le E$
if $M$ is closed and non-trivial and $\mathrm{orb}(T, x) \cap M$ is dense in $M$ (in the subspace
topology of $M$).

Source correspondence: Section 1 (`main.tex:103-107`). -/
def IsSubspaceHypercyclicVector (T : E →L[𝕜] E) (M : Submodule 𝕜 E) (x : E) : Prop :=
  IsClosed (M : Set E) ∧ Nontrivial M ∧ Dense ((Subtype.val : M → E) ⁻¹' orbit T x)

lemma isSubspaceHypercyclicVector_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) (x : E) :
    IsSubspaceHypercyclicVector T M x = (IsClosed (M : Set E) ∧ Nontrivial M ∧
      Dense ((Subtype.val : M → E) ⁻¹' orbit T x)) := by rfl

@[simp]
lemma isSubspaceHypercyclicVector_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} {x : E} :
    IsSubspaceHypercyclicVector T M x ↔ IsClosed (M : Set E) ∧ Nontrivial M ∧
      Dense ((Subtype.val : M → E) ⁻¹' orbit T x) := by rfl

/-- An operator $T : E \to E$ is subspace-hypercyclic with respect to a subspace $M \le E$
($M$-hypercyclic) if there exists a subspace-hypercyclic vector $x \in E$ for $T$ with respect
to $M$.

Source correspondence: Section 1 (`main.tex:103-107`). -/
def IsSubspaceHypercyclic (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  ∃ x : E, IsSubspaceHypercyclicVector T M x

lemma isSubspaceHypercyclic_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsSubspaceHypercyclic T M = ∃ x : E, IsSubspaceHypercyclicVector T M x := by rfl

@[simp]
lemma isSubspaceHypercyclic_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsSubspaceHypercyclic T M ↔ ∃ x : E, IsSubspaceHypercyclicVector T M x := by rfl

/-- An operator $T : E \to E$ is subspace-transitive with respect to a closed non-trivial subspace
$M \le E$ if for any non-empty open sets $U, V \subseteq M$, there exists $n \in \mathbb{N}$ such
that $T^{-n}(U) \cap V$ contains a non-empty open subset of $M$.

Source correspondence: Section 1 (`main.tex:107-110`). -/
def IsSubspaceTransitive (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsClosed (M : Set E) ∧ Nontrivial M ∧
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
        W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V

lemma isSubspaceTransitive_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsSubspaceTransitive T M = (IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
          W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V) := by rfl

@[simp]
lemma isSubspaceTransitive_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsSubspaceTransitive T M ↔ IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
          W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V := by rfl

/-- An operator $T : E \to E$ is subspace-topologically mixing with respect to a closed non-trivial
subspace $M \le E$ if for any non-empty open sets $U, V \subseteq M$, there exists
$N \in \mathbb{N}$ such that for all $n \ge N$, $T^{-n}(U) \cap V$ contains a non-empty open
subset of $M$.

Source correspondence: Section 1 (`main.tex:110-114`). -/
def IsSubspaceTopologicallyMixing (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsClosed (M : Set E) ∧ Nontrivial M ∧
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
        W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V

lemma isSubspaceTopologicallyMixing_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsSubspaceTopologicallyMixing T M = (IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
          W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V) := by rfl

@[simp]
lemma isSubspaceTopologicallyMixing_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsSubspaceTopologicallyMixing T M ↔ IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ N : ℕ, ∀ n ≥ N, ∃ W : Set M, IsOpen W ∧ W.Nonempty ∧
          W ⊆ ((Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U))) ∩ V := by rfl

/-- Every subspace-topologically mixing operator is subspace-transitive.

Source correspondence: Section 1 (`main.tex:107-114`). -/
theorem IsSubspaceTopologicallyMixing.isSubspaceTransitive
    {T : E →L[𝕜] E} {M : Submodule 𝕜 E} (h : IsSubspaceTopologicallyMixing T M) :
    IsSubspaceTransitive T M := by
  rcases h with ⟨hclosed, hnt, hmix⟩
  refine ⟨hclosed, hnt, fun U V hU hUne hV hVne ↦ ?_⟩
  rcases hmix U V hU hUne hV hVne with ⟨N, hN⟩
  exact ⟨N, hN N le_rfl⟩

/-- An operator $T : E \to E$ is subspace-weakly mixing with respect to $M \le E$ if $T \oplus T$
is subspace-hypercyclic with respect to $M \oplus M$.

Source correspondence: Section 1 (`main.tex:114-116`). -/
def IsSubspaceWeaklyMixing (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsSubspaceHypercyclic (T.prodMap T) (M.prod M)

lemma isSubspaceWeaklyMixing_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsSubspaceWeaklyMixing T M = IsSubspaceHypercyclic (T.prodMap T) (M.prod M) := by rfl

@[simp]
lemma isSubspaceWeaklyMixing_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsSubspaceWeaklyMixing T M ↔ IsSubspaceHypercyclic (T.prodMap T) (M.prod M) := by rfl

/-- Kitai-type subspace-hypercyclicity criterion of Madore and Martínez-Avendaño: there exist
dense subsets $D_1, D_2 \subseteq M$ and a strictly increasing sequence of positive integers
$(n_k)$ such that (1) $T^{n_k} x \to 0$ for all $x \in D_1$, (2) for each $y \in D_2$, there
exists a sequence $(x_k)$ in $M$ such that $x_k \to 0$ and $T^{n_k} x_k \to y$, and (3) $M$ is
invariant under $T^{n_k}$ for all $k \in \mathbb{N}$.

Source correspondence: Section 1 (`main.tex:123-135`, Madore and Martínez-Avendaño
\cite[Theorem 3.6]{mad}). -/
def SatisfiesSubspaceHypercyclicityCriterion (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsClosed (M : Set E) ∧ Nontrivial M ∧
    ∃ (D₁ D₂ : Set M) (n : ℕ → ℕ),
      Dense D₁ ∧ Dense D₂ ∧ StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ x ∈ D₁, Tendsto (fun k ↦ (T ^ (n k)) (x : E)) atTop (nhds 0)) ∧
      (∀ y ∈ D₂, ∃ x : ℕ → M, Tendsto (fun k ↦ (x k : E)) atTop (nhds 0) ∧
        Tendsto (fun k ↦ (T ^ (n k)) (x k : E)) atTop (nhds (y : E))) ∧
      (∀ k, ∀ x ∈ M, (T ^ (n k)) x ∈ M)

lemma satisfiesSubspaceHypercyclicityCriterion_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    SatisfiesSubspaceHypercyclicityCriterion T M = (IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∃ (D₁ D₂ : Set M) (n : ℕ → ℕ), Dense D₁ ∧ Dense D₂ ∧ StrictMono n ∧ (∀ k, 0 < n k) ∧
        (∀ x ∈ D₁, Tendsto (fun k ↦ (T ^ (n k)) (x : E)) atTop (nhds 0)) ∧
        (∀ y ∈ D₂, ∃ x : ℕ → M, Tendsto (fun k ↦ (x k : E)) atTop (nhds 0) ∧
          Tendsto (fun k ↦ (T ^ (n k)) (x k : E)) atTop (nhds (y : E))) ∧
        (∀ k, ∀ x ∈ M, (T ^ (n k)) x ∈ M)) := by rfl

@[simp]
lemma satisfiesSubspaceHypercyclicityCriterion_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    SatisfiesSubspaceHypercyclicityCriterion T M ↔ IsClosed (M : Set E) ∧ Nontrivial M ∧
      ∃ (D₁ D₂ : Set M) (n : ℕ → ℕ), Dense D₁ ∧ Dense D₂ ∧ StrictMono n ∧ (∀ k, 0 < n k) ∧
        (∀ x ∈ D₁, Tendsto (fun k ↦ (T ^ (n k)) (x : E)) atTop (nhds 0)) ∧
        (∀ y ∈ D₂, ∃ x : ℕ → M, Tendsto (fun k ↦ (x k : E)) atTop (nhds 0) ∧
          Tendsto (fun k ↦ (T ^ (n k)) (x k : E)) atTop (nhds (y : E))) ∧
        (∀ k, ∀ x ∈ M, (T ^ (n k)) x ∈ M) := by rfl

/-- If $T$ satisfies the subspace-hypercyclicity criterion with respect to $M$, then $T$ is
subspace-transitive with respect to $M$.

Source correspondence: Section 1 (`main.tex:125-135`) and Section 2 (`main.tex:642-644`,
Madore and Martínez-Avendaño \cite[Theorem 3.5]{mad}). -/
theorem SatisfiesSubspaceHypercyclicityCriterion.isSubspaceTransitive
    [ContinuousAdd E] {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (h : SatisfiesSubspaceHypercyclicityCriterion T M) :
    IsSubspaceTransitive T M := by
  rcases h with ⟨hclosed, hnt, D₁, D₂, n, hD₁, hD₂, _, _, hto0, hright, hinv⟩
  refine ⟨hclosed, hnt, fun U V hU hUne hV hVne ↦ ?_⟩
  rcases hD₂.inter_open_nonempty U hU hUne with ⟨y, hyU, hyD₂⟩
  rcases hD₁.inter_open_nonempty V hV hVne with ⟨x, hxV, hxD₁⟩
  rcases hright y hyD₂ with ⟨z, hz0, hTz⟩
  have hxz : Tendsto (fun k ↦ x + z k) atTop (nhds x) :=
    tendsto_subtype_rng.mpr (by simpa using tendsto_const_nhds.add hz0)
  have hTxz : Tendsto (fun k ↦ (T ^ (n k)) ((x + z k : M) : E)) atTop (nhds (y : E)) :=
    (by simpa using (hto0 x hxD₁).add hTz :
      Tendsto (fun k ↦ (T ^ (n k)) (x : E) + (T ^ (n k)) (z k : E)) atTop (nhds (y : E))).congr
      fun k ↦ by rw [Submodule.coe_add, map_add]
  let S : ℕ → M → M := fun k m ↦ ⟨(T ^ (n k)) (m : E), hinv k m m.2⟩
  have hS_cont : ∀ k, Continuous (S k) := fun k ↦
    ((T ^ (n k)).continuous.comp continuous_subtype_val).subtype_mk _
  rcases ((hxz.eventually (hV.mem_nhds hxV)).and
    ((tendsto_subtype_rng.mpr hTxz : Tendsto (fun k ↦ S k (x + z k)) atTop (nhds y)).eventually
      (hU.mem_nhds hyU))).exists with ⟨k, hxkV, hSxkU⟩
  refine ⟨n k, (S k) ⁻¹' U ∩ V, (hU.preimage (hS_cont k)).inter hV,
    ⟨x + z k, hSxkU, hxkV⟩, fun m ⟨hmU, hmV⟩ ↦ ⟨⟨S k m, hmU, rfl⟩, hmV⟩⟩

/-- Baire category transitivity theorem of Madore and Martínez-Avendaño: on a Baire,
second-countable subspace $M$, any subspace-transitive operator $T$ is subspace-hypercyclic
with respect to $M$.

Source correspondence: Section 1 (`main.tex:134-135`) and Section 2 (`main.tex:642-647`,
Madore and Martínez-Avendaño \cite[Theorems 3.3 and 3.6]{mad}). -/
theorem IsSubspaceTransitive.isSubspaceHypercyclic
    {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    [BaireSpace M] [SecondCountableTopology M]
    (h : IsSubspaceTransitive T M) :
    IsSubspaceHypercyclic T M := by
  rcases h with ⟨hclosed, hnt, htrans⟩
  let B := countableBasis M
  have hB : IsTopologicalBasis B := isBasis_countableBasis M
  let G : Set M → Set M := fun U ↦
    interior (⋃ n : ℕ, (Subtype.val : M → E) ⁻¹' ((T ^ n) ⁻¹' (Subtype.val '' U)))
  have hG_dense : ∀ U ∈ B, Dense (G U) := fun U hUB ↦ dense_iff_inter_open.mpr fun V hV hVne ↦ by
    rcases htrans U V (hB.isOpen hUB) (nonempty_of_mem_countableBasis hUB) hV hVne with
      ⟨n, W, hWopen, ⟨w, hwW⟩, hWsub⟩
    exact ⟨w, (hWsub hwW).2, interior_maximal
      (fun z hz ↦ Set.mem_iUnion.mpr ⟨n, (hWsub hz).1⟩) hWopen hwW⟩
  rcases (dense_biInter_of_isOpen (fun _ _ ↦ isOpen_interior)
    (countable_countableBasis M) hG_dense).nonempty with ⟨x, hx⟩
  refine ⟨(x : E), hclosed, hnt, hB.dense_iff.mpr fun U hUB _ ↦ ?_⟩
  rcases Set.mem_iUnion.mp (interior_subset (Set.mem_iInter₂.mp hx U hUB)) with ⟨n, y, hyU, hTy⟩
  exact ⟨y, hyU, n, hTy.symm⟩

/-- Madore and Martínez-Avendaño's subspace-hypercyclicity criterion theorem: if $T$ satisfies the
subspace-hypercyclicity criterion with respect to a Baire second-countable subspace $M$, then
$T$ is subspace-hypercyclic with respect to $M$.

Source correspondence: Section 1 (`main.tex:125-135`, \cite[Theorem 3.6]{mad}). -/
theorem SatisfiesSubspaceHypercyclicityCriterion.isSubspaceHypercyclic
    [ContinuousAdd E] {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    [BaireSpace M] [SecondCountableTopology M]
    (h : SatisfiesSubspaceHypercyclicityCriterion T M) :
    IsSubspaceHypercyclic T M :=
  h.isSubspaceTransitive.isSubspaceHypercyclic

end SubspaceDynamics

/-! ## Range-Invariant Subspaces and Subspace Bès–Peris Theorem -/

section RangeInvariant

private lemma pow_mem_of_range_subset {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {T : E →L[𝕜] E} {M : Submodule 𝕜 E} (hTM : ∀ x : E, T x ∈ M) :
    ∀ (n : ℕ) {x : E}, x ∈ M → (T ^ n) x ∈ M
  | 0, _, hx => by simpa using hx
  | n + 1, x, _ => by rw [pow_succ']; exact hTM ((T ^ n) x)

private lemma pow_comm_apply {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (T : E →L[𝕜] E) (m n : ℕ) (x : E) :
    (T ^ m) ((T ^ n) x) = (T ^ n) ((T ^ m) x) := by
  change ((T ^ m) * (T ^ n)) x = ((T ^ n) * (T ^ m)) x; rw [← pow_add, add_comm, pow_add]

private lemma prodMap_pow {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (T : E →L[𝕜] E) (n : ℕ) :
    (T.prodMap T) ^ n = (T ^ n).prodMap (T ^ n) := by
  induction n with
  | zero => ext x <;> rfl
  | succ n ih => rw [pow_succ, ih]; ext x <;> rfl

private lemma dense_image_of_denseRange {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Continuous f) (hfr : DenseRange f)
    {s : Set α} (hs : Dense s) : Dense (f '' s) := by
  rw [dense_iff_closure_eq]
  refine Set.univ_subset_iff.mp (hfr.closure_eq ▸ closure_minimal ?_ isClosed_closure)
  rw [← Set.image_univ, ← hs.closure_eq]
  exact image_closure_subset_closure_image hf

/-- Every non-trivial submodule of a real normed space has no isolated points. -/
theorem noIsolatedPoints_of_nontrivial_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Submodule ℝ E} (hM : Nontrivial M) :
    ∀ x : M, ∀ U : Set M, IsOpen U → x ∈ U → (U \ {x}).Nonempty := fun x U hU hxU ↦ by
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hε, hball⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have ht_pos : 0 < (ε / 2) / ‖y‖ := div_pos (half_pos hε) hy_pos
  refine ⟨x + ((ε / 2) / ‖y‖) • y, hball ?_, by simp [hε.ne', hy]⟩
  rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
    div_mul_cancel₀ _ hy_pos.ne']
  exact half_lt_self hε

/-- Removing finitely many points from a dense subset of a non-trivial submodule of a real normed
space leaves a dense subset. -/
theorem dense_diff_finite_of_nontrivial_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Submodule ℝ E} (hM : Nontrivial M)
    {D F : Set M} (hD : Dense D) (hF : F.Finite) : Dense (D \ F) := by
  have h_neBot : ∀ x : M, NeBot (𝓝[≠] x) := fun x ↦ nhdsWithin_neBot.mpr fun t ht ↦ by
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp ht
    obtain ⟨y, hyU, hyx⟩ := noIsolatedPoints_of_nontrivial_submodule hM x U hU_open hxU
    exact ⟨y, hU_sub hyU, hyx⟩
  exact hD.sdiff_finite hF

/-- For any subspace-hypercyclic vector `x` and any offset `N`, the shifted orbit
$\{T^{n + N} x : n \in \mathbb{N}\}$ intersects $M$ in a dense subset of $M$. -/
theorem IsSubspaceHypercyclicVector.dense_tail_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E}
    (hx : IsSubspaceHypercyclicVector T M x) (N : ℕ) :
    Dense ((Subtype.val : M → E) ⁻¹' Set.range fun n : ℕ ↦ (T ^ (n + N)) x) := by
  classical
  rcases hx with ⟨_, hnt, hdense⟩
  have hF_sub : {m : M | ∃ k < N, (T ^ k) x = (m : E)} ⊆ Set.range fun k : Fin N ↦
      if hk : (T ^ (k : ℕ)) x ∈ M then (⟨(T ^ (k : ℕ)) x, hk⟩ : M) else 0 := by
    rintro m ⟨k, hkN, htk⟩
    refine ⟨⟨k, hkN⟩, ?_⟩
    dsimp only; split_ifs with h
    · exact Subtype.ext htk
    · exact absurd (htk ▸ m.2) h
  refine (dense_diff_finite_of_nontrivial_submodule hnt hdense
    ((Set.finite_range _).subset hF_sub)).mono ?_
  rintro m ⟨⟨n, htn⟩, hmF⟩
  dsimp only at htn
  have hnN : N ≤ n := by by_contra! hlt; exact hmF ⟨n, hlt, htn⟩
  exact ⟨n - N, by dsimp only; rw [Nat.sub_add_cancel hnN, htn]⟩

/-- For any subspace-hypercyclic vector `x`, the strictly positive orbit
$\{T^{n + 1} x : n \in \mathbb{N}\}$ intersects $M$ in a dense subset of $M$. -/
theorem IsSubspaceHypercyclicVector.dense_succ_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E}
    (hx : IsSubspaceHypercyclicVector T M x) :
    Dense ((Subtype.val : M → E) ⁻¹' Set.range fun n : ℕ ↦ (T ^ (n + 1)) x) :=
  hx.dense_tail_orbit 1

/-- If `x` is a subspace-hypercyclic vector for `T` with respect to `M`, then so is `T x`. -/
theorem IsSubspaceHypercyclicVector.apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E} (hx : IsSubspaceHypercyclicVector T M x) :
    IsSubspaceHypercyclicVector T M (T x) :=
  ⟨hx.1, hx.2.1, (by ext y; simp [orbit, pow_succ] :
    (Set.range fun n : ℕ ↦ (T ^ (n + 1)) x) = orbit T (T x)) ▸ hx.dense_succ_orbit⟩

/-- If $T(E) \subseteq M$ and $T$ is subspace-hypercyclic with respect to $M$, then $T$ admits a
subspace-hypercyclic vector belonging to $M$. -/
theorem IsSubspaceHypercyclic.exists_mem_subspace_hypercyclic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hTM : ∀ x : E, T x ∈ M) (h : IsSubspaceHypercyclic T M) :
    ∃ x ∈ M, IsSubspaceHypercyclicVector T M x :=
  let ⟨x₀, hx₀⟩ := h; ⟨T x₀, hTM x₀, hx₀.apply⟩

/-- If $T(E) \subseteq M$ and $T$ is subspace-hypercyclic with respect to $M$, then $T(M)$ is
dense in $M$. -/
theorem IsSubspaceHypercyclic.denseRange_on_subspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hTM : ∀ x : E, T x ∈ M) (h : IsSubspaceHypercyclic T M) :
    Dense {y : M | ∃ x : M, T (x : E) = (y : E)} := by
  obtain ⟨x₀, hx₀M, hx₀⟩ := h.exists_mem_subspace_hypercyclic hTM
  refine hx₀.dense_succ_orbit.mono ?_
  rintro y ⟨n, htn⟩
  exact ⟨⟨(T ^ n) x₀, pow_mem_of_range_subset hTM n hx₀M⟩, by simpa [pow_succ'] using htn⟩

/-- If $T(E) \subseteq M$ and $T$ is subspace-topologically mixing with respect to $M$, then
$T(M)$ is dense in $M$. -/
theorem IsSubspaceTopologicallyMixing.denseRange_on_subspace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hTM : ∀ x : E, T x ∈ M) (h : IsSubspaceTopologicallyMixing T M) :
    Dense {y : M | ∃ x : M, T (x : E) = (y : E)} := by
  rcases h with ⟨_, _, hmix⟩
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  rcases hmix U Set.univ hU hUne isOpen_univ Set.univ_nonempty with ⟨N, hN⟩
  rcases hN (max N 1) (le_max_left N 1) with ⟨W, _, ⟨w, hwW⟩, hWsub⟩
  obtain ⟨y, hyU, hy_eq⟩ := (hWsub hwW).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : max N 1 ≠ 0)
  exact ⟨y, hyU, ⟨(T ^ k) (w : E), pow_mem_of_range_subset hTM k w.2⟩,
    by rw [hy_eq, hk, pow_succ']; rfl⟩

/-- **Subspace Bès–Peris theorem**: if $T(E) \subseteq M$ and $T$ is subspace-weakly mixing with
respect to $M$, then $T$ satisfies the subspace-hypercyclicity criterion with respect to $M$. -/
theorem IsSubspaceWeaklyMixing.satisfiesSubspaceHypercyclicityCriterion {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hTM : ∀ x : E, T x ∈ M) (h : IsSubspaceWeaklyMixing T M) :
    SatisfiesSubspaceHypercyclicityCriterion T M := by
  obtain ⟨z₀, hz₀_mem, hMM_closed, hMM_nt, hz₀_dense⟩ :=
    IsSubspaceHypercyclic.exists_mem_subspace_hypercyclic
      (fun z : E × E ↦ Submodule.mem_prod.mpr ⟨hTM z.1, hTM z.2⟩) h
  have hM_closed : IsClosed (M : Set E) :=
    (by ext x; simp [M.zero_mem] : (M : Set E) =
      (fun x : E ↦ (x, (0 : E))) ⁻¹' ((M.prod M : Submodule ℝ (E × E)) : Set (E × E))) ▸
      hMM_closed.preimage (continuous_id.prodMk continuous_const)
  have hM_nt : Nontrivial M := by
    obtain ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩, hne⟩ := hMM_nt
    rw [Submodule.mem_prod] at hab hcd
    by_cases hac : a = c
    · subst hac; exact ⟨⟨⟨b, hab.2⟩, ⟨d, hcd.2⟩,
        fun hbd ↦ hne (Subtype.ext (Prod.ext rfl (Subtype.ext_iff.mp hbd)))⟩⟩
    · exact ⟨⟨⟨a, hab.1⟩, ⟨c, hcd.1⟩, fun hac' ↦ hac (Subtype.ext_iff.mp hac')⟩⟩
  rw [Submodule.mem_prod] at hz₀_mem
  let x : M := ⟨z₀.1, hz₀_mem.1⟩
  let y : M := ⟨z₀.2, hz₀_mem.2⟩
  have hx_hc : IsSubspaceHypercyclicVector T M (x : E) := by
    refine ⟨hM_closed, hM_nt, (dense_image_of_denseRange
      ((continuous_fst.comp continuous_subtype_val).subtype_mk
        fun z ↦ (Submodule.mem_prod.mp z.2).1)
      (Function.Surjective.denseRange fun u ↦
        ⟨⟨(u.1, 0), Submodule.mem_prod.mpr ⟨u.2, M.zero_mem⟩⟩, Subtype.ext rfl⟩)
      hz₀_dense).mono ?_⟩
    rintro _ ⟨z, ⟨n, htn⟩, rfl⟩
    exact ⟨n, by simpa [prodMap_pow] using congrArg Prod.fst htn⟩
  have hy_hc : IsSubspaceHypercyclicVector T M (y : E) := by
    refine ⟨hM_closed, hM_nt, (dense_image_of_denseRange
      ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun z ↦ (Submodule.mem_prod.mp z.2).2)
      (Function.Surjective.denseRange fun u ↦
        ⟨⟨(0, u.1), Submodule.mem_prod.mpr ⟨M.zero_mem, u.2⟩⟩, Subtype.ext rfl⟩)
      hz₀_dense).mono ?_⟩
    rintro _ ⟨z, ⟨n, htn⟩, rfl⟩
    exact ⟨n, by simpa [prodMap_pow] using congrArg Prod.snd htn⟩
  have h_iter : ∀ m : ℕ, Dense {v : M | ∃ u : M, (T ^ m) (u : E) = (v : E)} := fun m ↦ by
    induction m with
    | zero => exact dense_univ.mono fun v _ ↦ ⟨v, rfl⟩
    | succ m ih =>
        refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
        obtain ⟨y₁, hy₁U, u₁, hu₁⟩ :=
          (IsSubspaceHypercyclic.denseRange_on_subspace hTM ⟨(x : E), hx_hc⟩).inter_open_nonempty
            U hU hUne
        have hu₁V : u₁ ∈ {u : M | (⟨T (u : E), hTM (u : E)⟩ : M) ∈ U} := by
          have h_eq : (⟨T (u₁ : E), hTM (u₁ : E)⟩ : M) = y₁ := Subtype.ext hu₁
          change (⟨T (u₁ : E), hTM (u₁ : E)⟩ : M) ∈ U; exact h_eq ▸ hy₁U
        obtain ⟨u₂, hu₂V, u₀, hu₀⟩ := ih.inter_open_nonempty _
          (hU.preimage ((T.continuous.comp continuous_subtype_val).subtype_mk _)) ⟨u₁, hu₁V⟩
        exact ⟨⟨T (u₂ : E), hTM (u₂ : E)⟩, hu₂V, u₀,
          by dsimp only; rw [pow_succ']; change T ((T ^ m) (u₀ : E)) = T (u₂ : E); rw [hu₀]⟩
  have hxw_hc : ∀ m : ℕ,
      IsSubspaceHypercyclicVector (T.prodMap T) (M.prod M) ((x : E), (T ^ m) (y : E)) := by
    intro m
    refine ⟨hMM_closed, hMM_nt, ?_⟩
    let φ : ↥(M.prod M) → ↥(M.prod M) := fun z ↦ ⟨(z.1.1, (T ^ m) z.1.2), Submodule.mem_prod.mpr
      ⟨(Submodule.mem_prod.mp z.2).1, pow_mem_of_range_subset hTM m (Submodule.mem_prod.mp z.2).2⟩⟩
    have hφ_cont : Continuous φ :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((T ^ m).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have hφ_dense : DenseRange φ := Metric.denseRange_iff.mpr fun z ε hε ↦ by
      obtain ⟨u, hu_ball, u₀, hu₀⟩ := (h_iter m).inter_open_nonempty
        (Metric.ball ⟨z.1.2, (Submodule.mem_prod.mp z.2).2⟩ ε)
        Metric.isOpen_ball ⟨_, Metric.mem_ball_self hε⟩
      refine ⟨⟨(z.1.1, (u₀ : E)), Submodule.mem_prod.mpr ⟨(Submodule.mem_prod.mp z.2).1, u₀.2⟩⟩, ?_⟩
      dsimp [φ]; rw [Subtype.dist_eq, Prod.dist_eq, dist_self]
      refine max_lt hε ?_
      change dist z.1.2 ((T ^ m) (u₀ : E)) < ε; rw [hu₀, dist_comm]; exact hu_ball
    refine (dense_image_of_denseRange hφ_cont hφ_dense hz₀_dense).mono ?_
    rintro _ ⟨z, ⟨n, htn⟩, rfl⟩
    dsimp only at htn; rw [prodMap_pow] at htn
    refine ⟨n, ?_⟩
    dsimp only; rw [prodMap_pow]
    change ((T ^ n) (x : E), (T ^ n) ((T ^ m) (y : E))) = (φ z : E × E)
    have h1 : (T ^ n) (x : E) = z.1.1 := congrArg Prod.fst htn
    have h2 : (T ^ n) (y : E) = z.1.2 := congrArg Prod.snd htn
    exact Prod.ext h1 (by dsimp only [φ]; rw [← h2, pow_comm_apply])
  let S : ℕ → ℝ := fun k ↦ 1 + ∑ j ∈ Finset.range (k + 1), ‖T ^ j‖
  have hS_pos : ∀ k, 0 < S k := fun k ↦ by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖T ^ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  let δ : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 1)) / S k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos (by positivity) (hS_pos k)
  have h_op_bound : ∀ {k j : ℕ} {u : E}, j ≤ k → ‖u‖ < δ k →
      ‖(T ^ j) u‖ < 1 / ((k : ℝ) + 1) := fun {k j u} hjk hu ↦ by
    have hTj : ‖T ^ j‖ ≤ S k := by
      have := Finset.single_le_sum (f := fun i ↦ ‖T ^ i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
      linarith
    calc ‖(T ^ j) u‖ ≤ ‖T ^ j‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ S k * ‖u‖ := mul_le_mul_of_nonneg_right hTj (norm_nonneg u)
      _ < S k * δ k := mul_lt_mul_of_pos_left hu (hS_pos k)
      _ = 1 / ((k : ℝ) + 1) := mul_div_cancel₀ _ (hS_pos k).ne'
  have hw_spec : ∀ k : ℕ, ∃ m : ℕ, ‖(T ^ m) (y : E)‖ < δ k := fun k ↦ by
    obtain ⟨u, hu_ball, ⟨m, hm⟩⟩ := hy_hc.2.2.inter_open_nonempty (Metric.ball (0 : M) (δ k))
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self (hδ_pos k)⟩
    dsimp only at hm
    exact ⟨m, by rw [hm]; simpa [Metric.mem_ball, dist_zero_right] using hu_ball⟩
  let m_seq : ℕ → ℕ := fun k ↦ (hw_spec k).choose
  let w : ℕ → M := fun k ↦ ⟨(T ^ (m_seq k)) (y : E), pow_mem_of_range_subset hTM (m_seq k) y.2⟩
  have hw_norm : ∀ k : ℕ, ‖(w k : E)‖ < δ k := fun k ↦ (hw_spec k).choose_spec
  have h_step : ∀ (k N : ℕ), ∃ n_next : ℕ, N < n_next ∧
      ‖(T ^ n_next) (x : E)‖ < δ k ∧ ‖(T ^ n_next) (w k : E) - (x : E)‖ < δ k := fun k N ↦ by
    let U : Set ↥(M.prod M) := {z | ‖z.1.1‖ < δ k ∧ ‖z.1.2 - (x : E)‖ < δ k}
    have hU_open : IsOpen U :=
      (isOpen_Iio.preimage (continuous_fst.comp continuous_subtype_val).norm).inter
        (isOpen_Iio.preimage
          ((continuous_snd.comp continuous_subtype_val).sub continuous_const).norm)
    obtain ⟨z, hzU, ⟨r, hr⟩⟩ := ((hxw_hc (m_seq k)).dense_tail_orbit (N + 1)).inter_open_nonempty
      U hU_open ⟨⟨(0, (x : E)), Submodule.mem_prod.mpr ⟨M.zero_mem, x.2⟩⟩, by simp [U, hδ_pos k]⟩
    dsimp only at hr; rw [prodMap_pow] at hr
    have h1 : (T ^ (r + (N + 1))) (x : E) = z.1.1 := congrArg Prod.fst hr
    have h2 : (T ^ (r + (N + 1))) (w k : E) = z.1.2 := congrArg Prod.snd hr
    exact ⟨r + (N + 1), by omega, h1 ▸ hzU.1, h2 ▸ hzU.2⟩
  let n : ℕ → ℕ := Nat.rec (h_step 0 0).choose (fun k nk ↦ (h_step (k + 1) nk).choose)
  have hn_strict : StrictMono n :=
    strictMono_nat_of_lt_succ fun k ↦ (h_step (k + 1) (n k)).choose_spec.1
  have hn_spec : ∀ k : ℕ, 0 < n k ∧
      ‖(T ^ (n k)) (x : E)‖ < δ k ∧ ‖(T ^ (n k)) (w k : E) - (x : E)‖ < δ k := fun k ↦ by
    cases k with
    | zero => exact (h_step 0 0).choose_spec
    | succ k =>
        have hs := (h_step (k + 1) (n k)).choose_spec
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) hs.1, hs.2⟩
  refine ⟨hM_closed, hM_nt, (Subtype.val : M → E) ⁻¹' orbit T (x : E),
    (Subtype.val : M → E) ⁻¹' orbit T (x : E), n, hx_hc.2.2, hx_hc.2.2,
    hn_strict, fun k ↦ (hn_spec k).1, ?_, ?_, fun k u hu ↦ pow_mem_of_range_subset hTM (n k) hu⟩
  · rintro u ⟨j, hju⟩
    dsimp only at hju
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop j] with k hjk
    exact (hju ▸ pow_comm_apply T (n k) j (x : E)) ▸ (h_op_bound hjk (hn_spec k).2.1).le
  · rintro v ⟨j, hjv⟩
    dsimp only at hjv
    refine ⟨fun k ↦ ⟨(T ^ j) (w k : E), pow_mem_of_range_subset hTM j (w k).2⟩,
      squeeze_zero_norm' (by
        filter_upwards [eventually_ge_atTop j] with k hjk
        exact (h_op_bound hjk (hw_norm k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
          filter_upwards [eventually_ge_atTop j] with k hjk
          have h_eq : (T ^ (n k)) ((T ^ j) (w k : E)) - (v : E) =
              (T ^ j) ((T ^ (n k)) (w k : E) - (x : E)) := by
            rw [← hjv, map_sub, pow_comm_apply]
          exact h_eq ▸ (h_op_bound hjk (hn_spec k).2.2).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)⟩

/-- If a vector $x$ has a bounded orbit under $T$, then $x$ cannot be a subspace-hypercyclic
vector with respect to any submodule $M$. -/
theorem IsSubspaceHypercyclicVector.not_of_bounded_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E} {x : E}
    (hbdd : Bornology.IsBounded (orbit T x)) :
    ¬ IsSubspaceHypercyclicVector T M x := by
  rintro ⟨_, _, hdense⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have h_le : ∀ m : M, ‖m‖ ≤ C := by
    have h_sub : (Subtype.val : M → E) ⁻¹' orbit T x ⊆ {m : M | ‖m‖ ≤ C} := by
      rintro m ⟨n, htn⟩; change ‖(m : E)‖ ≤ C; exact htn ▸ hC _ (pow_apply_mem_orbit T x n)
    exact fun m ↦ ((isClosed_Iic.preimage continuous_norm).closure_subset_iff.mpr h_sub) (hdense m)
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hm₀_pos : 0 < ‖m₀‖ := norm_pos_iff.mpr hm₀
  have hc_pos : 0 < (|C| + 1) / ‖m₀‖ := div_pos (by positivity) hm₀_pos
  have h_gt : C < ‖((|C| + 1) / ‖m₀‖) • m₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hm₀_pos.ne']
    linarith [le_abs_self C]
  exact not_le_of_gt h_gt (h_le (((|C| + 1) / ‖m₀‖) • m₀))

/-- If every vector in $E$ has a bounded orbit under $T$, then $T$ is not subspace-hypercyclic
with respect to any submodule $M \le E$. -/
theorem IsSubspaceHypercyclic.not_of_bounded_orbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hbdd : ∀ x : E, Bornology.IsBounded (orbit T x)) :
    ¬ IsSubspaceHypercyclic T M :=
  fun ⟨x, hx⟩ ↦ hx.not_of_bounded_orbit (hbdd x)

/-- If $T(E) \subseteq M$ for a closed proper submodule $M \subsetneq E$, then $T$ is not
hypercyclic on $E$. -/
theorem not_isHypercyclic_of_range_subset_closed_proper_subspace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] E} {M : Submodule ℝ E}
    (hM_closed : IsClosed (M : Set E)) (hM_proper : ∃ g : E, g ∉ M)
    (hTM : ∀ x : E, T x ∈ M) :
    ¬ Dynamics.IsHypercyclic T := by
  rintro ⟨x, hx⟩
  rw [Dynamics.isHypercyclicVector_iff] at hx
  have h_sub : (Set.range fun n : ℕ ↦ (T ^ n) x) ⊆ insert x (M : Set E) := by
    rintro _ ⟨_ | n, rfl⟩
    · exact Set.mem_insert _ _
    · dsimp only; rw [pow_succ']; exact Set.mem_insert_of_mem _ (hTM ((T ^ n) x))
  have h_univ : insert x (M : Set E) = Set.univ :=
    (isClosed_singleton.union hM_closed).closure_eq.symm.trans (hx.mono h_sub).closure_eq
  obtain ⟨g, hgM⟩ := hM_proper
  have hgx : g = x := (Set.mem_insert_iff.mp (h_univ ▸ Set.mem_univ g)).resolve_right hgM
  have hneg : -g = x := (Set.mem_insert_iff.mp (h_univ ▸ Set.mem_univ (-g))).resolve_right
    fun h ↦ hgM (by simpa using M.neg_mem h)
  have hg0 : g = 0 := by
    have h2 : (2 : ℝ) • g = 0 := by
      calc (2 : ℝ) • g = g + g := two_smul ℝ g
        _ = g + x := by rw [hgx]
        _ = g + (-g) := by rw [← hneg]
        _ = 0 := add_neg_cancel g
    simpa using congrArg ((2 : ℝ)⁻¹ • ·) h2
  exact hgM (hg0 ▸ M.zero_mem)

end RangeInvariant

end Papers.arxiv_2211_07939
