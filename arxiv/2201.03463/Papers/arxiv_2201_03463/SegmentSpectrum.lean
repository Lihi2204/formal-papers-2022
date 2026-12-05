module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2201_03463.NetworkSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Network Products, Kronecker-Sum Tensorization, and One-Dimensional Segment Spectra

Cartesian products of conductance networks with reservoirs, Kronecker-sum tensorization of Laplace
matrices and Perron ground states, and exact spectral statistics of one-dimensional open and
semi-open discrete segments from Sections 1.1, 1.3, and 3.3 of Justin Salez, *Universality of
cutoff for exclusion with reservoirs* (`arXiv:2201.03463`,
`draft.tex`):

1. **Equivalence reindexing and Cartesian products**: `ReservoirNetwork.comapEquiv`,
   `ReservoirNetwork.prod`, preservation of `IsLoopless`, `IsConnected`, `HasNonemptyBoundary`,
   Kronecker-sum identity `(G₁.prod G₂).laplaceMatrix = Matrix.kroneckerSum ...`, and tensorization
   of `(spectralParam, perronVec)`.
2. **One-dimensional segments and graph-induced bridges**: `openSegment1D`, `semiOpenSegment1D`,
   `lowerSemiOpenSegment1D`, ambient line graphs `intLineGraph : SimpleGraph ℤ` and
   `posNatLineGraph : SimpleGraph ℕ+`, and equivalences with `inducedReservoirNetwork`.
3. **Exact 1D Laplace spectra, orientation analysis, and Perron balance bounds**:
   `-(openSegment1D m).laplaceMatrix = Matrix.poissonTridiag m`, closed-form `(spectralParam,
   perronVec)` on open and semi-open segments, orientation counterexample on `semiOpenSegment1D 2`,
   and universal lower bounds `(4 / π²) * m ≤ ⟨ψ, 1⟩²`.

## Main declarations

- `ReservoirNetwork.comapEquiv`, `ReservoirNetwork.prod`, `ReservoirNetwork.laplaceMatrix_prod`,
  `ReservoirNetwork.neg_laplaceMatrix_prod`, `ReservoirNetwork.spectralParam_prod`,
  `ReservoirNetwork.perronVec_prod`, `ReservoirNetwork.perronVec_prod_dotProduct_one`.
- `openSegment1D`, `semiOpenSegment1D`, `lowerSemiOpenSegment1D`, `intLineGraph`,
  `posNatLineGraph`, `openSegmentIccEquiv`, `semiOpenSegmentIccEquiv`,
  `openSegment1D_eq_comapEquiv_induced`, `semiOpenSegment1D_eq_comapEquiv_induced`.
- `neg_laplaceMatrix_openSegment1D`, `spectralParam_openSegment1D`, `perronVec_openSegment1D`,
  `spectralParam_semiOpenSegment1D`, `perronVec_semiOpenSegment1D`,
  `spectralParam_lowerSemiOpenSegment1D`, `perronVec_lowerSemiOpenSegment1D`,
  `neg_laplaceMatrix_semiOpenSegment1D_two_mulVec_unreversed_ne`,
  `four_div_pi_sq_mul_le_sq_perronVec_openSegment1D`,
  `four_div_pi_sq_mul_le_sq_perronVec_semiOpenSegment1D`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 1.1 (`lines 171–176, 207–217`): `intLineGraph`, `posNatLineGraph`, `openSegment1D`,
    `semiOpenSegment1D`, `openSegment1D_eq_comapEquiv_induced`,
    `semiOpenSegment1D_eq_comapEquiv_induced`.
  - Sections 1.3 & 3.3 (`lines 352–361, 384, 757–763`, `\label{co:ex}`, `\label{tensor}`):
    `ReservoirNetwork.prod`, `ReservoirNetwork.laplaceMatrix_prod`,
    `ReservoirNetwork.spectralParam_prod`, `ReservoirNetwork.perronVec_prod`,
    `spectralParam_openSegment1D`, `perronVec_openSegment1D`, `spectralParam_semiOpenSegment1D`,
    `perronVec_semiOpenSegment1D`, `four_div_pi_sq_mul_le_sq_perronVec_openSegment1D`,
    `four_div_pi_sq_mul_le_sq_perronVec_semiOpenSegment1D`.

## Formalization notes

- `draft.tex` (`arXiv:2201.03463`, Section 1.3, `line 360`,
  `\label{co:ex}`): Section 1.1 (`lines 171–175, 207`) and Section 1.3 (`line 352`) define the
  semi-open segment of length `m` as `[m] = {1, ..., m}` induced inside `{1, 2, ...}`, placing the
  external reservoir rate `κ(i) = 1_{i = m}` at the upper endpoint `i = m` (`j.1 = m - 1` on
  `Fin m`) and reflecting at `i = 1` (`j.1 = 0`). With the reservoir at `i = m`, the Perron
  eigenvector reverses orientation to `√(4 / (2m + 1)) * sin(π (m + 1 - i) / (2m + 1))` for
  1-indexed `i ∈ {1, ..., m}` (`perronVec_semiOpenSegment1D`); the unreversed vector
  `√(4 / (2m + 1)) * sin(π i / (2m + 1))` on `line 360` fails the eigenvalue equation on
  `semiOpenSegment1D 2` (`neg_laplaceMatrix_semiOpenSegment1D_two_mulVec_unreversed_ne`) and gives
  instead the Perron eigenvector of `lowerSemiOpenSegment1D m` with reservoir at `i = 1`
  (`perronVec_lowerSemiOpenSegment1D`). Both orientations have identical `spectralParam` and
  `⟨ψ, 1⟩²`.
-/

public section

namespace Papers.arxiv_2201_03463

open scoped BigOperators Matrix RealInnerProductSpace
open SimpleGraph

/-! ### 1. Equivalence reindexing and Cartesian products of reservoir networks -/

namespace ReservoirNetwork

section ComapEquiv
variable {V₁ V₂ : Type*}
/-- Pullback of a reservoir network `G : ReservoirNetwork V₂` along a bijection `e : V₁ ≃ V₂`. -/
def comapEquiv (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) : ReservoirNetwork V₁ where
  c i j := G.c (e i) (e j)
  κ i := G.κ (e i)
  c_symm i j := G.c_symm (e i) (e j)
  c_nonneg i j := G.c_nonneg (e i) (e j)
  κ_nonneg i := G.κ_nonneg (e i)
/-- Definitional expansion of `ReservoirNetwork.comapEquiv`. -/
theorem comapEquiv_def (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) :
    G.comapEquiv e = ⟨fun i j ↦ G.c (e i) (e j), fun i ↦ G.κ (e i), fun i j ↦ G.c_symm (e i) (e j),
      fun i j ↦ G.c_nonneg (e i) (e j), fun i ↦ G.κ_nonneg (e i)⟩ := by rfl
/-- Conductance formula for `G.comapEquiv e`. -/
@[simp, grind =] theorem comapEquiv_c (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) (i j : V₁) :
    (G.comapEquiv e).c i j = G.c (e i) (e j) := by rfl
/-- External reservoir rate formula for `G.comapEquiv e`. -/
@[simp, grind =] theorem comapEquiv_κ (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) (i : V₁) :
    (G.comapEquiv e).κ i = G.κ (e i) := by rfl
/-- `G.comapEquiv e` is loopless iff `G` is loopless. -/
theorem isLoopless_comapEquiv_iff (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) :
    (G.comapEquiv e).IsLoopless ↔ G.IsLoopless :=
  ⟨fun h k ↦ by simpa using h (e.symm k), fun h i ↦ h (e i)⟩
/-- Adjacency in `G.comapEquiv e` corresponds to adjacency of images in `G`. -/
theorem comapEquiv_adj_iff (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) (i j : V₁) :
    (G.comapEquiv e).Adj i j ↔ G.Adj (e i) (e j) := by
  simp [ReservoirNetwork.adj_iff, e.injective.ne_iff]
/-- `G.comapEquiv e` is connected iff `G` is connected. -/
theorem isConnected_comapEquiv_iff (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) :
    (G.comapEquiv e).IsConnected ↔ G.IsConnected := by
  rw [isConnected_iff, isConnected_iff]
  refine ⟨fun ⟨hne, hw⟩ ↦ ⟨hne.map e, fun a b ↦ ?_⟩,
    fun ⟨hne, hw⟩ ↦ ⟨hne.map e.symm, fun i j ↦ ?_⟩⟩
  · have hmap : ∀ {x y : V₁}, Relation.ReflTransGen (G.comapEquiv e).Adj x y →
        Relation.ReflTransGen G.Adj (e x) (e y) := fun hp ↦ by
      induction hp with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail ((comapEquiv_adj_iff e G _ _).mp hab)
    simpa using hmap (hw (e.symm a) (e.symm b))
  · have hmap : ∀ {a b : V₂}, Relation.ReflTransGen G.Adj a b →
        Relation.ReflTransGen (G.comapEquiv e).Adj (e.symm a) (e.symm b) := fun hp ↦ by
      induction hp with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail ((comapEquiv_adj_iff e G _ _).mpr (by simpa using hab))
    simpa using hmap (hw (e i) (e j))
/-- `G.comapEquiv e` has nonempty boundary iff `G` has nonempty boundary. -/
theorem hasNonemptyBoundary_comapEquiv_iff (e : V₁ ≃ V₂)
    (G : ReservoirNetwork V₂) :
    (G.comapEquiv e).HasNonemptyBoundary ↔ G.HasNonemptyBoundary :=
  ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩

section FiniteComap
variable [Fintype V₁] [Fintype V₂]
/-- The Laplace matrix of `G.comapEquiv e` is `G.laplaceMatrix.submatrix e e`. -/
theorem laplaceMatrix_comapEquiv (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) :
    (G.comapEquiv e).laplaceMatrix = G.laplaceMatrix.submatrix e e := by
  ext i j; by_cases hij : i = j
  · subst hij
    rw [(G.comapEquiv e).laplaceMatrix_diag_eq_sub, Matrix.submatrix_apply,
      G.laplaceMatrix_diag_eq_sub, comapEquiv_κ, comapEquiv_c]
    simp only [comapEquiv_c, Equiv.sum_comp e fun k' ↦ G.c (e i) k']
  · rw [(G.comapEquiv e).laplaceMatrix_offDiag hij, Matrix.submatrix_apply,
      G.laplaceMatrix_offDiag (e.injective.ne hij), comapEquiv_c]
/-- The negated Laplace matrix of `G.comapEquiv e` is `(-G.laplaceMatrix).submatrix e e`. -/
theorem neg_laplaceMatrix_comapEquiv (e : V₁ ≃ V₂) (G : ReservoirNetwork V₂) :
    -(G.comapEquiv e).laplaceMatrix = (-G.laplaceMatrix).submatrix e e := by
  rw [laplaceMatrix_comapEquiv]; rfl
private lemma comapEquiv_perron_data (e : V₁ ≃ V₂) {G : ReservoirNetwork V₂}
    (hconn : G.IsConnected) :
    let w : V₁ → ℝ := G.perronVec ∘ e
    (G.comapEquiv e).IsConnected ∧ (∀ i, 0 ≤ w i) ∧ w ⬝ᵥ w = 1 ∧
      (-(G.comapEquiv e).laplaceMatrix) *ᵥ w = G.spectralParam • w := by
  refine ⟨(isConnected_comapEquiv_iff e G).mpr hconn, fun i ↦ G.perronVec_nonneg (e i), ?_, ?_⟩
  · change ∑ i : V₁, G.perronVec (e i) * G.perronVec (e i) = 1
    rw [Equiv.sum_comp e fun k ↦ G.perronVec k * G.perronVec k]
    exact G.perronVec_dotProduct_self hconn
  · rw [neg_laplaceMatrix_comapEquiv]
    have hmul : (-G.laplaceMatrix).submatrix e e *ᵥ (G.perronVec ∘ e) =
        ((-G.laplaceMatrix) *ᵥ G.perronVec) ∘ e := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact Equiv.sum_comp e fun k ↦ (-G.laplaceMatrix) (e i) k * G.perronVec k
    rw [hmul, G.neg_laplaceMatrix_mulVec_perronVec hconn]; rfl
/-- Reindexing a connected reservoir network along `e` preserves `spectralParam`. -/
theorem spectralParam_comapEquiv (e : V₁ ≃ V₂) {G : ReservoirNetwork V₂} (hconn : G.IsConnected) :
    (G.comapEquiv e).spectralParam = G.spectralParam := by
  obtain ⟨hconn', hnn, hnorm, heig⟩ := comapEquiv_perron_data e hconn
  exact ((G.comapEquiv e).eq_spectralParam_of_neg_laplaceMatrix_mulVec hconn'
    (fun h0 ↦ by simp [h0] at hnorm) (Or.inl hnn) heig).symm
/-- Reindexing a connected reservoir network along `e` pulls back `perronVec` by `e`. -/
theorem perronVec_comapEquiv (e : V₁ ≃ V₂) {G : ReservoirNetwork V₂} (hconn : G.IsConnected) :
    (G.comapEquiv e).perronVec = G.perronVec ∘ e := by
  obtain ⟨hconn', hnn, hnorm, heig⟩ := comapEquiv_perron_data e hconn
  exact ((G.comapEquiv e).eq_perronVec_of_neg_laplaceMatrix_mulVec hconn' hnn hnorm heig).symm
/-- Pointwise coordinate formula for `(G.comapEquiv e).perronVec`. -/
theorem perronVec_comapEquiv_apply (e : V₁ ≃ V₂) {G : ReservoirNetwork V₂}
    (hconn : G.IsConnected) (i : V₁) :
    (G.comapEquiv e).perronVec i = G.perronVec (e i) :=
  congrFun (perronVec_comapEquiv e hconn) i
end FiniteComap
end ComapEquiv

section Prod
variable {V₁ V₂ : Type*}
/-- Cartesian product of two reservoir networks `G₁` and `G₂` on `V₁ × V₂`, with axis-parallel
conductances and additive external reservoir rates `κ (i, j) = G₁.κ i + G₂.κ j`. -/
noncomputable def prod (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) :
    ReservoirNetwork (V₁ × V₂) where
  c p q := by
    classical
    exact (if p.2 = q.2 then G₁.c p.1 q.1 else 0) + (if p.1 = q.1 then G₂.c p.2 q.2 else 0)
  κ p := G₁.κ p.1 + G₂.κ p.2
  c_symm p q := by classical simp only [eq_comm, G₁.c_symm p.1 q.1, G₂.c_symm p.2 q.2]
  c_nonneg p q := by
    classical
    exact add_nonneg (by split_ifs; exacts [G₁.c_nonneg _ _, le_rfl])
      (by split_ifs; exacts [G₂.c_nonneg _ _, le_rfl])
  κ_nonneg p := add_nonneg (G₁.κ_nonneg p.1) (G₂.κ_nonneg p.2)
/-- Definitional expansion of `ReservoirNetwork.prod`. -/
theorem prod_def (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) :
    G₁.prod G₂ =
      { c := fun p q ↦ by
          classical
          exact (if p.2 = q.2 then G₁.c p.1 q.1 else 0) + (if p.1 = q.1 then G₂.c p.2 q.2 else 0)
        κ := fun p ↦ G₁.κ p.1 + G₂.κ p.2
        c_symm := fun p q ↦ by classical simp only [eq_comm, G₁.c_symm p.1 q.1, G₂.c_symm p.2 q.2]
        c_nonneg := fun p q ↦ by
          classical
          exact add_nonneg (by split_ifs; exacts [G₁.c_nonneg _ _, le_rfl])
            (by split_ifs; exacts [G₂.c_nonneg _ _, le_rfl])
        κ_nonneg := fun p ↦ add_nonneg (G₁.κ_nonneg p.1) (G₂.κ_nonneg p.2) } := by rfl
/-- Conductance formula for `G₁.prod G₂`. -/
@[simp, grind =] theorem prod_c [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) (p q : V₁ × V₂) :
    (G₁.prod G₂).c p q =
      (if p.2 = q.2 then G₁.c p.1 q.1 else 0) + (if p.1 = q.1 then G₂.c p.2 q.2 else 0) := by
  rw [prod_def]; dsimp only; congr!
/-- External reservoir rate formula for `G₁.prod G₂`. -/
@[simp, grind =] theorem prod_κ (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂)
    (p : V₁ × V₂) : (G₁.prod G₂).κ p = G₁.κ p.1 + G₂.κ p.2 := by rfl
/-- The Cartesian product of loopless reservoir networks is loopless. -/
theorem IsLoopless.prod {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsLoopless) (h₂ : G₂.IsLoopless) : (G₁.prod G₂).IsLoopless := by
  classical intro p; simp [h₁ p.1, h₂ p.2]
/-- Two vertices in `G₁.prod G₂` are adjacent iff they are adjacent in one coordinate and equal
in the other. -/
theorem prod_adj_iff (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) (p q : V₁ × V₂) :
    (G₁.prod G₂).Adj p q ↔ (G₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2) := by
  classical
  rw [adj_iff, prod_c]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · simp [Prod.ext h1 h2]
  · simp [h1, h2, show p ≠ q from fun h ↦ h2 (congrArg Prod.snd h), adj_iff]
  · simp [h1, h2, show p ≠ q from fun h ↦ h1 (congrArg Prod.fst h), adj_iff]
  · simp [h1, h2]
/-- The Cartesian product of connected reservoir networks is connected. -/
theorem IsConnected.prod {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsConnected) : (G₁.prod G₂).IsConnected := by
  obtain ⟨v₁⟩ := h₁.nonempty; obtain ⟨v₂⟩ := h₂.nonempty
  refine ⟨⟨(v₁, v₂)⟩, fun p q ↦ ?_⟩
  have hleft : ∀ {a b : V₁}, Relation.ReflTransGen G₁.Adj a b →
      Relation.ReflTransGen (G₁.prod G₂).Adj (a, p.2) (b, p.2) := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail ((prod_adj_iff G₁ G₂ _ _).mpr (Or.inl ⟨hab, rfl⟩))
  have hright : ∀ {a b : V₂}, Relation.ReflTransGen G₂.Adj a b →
      Relation.ReflTransGen (G₁.prod G₂).Adj (q.1, a) (q.1, b) := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail ((prod_adj_iff G₁ G₂ _ _).mpr (Or.inr ⟨rfl, hab⟩))
  exact (hleft (h₁.reflTransGen p.1 q.1)).trans (hright (h₂.reflTransGen p.2 q.2))
/-- Characterization of nonempty boundary for `G₁.prod G₂`. -/
theorem hasNonemptyBoundary_prod_iff (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) :
    (G₁.prod G₂).HasNonemptyBoundary ↔
      Nonempty V₁ ∧ Nonempty V₂ ∧ (G₁.HasNonemptyBoundary ∨ G₂.HasNonemptyBoundary) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i₁, i₂⟩, hpos⟩; simp only [prod_κ] at hpos; refine ⟨⟨i₁⟩, ⟨i₂⟩, ?_⟩
    by_contra hnone; simp only [hasNonemptyBoundary_iff] at hnone; push Not at hnone
    linarith [hnone.1 i₁, hnone.2 i₂]
  · rintro ⟨⟨v₁⟩, ⟨v₂⟩, ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩⟩
    · exact ⟨(i₁, v₂), by simp only [prod_κ]; linarith [G₂.κ_nonneg v₂]⟩
    · exact ⟨(v₁, i₂), by simp only [prod_κ]; linarith [G₁.κ_nonneg v₁]⟩
/-- `G₁.prod G₂` has nonempty boundary when both vertex types are nonempty and at least one factor
has nonempty boundary. -/
theorem hasNonemptyBoundary_prod {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (hne₁ : Nonempty V₁) (hne₂ : Nonempty V₂)
    (hb : G₁.HasNonemptyBoundary ∨ G₂.HasNonemptyBoundary) :
    (G₁.prod G₂).HasNonemptyBoundary :=
  (hasNonemptyBoundary_prod_iff G₁ G₂).mpr ⟨hne₁, hne₂, hb⟩
/-- **Kronecker-sum tensorization of the Laplace matrix** on a Cartesian product network:
`(G₁.prod G₂).laplaceMatrix = Matrix.kroneckerSum G₁.laplaceMatrix G₂.laplaceMatrix`. -/
theorem laplaceMatrix_prod [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) :
    (G₁.prod G₂).laplaceMatrix = Matrix.kroneckerSum G₁.laplaceMatrix G₂.laplaceMatrix := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; rw [Matrix.kroneckerSum_apply]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2
    simp only [↓reduceIte, (G₁.prod G₂).laplaceMatrix_diag_eq_sub,
      G₁.laplaceMatrix_diag_eq_sub, G₂.laplaceMatrix_diag_eq_sub, prod_κ, prod_c]
    have hsum : (∑ q : V₁ × V₂,
        ((if i₂ = q.2 then G₁.c i₁ q.1 else 0) + (if i₁ = q.1 then G₂.c i₂ q.2 else 0))) =
        (∑ k₁ : V₁, G₁.c i₁ k₁) + ∑ k₂ : V₂, G₂.c i₂ k₂ := by
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]; simp
    rw [hsum]; ring
  · rw [(G₁.prod G₂).laplaceMatrix_offDiag (fun h ↦ h2 (congrArg Prod.snd h)), prod_c,
      G₂.laplaceMatrix_offDiag h2]; simp [h1, h2]
  · rw [(G₁.prod G₂).laplaceMatrix_offDiag (fun h ↦ h1 (congrArg Prod.fst h)), prod_c,
      G₁.laplaceMatrix_offDiag h1]; simp [h1, h2]
  · rw [(G₁.prod G₂).laplaceMatrix_offDiag (fun h ↦ h1 (congrArg Prod.fst h)), prod_c]
    simp [h1, h2]
/-- **Kronecker-sum tensorization of the negated Laplace matrix**:
`-(G₁.prod G₂).laplaceMatrix = Matrix.kroneckerSum (-G₁.laplaceMatrix) (-G₂.laplaceMatrix)`. -/
theorem neg_laplaceMatrix_prod [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G₁ : ReservoirNetwork V₁) (G₂ : ReservoirNetwork V₂) :
    -(G₁.prod G₂).laplaceMatrix =
      Matrix.kroneckerSum (-G₁.laplaceMatrix) (-G₂.laplaceMatrix) := by
  rw [laplaceMatrix_prod]; ext p q
  simp only [Matrix.neg_apply, Matrix.kroneckerSum_apply]; split_ifs <;> ring

section PerronProd
variable [Fintype V₁] [Fintype V₂]
private lemma tensor_perronVec_norm_and_eig {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsConnected) :
    let w : V₁ × V₂ → ℝ := fun p ↦ G₁.perronVec p.1 * G₂.perronVec p.2
    (∀ p, 0 ≤ w p) ∧ w ⬝ᵥ w = 1 ∧
      (-(G₁.prod G₂).laplaceMatrix) *ᵥ w = (G₁.spectralParam + G₂.spectralParam) • w := by
  classical
  refine ⟨fun p ↦ mul_nonneg (G₁.perronVec_nonneg p.1) (G₂.perronVec_nonneg p.2), ?_, ?_⟩
  · change ∑ p : V₁ × V₂,
      (G₁.perronVec p.1 * G₂.perronVec p.2) * (G₁.perronVec p.1 * G₂.perronVec p.2) = 1
    have hmul : (∑ p : V₁ × V₂,
        (G₁.perronVec p.1 * G₂.perronVec p.2) * (G₁.perronVec p.1 * G₂.perronVec p.2)) =
        (∑ i₁ : V₁, G₁.perronVec i₁ * G₁.perronVec i₁) *
          ∑ i₂ : V₂, G₂.perronVec i₂ * G₂.perronVec i₂ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    change (G₁.perronVec ⬝ᵥ G₁.perronVec) * (G₂.perronVec ⬝ᵥ G₂.perronVec) = 1
    rw [G₁.perronVec_dotProduct_self h₁, G₂.perronVec_dotProduct_self h₂, mul_one]
  · rw [neg_laplaceMatrix_prod]
    exact Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
      (G₁.neg_laplaceMatrix_mulVec_perronVec h₁) (G₂.neg_laplaceMatrix_mulVec_perronVec h₂)
/-- **Additivity of `spectralParam` on Cartesian products** of connected reservoir networks. -/
theorem spectralParam_prod {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsConnected) :
    (G₁.prod G₂).spectralParam = G₁.spectralParam + G₂.spectralParam := by
  classical
  obtain ⟨hnn, hnorm, heig⟩ := tensor_perronVec_norm_and_eig h₁ h₂
  exact ((G₁.prod G₂).eq_spectralParam_of_neg_laplaceMatrix_mulVec (h₁.prod h₂)
    (fun h0 ↦ by simp [h0] at hnorm) (Or.inl hnn) heig).symm
/-- **Multiplicativity of `perronVec` on Cartesian products** of connected reservoir networks. -/
theorem perronVec_prod {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsConnected) (p : V₁ × V₂) :
    (G₁.prod G₂).perronVec p = G₁.perronVec p.1 * G₂.perronVec p.2 := by
  classical
  obtain ⟨hnn, hnorm, heig⟩ := tensor_perronVec_norm_and_eig h₁ h₂
  exact congrFun (((G₁.prod G₂).eq_perronVec_of_neg_laplaceMatrix_mulVec (h₁.prod h₂)
    hnn hnorm heig).symm) p
/-- Multiplicativity of `perronVec ⬝ᵥ 1` on Cartesian products of connected networks. -/
theorem perronVec_prod_dotProduct_one {G₁ : ReservoirNetwork V₁} {G₂ : ReservoirNetwork V₂}
    (h₁ : G₁.IsConnected) (h₂ : G₂.IsConnected) :
    (G₁.prod G₂).perronVec ⬝ᵥ (1 : V₁ × V₂ → ℝ) =
      (G₁.perronVec ⬝ᵥ (1 : V₁ → ℝ)) * (G₂.perronVec ⬝ᵥ (1 : V₂ → ℝ)) := by
  simp only [dotProduct, Pi.one_apply, mul_one, perronVec_prod h₁ h₂]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
end PerronProd
end Prod

end ReservoirNetwork

/-! ### 2. One-dimensional open and semi-open segments and graph-induced bridges -/

/-- One-dimensional discrete segment of length `m` on `Fin m` with unit nearest-neighbor
conductances and open boundaries at both endpoints (`κ(i) = 1_{i=0} + 1_{i=m-1}`). -/
def openSegment1D (m : ℕ) : ReservoirNetwork (Fin m) where
  c i j := if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
  κ i := (if i.1 = 0 then 1 else 0) + (if i.1 + 1 = m then 1 else 0)
  c_symm i j := by simp only [or_comm]
  c_nonneg i j := by split_ifs <;> norm_num
  κ_nonneg i := add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
/-- Definitional expansion of `openSegment1D`. -/
theorem openSegment1D_def (m : ℕ) :
    openSegment1D m =
      ⟨fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0,
        fun i ↦ (if i.1 = 0 then 1 else 0) + (if i.1 + 1 = m then 1 else 0),
        fun _ _ ↦ by simp only [or_comm], fun _ _ ↦ by split_ifs <;> norm_num,
        fun _ ↦ add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)⟩ := by rfl
/-- Conductance formula for `openSegment1D m`. -/
@[simp, grind =] theorem openSegment1D_c (m : ℕ) (i j : Fin m) :
    (openSegment1D m).c i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by rfl
/-- External reservoir rate formula for `openSegment1D m`. -/
@[simp, grind =] theorem openSegment1D_κ (m : ℕ) (i : Fin m) :
    (openSegment1D m).κ i = (if i.1 = 0 then 1 else 0) + (if i.1 + 1 = m then 1 else 0) := by rfl

/-- One-dimensional semi-open discrete segment of length `m` on `Fin m` (induced by `{1, ..., m}`
in `{1, 2, ...}`), reflecting at `i.1 = 0` and open to a reservoir at `i.1 + 1 = m`. -/
def semiOpenSegment1D (m : ℕ) : ReservoirNetwork (Fin m) where
  c i j := if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
  κ i := if i.1 + 1 = m then 1 else 0
  c_symm i j := by simp only [or_comm]
  c_nonneg i j := by split_ifs <;> norm_num
  κ_nonneg i := by split_ifs <;> norm_num
/-- Definitional expansion of `semiOpenSegment1D`. -/
theorem semiOpenSegment1D_def (m : ℕ) :
    semiOpenSegment1D m =
      ⟨fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0,
        fun i ↦ if i.1 + 1 = m then 1 else 0, fun _ _ ↦ by simp only [or_comm],
        fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by split_ifs <;> norm_num⟩ := by rfl
/-- Conductance formula for `semiOpenSegment1D m`. -/
@[simp, grind =] theorem semiOpenSegment1D_c (m : ℕ) (i j : Fin m) :
    (semiOpenSegment1D m).c i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by rfl
/-- External reservoir rate formula for `semiOpenSegment1D m`. -/
@[simp, grind =] theorem semiOpenSegment1D_κ (m : ℕ) (i : Fin m) :
    (semiOpenSegment1D m).κ i = if i.1 + 1 = m then 1 else 0 := by rfl

/-- Reflected semi-open segment of length `m` on `Fin m` with reservoir at the lower endpoint
`i.1 = 0` and reflecting boundary at `i.1 + 1 = m`. -/
def lowerSemiOpenSegment1D (m : ℕ) : ReservoirNetwork (Fin m) where
  c i j := if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
  κ i := if i.1 = 0 then 1 else 0
  c_symm i j := by simp only [or_comm]
  c_nonneg i j := by split_ifs <;> norm_num
  κ_nonneg i := by split_ifs <;> norm_num
/-- Definitional expansion of `lowerSemiOpenSegment1D`. -/
theorem lowerSemiOpenSegment1D_def (m : ℕ) :
    lowerSemiOpenSegment1D m =
      ⟨fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0,
        fun i ↦ if i.1 = 0 then 1 else 0, fun _ _ ↦ by simp only [or_comm],
        fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by split_ifs <;> norm_num⟩ := by rfl
/-- Conductance formula for `lowerSemiOpenSegment1D m`. -/
@[simp, grind =] theorem lowerSemiOpenSegment1D_c (m : ℕ) (i j : Fin m) :
    (lowerSemiOpenSegment1D m).c i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by rfl
/-- External reservoir rate formula for `lowerSemiOpenSegment1D m`. -/
@[simp, grind =] theorem lowerSemiOpenSegment1D_κ (m : ℕ) (i : Fin m) :
    (lowerSemiOpenSegment1D m).κ i = if i.1 = 0 then 1 else 0 := by rfl

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private lemma ite_nat_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    ((if P then 1 else 0 : ℕ) : ℝ) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

/-- `lowerSemiOpenSegment1D m` is the coordinate reversal of `semiOpenSegment1D m` along
`Fin.revPerm`. -/
theorem lowerSemiOpenSegment1D_eq_comapEquiv (m : ℕ) :
    lowerSemiOpenSegment1D m = (semiOpenSegment1D m).comapEquiv Fin.revPerm := by
  ext i j
  · simp only [lowerSemiOpenSegment1D_c, ReservoirNetwork.comapEquiv_c, semiOpenSegment1D_c,
      Fin.revPerm_apply, Fin.val_rev]
    have hi := i.isLt; have hj := j.isLt; exact ite_one_zero_congr (by omega)
  · simp only [lowerSemiOpenSegment1D_κ, ReservoirNetwork.comapEquiv_κ, semiOpenSegment1D_κ,
      Fin.revPerm_apply, Fin.val_rev]
    have hi := i.isLt; exact ite_one_zero_congr (by omega)
/-- `openSegment1D m` is loopless for every `m : ℕ`. -/
theorem isLoopless_openSegment1D (m : ℕ) : (openSegment1D m).IsLoopless := fun _ ↦ by simp
/-- `semiOpenSegment1D m` is loopless for every `m : ℕ`. -/
theorem isLoopless_semiOpenSegment1D (m : ℕ) : (semiOpenSegment1D m).IsLoopless := fun _ ↦ by simp
/-- `lowerSemiOpenSegment1D m` is loopless for every `m : ℕ`. -/
theorem isLoopless_lowerSemiOpenSegment1D (m : ℕ) :
    (lowerSemiOpenSegment1D m).IsLoopless := fun _ ↦ by simp

private lemma reflTransGen_fin_step {m : ℕ} {R : Fin m → Fin m → Prop}
    (hsymm : ∀ i j, R i j → R j i)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < m), R ⟨k, by omega⟩ ⟨k + 1, hk⟩) (i j : Fin m) :
    Relation.ReflTransGen R i j := by
  have hup : ∀ (d k : ℕ) (hk : k + d < m),
      Relation.ReflTransGen R ⟨k, by omega⟩ ⟨k + d, hk⟩ := fun d ↦ by
    induction d with
    | zero => intro k hk; simp only [add_zero]; exact .refl
    | succ d ih => intro k hk; exact (ih k (by omega)).tail (hstep (k + d) (by omega))
  have hsymm_walk : ∀ {a b : Fin m}, Relation.ReflTransGen R a b →
      Relation.ReflTransGen R b a := fun hp ↦ by
    induction hp with
    | refl => exact .refl
    | tail _ hab ih => exact (Relation.ReflTransGen.single (hsymm _ _ hab)).trans ih
  by_cases hij : i.1 ≤ j.1
  · exact (show ⟨i.1 + (j.1 - i.1), by omega⟩ = j from Fin.ext (by dsimp; omega)) ▸
      hup (j.1 - i.1) i.1 (by omega)
  · exact hsymm_walk ((show ⟨j.1 + (i.1 - j.1), by omega⟩ = i from Fin.ext (by dsimp; omega)) ▸
      hup (i.1 - j.1) j.1 (by omega))

/-- `openSegment1D m` is connected whenever `0 < m`. -/
theorem isConnected_openSegment1D {m : ℕ} (hm : 0 < m) : (openSegment1D m).IsConnected := by
  refine ⟨⟨⟨0, hm⟩⟩, reflTransGen_fin_step (fun _ _ h ↦ h.symm) fun k hk ↦ ?_⟩
  rw [ReservoirNetwork.adj_iff, openSegment1D_c]
  exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by simp⟩
/-- `semiOpenSegment1D m` is connected whenever `0 < m`. -/
theorem isConnected_semiOpenSegment1D {m : ℕ} (hm : 0 < m) : (semiOpenSegment1D m).IsConnected := by
  refine ⟨⟨⟨0, hm⟩⟩, reflTransGen_fin_step (fun _ _ h ↦ h.symm) fun k hk ↦ ?_⟩
  rw [ReservoirNetwork.adj_iff, semiOpenSegment1D_c]
  exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by simp⟩
/-- `lowerSemiOpenSegment1D m` is connected whenever `0 < m`. -/
theorem isConnected_lowerSemiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (lowerSemiOpenSegment1D m).IsConnected := by
  rw [lowerSemiOpenSegment1D_eq_comapEquiv, ReservoirNetwork.isConnected_comapEquiv_iff]
  exact isConnected_semiOpenSegment1D hm
/-- `openSegment1D m` has nonempty boundary whenever `0 < m`. -/
theorem hasNonemptyBoundary_openSegment1D {m : ℕ} (hm : 0 < m) :
    (openSegment1D m).HasNonemptyBoundary :=
  ⟨⟨0, hm⟩, by simp only [openSegment1D_κ, ↓reduceIte]; split_ifs <;> norm_num⟩
/-- `semiOpenSegment1D m` has nonempty boundary whenever `0 < m`. -/
theorem hasNonemptyBoundary_semiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (semiOpenSegment1D m).HasNonemptyBoundary :=
  ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, by
    simp only [semiOpenSegment1D_κ]; split_ifs with h
    · norm_num
    · omega⟩
/-- `lowerSemiOpenSegment1D m` has nonempty boundary whenever `0 < m`. -/
theorem hasNonemptyBoundary_lowerSemiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (lowerSemiOpenSegment1D m).HasNonemptyBoundary :=
  ⟨⟨0, hm⟩, by simp [lowerSemiOpenSegment1D_κ]⟩

private lemma card_filter_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (p : α → Prop) [DecidablePred p] :
    (({a, b} : Finset α).filter p).card = (if p a then 1 else 0) + (if p b then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : p a <;> by_cases hb : p b <;> simp [ha, hb, Finset.card_pair hab]
private lemma card_filter_singleton {α : Type*} (a : α) (p : α → Prop) [DecidablePred p] :
    (({a} : Finset α).filter p).card = if p a then 1 else 0 := by
  rw [Finset.filter_singleton]; by_cases ha : p a <;> simp [ha]

/-- Nearest-neighbor integer line graph on `ℤ` with `Adj a b ↔ (a - b).natAbs = 1`. -/
def intLineGraph : SimpleGraph ℤ where
  Adj a b := (a - b).natAbs = 1
  symm := ⟨fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩
/-- Adjacency characterization for `intLineGraph`. -/
@[simp, grind =] theorem intLineGraph_adj_iff (a b : ℤ) :
    intLineGraph.Adj a b ↔ (a - b).natAbs = 1 := Iff.rfl
/-- Decidable adjacency instance for `intLineGraph`. -/
instance instDecidableRelIntLineGraphAdj : DecidableRel intLineGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((a - b).natAbs = 1))
private lemma natAbs_sub_eq_one_iff (a b : ℤ) :
    (a - b).natAbs = 1 ↔ b = a - 1 ∨ b = a + 1 := by omega
/-- Local finiteness instance for `intLineGraph`. -/
instance instFintypeIntLineGraphNeighborSet (a : ℤ) : Fintype (intLineGraph.neighborSet a) :=
  Fintype.ofFinset {a - 1, a + 1} fun b ↦ by
    simp [SimpleGraph.mem_neighborSet, natAbs_sub_eq_one_iff]
/-- Explicit neighbor finset of `a : ℤ` in `intLineGraph`: `{a - 1, a + 1}`. -/
@[simp, grind =] theorem neighborFinset_intLineGraph (a : ℤ) :
    intLineGraph.neighborFinset a = {a - 1, a + 1} := by
  ext b; simp [SimpleGraph.mem_neighborFinset, natAbs_sub_eq_one_iff]

/-- Nearest-neighbor positive-integer half-line graph on `ℕ+` with
`Adj a b ↔ ((a : ℤ) - (b : ℤ)).natAbs = 1`. -/
def posNatLineGraph : SimpleGraph ℕ+ where
  Adj a b := ((a : ℤ) - (b : ℤ)).natAbs = 1
  symm := ⟨fun _ _ h ↦ by rwa [← Int.natAbs_neg, neg_sub]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩
/-- Adjacency characterization for `posNatLineGraph`. -/
@[simp, grind =] theorem posNatLineGraph_adj_iff (a b : ℕ+) :
    posNatLineGraph.Adj a b ↔ ((a : ℤ) - (b : ℤ)).natAbs = 1 := Iff.rfl
/-- Decidable adjacency instance for `posNatLineGraph`. -/
instance instDecidableRelPosNatLineGraphAdj : DecidableRel posNatLineGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (((a : ℤ) - (b : ℤ)).natAbs = 1))
/-- Neighbor finset of `a : ℕ+` in `posNatLineGraph`: `{a - 1, a + 1}` if `1 < a`, else `{a + 1}`.
-/
def posNatLineNeighbors (a : ℕ+) : Finset ℕ+ :=
  if 1 < a.1 then {(a.1 - 2).succPNat, a.1.succPNat} else {a.1.succPNat}
private lemma mem_posNatLineNeighbors_iff (a b : ℕ+) :
    b ∈ posNatLineNeighbors a ↔ posNatLineGraph.Adj a b := by
  dsimp [posNatLineNeighbors]; have ha := a.2; have hb := b.2; split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, ← PNat.coe_inj, Nat.succPNat_coe,
      posNatLineGraph_adj_iff]
    change b.1 = a.1 - 2 + 1 ∨ b.1 = a.1 + 1 ↔ ((a.1 : ℤ) - (b.1 : ℤ)).natAbs = 1; omega
  · simp only [Finset.mem_singleton, ← PNat.coe_inj, Nat.succPNat_coe, posNatLineGraph_adj_iff]
    change b.1 = a.1 + 1 ↔ ((a.1 : ℤ) - (b.1 : ℤ)).natAbs = 1; omega
private lemma posNatLineNeighbors_filter_card (a : ℕ+) (p : ℕ+ → Prop) [DecidablePred p] :
    ((posNatLineNeighbors a).filter p).card =
      if 1 < a.1 then
        (if p (a.1 - 2).succPNat then 1 else 0) + (if p a.1.succPNat then 1 else 0)
      else if p a.1.succPNat then 1 else 0 := by
  dsimp only [posNatLineNeighbors]; by_cases h : 1 < a.1
  · simp only [h, ↓reduceIte]
    refine card_filter_pair (fun heq ↦ ?_) p
    have := congrArg PNat.val heq; dsimp [Nat.succPNat] at this; omega
  · simp only [h, ↓reduceIte]; exact card_filter_singleton a.1.succPNat p
/-- Local finiteness instance for `posNatLineGraph`. -/
instance instFintypePosNatLineGraphNeighborSet (a : ℕ+) :
    Fintype (posNatLineGraph.neighborSet a) :=
  Fintype.ofFinset (posNatLineNeighbors a) fun b ↦ by
    rw [SimpleGraph.mem_neighborSet, ← mem_posNatLineNeighbors_iff]
/-- Explicit neighbor finset of `a : ℕ+` in `posNatLineGraph`. -/
@[simp, grind =] theorem neighborFinset_posNatLineGraph (a : ℕ+) :
    posNatLineGraph.neighborFinset a = posNatLineNeighbors a := by
  ext b; rw [SimpleGraph.mem_neighborFinset, ← mem_posNatLineNeighbors_iff]

/-- Canonical order-preserving bijection `Fin m ≃ Finset.Icc (1 : ℤ) m` sending `j` to `j.1 + 1`. -/
def openSegmentIccEquiv (m : ℕ) : Fin m ≃ Finset.Icc (1 : ℤ) m where
  toFun j := ⟨(j.1 : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨(x.1 - 1).toNat, by have := Finset.mem_Icc.mp x.2; omega⟩
  left_inv j := Fin.ext (by dsimp; omega)
  right_inv x := Subtype.ext (by dsimp; have := Finset.mem_Icc.mp x.2; omega)
/-- Underlying integer coordinate of `openSegmentIccEquiv m j`. -/
@[simp, grind =] theorem coe_openSegmentIccEquiv (m : ℕ) (j : Fin m) :
    ((openSegmentIccEquiv m j : Finset.Icc (1 : ℤ) m) : ℤ) = (j.1 : ℤ) + 1 := by rfl
/-- **Induced-graph bridge for `openSegment1D`**: `openSegment1D m` coincides with the network
induced by `{1, ..., m}` in `intLineGraph` pulled back along `openSegmentIccEquiv m`. -/
theorem openSegment1D_eq_comapEquiv_induced (m : ℕ) :
    openSegment1D m =
      (inducedReservoirNetwork intLineGraph (Finset.Icc (1 : ℤ) m)).comapEquiv
        (openSegmentIccEquiv m) := by
  ext i j
  · simp only [openSegment1D_c, ReservoirNetwork.comapEquiv_c, inducedReservoirNetwork_c,
      coe_openSegmentIccEquiv, intLineGraph_adj_iff]
    exact ite_one_zero_congr (by omega)
  · simp only [openSegment1D_κ, ReservoirNetwork.comapEquiv_κ, inducedReservoirNetwork_κ,
      coe_openSegmentIccEquiv, neighborFinset_intLineGraph]
    have ha : (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) := by ring
    have hb : (i.1 : ℤ) + 1 + 1 = (i.1 : ℤ) + 2 := by ring
    have hi_lt := i.isLt
    have hm1 : (i.1 : ℤ) ∉ Finset.Icc (1 : ℤ) m ↔ i.1 = 0 := by simp only [Finset.mem_Icc]; omega
    have hm2 : (i.1 : ℤ) + 2 ∉ Finset.Icc (1 : ℤ) m ↔ i.1 + 1 = m := by
      simp only [Finset.mem_Icc]; omega
    rw [ha, hb, card_filter_pair (by omega : (i.1 : ℤ) ≠ (i.1 : ℤ) + 2), Nat.cast_add,
      ite_nat_one_zero_congr hm1, ite_nat_one_zero_congr hm2]
/-- Conductance bridge between `openSegment1D m` and `inducedReservoirNetwork intLineGraph`. -/
theorem openSegment1D_c_eq_induced (m : ℕ) (i j : Fin m) :
    (openSegment1D m).c i j =
      (inducedReservoirNetwork intLineGraph (Finset.Icc (1 : ℤ) m)).c
        (openSegmentIccEquiv m i) (openSegmentIccEquiv m j) := by
  rw [openSegment1D_eq_comapEquiv_induced]; rfl
/-- External rate bridge between `openSegment1D m` and `inducedReservoirNetwork intLineGraph`. -/
theorem openSegment1D_κ_eq_induced (m : ℕ) (i : Fin m) :
    (openSegment1D m).κ i =
      (inducedReservoirNetwork intLineGraph (Finset.Icc (1 : ℤ) m)).κ
        (openSegmentIccEquiv m i) := by
  rw [openSegment1D_eq_comapEquiv_induced]; rfl

/-- Canonical order-preserving bijection `Fin m ≃ Finset.Icc (1 : ℕ+) ⟨m, hm⟩` (`j ↦ j.1 + 1`). -/
def semiOpenSegmentIccEquiv {m : ℕ} (hm : 0 < m) :
    Fin m ≃ Finset.Icc (1 : ℕ+) ⟨m, hm⟩ where
  toFun j := ⟨j.1.succPNat, Finset.mem_Icc.mpr
    ⟨by change 1 ≤ j.1 + 1; omega, by change j.1 + 1 ≤ m; omega⟩⟩
  invFun x := ⟨x.1.1 - 1, by
    have hx : x.1 ≤ ⟨m, hm⟩ := (Finset.mem_Icc.mp x.2).2
    change x.1.1 ≤ m at hx; have hp := x.1.2; omega⟩
  left_inv _ := Fin.ext rfl
  right_inv x := Subtype.ext (Subtype.ext (Nat.sub_add_cancel x.1.2))
/-- Underlying natural coordinate of `semiOpenSegmentIccEquiv hm j`. -/
@[simp, grind =] theorem val_semiOpenSegmentIccEquiv {m : ℕ} (hm : 0 < m) (j : Fin m) :
    ((semiOpenSegmentIccEquiv hm j : Finset.Icc (1 : ℕ+) ⟨m, hm⟩) : ℕ+).1 = j.1 + 1 := by rfl
/-- **Induced-graph bridge for `semiOpenSegment1D`**: for `0 < m`, `semiOpenSegment1D m` coincides
with the network induced by `{1, ..., m}` in `posNatLineGraph` pulled back along
`semiOpenSegmentIccEquiv hm`. -/
theorem semiOpenSegment1D_eq_comapEquiv_induced {m : ℕ} (hm : 0 < m) :
    semiOpenSegment1D m =
      (inducedReservoirNetwork posNatLineGraph (Finset.Icc (1 : ℕ+) ⟨m, hm⟩)).comapEquiv
        (semiOpenSegmentIccEquiv hm) := by
  ext i j
  · simp only [semiOpenSegment1D_c, ReservoirNetwork.comapEquiv_c, inducedReservoirNetwork_c,
      posNatLineGraph_adj_iff]
    have hval (k : Fin m) : (((semiOpenSegmentIccEquiv hm k :
        Finset.Icc (1 : ℕ+) ⟨m, hm⟩) : ℕ+) : ℤ) = (k.1 : ℤ) + 1 := by
      exact_mod_cast val_semiOpenSegmentIccEquiv hm k
    rw [hval i, hval j]; exact ite_one_zero_congr (by omega)
  · simp only [semiOpenSegment1D_κ, ReservoirNetwork.comapEquiv_κ, inducedReservoirNetwork_κ,
      neighborFinset_posNatLineGraph, posNatLineNeighbors_filter_card]
    set a : ℕ+ := (semiOpenSegmentIccEquiv hm i).1
    have ha : a.1 = i.1 + 1 := val_semiOpenSegmentIccEquiv hm i
    have hi_lt := i.isLt
    have hhi_iff : a.1.succPNat ∉ Finset.Icc (1 : ℕ+) ⟨m, hm⟩ ↔ i.1 + 1 = m := by
      refine ⟨fun hnot ↦ ?_, fun heq hmem ↦ ?_⟩
      · by_contra hne
        exact hnot (Finset.mem_Icc.mpr ⟨by change 1 ≤ a.1 + 1; omega, by change a.1 + 1 ≤ m; omega⟩)
      · have hle : a.1.succPNat ≤ ⟨m, hm⟩ := (Finset.mem_Icc.mp hmem).2
        change a.1 + 1 ≤ m at hle; omega
    by_cases hi : 1 < a.1
    · have hlo : ¬ ((a.1 - 2).succPNat ∉ Finset.Icc (1 : ℕ+) ⟨m, hm⟩) := fun hnot ↦
        hnot (Finset.mem_Icc.mpr
          ⟨by change 1 ≤ a.1 - 2 + 1; omega, by change a.1 - 2 + 1 ≤ m; omega⟩)
      simp only [hi, hlo, ↓reduceIte, zero_add]; exact (ite_nat_one_zero_congr hhi_iff).symm
    · simp only [hi, ↓reduceIte]; exact (ite_nat_one_zero_congr hhi_iff).symm
/-- Conductance bridge between `semiOpenSegment1D m` and `inducedReservoirNetwork posNatLineGraph`.
-/
theorem semiOpenSegment1D_c_eq_induced {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (semiOpenSegment1D m).c i j =
      (inducedReservoirNetwork posNatLineGraph (Finset.Icc (1 : ℕ+) ⟨m, hm⟩)).c
        (semiOpenSegmentIccEquiv hm i) (semiOpenSegmentIccEquiv hm j) := by
  rw [semiOpenSegment1D_eq_comapEquiv_induced hm]; rfl
/-- External rate bridge between `semiOpenSegment1D m` and
`inducedReservoirNetwork posNatLineGraph`. -/
theorem semiOpenSegment1D_κ_eq_induced {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (semiOpenSegment1D m).κ i =
      (inducedReservoirNetwork posNatLineGraph (Finset.Icc (1 : ℕ+) ⟨m, hm⟩)).κ
        (semiOpenSegmentIccEquiv hm i) := by
  rw [semiOpenSegment1D_eq_comapEquiv_induced hm]; rfl

/-! ### 3. Exact 1D Laplace spectra, orientation analysis, and Perron balance bounds -/

private lemma sum_pred_indicator (m : ℕ) (i : Fin m) (f : Fin m → ℝ) :
    (∑ j : Fin m, if j.1 + 1 = i.1 then f j else 0) =
      if hi : i.1 = 0 then 0 else f ⟨i.1 - 1, by omega⟩ := by
  split_ifs with hi
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp [show i.1 - 1 + 1 = i.1 by omega]
    · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
private lemma sum_succ_indicator (m : ℕ) (i : Fin m) (f : Fin m → ℝ) :
    (∑ j : Fin m, if i.1 + 1 = j.1 then f j else 0) =
      if hi : i.1 + 1 = m then 0 else f ⟨i.1 + 1, by omega⟩ := by
  split_ifs with hi
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]
  · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
    · simp
    · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **Exact 1D open-segment Dirichlet stencil identity**:
`-(openSegment1D m).laplaceMatrix = Matrix.poissonTridiag m` for every `m : ℕ`. -/
theorem neg_laplaceMatrix_openSegment1D (m : ℕ) :
    -(openSegment1D m).laplaceMatrix = Matrix.poissonTridiag m := by
  ext i j; rw [Matrix.neg_apply, Matrix.poissonTridiag_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, (openSegment1D m).laplaceMatrix_diag_eq_sub,
      isLoopless_openSegment1D m i, sub_zero, openSegment1D_κ]
    have hsplit : (∑ k : Fin m, (openSegment1D m).c i k) =
        (∑ k : Fin m, if k.1 + 1 = i.1 then (1 : ℝ) else 0) +
          ∑ k : Fin m, if i.1 + 1 = k.1 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [openSegment1D_c]
      by_cases h1 : i.1 + 1 = k.1
      · simp [h1, show ¬ (k.1 + 1 = i.1) by omega]
      · by_cases h2 : k.1 + 1 = i.1 <;> simp [h1, h2]
    rw [hsplit, sum_pred_indicator, sum_succ_indicator]; split_ifs <;> norm_num
  · simp only [show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h), ↓reduceIte,
      (openSegment1D m).laplaceMatrix_offDiag hij, openSegment1D_c]; split_ifs <;> ring

private lemma discreteSineMode_zero_nonneg {m : ℕ} (hm : 0 < m) (j : Fin m) :
    0 ≤ Matrix.discreteSineMode m ⟨0, hm⟩ j := by
  simp only [Matrix.discreteSineMode_apply, zero_add, mul_one, Nat.cast_add, Nat.cast_one]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (le_of_lt j.isLt)
  nlinarith [Real.pi_pos]

/-- **Spectral parameter of the 1D open segment**:
`(openSegment1D m).spectralParam = 2 * (1 - cos(π / (m + 1)))` for `0 < m`. -/
theorem spectralParam_openSegment1D {m : ℕ} (hm : 0 < m) :
    (openSegment1D m).spectralParam = 2 * (1 - Real.cos (Real.pi / ((m : ℝ) + 1))) := by
  let k₀ : Fin m := ⟨0, hm⟩
  have heig : (-(openSegment1D m).laplaceMatrix) *ᵥ Matrix.discreteSineMode m k₀ =
      Matrix.poissonTridiagEig m k₀ • Matrix.discreteSineMode m k₀ := by
    rw [neg_laplaceMatrix_openSegment1D, Matrix.poissonTridiagEig_def]
    exact Matrix.mulVec_poissonTridiag_discreteSineMode m k₀
  have hμ := ((openSegment1D m).eq_spectralParam_of_neg_laplaceMatrix_mulVec
    (isConnected_openSegment1D hm) (Matrix.discreteSineMode_ne_zero m k₀)
    (Or.inl (discreteSineMode_zero_nonneg hm)) heig).symm
  rw [hμ, Matrix.poissonTridiagEig_eq_two_sub_two_cos]
  simp only [k₀, Nat.cast_zero, zero_add, one_mul]; ring
/-- **Perron eigenvector of the 1D open segment**:
`(openSegment1D m).perronVec j = √(2 / (m + 1)) * sin(π (j + 1) / (m + 1))` for `0 < m`. -/
theorem perronVec_openSegment1D {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (openSegment1D m).perronVec j =
      Real.sqrt (2 / ((m : ℝ) + 1)) *
        Real.sin (Real.pi * ((j.1 : ℝ) + 1) / ((m : ℝ) + 1)) := by
  let k₀ : Fin m := ⟨0, hm⟩
  let u : Fin m → ℝ := Real.sqrt (2 / ((m : ℝ) + 1)) • Matrix.discreteSineMode m k₀
  have hnn : ∀ i : Fin m, 0 ≤ u i :=
    fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (discreteSineMode_zero_nonneg hm i)
  have hnorm : u ⬝ᵥ u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_discreteSineMode_self]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / ((m : ℝ) + 1))
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    calc Real.sqrt (2 / ((m : ℝ) + 1)) * (Real.sqrt (2 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2))
        = (2 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) / 2) := by rw [← mul_assoc, hsq]
      _ = 1 := by field_simp
  have heig : (-(openSegment1D m).laplaceMatrix) *ᵥ u = Matrix.poissonTridiagEig m k₀ • u := by
    dsimp only [u]; rw [Matrix.mulVec_smul, neg_laplaceMatrix_openSegment1D,
      Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def, smul_comm]
  rw [congrFun (((openSegment1D m).eq_perronVec_of_neg_laplaceMatrix_mulVec
    (isConnected_openSegment1D hm) hnn hnorm heig).symm) j]
  dsimp only [u, k₀, Pi.smul_apply, Matrix.discreteSineMode_apply]
  rw [smul_eq_mul]; congr 2; push_cast; ring

private lemma semiOpenMode_nonneg {m : ℕ} (j : Fin m) :
    0 ≤ Real.sin (((m : ℝ) - (j.1 : ℝ)) * (Real.pi / (2 * (m : ℝ) + 1))) := by
  have hsub_pos : (0 : ℝ) < (m : ℝ) - (j.1 : ℝ) := by
    have : (j.1 : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
    linarith
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j.1)]

private lemma semiOpenMode_mulVec {m : ℕ} (hm : 0 < m) :
    let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
    let w : Fin m → ℝ := fun j ↦ Real.sin (((m : ℝ) - (j.1 : ℝ)) * θ)
    (-(semiOpenSegment1D m).laplaceMatrix) *ᵥ w = (2 * (1 - Real.cos θ)) • w := by
  intro θ w; ext i
  rw [Matrix.neg_mulVec, Pi.neg_apply, (semiOpenSegment1D m).laplaceMatrix_mulVec_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsplit : (∑ j : Fin m, (semiOpenSegment1D m).c i j * (w j - w i)) =
      (∑ j : Fin m, if j.1 + 1 = i.1 then w j - w i else 0) +
        ∑ j : Fin m, if i.1 + 1 = j.1 then w j - w i else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [semiOpenSegment1D_c]
    by_cases h1 : i.1 + 1 = j.1
    · simp [h1, show ¬ (j.1 + 1 = i.1) by omega]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  rw [hsplit, sum_pred_indicator, sum_succ_indicator, semiOpenSegment1D_κ]
  have hlo : (if hi : i.1 = 0 then (0 : ℝ) else w ⟨i.1 - 1, by omega⟩ - w i) =
      Real.sin (((m : ℝ) - (i.1 : ℝ) + 1) * θ) - w i := by
    split_ifs with hi
    · have hpi : ((m : ℝ) + 1) * θ = Real.pi - (m : ℝ) * θ := by
        dsimp [θ]; have : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      dsimp [w]; simp only [hi, Nat.cast_zero, sub_zero]; rw [hpi, Real.sin_pi_sub, sub_self]
    · dsimp [w]; rw [Nat.cast_sub (Nat.pos_of_ne_zero hi), Nat.cast_one]; congr 2; ring
  have hhi : -(if i.1 + 1 = m then (1 : ℝ) else 0) * w i +
      (if hi : i.1 + 1 = m then (0 : ℝ) else w ⟨i.1 + 1, by omega⟩ - w i) =
      Real.sin (((m : ℝ) - (i.1 : ℝ) - 1) * θ) - w i := by
    split_ifs with hi
    · have hm_eq : (m : ℝ) - (i.1 : ℝ) - 1 = 0 := by
        have : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi
        linarith
      rw [hm_eq, zero_mul, Real.sin_zero]; ring
    · dsimp [w]; push_cast
      rw [show (m : ℝ) - ((i.1 : ℝ) + 1) = (m : ℝ) - (i.1 : ℝ) - 1 by ring]; ring
  have htrig : Real.sin (((m : ℝ) - (i.1 : ℝ) + 1) * θ) +
      Real.sin (((m : ℝ) - (i.1 : ℝ) - 1) * θ) = 2 * Real.cos θ * w i := by
    dsimp [w]
    rw [show ((m : ℝ) - (i.1 : ℝ) + 1) * θ = ((m : ℝ) - (i.1 : ℝ)) * θ + θ by ring,
      show ((m : ℝ) - (i.1 : ℝ) - 1) * θ = ((m : ℝ) - (i.1 : ℝ)) * θ - θ by ring,
      Real.sin_add, Real.sin_sub]; ring
  linarith

private lemma revPerm_sub_eq_succ {m : ℕ} (j : Fin m) :
    (m : ℝ) - ((Fin.revPerm j).1 : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by
  rw [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub j.isLt]; push_cast; ring

private lemma semiOpenMode_dotProduct_self {m : ℕ} (hm : 0 < m) :
    let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
    let w : Fin m → ℝ := fun j ↦ Real.sin (((m : ℝ) - (j.1 : ℝ)) * θ)
    w ⬝ᵥ w = (2 * (m : ℝ) + 1) / 4 := by
  intro θ w
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) (by
    dsimp [θ]; rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos])
  have hrev : w ⬝ᵥ w = ∑ r ∈ Finset.range m, Real.sin (((r + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    change (∑ j : Fin m, w j * w j) = _
    rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ w j * w j)]
    simp_rw [show ∀ j : Fin m, w (Fin.revPerm j) * w (Fin.revPerm j) =
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ) ^ 2 from fun j ↦ by
      dsimp [w]; rw [revPerm_sub_eq_succ j, sq]]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ Real.sin (((r + 1 : ℕ) : ℝ) * θ) ^ 2) m
  let g : ℕ → ℝ := fun r ↦ Real.sin ((2 * (r : ℝ) + 1) * θ)
  have htelesc : (2 * Real.sin θ) *
      (∑ r ∈ Finset.range m, Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ)) = g m - g 0 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (Finset.sum_range_sub g m)
    dsimp [g]
    rw [show (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      show (2 * (r : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring
  have hgm : g m = 0 := by
    dsimp [g, θ]; rw [mul_div_cancel₀ _ (by positivity), Real.sin_pi]
  have hcos_sum : (∑ r ∈ Finset.range m, Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ)) = -1 / 2 := by
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin θ ≠ 0)
    rw [htelesc, hgm]; dsimp [g]; simp; ring
  rw [hrev]
  simp_rw [show ∀ r : ℕ, Real.sin (((r + 1 : ℕ) : ℝ) * θ) ^ 2 =
      (1 - Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ)) / 2 from fun r ↦ by
    rw [mul_assoc 2, Real.cos_two_mul, Real.cos_sq']; ring,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, hcos_sum]
  ring

/-- **Spectral parameter of the 1D semi-open segment**:
`(semiOpenSegment1D m).spectralParam = 2 * (1 - cos(π / (2m + 1)))` for `0 < m`. -/
theorem spectralParam_semiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (semiOpenSegment1D m).spectralParam =
      2 * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
  let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
  let w : Fin m → ℝ := fun j ↦ Real.sin (((m : ℝ) - (j.1 : ℝ)) * θ)
  have hnorm : w ⬝ᵥ w = (2 * (m : ℝ) + 1) / 4 := semiOpenMode_dotProduct_self hm
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) / 4 := by positivity
    rw [h0, zero_dotProduct] at hnorm; linarith
  exact ((semiOpenSegment1D m).eq_spectralParam_of_neg_laplaceMatrix_mulVec
    (isConnected_semiOpenSegment1D hm) hw_ne (Or.inl semiOpenMode_nonneg)
    (semiOpenMode_mulVec hm)).symm
/-- **Perron eigenvector of the 1D semi-open segment** (reservoir at `j.1 = m - 1`):
`(semiOpenSegment1D m).perronVec j = √(4 / (2m + 1)) * sin(π (m - j) / (2m + 1))` for `0 < m`. -/
theorem perronVec_semiOpenSegment1D {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (semiOpenSegment1D m).perronVec j =
      Real.sqrt (4 / (2 * (m : ℝ) + 1)) *
        Real.sin (Real.pi * ((m : ℝ) - (j.1 : ℝ)) / (2 * (m : ℝ) + 1)) := by
  let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
  let w : Fin m → ℝ := fun i ↦ Real.sin (((m : ℝ) - (i.1 : ℝ)) * θ)
  let u : Fin m → ℝ := Real.sqrt (4 / (2 * (m : ℝ) + 1)) • w
  have hnn : ∀ i : Fin m, 0 ≤ u i :=
    fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (semiOpenMode_nonneg i)
  have hnorm : u ⬝ᵥ u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [semiOpenMode_dotProduct_self hm]
    have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 / (2 * (m : ℝ) + 1))
    have hne : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    calc Real.sqrt (4 / (2 * (m : ℝ) + 1)) *
            (Real.sqrt (4 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 4))
        = (4 / (2 * (m : ℝ) + 1)) * ((2 * (m : ℝ) + 1) / 4) := by rw [← mul_assoc, hsq]
      _ = 1 := by field_simp
  have heig : (-(semiOpenSegment1D m).laplaceMatrix) *ᵥ u = (2 * (1 - Real.cos θ)) • u := by
    dsimp only [u]; rw [Matrix.mulVec_smul, semiOpenMode_mulVec hm, smul_comm]
  rw [congrFun (((semiOpenSegment1D m).eq_perronVec_of_neg_laplaceMatrix_mulVec
    (isConnected_semiOpenSegment1D hm) hnn hnorm heig).symm) j]
  dsimp only [u, w, θ, Pi.smul_apply]; rw [smul_eq_mul]; congr 2; ring

/-- **Spectral parameter of `lowerSemiOpenSegment1D m`** (reservoir at `j.1 = 0`). -/
theorem spectralParam_lowerSemiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (lowerSemiOpenSegment1D m).spectralParam =
      2 * (1 - Real.cos (Real.pi / (2 * (m : ℝ) + 1))) := by
  rw [lowerSemiOpenSegment1D_eq_comapEquiv,
    ReservoirNetwork.spectralParam_comapEquiv Fin.revPerm (isConnected_semiOpenSegment1D hm),
    spectralParam_semiOpenSegment1D hm]
/-- **Perron eigenvector of `lowerSemiOpenSegment1D m`** (reservoir at `j.1 = 0`), given by the
unreversed sine profile `√(4 / (2m + 1)) * sin(π (j + 1) / (2m + 1))`. -/
theorem perronVec_lowerSemiOpenSegment1D {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (lowerSemiOpenSegment1D m).perronVec j =
      Real.sqrt (4 / (2 * (m : ℝ) + 1)) *
        Real.sin (Real.pi * ((j.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)) := by
  rw [lowerSemiOpenSegment1D_eq_comapEquiv,
    ReservoirNetwork.perronVec_comapEquiv_apply Fin.revPerm (isConnected_semiOpenSegment1D hm),
    perronVec_semiOpenSegment1D hm, revPerm_sub_eq_succ j, Nat.cast_add, Nat.cast_one]

/-- **Orientation counterexample on `semiOpenSegment1D 2`**: when the reservoir sits at the upper
endpoint `j = 1` (`i = 2` in `{1, 2} ⊂ {1, 2, ...}`), the unreversed vector
`j ↦ √(4 / 5) * sin(π (j + 1) / 5)` does not satisfy the Perron eigenvalue equation for
`-(semiOpenSegment1D 2).laplaceMatrix`. -/
theorem neg_laplaceMatrix_semiOpenSegment1D_two_mulVec_unreversed_ne :
    (-(semiOpenSegment1D 2).laplaceMatrix) *ᵥ
        (fun j : Fin 2 ↦ Real.sqrt (4 / 5) * Real.sin (Real.pi * ((j.1 : ℝ) + 1) / 5)) ≠
      (semiOpenSegment1D 2).spectralParam •
        (fun j : Fin 2 ↦ Real.sqrt (4 / 5) * Real.sin (Real.pi * ((j.1 : ℝ) + 1) / 5)) := by
  intro heq
  let v : Fin 2 → ℝ := fun j ↦ Real.sqrt (4 / 5) * Real.sin (Real.pi * ((j.1 : ℝ) + 1) / 5)
  have h0 : ((-(semiOpenSegment1D 2).laplaceMatrix) *ᵥ v) 0 =
      ((semiOpenSegment1D 2).spectralParam • v) 0 := congrFun heq 0
  have hlhs : ((-(semiOpenSegment1D 2).laplaceMatrix) *ᵥ v) 0 = v 0 - v 1 := by
    rw [Matrix.neg_mulVec, Pi.neg_apply, (semiOpenSegment1D 2).laplaceMatrix_mulVec_apply,
      Fin.sum_univ_two]
    simp only [semiOpenSegment1D_κ, semiOpenSegment1D_c, Fin.val_zero, Fin.val_one]; norm_num
  have hsin_lt : Real.sin (Real.pi / 5) < Real.sin (2 * Real.pi / 5) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hv0 : v 0 = Real.sqrt (4 / 5) * Real.sin (Real.pi / 5) := by
    simp only [v, Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  have hv1 : v 1 = Real.sqrt (4 / 5) * Real.sin (2 * Real.pi / 5) := by
    simp only [v, Fin.val_one, Nat.cast_one]; congr 2; ring
  have hsqrt : 0 < Real.sqrt (4 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hlhs_neg : ((-(semiOpenSegment1D 2).laplaceMatrix) *ᵥ v) 0 < 0 := by
    rw [hlhs, hv0, hv1]; nlinarith
  have hlam_pos : 0 < (semiOpenSegment1D 2).spectralParam :=
    (semiOpenSegment1D 2).spectralParam_pos (isConnected_semiOpenSegment1D (by decide))
      (hasNonemptyBoundary_semiOpenSegment1D (by decide))
  have hrhs_pos : 0 < ((semiOpenSegment1D 2).spectralParam • v) 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, hv0]
    exact mul_pos hlam_pos (mul_pos hsqrt
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])))
  linarith

private lemma two_mul_sin_half_mul_sum_range_sin (m : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * (∑ r ∈ Finset.range m, Real.sin (((r + 1 : ℕ) : ℝ) * θ)) =
      Real.cos (θ / 2) - Real.cos (((m : ℝ) + 1 / 2) * θ) := by
  let h : ℕ → ℝ := fun r ↦ Real.cos (((r : ℝ) + 1 / 2) * θ)
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans ((Finset.sum_range_sub' h m).trans ?_)
  · dsimp [h]
    rw [show ((r : ℝ) + 1 / 2) * θ = ((r + 1 : ℕ) : ℝ) * θ - θ / 2 by push_cast; ring,
      show (((r + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((r + 1 : ℕ) : ℝ) * θ + θ / 2 by ring,
      Real.cos_sub, Real.cos_add]; ring
  · dsimp [h]; congr 2; ring

private lemma half_div_sq_le_cos_div_sin_sq {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    (1 / 2) / φ ^ 2 ≤ Real.cos φ ^ 2 / Real.sin φ ^ 2 := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin φ ≤ Real.cos φ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith)
  have hcos_lb : 1 / 2 ≤ Real.cos φ ^ 2 := by
    have := pow_le_pow_left₀ hsin_pos.le hsin_le 2; linarith [Real.sin_sq_add_cos_sq φ]
  have hsin_ub : Real.sin φ ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ hsin_pos.le (Real.sin_lt h0).le 2
  exact (div_le_div_of_nonneg_left (by norm_num) (pow_pos hsin_pos 2) hsin_ub).trans
    (div_le_div_of_nonneg_right hcos_lb (pow_pos hsin_pos 2).le)

/-- **Universal 1D Perron balance lower bound for `openSegment1D m`**:
`(4 / π²) * m ≤ ((openSegment1D m).perronVec ⬝ᵥ 1) ^ 2` for every `0 < m`. -/
theorem four_div_pi_sq_mul_le_sq_perronVec_openSegment1D {m : ℕ} (hm : 0 < m) :
    (4 / Real.pi ^ 2) * (m : ℝ) ≤ ((openSegment1D m).perronVec ⬝ᵥ (1 : Fin m → ℝ)) ^ 2 := by
  let θ : ℝ := Real.pi / ((m : ℝ) + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hφ_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hφ_le : θ / 2 ≤ Real.pi / 4 := by
    dsimp [θ]; rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hdot : (openSegment1D m).perronVec ⬝ᵥ (1 : Fin m → ℝ) =
      Real.sqrt (2 / ((m : ℝ) + 1)) * (Real.cos (θ / 2) / Real.sin (θ / 2)) := by
    simp only [dotProduct, Pi.one_apply, mul_one, perronVec_openSegment1D hm, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.sin (Real.pi * ((r : ℝ) + 1) / ((m : ℝ) + 1))) m,
      Finset.sum_congr rfl fun (r : ℕ) _ ↦
        show Real.sin (Real.pi * ((r : ℝ) + 1) / ((m : ℝ) + 1)) =
          Real.sin (((r + 1 : ℕ) : ℝ) * θ) by dsimp [θ]; push_cast; congr 1; ring]
    have htelesc := two_mul_sin_half_mul_sum_range_sin m θ
    have harg : ((m : ℝ) + 1 / 2) * θ = Real.pi - θ / 2 := by
      dsimp [θ]; have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [harg, Real.cos_pi_sub, sub_neg_eq_add] at htelesc
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin (θ / 2) ≠ 0)
    rw [htelesc]; have hs_ne := hsin_pos.ne'; field_simp; ring
  rw [hdot, mul_pow, Real.sq_sqrt (by positivity), div_pow]
  have hval : (2 / ((m : ℝ) + 1)) * ((1 / 2) / (θ / 2) ^ 2) =
      (4 / Real.pi ^ 2) * ((m : ℝ) + 1) := by
    dsimp [θ]; have : (m : ℝ) + 1 ≠ 0 := by positivity
    have := Real.pi_ne_zero; field_simp; ring
  calc (4 / Real.pi ^ 2) * (m : ℝ)
      ≤ (4 / Real.pi ^ 2) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 / ((m : ℝ) + 1)) * ((1 / 2) / (θ / 2) ^ 2) := hval.symm
    _ ≤ (2 / ((m : ℝ) + 1)) * (Real.cos (θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (half_div_sq_le_cos_div_sin_sq hφ_pos hφ_le) (by positivity)

/-- **Universal 1D Perron balance lower bound for `semiOpenSegment1D m`**:
`(4 / π²) * m ≤ ((semiOpenSegment1D m).perronVec ⬝ᵥ 1) ^ 2` for every `0 < m`. -/
theorem four_div_pi_sq_mul_le_sq_perronVec_semiOpenSegment1D {m : ℕ} (hm : 0 < m) :
    (4 / Real.pi ^ 2) * (m : ℝ) ≤ ((semiOpenSegment1D m).perronVec ⬝ᵥ (1 : Fin m → ℝ)) ^ 2 := by
  let θ : ℝ := Real.pi / (2 * (m : ℝ) + 1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hφ_pos : 0 < θ / 2 := by dsimp [θ]; positivity
  have hφ_le : θ / 2 ≤ Real.pi / 4 := by
    dsimp [θ]; rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hdot : (semiOpenSegment1D m).perronVec ⬝ᵥ (1 : Fin m → ℝ) =
      Real.sqrt (4 / (2 * (m : ℝ) + 1)) * (Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) := by
    simp only [dotProduct, Pi.one_apply, mul_one, perronVec_semiOpenSegment1D hm, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm
      (fun i ↦ Real.sin (Real.pi * ((m : ℝ) - (i.1 : ℝ)) / (2 * (m : ℝ) + 1)))]
    simp_rw [show ∀ i : Fin m,
        Real.sin (Real.pi * ((m : ℝ) - ((Fin.revPerm i).1 : ℝ)) / (2 * (m : ℝ) + 1)) =
          Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) from fun i ↦ by
      rw [revPerm_sub_eq_succ i]; dsimp [θ]; congr 1; ring]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.sin (((r + 1 : ℕ) : ℝ) * θ)) m]
    have htelesc := two_mul_sin_half_mul_sum_range_sin m θ
    have harg : ((m : ℝ) + 1 / 2) * θ = Real.pi / 2 := by
      dsimp [θ]; have : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [harg, Real.cos_pi_div_two, sub_zero] at htelesc
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin (θ / 2) ≠ 0)
    rw [htelesc]; have hs_ne := hsin_pos.ne'; field_simp
  have hsq : ((semiOpenSegment1D m).perronVec ⬝ᵥ (1 : Fin m → ℝ)) ^ 2 =
      (1 / (2 * (m : ℝ) + 1)) * (Real.cos (θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2) := by
    rw [hdot, mul_pow, Real.sq_sqrt (by positivity), div_pow]
    have hs_ne : Real.sin (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
    have hm_ne : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hval : (1 / (2 * (m : ℝ) + 1)) * ((1 / 2) / (θ / 2) ^ 2) =
      (2 * (2 * (m : ℝ) + 1)) / Real.pi ^ 2 := by
    dsimp [θ]; have : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    have := Real.pi_ne_zero; field_simp
  rw [hsq]
  calc (4 / Real.pi ^ 2) * (m : ℝ)
      ≤ (2 * (2 * (m : ℝ) + 1)) / Real.pi ^ 2 := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (1 / (2 * (m : ℝ) + 1)) * ((1 / 2) / (θ / 2) ^ 2) := hval.symm
    _ ≤ (1 / (2 * (m : ℝ) + 1)) * (Real.cos (θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (half_div_sq_le_cos_div_sin_sq hφ_pos hφ_le) (by positivity)

end Papers.arxiv_2201_03463
