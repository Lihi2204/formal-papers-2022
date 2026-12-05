module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Edward Yu, "Turán problems for
   mixed graphs", arXiv:2210.12888, https://arxiv.org/abs/2210.12888, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12888.QuadraticStep
public import Papers.arxiv_2210_12888.Variational

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Mixed-Graph Families Achieving Every Positive Algebraic Degree

Formalizes Section 5.3 of Mani and Yu, *Turán Problems for Mixed
Graphs* (`arXiv:2210.12888`), under standard Lean axioms, establishing that every positive integer
arises as the algebraic degree over $\mathbb{Q}$ of the Turán density coefficient of a finite
family of mixed graphs, together with a compiling counterexample documenting the line-1052
odd-degree erratum:

1. **Realizing matrix thresholds by finite forbidden families (`ForbiddenIndex`,
   `forbiddenFamily`, `familyTuranDensityCoeff_forbiddenFamily`)**:
   for every zero-diagonal, complete-underlying mixed adjacency matrix $B$ of size $r$ with at
   least one directed arc, the finite family $\mathcal{F}_B$ of all $B$-free mixed graphs on at
   most $r + 1$ vertices satisfies $\theta(\mathcal{F}_B) = \theta(B) \in (1, 2]$ and
   $g_{\theta(\mathcal{F}_B)}(B) = 1$.
2. **Two-vertex extension operator and maximizing-vector recursion
   (`MixedAdjMatrix.algDegreeStep`, `MixedAdjMatrix.isMaximizer_algDegreeStep`,
   `MixedAdjMatrix.density_algDegreeStep`)**:
   prepending the directed apex and undirected connector vertices to any matrix $A$ of positive
   size transforms a maximizing probability vector $y^*$ into $(u^*, v^*, (1 - u^* - v^*) y^*)$
   and updates the $\rho$-density by $g_\rho(A) \mapsto \rho^2 (2 - g_\rho(A)) /
   (2\rho(2 - g_\rho(A)) - 1)$ whenever $1 < \rho$ and $g_\rho(A) \le 1$.
3. **Even- and odd-degree matrix sequences and the line-1052 erratum counterexample
   (`evenMatrix`, `oddMatrix`, `evenMatrix_one_deleteFirst_counterexample`)**:
   iterating `algDegreeStep` from `zeroOne` produces matrices $B_k$ of size $2k + 1$ realizing
   every even algebraic degree $2k$ ($k \ge 1$) via `evenPolyDiff k`; iterating from `dirEdgeTwo`
   produces matrices $B'_m$ of size $2m + 2$ equal to deleting the *last* row and column of
   $B_{m+1}$ and realizing every odd algebraic degree $2m + 1$ ($m \ge 0$) via `oddPolyDiff m`.
   By contrast, deleting the *first* row and column of $B_1$ yields a matrix with $D = 0$,
   $\theta = \infty$, and $\theta(\mathcal{F}) = \infty$.
4. **Main theorem (`exists_finite_family_turanDensityCoeff_algDegree`)**:
   for every $k \ge 1$, there exists a finite indexed family of finite mixed graphs whose Turán
   density coefficient is finite, algebraic over $\mathbb{Q}$, and has minimal polynomial of
   degree $k$ over $\mathbb{Q}$.

## Main declarations

All declarations reside in `Papers.arxiv_2210_12888` (with matrix API nested in
`Papers.arxiv_2210_12888.MixedAdjMatrix`):

- `turanDensityCoeff_le_familyTuranDensityCoeff`
- `ForbiddenIndex`, `forbiddenFamily`, `familyTuranDensityCoeff_forbiddenFamily`
- `MixedAdjMatrix.algDegreeStep`, `MixedAdjMatrix.algDegreeStepVec`,
  `MixedAdjMatrix.algDegreeStep_quadForm_eq`, `MixedAdjMatrix.isMaximizer_algDegreeStep`,
  `MixedAdjMatrix.density_algDegreeStep`
- `evenMatrix`, `density_evenMatrix_eq_div`, `familyTuranDensityCoeff_evenMatrix`
- `evenMatrix_one_deleteFirst_counterexample`
- `oddMatrix`, `oddMatrix_eq_evenMatrix_restrict_castSucc`, `density_oddMatrix_eq_div`,
  `familyTuranDensityCoeff_oddMatrix`
- `exists_finite_family_turanDensityCoeff_algDegree`

## Source correspondence

- `arxiv_submission.tex`:
  - `\label{l.find-family}` (Lemma 5.2): `ForbiddenIndex`, `forbiddenFamily`,
    `familyTuranDensityCoeff_forbiddenFamily`.
  - Section 5.3, extension matrices $B_k$ (lines 977–990): `MixedAdjMatrix.algDegreeStep`,
    `evenMatrix`, `evenMatrix_isPrincipalSubmatrix_succ`, `matrixTheta_evenMatrix_anti`.
  - Section 5.3, maximizing-vector Proposition 5.4 (lines 997–1006):
    `MixedAdjMatrix.algDegreeStepVec`, `MixedAdjMatrix.isMaximizer_algDegreeStep`.
  - `\label{prop.alg-recur-g}` (Corollary 5.5): `MixedAdjMatrix.density_algDegreeStep`.
  - `\label{thm.alg-degree}` (Theorem 1.10, proved lines 1033–1053):
    `density_evenMatrix_eq_div`, `familyTuranDensityCoeff_evenMatrix`,
    `oddMatrix`, `oddMatrix_eq_evenMatrix_restrict_castSucc`,
    `density_oddMatrix_eq_div`, `familyTuranDensityCoeff_oddMatrix`,
    `exists_finite_family_turanDensityCoeff_algDegree`.

## Formalization Notes

In the proof of `\label{thm.alg-degree}` (line 1052 of `arxiv_submission.tex`), the odd-degree
sequence $B'_k$ is described as deleting the *first* row and column of $B_k$. That literal
operation removes the directed apex vertex `0`; for $k = 1$, it leaves a size-2 matrix with
$D = 0$, matrix threshold $\theta = \infty$, and forbidden-family threshold $\theta = \infty$
(`evenMatrix_one_deleteFirst_counterexample`). Deleting the *last* row and column of $B_{m+1}$
(`Fin.castSuccEmb`) instead produces `oddMatrix m` (iterating `algDegreeStep` from `dirEdgeTwo`),
which realizes every odd algebraic degree $2m + 1$ ($m \ge 0$).
-/

@[expose] public section

namespace Papers.arxiv_2210_12888

open Combinatorics Combinatorics.MixedGraph Filter Finset Function Matrix Set
open scoped Combinatorics.MixedGraph ENNReal NNReal

section RealizingFamily

/-- Any member of an indexed family bounds `familyTuranDensityCoeff` from below. -/
theorem turanDensityCoeff_le_familyTuranDensityCoeff {ι : Type*} {U : ι → Type*}
    (ℱ : (i : ι) → MixedGraph (U i)) (i : ι) :
    turanDensityCoeff (ℱ i) ≤ familyTuranDensityCoeff ℱ := by
  rw [turanDensityCoeff_def, familyTuranDensityCoeff_def]
  refine iSup₂_mono' fun ρ hρ ↦ ⟨ρ, fun ε hε ↦ ?_, le_rfl⟩
  filter_upwards [hρ ε hε] with n hn G hG
  exact hn G (hG i)

namespace MixedAdjMatrix

/-- If `A.density ρ ≤ B.density ρ` for every `ρ ≥ 1`, then `B.matrixTheta ≤ A.matrixTheta`. -/
theorem matrixTheta_le_of_density_le {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {A : MixedAdjMatrix s} {B : MixedAdjMatrix r}
    (h : ∀ ρ : ℝ, 1 ≤ ρ → A.density ρ ≤ B.density ρ) :
    B.matrixTheta ≤ A.matrixTheta := by
  by_cases hB : B.matrixTheta = ⊤
  · suffices hA : A.matrixTheta = ⊤ by rw [hB, hA]
    by_contra hA
    have hA1 : 1 ≤ A.matrixTheta.toReal :=
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hA).mpr A.one_le_matrixTheta
    let ρ : ℝ := A.matrixTheta.toReal + 1
    have hBdens : B.density ρ ≤ 1 :=
      (B.ofReal_le_matrixTheta_iff_density_le_one hr ρ).mp (hB ▸ le_top)
    have hle : ENNReal.ofReal ρ ≤ A.matrixTheta :=
      (A.ofReal_le_matrixTheta_iff_density_le_one hs ρ).mpr ((h ρ (by linarith)).trans hBdens)
    rw [← ENNReal.ofReal_toReal hA, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
    linarith
  · have hB1 : 1 ≤ B.matrixTheta.toReal :=
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hB).mpr B.one_le_matrixTheta
    have hofReal : ENNReal.ofReal B.matrixTheta.toReal = B.matrixTheta := ENNReal.ofReal_toReal hB
    have hBdens : B.density B.matrixTheta.toReal ≤ 1 :=
      (B.ofReal_le_matrixTheta_iff_density_le_one hr B.matrixTheta.toReal).mp hofReal.le
    rw [← hofReal]
    exact (A.ofReal_le_matrixTheta_iff_density_le_one hs B.matrixTheta.toReal).mpr
      ((h B.matrixTheta.toReal hB1).trans hBdens)

/-- The template graph `A.toMixedGraph` embeds into `A.matrixGraph (fun _ ↦ 1)`. -/
theorem toMixedGraph_isContained_matrixGraph_one {r : ℕ} (A : MixedAdjMatrix r) :
    A.toMixedGraph ⊑ₘ A.matrixGraph (fun _ ↦ 1) :=
  isContained_iff_exists_injective.mpr
    ⟨fun i ↦ ⟨i, 0⟩, fun _ _ h ↦ congrArg Sigma.fst h,
      fun _ _ hij ↦ Adj.of_undir ⟨fun h ↦ hij.1 (congrArg Sigma.fst h), hij.2⟩,
      fun _ _ hij ↦ hij⟩

/-- If `B` has a directed entry `B.D i j = 2`, then `dirCompleteBipartite t t` embeds into
`B.matrixGraph (fun _ ↦ t)` for every `t : ℕ`. -/
theorem dirCompleteBipartite_isContained_matrixGraph {r : ℕ} {B : MixedAdjMatrix r}
    (hdir : ∃ i j, B.D i j = 2) (t : ℕ) :
    dirCompleteBipartite t t ⊑ₘ B.matrixGraph (fun _ ↦ t) := by
  obtain ⟨i₀, j₀, hD⟩ := hdir
  have hij : i₀ ≠ j₀ := fun h ↦ by subst h; have := B.D_diag i₀; omega
  let f : Fin t ⊕ Fin t → Σ _ : Fin r, Fin t := Sum.elim (fun a ↦ ⟨i₀, a⟩) (fun b ↦ ⟨j₀, b⟩)
  have hfinj : Injective f := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
    · exact (hij (congrArg Sigma.fst h)).elim
    · exact (hij (congrArg Sigma.fst h).symm).elim
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)
  refine isContained_iff_exists_injective.mpr ⟨f, hfinj, fun _ _ h ↦ by simp at h, ?_⟩
  rintro (a | a) (b | b) hxy <;> simp at hxy
  exact hD

/-- Every zero-diagonal mixed adjacency matrix `B` of size `r` is `singleArcClique (r + 1)`-free. -/
theorem isFree_singleArcClique_succ {r : ℕ} {B : MixedAdjMatrix r}
    (hdiag : ∀ i, B.U i i = 0) : B.IsFree (singleArcClique (r + 1)) := by
  intro t _ hsub
  have hcard := hsub.chromaticNumber_le
  let c : (B.matrixGraph (fun _ ↦ t)).underlying.Coloring (Fin r) :=
    SimpleGraph.Coloring.mk (fun p ↦ p.1) fun {u v} huv heq ↦ by
      rcases (underlying_adj _ u v).mp huv with ⟨_, hU⟩ | hD | hD
      · rw [heq] at hU; have := hdiag v.1; omega
      · rw [matrixGraph_dir_adj, heq] at hD; have := B.D_diag v.1; omega
      · rw [matrixGraph_dir_adj, heq] at hD; have := B.D_diag v.1; omega
  have hle : (B.matrixGraph (fun _ ↦ t)).chromaticNumber ≤ r := by
    simpa [chromaticNumber_def, Fintype.card_fin] using c.colorable.chromaticNumber_le
  rw [chromaticNumber_singleArcClique] at hcard
  have hnat : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := hcard.trans hle
  norm_cast at hnat; omega

/-- Every complete-underlying mixed adjacency matrix `A` of size `r ≥ m` (`m ≥ 2`) containing a
directed arc contains `singleArcClique m` in its template graph `A.toMixedGraph`. -/
theorem singleArcClique_isContained_toMixedGraph_of_complete {r m : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r)
    {A : MixedAdjMatrix r} (hdir : ∃ i j, A.D i j = 2)
    (hcomp : ∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) :
    singleArcClique m ⊑ₘ A.toMixedGraph := by
  obtain ⟨i₀, j₀, hD⟩ := hdir
  have hij : i₀ ≠ j₀ := fun h ↦ by subst h; have := A.D_diag i₀; omega
  let z0 : Fin r := ⟨0, by omega⟩; let z1 : Fin r := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := fun h ↦ by have := congrArg Fin.val h; simp [z0, z1] at this
  let σ₁ : Fin r ≃ Fin r := Equiv.swap z0 i₀
  let j₁ : Fin r := σ₁.symm j₀
  have hj₁0 : j₁ ≠ z0 := fun h ↦ by
    have : j₀ = σ₁ z0 := by rw [← h]; exact (σ₁.apply_symm_apply j₀).symm
    rw [Equiv.swap_apply_left] at this; exact hij this.symm
  let σ : Fin r ≃ Fin r := (Equiv.swap z1 j₁).trans σ₁
  have hσ0 : σ z0 = i₀ := by
    change σ₁ (Equiv.swap z1 j₁ z0) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne hz01 hj₁0.symm, Equiv.swap_apply_left]
  have hσ1 : σ z1 = j₀ := by
    change σ₁ (Equiv.swap z1 j₁ z1) = j₀
    rw [Equiv.swap_apply_left]; exact σ₁.apply_symm_apply j₀
  let g : Fin m → Fin r := fun k ↦ σ ⟨k.1, by omega⟩
  have hginj : Injective g := fun a b hab ↦ Fin.ext (by
    have hval := congrArg Fin.val (σ.injective hab); exact hval)
  refine isContained_iff_exists_injective.mpr ⟨g, hginj, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
  · have hne : g u ≠ g v := fun h ↦ huv.1 (hginj h)
    have hpos := hcomp (g u) (g v) hne; have hUs := A.U_symm (g u) (g v)
    rcases A.entry_cases (g u) (g v) with ⟨hU, _, _⟩ | ⟨_, hD', _⟩ | ⟨_, _, hD'⟩ | ⟨hU, hD₁, hD₂⟩
    exacts [.of_undir ⟨hne, hU⟩, .of_dir hD', .of_dir_symm hD', by omega]
  · rw [singleArcClique_dir_adj] at huv
    change A.D (σ ⟨u.1, by omega⟩) (σ ⟨v.1, by omega⟩) = 2
    rw [show (⟨u.1, by omega⟩ : Fin r) = z0 from Fin.ext huv.1,
      show (⟨v.1, by omega⟩ : Fin r) = z1 from Fin.ext huv.2, hσ0, hσ1]; exact hD

end MixedAdjMatrix

/-- Index type for the finite family of all `B`-free mixed graphs on `Fin m` with `m ≤ r + 1`. -/
def ForbiddenIndex {r : ℕ} (B : MixedAdjMatrix r) : Type :=
  {p : Σ m : Fin (r + 2), MixedGraph (Fin m.1) // B.IsFree p.2}

lemma forbiddenIndex_def {r : ℕ} (B : MixedAdjMatrix r) :
    ForbiddenIndex B = {p : Σ m : Fin (r + 2), MixedGraph (Fin m.1) // B.IsFree p.2} := rfl

/-- `ForbiddenIndex B` is finite for every mixed adjacency matrix `B`. -/
noncomputable instance instFintypeForbiddenIndex {r : ℕ} (B : MixedAdjMatrix r) :
    Fintype (ForbiddenIndex B) := by classical exact Subtype.fintype _

/-- The finite family of all `B`-free mixed graphs on at most `r + 1` vertices. -/
def forbiddenFamily {r : ℕ} (B : MixedAdjMatrix r) (p : ForbiddenIndex B) :
    MixedGraph (Fin p.1.1.1) := p.1.2

lemma forbiddenFamily_def {r : ℕ} (B : MixedAdjMatrix r) (p : ForbiddenIndex B) :
    forbiddenFamily B p = p.1.2 := rfl

@[simp, grind =] theorem forbiddenFamily_apply {r : ℕ} (B : MixedAdjMatrix r)
    (p : ForbiddenIndex B) : forbiddenFamily B p = p.1.2 := rfl

/-- Every mixed adjacency matrix `B` is `forbiddenFamily B`-free. -/
theorem MixedAdjMatrix.isFamilyFree_forbiddenFamily {r : ℕ} (B : MixedAdjMatrix r) :
    B.IsFamilyFree (forbiddenFamily B) := fun t ht p ↦ p.2 t ht

/-- If `B` has at least one directed entry, then every `dirCompleteBipartite t t` (`t ≥ 1`) is
`forbiddenFamily B`-free. -/
theorem isFamilyFree_forbiddenFamily_dirCompleteBipartite {r : ℕ} {B : MixedAdjMatrix r}
    (hdir : ∃ i j, B.D i j = 2) {t : ℕ} (ht : 1 ≤ t) :
    IsFamilyFree (forbiddenFamily B) (dirCompleteBipartite t t) := fun p ↦
  (p.2 t ht).anti (B.dirCompleteBipartite_isContained_matrixGraph hdir t)

/-- If `B` is zero-diagonal and complete-underlying with at least one directed arc, then its
finite forbidden family `forbiddenFamily B` has Turán density coefficient equal to `B.matrixTheta`,
lying strictly above `1` and strictly below `⊤`, with `B.density` equal to `1` at the real
threshold. -/
theorem familyTuranDensityCoeff_forbiddenFamily {r : ℕ} {B : MixedAdjMatrix r}
    (hdir : ∃ i j, B.D i j = 2) (hdiag : ∀ i, B.U i i = 0)
    (hcomp : ∀ i j, i ≠ j → 0 < B.U i j + B.U j i + B.D i j + B.D j i) :
    familyTuranDensityCoeff (forbiddenFamily B) = B.matrixTheta ∧
      1 < familyTuranDensityCoeff (forbiddenFamily B) ∧
      familyTuranDensityCoeff (forbiddenFamily B) ≠ ⊤ ∧
      B.density (familyTuranDensityCoeffReal (forbiddenFamily B)) = 1 := by
  have hr2 : 2 ≤ r := by
    obtain ⟨i₀, j₀, hD⟩ := hdir
    have hne : i₀ ≠ j₀ := fun h ↦ by subst h; have := B.D_diag i₀; omega
    have hlt : 1 < Fintype.card (Fin r) := Fintype.one_lt_card_iff.mpr ⟨i₀, j₀, hne⟩
    rw [Fintype.card_fin] at hlt; omega
  have hle2 : familyTuranDensityCoeff (forbiddenFamily B) ≤ 2 :=
    familyTuranDensityCoeff_le_two_of_free_dirCompleteBipartite fun _ ht ↦
      isFamilyFree_forbiddenFamily_dirCompleteBipartite hdir ht
  have hfin : familyTuranDensityCoeff (forbiddenFamily B) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) hle2
  let p₀ : ForbiddenIndex B :=
    ⟨⟨⟨r + 1, Nat.lt_succ_self (r + 1)⟩, singleArcClique (r + 1)⟩,
      B.isFree_singleArcClique_succ hdiag⟩
  have hgt1 : 1 < familyTuranDensityCoeff (forbiddenFamily B) := by
    have h1lt : (1 : ℝ≥0∞) < turanDensityCoeff (singleArcClique (r + 1)) := by
      rw [turanDensityCoeff_singleArcClique (by omega)]
      have hr3 : (3 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r + 1)
      have hpos : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) - 2) := div_pos zero_lt_one (by linarith)
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    exact h1lt.trans_le (turanDensityCoeff_le_familyTuranDensityCoeff (forbiddenFamily B) p₀)
  have hR : ∀ (s : ℕ) (A : MixedAdjMatrix s), A.IsFamilyFree (forbiddenFamily B) →
      (∀ i, A.U i i = 0) → (∃ i j, A.D i j = 2) →
      (∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) → s ≤ r := by
    intro s A hAfree _ hAdir hAcomp
    by_contra hgt
    have hsub := A.singleArcClique_isContained_toMixedGraph_of_complete
      (by omega : 2 ≤ r + 1) (by omega : r + 1 ≤ s) hAdir hAcomp
    exact hAfree 1 le_rfl p₀ (hsub.trans A.toMixedGraph_isContained_matrixGraph_one)
  obtain ⟨_, ⟨⟨r', B'⟩, hB'_mem, _, hB'_theta, _⟩, hlb⟩ :=
    familyTuranDensityCoeff_variational hgt1 hfin r hR
  have hB_mem : (⟨r, B⟩ : Σ s : ℕ, MixedAdjMatrix s) ∈
      familyCandidateMatrices (forbiddenFamily B) r :=
    mem_familyCandidateMatrices.mpr ⟨by change 1 ≤ r; omega, le_rfl,
      B.isFamilyFree_forbiddenFamily, hdiag, hdir, hcomp⟩
  have hupper : familyTuranDensityCoeff (forbiddenFamily B) ≤ B.matrixTheta := hlb ⟨r, B⟩ hB_mem
  obtain ⟨hr'1, hr'le, hB'_free, hB'_diag, _, hB'_comp⟩ := mem_familyCandidateMatrices.mp hB'_mem
  dsimp only at hr'1 hr'le hB'_free hB'_diag hB'_comp
  have hnot_free : ¬ B.IsFree B'.toMixedGraph := fun hfreeB ↦
    hB'_free 1 le_rfl ⟨⟨⟨r', by omega⟩, B'.toMixedGraph⟩, hfreeB⟩
      B'.toMixedGraph_isContained_matrixGraph_one
  rw [MixedAdjMatrix.isFree_iff] at hnot_free; push Not at hnot_free
  obtain ⟨t, _, hnotfree_t⟩ := hnot_free
  rw [not_free, isContained_iff] at hnotfree_t
  obtain ⟨φ⟩ := hnotfree_t
  let f : Fin r' → Fin r := fun a ↦ (φ a).1
  have hfinj : Injective f := by
    intro a b hab
    by_contra hne
    have hpos := hB'_comp a b hne; have hUs := B'.U_symm a b
    have hadj' : B'.toMixedGraph.Adj a b := by
      rcases B'.entry_cases a b with ⟨hU, _, _⟩ | ⟨_, hD, _⟩ | ⟨_, _, hD⟩ | ⟨hU, hD₁, hD₂⟩
      exacts [.of_undir ⟨hne, hU⟩, .of_dir hD, .of_dir_symm hD, by omega]
    rcases (adj_iff _ _ _).mp (φ.map_adj hadj') with ⟨_, hU⟩ | hD | hD
    · change B.U (f a) (f b) = 1 at hU; rw [hab] at hU; have := hdiag (f b); omega
    · change B.D (f a) (f b) = 2 at hD; rw [hab] at hD; have := B.D_diag (f b); omega
    · change B.D (f b) (f a) = 2 at hD; rw [hab] at hD; have := B.D_diag (f b); omega
  let e : Fin r' ↪ Fin r := ⟨f, hfinj⟩
  have hdens_le : ∀ ρ : ℝ, 1 ≤ ρ → B'.density ρ ≤ B.density ρ := by
    intro ρ hρ
    rw [MixedAdjMatrix.density_le_iff hr'1]
    intro y' hy'0 hy'sum
    have hmat_le : ∀ a b : Fin r',
        B'.symWeightedMat ρ a b ≤ (B.restrict e).symWeightedMat ρ a b := by
      intro a b
      rw [B.restrict_symWeightedMat_apply e ρ a b]
      rcases B'.entry_cases a b with ⟨hU, _, _⟩ | ⟨_, hD, _⟩ | ⟨_, _, hD⟩ | ⟨hU, hD₁, hD₂⟩
      · have hab : a ≠ b := fun h ↦ by subst h; have := hB'_diag a; omega
        rw [B'.symWeightedMat_eq_one_of_U_eq_one ρ hU]
        rcases (adj_iff _ _ _).mp (φ.map_undir ⟨hab, hU⟩) with ⟨_, hBU⟩ | hBD | hBD
        · change B.U (e a) (e b) = 1 at hBU; rw [B.symWeightedMat_eq_one_of_U_eq_one ρ hBU]
        · change B.D (e a) (e b) = 2 at hBD
          rw [B.symWeightedMat_eq_rho_of_D_eq_two ρ hBD]; exact hρ
        · change B.D (e b) (e a) = 2 at hBD
          rw [B.symWeightedMat_symm, B.symWeightedMat_eq_rho_of_D_eq_two ρ hBD]; exact hρ
      · have hBD : B.D (e a) (e b) = 2 := φ.map_dir hD
        rw [B'.symWeightedMat_eq_rho_of_D_eq_two ρ hD, B.symWeightedMat_eq_rho_of_D_eq_two ρ hBD]
      · have hBD : B.D (e b) (e a) = 2 := φ.map_dir hD
        rw [B'.symWeightedMat_symm, B'.symWeightedMat_eq_rho_of_D_eq_two ρ hD,
          B.symWeightedMat_symm, B.symWeightedMat_eq_rho_of_D_eq_two ρ hBD]
      · rw [B'.symWeightedMat_eq_zero ρ hU hD₁ hD₂]
        exact B.symWeightedMat_nonneg (by linarith) (e a) (e b)
    have hq_le : B'.quadForm ρ y' ≤ (B.restrict e).quadForm ρ y' := by
      rw [B'.quadForm_eq_sum, (B.restrict e).quadForm_eq_sum]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (hmat_le a b) (mul_nonneg (hy'0 a) (hy'0 b))]
    exact (hq_le.trans ((B.restrict e).quadForm_le_density ρ hy'0 hy'sum)).trans
      (B.density_restrict_le e ρ)
  have hθ_eq : familyTuranDensityCoeff (forbiddenFamily B) = B.matrixTheta :=
    le_antisymm hupper
      (hB'_theta ▸ MixedAdjMatrix.matrixTheta_le_of_density_le (by omega) hr'1 hdens_le)
  have hdens_eq : B.density (familyTuranDensityCoeffReal (forbiddenFamily B)) = 1 := by
    rw [familyTuranDensityCoeffReal_def, hθ_eq]
    exact (B.density_matrixThetaReal_eq_one (by omega) hdiag hdir).1
  exact ⟨hθ_eq, hgt1, hfin, hdens_eq⟩

end RealizingFamily

section AlgDegreeStep

namespace MixedAdjMatrix

/-- The two-vertex extension `A ↦ A.algDegreeStep` of a mixed adjacency matrix `A` of size `r`,
prepending vertex `0` with directed arcs `0 → 1` and `0 → j + 2`, and vertex `1` with undirected
edges `1 — (j + 2)`, while keeping `A` on indices `j + 2`. -/
def algDegreeStep {r : ℕ} (A : MixedAdjMatrix r) : MixedAdjMatrix (r + 2) where
  U := Matrix.of fun i j ↦
    if h : 2 ≤ i.1 ∧ 2 ≤ j.1 then A.U ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else if (i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = 1) then 1
    else 0
  D := Matrix.of fun i j ↦
    if h : 2 ≤ i.1 ∧ 2 ≤ j.1 then A.D ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else if i.1 = 0 ∧ 0 < j.1 then 2
    else 0
  U_symm i j := by
    simp only [Matrix.of_apply]
    by_cases h1 : 2 ≤ i.1 ∧ 2 ≤ j.1
    · have h2 : 2 ≤ j.1 ∧ 2 ≤ i.1 := ⟨h1.2, h1.1⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      exact A.U_symm _ _
    · have h2 : ¬(2 ≤ j.1 ∧ 2 ≤ i.1) := fun h ↦ h1 ⟨h.2, h.1⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      by_cases h3 : (i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = 1)
      · have h4 : (j.1 = 1 ∧ 2 ≤ i.1) ∨ (2 ≤ j.1 ∧ i.1 = 1) := by omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h4)]
      · have h4 : ¬((j.1 = 1 ∧ 2 ≤ i.1) ∨ (2 ≤ j.1 ∧ i.1 = 1)) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4)]
  U_mem i j := by
    simp only [Matrix.of_apply]; split_ifs
    exacts [A.U_mem _ _, .inr rfl, .inl rfl]
  D_mem i j := by
    simp only [Matrix.of_apply]; split_ifs
    exacts [A.D_mem _ _, .inr rfl, .inl rfl]
  D_asymm i j hij := by
    simp only [Matrix.of_apply] at hij ⊢
    by_cases h1 : 2 ≤ i.1 ∧ 2 ≤ j.1
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at hij
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1.2, h1.1⟩)]; exact A.D_asymm _ _ hij
    · have h2 : ¬(2 ≤ j.1 ∧ 2 ≤ i.1) := fun h ↦ h1 ⟨h.2, h.1⟩
      rw [dite_eq_right_of_eq_false (eq_false h1)] at hij
      rw [dite_eq_right_of_eq_false (eq_false h2)]
      by_cases h3 : i.1 = 0 ∧ 0 < j.1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬(j.1 = 0 ∧ 0 < i.1)))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hij; exact (hij rfl).elim
  disjoint_U_D i j := by
    simp only [Matrix.of_apply]
    by_cases h1 : 2 ≤ i.1 ∧ 2 ≤ j.1
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
      exact A.disjoint_U_D _ _
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : i.1 = 0 ∧ 0 < j.1
      · exact Or.inl (ite_eq_right_of_eq_false _ _
          (eq_false (by omega : ¬((i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = 1)))))
      · exact Or.inr (ite_eq_right_of_eq_false _ _ (eq_false h2))

lemma algDegreeStep_U_def {r : ℕ} (A : MixedAdjMatrix r) (i j : Fin (r + 2)) :
    A.algDegreeStep.U i j =
      if h : 2 ≤ i.1 ∧ 2 ≤ j.1 then A.U ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
      else if (i.1 = 1 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 = 1) then 1 else 0 := rfl

lemma algDegreeStep_D_def {r : ℕ} (A : MixedAdjMatrix r) (i j : Fin (r + 2)) :
    A.algDegreeStep.D i j =
      if h : 2 ≤ i.1 ∧ 2 ≤ j.1 then A.D ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
      else if i.1 = 0 ∧ 0 < j.1 then 2 else 0 := rfl

@[simp, grind =] theorem algDegreeStep_U_zero_left {r : ℕ} (A : MixedAdjMatrix r)
    (j : Fin (r + 2)) : A.algDegreeStep.U 0 j = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_U_zero_right {r : ℕ} (A : MixedAdjMatrix r)
    (i : Fin (r + 2)) : A.algDegreeStep.U i 0 = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_U_one_one {r : ℕ} (A : MixedAdjMatrix r) :
    A.algDegreeStep.U 1 1 = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_U_one_succ_succ {r : ℕ} (A : MixedAdjMatrix r) (j : Fin r) :
    A.algDegreeStep.U 1 j.succ.succ = 1 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_U_succ_succ_one {r : ℕ} (A : MixedAdjMatrix r) (i : Fin r) :
    A.algDegreeStep.U i.succ.succ 1 = 1 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_U_succ_succ {r : ℕ} (A : MixedAdjMatrix r) (i j : Fin r) :
    A.algDegreeStep.U i.succ.succ j.succ.succ = A.U i j := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_zero_one {r : ℕ} (A : MixedAdjMatrix r) :
    A.algDegreeStep.D 0 1 = 2 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_zero_succ_succ {r : ℕ} (A : MixedAdjMatrix r) (j : Fin r) :
    A.algDegreeStep.D 0 j.succ.succ = 2 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_one_left {r : ℕ} (A : MixedAdjMatrix r)
    (j : Fin (r + 2)) : A.algDegreeStep.D 1 j = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_succ_succ_zero {r : ℕ} (A : MixedAdjMatrix r) (i : Fin r) :
    A.algDegreeStep.D i.succ.succ 0 = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_succ_succ_one {r : ℕ} (A : MixedAdjMatrix r) (i : Fin r) :
    A.algDegreeStep.D i.succ.succ 1 = 0 := by simp [algDegreeStep]
@[simp, grind =] theorem algDegreeStep_D_succ_succ {r : ℕ} (A : MixedAdjMatrix r) (i j : Fin r) :
    A.algDegreeStep.D i.succ.succ j.succ.succ = A.D i j := by simp [algDegreeStep]

/-- `algDegreeStep` preserves the zero-diagonal property. -/
theorem algDegreeStep_diag_zero {r : ℕ} {A : MixedAdjMatrix r} (hdiag : ∀ i, A.U i i = 0)
    (i : Fin (r + 2)) : A.algDegreeStep.U i i = 0 := by
  refine Fin.cases (by simp) (fun i' ↦ Fin.cases (by simp) (fun j ↦ ?_) i') i
  rw [algDegreeStep_U_succ_succ]; exact hdiag j

/-- `algDegreeStep` always contains a directed arc (`0 → 1`). -/
theorem algDegreeStep_exists_dir {r : ℕ} (A : MixedAdjMatrix r) :
    ∃ i j, A.algDegreeStep.D i j = 2 :=
  ⟨0, 1, A.algDegreeStep_D_zero_one⟩

/-- `algDegreeStep` preserves completeness of the underlying graph. -/
theorem algDegreeStep_complete {r : ℕ} {A : MixedAdjMatrix r}
    (hcomp : ∀ i j, i ≠ j → 0 < A.U i j + A.U j i + A.D i j + A.D j i) :
    ∀ i j : Fin (r + 2), i ≠ j →
      0 < A.algDegreeStep.U i j + A.algDegreeStep.U j i +
        A.algDegreeStep.D i j + A.algDegreeStep.D j i := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ ?_) i') i
  · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' ↦ Fin.cases (fun _ ↦ by simp)
      (fun j'' _ ↦ by simp) j') j
  · refine Fin.cases (fun _ ↦ by simp) (fun j' ↦ Fin.cases (fun h ↦ (h rfl).elim)
      (fun j'' _ ↦ by simp) j') j
  · refine Fin.cases (fun _ ↦ by simp) (fun j' ↦ Fin.cases (fun _ ↦ by simp)
      (fun j'' hne ↦ by simpa using hcomp i'' j'' (fun h ↦ hne (h ▸ rfl))) j') j

/-- `A` is a principal submatrix of `A.algDegreeStep` via the shift `j ↦ j.succ.succ`. -/
theorem isPrincipalSubmatrix_algDegreeStep {r : ℕ} (A : MixedAdjMatrix r) :
    A.IsPrincipalSubmatrix A.algDegreeStep := by
  let f : Fin r ↪o Fin (r + 2) :=
    OrderEmbedding.ofStrictMono (fun j : Fin r ↦ j.succ.succ) fun _ _ hab ↦
      Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hab)
  refine ⟨f, ?_⟩
  ext i j
  · change A.U i j = A.algDegreeStep.U i.succ.succ j.succ.succ; simp
  · change A.D i j = A.algDegreeStep.D i.succ.succ j.succ.succ; simp

/-- `algDegreeStep` never decreases `ρ`-density. -/
theorem density_le_density_algDegreeStep {r : ℕ} (A : MixedAdjMatrix r) (ρ : ℝ) :
    A.density ρ ≤ A.algDegreeStep.density ρ := by
  obtain ⟨f, hf⟩ := A.isPrincipalSubmatrix_algDegreeStep
  nth_rw 1 [hf]
  exact A.algDegreeStep.density_restrict_le f.toEmbedding ρ

/-- For `0 < r`, `algDegreeStep` never increases `matrixTheta`. -/
theorem matrixTheta_algDegreeStep_le {r : ℕ} (hr : 0 < r) (A : MixedAdjMatrix r) :
    A.algDegreeStep.matrixTheta ≤ A.matrixTheta :=
  matrixTheta_le_of_density_le (Nat.succ_pos _) hr fun ρ _ ↦ A.density_le_density_algDegreeStep ρ

/-- Deleting the last row and column commutes with `algDegreeStep`. -/
theorem algDegreeStep_restrict_castSucc {r : ℕ} (A : MixedAdjMatrix (r + 1)) :
    A.algDegreeStep.restrict Fin.castSuccEmb = (A.restrict Fin.castSuccEmb).algDegreeStep := by
  ext i j <;>
    simp only [restrict_U, restrict_D, algDegreeStep, Matrix.of_apply, Fin.castSuccEmb_apply,
      Fin.val_castSucc] <;>
    split_ifs <;> rfl

/-- Exact quadratic-form decomposition of `A.algDegreeStep` on probability vectors. -/
theorem algDegreeStep_quadForm_eq {r : ℕ} (A : MixedAdjMatrix r) (ρ : ℝ)
    {y : Fin (r + 2) → ℝ} (hysum : ∑ i, y i = 1) :
    A.algDegreeStep.quadForm ρ y =
      2 * ρ * y 0 * (1 - y 0) + 2 * y 1 * (1 - y 0 - y 1) +
        A.quadForm ρ (fun j ↦ y j.succ.succ) := by
  have hS : ∑ j : Fin r, y j.succ.succ = 1 - y 0 - y 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hysum; linarith
  have hsym00 : A.algDegreeStep.symWeightedMat ρ 0 0 = 0 := by simp
  have hsym01 : A.algDegreeStep.symWeightedMat ρ 0 1 = ρ :=
    A.algDegreeStep.symWeightedMat_eq_rho_of_D_eq_two ρ A.algDegreeStep_D_zero_one
  have hsym10 : A.algDegreeStep.symWeightedMat ρ 1 0 = ρ := by rw [symWeightedMat_symm, hsym01]
  have hsym11 : A.algDegreeStep.symWeightedMat ρ 1 1 = 0 := by simp
  have hsym0s : ∀ j : Fin r, A.algDegreeStep.symWeightedMat ρ 0 j.succ.succ = ρ := fun j ↦
    A.algDegreeStep.symWeightedMat_eq_rho_of_D_eq_two ρ (A.algDegreeStep_D_zero_succ_succ j)
  have hsyms0 : ∀ i : Fin r, A.algDegreeStep.symWeightedMat ρ i.succ.succ 0 = ρ := fun i ↦ by
    rw [symWeightedMat_symm, hsym0s i]
  have hsym1s : ∀ j : Fin r, A.algDegreeStep.symWeightedMat ρ 1 j.succ.succ = 1 := fun j ↦
    A.algDegreeStep.symWeightedMat_eq_one_of_U_eq_one ρ (A.algDegreeStep_U_one_succ_succ j)
  have hsyms1 : ∀ i : Fin r, A.algDegreeStep.symWeightedMat ρ i.succ.succ 1 = 1 := fun i ↦ by
    rw [symWeightedMat_symm, hsym1s i]
  have hsymss : ∀ i j : Fin r,
      A.algDegreeStep.symWeightedMat ρ i.succ.succ j.succ.succ = A.symWeightedMat ρ i j :=
    fun i j ↦ by simp [symWeightedMat_apply]
  rw [A.algDegreeStep.quadForm_eq_sum, A.quadForm_eq_sum]
  simp_rw [Fin.sum_univ_succ, Fin.succ_zero_eq_one, hsym00, hsym01, hsym10, hsym11, hsym0s,
    hsyms0, hsym1s, hsyms1, hsymss, mul_zero, zero_mul, zero_add, mul_one]
  have hsum0 : ∑ x : Fin r, y 0 * ρ * y x.succ.succ = y 0 * ρ * (1 - y 0 - y 1) := by
    rw [← Finset.mul_sum, hS]
  have hsum1 : ∑ x : Fin r, y 1 * y x.succ.succ = y 1 * (1 - y 0 - y 1) := by
    rw [← Finset.mul_sum, hS]
  have hsum_tail :
      ∑ x : Fin r,
          (y x.succ.succ * ρ * y 0 +
            (y x.succ.succ * y 1 + ∑ x_1 : Fin r, y x.succ.succ * A.symWeightedMat ρ x x_1 *
              y x_1.succ.succ)) =
        (1 - y 0 - y 1) * ρ * y 0 + (1 - y 0 - y 1) * y 1 +
          ∑ x : Fin r, ∑ x_1 : Fin r,
            y x.succ.succ * A.symWeightedMat ρ x x_1 * y x_1.succ.succ := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hS]; ring
  rw [hsum0, hsum1, hsum_tail]; ring

/-- On every probability vector `y : Fin (r + 2) → ℝ`, `A.algDegreeStep.quadForm ρ y` is bounded
above by `quadStep ρ (A.density ρ) (y 0) (y 1)`. -/
theorem algDegreeStep_quadForm_le_quadStep {r : ℕ} (A : MixedAdjMatrix r) (ρ : ℝ)
    {y : Fin (r + 2) → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hysum : ∑ i, y i = 1) :
    A.algDegreeStep.quadForm ρ y ≤ quadStep ρ (A.density ρ) (y 0) (y 1) := by
  rw [A.algDegreeStep_quadForm_eq ρ hysum, quadStep_def]
  have hS : ∑ j : Fin r, y j.succ.succ = 1 - y 0 - y 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hysum; linarith
  have hS_nonneg : 0 ≤ 1 - y 0 - y 1 := by
    rw [← hS]; exact Finset.sum_nonneg fun j _ ↦ hy0 j.succ.succ
  suffices htail : A.quadForm ρ (fun j ↦ y j.succ.succ) ≤ (1 - y 0 - y 1) ^ 2 * A.density ρ by
    linarith
  rcases hS_nonneg.eq_or_lt with hzero | hpos
  · have hall : ∀ j : Fin r, y j.succ.succ = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hy0 i.succ.succ).mp (by linarith) j
        (Finset.mem_univ j)
    have hq0 : A.quadForm ρ (fun j ↦ y j.succ.succ) = 0 := by
      rw [A.quadForm_eq_sum]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hall i]
    rw [hq0, ← hzero]; simp
  · set S : ℝ := 1 - y 0 - y 1
    let z : Fin r → ℝ := fun j ↦ S⁻¹ * y j.succ.succ
    have hz0 : ∀ j : Fin r, 0 ≤ z j := fun j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hy0 j.succ.succ)
    have hzsum : ∑ j : Fin r, z j = 1 := by
      simp only [z, ← Finset.mul_sum, hS]; exact inv_mul_cancel₀ hpos.ne'
    have hsmul : (fun j : Fin r ↦ y j.succ.succ) = S • z := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, z]; exact (mul_inv_cancel_left₀ hpos.ne' _).symm
    rw [hsmul, A.quadForm_smul ρ S z]
    exact mul_le_mul_of_nonneg_left (A.quadForm_le_density ρ hz0 hzsum) (sq_nonneg S)

/-- The extended probability vector `(u, v, (1 - u - v) • ystar)` on `Fin (r + 2)`. -/
def algDegreeStepVec {r : ℕ} (u v : ℝ) (ystar : Fin r → ℝ) : Fin (r + 2) → ℝ :=
  Fin.cons u (Fin.cons v ((1 - u - v) • ystar))

lemma algDegreeStepVec_def {r : ℕ} (u v : ℝ) (ystar : Fin r → ℝ) :
    algDegreeStepVec u v ystar = Fin.cons u (Fin.cons v ((1 - u - v) • ystar)) := rfl

@[simp, grind =] theorem algDegreeStepVec_zero {r : ℕ} (u v : ℝ) (ystar : Fin r → ℝ) :
    algDegreeStepVec u v ystar 0 = u := rfl
@[simp, grind =] theorem algDegreeStepVec_one {r : ℕ} (u v : ℝ) (ystar : Fin r → ℝ) :
    algDegreeStepVec u v ystar 1 = v := by
  rw [algDegreeStepVec_def, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
@[simp, grind =] theorem algDegreeStepVec_succ_succ {r : ℕ} (u v : ℝ) (ystar : Fin r → ℝ)
    (j : Fin r) : algDegreeStepVec u v ystar j.succ.succ = (1 - u - v) * ystar j := by
  simp [algDegreeStepVec_def]

/-- Nonnegativity of `algDegreeStepVec u v ystar` on the simplex. -/
theorem algDegreeStepVec_nonneg {r : ℕ} {u v : ℝ} {ystar : Fin r → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (hy0 : ∀ j, 0 ≤ ystar j)
    (i : Fin (r + 2)) : 0 ≤ algDegreeStepVec u v ystar i := by
  refine Fin.cases hu (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
  · rw [Fin.succ_zero_eq_one, algDegreeStepVec_one]; exact hv
  · rw [algDegreeStepVec_succ_succ]; exact mul_nonneg (by linarith) (hy0 j)

/-- Coordinate sum of `algDegreeStepVec u v ystar`. -/
theorem sum_algDegreeStepVec {r : ℕ} (u v : ℝ) {ystar : Fin r → ℝ} (hysum : ∑ j, ystar j = 1) :
    ∑ i : Fin (r + 2), algDegreeStepVec u v ystar i = 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
  simp_rw [algDegreeStepVec_zero, algDegreeStepVec_one, algDegreeStepVec_succ_succ,
    ← Finset.mul_sum, hysum]
  ring

/-- **Maximizing-vector recursion**: if `ystar` is a maximizing probability vector of `A` at
`ρ > 1` with `A.density ρ ≤ 1`, then the extended vector
`algDegreeStepVec (quadStepOptU ρ (A.density ρ)) (quadStepOptV ρ (A.density ρ)) ystar` is a
probability vector on `Fin (r + 2)` maximizing `A.algDegreeStep.quadForm ρ` with value
`quadStepMax ρ (A.density ρ)`. -/
theorem isMaximizer_algDegreeStep {r : ℕ} {A : MixedAdjMatrix r} {ρ : ℝ}
    (hρ : 1 < ρ) (hdens : A.density ρ ≤ 1) {ystar : Fin r → ℝ}
    (hy0 : ∀ j, 0 ≤ ystar j) (hysum : ∑ j, ystar j = 1) (hmax : A.quadForm ρ ystar = A.density ρ) :
    let u := quadStepOptU ρ (A.density ρ)
    let v := quadStepOptV ρ (A.density ρ)
    let yhat := algDegreeStepVec u v ystar
    (∀ i, 0 ≤ yhat i) ∧ (∑ i, yhat i = 1) ∧
      A.algDegreeStep.quadForm ρ yhat = A.algDegreeStep.density ρ ∧
      A.algDegreeStep.density ρ = quadStepMax ρ (A.density ρ) := by
  intro u v yhat
  have hyhat0 : ∀ i, 0 ≤ yhat i := algDegreeStepVec_nonneg (quadStepOptU_nonneg hρ hdens)
    (quadStepOptV_nonneg hρ hdens) (quadStepOptU_add_quadStepOptV_le_one hρ hdens) hy0
  have hyhat_sum : ∑ i, yhat i = 1 := sum_algDegreeStepVec u v hysum
  have hq_yhat : A.algDegreeStep.quadForm ρ yhat = quadStepMax ρ (A.density ρ) := by
    rw [A.algDegreeStep_quadForm_eq ρ hyhat_sum]
    have htail : (fun j : Fin r ↦ yhat j.succ.succ) = (1 - u - v) • ystar := by ext j; simp [yhat]
    rw [htail, A.quadForm_smul, hmax]
    simpa [yhat, quadStep_def] using
      quadStep_opt_eq_quadStepMax (quadStep_denom_pos hρ hdens).ne'
  have hle : A.algDegreeStep.density ρ ≤ quadStepMax ρ (A.density ρ) := by
    rw [A.algDegreeStep.density_le_iff (Nat.succ_pos _)]
    intro y hy0' hysum'
    exact (A.algDegreeStep_quadForm_le_quadStep ρ hy0' hysum').trans
      (quadStep_le_quadStepMax hρ hdens)
  have hdens_eq : A.algDegreeStep.density ρ = quadStepMax ρ (A.density ρ) :=
    le_antisymm hle (hq_yhat ▸ A.algDegreeStep.quadForm_le_density ρ hyhat0 hyhat_sum)
  exact ⟨hyhat0, hyhat_sum, hq_yhat.trans hdens_eq.symm, hdens_eq⟩

/-- **Density recursion under `algDegreeStep`**: for every mixed adjacency matrix `A` of positive
size, every `ρ > 1`, and `A.density ρ ≤ 1`,
`A.algDegreeStep.density ρ = ρ ^ 2 * (2 - A.density ρ) / (2 * ρ * (2 - A.density ρ) - 1)`. -/
theorem density_algDegreeStep {r : ℕ} (hr : 0 < r) {A : MixedAdjMatrix r} {ρ : ℝ}
    (hρ : 1 < ρ) (hdens : A.density ρ ≤ 1) :
    A.algDegreeStep.density ρ =
      ρ ^ 2 * (2 - A.density ρ) / (2 * ρ * (2 - A.density ρ) - 1) := by
  obtain ⟨ystar, hy0, hysum, hmax⟩ := A.exists_quadForm_eq_density hr ρ
  exact (isMaximizer_algDegreeStep hρ hdens hy0 hysum hmax).2.2.2

/-- For every `ρ ≥ 0`, the size-2 directed-arc matrix `dirEdgeTwo` has `ρ`-density `ρ / 2`. -/
theorem density_dirEdgeTwo {ρ : ℝ} (hρ : 0 ≤ ρ) : dirEdgeTwo.density ρ = ρ / 2 := by
  have hU : ∀ i j : Fin 2, dirEdgeTwo.U i j = 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hD : ∀ i j : Fin 2, dirEdgeTwo.D i j = if i = 0 ∧ j = 1 then 2 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hge : ρ / 2 ≤ dirEdgeTwo.density ρ := by
    have hq : dirEdgeTwo.quadForm ρ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = ρ / 2 := by
      rw [quadForm_eq_sum]; simp [Fin.sum_univ_two, symWeightedMat_apply, hU, hD]; ring
    exact hq ▸ dirEdgeTwo.quadForm_le_density ρ (fun _ ↦ by norm_num) (by norm_num)
  have hle : dirEdgeTwo.density ρ ≤ ρ / 2 := by
    rw [dirEdgeTwo.density_le_iff (by norm_num)]
    intro y _ hysum; rw [Fin.sum_univ_two] at hysum
    have hprod : 4 * (y 0 * y 1) ≤ 1 := by nlinarith [sq_nonneg (y 0 - y 1)]
    rw [quadForm_eq_sum]; simp only [Fin.sum_univ_two, symWeightedMat_apply, hU, hD]
    norm_num; nlinarith
  exact le_antisymm hle hge

end MixedAdjMatrix
end AlgDegreeStep

section EvenAndOddSequences

/-- Even-degree matrix sequence `B_k` of size `2 * k + 1`, starting from `zeroOne` and iterating
`algDegreeStep`. -/
def evenMatrix : (k : ℕ) → MixedAdjMatrix (2 * k + 1)
  | 0 => MixedAdjMatrix.zeroOne
  | k + 1 => (evenMatrix k).algDegreeStep

lemma evenMatrix_def :
    ∀ k : ℕ, evenMatrix k =
      match k with
      | 0 => MixedAdjMatrix.zeroOne
      | m + 1 => (evenMatrix m).algDegreeStep
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] lemma evenMatrix_zero : evenMatrix 0 = MixedAdjMatrix.zeroOne := rfl
@[simp, grind =] lemma evenMatrix_succ (k : ℕ) :
    evenMatrix (k + 1) = (evenMatrix k).algDegreeStep := rfl

/-- Every `evenMatrix k` has zero diagonal. -/
theorem evenMatrix_diag_zero (k : ℕ) (i : Fin (2 * k + 1)) : (evenMatrix k).U i i = 0 := by
  induction k with
  | zero => exact MixedAdjMatrix.zeroOne_U i i
  | succ _ ih => exact MixedAdjMatrix.algDegreeStep_diag_zero ih i

/-- Every `evenMatrix k` has complete underlying graph. -/
theorem evenMatrix_complete (k : ℕ) :
    ∀ i j : Fin (2 * k + 1), i ≠ j →
      0 < (evenMatrix k).U i j + (evenMatrix k).U j i +
        (evenMatrix k).D i j + (evenMatrix k).D j i := by
  induction k with
  | zero => intro i j hij; exact absurd (Fin.ext (by omega)) hij
  | succ _ ih => exact MixedAdjMatrix.algDegreeStep_complete ih

/-- For `k ≥ 1`, `evenMatrix k` has at least one directed arc. -/
theorem evenMatrix_exists_dir {k : ℕ} (hk : 1 ≤ k) : ∃ i j, (evenMatrix k).D i j = 2 := by
  cases k with
  | zero => omega
  | succ m => exact (evenMatrix m).algDegreeStep_exists_dir

/-- `evenMatrix k` is a principal submatrix of `evenMatrix (k + 1)`. -/
theorem evenMatrix_isPrincipalSubmatrix_succ (k : ℕ) :
    (evenMatrix k).IsPrincipalSubmatrix (evenMatrix (k + 1)) :=
  (evenMatrix k).isPrincipalSubmatrix_algDegreeStep

/-- The `ρ`-densities `(evenMatrix k).density ρ` are nondecreasing in `k`. -/
theorem density_evenMatrix_mono {j k : ℕ} (hjk : j ≤ k) (ρ : ℝ) :
    (evenMatrix j).density ρ ≤ (evenMatrix k).density ρ := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((evenMatrix _).density_le_density_algDegreeStep ρ)

/-- The matrix thresholds `(evenMatrix k).matrixTheta` are nonincreasing in `k`. -/
theorem matrixTheta_evenMatrix_anti {j k : ℕ} (hjk : j ≤ k) :
    (evenMatrix k).matrixTheta ≤ (evenMatrix j).matrixTheta :=
  MixedAdjMatrix.matrixTheta_le_of_density_le (Nat.succ_pos _) (Nat.succ_pos _)
    fun ρ _ ↦ density_evenMatrix_mono hjk ρ

/-- Rational evaluation formula for `(evenMatrix k).density ρ`: whenever `1 < ρ` and
`(evenMatrix k).density ρ ≤ 1`, the denominator `evenPolyQ k` is strictly positive at `ρ` and
`(evenMatrix k).density ρ = (evenPolyP k)(ρ) / (evenPolyQ k)(ρ)`. -/
theorem density_evenMatrix_eq_div (k : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (hdens : (evenMatrix k).density ρ ≤ 1) :
    0 < Polynomial.aeval ρ (evenPolyQ k) ∧
      (evenMatrix k).density ρ =
        Polynomial.aeval ρ (evenPolyP k) / Polynomial.aeval ρ (evenPolyQ k) := by
  induction k with
  | zero => simp [evenMatrix_zero]
  | succ m ih =>
    have hdens_m : (evenMatrix m).density ρ ≤ 1 :=
      (density_evenMatrix_mono (Nat.le_succ m) ρ).trans hdens
    obtain ⟨hQm_pos, hdiv_m⟩ := ih hdens_m
    have hdiv_le : Polynomial.aeval ρ (evenPolyP m) / Polynomial.aeval ρ (evenPolyQ m) ≤ 1 := by
      rwa [← hdiv_m]
    refine ⟨aeval_evenPolyQ_succ_pos m hρ hQm_pos hdiv_le, ?_⟩
    rw [evenMatrix_succ, (evenMatrix m).density_algDegreeStep (Nat.succ_pos _) hρ hdens_m,
      ← quadStepMax_def, hdiv_m,
      quadStepMax_evenPoly_div m hQm_pos.ne' (quadStepMax_denom_pos hρ hdiv_le).ne']

/-- For every `k ≥ 1`, the finite forbidden family `forbiddenFamily (evenMatrix k)` has finite
Turán density coefficient strictly above `1`, algebraic over `ℚ`, with minimal polynomial of
degree `2 * k` over `ℚ`. -/
theorem familyTuranDensityCoeff_evenMatrix {k : ℕ} (hk : 1 ≤ k) :
    let ℱ := forbiddenFamily (evenMatrix k)
    familyTuranDensityCoeff ℱ ≠ ⊤ ∧
      1 < familyTuranDensityCoeff ℱ ∧
      Polynomial.aeval (familyTuranDensityCoeffReal ℱ) (evenPolyDiff k) = 0 ∧
      IsAlgebraic ℚ (familyTuranDensityCoeffReal ℱ) ∧
      (minpoly ℚ (familyTuranDensityCoeffReal ℱ)).natDegree = 2 * k := by
  intro ℱ
  obtain ⟨_, hgt1, hfin, hdens1⟩ := familyTuranDensityCoeff_forbiddenFamily
    (evenMatrix_exists_dir hk) (evenMatrix_diag_zero k) (evenMatrix_complete k)
  set ρ : ℝ := familyTuranDensityCoeffReal ℱ
  have hρ : 1 < ρ := by
    have hlt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := by
      rwa [ENNReal.ofReal_one, ofReal_familyTuranDensityCoeffReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le zero_lt_one
      (one_le_familyTuranDensityCoeffReal hfin))).mp hlt
  obtain ⟨hQ_pos, hdiv⟩ := density_evenMatrix_eq_div k hρ hdens1.le
  have hroot : Polynomial.aeval ρ (evenPolyDiff k) = 0 :=
    aeval_evenPolyDiff_eq_zero_of_div_eq_one k hQ_pos.ne' (hdiv.symm.trans hdens1)
  exact ⟨hfin, hgt1, hroot, isAlgebraic_of_aeval_evenPolyDiff_eq_zero hk hroot,
    natDegree_minpoly_of_aeval_evenPolyDiff_eq_zero hk hroot⟩

/-- Counterexample to deleting the *first* row and column from `evenMatrix k` to obtain odd
algebraic degrees: at `k = 1`, `B := (evenMatrix 1).restrict (Fin.succEmb 2)` has zero directed
part (`B.D = 0`), infinite matrix threshold (`B.matrixTheta = ⊤`), and infinite forbidden-family
Turán density coefficient (`familyTuranDensityCoeff (forbiddenFamily B) = ⊤`). -/
theorem evenMatrix_one_deleteFirst_counterexample :
    let B : MixedAdjMatrix 2 := (evenMatrix 1).restrict (Fin.succEmb 2)
    B.D = 0 ∧ B.matrixTheta = ⊤ ∧ familyTuranDensityCoeff (forbiddenFamily B) = ⊤ := by
  intro B
  have hD0 : B.D = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have htheta : B.matrixTheta = ⊤ := by
    rw [MixedAdjMatrix.matrixTheta_def, sInf_eq_top]
    rintro _ ⟨y, rfl⟩
    have hdir0 : B.dirQuadForm y.weights = 0 := by simp [MixedAdjMatrix.dirQuadForm_def, hD0]
    simp [MixedAdjMatrix.simplexRatio_def, hdir0]
  have hfam : familyTuranDensityCoeff (forbiddenFamily B) = ⊤ := by
    rw [familyTuranDensityCoeff_eq_top_iff_dirDensity]
    let E : MixedGraph (Fin 2) :=
      { undir := ⊥, dir := ⟨fun i j ↦ i = 0 ∧ j = 1⟩
        isOriented_dir := by intro _ _ _ _; omega
        disjoint_undir_dir := by intro _ _ h; exact h.elim }
    have hBfreeE : B.IsFree E := fun t _ hsub ↦ by
      obtain ⟨φ⟩ := isContained_iff.mp hsub
      have hdir_edge : (B.matrixGraph (fun _ ↦ t)).dir.Adj (φ 0) (φ 1) := φ.map_dir ⟨rfl, rfl⟩
      rw [MixedAdjMatrix.matrixGraph_dir_adj, hD0] at hdir_edge; simp at hdir_edge
    let pE : ForbiddenIndex B := ⟨⟨⟨2, by omega⟩, E⟩, hBfreeE⟩
    intro δ hδ; refine Filter.Eventually.of_forall fun n G hG ↦ ?_
    have hno_dir : G.dirEdgeCount = 0 := by
      rw [dirEdgeCount_eq_zero_iff]; ext u v; simp only [Digraph.bot_adj, iff_false]; intro huv
      have hne : u ≠ v := G.ne_of_dir_adj huv
      exact hG pE (isContained_iff_exists_injective.mpr
        ⟨fun i ↦ if i = 0 then u else v, fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
          fun _ _ hab ↦ hab.elim, fun _ _ ⟨ha, hb⟩ ↦ by simpa [ha, hb] using huv⟩)
    rw [dirDensity_def, hno_dir, Nat.cast_zero, zero_div]; exact hδ.le
  exact ⟨hD0, htheta, hfam⟩

/-- Odd-degree matrix sequence `B'_m` of size `2 * m + 2`, starting from `dirEdgeTwo` and iterating
`algDegreeStep`. -/
def oddMatrix : (m : ℕ) → MixedAdjMatrix (2 * m + 2)
  | 0 => MixedAdjMatrix.dirEdgeTwo
  | m + 1 => (oddMatrix m).algDegreeStep

lemma oddMatrix_def : ∀ m : ℕ, oddMatrix m =
    match m with | 0 => MixedAdjMatrix.dirEdgeTwo | n + 1 => (oddMatrix n).algDegreeStep
  | 0 => rfl
  | _ + 1 => rfl

@[simp, grind =] lemma oddMatrix_zero : oddMatrix 0 = MixedAdjMatrix.dirEdgeTwo := rfl
@[simp, grind =] lemma oddMatrix_succ (m : ℕ) :
    oddMatrix (m + 1) = (oddMatrix m).algDegreeStep := rfl

/-- `oddMatrix m` equals deleting the *last* row and column (`Fin.castSuccEmb`) from
`evenMatrix (m + 1)`. -/
theorem oddMatrix_eq_evenMatrix_restrict_castSucc (m : ℕ) :
    oddMatrix m = (evenMatrix (m + 1)).restrict Fin.castSuccEmb := by
  induction m with
  | zero => ext i j <;> (fin_cases i <;> fin_cases j <;> rfl)
  | succ _ ih =>
    rw [oddMatrix_succ, evenMatrix_succ, MixedAdjMatrix.algDegreeStep_restrict_castSucc, ← ih]

/-- Every `oddMatrix m` has zero diagonal. -/
theorem oddMatrix_diag_zero (m : ℕ) (i : Fin (2 * m + 2)) : (oddMatrix m).U i i = 0 := by
  induction m with | zero => rfl | succ _ ih => exact MixedAdjMatrix.algDegreeStep_diag_zero ih i

/-- Every `oddMatrix m` has at least one directed arc. -/
theorem oddMatrix_exists_dir (m : ℕ) : ∃ i j, (oddMatrix m).D i j = 2 := by
  cases m with | zero => exact ⟨0, 1, rfl⟩ | succ n => exact (oddMatrix n).algDegreeStep_exists_dir

/-- Every `oddMatrix m` has complete underlying graph. -/
theorem oddMatrix_complete (m : ℕ) :
    ∀ i j : Fin (2 * m + 2), i ≠ j →
      0 < (oddMatrix m).U i j + (oddMatrix m).U j i +
        (oddMatrix m).D i j + (oddMatrix m).D j i := by
  induction m with
  | zero =>
    intro i j hij
    have hU : ∀ a b : Fin 2, MixedAdjMatrix.dirEdgeTwo.U a b = 0 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> rfl
    have hD : ∀ a b : Fin 2, MixedAdjMatrix.dirEdgeTwo.D a b = if a = 0 ∧ b = 1 then 2 else 0 :=
      fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl
    fin_cases i <;> fin_cases j <;> simp [oddMatrix_zero, hU, hD] at hij ⊢
  | succ _ ih => exact MixedAdjMatrix.algDegreeStep_complete ih

/-- `oddMatrix m` is a principal submatrix of `oddMatrix (m + 1)`. -/
theorem oddMatrix_isPrincipalSubmatrix_succ (m : ℕ) :
    (oddMatrix m).IsPrincipalSubmatrix (oddMatrix (m + 1)) :=
  (oddMatrix m).isPrincipalSubmatrix_algDegreeStep

/-- The `ρ`-densities `(oddMatrix m).density ρ` are nondecreasing in `m`. -/
theorem density_oddMatrix_mono {j m : ℕ} (hjm : j ≤ m) (ρ : ℝ) :
    (oddMatrix j).density ρ ≤ (oddMatrix m).density ρ := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((oddMatrix _).density_le_density_algDegreeStep ρ)

/-- The matrix thresholds `(oddMatrix m).matrixTheta` are nonincreasing in `m`. -/
theorem matrixTheta_oddMatrix_anti {j m : ℕ} (hjm : j ≤ m) :
    (oddMatrix m).matrixTheta ≤ (oddMatrix j).matrixTheta :=
  MixedAdjMatrix.matrixTheta_le_of_density_le (Nat.succ_pos _) (Nat.succ_pos _)
    fun ρ _ ↦ density_oddMatrix_mono hjm ρ

/-- Rational evaluation formula for `(oddMatrix m).density ρ`: whenever `1 < ρ` and
`(oddMatrix m).density ρ ≤ 1`, the denominator `oddPolyQ m` is strictly positive at `ρ` and
`(oddMatrix m).density ρ = (oddPolyP m)(ρ) / (oddPolyQ m)(ρ)`. -/
theorem density_oddMatrix_eq_div (m : ℕ) {ρ : ℝ} (hρ : 1 < ρ)
    (hdens : (oddMatrix m).density ρ ≤ 1) :
    0 < Polynomial.aeval ρ (oddPolyQ m) ∧
      (oddMatrix m).density ρ =
        Polynomial.aeval ρ (oddPolyP m) / Polynomial.aeval ρ (oddPolyQ m) := by
  induction m with
  | zero =>
    refine ⟨by rw [oddPolyQ_zero, map_ofNat]; norm_num, ?_⟩
    rw [oddMatrix_zero, MixedAdjMatrix.density_dirEdgeTwo (by linarith),
      oddPolyP_zero, oddPolyQ_zero, Polynomial.aeval_X, map_ofNat]
  | succ n ih =>
    have hdens_n : (oddMatrix n).density ρ ≤ 1 :=
      (density_oddMatrix_mono (Nat.le_succ n) ρ).trans hdens
    obtain ⟨hQn_pos, hdiv_n⟩ := ih hdens_n
    have hdiv_le : Polynomial.aeval ρ (oddPolyP n) / Polynomial.aeval ρ (oddPolyQ n) ≤ 1 := by
      rwa [← hdiv_n]
    refine ⟨aeval_oddPolyQ_succ_pos n hρ hQn_pos hdiv_le, ?_⟩
    rw [oddMatrix_succ, (oddMatrix n).density_algDegreeStep (Nat.succ_pos _) hρ hdens_n,
      ← quadStepMax_def, hdiv_n,
      quadStepMax_oddPoly_div n hQn_pos.ne' (quadStepMax_denom_pos hρ hdiv_le).ne']

/-- For every `m : ℕ`, the finite forbidden family `forbiddenFamily (oddMatrix m)` has finite
Turán density coefficient strictly above `1`, algebraic over `ℚ`, with minimal polynomial of
degree `2 * m + 1` over `ℚ`. -/
theorem familyTuranDensityCoeff_oddMatrix (m : ℕ) :
    let ℱ := forbiddenFamily (oddMatrix m)
    familyTuranDensityCoeff ℱ ≠ ⊤ ∧ 1 < familyTuranDensityCoeff ℱ ∧
      Polynomial.aeval (familyTuranDensityCoeffReal ℱ) (oddPolyDiff m) = 0 ∧
      IsAlgebraic ℚ (familyTuranDensityCoeffReal ℱ) ∧
      (minpoly ℚ (familyTuranDensityCoeffReal ℱ)).natDegree = 2 * m + 1 := by
  intro ℱ
  obtain ⟨_, hgt1, hfin, hdens1⟩ := familyTuranDensityCoeff_forbiddenFamily
    (oddMatrix_exists_dir m) (oddMatrix_diag_zero m) (oddMatrix_complete m)
  set ρ : ℝ := familyTuranDensityCoeffReal ℱ
  have hρ : 1 < ρ := by
    have hlt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := by
      rwa [ENNReal.ofReal_one, ofReal_familyTuranDensityCoeffReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le zero_lt_one
      (one_le_familyTuranDensityCoeffReal hfin))).mp hlt
  obtain ⟨hQ_pos, hdiv⟩ := density_oddMatrix_eq_div m hρ hdens1.le
  have hroot : Polynomial.aeval ρ (oddPolyDiff m) = 0 :=
    aeval_oddPolyDiff_eq_zero_of_div_eq_one m hQ_pos.ne' (hdiv.symm.trans hdens1)
  exact ⟨hfin, hgt1, hroot, isAlgebraic_of_aeval_oddPolyDiff_eq_zero m hroot,
    natDegree_minpoly_of_aeval_oddPolyDiff_eq_zero m hroot⟩

/-- For every positive integer `k`, there exists a finite indexed family of finite mixed graphs
whose Turán density coefficient is finite, algebraic over `ℚ`, and has algebraic degree `k` over
`ℚ`. -/
theorem exists_finite_family_turanDensityCoeff_algDegree (k : ℕ) (hk : 1 ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Type) (_ : ∀ i, Fintype (U i))
      (ℱ : (i : ι) → MixedGraph (U i)),
      familyTuranDensityCoeff ℱ ≠ ⊤ ∧
        IsAlgebraic ℚ (familyTuranDensityCoeffReal ℱ) ∧
        (minpoly ℚ (familyTuranDensityCoeffReal ℱ)).natDegree = k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨hfin, _, _, halg, hdeg⟩ := familyTuranDensityCoeff_evenMatrix hm
    exact ⟨ForbiddenIndex (evenMatrix m), inferInstance, fun p ↦ Fin p.1.1.1,
      fun _ ↦ inferInstance, forbiddenFamily (evenMatrix m), hfin, halg, by rw [hdeg]; omega⟩
  · obtain ⟨hfin, _, _, halg, hdeg⟩ := familyTuranDensityCoeff_oddMatrix m
    exact ⟨ForbiddenIndex (oddMatrix m), inferInstance, fun p ↦ Fin p.1.1.1,
      fun _ ↦ inferInstance, forbiddenFamily (oddMatrix m), hfin, halg, hdeg⟩

end EvenAndOddSequences

end Papers.arxiv_2210_12888
