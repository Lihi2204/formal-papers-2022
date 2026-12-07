module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.NodalDomains

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duval–Reiner Quadratic Form Identity for Signed Hypergraphs

This module formalizes Lemma 4.2 and Corollary 4.3 of Zhang–Hou (`arXiv:2207.02664v2`): the
Duval–Reiner quadratic form identity for the normalized Laplacian `normLaplacian = I - D⁻¹ A`
(with the `1 / 2` factor on the ordered-pair double sum, together with a `Fin 2` counterexample
showing that Lemma 4.2 fails without `1 / 2`), and its specialization to `D(g) (L - μ I) D(g)`
when `L g = μ g`.

## Main declarations

- `SignedHypergraph.weightedInner_mul_normLaplacian_mul_eq`,
  `SignedHypergraph.weightedInner_mul_normLaplacian_mul_eq_sum_edges`: Lemma 4.2 (Duval–Reiner
  identity) in ordered-pair and hyperedge-sum forms.
- `SignedHypergraph.weightedInner_diag_normLaplacian_sub_smul`: Corollary 4.3 for an
  eigenfunction `L g = μ g`.
- `SignedHypergraph.weightedInner_mul_normLaplacian_mul_unhalved_counterexample`: counterexample
  to Lemma 4.2 without the `1 / 2` factor on ordered pairs.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Lemma 4.2: `SignedHypergraph.weightedInner_mul_normLaplacian_mul_eq`,
    `SignedHypergraph.weightedInner_mul_normLaplacian_mul_unhalved_counterexample`.
  - Corollary 4.3: `SignedHypergraph.weightedInner_diag_normLaplacian_sub_smul`.

## Formalization Notes

Lemma 4.2 omits the factor `1 / 2` when summed over ordered pairs `(x, y)` (witnessed by
`weightedInner_mul_normLaplacian_mul_unhalved_counterexample`).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset Matrix

namespace SignedHypergraph

section DuvalReiner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 4.2 (Duval–Reiner identity)**: for any `f, g : V → ℝ`,
`⟨f g, L(f g)⟩ = ⟨f g, f (L g)⟩ + (1/2) ∑_{x} ∑_{y} A_{xy} g(x) g(y) (f(x) - f(y))²`.
When `∀ v, 0 < Γ.degree v`, `A_{xy} = deg(x) (-L_{xy})` for `x ≠ y`. -/
theorem weightedInner_mul_normLaplacian_mul_eq (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (f g : V → ℝ) :
    Γ.weightedInner (fun v ↦ f v * g v) (Γ.normLaplacian *ᵥ fun v ↦ f v * g v) =
      Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) +
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
          (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
            g x * g y * (f x - f y) ^ 2 := by
  have hL : ∀ u w : V → ℝ,
      Γ.weightedInner u (Γ.normLaplacian *ᵥ w) =
        ∑ x : V, (Γ.degree x : ℝ) * u x * w x -
          ∑ x : V, ∑ y : V, Γ.adjMatrix x y * u x * w y := fun u w ↦ by
    simp only [weightedInner_def, normLaplacian_mulVec_apply]
    have hterm : ∀ i : V, (Γ.degree i : ℝ) * u i *
        (w i - (Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) =
        (Γ.degree i : ℝ) * u i * w i - ∑ j : V, Γ.adjMatrix i j * u i * w j := fun i ↦ by
      have hd : (Γ.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
      have hmul : (Γ.degree i : ℝ) * u i *
          ((Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) =
          u i * ((Γ.degree i : ℝ) * (Γ.degree i : ℝ)⁻¹ * ∑ j : V, Γ.adjMatrix i j * w j) := by
        ring
      rw [mul_sub, hmul, mul_inv_cancel₀ hd, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : Γ.weightedInner (fun v ↦ f v * g v) (Γ.normLaplacian *ᵥ fun v ↦ f v * g v) =
      ∑ x : V, (Γ.degree x : ℝ) * (f x * g x) * (f x * g x) -
        ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x * g x) * (f y * g y) :=
    hL (fun v ↦ f v * g v) (fun v ↦ f v * g v)
  have h2 : Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) =
      ∑ x : V, (Γ.degree x : ℝ) * (f x * g x) * (f x * g x) -
        ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x) ^ 2 * g x * g y := by
    have heq : Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) =
        Γ.weightedInner (fun v ↦ (f v) ^ 2 * g v) (Γ.normLaplacian *ᵥ g) := by
      simp only [weightedInner_def]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [heq, hL]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ by ring
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hdiff : ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x) ^ 2 * g x * g y -
      ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x * g x) * (f y * g y) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 := by
    have hswap : ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f y) ^ 2 * g x * g y =
        ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x) ^ 2 * g x * g y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hsym : Γ.adjMatrix y x = Γ.adjMatrix x y := congrFun (congrFun Γ.isSymm_adjMatrix.eq x) y
      rw [hsym]
      ring
    have hsum2 : (2 : ℝ) * (∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x) ^ 2 * g x * g y -
        ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x * g x) * (f y * g y)) =
        ∑ x : V, ∑ y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 := by
      have hsub : ∑ x : V, ∑ y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 =
          ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x) ^ 2 * g x * g y +
          ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f y) ^ 2 * g x * g y -
          2 * ∑ x : V, ∑ y : V, Γ.adjMatrix x y * (f x * g x) * (f y * g y) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsub, hswap]
      ring
    linarith
  have hsum_adj : ∑ x : V, ∑ y : V,
      (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
        g x * g y * (f x - f y) ^ 2 =
      ∑ x : V, ∑ y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, Γ.degree_mul_neg_normLaplacian_of_ne hdeg hxy]
  rw [hsum_adj, ← hdiff, h1, h2]
  ring

/-- Edge-sum form of Lemma 4.2: the off-diagonal sum decomposes directly over hyperedges
`e ∈ Γ.edges` and pairs `x, y ∈ e`. -/
theorem weightedInner_mul_normLaplacian_mul_eq_sum_edges (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (f g : V → ℝ) :
    Γ.weightedInner (fun v ↦ f v * g v) (Γ.normLaplacian *ᵥ fun v ↦ f v * g v) =
      Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) +
        (1 / 2 : ℝ) * ∑ e ∈ Γ.edges, ∑ x ∈ e, ∑ y ∈ e,
          Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 := by
  rw [Γ.weightedInner_mul_normLaplacian_mul_eq hdeg f g]
  congr 2
  have hsplit : ∑ x : V, ∑ y : V,
      (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
        g x * g y * (f x - f y) ^ 2 =
      ∑ x : V, ∑ y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, Γ.degree_mul_neg_normLaplacian_of_ne hdeg hxy]
  rw [hsplit]
  have hpair : ∀ x y : V, Γ.adjMatrix x y * g x * g y * (f x - f y) ^ 2 =
      ∑ e ∈ Γ.edges, if x ∈ e ∧ y ∈ e then Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [Γ.adjMatrix_apply_of_ne hxy, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_filter]
  simp_rw [hpair]
  have hswap1 : ∀ x : V,
      (∑ y : V, ∑ e ∈ Γ.edges,
        if x ∈ e ∧ y ∈ e then Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 else 0) =
      ∑ e ∈ Γ.edges, ∑ y : V,
        if x ∈ e ∧ y ∈ e then Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 else 0 :=
    fun x ↦ Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hin : ∀ x : V, (∑ y : V, if x ∈ e ∧ y ∈ e then
      Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 else 0) =
      if x ∈ e then ∑ y ∈ e, Γ.edgeSign e * g x * g y * (f x - f y) ^ 2 else 0 := fun x ↦ by
    by_cases hxe : x ∈ e
    · simp only [hxe, true_and, ↓reduceIte, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp
    · simp [hxe]
  simp_rw [hin, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

/-- **Corollary 4.3**: If `L g = μ g` and `D(g)` is the diagonal matrix with `D(g)_{xx} = g(x)`,
then `⟨f, D(g)(L - μ I)D(g)f⟩ = (1/2) ∑_{x,y} deg(x) (-L_{xy}) g(x) g(y) (f(x) - f(y))²`. -/
theorem weightedInner_diag_normLaplacian_sub_smul (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) {g : V → ℝ} {μ : ℝ}
    (hg : Γ.normLaplacian *ᵥ g = μ • g) (f : V → ℝ) :
    Γ.weightedInner f ((Matrix.diagonal g * (Γ.normLaplacian - μ • (1 : Matrix V V ℝ)) *
        Matrix.diagonal g) *ᵥ f) =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
          g x * g y * (f x - f y) ^ 2 := by
  have h1 : (Matrix.diagonal g * (Γ.normLaplacian - μ • (1 : Matrix V V ℝ)) *
      Matrix.diagonal g) *ᵥ f =
      fun v ↦ g v * ((Γ.normLaplacian *ᵥ fun u ↦ f u * g u) v - μ * (f v * g v)) := by
    have hdiag_left : ∀ M : Matrix V V ℝ, ∀ u : V → ℝ,
        (Matrix.diagonal g * M) *ᵥ u = fun i ↦ g i * (M *ᵥ u) i := by
      intro M u
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum,
        mul_assoc]
    have hdiag_right : ∀ M : Matrix V V ℝ, ∀ u : V → ℝ,
        (M * Matrix.diagonal g) *ᵥ u = M *ᵥ fun j ↦ g j * u j := by
      intro M u
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
    rw [Matrix.mul_assoc, hdiag_left, hdiag_right]
    ext v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hfg : (fun j ↦ g j * f j) = (fun u ↦ f u * g u) := funext fun u ↦ mul_comm _ _
    rw [hfg, mul_comm (g v) (f v)]
  have hinner : Γ.weightedInner f (fun v ↦ g v * ((Γ.normLaplacian *ᵥ fun u ↦ f u * g u) v -
      μ * (f v * g v))) =
      Γ.weightedInner (fun v ↦ f v * g v) (Γ.normLaplacian *ᵥ fun v ↦ f v * g v) -
        Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) := by
    simp only [weightedInner_def, hg, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1, hinner, Γ.weightedInner_mul_normLaplacian_mul_eq hdeg f g]
  ring

/-- Counterexample showing that Lemma 4.2 fails without the `1 / 2` factor on the ordered-pair
sum: on a single positive `2`-edge `{0, 1}` with `f = ![1, 0]` and `g = ![1, 1]`,
`⟨f g, L(f g)⟩ - ⟨f g, f L g⟩ = 1` whereas the unhalved sum equals `2`. -/
theorem weightedInner_mul_normLaplacian_mul_unhalved_counterexample :
    ∃ (Γ : SignedHypergraph (Fin 2)) (f g : Fin 2 → ℝ),
      (∀ v : Fin 2, 0 < Γ.degree v) ∧
      Γ.weightedInner (fun v ↦ f v * g v) (Γ.normLaplacian *ᵥ fun v ↦ f v * g v) ≠
        Γ.weightedInner (fun v ↦ f v * g v) (fun v ↦ f v * (Γ.normLaplacian *ᵥ g) v) +
          ∑ x : Fin 2, ∑ y : Fin 2,
            (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
              g x * g y * (f x - f y) ^ 2 := by
  let Γ : SignedHypergraph (Fin 2) :=
    { edges := {Finset.univ}
      incidenceSign := fun v e ↦ if e = Finset.univ then (if v = 0 then 1 else -1) else 0
      incidenceSign_mem := by
        intro e he v _
        rw [Finset.mem_singleton] at he
        subst he; fin_cases v <;> simp
      incidenceSign_eq_zero_of_notMem := by
        intro e v h
        by_cases he : e = Finset.univ
        · exfalso; exact h ⟨Finset.mem_singleton.mpr he, he ▸ Finset.mem_univ v⟩
        · simp [he] }
  have hdeg : ∀ v : Fin 2, Γ.degree v = 1 := fun v ↦ by
    rw [degree_def]
    classical
    convert Finset.card_singleton (Finset.univ : Finset (Fin 2))
    ext e
    simp only [Γ, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ v⟩⟩
  have hdeg_pos : ∀ v : Fin 2, 0 < Γ.degree v := fun v ↦ by rw [hdeg v]; decide
  have he : (Finset.univ : Finset (Fin 2)) ∈ Γ.edges := Finset.mem_singleton_self _
  have hsgn : Γ.edgeSign Finset.univ = 1 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv] at he ⊢
    rw [Γ.edgeSign_pair h01 he]
    simp [Γ, ← huniv]
  let f : Fin 2 → ℝ := ![1, 0]
  let g : Fin 2 → ℝ := ![1, 1]
  refine ⟨Γ, f, g, hdeg_pos, ?_⟩
  have hhalf := Γ.weightedInner_mul_normLaplacian_mul_eq hdeg_pos f g
  have hsum : ∑ x : Fin 2, ∑ y : Fin 2,
      (if x = y then 0 else (Γ.degree x : ℝ) * (-Γ.normLaplacian x y)) *
        g x * g y * (f x - f y) ^ 2 = 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hA : Γ.adjMatrix 0 1 = 1 ∧ Γ.adjMatrix 1 0 = 1 := by
      have hfilt : ∀ a b : Fin 2, a ≠ b →
          Γ.edges.filter (fun e ↦ a ∈ e ∧ b ∈ e) = {Finset.univ} := fun a b _ ↦ by
        ext e; simp only [Γ, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, he ▸ Finset.mem_univ _, he ▸ Finset.mem_univ _⟩⟩
      constructor
      · rw [Γ.adjMatrix_apply_of_ne h01, hfilt 0 1 h01, Finset.sum_singleton, hsgn]
      · rw [Γ.adjMatrix_apply_of_ne h10, hfilt 1 0 h10, Finset.sum_singleton, hsgn]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [h01, h10, ↓reduceIte, zero_mul, add_zero, zero_add]
    rw [Γ.degree_mul_neg_normLaplacian_of_ne hdeg_pos h01,
      Γ.degree_mul_neg_normLaplacian_of_ne hdeg_pos h10, hA.1, hA.2]
    norm_num [f, g]
  intro heq
  linarith

end DuvalReiner

end SignedHypergraph

end Papers.arxiv_2207_02664
