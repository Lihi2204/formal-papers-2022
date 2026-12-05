module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicRamsey
public import Papers.arxiv_2208_01010.PrimitiveDecomp
public import Papers.arxiv_2208_01010.ExpSubsampling
public import Papers.arxiv_2208_01010.Domination
public import Papers.arxiv_2208_01010.SemiLinearUpper

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity-`(1, 1, 1)` Linear-Function Helpers and Extraction Lemmas

This module provides reusable complexity-`(1, 1, 1)` linear-function decomposition, homogeneity,
zero-avoiding subset extraction, and single-polynomial domination homogenization helpers for
Section 4 of Jin and Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*
(`arXiv:2208.01010`), under standard Lean axioms inside `namespace Papers.arxiv_2208_01010`.

## Main declarations

- `Papers.arxiv_2208_01010.mvPoly_deg1_eq`, `semiAlgEval_fin1_deg1`,
  `isHom_of_phi_const`, `isHom_of_signVec_const`, `isHom_of_image_strictMono`,
  `fiber_or_injective_extraction`, `isDeltaExp_smul`
- `Papers.arxiv_2208_01010.exists_zeroFree_subset_of_linear_injective`
- `Papers.arxiv_2208_01010.exists_shift_lt_iff_of_one_poly`
- `Papers.arxiv_2208_01010.exists_hom_of_one_poly_ne_signs`
-/

public section

namespace Papers.arxiv_2208_01010

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

/-! ### 1. Linear Degree-1 Representation, Homogeneity, and Fiber/Injective Extraction -/

section SharedHelpers

private lemma finsupp_eq_zero_or_single_one {σ : Type*} (e : σ →₀ ℕ)
    (he : e.sum (fun _ n ↦ n) ≤ 1) :
    e = 0 ∨ ∃ p : σ, e = Finsupp.single p 1 := by
  classical
  by_cases h0 : e = 0
  · exact Or.inl h0
  · obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hp_pos : 1 ≤ e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hsupp : e.support = {p} := by
      ext q
      refine ⟨fun hq ↦ mem_singleton.mpr ?_, fun hq ↦ (mem_singleton.mp hq) ▸ hp⟩
      by_contra hqp
      have hsub : ({p, q} : Finset σ) ⊆ e.support := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hp
        · exact (mem_singleton.mp hx') ▸ hq
      have hq_pos : 1 ≤ e q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq)
      have hsum : e p + e q ≤ e.sum (fun _ n ↦ n) := by
        have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ e x) hsub
        rwa [Finset.sum_pair (Ne.symm hqp)] at hle
      omega
    have hep1 : e p = 1 := by
      have heq : e.sum (fun _ n ↦ n) = e p := by
        rw [Finsupp.sum, hsupp, Finset.sum_singleton]
      omega
    refine Or.inr ⟨p, Finsupp.ext fun q ↦ ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [hep1]
    · have hqn : q ∉ e.support := by rw [hsupp, mem_singleton]; exact hqp
      rw [Finsupp.notMem_support_iff.mp hqn, Finsupp.single_eq_of_ne hqp]

/-- Any real multivariate polynomial of total degree `≤ 1` is an affine linear combination. -/
lemma mvPoly_deg1_eq {σ : Type*} [Fintype σ]
    (g : MvPolynomial σ ℝ) (hg : g.totalDegree ≤ 1) :
    g = MvPolynomial.C (g.coeff 0) +
      ∑ p : σ, MvPolynomial.C (g.coeff (Finsupp.single p 1)) * MvPolynomial.X p := by
  classical
  ext e
  by_cases hdeg : e.sum (fun _ n ↦ n) ≤ 1
  · rcases finsupp_eq_zero_or_single_one e hdeg with rfl | ⟨q, rfl⟩
    · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · simp [MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm, Finsupp.single_left_inj one_ne_zero]
  · have hgt : g.totalDegree < e.sum (fun _ n ↦ n) := by omega
    have hnot : e ∉ g.support := fun hm ↦ not_le_of_gt hgt (MvPolynomial.le_totalDegree hm)
    have he0 : (0 : σ →₀ ℕ) ≠ e := by rintro rfl; simp at hdeg
    have hne : ∀ p : σ, Finsupp.single p 1 ≠ e := by rintro p rfl; simp at hdeg
    simp [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C, he0,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]

/-- Explicit affine evaluation formula for `1`-dimensional (`d = 1`) degree-`≤ 1` polynomials. -/
lemma semiAlgEval_fin1_deg1 {r : ℕ} {V : Type*} (P : V → Fin 1 → ℝ)
    {g : MvPolynomial (Fin r × Fin 1) ℝ} (hg : g.totalDegree ≤ 1) (v : Fin r → V) :
    semiAlgEval P g v =
      g.coeff 0 + ∑ i : Fin r, g.coeff (Finsupp.single (i, 0) 1) * P (v i) 0 := by
  have hdecomp := mvPoly_deg1_eq g hg
  conv_lhs => rw [hdecomp, semiAlgEval_def]
  simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · intro c _ hc; exact absurd (Fin.eq_zero c) hc
  · intro h0; exact absurd (mem_univ 0) h0

/-- A vertex subset `C` on which `Φ ∘ semiAlgSignVec` is constant is homogeneous. -/
lemma isHom_of_phi_const {r N m d : ℕ} {P : Fin N → Fin d → ℝ}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    {C : Finset (Fin N)} (b₀ : Bool)
    (hb : ∀ (e : Finset (Fin N)) (he : #e = r),
      e ⊆ C → Φ (semiAlgSignVec P f (e.orderEmbOfFin he)) = b₀) :
    (semiAlgHypergraph P f Φ).IsClique C ∨ (semiAlgHypergraph P f Φ).IsStrongIndep C := by
  cases hΦ : b₀ with
  | true =>
    left
    rw [isClique_iff]
    intro e he heC
    rw [mem_semiAlgHypergraph_edges_of_card he, hb e he heC, hΦ]
  | false =>
    right
    rw [isStrongIndep_iff]
    intro e he_mem heC
    have he : #e = r := (semiAlgHypergraph P f Φ).edge_card e he_mem
    rw [mem_semiAlgHypergraph_edges_of_card he, hb e he heC, hΦ] at he_mem
    exact Bool.false_ne_true he_mem

/-- A vertex subset `C` with constant `semiAlgSignVec` is homogeneous. -/
lemma isHom_of_signVec_const {r N m d : ℕ} {P : Fin N → Fin d → ℝ}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    {C : Finset (Fin N)} (s₀ : Fin m → SignType)
    (hs : ∀ (e : Finset (Fin N)) (he : #e = r),
      e ⊆ C → semiAlgSignVec P f (e.orderEmbOfFin he) = s₀) :
    (semiAlgHypergraph P f Φ).IsClique C ∨ (semiAlgHypergraph P f Φ).IsStrongIndep C :=
  isHom_of_phi_const (Φ s₀) fun e he heC ↦ by rw [hs e he heC]

/-- Pushing forward a homogeneous subset along a strictly monotone embedding
`ι : Fin N' ↪o Fin N`. -/
lemma isHom_of_image_strictMono {r N N' m d : ℕ} {H : UniformHypergraph r (Fin N)}
    {ι : Fin N' ↪o Fin N} {P : Fin N → Fin d → ℝ}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Φ : (Fin m → SignType) → Bool}
    (hH : H = semiAlgHypergraph P f Φ) {C' : Finset (Fin N')}
    (hC' : (semiAlgHypergraph (P ∘ ι) f Φ).IsClique C' ∨
      (semiAlgHypergraph (P ∘ ι) f Φ).IsStrongIndep C') :
    H.IsClique (C'.image ⇑ι) ∨ H.IsStrongIndep (C'.image ⇑ι) := by
  rw [hH]
  let emb : Fin N' ↪ Fin N := ⟨ι, ι.injective⟩
  have himg_eq : ∀ S : Finset (Fin N'), S.image ⇑ι = S.map emb := fun S ↦ by
    ext x; simp [emb]
  rcases hC' with hcl | hind
  · left
    rw [isClique_iff]
    intro e he heC
    obtain ⟨S, hSC', rfl⟩ := Finset.subset_image_iff.mp heC
    have hS : #S = r := by rwa [card_image_of_injective S ι.injective] at he
    have hSm : S ∈ (semiAlgHypergraph (P ∘ ι) f Φ).edges := isClique_iff.mp hcl hS hSC'
    rw [himg_eq S]
    exact (mem_semiAlgHypergraph_edges_of_strictMono ι.strictMono P f Φ S).mp hSm
  · right
    rw [isStrongIndep_iff]
    intro e he_mem heC
    obtain ⟨S, hSC', rfl⟩ := Finset.subset_image_iff.mp heC
    rw [himg_eq S] at he_mem
    have hSm := (mem_semiAlgHypergraph_edges_of_strictMono ι.strictMono P f Φ S).mpr he_mem
    exact isStrongIndep_iff.mp hind S hSm hSC'

/-- Every real sequence `x : Fin N → ℝ` either has a constant fiber of cardinality at least
`n ≥ 2` or admits an injective order-preserving extraction `e₁ : Fin N₁ ↪o Fin N` with
`N ≤ (n - 1) * N₁`. -/
lemma fiber_or_injective_extraction {N : ℕ} (n : ℕ) (_hn : 2 ≤ n) (x : Fin N → ℝ) :
    (∃ C : Finset (Fin N), n ≤ #C ∧ ∃ y : ℝ, ∀ u ∈ C, x u = y) ∨
      ∃ (N₁ : ℕ) (e₁ : Fin N₁ ↪o Fin N),
        N ≤ (n - 1) * N₁ ∧ Function.Injective (fun u ↦ x (e₁ u)) := by
  classical
  let Y : Finset ℝ := univ.image x
  let F : ℝ → Finset (Fin N) := fun y ↦ univ.filter fun u : Fin N ↦ x u = y
  by_cases hex : ∃ y ∈ Y, n ≤ #(F y)
  · obtain ⟨y, _, hy⟩ := hex
    exact Or.inl ⟨F y, hy, y, fun u hu ↦ (mem_filter.mp hu).2⟩
  · push Not at hex
    have hF_le : ∀ y ∈ Y, #(F y) ≤ n - 1 := fun y hy ↦ Nat.le_sub_one_of_lt (hex y hy)
    let rep : ↥Y → Fin N := fun y ↦ (mem_image.mp y.2).choose
    have hrep : ∀ y : ↥Y, x (rep y) = y.1 := fun y ↦ (mem_image.mp y.2).choose_spec.2
    have hrep_inj : Function.Injective rep := by
      intro y₁ y₂ h
      exact Subtype.ext (by rw [← hrep y₁, ← hrep y₂, h])
    let S₁ : Finset (Fin N) := univ.image rep
    have hS₁_card : #S₁ = #Y := by
      rw [card_image_of_injective _ hrep_inj, card_univ, Fintype.card_coe]
    have hN_le : N ≤ (n - 1) * #S₁ := by
      have hcov : (univ : Finset (Fin N)) ⊆ Y.biUnion F := by
        intro u _
        exact mem_biUnion.mpr ⟨x u, mem_image_of_mem x (mem_univ u),
          mem_filter.mpr ⟨mem_univ u, rfl⟩⟩
      calc N = #(univ : Finset (Fin N)) := (card_fin N).symm
        _ ≤ #(Y.biUnion F) := card_le_card hcov
        _ ≤ ∑ y ∈ Y, #(F y) := card_biUnion_le
        _ ≤ ∑ _y ∈ Y, (n - 1) := sum_le_sum hF_le
        _ = #Y * (n - 1) := by rw [sum_const, smul_eq_mul]
        _ = (n - 1) * #S₁ := by rw [hS₁_card, mul_comm]
    let e₁ : Fin #S₁ ↪o Fin N := S₁.orderEmbOfFin rfl
    refine Or.inr ⟨#S₁, e₁, hN_le, fun u₁ u₂ hu ↦ e₁.injective ?_⟩
    have hm₁ := orderEmbOfFin_mem S₁ rfl u₁
    have hm₂ := orderEmbOfFin_mem S₁ rfl u₂
    rcases mem_image.mp hm₁ with ⟨y₁, _, hy₁⟩
    rcases mem_image.mp hm₂ with ⟨y₂, _, hy₂⟩
    have hxy : x (e₁ u₁) = x (e₁ u₂) := hu
    have hy_eq : y₁ = y₂ := Subtype.ext (by
      calc (y₁ : ℝ) = x (rep y₁) := (hrep y₁).symm
        _ = x (e₁ u₁) := by rw [hy₁]
        _ = x (e₁ u₂) := hxy
        _ = x (rep y₂) := by rw [hy₂]
        _ = (y₂ : ℝ) := hrep y₂)
    rw [← hy₁, ← hy₂, hy_eq]

private lemma isDeltaExpWith_smul_pos {N : ℕ} {Δ c : ℝ} (hc : 0 < c) {τ : ExpType}
    {y : Fin N → ℝ} (hy : IsDeltaExpWith Δ τ y) :
    IsDeltaExpWith Δ τ (fun j ↦ c * y j) := by
  cases τ with
  | posInc =>
    rw [isDeltaExpWith_posInc_iff] at hy ⊢
    intro i hi
    have h := hy i hi
    exact ⟨by nlinarith, by nlinarith⟩
  | posDec =>
    rw [isDeltaExpWith_posDec_iff] at hy ⊢
    intro i hi
    have h := hy i hi
    exact ⟨by nlinarith, by nlinarith⟩
  | negInc =>
    rw [isDeltaExpWith_negInc_iff] at hy ⊢
    intro i hi
    have h := hy i hi
    exact ⟨by nlinarith, by nlinarith⟩
  | negDec =>
    rw [isDeltaExpWith_negDec_iff] at hy ⊢
    intro i hi
    have h := hy i hi
    exact ⟨by nlinarith, by nlinarith⟩

/-- Scaling a `Δ`-exponential sequence by a nonzero real number preserves `Δ`-exponentiality. -/
lemma isDeltaExp_smul {N : ℕ} {Δ c : ℝ} (hc : c ≠ 0) {y : Fin N → ℝ}
    (hy : IsDeltaExp Δ y) :
    IsDeltaExp Δ (fun j ↦ c * y j) := by
  rcases isDeltaExp_iff.mp hy with ⟨τ, hτ⟩
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.mpr hc_neg
    have hneg := isDeltaExpWith_smul_pos hpos hτ.neg
    refine isDeltaExp_iff.mpr ⟨τ.neg, ?_⟩
    have hfun : (fun j ↦ -c * -y j) = (fun j ↦ c * y j) := by ext j; ring
    rwa [hfun] at hneg
  · exact isDeltaExp_iff.mpr ⟨τ, isDeltaExpWith_smul_pos hc_pos hτ⟩

end SharedHelpers

/-! ### 2. Symmetric Zero-Avoidance and Asymmetric Domination Extraction -/

section ExtractionHelpers

/-- Greedy extraction of an `n`-element vertex subset on which a non-degenerate linear form
`b + ∑ j, a j * x (u j)` never vanishes over strictly monotone tuples, whenever `n + r' * n^r' ≤ N₁`
and `x` is injective. -/
lemma exists_zeroFree_subset_of_linear_injective {N₁ r' : ℕ} (hr' : 1 ≤ r')
    {x : Fin N₁ → ℝ} (hx : Function.Injective x) {a : Fin r' → ℝ} (ha : ∀ j, a j ≠ 0)
    (b : ℝ) {n : ℕ} (hn : 1 ≤ n) (hN₁ : n + r' * n ^ r' ≤ N₁) :
    ∃ C : Finset (Fin N₁), #C = n ∧
      ∀ u : Fin r' → Fin N₁, StrictMono u → (∀ j, u j ∈ C) →
        b + ∑ j : Fin r', a j * x (u j) ≠ 0 := by
  classical
  have hbuild : ∀ k : ℕ, k ≤ n →
      ∃ C : Finset (Fin N₁), #C = k ∧
        ∀ u : Fin r' → Fin N₁, StrictMono u → (∀ j, u j ∈ C) →
          b + ∑ j : Fin r', a j * x (u j) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, card_empty, fun u _ hu ↦ absurd (hu ⟨0, hr'⟩) (notMem_empty _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨C, hC_card, hC_free⟩ := ih (by omega)
      let badVal : (j₀ : Fin r') → ({j : Fin r' // j ≠ j₀} → ↥C) → ℝ :=
        fun j₀ g ↦ -(b + ∑ j : {j : Fin r' // j ≠ j₀}, a j.1 * x (g j).1) / a j₀
      let BadVals : Finset ℝ :=
        (univ : Finset (Fin r')).biUnion fun j₀ ↦
          (univ : Finset ({j : Fin r' // j ≠ j₀} → ↥C)).image (badVal j₀)
      have hBadVals_le : #BadVals ≤ r' * n ^ r' := by
        calc #BadVals
            ≤ ∑ j₀ : Fin r', #((univ : Finset ({j : Fin r' // j ≠ j₀} → ↥C)).image
                (badVal j₀)) := card_biUnion_le
          _ ≤ ∑ j₀ : Fin r', #(univ : Finset ({j : Fin r' // j ≠ j₀} → ↥C)) :=
              sum_le_sum fun _ _ ↦ card_image_le
          _ ≤ ∑ _j₀ : Fin r', n ^ r' := by
              refine sum_le_sum fun j₀ _ ↦ ?_
              have hcard_ne : Fintype.card {j : Fin r' // j ≠ j₀} = r' - 1 := by
                rw [Fintype.card_subtype_compl (fun j : Fin r' ↦ j = j₀)]
                simp
              rw [card_univ, Fintype.card_fun, Fintype.card_coe, hC_card, hcard_ne]
              calc k ^ (r' - 1) ≤ n ^ (r' - 1) := Nat.pow_le_pow_left (by omega) _
                _ ≤ n ^ r' := Nat.pow_le_pow_right hn (Nat.sub_le r' 1)
          _ = r' * n ^ r' := by rw [sum_const, card_fin, smul_eq_mul]
      let BadVerts : Finset (Fin N₁) := univ.filter fun w ↦ x w ∈ BadVals
      have hBadVerts_le : #BadVerts ≤ #BadVals := by
        calc #BadVerts = #(BadVerts.image x) := (card_image_of_injective _ hx).symm
          _ ≤ #BadVals := card_le_card fun y hy ↦ by
              rcases mem_image.mp hy with ⟨w, hw, rfl⟩
              exact (mem_filter.mp hw).2
      have hunion_lt : #(C ∪ BadVerts) < #(univ : Finset (Fin N₁)) := by
        rw [card_univ, Fintype.card_fin]
        calc #(C ∪ BadVerts) ≤ #C + #BadVerts := card_union_le C BadVerts
          _ ≤ k + r' * n ^ r' := by omega
          _ < n + r' * n ^ r' := by omega
          _ ≤ N₁ := hN₁
      obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
      have hwC : w ∉ C := fun h ↦ hw (mem_union_left BadVerts h)
      have hwBad : x w ∉ BadVals := fun h ↦ hw (mem_union_right C (mem_filter.mpr ⟨mem_univ w, h⟩))
      refine ⟨insert w C, by rw [card_insert_of_notMem hwC, hC_card], fun u hu hmem hsum ↦ ?_⟩
      by_cases hall : ∀ j : Fin r', u j ∈ C
      · exact hC_free u hu hall hsum
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hu_j₀ : u j₀ = w := (mem_insert.mp (hmem j₀)).resolve_right hj₀
        have hu_rest : ∀ j : Fin r', j ≠ j₀ → u j ∈ C := by
          intro j hne
          have hune : u j ≠ w := hu_j₀ ▸ hu.injective.ne hne
          exact (mem_insert.mp (hmem j)).resolve_left hune
        let g : {j : Fin r' // j ≠ j₀} → ↥C := fun j ↦ ⟨u j.1, hu_rest j.1 j.2⟩
        have hsplit : ∑ j : Fin r', a j * x (u j) =
            a j₀ * x w + ∑ j : {j : Fin r' // j ≠ j₀}, a j.1 * x (g j).1 := by
          rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ a j * x (u j)) j₀, hu_j₀]
        have hval : x w = badVal j₀ g := by
          have ha0 : a j₀ ≠ 0 := ha j₀
          dsimp only [badVal]
          rw [hsplit] at hsum
          field_simp [ha0]
          linarith
        have hmem_bad : x w ∈ BadVals := by
          rw [hval]
          exact mem_biUnion.mpr ⟨j₀, mem_univ j₀, mem_image_of_mem (badVal j₀) (mem_univ g)⟩
        exact hwBad hmem_bad
  exact hbuild n le_rfl

private lemma exists_dominationMonoClique_one_uniform (r : ℕ) (hr : 1 ≤ r) :
    ∃ (c₂ : ℝ) (N₂₀ : ℕ), 0 < c₂ ∧ 2 ≤ N₂₀ ∧
      ∀ (t : ℕ), 1 ≤ t → t ≤ r → ∀ (N : ℕ), N₂₀ ≤ N →
        ∀ (P : Fin 1 → Matrix (Fin t) (Fin N) ℤ) (h : Fin 1 → ℤ),
          (∀ i, (P i).IsRowMonotone) →
          ∃ (C : Finset (Fin N)) (col : Fin 1 → Fin (t + 1)),
            (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
            c₂ * (N : ℝ) ^ ((1 : ℝ) / (t : ℝ)) ≤ (C.card : ℝ) := by
  have hsingle : ∀ idx : Fin r, ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∀ (P : Fin 1 → Matrix (Fin (idx.1 + 1)) (Fin N) ℤ) (h : Fin 1 → ℤ),
          (∀ i, (P i).IsRowMonotone) →
          ∃ (C : Finset (Fin N)) (col : Fin 1 → Fin (idx.1 + 1 + 1)),
            (∀ i, IsDominationMonoClique (P i) (h i) C (col i)) ∧
            c * (N : ℝ) ^ (1 / ((idx.1 + 1 : ℕ) : ℝ)) ≤ (C.card : ℝ) := by
    intro idx
    obtain ⟨c, N₀, hc, hdom⟩ := exists_dominationMonoClique (r := idx.1 + 1) (k := 1)
      (by omega) le_rfl
    refine ⟨c, N₀, hc, fun N hN P h hmono ↦ ?_⟩
    obtain ⟨C, col, hC, hcard⟩ := hdom N hN P h hmono
    have heq : (idx.1 + 1) * 1 - 1 + 1 = idx.1 + 1 := by omega
    rw [heq] at hcard
    exact ⟨C, col, hC, hcard⟩
  choose c_fn N₀_fn hc_fn hdom_fn using hsingle
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  let c₂ : ℝ := (univ : Finset (Fin r)).inf' hne c_fn
  let N₂₀ : ℕ := max 2 ((univ : Finset (Fin r)).sup N₀_fn)
  have hc₂ : 0 < c₂ := by
    obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_inf' hne c_fn
    dsimp only [c₂]
    rw [hidx]
    exact hc_fn idx
  refine ⟨c₂, N₂₀, hc₂, le_max_left _ _, fun t ht1 htr N hN P h hmono ↦ ?_⟩
  obtain ⟨k, rfl, hk⟩ : ∃ k : ℕ, t = k + 1 ∧ k < r := ⟨t - 1, by omega, by omega⟩
  let idx : Fin r := ⟨k, hk⟩
  have hN₀ : N₀_fn idx ≤ N :=
    (Finset.le_sup (f := N₀_fn) (mem_univ idx)).trans ((le_max_right _ _).trans hN)
  obtain ⟨C, col, hC, hcard⟩ := hdom_fn idx N hN₀ P h hmono
  have hc₂_le : c₂ ≤ c_fn idx := Finset.inf'_le c_fn (mem_univ idx)
  refine ⟨C, col, hC, le_trans ?_ hcard⟩
  simpa only [one_div] using mul_le_mul_of_nonneg_right hc₂_le (by positivity)

/-- For a `1`-dimensional degree-`≤ 1` polynomial `f 0` and truth table `Φ'` satisfying
`Φ' 1 = false` and `Φ' (-1) = true`, there exists a shifted constant term `b'` reducing
`Φ' (semiAlgSignVec P f v) = true` to the strict inequality `b' + ∑ i, coeff_i * P (v i) 0 < 0`. -/
lemma exists_shift_lt_iff_of_one_poly {r N : ℕ} (P : Fin N → Fin 1 → ℝ)
    {f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ} (hf : (f 0).totalDegree ≤ 1)
    {Φ' : (Fin 1 → SignType) → Bool} (hΦ1 : Φ' (fun _ ↦ 1) = false)
    (hΦm1 : Φ' (fun _ ↦ -1) = true) :
    ∃ b' : ℝ, ∀ v : Fin r → Fin N,
      Φ' (semiAlgSignVec P f v) = true ↔
        b' + ∑ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) * P (v i) 0 < 0 := by
  classical
  let b : ℝ := (f 0).coeff 0
  let a : Fin r → ℝ := fun i ↦ (f 0).coeff (Finsupp.single (i, 0) 1)
  let posVals : Finset ℝ :=
    ((univ : Finset (Fin r → Fin N)).image fun v ↦ b + ∑ i : Fin r, a i * P (v i) 0).filter
      (0 < ·)
  let ε : ℝ := if hne : posVals.Nonempty then posVals.min' hne / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hne
    · exact half_pos (mem_filter.mp (posVals.min'_mem hne)).2
    · norm_num
  have hε_lt : ∀ v : Fin r → Fin N,
      0 < b + ∑ i : Fin r, a i * P (v i) 0 → ε < b + ∑ i : Fin r, a i * P (v i) 0 := by
    intro v hv
    have hmem : b + ∑ i : Fin r, a i * P (v i) 0 ∈ posVals :=
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v), hv⟩
    have hne : posVals.Nonempty := ⟨_, hmem⟩
    dsimp only [ε]
    simp only [hne, ↓reduceDIte]
    have hmin_pos : 0 < posVals.min' hne := (mem_filter.mp (posVals.min'_mem hne)).2
    linarith [posVals.min'_le _ hmem]
  let b' : ℝ := if Φ' (fun _ ↦ 0) = true then b - ε else b
  refine ⟨b', fun v ↦ ?_⟩
  have heq_vec : semiAlgSignVec P f v = fun _ ↦ SignType.sign (semiAlgEval P (f 0) v) := by
    ext j
    rw [semiAlgSignVec_apply, Fin.eq_zero j]
  rw [heq_vec, semiAlgEval_fin1_deg1 P hf v]
  set t : ℝ := b + ∑ i : Fin r, a i * P (v i) 0
  cases h0 : Φ' (fun _ ↦ 0) with
  | false =>
    have hb' : b' = b := by simp [b', h0]
    rw [hb']
    change Φ' (fun _ ↦ SignType.sign t) = true ↔ t < 0
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [_root_.sign_neg ht, hΦm1]; exact iff_of_true rfl ht
    · rw [ht, _root_.sign_zero, h0]; exact iff_of_false Bool.false_ne_true (by linarith)
    · rw [_root_.sign_pos ht, hΦ1]; exact iff_of_false Bool.false_ne_true (by linarith)
  | true =>
    have hb' : b' = b - ε := by simp [b', h0]
    rw [hb']
    have hshift : b - ε + ∑ i : Fin r, a i * P (v i) 0 = t - ε := by dsimp [t, b, a]; ring
    change Φ' (fun _ ↦ SignType.sign t) = true ↔ b - ε + ∑ i : Fin r, a i * P (v i) 0 < 0
    rw [hshift]
    rcases lt_trichotomy t 0 with ht | ht | ht
    · rw [_root_.sign_neg ht, hΦm1]; exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
    · rw [ht, _root_.sign_zero, h0]; exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
    · rw [_root_.sign_pos ht, hΦ1]
      have hlt := hε_lt v ht
      exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ by linarith⟩

private lemma exists_hom_of_one_poly_lt_form {r r' N₁ N₂ : ℕ} (hr'1 : 1 ≤ r') (hr'r : r' ≤ r)
    {Δ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hΔ2r' : (2 * r' : ℝ) < Δ) (hN₂_two : 2 ≤ N₂)
    (hN₂_ge : c₁ * Real.log (N₁ : ℝ) ≤ (N₂ : ℝ)) (hclog_ge1 : 1 ≤ c₁ * Real.log (N₁ : ℝ))
    (hlog_nonneg : 0 ≤ Real.log (N₁ : ℝ))
    (π : Fin r' ↪o Fin r) (ι : Fin N₂ ↪o Fin N₁) (s_vec : Fin 1 → ℝ)
    (P : Fin N₁ → Fin 1 → ℝ) (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ)
    (Φ' : (Fin 1 → SignType) → Bool)
    (b' : ℝ) (a : Fin r → ℝ) (ha_supp : ∀ ℓ : Fin r', a (π ℓ) ≠ 0)
    (ha_zero : ∀ i : Fin r, (∀ ℓ : Fin r', π ℓ ≠ i) → a i = 0)
    (hΦ'_iff : ∀ v : Fin r → Fin N₁,
      Φ' (semiAlgSignVec P f v) = true ↔ b' + ∑ i : Fin r, a i * P (v i) 0 < 0)
    (hy_exp : IsDeltaExp Δ (fun j ↦ P (ι j) 0 + s_vec 0))
    (hdom_step : ∀ (P'' : Matrix (Fin r') (Fin N₂) ℝ) (s'' : Fin r' → ℝ),
      (∀ ℓ, IsDeltaExp Δ (fun j ↦ P'' ℓ j + s'' ℓ)) →
      ∃ (C' : Finset (Fin N₂)) (col : Fin (r' + 1)),
        IsDominationMonoClique (dominationLogMatrix Δ P'' s'')
          (dominationShiftThreshold hr'1 (by omega) Δ P'' s'') C' col ∧
        c₂ * (N₂ : ℝ) ^ ((1 : ℝ) / (r' : ℝ)) ≤ (C'.card : ℝ)) :
    ∃ C : Finset (Fin N₁),
      (c₂ * c₁ ^ ((1 : ℝ) / (r : ℝ))) * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤
        (C.card : ℝ) ∧
      ((semiAlgHypergraph P f Φ').IsClique C ∨ (semiAlgHypergraph P f Φ').IsStrongIndep C) := by
  let P'' : Matrix (Fin r') (Fin N₂) ℝ :=
    Matrix.of fun ℓ j ↦ a (π ℓ) * P (ι j) 0 + b' / (r' : ℝ)
  let s'' : Fin r' → ℝ := fun ℓ ↦ a (π ℓ) * s_vec 0 - b' / (r' : ℝ)
  have hQ'' : ∀ ℓ : Fin r', IsDeltaExp Δ (fun j ↦ P'' ℓ j + s'' ℓ) := by
    intro ℓ
    have hfun : (fun j ↦ P'' ℓ j + s'' ℓ) = fun j ↦ a (π ℓ) * (P (ι j) 0 + s_vec 0) := by
      ext j; dsimp only [P'', s'', Matrix.of_apply]; ring
    rw [hfun]
    exact isDeltaExp_smul (ha_supp ℓ) hy_exp
  obtain ⟨C', _, hC'_dom, hC'_card⟩ := hdom_step P'' s'' hQ''
  have hC'_hom :=
    isClique_or_isStrongIndep_of_isDominationMonoClique hr'1 hN₂_two hΔ2r' hQ'' hC'_dom
  have h_sum_eq : ∀ (w : Fin r → Fin N₂),
      b' + ∑ i : Fin r, a i * P (ι (w i)) 0 = ∑ ℓ : Fin r', P'' ℓ (w (π ℓ)) := by
    intro w
    have hsupp_sum : ∑ i : Fin r, a i * P (ι (w i)) 0 =
        ∑ i ∈ univ.image π, a i * P (ι (w i)) 0 := by
      rw [← Finset.sum_subset (subset_univ (univ.image π))]
      intro i _ hi
      have hzero : a i = 0 := ha_zero i fun ℓ hℓ ↦ hi (mem_image.mpr ⟨ℓ, mem_univ ℓ, hℓ⟩)
      simp [hzero]
    have hpi_sum : ∑ i ∈ univ.image π, a i * P (ι (w i)) 0 =
        ∑ ℓ : Fin r', a (π ℓ) * P (ι (w (π ℓ))) 0 :=
      Finset.sum_image (fun x _ y _ hxy ↦ π.injective hxy)
    rw [hsupp_sum, hpi_sum]
    have hr'0 : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc b' + ∑ ℓ : Fin r', a (π ℓ) * P (ι (w (π ℓ))) 0
        = ∑ ℓ : Fin r', (a (π ℓ) * P (ι (w (π ℓ))) 0) + ∑ _ℓ : Fin r', (b' / (r' : ℝ)) := by
          rw [Finset.sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr'0, add_comm]
      _ = ∑ ℓ : Fin r', P'' ℓ (w (π ℓ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ rfl
  have htransfer : ∀ (e : Finset (Fin N₁)) (he : #e = r), e ⊆ C'.image ⇑ι →
      ∃ S' : Finset (Fin N₂), #S' = r' ∧ S' ⊆ C' ∧
        (e ∈ (semiAlgHypergraph P f Φ').edges ↔
          S' ∈ (primitiveSemiLinearHypergraph P'').edges) := by
    intro e he heC
    obtain ⟨S, hSC', rfl⟩ := Finset.subset_image_iff.mp heC
    have hS : #S = r := by rwa [card_image_of_injective S ι.injective] at he
    let w : Fin r ↪o Fin N₂ := S.orderEmbOfFin hS
    let u : Fin r' → Fin N₂ := w ∘ π
    have hu_mono : StrictMono u := w.strictMono.comp π.strictMono
    let S' : Finset (Fin N₂) := univ.image u
    have hS' : #S' = r' := by rw [card_image_of_injective _ hu_mono.injective, card_fin]
    have hS'_sub : S' ⊆ C' := by
      intro z hz
      rcases mem_image.mp hz with ⟨ℓ, _, rfl⟩
      exact hSC' (orderEmbOfFin_mem S hS (π ℓ))
    refine ⟨S', hS', hS'_sub, ?_⟩
    have hord_e : ⇑((S.image ⇑ι).orderEmbOfFin he) = ⇑ι ∘ ⇑w :=
      (orderEmbOfFin_unique he (fun i ↦ mem_image_of_mem _ (orderEmbOfFin_mem S hS i))
        (ι.strictMono.comp w.strictMono)).symm
    have hord_S' : ⇑(S'.orderEmbOfFin hS') = u :=
      (orderEmbOfFin_unique hS' (fun ℓ ↦ mem_image_of_mem u (mem_univ ℓ)) hu_mono).symm
    rw [mem_semiAlgHypergraph_edges_of_card he, hΦ'_iff, hord_e,
      mem_primitiveSemiLinearHypergraph_edges_of_card hS', hord_S']
    exact iff_of_eq (congrArg (· < 0) (h_sum_eq w))
  have hC_hom : (semiAlgHypergraph P f Φ').IsClique (C'.image ⇑ι) ∨
      (semiAlgHypergraph P f Φ').IsStrongIndep (C'.image ⇑ι) := by
    rcases hC'_hom with hcl | hind
    · left
      rw [isClique_iff]
      intro e he heC
      obtain ⟨S', hS', hS'_sub, hiff⟩ := htransfer e he heC
      exact hiff.mpr (isClique_iff.mp hcl hS' hS'_sub)
    · right
      rw [isStrongIndep_iff]
      intro e he_mem heC
      have he : #e = r := (semiAlgHypergraph P f Φ').edge_card e he_mem
      obtain ⟨S', _, hS'_sub, hiff⟩ := htransfer e he heC
      exact isStrongIndep_iff.mp hind S' (hiff.mp he_mem) hS'_sub
  refine ⟨C'.image ⇑ι, ?_, hC_hom⟩
  rw [card_image_of_injective _ ι.injective]
  have hexp_le : (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / (r' : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hr'1) (by exact_mod_cast hr'r)
  have hmul_nn : 0 ≤ c₁ * Real.log (N₁ : ℝ) := mul_nonneg hc₁.le hlog_nonneg
  have hexp_nn : 0 ≤ (1 : ℝ) / (r' : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg r')
  calc (c₂ * c₁ ^ ((1 : ℝ) / (r : ℝ))) * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
      = c₂ * (c₁ ^ ((1 : ℝ) / (r : ℝ)) * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ))) := by ring
    _ = c₂ * (c₁ * Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) := by
        rw [Real.mul_rpow hc₁.le hlog_nonneg]
    _ ≤ c₂ * (c₁ * Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r' : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hclog_ge1 hexp_le) hc₂.le
    _ ≤ c₂ * (N₂ : ℝ) ^ ((1 : ℝ) / (r' : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmul_nn hN₂_ge hexp_nn) hc₂.le
    _ ≤ (C'.card : ℝ) := hC'_card

/-- Homogenization of `1`-dimensional degree-`≤ 1` single-polynomial hypergraphs with injective
points and `Φ 1 ≠ Φ (-1)`, yielding homogeneous sets of size `c * (log N₁) ^ (1 / r)`. -/
lemma exists_hom_of_one_poly_ne_signs {r : ℕ} (hr : 1 ≤ r) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧
      ∀ {N₁ : ℕ}, N₀ ≤ N₁ → ∀ (P : Fin N₁ → Fin 1 → ℝ)
        (f : Fin 1 → MvPolynomial (Fin r × Fin 1) ℝ), (f 0).totalDegree ≤ 1 →
        ∀ (Φ : (Fin 1 → SignType) → Bool),
        Function.Injective (fun u ↦ P u 0) →
        Φ (fun _ ↦ 1) ≠ Φ (fun _ ↦ -1) →
        (∃ i : Fin r, (f 0).coeff (Finsupp.single (i, 0) 1) ≠ 0) →
        ∃ C : Finset (Fin N₁),
          c * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ (C.card : ℝ) ∧
          ((semiAlgHypergraph P f Φ).IsClique C ∨
            (semiAlgHypergraph P f Φ).IsStrongIndep C) := by
  let Δ : ℝ := 2 * (r : ℝ) + 1
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hΔ2 : 2 < Δ := by dsimp only [Δ]; linarith
  obtain ⟨c₁, hc₁, N₁₀, hexp⟩ := exists_deltaExp_submatrix_large 1 le_rfl hΔ2
  obtain ⟨c₂, N₂₀, hc₂, hN₂₀2, hdom⟩ := exists_dominationMonoClique_one_uniform r hr
  let B₀ : ℝ := max ((N₂₀ : ℝ) / c₁) (1 / c₁)
  let N₀ : ℕ := max (max N₁₀ 2) (⌈Real.exp B₀⌉₊ + 2)
  let c : ℝ := c₂ * c₁ ^ ((1 : ℝ) / (r : ℝ))
  refine ⟨c, N₀, mul_pos hc₂ (Real.rpow_pos_of_pos hc₁ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro N₁ hN₁ P f hf Φ hx_inj hΦ_ne hsupp_ne
  suffices hmain : ∀ (Φ' : (Fin 1 → SignType) → Bool),
      Φ' (fun _ ↦ 1) = false → Φ' (fun _ ↦ -1) = true →
      ∃ C : Finset (Fin N₁),
        c * (Real.log (N₁ : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) ≤ (C.card : ℝ) ∧
        ((semiAlgHypergraph P f Φ').IsClique C ∨
          (semiAlgHypergraph P f Φ').IsStrongIndep C) by
    cases hΦ1 : Φ (fun _ ↦ 1) with
    | false =>
      have hΦm1 : Φ (fun _ ↦ -1) = true := by
        cases h : Φ (fun _ ↦ -1)
        · exact absurd (hΦ1.trans h.symm) hΦ_ne
        · rfl
      exact hmain Φ hΦ1 hΦm1
    | true =>
      have hΦm1 : Φ (fun _ ↦ -1) = false := by
        cases h : Φ (fun _ ↦ -1)
        · rfl
        · exact absurd (hΦ1.trans h.symm) hΦ_ne
      obtain ⟨C, hcard, hhom⟩ :=
        hmain (fun s ↦ !Φ s) (by simp [hΦ1]) (by simp [hΦm1])
      rw [← compl_semiAlgHypergraph] at hhom
      refine ⟨C, hcard, ?_⟩
      rcases hhom with hcl | hind
      · exact Or.inr (isClique_compl_iff_isStrongIndep.mp hcl)
      · exact Or.inl (isStrongIndep_compl_iff_isClique.mp hind)
  intro Φ' hΦ1 hΦm1
  obtain ⟨b', hΦ'_iff⟩ := exists_shift_lt_iff_of_one_poly P hf hΦ1 hΦm1
  let a : Fin r → ℝ := fun i ↦ (f 0).coeff (Finsupp.single (i, 0) 1)
  let supp : Finset (Fin r) := univ.filter fun i ↦ a i ≠ 0
  obtain ⟨r', hr'_eq⟩ : ∃ r' : ℕ, r' = #supp := ⟨#supp, rfl⟩
  have hr'1 : 1 ≤ r' := by
    obtain ⟨i₀, hi₀⟩ := hsupp_ne
    rw [hr'_eq]
    exact Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
  have hr'r : r' ≤ r := by
    rw [hr'_eq]
    exact (card_filter_le _ _).trans_eq (card_fin r)
  let π : Fin r' ↪o Fin r := supp.orderEmbOfFin hr'_eq.symm
  have hN₁₀ : N₁₀ ≤ N₁ := le_trans (le_max_left N₁₀ 2) ((le_max_left (max N₁₀ 2) _).trans hN₁)
  let M₁ : Matrix (Fin 1) (Fin N₁) ℝ := Matrix.of fun _ j ↦ P j 0
  have hM₁_inj : ∀ i : Fin 1, Function.Injective (M₁ i) := fun _ ↦ hx_inj
  obtain ⟨N₂, ι, s_vec, hN₂_ge, hN₂_two, hM₁_exp⟩ := hexp N₁ hN₁₀ M₁ hM₁_inj
  have hy_exp : IsDeltaExp Δ (fun j ↦ P (ι j) 0 + s_vec 0) := by
    simpa [M₁] using hM₁_exp 0
  have hB₀_le : B₀ ≤ Real.log (N₁ : ℝ) := by
    have hceil : ⌈Real.exp B₀⌉₊ + 2 ≤ N₁ := le_trans (le_max_right _ _) hN₁
    have hexp_le : Real.exp B₀ ≤ (N₁ : ℝ) := by
      have h1 : Real.exp B₀ ≤ (⌈Real.exp B₀⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp B₀⌉₊ : ℝ) ≤ (N₁ : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp B₀⌉₊ ≤ N₁)
      exact h1.trans h2
    calc B₀ = Real.log (Real.exp B₀) := (Real.log_exp B₀).symm
      _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hN₂_ge' : c₁ * Real.log (N₁ : ℝ) ≤ (N₂ : ℝ) := by
    simpa only [Nat.cast_one, div_one, Real.rpow_one] using hN₂_ge
  have hN₂_ge_N₂₀ : N₂₀ ≤ N₂ := by
    have hlog : (N₂₀ : ℝ) / c₁ ≤ Real.log (N₁ : ℝ) := (le_max_left _ _).trans hB₀_le
    have hmul : (N₂₀ : ℝ) ≤ c₁ * Real.log (N₁ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog hc₁.le
      have heq : c₁ * ((N₂₀ : ℝ) / c₁) = (N₂₀ : ℝ) := by field_simp [hc₁.ne']
      linarith
    exact_mod_cast hmul.trans hN₂_ge'
  have hclog_ge1 : 1 ≤ c₁ * Real.log (N₁ : ℝ) := by
    have hlog : 1 / c₁ ≤ Real.log (N₁ : ℝ) := (le_max_right _ _).trans hB₀_le
    have h := mul_le_mul_of_nonneg_left hlog hc₁.le
    have heq : c₁ * (1 / c₁) = 1 := by field_simp [hc₁.ne']
    linarith
  have hlog_nonneg : 0 ≤ Real.log (N₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁))
  have hΔ2r' : (2 * r' : ℝ) < Δ := by
    have hr'R : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr'r
    dsimp only [Δ]; linarith
  have ha_supp : ∀ ℓ : Fin r', a (π ℓ) ≠ 0 :=
    fun ℓ ↦ (mem_filter.mp (orderEmbOfFin_mem supp hr'_eq.symm ℓ)).2
  have ha_zero : ∀ i : Fin r, (∀ ℓ : Fin r', π ℓ ≠ i) → a i = 0 := by
    intro i hi
    by_contra hai
    have himem : i ∈ supp := mem_filter.mpr ⟨mem_univ i, hai⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin supp hr'_eq.symm] at himem
    rcases himem with ⟨ℓ, hℓ⟩
    exact hi ℓ hℓ
  exact exists_hom_of_one_poly_lt_form hr'1 hr'r hc₁ hc₂ hΔ2r' hN₂_two hN₂_ge' hclog_ge1
    hlog_nonneg π ι s_vec P f Φ' b' a ha_supp ha_zero hΦ'_iff hy_exp
    fun P'' s'' hQ'' ↦ by
      let L : Fin 1 → Matrix (Fin r') (Fin N₂) ℤ := fun _ ↦ dominationLogMatrix Δ P'' s''
      let h_thr : Fin 1 → ℤ := fun _ ↦ dominationShiftThreshold hr'1 (by omega) Δ P'' s''
      have hL_mono : ∀ i : Fin 1, (L i).IsRowMonotone :=
        fun _ ↦ isRowMonotone_dominationLogMatrix (by linarith) hQ''
      obtain ⟨C', col, hC'_dom, hC'_card⟩ := hdom r' hr'1 hr'r N₂ hN₂_ge_N₂₀ L h_thr hL_mono
      exact ⟨C', col 0, hC'_dom 0, hC'_card⟩

end ExtractionHelpers

end Papers.arxiv_2208_01010
