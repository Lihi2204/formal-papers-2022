module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11015.FieldsAndBytes
public import Papers.arxiv_2205_11015.RepairTransformations

import Mathlib.FieldTheory.Finite.Basic

/-!
# Affine Invariance and Orbits of Reed–Solomon Evaluation Points

This module formalizes Proposition 4 and its affine-orbit corollary from
Section 4.3 of `arXiv:2205.11015v1`, establishing affine invariance
of optimal bandwidth profiles for Reed–Solomon codes under $x \mapsto \beta x + \gamma$
($\beta \neq 0$) and the $q^\ell(q^\ell - 1)$ upper bound on the size of each affine equivalence
orbit. The concrete $\mathrm{RS}(5, 3)$ evaluation-point bandwidth separation over
$\mathbb{F}_{16}$ and lifting to $\mathbb{F}_{256}$ are formalized in
`Papers.arxiv_2205_11015.RSFiveThree`. All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `affineEvalPoints`, `affinePrecompPoly`, `eval_affinePrecompPoly`, `degree_affinePrecompPoly_lt`,
  `isPolyTraceRepairScheme_affine`, `polyRepairBandwidth_affine`, `polyRepairBandwidth_comp_equiv`,
  `optimalBandwidthProfile_affine_iff`, `optimalBandwidthProfile_perm_iff`,
  `optimalBandwidthProfile_affine_perm_iff`: affine invariance $x \mapsto \beta x + \gamma$
  ($\beta \neq 0$) of polynomial trace repair schemes, repair bandwidth, and optimal bandwidth
  profiles (up to coordinate permutation).
* `affineSetOrbit`, `ncard_affineSetOrbit_le`, `optimalBandwidthProfile_of_mem_affineSetOrbit`:
  affine equivalence orbit of an evaluation-point set $A \subseteq K$, its cardinality upper bound
  $|K|(|K| - 1)$, and optimal-bandwidth-profile invariance across every orbit member.

## Source correspondence

* `V2-ISIT-RS-PracticalConsiderations.tex` (`arXiv:2205.11015v1`,
  Section 4.3 ):
  * Proposition 4: `affineEvalPoints`, `affinePrecompPoly`,
    `eval_affinePrecompPoly`, `degree_affinePrecompPoly_lt`, `isPolyTraceRepairScheme_affine`,
    `polyRepairBandwidth_affine`, `optimalBandwidthProfile_affine_iff`,
    `optimalBandwidthProfile_affine_perm_iff`.
  * Affine equivalence class cardinality bound $q^\ell(q^\ell - 1)$ and orbit invariance corollary:
    `affineSetOrbit`, `ncard_affineSetOrbit_le`, `optimalBandwidthProfile_of_mem_affineSetOrbit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11015

open Polynomial

/-! ### 1. Affine Invariance of Optimal Bandwidth Profiles (Proposition 4) -/

section AffineInvariance

/-- Affine transformation `j ↦ β * α j + γ` of an evaluation-point family `α : ι → K`. -/
@[expose] def affineEvalPoints {K ι : Type*} [Ring K] (β γ : K) (α : ι → K) : ι → K :=
  fun j ↦ β * α j + γ

/-- Definitional equation for `affineEvalPoints`. -/
theorem affineEvalPoints_def {K ι : Type*} [Ring K] (β γ : K) (α : ι → K) :
    affineEvalPoints β γ α = fun j ↦ β * α j + γ := rfl

/-- Pointwise evaluation of `affineEvalPoints`. -/
@[simp, grind =]
theorem affineEvalPoints_apply {K ι : Type*} [Ring K] (β γ : K) (α : ι → K) (j : ι) :
    affineEvalPoints β γ α j = β * α j + γ := rfl

/-- Precomposition `p(β⁻¹ * (X - γ))` of a check polynomial `p ∈ K[X]` under the affine map
`x ↦ β * x + γ`. -/
@[expose] noncomputable def affinePrecompPoly {K : Type*} [Field K] (β γ : K) (p : K[X]) : K[X] :=
  p.comp (C β⁻¹ * (X - C γ))

/-- Definitional equation for `affinePrecompPoly`. -/
theorem affinePrecompPoly_def {K : Type*} [Field K] (β γ : K) (p : K[X]) :
    affinePrecompPoly β γ p = p.comp (C β⁻¹ * (X - C γ)) := rfl

/-- Evaluating `affinePrecompPoly β γ p` at `β * x + γ` recovers `p.eval x` when `β ≠ 0`. -/
@[simp, grind =]
theorem eval_affinePrecompPoly {K : Type*} [Field K] {β : K} (hβ : β ≠ 0) (γ : K)
    (p : K[X]) (x : K) :
    (affinePrecompPoly β γ p).eval (β * x + γ) = p.eval x := by
  rw [affinePrecompPoly_def, eval_comp, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]

private lemma affineEvalPoints_inv {K ι : Type*} [Field K] {β : K} (hβ : β ≠ 0) (γ : K)
    (α : ι → K) :
    affineEvalPoints β⁻¹ (-β⁻¹ * γ) (affineEvalPoints β γ α) = α := by
  ext j
  simp only [affineEvalPoints_apply]
  calc β⁻¹ * (β * α j + γ) + -β⁻¹ * γ
      = (β⁻¹ * β) * α j := by ring
    _ = 1 * α j := by rw [inv_mul_cancel₀ hβ]
    _ = α j := one_mul _

private lemma affinePrecompPoly_inv {K : Type*} [Field K] {β : K} (hβ : β ≠ 0) (γ : K)
    (p : K[X]) :
    affinePrecompPoly β⁻¹ (-β⁻¹ * γ) (affinePrecompPoly β γ p) = p := by
  rw [affinePrecompPoly_def, affinePrecompPoly_def, comp_assoc]
  have hlin : (C β⁻¹ * (X - C γ)).comp (C (β⁻¹)⁻¹ * (X - C (-β⁻¹ * γ))) = X := by
    rw [mul_comp, C_comp, sub_comp, X_comp, C_comp, inv_inv, C_mul, C_neg]
    calc C β⁻¹ * (C β * (X - -C β⁻¹ * C γ) - C γ)
        = (C β⁻¹ * C β) * X + (C β⁻¹ * C β) * (C β⁻¹ * C γ) - C β⁻¹ * C γ := by ring
      _ = C (β⁻¹ * β) * X + C (β⁻¹ * β) * (C β⁻¹ * C γ) - C β⁻¹ * C γ := by rw [← C_mul]
      _ = 1 * X + 1 * (C β⁻¹ * C γ) - C β⁻¹ * C γ := by rw [inv_mul_cancel₀ hβ, C_1]
      _ = X := by ring
  rw [hlin, comp_X]

/-- Precomposition by an invertible affine map preserves `Polynomial.degreeLT K d`. -/
theorem degree_affinePrecompPoly_lt {K : Type*} [Field K] {β : K} (hβ : β ≠ 0) (γ : K)
    {d : ℕ} {p : K[X]} (hp : p ∈ Polynomial.degreeLT K d) :
    affinePrecompPoly β γ p ∈ Polynomial.degreeLT K d := by
  rw [Polynomial.mem_degreeLT] at hp ⊢
  rw [affinePrecompPoly_def]
  by_cases hp0 : p = 0
  · simp [hp0]
  · let L : K[X] := C β⁻¹ * (X - C γ)
    have hL_deg : L.natDegree = 1 := by
      rw [natDegree_C_mul (inv_ne_zero hβ), natDegree_X_sub_C]
    have hcomp_deg : (p.comp L).natDegree = p.natDegree := by
      rw [natDegree_comp, hL_deg, mul_one]
    exact degree_le_natDegree.trans_lt (by
      rw [hcomp_deg]
      rwa [degree_eq_natDegree hp0] at hp)

/-- Polynomial trace repair schemes transform equivalently under affine transformations
`j ↦ β * α j + γ` (`β ≠ 0`) via precomposition `p ↦ affinePrecompPoly β γ p`. -/
theorem isPolyTraceRepairScheme_affine {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] {β : K} (hβ : β ≠ 0) (γ : K) (α : ι → K) (k : ℕ) (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    InformationTheory.IsPolyTraceRepairScheme F α k jStar g ↔
      InformationTheory.IsPolyTraceRepairScheme F (affineEvalPoints β γ α) k jStar
        (fun i ↦ affinePrecompPoly β γ (g i)) := by
  have hev_jStar :
      (fun i : Fin ℓ ↦ (affinePrecompPoly β γ (g i)).eval (affineEvalPoints β γ α jStar)) =
        (fun i : Fin ℓ ↦ (g i).eval (α jStar)) := by
    ext i
    exact eval_affinePrecompPoly hβ γ (g i) (α jStar)
  constructor
  · intro hg
    refine ⟨fun i ↦ degree_affinePrecompPoly_lt hβ γ (hg.1 i), ?_, ?_⟩
    · rw [hev_jStar]
      exact hg.2.1
    · rw [hev_jStar]
      exact hg.2.2
  · intro hg'
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · have hback := degree_affinePrecompPoly_lt (inv_ne_zero hβ) (-β⁻¹ * γ) (hg'.1 i)
      rwa [affinePrecompPoly_inv hβ γ (g i)] at hback
    · have hli := hg'.2.1
      rwa [hev_jStar] at hli
    · have hsp := hg'.2.2
      rwa [hev_jStar] at hsp

/-- Affine transformation of evaluation points and precomposition of check polynomials preserve
the total polynomial trace repair bandwidth. -/
theorem polyRepairBandwidth_affine {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {β : K} (hβ : β ≠ 0) (γ : K) (α : ι → K) (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    InformationTheory.polyRepairBandwidth F (affineEvalPoints β γ α) jStar
        (fun i ↦ affinePrecompPoly β γ (g i)) =
      InformationTheory.polyRepairBandwidth F α jStar g := by
  rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun i : Fin ℓ ↦ (affinePrecompPoly β γ (g i)).eval (affineEvalPoints β γ α j)) =
      (fun i : Fin ℓ ↦ (g i).eval (α j)) := by
    ext i
    exact eval_affinePrecompPoly hβ γ (g i) (α j)
  rw [hev]

private lemma optimalBandwidthProfile_affine_mp {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {β : K} (hβ : β ≠ 0) (γ : K) (α : ι → K) (k : ℕ)
    (bStar : ι → ℕ) (hopt : IsOptimalBandwidthProfile F α k bStar) :
    IsOptimalBandwidthProfile F (affineEvalPoints β γ α) k bStar := by
  refine ⟨fun jStar ↦ ?_, fun jStar ℓ h hh ↦ ?_⟩
  · obtain ⟨g, hg, hbw⟩ := hopt.1 jStar
    refine ⟨fun i ↦ affinePrecompPoly β γ (g i),
      (isPolyTraceRepairScheme_affine hβ γ α k jStar g).mp hg, ?_⟩
    rw [polyRepairBandwidth_affine hβ γ α jStar g, hbw]
  · have hh_back : InformationTheory.IsPolyTraceRepairScheme F
        (affineEvalPoints β⁻¹ (-β⁻¹ * γ) (affineEvalPoints β γ α)) k jStar
        (fun i ↦ affinePrecompPoly β⁻¹ (-β⁻¹ * γ) (h i)) :=
      (isPolyTraceRepairScheme_affine (inv_ne_zero hβ) (-β⁻¹ * γ)
        (affineEvalPoints β γ α) k jStar h).mp hh
    rw [affineEvalPoints_inv hβ γ α] at hh_back
    have hle := hopt.2 jStar _ hh_back
    have hbw_eq := polyRepairBandwidth_affine (F := F) (inv_ne_zero hβ) (-β⁻¹ * γ)
      (affineEvalPoints β γ α) jStar h
    rw [affineEvalPoints_inv hβ γ α] at hbw_eq
    rwa [hbw_eq] at hle

/-- **Proposition 4**: translating and dilating the evaluation points by
`x ↦ β * x + γ` (`β ≠ 0`) preserves optimal bandwidth profiles. -/
theorem optimalBandwidthProfile_affine_iff {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {β : K} (hβ : β ≠ 0) (γ : K) (α : ι → K) (k : ℕ)
    (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar ↔
      IsOptimalBandwidthProfile F (affineEvalPoints β γ α) k bStar := by
  refine ⟨optimalBandwidthProfile_affine_mp hβ γ α k bStar, fun hopt ↦ ?_⟩
  have hback := optimalBandwidthProfile_affine_mp (inv_ne_zero hβ) (-β⁻¹ * γ)
    (affineEvalPoints β γ α) k bStar hopt
  rwa [affineEvalPoints_inv hβ γ α] at hback

/-- Permuting the evaluation points by `σ : ι ≃ ι` transforms repair bandwidth by `jStar ↦ σ jStar`.
-/
theorem polyRepairBandwidth_comp_equiv {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (σ : ι ≃ ι) (jStar : ι) {ℓ : ℕ}
    (g : Fin ℓ → K[X]) :
    InformationTheory.polyRepairBandwidth F (α ∘ σ) jStar g =
      InformationTheory.polyRepairBandwidth F α (σ jStar) g := by
  rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def]
  refine Finset.sum_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h)
    (fun j' hj' ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact σ.injective.ne hj
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj'
    refine ⟨σ.symm j', ?_, σ.apply_symm_apply j'⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    exact hj' ((Equiv.symm_apply_eq σ).mp heq)

/-- Permuting the evaluation points by `σ : ι ≃ ι` permutes optimal bandwidth profiles by `σ`. -/
theorem optimalBandwidthProfile_perm_iff {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (σ : ι ≃ ι) (k : ℕ) (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar ↔
      IsOptimalBandwidthProfile F (α ∘ σ) k (bStar ∘ σ) := by
  constructor
  · intro hopt
    refine ⟨fun jStar ↦ ?_, fun jStar ℓ g hg ↦ ?_⟩
    · obtain ⟨g, hg, hbw⟩ := hopt.1 (σ jStar)
      refine ⟨g, hg, ?_⟩
      rw [polyRepairBandwidth_comp_equiv, hbw, Function.comp_apply]
    · have hle := hopt.2 (σ jStar) g hg
      rwa [← polyRepairBandwidth_comp_equiv] at hle
  · intro hopt
    refine ⟨fun jStar ↦ ?_, fun jStar ℓ g hg ↦ ?_⟩
    · obtain ⟨g, hg, hbw⟩ := hopt.1 (σ.symm jStar)
      change InformationTheory.IsPolyTraceRepairScheme F α k (σ (σ.symm jStar)) g at hg
      rw [σ.apply_symm_apply] at hg
      refine ⟨g, hg, ?_⟩
      rw [polyRepairBandwidth_comp_equiv, σ.apply_symm_apply] at hbw
      rw [Function.comp_apply, σ.apply_symm_apply] at hbw
      exact hbw
    · have hg' : InformationTheory.IsPolyTraceRepairScheme F (α ∘ σ) k (σ.symm jStar) g := by
        change InformationTheory.IsPolyTraceRepairScheme F α k (σ (σ.symm jStar)) g
        rw [σ.apply_symm_apply]
        exact hg
      have hle := hopt.2 (σ.symm jStar) g hg'
      rw [polyRepairBandwidth_comp_equiv, σ.apply_symm_apply, Function.comp_apply,
        σ.apply_symm_apply] at hle
      exact hle

/-- **Proposition 4 (, up to permutation)**: translating and dilating the
evaluation points and permuting coordinates by `σ : ι ≃ ι` preserves optimal bandwidth
profiles. -/
theorem optimalBandwidthProfile_affine_perm_iff {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {β : K} (hβ : β ≠ 0) (γ : K) (α : ι → K)
    (σ : ι ≃ ι) (k : ℕ) (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar ↔
      IsOptimalBandwidthProfile F (affineEvalPoints β γ α ∘ σ) k (bStar ∘ σ) :=
  (optimalBandwidthProfile_affine_iff hβ γ α k bStar).trans
    (optimalBandwidthProfile_perm_iff (affineEvalPoints β γ α) σ k bStar)

end AffineInvariance

/-! ### 2. Cardinality Bound on Affine Equivalence Orbits -/

section AffineOrbit

/-- The orbit of an evaluation-point set `A : Set K` under all invertible affine transformations
`x ↦ β * x + γ` (`β ∈ Kˣ`, `γ ∈ K`). -/
@[expose] def affineSetOrbit (K : Type*) [Field K] (A : Set K) : Set (Set K) :=
  { S | ∃ (β : Kˣ) (γ : K), S = (fun x ↦ (β : K) * x + γ) '' A }

/-- Definitional equation for `affineSetOrbit`. -/
theorem affineSetOrbit_def (K : Type*) [Field K] (A : Set K) :
    affineSetOrbit K A = { S | ∃ (β : Kˣ) (γ : K), S = (fun x ↦ (β : K) * x + γ) '' A } := rfl

/-- Membership characterization for `affineSetOrbit`. -/
@[simp, grind =]
theorem mem_affineSetOrbit {K : Type*} [Field K] {A S : Set K} :
    S ∈ affineSetOrbit K A ↔ ∃ (β : Kˣ) (γ : K), S = (fun x ↦ (β : K) * x + γ) '' A := Iff.rfl

/-- Each affine equivalence orbit of subsets of a finite field `K` has cardinality at most
`|K| * (|K| - 1)`. -/
theorem ncard_affineSetOrbit_le (K : Type*) [Field K] [Finite K] (A : Set K) :
    (affineSetOrbit K A).ncard ≤ Nat.card K * (Nat.card K - 1) := by
  have hrange : affineSetOrbit K A =
      (fun p : Kˣ × K ↦ (fun x ↦ (p.1 : K) * x + p.2) '' A) '' Set.univ := by
    ext S
    simp only [mem_affineSetOrbit, Set.mem_image, Set.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨β, γ, h⟩ ↦ ⟨β, γ, h.symm⟩, fun ⟨β, γ, h⟩ ↦ ⟨β, γ, h.symm⟩⟩
  rw [hrange]
  exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ, Nat.card_prod, Nat.card_units, mul_comm])

/-- **Corollary of Proposition 4**: any two injective evaluation-point tuples whose ranges lie in
the same affine equivalence orbit `affineSetOrbit K (Set.range α₁)` have the same optimal bandwidth
profile up to a coordinate permutation `σ : Fin n ≃ Fin n`. -/
theorem optimalBandwidthProfile_of_mem_affineSetOrbit {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n : ℕ} {α₁ α₂ : Fin n → K}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    (horb : Set.range α₂ ∈ affineSetOrbit K (Set.range α₁)) (k : ℕ) (bStar : Fin n → ℕ) :
    ∃ σ : Fin n ≃ Fin n,
      (IsOptimalBandwidthProfile F α₁ k bStar ↔
        IsOptimalBandwidthProfile F α₂ k (bStar ∘ σ)) := by
  obtain ⟨β, γ, hS⟩ := horb
  have hbij : ∀ j : Fin n, ∃! i : Fin n, affineEvalPoints (β : K) γ α₁ i = α₂ j := by
    intro j
    have hmem : α₂ j ∈ (fun x ↦ (β : K) * x + γ) '' Set.range α₁ := by
      rw [← hS]
      exact ⟨j, rfl⟩
    rcases hmem with ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨i, hi, fun i' hi' ↦ ?_⟩
    have heq : (β : K) * α₁ i' + γ = (β : K) * α₁ i + γ := hi'.trans hi.symm
    exact hα₁ (mul_left_cancel₀ β.ne_zero (add_right_cancel heq))
  let f : Fin n → Fin n := fun j ↦ (hbij j).choose
  have hf_spec : ∀ j : Fin n, affineEvalPoints (β : K) γ α₁ (f j) = α₂ j :=
    fun j ↦ (hbij j).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have h1 := hf_spec j₁
    rw [h, hf_spec j₂] at h1
    exact hα₂ h1.symm
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  have hcomp : affineEvalPoints (β : K) γ α₁ ∘ σ = α₂ := funext hf_spec
  rw [← hcomp]
  exact optimalBandwidthProfile_affine_perm_iff β.ne_zero γ α₁ σ k bStar

end AffineOrbit

end Papers.arxiv_2205_11015
