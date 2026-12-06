module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.GeneralGeoLinear
public import Papers.arxiv_2210_14311.GeneralIterated

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# Main Composite Ramsey Theorem, Corollaries, Open Questions, and Witnesses

This module completes the formalization of Matt Bowen's *Composite Ramsey theorems via trees*
(`main_formatted.tex`, Sections 1, 2, 4, and 5):

- `InTreeTower.isAmbientCompositeRamsey`, `InTreeTower.isFinsetRamseyOn`, and `thmMain`
  (Theorem 1.2): every family in `InTreeClass` is Ramsey over `ℕ+`, and point (2) composite
  families admit an infinite witness set `X ⊆ ℕ+`.
- `vdwRadoSystem` and `corKmrr` (Corollary 1.3): for every `k ≥ 1`, every finite coloring of
  `ℕ+` yields an infinite `A` and a `k`-element `B` with `(A + B) ∪ (A * B)` monochromatic.
- `corExampleStar` (Equation `(*)`), `corIterated` (Corollary 1.4), and `corArithGeom`
  (Corollary 1.5).
- `DoubleVanDerWaerdenQuestion`, `RationalsFSFPQuestion`, `RationalsShiftFSFPQuestion`, and
  `BalancedBracketingQuestion` (Section 1 / Section 5 open questions).
- Counterexamples (`not_thmMain_literal_const_one`,
  `exists_empty_isLiteralMixedPiecewiseSyndetic`, `exists_mulThick_poly_shift_finite`) and joint
  non-vacuity witnesses (`exists_nontrivial_inTreeClass_witness`).

## Main declarations

- `Papers.«arxiv-2210.14311».InTreeTower.isAmbientCompositeRamsey`,
  `Papers.«arxiv-2210.14311».InTreeTower.isFinsetRamseyOn`,
  `Papers.«arxiv-2210.14311».thmMain`: main composite Ramsey theorem.
- `Papers.«arxiv-2210.14311».corKmrr`, `Papers.«arxiv-2210.14311».corExampleStar`,
  `Papers.«arxiv-2210.14311».rightAssocEval`, `Papers.«arxiv-2210.14311».corIterated`,
  `Papers.«arxiv-2210.14311».corArithGeom`: Section 1 corollaries.
- `Papers.«arxiv-2210.14311».DoubleVanDerWaerdenQuestion`,
  `Papers.«arxiv-2210.14311».RationalsFSFPQuestion`,
  `Papers.«arxiv-2210.14311».RationalsShiftFSFPQuestion`,
  `Papers.«arxiv-2210.14311».BalancedBracketingQuestion`: Section 1 and Section 5 open problems.
- `Papers.«arxiv-2210.14311».not_thmMain_literal_const_one`,
  `Papers.«arxiv-2210.14311».IsLiteralMixedPiecewiseSyndetic`,
  `Papers.«arxiv-2210.14311».exists_empty_isLiteralMixedPiecewiseSyndetic`,
  `Papers.«arxiv-2210.14311».exists_mulThick_poly_shift_finite`,
  `Papers.«arxiv-2210.14311».exists_nontrivial_inTreeClass_witness`: counterexample witnesses and
  joint non-vacuity check.

## Source correspondence

- `main_formatted.tex` (`arXiv:2210.14311v3` / Discrete Analysis 2026:4):
  - Theorem 1.2 (`thm:main`): `thmMain`.
  - Corollary 1.3 (`cor:kmrr`): `corKmrr`.
  - Equation `(*)`: `corExampleStar`.
  - Corollary 1.4 (`cor iterated`): `corIterated`.
  - Corollary 1.5: `corArithGeom`.
  - Question 1 (`double vdw`): `DoubleVanDerWaerdenQuestion`.
  - Section 5 Questions: `RationalsFSFPQuestion`, `RationalsShiftFSFPQuestion`,
    `BalancedBracketingQuestion`.

## Formalization notes

- Theorem 1.2 (`main_formatted.tex`) omits `p(0) = 0` on integral polynomials `p ∈ P`; refuted by
  `p = 1` under parity coloring (`not_thmMain_literal_const_one`).
- `IsLiteralMixedPiecewiseSyndetic`, `exists_empty_isLiteralMixedPiecewiseSyndetic`, and
  `exists_mulThick_poly_shift_finite` formally verify that an earlier preprint formulation with
  multiplicative thickness `t F ⊂ T` (corrected to additive thickness `t + F ⊂ T` in
  `main_formatted.tex`, Definition 2.2) fails Lemma 2.3 and Theorem 2.4. See
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

/-! ### 1. Proof of Theorem 1.2 (`thmMain`) -/

/-- Every tower in `InTreeTower` satisfies `IsAmbientCompositeRamsey`. -/
theorem InTreeTower.isAmbientCompositeRamsey
    {𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))} (h𝒯 : InTreeTower 𝒯) :
    IsAmbientCompositeRamsey 𝒯 := by
  induction h𝒯 with
  | linearRado S => exact S.isLinearRamseySystem.isAmbientCompositeRamsey
  | geomRado S => exact S.geomPolySet_isAmbientCompositeRamsey
  | step h𝒯' k P ih => exact prop_iterated_full_ambient ih h𝒯'.isEvalClosedFamily k P

/-- Every level `𝒯 n` of a tower in `InTreeTower` is a finite-subset Ramsey family on
`PolySpace n`. -/
theorem InTreeTower.isFinsetRamseyOn
    {𝒯 : ∀ n : ℕ, Set (Finset (PolySpace n))} (h𝒯 : InTreeTower 𝒯) (n : ℕ) :
    IsFinsetRamseyOn (𝒯 n) := by
  induction h𝒯 generalizing n with
  | linearRado S =>
    rw [isFinsetRamseyOn_def]
    intro r hr c
    cases n with
    | zero =>
      classical
      have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hpr : S.mat.IsPartitionRegular :=
        Matrix.IsPartitionRegular.of_satisfiesColumnsCondition S.colsCond
      obtain ⟨col, x, hx_col, hx_sol⟩ :=
        hpr.exists_mono_mulVec_eq_zero (fun k : ℕ+ ↦ c (polySpaceZeroEquiv k))
      let B₀ : Finset ℕ+ := Finset.univ.image x
      let B : Finset (PolySpace 0) := B₀.image polySpaceZeroEquiv
      have hB_img : B.image polySpaceZeroEquiv.symm = B₀ := by
        ext u
        simp [B]
      refine ⟨B, (S.linearPolySet_zero_iff B).mpr
        (hB_img ▸ (S.mem_linearNatSet_iff).mpr ⟨x, hx_sol, rfl⟩), col, ?_⟩
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact hx_col j
    | succ m => exact S.linearPolySet_ramsey_succ m hr c
  | geomRado S =>
    rw [isFinsetRamseyOn_def]
    intro r hr c
    cases n with
    | zero =>
      classical
      have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      have hpr : S.mat.IsPartitionRegular :=
        Matrix.IsPartitionRegular.of_satisfiesColumnsCondition S.colsCond
      obtain ⟨col, x, hx_col, hx_eq, _⟩ :=
        hpr.exists_mono_pow_eq_commMonoid (2 : ℕ+) (fun k : ℕ+ ↦ c (polySpaceZeroEquiv k))
      let t : Fin S.cols → ℕ+ := fun j ↦ (2 : ℕ+) ^ (x j : ℕ)
      let B₀ : Finset ℕ+ := Finset.univ.image t
      let B : Finset (PolySpace 0) := B₀.image polySpaceZeroEquiv
      have hB_img : B.image polySpaceZeroEquiv.symm = B₀ := by
        ext u
        simp [B]
      refine ⟨B, (S.geomPolySet_zero_iff B).mpr
        (hB_img ▸ (S.mem_geomNatSet_iff).mpr ⟨t, fun j ↦
          Nat.one_lt_two_pow (x j).pos.ne', hx_eq, rfl⟩), col, ?_⟩
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact hx_col j
    | succ m =>
      classical
      obtain ⟨t, ht, col, hcol⟩ := S.geomTuplePred_ramsey_succ m hr c
      refine ⟨Finset.univ.image t, (S.mem_geomPolySet_iff).mpr ⟨t, ht, by ext z; simp⟩, col, ?_⟩
      intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact hcol j
  | @step 𝒯' h𝒯' k P _ =>
    rw [isFinsetRamseyOn_def]
    intro r hr c
    classical
    let P_emb : Finset (PolyAmbient (n + 1)) := P.image fun p ↦ embedIntPoly n p.1 p.2
    obtain ⟨X, B, col, evP, hX, hB, hX_col, hXB_col, hEv, hAdd⟩ :=
      (isAmbientCompositeRamsey_iff.mp h𝒯'.isAmbientCompositeRamsey) n P_emb hr c
    obtain ⟨X₀, hX₀card, hX₀sub⟩ := infinite_exists_finset_card hX (k : ℕ)
    have hev_eq : ∀ p ∈ P, ∀ b ∈ B, evP (embedIntPoly n p.1 p.2) b = evalIntAmbient p.1 b := by
      intro p hp b hb
      apply ambientToFrac_injective n
      rw [← hEv (embedIntPoly n p.1 p.2) (Finset.mem_image_of_mem _ hp) b hb,
        evalFrac_embedIntPoly_eq]
    have hpos : ∀ x ∈ X₀, ∀ b ∈ B, ∀ p ∈ P, IsPosPoly (x.1 + evalIntAmbient p.1 b) := by
      intro x hx b hb p hp
      obtain ⟨y, hyEq, _⟩ :=
        hAdd x (hX₀sub hx) b hb (embedIntPoly n p.1 p.2) (Finset.mem_image_of_mem _ hp)
      rw [hev_eq p hp b hb] at hyEq
      exact hyEq ▸ y.2
    let S_out := composeFinset X₀ B P hpos
    refine ⟨S_out, (mem_compositeFamily_iff).mpr
      ⟨X₀, B, hX₀card, hB, hpos, coe_composeFinset X₀ B P hpos⟩, col, fun z hz ↦ ?_⟩
    have hz_set : z ∈ (S_out : Set (PolySpace n)) := Finset.mem_coe.mpr hz
    rw [coe_composeFinset] at hz_set
    rcases hz_set with (hzX | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, p, hp, hzEq⟩
    · exact hX_col z (hX₀sub hzX)
    · exact hXB_col x (hX₀sub hx) b hb
    · obtain ⟨y, hyEq, hyc⟩ :=
        hAdd x (hX₀sub hx) b hb (embedIntPoly n p.1 p.2) (Finset.mem_image_of_mem _ hp)
      rw [hev_eq p hp b hb] at hyEq
      exact (Subtype.ext (hzEq.trans hyEq.symm)) ▸ hyc

/-- Infinite-set witness property for point (2) of Theorem 1.2 (`thm:main`). -/
theorem thmMain_infinite_step {ℬ : Set (Set ℕ+)} (hℬ : InTreeClass ℬ) (k : ℕ+)
    (P : Finset IntZeroPoly) {r : ℕ} (hr : 1 ≤ r) (c : ℕ+ → Fin r) :
    ∃ (X : Set ℕ+) (A : Set ℕ+) (col : Fin r),
      X.Infinite ∧ A ∈ ℬ ∧
      (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P, 0 < (x : ℤ) + p.1.eval (a : ℤ)) ∧
      (∀ x ∈ X, c x = col) ∧
      (∀ x ∈ X, ∀ a ∈ A, c (x * a) = col) ∧
      (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P,
        ∃ y : ℕ+, (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ) ∧ c y = col) ∧
      (∀ X₀ : Finset ℕ+, X₀.card = (k : ℕ) → (X₀ : Set ℕ+) ⊆ X →
        ((X₀ : Set ℕ+) ∪ {y : ℕ+ | ∃ x ∈ X₀, ∃ a ∈ A, y = x * a} ∪
          {y : ℕ+ | ∃ x ∈ X₀, ∃ a ∈ A, ∃ p ∈ P,
            (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ)}) ∈ composeNatFamily k P ℬ) := by
  classical
  rw [inTreeClass_iff] at hℬ
  rcases hℬ with ⟨𝒯, h𝒯, rfl⟩
  let P_emb : Finset (PolyAmbient 1) := P.image fun p ↦ embedIntPoly 0 p.1 p.2
  obtain ⟨X_s, B₀, col, evP, hX_inf, hB₀, hX_col, hXB_col, hEv, hAdd⟩ :=
    (isAmbientCompositeRamsey_iff.mp h𝒯.isAmbientCompositeRamsey) 0 P_emb hr
      (fun z ↦ c (polySpaceZeroEquiv.symm z))
  let X : Set ℕ+ := polySpaceZeroEquiv.symm '' X_s
  let A : Set ℕ+ := polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0))
  have hev_eq : ∀ p ∈ P, ∀ b ∈ B₀, evP (embedIntPoly 0 p.1 p.2) b = evalIntAmbient p.1 b := by
    intro p hp b hb
    apply ambientToFrac_injective 0
    rw [← hEv (embedIntPoly 0 p.1 p.2) (Finset.mem_image_of_mem _ hp) b hb,
      evalFrac_embedIntPoly_eq]
  have hsum_pos_add : ∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P,
      0 < (x : ℤ) + p.1.eval (a : ℤ) ∧
        ∃ y : ℕ+, (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ) ∧ c y = col := by
    rintro x ⟨xs, hxs, rfl⟩ a ⟨b, hb, rfl⟩ p hp
    obtain ⟨y_s, hyEq, hyc⟩ :=
      hAdd xs hxs b hb (embedIntPoly 0 p.1 p.2) (Finset.mem_image_of_mem _ hp)
    rw [hev_eq p hp b hb] at hyEq
    have hZ : (ambientIntEquiv y_s.1 : ℤ) = ((polySpaceZeroEquiv.symm xs : ℕ+) : ℤ) +
        p.1.eval ((polySpaceZeroEquiv.symm b : ℕ+) : ℤ) := by
      have h0 := congrArg ambientIntEquiv hyEq
      rw [map_add, ← polySpaceZeroEquiv_symm_coe xs] at h0
      have hb_eq : b = polySpaceZeroEquiv (polySpaceZeroEquiv.symm b) :=
        (polySpaceZeroEquiv.apply_symm_apply b).symm
      have hev_b : ambientIntEquiv (evalIntAmbient p.1 b) =
          p.1.eval ((polySpaceZeroEquiv.symm b : ℕ+) : ℤ) := by
        conv_lhs => rw [hb_eq]
        exact evalIntAmbient_zero_coe p.1 p.2 (polySpaceZeroEquiv.symm b)
      exact h0.trans (congrArg _ hev_b)
    have hy_pos : 0 < (polySpaceZeroEquiv.symm xs : ℤ) +
        p.1.eval ((polySpaceZeroEquiv.symm b : ℕ+) : ℤ) :=
      hZ ▸ (isPosPoly_zero_iff y_s.1).mp y_s.2
    refine ⟨hy_pos, polySpaceZeroEquiv.symm y_s, ?_, hyc⟩
    rw [polySpaceZeroEquiv_symm_coe, hZ]
  refine ⟨X, A, col, hX_inf.image polySpaceZeroEquiv.symm.injective.injOn, ⟨B₀, hB₀, rfl⟩,
    fun x hx a ha p hp ↦ (hsum_pos_add x hx a ha p hp).1,
    ?_, ?_, fun x hx a ha p hp ↦ (hsum_pos_add x hx a ha p hp).2, ?_⟩
  · rintro x ⟨xs, hxs, rfl⟩; exact hX_col xs hxs
  · rintro x ⟨xs, hxs, rfl⟩ a ⟨b, hb, rfl⟩
    have hmul : polySpaceZeroEquiv.symm (xs * b) =
        polySpaceZeroEquiv.symm xs * polySpaceZeroEquiv.symm b := by
      apply polySpaceZeroEquiv.injective; simp [polySpaceZeroEquiv_mul]
    exact hmul ▸ hXB_col xs hxs b hb
  · intro X₀ hX₀card hX₀sub
    exact (mem_composeNatFamily_iff).mpr ⟨X₀, A, hX₀card, ⟨B₀, hB₀, rfl⟩,
      fun x hx a ha p hp ↦ (hsum_pos_add x (hX₀sub hx) a ha p hp).1, rfl⟩

/-- **Theorem 1.2 (`thm:main`)**: every family `ℬ ∈ InTreeClass` ($\mathbb{T}$) is Ramsey over
`ℕ+`, and every composite family formed via point (2) admits an infinite witness set `X ⊆ ℕ+`. -/
theorem thmMain :
    (∀ {ℬ : Set (Set ℕ+)}, InTreeClass ℬ → IsNatRamsey ℬ) ∧
    (∀ {ℬ : Set (Set ℕ+)}, InTreeClass ℬ → ∀ (k : ℕ+) (P : Finset IntZeroPoly) {r : ℕ},
      1 ≤ r → ∀ c : ℕ+ → Fin r,
      ∃ (X : Set ℕ+) (A : Set ℕ+) (col : Fin r),
        X.Infinite ∧ A ∈ ℬ ∧
        (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P, 0 < (x : ℤ) + p.1.eval (a : ℤ)) ∧
        (∀ x ∈ X, c x = col) ∧
        (∀ x ∈ X, ∀ a ∈ A, c (x * a) = col) ∧
        (∀ x ∈ X, ∀ a ∈ A, ∀ p ∈ P,
          ∃ y : ℕ+, (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ) ∧ c y = col) ∧
        (∀ X₀ : Finset ℕ+, X₀.card = (k : ℕ) → (X₀ : Set ℕ+) ⊆ X →
          ((X₀ : Set ℕ+) ∪ {y : ℕ+ | ∃ x ∈ X₀, ∃ a ∈ A, y = x * a} ∪
            {y : ℕ+ | ∃ x ∈ X₀, ∃ a ∈ A, ∃ p ∈ P,
              (y : ℤ) = (x : ℤ) + p.1.eval (a : ℤ)}) ∈ composeNatFamily k P ℬ)) := by
  refine ⟨fun {ℬ} hℬ ↦ ?_, fun {ℬ} hℬ k P _ hr c ↦ thmMain_infinite_step hℬ k P hr c⟩
  change IsRamseyOn ℬ
  rw [isRamseyOn_def]
  intro r hr c
  rw [inTreeClass_iff] at hℬ
  rcases hℬ with ⟨𝒯, h𝒯, rfl⟩
  obtain ⟨B₀, hB₀, col, hcol⟩ :=
    (isFinsetRamseyOn_def (𝒯 0)).mp (h𝒯.isFinsetRamseyOn 0) r hr
      (fun z ↦ c (polySpaceZeroEquiv.symm z))
  refine ⟨polySpaceZeroEquiv.symm '' (B₀ : Set (PolySpace 0)), ⟨B₀, hB₀, rfl⟩, col, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  exact hcol z hz

/-! ### 2. Section 1 Corollaries (`corKmrr`, `corExampleStar`, `corIterated`, `corArithGeom`) -/

/-- Homogeneous van der Waerden linear Rado system `(d, a + d, ..., a + k*d)` for `k : ℕ+`.
Every solution yields a strictly increasing `k`-element progression `(a + d, ..., a + k*d)`. -/
def vdwRadoSystem (k : ℕ+) : RadoSystem where
  rows := (k : ℕ) - 1
  cols := (k : ℕ) + 1
  colsNonempty := ⟨0⟩
  mat := Matrix.of fun i j ↦
    if j.1 = 0 then -1
    else if j.1 = i.1 + 1 then -1
    else if j.1 = i.1 + 2 then 1
    else 0
  colsCond := by
    classical
    rw [Matrix.satisfiesColumnsCondition_iff_head_zero_and_tail_span]
    let B₀ : Finset (Fin ((k : ℕ) + 1)) := Finset.univ.filter fun j ↦ 0 < j.1
    let B : Fin 2 → Finset (Fin ((k : ℕ) + 1)) := ![B₀, {0}]
    have h1_mem : (⟨1, Nat.succ_lt_succ k.pos⟩ : Fin ((k : ℕ) + 1)) ∈ B₀ := by
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Nat.zero_lt_one
    refine ⟨1, B, Fin.cases ⟨_, h1_mem⟩ fun _ ↦ ⟨0, by simp [B]⟩, ?_, ?_, ?_, ?_⟩
    · intro s₁ s₂ hs j hj₁ hj₂
      fin_cases s₁ <;> fin_cases s₂
      · exact absurd rfl hs
      · simp [B, B₀] at hj₁ hj₂; omega
      · simp [B, B₀] at hj₁ hj₂; omega
      · exact absurd rfl hs
    · intro j
      by_cases hj : j.1 = 0
      · refine ⟨1, ?_⟩
        change j ∈ ({0} : Finset (Fin ((k : ℕ) + 1)))
        exact Finset.mem_singleton.mpr (Fin.ext hj)
      · refine ⟨0, ?_⟩
        change j ∈ B₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hj⟩
    · ext i
      change (∑ j ∈ B₀, ((Matrix.of fun (r : Fin ((k : ℕ) - 1)) (c : Fin ((k : ℕ) + 1)) ↦
          if c.1 = 0 then (-1 : ℤ) else if c.1 = r.1 + 1 then -1
          else if c.1 = r.1 + 2 then 1 else 0).map (Int.cast : ℤ → ℚ)).col j) i = 0
      rw [Finset.sum_apply]
      let j₁ : Fin ((k : ℕ) + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
      let j₂ : Fin ((k : ℕ) + 1) := ⟨i.1 + 2, by have := i.isLt; omega⟩
      have hj₁ : j₁ ∈ B₀ := by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos _
      have hj₂ : j₂ ∈ B₀ := by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos _
      have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
      have hterm : ∀ j ∈ B₀, j ≠ j₁ → j ≠ j₂ →
          ((Matrix.of fun (r : Fin ((k : ℕ) - 1)) (c : Fin ((k : ℕ) + 1)) ↦
            if c.1 = 0 then (-1 : ℤ) else if c.1 = r.1 + 1 then -1
            else if c.1 = r.1 + 2 then 1 else 0).map (Int.cast : ℤ → ℚ)).col j i = 0 := by
        intro j hj hn1 hn2
        have hj0 : j ≠ 0 := fun h ↦ Nat.ne_of_gt (Finset.mem_filter.mp hj).2 (congrArg Fin.val h)
        have hn1' : j.1 ≠ i.1 + 1 := fun h ↦ hn1 (Fin.ext h)
        have hn2' : j.1 ≠ i.1 + 2 := fun h ↦ hn2 (Fin.ext h)
        simp [hj0, hn1', hn2']
      rw [← Finset.add_sum_erase B₀ _ hj₁,
        Finset.sum_eq_single j₂ (fun j hj' hne ↦ hterm j (Finset.mem_of_mem_erase hj')
          (Finset.ne_of_mem_erase hj') hne)
          (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hj12.symm, hj₂⟩) hnot)]
      simp [j₁, j₂]
    · intro s
      fin_cases s
      change (∑ j ∈ B 1, ((Matrix.of fun (r : Fin ((k : ℕ) - 1)) (c : Fin ((k : ℕ) + 1)) ↦
          if c.1 = 0 then (-1 : ℤ) else if c.1 = r.1 + 1 then -1
          else if c.1 = r.1 + 2 then 1 else 0).map (Int.cast : ℤ → ℚ)).col j) ∈
        Submodule.span ℚ {v | ∃ u < (1 : Fin 2), ∃ j ∈ B u, _ = v}
      let AQ := (Matrix.of fun (r : Fin ((k : ℕ) - 1)) (c : Fin ((k : ℕ) + 1)) ↦
        if c.1 = 0 then (-1 : ℤ) else if c.1 = r.1 + 1 then -1
        else if c.1 = r.1 + 2 then 1 else 0).map (Int.cast : ℤ → ℚ)
      have hB1_eq : (∑ j ∈ B 1, AQ.col j) = AQ.col 0 := by
        change (∑ j ∈ ({0} : Finset (Fin ((k : ℕ) + 1))), AQ.col j) = _
        simp
      have hcol_comb : AQ.col 0 = ∑ j ∈ B₀, (-(j.1 : ℚ)) • AQ.col j := by
        ext i
        rw [Finset.sum_apply]
        simp_rw [Pi.smul_apply, smul_eq_mul]
        let j₁ : Fin ((k : ℕ) + 1) := ⟨i.1 + 1, by have := i.isLt; omega⟩
        let j₂ : Fin ((k : ℕ) + 1) := ⟨i.1 + 2, by have := i.isLt; omega⟩
        have hj₁ : j₁ ∈ B₀ := by
          simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos _
        have hj₂ : j₂ ∈ B₀ := by
          simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_pos _
        have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
        have hterm : ∀ j ∈ B₀, j ≠ j₁ → j ≠ j₂ → (-(j.1 : ℚ)) * AQ.col j i = 0 := by
          intro j hj hn1 hn2
          have hj0 : j ≠ 0 := fun h ↦ Nat.ne_of_gt (Finset.mem_filter.mp hj).2 (congrArg Fin.val h)
          have hn1' : j.1 ≠ i.1 + 1 := fun h ↦ hn1 (Fin.ext h)
          have hn2' : j.1 ≠ i.1 + 2 := fun h ↦ hn2 (Fin.ext h)
          simp [AQ, hj0, hn1', hn2']
        rw [← Finset.add_sum_erase B₀ _ hj₁,
          Finset.sum_eq_single j₂ (fun j hj' hne ↦ hterm j (Finset.mem_of_mem_erase hj')
            (Finset.ne_of_mem_erase hj') hne)
            (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hj12.symm, hj₂⟩) hnot)]
        simp [AQ, j₁, j₂]
        ring
      rw [hB1_eq, hcol_comb]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, j, hj, rfl⟩)

private lemma vdwRadoSystem_rows (k : ℕ+) : (vdwRadoSystem k).rows = (k : ℕ) - 1 := rfl
private lemma vdwRadoSystem_cols (k : ℕ+) : (vdwRadoSystem k).cols = (k : ℕ) + 1 := rfl
private lemma vdwRadoSystem_mat (k : ℕ+) (i : Fin (vdwRadoSystem k).rows)
    (j : Fin (vdwRadoSystem k).cols) :
    (vdwRadoSystem k).mat i j =
      if j.1 = 0 then -1
      else if j.1 = i.1 + 1 then -1
      else if j.1 = i.1 + 2 then 1
      else 0 := rfl

private lemma vdwRadoSystem_exists_card_subset {k : ℕ+} {A : Set ℕ+}
    (hA : A ∈ {B : Set ℕ+ | ∃ B₀ ∈ (vdwRadoSystem k).linearNatSet, B = (B₀ : Set ℕ+)}) :
    ∃ B : Finset ℕ+, B.card = (k : ℕ) ∧ (B : Set ℕ+) ⊆ A := by
  classical
  rcases hA with ⟨B₀, hB₀, rfl⟩
  rw [(vdwRadoSystem k).mem_linearNatSet_iff] at hB₀
  obtain ⟨x, hx_sol, hx_eq⟩ := hB₀
  have hstep : ∀ i : Fin ((k : ℕ) - 1),
      (x (Fin.cast (vdwRadoSystem_cols k).symm ⟨i.1 + 1, by have := i.isLt; omega⟩) : ℕ) <
        (x (Fin.cast (vdwRadoSystem_cols k).symm ⟨i.1 + 2, by have := i.isLt; omega⟩) : ℕ) := by
    intro i
    have hi := congrFun hx_sol (Fin.cast (vdwRadoSystem_rows k).symm i)
    simp only [Matrix.mulVec, dotProduct] at hi
    let j₀ : Fin (vdwRadoSystem k).cols := Fin.cast (vdwRadoSystem_cols k).symm 0
    let j₁ : Fin (vdwRadoSystem k).cols :=
      Fin.cast (vdwRadoSystem_cols k).symm ⟨i.1 + 1, by have := i.isLt; omega⟩
    let j₂ : Fin (vdwRadoSystem k).cols :=
      Fin.cast (vdwRadoSystem_cols k).symm ⟨i.1 + 2, by have := i.isLt; omega⟩
    have h01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have h02 : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]
    have h12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
    have hterm : ∀ j : Fin (vdwRadoSystem k).cols, j ≠ j₀ → j ≠ j₁ → j ≠ j₂ →
        (vdwRadoSystem k).mat (Fin.cast (vdwRadoSystem_rows k).symm i) j * (x j : ℤ) = 0 := by
      intro j hn0 hn1 hn2
      have h0' : j.1 ≠ 0 := fun h ↦ hn0 (Fin.ext (by simpa [j₀] using h))
      have h1' : j.1 ≠ i.1 + 1 := fun h ↦ hn1 (Fin.ext (by simpa [j₁] using h))
      have h2' : j.1 ≠ i.1 + 2 := fun h ↦ hn2 (Fin.ext (by simpa [j₂] using h))
      rw [vdwRadoSystem_mat]
      simp [h0', h1', h2']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j₁⟩),
      Finset.sum_eq_single j₂ (fun j hj hne ↦ hterm j
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj) hne)
        (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨h12.symm,
          Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ j₂⟩⟩) hnot)] at hi
    rw [vdwRadoSystem_mat, vdwRadoSystem_mat, vdwRadoSystem_mat] at hi
    have hj0v : j₀.1 = 0 := by simp [j₀]
    have hj1v : j₁.1 = i.1 + 1 := by simp [j₁]
    have hj2v : j₂.1 = i.1 + 2 := by simp [j₂]
    have h10 : ¬(i.1 + 1 = 0) := Nat.succ_ne_zero _
    have h20 : ¬(i.1 + 2 = 0) := Nat.succ_ne_zero _
    have h21 : ¬(i.1 + 2 = i.1 + 1) := by omega
    simp only [Fin.val_cast, Pi.zero_apply, hj0v, hj1v, hj2v, h10, h20, h21, ↓reduceIte] at hi
    have hxj₀ : 0 < (x j₀ : ℕ) := (x j₀).pos
    change (x j₁ : ℕ) < (x j₂ : ℕ)
    omega
  have hstrict : ∀ a b : Fin (k : ℕ), a < b →
      (x (Fin.cast (vdwRadoSystem_cols k).symm ⟨a.1 + 1, by omega⟩) : ℕ) <
        (x (Fin.cast (vdwRadoSystem_cols k).symm ⟨b.1 + 1, by omega⟩) : ℕ) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hbd : b.1 = a.1 + d + 1 := hd
    clear hab hd
    induction d generalizing b with
    | zero =>
      have hi : a.1 < (k : ℕ) - 1 := by have := b.isLt; omega
      have hs := hstep ⟨a.1, hi⟩
      have hbeq : (Fin.cast (vdwRadoSystem_cols k).symm ⟨a.1 + 2, by omega⟩ :
          Fin (vdwRadoSystem k).cols) = Fin.cast (vdwRadoSystem_cols k).symm ⟨b.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hbeq ▸ hs
    | succ d ih =>
      have ha1 : a.1 + d + 1 < (k : ℕ) := by have := b.isLt; omega
      have h1 := ih ⟨a.1 + d + 1, ha1⟩ rfl
      have hi : a.1 + d + 1 < (k : ℕ) - 1 := by have := b.isLt; omega
      have h2 := hstep ⟨a.1 + d + 1, hi⟩
      have heq2 : (Fin.cast (vdwRadoSystem_cols k).symm ⟨a.1 + d + 1 + 2, by omega⟩ :
          Fin (vdwRadoSystem k).cols) = Fin.cast (vdwRadoSystem_cols k).symm ⟨b.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact lt_trans h1 (heq2 ▸ h2)
  let f : Fin (k : ℕ) → ℕ+ := fun j ↦ x (Fin.cast (vdwRadoSystem_cols k).symm ⟨j.1 + 1, by omega⟩)
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd (congrArg PNat.val hab) (ne_of_lt (hstrict a b h))
    · rfl
    · exact absurd (congrArg PNat.val hab) (ne_of_gt (hstrict b a h))
  refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩
  intro y hy
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rw [hx_eq]
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ _))

/-- **Corollary 1.3 (`cor:kmrr`)**: for every `k : ℕ+` and every finite coloring of `ℕ+`, there
exist an infinite set `A ⊆ ℕ+` and a `k`-element set `B : Finset ℕ+` such that `(A + B) ∪ (A * B)`
is monochromatic. -/
theorem corKmrr (k : ℕ+) {r : ℕ} (hr : 1 ≤ r) (c : ℕ+ → Fin r) :
    ∃ (A : Set ℕ+) (B : Finset ℕ+) (col : Fin r),
      A.Infinite ∧ B.card = (k : ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ B, c (a + b) = col ∧ c (a * b) = col) := by
  classical
  let ℬ : Set (Set ℕ+) := {B : Set ℕ+ | ∃ B₀ ∈ (vdwRadoSystem k).linearNatSet, B = (B₀ : Set ℕ+)}
  let idPoly : IntZeroPoly := ⟨Polynomial.X, by simp⟩
  obtain ⟨A, A_base, col, hAinf, hA_base, _, _, hMul, hAdd, _⟩ :=
    thmMain.2 (inTreeClass_linearRado (vdwRadoSystem k)) 1 {idPoly} hr c
  obtain ⟨B, hBcard, hBsub⟩ := vdwRadoSystem_exists_card_subset hA_base
  refine ⟨A, B, col, hAinf, hBcard, fun a ha b hb ↦ ?_⟩
  obtain ⟨y, hyEq, hyc⟩ := hAdd a ha b (hBsub hb) idPoly (Finset.mem_singleton_self _)
  have hsum : y = a + b := PNat.coe_injective (by
    rw [PNat.add_coe]
    have hZ : ((y : ℕ) : ℤ) = (((a : ℕ) + (b : ℕ) : ℕ) : ℤ) := by
      simpa [idPoly] using hyEq
    exact Int.ofNat.inj hZ)
  exact ⟨hsum ▸ hyc, hMul a ha b (hBsub hb)⟩

/-- Equation `(*)`: for every `k : ℕ+` and every finite coloring of `ℕ+`, there exist an infinite
set `A ⊆ ℕ+` and `k`-element sets `B, C : Finset ℕ+` such that
`(A + B + C) ∪ (A + B * C) ∪ (A * (B + C)) ∪ (A * B * C)` is monochromatic. -/
theorem corExampleStar (k : ℕ+) {r : ℕ} (hr : 1 ≤ r) (c : ℕ+ → Fin r) :
    ∃ (A : Set ℕ+) (B C : Finset ℕ+) (col : Fin r),
      A.Infinite ∧ B.card = (k : ℕ) ∧ C.card = (k : ℕ) ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ c' ∈ C,
        c (a + b + c') = col ∧ c (a + b * c') = col ∧
        c (a * (b + c')) = col ∧ c (a * b * c') = col) := by
  classical
  let idPoly : IntZeroPoly := ⟨Polynomial.X, by simp⟩
  let ℬ₀ : Set (Set ℕ+) := {B : Set ℕ+ | ∃ B₀ ∈ (vdwRadoSystem k).linearNatSet, B = (B₀ : Set ℕ+)}
  let ℬ₁ : Set (Set ℕ+) := composeNatFamily k {idPoly} ℬ₀
  have hℬ₁ : InTreeClass ℬ₁ :=
    inTreeClass_step (inTreeClass_linearRado (vdwRadoSystem k)) k {idPoly}
  obtain ⟨A, S, col, hAinf, hS, _, _, hMul, hAdd, _⟩ := thmMain.2 hℬ₁ k {idPoly} hr c
  rw [mem_composeNatFamily_iff] at hS
  obtain ⟨B, A₀, hBcard, hA₀, hpos, hSEq⟩ := hS
  obtain ⟨C, hCcard, hCsub⟩ := vdwRadoSystem_exists_card_subset hA₀
  refine ⟨A, B, C, col, hAinf, hBcard, hCcard, fun a ha b hb c' hc' ↦ ?_⟩
  have hbc_mul : b * c' ∈ S :=
    hSEq ▸ Set.mem_union_left _ (Set.mem_union_right _ ⟨b, hb, c', hCsub hc', rfl⟩)
  have hbc_add : b + c' ∈ S := by
    refine hSEq ▸ Set.mem_union_right _ ⟨b, hb, c', hCsub hc', idPoly,
      Finset.mem_singleton_self _, ?_⟩
    simp [idPoly]
  obtain ⟨y₁, hy₁Eq, hy₁c⟩ := hAdd a ha (b + c') hbc_add idPoly (Finset.mem_singleton_self _)
  obtain ⟨y₂, hy₂Eq, hy₂c⟩ := hAdd a ha (b * c') hbc_mul idPoly (Finset.mem_singleton_self _)
  have h1 : y₁ = a + b + c' := PNat.coe_injective (by
    rw [PNat.add_coe, PNat.add_coe, add_assoc]
    have hZ : ((y₁ : ℕ) : ℤ) = (((a : ℕ) + ((b : ℕ) + (c' : ℕ)) : ℕ) : ℤ) := by
      simpa [idPoly] using hy₁Eq
    exact Int.ofNat.inj hZ)
  have h2 : y₂ = a + b * c' := PNat.coe_injective (by
    rw [PNat.add_coe, PNat.mul_coe]
    have hZ : ((y₂ : ℕ) : ℤ) = (((a : ℕ) + (b : ℕ) * (c' : ℕ) : ℕ) : ℤ) := by
      simpa [idPoly] using hy₂Eq
    exact Int.ofNat.inj hZ)
  exact ⟨h1 ▸ hy₁c, h2 ▸ hy₂c, hMul a ha (b + c') hbc_add,
    mul_assoc a b c' ▸ hMul a ha (b * c') hbc_mul⟩

/-- Right-associated evaluation of `(a₀ ∘₀ (a₁ ∘₁ (... ∘_{m-1} a_m)))` where `false ↦ (+)`
and `true ↦ (*)`. -/
@[expose] def rightAssocEval : ∀ (m : ℕ), (Fin (m + 1) → ℕ+) → (Fin m → Bool) → ℕ+
  | 0, a, _ => a 0
  | m + 1, a, ops =>
    let rest := rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ)
    if ops 0 then a 0 * rest else a 0 + rest

@[simp]
lemma rightAssocEval_zero (a : Fin 1 → ℕ+) (ops : Fin 0 → Bool) :
    rightAssocEval 0 a ops = a 0 := rfl

@[simp]
lemma rightAssocEval_succ (m : ℕ) (a : Fin (m + 2) → ℕ+) (ops : Fin (m + 1) → Bool) :
    rightAssocEval (m + 1) a ops =
      if ops 0 then a 0 * rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ)
      else a 0 + rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ) := rfl

private def iteratedTreeFamily (k : ℕ+) : ℕ → Set (Set ℕ+)
  | 0 => {B : Set ℕ+ | ∃ B₀ ∈ (vdwRadoSystem k).linearNatSet, B = (B₀ : Set ℕ+)}
  | m + 1 => composeNatFamily k {⟨Polynomial.X, by simp⟩} (iteratedTreeFamily k m)

private lemma iteratedTreeFamily_inTreeClass (k : ℕ+) (m : ℕ) :
    InTreeClass (iteratedTreeFamily k m) := by
  induction m with
  | zero => exact inTreeClass_linearRado (vdwRadoSystem k)
  | succ m ih => exact inTreeClass_step ih k {⟨Polynomial.X, by simp⟩}

private lemma iteratedTreeFamily_contains_rightAssoc (k : ℕ+) (m : ℕ) {S : Set ℕ+}
    (hS : S ∈ iteratedTreeFamily k m) :
    ∃ A : Fin (m + 1) → Finset ℕ+, (∀ i, (A i).card = (k : ℕ)) ∧
      ∀ (a : Fin (m + 1) → ℕ+), (∀ i, a i ∈ A i) →
        ∀ ops : Fin m → Bool, rightAssocEval m a ops ∈ S := by
  induction m generalizing S with
  | zero =>
    obtain ⟨B, hBcard, hBsub⟩ := vdwRadoSystem_exists_card_subset hS
    refine ⟨fun _ ↦ B, fun _ ↦ hBcard, fun a ha ops ↦ ?_⟩
    simpa [rightAssocEval] using hBsub (ha 0)
  | succ m ih =>
    rw [iteratedTreeFamily, mem_composeNatFamily_iff] at hS
    obtain ⟨X, S', hXcard, hS', _, hSEq⟩ := hS
    obtain ⟨A', hA'card, hA'mem⟩ := ih hS'
    refine ⟨Fin.cons X A', Fin.cases hXcard hA'card, fun a ha ops ↦ ?_⟩
    have hrest : rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ) ∈ S' :=
      hA'mem (fun i ↦ a i.succ) (fun i ↦ by simpa using ha i.succ) (fun i ↦ ops i.succ)
    have ha0 : a 0 ∈ X := by simpa using ha 0
    rw [rightAssocEval_succ, hSEq]
    cases h0 : ops 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Set.mem_union_right _ ⟨a 0, ha0,
        rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ), hrest,
        ⟨Polynomial.X, by simp⟩, Finset.mem_singleton_self _, ?_⟩
      simp
    · simp only [↓reduceIte]
      exact Set.mem_union_left _ (Set.mem_union_right _
        ⟨a 0, ha0, rightAssocEval m (fun i ↦ a i.succ) (fun i ↦ ops i.succ), hrest, rfl⟩)

/-- **Corollary 1.4 (`cor iterated`)**: for every `n k : ℕ+` and every finite coloring of `ℕ+`,
there exist `k`-element sets `A₀, ..., A_{n-1} : Finset ℕ+` such that all right-associated
expressions `a₀ ∘₀ (a₁ ∘₁ (... ∘_{n-2} a_{n-1}))` (`aᵢ ∈ Aᵢ`, `∘ᵢ ∈ {+, *}`) are monochromatic. -/
theorem corIterated (n k : ℕ+) {r : ℕ} (hr : 1 ≤ r) (c : ℕ+ → Fin r) :
    ∃ (A : Fin n → Finset ℕ+) (col : Fin r),
      (∀ i, (A i).card = (k : ℕ)) ∧
      ∀ (a : Fin n → ℕ+), (∀ i, a i ∈ A i) →
        ∀ ops : Fin (n - 1) → Bool,
          c (rightAssocEval (n - 1) (fun i ↦ a ⟨i.1, by have := n.pos; omega⟩) ops) = col := by
  have hn_eq : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel n.pos
  obtain ⟨S, hS, col, hScol⟩ :=
    ((isRamseyOn_def _).mp (thmMain.1 (iteratedTreeFamily_inTreeClass k ((n : ℕ) - 1)))) r hr c
  obtain ⟨A', hA'card, hA'mem⟩ := iteratedTreeFamily_contains_rightAssoc k ((n : ℕ) - 1) hS
  let A : Fin n → Finset ℕ+ := fun i ↦ A' ⟨i.1, by omega⟩
  refine ⟨A, col, fun i ↦ hA'card ⟨i.1, by omega⟩, fun a ha ops ↦ ?_⟩
  have hmem := hA'mem (fun i ↦ a ⟨i.1, by omega⟩) (fun i ↦ ha ⟨i.1, by omega⟩) ops
  exact hScol _ hmem

/-- Geometric progression Rado system `(z, z y, ..., z y^k, y)` in multiplicative form via
additive equations `u_i + u_{k+1} - u_{i+1} = 0` (`0 ≤ i < k`). -/
def geomProgRadoSystem (k : ℕ+) : RadoSystem where
  rows := (k : ℕ)
  cols := (k : ℕ) + 2
  colsNonempty := ⟨0⟩
  mat := Matrix.of fun i j ↦
    if j.1 = (k : ℕ) + 1 then 1
    else if j.1 = i.1 then 1
    else if j.1 = i.1 + 1 then -1
    else 0
  colsCond := by
    classical
    rw [Matrix.satisfiesColumnsCondition_iff_head_zero_and_tail_span]
    let B₀ : Finset (Fin ((k : ℕ) + 2)) := Finset.univ.filter fun j ↦ j.1 ≤ (k : ℕ)
    let jLast : Fin ((k : ℕ) + 2) := ⟨(k : ℕ) + 1, by omega⟩
    let B : Fin 2 → Finset (Fin ((k : ℕ) + 2)) := ![B₀, {jLast}]
    have h0_mem : (0 : Fin ((k : ℕ) + 2)) ∈ B₀ := by
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, Fin.val_zero, true_and]
      exact Nat.zero_le _
    refine ⟨1, B, Fin.cases ⟨0, h0_mem⟩ fun _ ↦ ⟨jLast, by simp [B]⟩, ?_, ?_, ?_, ?_⟩
    · intro s₁ s₂ hs j hj₁ hj₂
      fin_cases s₁ <;> fin_cases s₂
      · exact absurd rfl hs
      · change j ∈ B₀ at hj₁
        change j ∈ ({jLast} : Finset (Fin ((k : ℕ) + 2))) at hj₂
        simp only [B₀, jLast, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff] at hj₁ hj₂
        omega
      · change j ∈ ({jLast} : Finset (Fin ((k : ℕ) + 2))) at hj₁
        change j ∈ B₀ at hj₂
        simp only [B₀, jLast, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff] at hj₁ hj₂
        omega
      · exact absurd rfl hs
    · intro j
      by_cases hj : j.1 ≤ (k : ℕ)
      · exact ⟨0, by simp [B, B₀, hj]⟩
      · refine ⟨1, ?_⟩
        change j ∈ ({jLast} : Finset (Fin ((k : ℕ) + 2)))
        exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [jLast]; omega))
    · ext i
      change (∑ j ∈ B₀, ((Matrix.of fun (r : Fin (k : ℕ)) (c : Fin ((k : ℕ) + 2)) ↦
          if c.1 = (k : ℕ) + 1 then (1 : ℤ) else if c.1 = r.1 then 1
          else if c.1 = r.1 + 1 then -1 else 0).map (Int.cast : ℤ → ℚ)).col j) i = 0
      rw [Finset.sum_apply]
      let j₁ : Fin ((k : ℕ) + 2) := ⟨i.1, by have := i.isLt; omega⟩
      let j₂ : Fin ((k : ℕ) + 2) := ⟨i.1 + 1, by have := i.isLt; omega⟩
      have hj₁ : j₁ ∈ B₀ := by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt.le
      have hj₂ : j₂ ∈ B₀ := by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.succ_le_of_lt i.isLt
      have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
      have hterm : ∀ j ∈ B₀, j ≠ j₁ → j ≠ j₂ →
          ((Matrix.of fun (r : Fin (k : ℕ)) (c : Fin ((k : ℕ) + 2)) ↦
            if c.1 = (k : ℕ) + 1 then (1 : ℤ) else if c.1 = r.1 then 1
            else if c.1 = r.1 + 1 then -1 else 0).map (Int.cast : ℤ → ℚ)).col j i = 0 := by
        intro j hj hn1 hn2
        have hjk : j.1 ≠ (k : ℕ) + 1 := by have := (Finset.mem_filter.mp hj).2; omega
        have hn1' : j.1 ≠ i.1 := fun h ↦ hn1 (Fin.ext h)
        have hn2' : j.1 ≠ i.1 + 1 := fun h ↦ hn2 (Fin.ext h)
        simp [hjk, hn1', hn2']
      rw [← Finset.add_sum_erase B₀ _ hj₁,
        Finset.sum_eq_single j₂ (fun j hj' hne ↦ hterm j (Finset.mem_of_mem_erase hj')
          (Finset.ne_of_mem_erase hj') hne)
          (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hj12.symm, hj₂⟩) hnot)]
      have hik : i.1 ≠ (k : ℕ) := i.isLt.ne
      simp [j₁, j₂, hik]
    · intro s
      fin_cases s
      let AQ := (Matrix.of fun (r : Fin (k : ℕ)) (c : Fin ((k : ℕ) + 2)) ↦
        if c.1 = (k : ℕ) + 1 then (1 : ℤ) else if c.1 = r.1 then 1
        else if c.1 = r.1 + 1 then -1 else 0).map (Int.cast : ℤ → ℚ)
      change (∑ j ∈ B 1, AQ.col j) ∈ Submodule.span ℚ {v | ∃ u < (1 : Fin 2), ∃ j ∈ B u, _ = v}
      have hB1_eq : (∑ j ∈ B 1, AQ.col j) = AQ.col jLast := by
        change (∑ j ∈ ({jLast} : Finset (Fin ((k : ℕ) + 2))), AQ.col j) = _
        simp
      have hcol_comb : AQ.col jLast = ∑ j ∈ B₀, (-(j.1 : ℚ)) • AQ.col j := by
        ext i
        rw [Finset.sum_apply]
        simp_rw [Pi.smul_apply, smul_eq_mul]
        let j₁ : Fin ((k : ℕ) + 2) := ⟨i.1, by have := i.isLt; omega⟩
        let j₂ : Fin ((k : ℕ) + 2) := ⟨i.1 + 1, by have := i.isLt; omega⟩
        have hj₁ : j₁ ∈ B₀ := by
          simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt.le
        have hj₂ : j₂ ∈ B₀ := by
          simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.succ_le_of_lt i.isLt
        have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]
        have hterm : ∀ j ∈ B₀, j ≠ j₁ → j ≠ j₂ → (-(j.1 : ℚ)) * AQ.col j i = 0 := by
          intro j hj hn1 hn2
          have hjk : j.1 ≠ (k : ℕ) + 1 := by have := (Finset.mem_filter.mp hj).2; omega
          have hn1' : j.1 ≠ i.1 := fun h ↦ hn1 (Fin.ext h)
          have hn2' : j.1 ≠ i.1 + 1 := fun h ↦ hn2 (Fin.ext h)
          simp [AQ, hjk, hn1', hn2']
        rw [← Finset.add_sum_erase B₀ _ hj₁,
          Finset.sum_eq_single j₂ (fun j hj' hne ↦ hterm j (Finset.mem_of_mem_erase hj')
            (Finset.ne_of_mem_erase hj') hne)
            (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hj12.symm, hj₂⟩) hnot)]
        have hik : i.1 ≠ (k : ℕ) := i.isLt.ne
        simp [AQ, jLast, j₁, j₂, hik]
      rw [hB1_eq, hcol_comb]
      exact Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, j, hj, rfl⟩)

private lemma geomProgRadoSystem_rows (k : ℕ+) : (geomProgRadoSystem k).rows = (k : ℕ) := rfl
private lemma geomProgRadoSystem_cols (k : ℕ+) : (geomProgRadoSystem k).cols = (k : ℕ) + 2 := rfl
private lemma geomProgRadoSystem_mat (k : ℕ+) (i : Fin (geomProgRadoSystem k).rows)
    (j : Fin (geomProgRadoSystem k).cols) :
    (geomProgRadoSystem k).mat i j =
      if j.1 = (k : ℕ) + 1 then 1
      else if j.1 = i.1 then 1
      else if j.1 = i.1 + 1 then -1
      else 0 := rfl

/-- **Corollary 1.5**: for every `k : ℕ+`, `{x + i * y, x * y, z * x * y ^ i : i ≤ k}` is
Ramsey over `ℕ+` (proved here for all `0 ≤ i ≤ k`, including `i : ℕ+`, `i ≤ k`). -/
theorem corArithGeom (k : ℕ+) {r : ℕ} (hr : 1 ≤ r) (c : ℕ+ → Fin r) :
    ∃ (x y z : ℕ+) (col : Fin r),
      c x = col ∧ c (x * y) = col ∧ c (z * x) = col ∧
      ∀ (i : ℕ+), i ≤ k →
        c (x + i * y) = col ∧ c (z * x * y ^ (i : ℕ)) = col := by
  classical
  let P : Finset IntZeroPoly :=
    (Finset.Icc 1 (k : ℕ)).image fun (i : ℕ) ↦ (⟨(i : ℤ) • Polynomial.X, by simp⟩ : IntZeroPoly)
  let ℬ : Set (Set ℕ+) :=
    {B : Set ℕ+ | ∃ B₀ ∈ (geomProgRadoSystem k).geomNatSet, B = (B₀ : Set ℕ+)}
  obtain ⟨X, A, col, hXinf, hA, _, hXcol, hMul, hAdd, _⟩ :=
    thmMain.2 (inTreeClass_geomRado (geomProgRadoSystem k)) 1 P hr c
  obtain ⟨x, hx⟩ := hXinf.nonempty
  rcases hA with ⟨B₀, hB₀, rfl⟩
  rw [(geomProgRadoSystem k).mem_geomNatSet_iff] at hB₀
  obtain ⟨t, _, ht, rfl⟩ := hB₀
  let z := t (Fin.cast (geomProgRadoSystem_cols k).symm 0)
  let y := t (Fin.cast (geomProgRadoSystem_cols k).symm ⟨(k : ℕ) + 1, by omega⟩)
  have hy_mem : y ∈ (Finset.univ.image t : Set ℕ+) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem t (Finset.mem_univ _))
  have ht_pow : ∀ m (hm : m ≤ (k : ℕ)),
      t (Fin.cast (geomProgRadoSystem_cols k).symm ⟨m, by omega⟩) = z * y ^ m := by
    intro m hm
    induction m with
    | zero => simp [z]
    | succ m ih =>
      have him : m < (k : ℕ) := by omega
      let i₀ : Fin (geomProgRadoSystem k).rows :=
        Fin.cast (geomProgRadoSystem_rows k).symm ⟨m, him⟩
      have hi := ht i₀
      let j₁ : Fin (geomProgRadoSystem k).cols :=
        Fin.cast (geomProgRadoSystem_cols k).symm ⟨m, by omega⟩
      let j₂ : Fin (geomProgRadoSystem k).cols :=
        Fin.cast (geomProgRadoSystem_cols k).symm ⟨m + 1, by omega⟩
      let jL : Fin (geomProgRadoSystem k).cols :=
        Fin.cast (geomProgRadoSystem_cols k).symm ⟨(k : ℕ) + 1, by omega⟩
      have hposF : (Finset.univ.filter fun j : Fin (geomProgRadoSystem k).cols ↦
          0 < (geomProgRadoSystem k).mat i₀ j) = {j₁, jL} := by
        ext j
        rw [Finset.mem_filter, geomProgRadoSystem_mat]
        have hj_lt : j.1 < (k : ℕ) + 2 := (geomProgRadoSystem_cols k) ▸ j.isLt
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        dsimp [i₀, j₁, jL]
        split_ifs <;> omega
      have hnegF : (Finset.univ.filter fun j : Fin (geomProgRadoSystem k).cols ↦
          (geomProgRadoSystem k).mat i₀ j < 0) = {j₂} := by
        ext j
        rw [Finset.mem_filter, geomProgRadoSystem_mat]
        have hj_lt : j.1 < (k : ℕ) + 2 := (geomProgRadoSystem_cols k) ▸ j.isLt
        simp only [Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp [i₀, j₂]
        split_ifs <;> omega
      have hj1L : j₁ ≠ jL := by simp [j₁, jL, Fin.ext_iff]; omega
      rw [hposF, hnegF, Finset.prod_pair hj1L, Finset.prod_singleton] at hi
      have hm1 : (geomProgRadoSystem k).mat i₀ j₁ = 1 := by
        rw [geomProgRadoSystem_mat]
        simp [j₁, i₀, show m ≠ (k : ℕ) + 1 by omega]
      have hmL : (geomProgRadoSystem k).mat i₀ jL = 1 := by
        rw [geomProgRadoSystem_mat]
        simp [jL]
      have hm2 : (geomProgRadoSystem k).mat i₀ j₂ = -1 := by
        rw [geomProgRadoSystem_mat]
        have hik : m ≠ (k : ℕ) := him.ne
        simp [j₂, i₀, hik]
      rw [hm1, hmL, hm2] at hi
      have hstep : t j₁ * y = t j₂ := by simpa [y, jL] using hi
      rw [← hstep, ih (by omega), pow_succ, mul_assoc]
  refine ⟨x, y, z, col, hXcol x hx, hMul x hx y hy_mem, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
  · have hz_mem : z ∈ (Finset.univ.image t : Set ℕ+) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem t (Finset.mem_univ _))
    rw [mul_comm z x]
    exact hMul x hx z hz_mem
  · let pᵢ : IntZeroPoly := ⟨((i : ℕ) : ℤ) • Polynomial.X, by simp⟩
    have hpᵢ : pᵢ ∈ P :=
      Finset.mem_image.mpr ⟨(i : ℕ), Finset.mem_Icc.mpr ⟨i.pos, (hi : (i : ℕ) ≤ (k : ℕ))⟩, rfl⟩
    obtain ⟨w, hwEq, hwc⟩ := hAdd x hx y hy_mem pᵢ hpᵢ
    have hsum : w = x + i * y := PNat.coe_injective (by
      rw [PNat.add_coe, PNat.mul_coe]
      have hZ : ((w : ℕ) : ℤ) = (((x : ℕ) + (i : ℕ) * (y : ℕ) : ℕ) : ℤ) := by
        simpa [pᵢ] using hwEq
      exact Int.ofNat.inj hZ)
    exact hsum ▸ hwc
  · have hzy_mem : z * y ^ (i : ℕ) ∈ (Finset.univ.image t : Set ℕ+) := by
      rw [← ht_pow (i : ℕ) (hi : (i : ℕ) ≤ (k : ℕ))]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem t (Finset.mem_univ _))
    have hmul : z * x * y ^ (i : ℕ) = x * (z * y ^ (i : ℕ)) := by ring
    exact hmul ▸ hMul x hx _ hzy_mem

/-! ### 3. Section 1 and Section 5 Open Problems -/

/-- **Question 1 (`double vdw`)**: is `{x + i*y, x*y^i : 1 ≤ i ≤ k}` Ramsey over `ℕ+` for every
`k : ℕ+`? -/
def DoubleVanDerWaerdenQuestion : Prop :=
  ∀ (k : ℕ+) {r : ℕ}, 1 ≤ r → ∀ c : ℕ+ → Fin r,
    ∃ (x y : ℕ+) (col : Fin r), ∀ i : ℕ+, i ≤ k →
      c (x + i * y) = col ∧ c (x * y ^ (i : ℕ)) = col

/-- **Question 2** (Section 5): does every finite coloring of `ℚ` contain a monochromatic set
of the form `FS(a, b, c) ∪ FP(a, b, c) ∪ (a + FP(b, c)) ∪ (a * FS(b, c))` for nonzero pairwise
distinct `a, b, c : ℚ`? -/
def RationalsFSFPQuestion : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ c : ℚ → Fin r,
    ∃ (a b c' : ℚ) (col : Fin r),
      a ≠ 0 ∧ b ≠ 0 ∧ c' ≠ 0 ∧ a ≠ b ∧ a ≠ c' ∧ b ≠ c' ∧
      (∀ s : Finset (Fin 3), s.Nonempty →
        c (∑ i ∈ s, ![a, b, c'] i) = col ∧ c (∏ i ∈ s, ![a, b, c'] i) = col) ∧
      (∀ t : Finset (Fin 2), t.Nonempty →
        c (a + ∏ i ∈ t, ![b, c'] i) = col ∧ c (a * ∑ i ∈ t, ![b, c'] i) = col)

/-- **Question 3** (Section 5): does every finite coloring of `ℚ` contain a monochromatic set
of the form `(a + FS(b, c)) ∪ (a * FS(b, c)) ∪ (a + FP(b, c)) ∪ (a * FP(b, c))` for nonzero
`a, b, c : ℚ` with `b ≠ c`? -/
def RationalsShiftFSFPQuestion : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ c : ℚ → Fin r,
    ∃ (a b c' : ℚ) (col : Fin r),
      a ≠ 0 ∧ b ≠ 0 ∧ c' ≠ 0 ∧ b ≠ c' ∧
      ∀ t : Finset (Fin 2), t.Nonempty →
        c (a + ∑ i ∈ t, ![b, c'] i) = col ∧
        c (a * ∑ i ∈ t, ![b, c'] i) = col ∧
        c (a + ∏ i ∈ t, ![b, c'] i) = col ∧
        c (a * ∏ i ∈ t, ![b, c'] i) = col

/-- **Question 4** (Section 5): does every finite coloring of `ℕ+` contain `a, b, c, d : ℕ+` such
that `{(a ∘₁ b) ∘₂ (c ∘₃ d) : ∘ᵢ ∈ {+, *}}` is monochromatic? -/
def BalancedBracketingQuestion : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ c : ℕ+ → Fin r,
    ∃ (a b c' d : ℕ+) (col : Fin r), ∀ op₁ op₂ op₃ : Bool,
      let applyOp : Bool → ℕ+ → ℕ+ → ℕ+ := fun op u v ↦ if op then u * v else u + v
      c (applyOp op₂ (applyOp op₁ a b) (applyOp op₃ c' d)) = col

/-! ### 4. Counterexamples and Joint Non-Vacuity Witnesses -/

/-- Counterexample to the literal `Theorem 1.2 (2)` statement (`main_formatted.tex`, Theorem 1.2)
without `p(0) = 0`:
for the constant polynomial `p(X) = 1`, `k = 1`, and the trivial 1-variable Rado family, the
2-coloring of `ℕ+` by parity omits `{x, x * a, x + 1}`. -/
theorem not_thmMain_literal_const_one :
    let trivialRado : RadoSystem :=
      { rows := 0
        cols := 1
        colsNonempty := ⟨0⟩
        mat := 0
        colsCond := by
          rw [Matrix.satisfiesColumnsCondition_iff_head_zero_and_tail_span]
          refine ⟨0, fun _ ↦ {0}, fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩,
            fun s₁ s₂ h _ _ _ ↦ absurd (Fin.ext (by omega)) h,
            fun j ↦ ⟨0, Finset.mem_singleton.mpr (Subsingleton.elim j 0)⟩,
            by ext i; exact Fin.elim0 i, fun s ↦ Fin.elim0 s⟩ }
    let ℬ : Set (Set ℕ+) := {B : Set ℕ+ | ∃ B₀ ∈ trivialRado.linearNatSet, B = (B₀ : Set ℕ+)}
    let c : ℕ+ → Fin 2 := fun n ↦ ⟨(n : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
    ¬ ∃ (X : Finset ℕ+) (A : Set ℕ+) (col : Fin 2),
      X.card = 1 ∧ A ∈ ℬ ∧
      (∀ x ∈ X, c x = col) ∧
      (∀ x ∈ X, ∀ a ∈ A, c (x * a) = col) ∧
      (∀ x ∈ X, ∀ a ∈ A, ∃ y : ℕ+, (y : ℤ) = (x : ℤ) + (Polynomial.C (1 : ℤ)).eval (a : ℤ) ∧
        c y = col) := by
  intro trivialRado ℬ c ⟨X, A, col, hXcard, _, hXc, _, hXadd⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (hXcard ▸ Nat.one_pos)
  obtain ⟨a, ha⟩ : A.Nonempty := by
    obtain ⟨B₀, hB₀, rfl⟩ := ‹A ∈ ℬ›
    rw [trivialRado.mem_linearNatSet_iff] at hB₀
    obtain ⟨v, _, rfl⟩ := hB₀
    exact ⟨v 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ 0))⟩
  obtain ⟨y, hyEq, hyc⟩ := hXadd x hx a ha
  have hy_nat : (y : ℕ) = (x : ℕ) + 1 := by
    simp only [Polynomial.eval_C] at hyEq
    omega
  have h1 := congrArg Fin.val ((hXc x hx).trans hyc.symm)
  simp only [c, hy_nat] at h1
  omega

/-- Mixed piecewise syndeticity (additive syndeticity paired with multiplicative thickness,
matching the earlier preprint formulation corrected in `main_formatted.tex` Definition 2.2). -/
def IsLiteralMixedPiecewiseSyndetic {n : ℕ} (A : Set (PolySpace n)) : Prop :=
  ∃ S T : Set (PolySpace n), Set.IsAddSyndeticSet S ∧ Set.IsThickSet T ∧ S ∩ T ⊆ A

/-- Under the mixed additive-syndetic / multiplicative-thick definition, `∅ ⊆ PolySpace 0` is
piecewise syndetic
(via odd positive integers, which are additively syndetic, and even positive integers, which are
multiplicatively thick), falsifying infinitude and Lemma 2.3. -/
theorem exists_empty_isLiteralMixedPiecewiseSyndetic :
    IsLiteralMixedPiecewiseSyndetic (∅ : Set (PolySpace 0)) := by
  classical
  let S : Set (PolySpace 0) := {a | (polySpaceZeroEquiv.symm a : ℕ) % 2 = 1}
  let T : Set (PolySpace 0) := {a | (polySpaceZeroEquiv.symm a : ℕ) % 2 = 0}
  refine ⟨S, T, ?_, ?_, ?_⟩
  · rw [Set.isAddSyndeticSet_iff]
    refine ⟨{polySpaceZeroEquiv 1, polySpaceZeroEquiv 2}, fun s ↦ ?_⟩
    by_cases hs : (polySpaceZeroEquiv.symm s : ℕ) % 2 = 0
    · refine ⟨polySpaceZeroEquiv 1, Finset.mem_insert_self _ _, ?_⟩
      have heq : polySpaceZeroEquiv.symm (polySpaceZeroEquiv 1 + s) =
          1 + polySpaceZeroEquiv.symm s := by
        apply polySpaceZeroEquiv.injective; simp [polySpaceZeroEquiv_add]
      simp only [S, Set.mem_ofPred_eq, heq, PNat.add_coe, PNat.one_coe]
      omega
    · refine ⟨polySpaceZeroEquiv 2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      have heq : polySpaceZeroEquiv.symm (polySpaceZeroEquiv 2 + s) =
          2 + polySpaceZeroEquiv.symm s := by
        apply polySpaceZeroEquiv.injective; simp [polySpaceZeroEquiv_add]
      simp only [S, Set.mem_ofPred_eq, heq, PNat.add_coe]
      change (2 + (polySpaceZeroEquiv.symm s : ℕ)) % 2 = 1
      omega
  · rw [Set.isThickSet_iff]
    refine fun F ↦ ⟨polySpaceZeroEquiv 2, fun t _ ↦ ?_⟩
    have heq : polySpaceZeroEquiv.symm (t * polySpaceZeroEquiv 2) =
        polySpaceZeroEquiv.symm t * 2 := by
      apply polySpaceZeroEquiv.injective; simp [polySpaceZeroEquiv_mul]
    simp only [T, Set.mem_ofPred_eq, heq, PNat.mul_coe]
    change ((polySpaceZeroEquiv.symm t : ℕ) * 2) % 2 = 0
    omega
  · intro a ⟨hS, hT⟩
    simp only [S, T, Set.mem_ofPred_eq] at hS hT
    omega

/-- Under the multiplicative thickness definition, the set
`T = ⋃ m ≥ 1, {(m!)^2 * j | 1 ≤ j ≤ m}` is infinite and multiplicatively thick (hence piecewise
syndetic in `PolySpace 0` via `S = Set.univ`), yet `T ∩ Set.leftAddPreimageSet d T` is finite
for every `d : PolySpace 0`. -/
theorem exists_mulThick_poly_shift_finite :
    ∃ T : Set (PolySpace 0),
      T.Infinite ∧
      Set.IsThickSet T ∧
      IsLiteralMixedPiecewiseSyndetic T ∧
      ∀ d : PolySpace 0, (T ∩ Set.leftAddPreimageSet d T).Finite := by
  classical
  let T_nat : Set ℕ+ :=
    {n : ℕ+ | ∃ m j : ℕ, 1 ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧ (n : ℕ) = (Nat.factorial m ^ 2) * j}
  let T : Set (PolySpace 0) := polySpaceZeroEquiv '' T_nat
  have hT_inf : T.Infinite := by
    have hsub : Set.range (fun m : ℕ ↦ polySpaceZeroEquiv
        ⟨(Nat.factorial (m + 2) ^ 2) * 1,
          mul_pos (pow_pos (Nat.factorial_pos _) 2) Nat.one_pos⟩) ⊆ T := by
      rintro _ ⟨m, rfl⟩
      exact ⟨_, ⟨m + 2, 1, by omega, le_rfl, by omega, rfl⟩, rfl⟩
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun m₁ m₂ h ↦ ?_)
    have h1 := congrArg PNat.val (polySpaceZeroEquiv.injective h)
    simp only [PNat.mk_coe, mul_one] at h1
    have hfac : Nat.factorial (m₁ + 2) = Nat.factorial (m₂ + 2) :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) h1
    have h2 : m₁ + 2 = m₂ + 2 := (Nat.factorial_inj (by omega)).mp hfac
    omega
  have hT_thick : Set.IsThickSet T := by
    rw [Set.isThickSet_iff]
    intro F
    let m : ℕ := max 1 (F.sup fun f ↦ (polySpaceZeroEquiv.symm f : ℕ))
    have hm1 : 1 ≤ m := le_max_left _ _
    let s_nat : ℕ+ := ⟨Nat.factorial m ^ 2, pow_pos (Nat.factorial_pos m) 2⟩
    let s : PolySpace 0 := polySpaceZeroEquiv s_nat
    refine ⟨s, fun t htF ↦ ?_⟩
    let j : ℕ := (polySpaceZeroEquiv.symm t : ℕ)
    have hj1 : 1 ≤ j := (polySpaceZeroEquiv.symm t).pos
    have hjm : j ≤ m := le_trans (Finset.le_sup (f := fun f ↦ (polySpaceZeroEquiv.symm f : ℕ)) htF)
      (le_max_right _ _)
    let y : ℕ+ := ⟨Nat.factorial m ^ 2 * j, mul_pos (pow_pos (Nat.factorial_pos m) 2) hj1⟩
    have hyT : y ∈ T_nat := ⟨m, j, hm1, hj1, hjm, rfl⟩
    have heq : t * s = polySpaceZeroEquiv y := by
      have ht_eq : t = polySpaceZeroEquiv (polySpaceZeroEquiv.symm t) :=
        (polySpaceZeroEquiv.apply_symm_apply t).symm
      calc t * s = polySpaceZeroEquiv (polySpaceZeroEquiv.symm t) * s := by rw [← ht_eq]
        _ = polySpaceZeroEquiv (polySpaceZeroEquiv.symm t * s_nat) :=
          (polySpaceZeroEquiv_mul _ _).symm
        _ = polySpaceZeroEquiv y := congrArg polySpaceZeroEquiv (PNat.coe_injective (by
          rw [PNat.mul_coe]
          simp only [s_nat, PNat.mk_coe, y, j]
          ring))
    exact ⟨y, hyT, heq.symm⟩
  refine ⟨T, hT_inf, hT_thick, ⟨Set.univ, T, Set.isAddSyndeticSet_univ, hT_thick,
    fun _ hx ↦ hx.2⟩, fun d ↦ ?_⟩
  let D : ℕ := (polySpaceZeroEquiv.symm d : ℕ)
  have hD_pos : 1 ≤ D := (polySpaceZeroEquiv.symm d).pos
  have hbound : ∀ x ∈ T ∩ Set.leftAddPreimageSet d T,
      (polySpaceZeroEquiv.symm x : ℕ) ≤ Nat.factorial D ^ 2 * D := by
    rintro x ⟨⟨nx, ⟨m₁, j₁, hm₁, hj₁, hj₁m, hnx⟩, rfl⟩, hxAdd⟩
    rw [Set.mem_leftAddPreimageSet_iff] at hxAdd
    rcases hxAdd with ⟨ny, ⟨m₂, j₂, hm₂, hj₂, hj₂m, hny⟩, hyEq⟩
    have hy_nat : (ny : ℕ) = D + (nx : ℕ) := by
      have h1 := congrArg (fun z ↦ (polySpaceZeroEquiv.symm z : ℕ)) hyEq
      have hd_eq : d = polySpaceZeroEquiv (polySpaceZeroEquiv.symm d) :=
        (polySpaceZeroEquiv.apply_symm_apply d).symm
      have hsum : d + polySpaceZeroEquiv nx =
          polySpaceZeroEquiv (polySpaceZeroEquiv.symm d + nx) := by
        calc d + polySpaceZeroEquiv nx
            = polySpaceZeroEquiv (polySpaceZeroEquiv.symm d) + polySpaceZeroEquiv nx := by
                nth_rw 1 [hd_eq]
          _ = polySpaceZeroEquiv (polySpaceZeroEquiv.symm d + nx) :=
                (polySpaceZeroEquiv_add _ _).symm
      rw [hsum, polySpaceZeroEquiv.symm_apply_apply, polySpaceZeroEquiv.symm_apply_apply,
        PNat.add_coe] at h1
      exact h1
    have hlt : (nx : ℕ) < (ny : ℕ) := by omega
    have hm12 : m₁ ≤ m₂ := by
      by_contra hltm
      have hm21 : m₂ + 1 ≤ m₁ := by omega
      have hpow_le : Nat.factorial (m₂ + 1) ^ 2 ≤ Nat.factorial m₁ ^ 2 :=
        Nat.pow_le_pow_left (Nat.factorial_le hm21) 2
      have hstep : Nat.factorial m₂ ^ 2 * j₂ < Nat.factorial (m₂ + 1) ^ 2 := by
        have h1 : Nat.factorial m₂ ^ 2 * j₂ ≤ Nat.factorial m₂ ^ 2 * m₂ :=
          Nat.mul_le_mul_left _ hj₂m
        have h2 : Nat.factorial (m₂ + 1) ^ 2 = Nat.factorial m₂ ^ 2 * (m₂ + 1) ^ 2 := by
          rw [Nat.factorial_succ, mul_pow]; ring
        have h3 : m₂ < (m₂ + 1) ^ 2 := by nlinarith
        nlinarith [pow_pos (Nat.factorial_pos m₂) 2]
      have h4 : Nat.factorial (m₂ + 1) ^ 2 ≤ Nat.factorial m₁ ^ 2 * j₁ :=
        le_trans hpow_le (Nat.le_mul_of_pos_right _ hj₁)
      omega
    have hdiff_ge : Nat.factorial m₁ ^ 2 ≤ D := by
      by_cases heqm : m₁ = m₂
      · subst heqm
        have hjlt : j₁ < j₂ := by
          by_contra hjge
          have : Nat.factorial m₁ ^ 2 * j₂ ≤ Nat.factorial m₁ ^ 2 * j₁ :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hjdiff : j₁ + 1 ≤ j₂ := hjlt
        have hmul : Nat.factorial m₁ ^ 2 * (j₁ + 1) ≤ Nat.factorial m₁ ^ 2 * j₂ :=
          Nat.mul_le_mul_left _ hjdiff
        rw [mul_add, mul_one] at hmul
        omega
      · have hm1_lt : m₁ + 1 ≤ m₂ := by omega
        have hpow1 : Nat.factorial (m₁ + 1) ^ 2 ≤ Nat.factorial m₂ ^ 2 :=
          Nat.pow_le_pow_left (Nat.factorial_le hm1_lt) 2
        have hpow2 : Nat.factorial (m₁ + 1) ^ 2 ≤ Nat.factorial m₂ ^ 2 * j₂ :=
          le_trans hpow1 (Nat.le_mul_of_pos_right _ hj₂)
        have hgap : Nat.factorial m₁ ^ 2 * j₁ + Nat.factorial m₁ ^ 2 ≤
            Nat.factorial (m₁ + 1) ^ 2 := by
          have h1 : Nat.factorial m₁ ^ 2 * j₁ ≤ Nat.factorial m₁ ^ 2 * m₁ :=
            Nat.mul_le_mul_left _ hj₁m
          have h2 : Nat.factorial (m₁ + 1) ^ 2 = Nat.factorial m₁ ^ 2 * (m₁ + 1) ^ 2 := by
            rw [Nat.factorial_succ, mul_pow]; ring
          have h3 : m₁ + 1 ≤ (m₁ + 1) ^ 2 := Nat.le_self_pow (by decide) _
          nlinarith [pow_pos (Nat.factorial_pos m₁) 2]
        omega
    have hm1_le_D : m₁ ≤ D := by
      have hself : m₁ ≤ Nat.factorial m₁ := Nat.self_le_factorial m₁
      have hpow : Nat.factorial m₁ ≤ Nat.factorial m₁ ^ 2 := Nat.le_self_pow (by decide) _
      omega
    have hfac_le : Nat.factorial m₁ ^ 2 ≤ Nat.factorial D ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le hm1_le_D) 2
    have hmul_le : Nat.factorial m₁ ^ 2 * j₁ ≤ Nat.factorial D ^ 2 * D :=
      Nat.mul_le_mul hfac_le (le_trans hj₁m hm1_le_D)
    simpa [hnx] using hmul_le
  have hsub : T ∩ Set.leftAddPreimageSet d T ⊆
      ((Finset.Icc 1 (Nat.factorial D ^ 2 * D)).image fun n ↦
        polySpaceZeroEquiv ⟨max 1 n, Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 n)⟩ :
          Set (PolySpace 0)) := by
    intro x hx
    have hbd := hbound x hx
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(polySpaceZeroEquiv.symm x : ℕ), Finset.mem_Icc.mpr ⟨(polySpaceZeroEquiv.symm x).pos, hbd⟩,
        ?_⟩)
    have hxpos : 1 ≤ (polySpaceZeroEquiv.symm x : ℕ) := (polySpaceZeroEquiv.symm x).pos
    have hmk : (⟨max 1 (polySpaceZeroEquiv.symm x : ℕ),
        Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)⟩ : ℕ+) =
        polySpaceZeroEquiv.symm x := PNat.coe_injective (Nat.max_eq_right hxpos)
    rw [hmk, polySpaceZeroEquiv.apply_symm_apply]
  exact (Finset.finite_toSet _).subset hsub

/-- Joint non-vacuity witness showing that `InTreeClass` is inhabited by a genuine nonlinear
composite family of Schur and geometric progressions over `ℕ+`. -/
theorem exists_nontrivial_inTreeClass_witness :
    ∃ ℬ : Set (Set ℕ+), InTreeClass ℬ ∧ ℬ.Nonempty ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ c : ℕ+ → Fin r, ∃ B ∈ ℬ, ∃ col : Fin r, ∀ x ∈ B, c x = col := by
  let S_schur : RadoSystem :=
    { rows := 1
      cols := 3
      colsNonempty := ⟨0⟩
      mat := Matrix.of ![![(1 : ℤ), 1, -1]]
      colsCond := by
        rw [Matrix.satisfiesColumnsCondition_iff_head_zero_and_tail_span]
        let B : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1}]
        refine ⟨1, B, fun s ↦ by fin_cases s <;> decide, ?_,
          fun j ↦ by fin_cases j; exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], ?_, ?_⟩
        · intro s₁ s₂ hs j hj₁ hj₂
          fin_cases s₁ <;> fin_cases s₂ <;>
            first | exact hs rfl | (revert hj₁ hj₂; fin_cases j <;> decide)
        · ext i
          fin_cases i
          change (∑ j ∈ ({0, 2} : Finset (Fin 3)),
            ((Matrix.of ![![(1 : ℤ), 1, -1]]).map (Int.cast : ℤ → ℚ)).col j) 0 = 0
          rw [Finset.sum_apply, Finset.sum_pair (by decide)]
          norm_num [Matrix.col]
        · intro s
          have hs : s.succ = (1 : Fin 2) := by fin_cases s; rfl
          rw [hs]
          let M : Matrix (Fin 1) (Fin 3) ℚ :=
            (Matrix.of ![![(1 : ℤ), 1, -1]]).map (Int.cast : ℤ → ℚ)
          have hmem : M.col 0 ∈ Submodule.span ℚ
              {v : Fin 1 → ℚ | ∃ u : Fin 2, u < (1 : Fin 2) ∧ ∃ j ∈ B u, M.col j = v} :=
            Submodule.subset_span ⟨0, by decide, 0, by decide, rfl⟩
          have heq : ∑ j ∈ B 1, M.col j = M.col 0 := by
            ext i
            fin_cases i
            change (∑ j ∈ ({1} : Finset (Fin 3)), M.col j) 0 = M.col 0 0
            rw [Finset.sum_apply, Finset.sum_singleton]
            norm_num [M, Matrix.col]
          rwa [heq] }
  let ℬ₀ : Set (Set ℕ+) := {B : Set ℕ+ | ∃ B₀ ∈ S_schur.geomNatSet, B = (B₀ : Set ℕ+)}
  let P : Finset IntZeroPoly := {⟨Polynomial.X, by simp⟩, ⟨Polynomial.X ^ 2, by simp⟩}
  let ℬ : Set (Set ℕ+) := composeNatFamily 2 P ℬ₀
  have hℬ : InTreeClass ℬ := inTreeClass_step (inTreeClass_geomRado S_schur) 2 P
  obtain ⟨B, hB, _, _⟩ := (isRamseyOn_def _).mp (thmMain.1 hℬ) 1 le_rfl (fun _ ↦ 0)
  exact ⟨ℬ, hℬ, ⟨B, hB⟩, fun {r} hr c ↦ (isRamseyOn_def _).mp (thmMain.1 hℬ) r hr c⟩

/-- The degenerate singleton `{1}` does not belong to `S.geomNatSet` for any `RadoSystem`. -/
theorem not_singleton_one_mem_geomNatSet (S : RadoSystem) :
    ({(1 : ℕ+)} : Finset ℕ+) ∉ S.geomNatSet := by
  intro h
  rw [S.mem_geomNatSet_iff] at h
  obtain ⟨x, hx_gt, _, hxEq⟩ := h
  obtain ⟨j₀⟩ := S.colsNonempty
  have hmem : x j₀ ∈ ({(1 : ℕ+)} : Finset ℕ+) := by
    rw [hxEq]
    exact Finset.mem_image_of_mem x (Finset.mem_univ j₀)
  rw [Finset.mem_singleton] at hmem
  have h1 : (1 : ℕ+) < x j₀ := hx_gt j₀
  rw [hmem] at h1
  exact lt_irrefl (1 : ℕ+) h1

/-- The multiplicative identity singleton `{polySpaceZeroEquiv 1}` does not belong to
`S.geomPolySet 0` for any `RadoSystem`. -/
theorem not_singleton_one_mem_geomPolySet_zero (S : RadoSystem) :
    ({polySpaceZeroEquiv (1 : ℕ+)} : Finset (PolySpace 0)) ∉ S.geomPolySet 0 := by
  intro h
  rw [S.geomPolySet_zero_iff] at h
  have himg : ({polySpaceZeroEquiv (1 : ℕ+)} : Finset (PolySpace 0)).image
      polySpaceZeroEquiv.symm = {(1 : ℕ+)} := by
    simp
  rw [himg] at h
  exact not_singleton_one_mem_geomNatSet S h

end

end

end Papers.arxiv_2210_14311
