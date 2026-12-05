module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15384.LowDimensionsCriteria

/-!
# Normal Forms of 3-Dimensional Proper Symmetries

This module develops the `GL₃(ℤ)` normal form reduction for proper symmetries of algebraic
2-dimensional continued fractions `CF(l₁, l₂, l₃) ∈ 𝔘₂`, used to establish Proposition 3 of I.
A. Tlyustangelov, *Proper symmetries of 3-dimensional continued
fractions* (`arXiv:2205.15384v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.sym3Zero`, `Papers.arxiv_2205_15384.sym3One`: canonical order-3
  `GL₃(ℤ)` representatives with trace `0` and `1` on the cyclic shift of `(1, x, y)`.
* `Papers.arxiv_2205_15384.perm_fin3_cycle_of_proper`: every proper symmetry in dimension `3`
  induces a 3-cycle on `{l₀, l₁, l₂}`.
* `Papers.arxiv_2205_15384.three_dim_trace_det_and_order_of_proper`: `tr G = 0`, `det G = 1`,
  and `G ^ 3 = 1` for every 3-dimensional proper symmetry `G`.
* `Papers.arxiv_2205_15384.exists_normal_form_order3_three`: every `G ∈ GL₃(ℤ)` with
  `G ^ 3 = 1`, `tr G = 0`, `det G = 1` is `GL₃(ℤ)`-conjugate to `sym3Zero` or `sym3One`.

## Source correspondence

* Section 1, Proposition 3, normal-form reduction step.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

private theorem gl_ext {n : ℕ} {A B : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (h : A.1 = B.1) : A = B :=
  Units.ext h

@[simp]
private theorem gl_mul_val {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (A * B).1 = A.1 * B.1 := rfl

@[simp]
private theorem gl_one_val {n : ℕ} :
    (1 : Matrix.GeneralLinearGroup (Fin n) ℤ).1 = 1 := rfl

@[simp]
private theorem glOfIntInv_inv_val {n : ℕ} (M M_inv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * M_inv = 1) (h2 : M_inv * M = 1) :
    ((glOfIntInv M M_inv h1 h2)⁻¹).1 = M_inv := rfl

private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- Canonical `GL₃(ℤ)` representative sending `(1, x, y) ↦ (1, y, -x - y)`. -/
def sym3Zero : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv ![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]]
    ![![1, 0, 0], ![0, -1, -1], ![0, 1, 0]] (by decide) (by decide)

/-- Canonical `GL₃(ℤ)` representative sending `(1, x, y) ↦ (1, y, 1 - x - y)`. -/
def sym3One : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv ![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]]
    ![![1, 0, 0], ![1, -1, -1], ![0, 1, 0]] (by decide) (by decide)

/-- Underlying matrix of `sym3Zero`. -/
@[simp, grind =]
theorem sym3Zero_val :
    sym3Zero.1 = ![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] := by rfl

/-- Underlying matrix of `sym3One`. -/
@[simp, grind =]
theorem sym3One_val :
    sym3One.1 = ![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] := by rfl

/-- Action of `sym3Zero` on `(1, x, y)`. -/
theorem sym3Zero_mulVec (x y : ℝ) :
    glLinearEquiv sym3Zero (![1, x, y] : Fin 3 → ℝ) = ![1, y, -x - y] := by
  ext i
  rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sym3Zero_val]
  fin_cases i
  · change ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℝ) * y = 1
    norm_num
  · change ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 2 : ℝ) * y = y
    norm_num
  · change ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![0, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ℝ) * y = -x - y
    norm_num; ring

/-- Action of `sym3One` on `(1, x, y)`. -/
theorem sym3One_mulVec (x y : ℝ) :
    glLinearEquiv sym3One (![1, x, y] : Fin 3 → ℝ) = ![1, y, 1 - x - y] := by
  ext i
  rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sym3One_val]
  fin_cases i
  · change ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℝ) * y = 1
    norm_num
  · change ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 1 2 : ℝ) * y = y
    norm_num
  · change ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 0 : ℝ) * 1 +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 1 : ℝ) * x +
      ((![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] :
        Matrix (Fin 3) (Fin 3) ℤ) 2 2 : ℝ) * y = 1 - x - y
    norm_num; ring

private theorem perm_fin3_order_two_or_three (σ : Equiv.Perm (Fin 3)) (hσ : σ ≠ 1) :
    (∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ a = b ∧ σ b = c ∧ σ c = a) ∨
    (∃ f a b : Fin 3, f ≠ a ∧ f ≠ b ∧ a ≠ b ∧ σ f = f ∧ σ a = b ∧ σ b = a) := by
  have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k; fin_cases k <;> simp
  have hinj01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hinj02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hinj12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases hfin (σ 0) with h0 | h0 | h0 <;>
    rcases hfin (σ 1) with h1 | h1 | h1 <;>
    rcases hfin (σ 2) with h2 | h2 | h2
  all_goals
    try (exfalso; exact hinj01 (h0.trans h1.symm))
    try (exfalso; exact hinj02 (h0.trans h2.symm))
    try (exfalso; exact hinj12 (h1.trans h2.symm))
  · exfalso; apply hσ; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · right; exact ⟨2, 0, 1, by decide, by decide, by decide, h2, h0, h1⟩
  · left; exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1, h2⟩
  · left; exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2, h1⟩
  · right; exact ⟨1, 0, 2, by decide, by decide, by decide, h1, h0, h2⟩

/-- Every proper symmetry of an algebraic 2-dimensional continued fraction permutes the three
eigenspace lines as a 3-cycle. -/
theorem perm_fin3_cycle_of_proper {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hG : IsProperSymmetry hl G) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      permOfSym hl ⟨G, hG.1.1⟩ a = b ∧
      permOfSym hl ⟨G, hG.1.1⟩ b = c ∧
      permOfSym hl ⟨G, hG.1.1⟩ c = a := by
  have hperm_ne : permOfSym hl ⟨G, hG.1.1⟩ ≠ 1 := fun h1 ↦ hG.1.2 ⟨hG.1.1, h1⟩
  rcases perm_fin3_order_two_or_three (permOfSym hl ⟨G, hG.1.1⟩) hperm_ne with
    hcyc | ⟨f, a, b, hfa, hfb, hab, hsf, hsa, hsb⟩
  · exact hcyc
  · exfalso
    rcases hG with ⟨⟨hG_sym, _⟩, C, hC, x, hx_sail, hx_fix⟩
    rcases hl with ⟨A, hA, hAl⟩
    have hAl_span := (isEigenspaceFamily_iff.mp hAl).1
    rw [mem_simplicialCones_iff] at hC
    rcases hC with ⟨v, hv, rfl⟩
    let bs := hAl_span.basisOfVectors v hv
    have hbs : ∀ i, bs i ∈ l i := fun i ↦ by simpa [bs] using (hv i).1
    have hC_eq : simplicialCone v = simplicialCone bs := by
      congr 1; funext i; exact (IsSpanningLineFamily.basisOfVectors_apply _ v hv i).symm
    have hC_irr : IsIrrationalSimplicialCone (simplicialCone bs) :=
      isIrrationalSimplicialCone_of_eigenspaceFamily hA hAl
        (mem_simplicialCones_iff.mpr ⟨bs, fun i ↦ ⟨hbs i, bs.ne_zero i⟩, rfl⟩)
    have hx_int : x ∈ interior (simplicialCone bs) :=
      kleinSail_subset_interior_of_isIrrational hC_irr (hC_eq ▸ hx_sail)
    have hx_pos : ∀ i, 0 < bs.repr x i := (mem_interior_simplicialCone_iff bs x).mp hx_int
    obtain ⟨μf, _, hGf⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs f
    rw [hsf] at hGf
    have hG_ne : G ≠ 1 ∧ G ≠ -1 := by
      constructor <;> intro h1 <;> apply hperm_ne
      · apply permOfSym_eq_of_forall_map_eq ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩
        intro i; subst h1
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [glLinearEquiv_one] using hz
        · intro hy; refine ⟨y, hy, ?_⟩; simp [glLinearEquiv_one]
      · apply permOfSym_eq_of_forall_map_eq ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩
        intro i
        have hneg : (glLinearEquiv ((-1 : Matrix.GeneralLinearGroup (Fin 3) ℤ))).toLinearMap =
            (-LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
          apply LinearMap.ext; intro w
          change glLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin 3) ℤ) w = -w
          rw [glLinearEquiv_apply]
          ext k
          have hm1 : (-1 : Matrix.GeneralLinearGroup (Fin 3) ℤ).1 = -1 := rfl
          simp [hm1, Matrix.map_neg, Matrix.map_one, Matrix.neg_mulVec, Matrix.one_mulVec]
        subst h1
        change Submodule.map (glLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin 3) ℤ)).toLinearMap
          (l i) = l i
        rw [hneg]
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using Submodule.neg_mem (l i) hz
        · intro hy; exact ⟨-y, Submodule.neg_mem (l i) hy, by simp⟩
    obtain ⟨μa, _, hGa⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs a
    obtain ⟨μb, _, hGb⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs b
    rw [hsa] at hGa
    rw [hsb] at hGb
    have hsum_x : x = bs.repr x f • bs f + bs.repr x a • bs a + bs.repr x b • bs b := by
      have h3 : ∑ i : Fin 3, bs.repr x i • bs i = x := bs.sum_repr x
      rw [Fin.sum_univ_three] at h3
      have hperm : ∀ f' a' b' : Fin 3, f' ≠ a' → f' ≠ b' → a' ≠ b' →
          bs.repr x 0 • bs 0 + bs.repr x 1 • bs 1 + bs.repr x 2 • bs 2 =
            bs.repr x f' • bs f' + bs.repr x a' • bs a' + bs.repr x b' • bs b' := by
        refine forall_fin3 (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
          (forall_fin3 ?_ ?_ ?_)) (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
          (forall_fin3 ?_ ?_ ?_)) (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
          (forall_fin3 ?_ ?_ ?_)) <;>
          intro h1 h2 h3' <;>
          first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3' | abel
      exact h3.symm.trans (hperm f a b hfa hfb hab)
    have hGx : glLinearEquiv G x = (bs.repr x f * μf) • bs f + (bs.repr x b * μb) • bs a +
        (bs.repr x a * μa) • bs b := by
      conv_lhs => rw [hsum_x]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hGf, hGa, hGb, smul_smul, smul_smul,
        smul_smul]
      abel
    have hcomb : (bs.repr x f * μf) • bs f + (bs.repr x b * μb) • bs a +
        (bs.repr x a * μa) • bs b =
        bs.repr x f • bs f + bs.repr x a • bs a + bs.repr x b • bs b := by
      calc _ = glLinearEquiv G x := hGx.symm
        _ = x := hx_fix
        _ = _ := hsum_x
    have hcf : bs.repr x f * μf = bs.repr x f := by
      have h := congr_arg (fun y ↦ bs.repr y f) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self, hfa, hfb, hfa.symm, hfb.symm] using h
    have hμf1 : μf = 1 := by
      have hpos_f := hx_pos f
      have h1 : bs.repr x f * μf = bs.repr x f * 1 := by simpa using hcf
      exact mul_left_cancel₀ hpos_f.ne' h1
    rw [hμf1] at hGf
    exact rational_eigen_ne (by decide : 0 < 3) ⟨A, hA, hAl⟩ hG_ne f (hbs f) (bs.ne_zero f)
      hGf ⟨1, by norm_num⟩

private theorem three_dim_sym_mat_of_proper {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)}
    (hl : IsAlgebraicCF l) {G : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hG : IsProperSymmetry hl G) :
    ∃ (b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ)) (μ₀ μ₁ μ₂ : ℝ),
      (∀ i, b i ∈ l i) ∧ μ₀ * μ₁ * μ₂ = 1 ∧
      ((glLinearEquiv G (b 0) = μ₀ • b 1 ∧ glLinearEquiv G (b 1) = μ₁ • b 2 ∧
          glLinearEquiv G (b 2) = μ₂ • b 0) ∨
        (glLinearEquiv G (b 0) = μ₀ • b 2 ∧ glLinearEquiv G (b 2) = μ₂ • b 1 ∧
          glLinearEquiv G (b 1) = μ₁ • b 0)) := by
  obtain ⟨a, b_idx, c_idx, hab, hac, hbc, hsa, hsb, hsc⟩ := perm_fin3_cycle_of_proper hl hG
  rcases hG with ⟨⟨hG_sym, _⟩, C, hC, x, hx_sail, hx_fix⟩
  rcases hl with ⟨A, hA, hAl⟩
  have hAl_span := (isEigenspaceFamily_iff.mp hAl).1
  rw [mem_simplicialCones_iff] at hC
  rcases hC with ⟨v, hv, rfl⟩
  let bs := hAl_span.basisOfVectors v hv
  have hbs : ∀ i, bs i ∈ l i := fun i ↦ by simpa [bs] using (hv i).1
  have hC_eq : simplicialCone v = simplicialCone bs := by
    congr 1; funext i; exact (IsSpanningLineFamily.basisOfVectors_apply _ v hv i).symm
  have hC_irr : IsIrrationalSimplicialCone (simplicialCone bs) :=
    isIrrationalSimplicialCone_of_eigenspaceFamily hA hAl
      (mem_simplicialCones_iff.mpr ⟨bs, fun i ↦ ⟨hbs i, bs.ne_zero i⟩, rfl⟩)
  have hx_int : x ∈ interior (simplicialCone bs) :=
    kleinSail_subset_interior_of_isIrrational hC_irr (hC_eq ▸ hx_sail)
  have hx_pos : ∀ i, 0 < bs.repr x i := (mem_interior_simplicialCone_iff bs x).mp hx_int
  have hσ_cases : (permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 0 = 1 ∧
        permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 1 = 2 ∧
        permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 2 = 0) ∨
      (permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 0 = 2 ∧
        permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 2 = 1 ∧
        permOfSym ⟨A, hA, hAl⟩ ⟨G, hG_sym⟩ 1 = 0) := by
    fin_cases a <;> fin_cases b_idx <;> fin_cases c_idx <;>
      simp_all only [ne_eq, not_true_eq_false] <;>
      first | (left; exact ⟨‹_›, ‹_›, ‹_›⟩) | (right; exact ⟨‹_›, ‹_›, ‹_›⟩)
  obtain ⟨μ₀, _, hG0⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs 0
  obtain ⟨μ₁, _, hG1⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs 1
  obtain ⟨μ₂, _, hG2⟩ := prod_ne_zero_of_isAlgebraicCF ⟨A, hA, hAl⟩ hG_sym bs hbs 2
  have hx_eq : x = bs.repr x 0 • bs 0 + bs.repr x 1 • bs 1 + bs.repr x 2 • bs 2 := by
    have hsum := bs.sum_repr x
    rw [Fin.sum_univ_three] at hsum
    exact hsum.symm
  rcases hσ_cases with ⟨hs0, hs1, hs2⟩ | ⟨hs0, hs2, hs1⟩
  · rw [hs0] at hG0; rw [hs1] at hG1; rw [hs2] at hG2
    have hGx : glLinearEquiv G x = (bs.repr x 2 * μ₂) • bs 0 + (bs.repr x 0 * μ₀) • bs 1 +
        (bs.repr x 1 * μ₁) • bs 2 := by
      conv_lhs => rw [hx_eq]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hG0, hG1, hG2, smul_smul, smul_smul,
        smul_smul]
      abel
    have hcomb : (bs.repr x 2 * μ₂) • bs 0 + (bs.repr x 0 * μ₀) • bs 1 +
        (bs.repr x 1 * μ₁) • bs 2 =
        bs.repr x 0 • bs 0 + bs.repr x 1 • bs 1 + bs.repr x 2 • bs 2 := by
      calc _ = glLinearEquiv G x := hGx.symm
        _ = x := hx_fix
        _ = _ := hx_eq
    have hc0 : bs.repr x 2 * μ₂ = bs.repr x 0 := by
      have h := congr_arg (fun y ↦ bs.repr y 0) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hc1 : bs.repr x 0 * μ₀ = bs.repr x 1 := by
      have h := congr_arg (fun y ↦ bs.repr y 1) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hc2 : bs.repr x 1 * μ₁ = bs.repr x 2 := by
      have h := congr_arg (fun y ↦ bs.repr y 2) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hprod : μ₀ * μ₁ * μ₂ = 1 := by
      have hmul : bs.repr x 0 * (μ₀ * μ₁ * μ₂) = bs.repr x 0 * 1 := by
        calc bs.repr x 0 * (μ₀ * μ₁ * μ₂) = ((bs.repr x 0 * μ₀) * μ₁) * μ₂ := by ring
          _ = (bs.repr x 1 * μ₁) * μ₂ := by rw [hc1]
          _ = bs.repr x 2 * μ₂ := by rw [hc2]
          _ = bs.repr x 0 * 1 := by rw [hc0, mul_one]
      exact mul_left_cancel₀ (hx_pos 0).ne' hmul
    exact ⟨bs, μ₀, μ₁, μ₂, hbs, hprod, Or.inl ⟨hG0, hG1, hG2⟩⟩
  · rw [hs0] at hG0; rw [hs1] at hG1; rw [hs2] at hG2
    have hGx : glLinearEquiv G x = (bs.repr x 1 * μ₁) • bs 0 + (bs.repr x 2 * μ₂) • bs 1 +
        (bs.repr x 0 * μ₀) • bs 2 := by
      conv_lhs => rw [hx_eq]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hG0, hG1, hG2, smul_smul, smul_smul,
        smul_smul]
      abel
    have hcomb : (bs.repr x 1 * μ₁) • bs 0 + (bs.repr x 2 * μ₂) • bs 1 +
        (bs.repr x 0 * μ₀) • bs 2 =
        bs.repr x 0 • bs 0 + bs.repr x 1 • bs 1 + bs.repr x 2 • bs 2 := by
      calc _ = glLinearEquiv G x := hGx.symm
        _ = x := hx_fix
        _ = _ := hx_eq
    have hc0 : bs.repr x 1 * μ₁ = bs.repr x 0 := by
      have h := congr_arg (fun y ↦ bs.repr y 0) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hc1 : bs.repr x 2 * μ₂ = bs.repr x 1 := by
      have h := congr_arg (fun y ↦ bs.repr y 1) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hc2 : bs.repr x 0 * μ₀ = bs.repr x 2 := by
      have h := congr_arg (fun y ↦ bs.repr y 2) hcomb
      simpa [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        bs.repr_self] using h
    have hprod : μ₀ * μ₁ * μ₂ = 1 := by
      have hmul : bs.repr x 0 * (μ₀ * μ₁ * μ₂) = bs.repr x 0 * 1 := by
        calc bs.repr x 0 * (μ₀ * μ₁ * μ₂) = ((bs.repr x 0 * μ₀) * μ₂) * μ₁ := by ring
          _ = (bs.repr x 2 * μ₂) * μ₁ := by rw [hc2]
          _ = bs.repr x 1 * μ₁ := by rw [hc1]
          _ = bs.repr x 0 * 1 := by rw [hc0, mul_one]
      exact mul_left_cancel₀ (hx_pos 0).ne' hmul
    exact ⟨bs, μ₀, μ₁, μ₂, hbs, hprod, Or.inr ⟨hG0, hG2, hG1⟩⟩

/-- Every proper symmetry `G` of an algebraic 2-dimensional continued fraction satisfies
`tr G = 0`, `det G = 1`, and `G ^ 3 = 1`. -/
theorem three_dim_trace_det_and_order_of_proper
    {l : Fin 3 → Submodule ℝ (Fin 3 → ℝ)} (hl : IsAlgebraicCF l)
    {G : Matrix.GeneralLinearGroup (Fin 3) ℤ} (hG : IsProperSymmetry hl G) :
    Matrix.trace G.1 = 0 ∧ G.1.det = 1 ∧ G ^ 3 = 1 := by
  obtain ⟨b, μ₀, μ₁, μ₂, _, hprod, hG_cases⟩ := three_dim_sym_mat_of_proper hl hG
  let Bmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ b j i)
  have hB_det : Bmat.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hu0
    ext j
    have hsum : ∑ k : Fin 3, u k • b k = 0 := by
      ext i
      simpa [Bmat, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm] using congr_fun hu i
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent u hsum) j
  have hB_unit : IsUnit Bmat.det := isUnit_iff_ne_zero.mpr hB_det
  have hconj_of : ∀ (M_cyc : Matrix (Fin 3) (Fin 3) ℝ),
      M_cyc.det = 1 → M_cyc.trace = 0 → M_cyc ^ 3 = 1 →
      (G.1.map (Int.cast : ℤ → ℝ)) * Bmat = Bmat * M_cyc →
      Matrix.trace G.1 = 0 ∧ G.1.det = 1 ∧ G ^ 3 = 1 := by
    intro M_cyc hM_det hM_tr hM3 hconj
    have htr : Matrix.trace (G.1.map (Int.cast : ℤ → ℝ)) = 0 := by
      have hconj' : Bmat⁻¹ * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) =
          Bmat⁻¹ * (Bmat * M_cyc) := congr_arg (Bmat⁻¹ * ·) hconj
      rw [← Matrix.mul_assoc Bmat⁻¹ Bmat M_cyc, Matrix.nonsing_inv_mul Bmat hB_unit,
        Matrix.one_mul] at hconj'
      have htr_cyc : Matrix.trace (Bmat⁻¹ * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat)) =
          Matrix.trace (G.1.map (Int.cast : ℤ → ℝ)) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv Bmat hB_unit,
          Matrix.one_mul]
      rw [← htr_cyc, hconj', hM_tr]
    have hdetR : ((G.1.det : ℤ) : ℝ) = 1 := by
      have hmul_det := congr_arg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, hM_det] at hmul_det
      have hdetG : (G.1.map (Int.cast : ℤ → ℝ)).det = ((G.1.det : ℤ) : ℝ) := by
        simpa using (RingHom.map_det (Int.castRingHom ℝ) G.1).symm
      rw [hdetG] at hmul_det
      have hmul' : ((G.1.det : ℤ) : ℝ) * Bmat.det = 1 * Bmat.det := by linarith
      exact mul_right_cancel₀ hB_det hmul'
    have hpow3 : G ^ 3 = 1 := by
      have hconj3 : (G.1.map (Int.cast : ℤ → ℝ)) ^ 3 * Bmat = Bmat * M_cyc ^ 3 := by
        calc (G.1.map (Int.cast : ℤ → ℝ)) ^ 3 * Bmat
            = (G.1.map (Int.cast : ℤ → ℝ)) ^ 2 * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) := by
              rw [pow_succ, Matrix.mul_assoc]
          _ = (G.1.map (Int.cast : ℤ → ℝ)) ^ 2 * (Bmat * M_cyc) := by rw [hconj]
          _ = (G.1.map (Int.cast : ℤ → ℝ)) * ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) * M_cyc := by
              simp [pow_two, Matrix.mul_assoc]
          _ = (G.1.map (Int.cast : ℤ → ℝ)) * (Bmat * M_cyc) * M_cyc := by rw [hconj]
          _ = ((G.1.map (Int.cast : ℤ → ℝ)) * Bmat) * M_cyc * M_cyc := by
              simp [Matrix.mul_assoc]
          _ = (Bmat * M_cyc) * M_cyc * M_cyc := by rw [hconj]
          _ = Bmat * M_cyc ^ 3 := by simp [pow_succ, Matrix.mul_assoc]
      rw [hM3, Matrix.mul_one] at hconj3
      have hG3R : (G.1.map (Int.cast : ℤ → ℝ)) ^ 3 = 1 := by
        have h1 := congr_arg (· * Bmat⁻¹) hconj3
        simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv Bmat hB_unit] using h1
      apply Units.ext
      change (G ^ 3).1 = 1
      ext i j
      have hij := congr_fun (congr_fun hG3R i) j
      have hmap_mul : ∀ A B : Matrix (Fin 3) (Fin 3) ℤ,
          (A * B).map (Int.cast : ℤ → ℝ) =
            A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := fun A B ↦ by
        ext r s; simp [Matrix.mul_apply]
      have hmap3 : (G.1.map (Int.cast : ℤ → ℝ)) ^ 3 =
          ((G ^ 3).1).map (Int.cast : ℤ → ℝ) := by
        rw [pow_succ, pow_two, Units.val_pow_eq_pow_val, pow_succ, pow_two,
          hmap_mul, hmap_mul]
      rw [hmap3, Matrix.map_apply] at hij
      have hij' : (((G ^ 3).1 i j : ℤ) : ℝ) =
          (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ℝ) := by
        simpa [Matrix.one_apply] using hij
      exact Int.cast_injective hij'
    exact ⟨Int.cast_injective (α := ℝ) (by simpa [Matrix.trace] using htr),
      Int.cast_injective (α := ℝ) (by exact_mod_cast hdetR), hpow3⟩
  rcases hG_cases with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩
  · let M_cyc : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, μ₂], ![μ₀, 0, 0], ![0, μ₁, 0]]
    refine hconj_of M_cyc ?_ ?_ ?_ ?_
    · rw [Matrix.det_fin_three]; simp [M_cyc]; linarith
    · rw [Matrix.trace, Fin.sum_univ_three]
      change M_cyc 0 0 + M_cyc 1 1 + M_cyc 2 2 = 0
      simp [M_cyc]
    · ext i j
      rw [pow_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [M_cyc] <;> nlinarith
    · ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.map_apply, Bmat, Matrix.of_apply]
      revert j; refine forall_fin3 ?_ ?_ ?_
      · have hi := congr_fun h0 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
      · have hi := congr_fun h1 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
      · have hi := congr_fun h2 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
  · let M_cyc : Matrix (Fin 3) (Fin 3) ℝ := ![![0, μ₁, 0], ![0, 0, μ₂], ![μ₀, 0, 0]]
    refine hconj_of M_cyc ?_ ?_ ?_ ?_
    · rw [Matrix.det_fin_three]; simp [M_cyc]; linarith
    · rw [Matrix.trace, Fin.sum_univ_three]
      change M_cyc 0 0 + M_cyc 1 1 + M_cyc 2 2 = 0
      simp [M_cyc]
    · ext i j
      rw [pow_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [M_cyc] <;> nlinarith
    · ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Matrix.map_apply, Bmat, Matrix.of_apply]
      revert j; refine forall_fin3 ?_ ?_ ?_
      · have hi := congr_fun h0 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
      · have hi := congr_fun h1 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
      · have hi := congr_fun h2 i
        rw [glLinearEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
        simp only [M_cyc, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith

private theorem primitive_basis_from_fixed_vec_three (u : Fin 3 → ℤ)
    (hu_prim : ∃ a b c : ℤ, a * u 0 + b * u 1 + c * u 2 = 1) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin 3) ℤ, Q.1 *ᵥ ![1, 0, 0] = u := by
  rcases hu_prim with ⟨a, b, c, habc⟩
  by_cases hg0 : Int.gcd (u 1) (u 2) = 0
  · rw [Int.gcd_eq_zero_iff] at hg0
    have h1 : u 1 = 0 := hg0.1
    have h2 : u 2 = 0 := hg0.2
    rw [h1, h2, mul_zero, add_zero, mul_zero, add_zero] at habc
    have hu0 : u 0 = 1 ∨ u 0 = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (mul_comm a (u 0) ▸ habc) with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    rcases hu0 with hu0_eq | hu0_eq
    · refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [hu0_eq, h1, h2]
    · let M : Matrix (Fin 3) (Fin 3) ℤ := ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
      refine ⟨glOfIntInv M M (by decide) (by decide), ?_⟩
      ext i
      rw [glOfIntInv_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp [M, hu0_eq, h1, h2]
  · let g_nat := Int.gcd (u 1) (u 2)
    let g : ℤ := (g_nat : ℤ)
    have hdg1 : g ∣ u 1 := Int.gcd_dvd_left (u 1) (u 2)
    have hdg2 : g ∣ u 2 := Int.gcd_dvd_right (u 1) (u 2)
    let p : ℤ := u 1 / g
    let q : ℤ := u 2 / g
    have hp_eq : g * p = u 1 := Int.mul_ediv_cancel' hdg1
    have hq_eq : g * q = u 2 := Int.mul_ediv_cancel' hdg2
    let x : ℤ := Int.gcdA (u 1) (u 2)
    let y : ℤ := Int.gcdB (u 1) (u 2)
    have hpxqy : p * x + q * y = 1 := by
      have hbez := Int.gcd_eq_gcd_ab (u 1) (u 2)
      have hg_eq : (g : ℤ) = g * p * x + g * q * y := by
        calc (g : ℤ) = (Int.gcd (u 1) (u 2) : ℤ) := rfl
          _ = u 1 * x + u 2 * y := hbez
          _ = g * p * x + g * q * y := by rw [hp_eq, hq_eq]
      have hmul : g * 1 = g * (p * x + q * y) := by linarith
      exact (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg0) hmul).symm
    have hg_coprime : Int.gcd (u 0) g = 1 := by
      have hlin : a * u 0 + (b * p + c * q) * g = 1 := by
        calc a * u 0 + (b * p + c * q) * g
            = a * u 0 + b * (g * p) + c * (g * q) := by ring
          _ = a * u 0 + b * u 1 + c * u 2 := by rw [hp_eq, hq_eq]
          _ = 1 := habc
      have hdvd : (Int.gcd (u 0) g : ℤ) ∣ 1 := by
        have h1 : (Int.gcd (u 0) g : ℤ) ∣ u 0 := Int.gcd_dvd_left (u 0) g
        have h2 : (Int.gcd (u 0) g : ℤ) ∣ g := Int.gcd_dvd_right (u 0) g
        rw [← hlin]
        exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 _)
      exact Int.eq_one_of_dvd_one (Int.natCast_nonneg _) hdvd |> Int.natCast_inj.mp
    let a' : ℤ := Int.gcdA (u 0) g
    let b' : ℤ := Int.gcdB (u 0) g
    have hab' : u 0 * a' + g * b' = 1 := by
      have h := Int.gcd_eq_gcd_ab (u 0) g
      rw [hg_coprime] at h
      exact h.symm
    let Q_mat : Matrix (Fin 3) (Fin 3) ℤ :=
      ![![u 0, -b', 0], ![u 1, a' * p, -y], ![u 2, a' * q, x]]
    have hdetQ : Q_mat.det = 1 := by
      have hQ00 : Q_mat 0 0 = u 0 := rfl
      have hQ01 : Q_mat 0 1 = -b' := rfl
      have hQ02 : Q_mat 0 2 = 0 := rfl
      have hQ10 : Q_mat 1 0 = u 1 := rfl
      have hQ11 : Q_mat 1 1 = a' * p := rfl
      have hQ12 : Q_mat 1 2 = -y := rfl
      have hQ20 : Q_mat 2 0 = u 2 := rfl
      have hQ21 : Q_mat 2 1 = a' * q := rfl
      have hQ22 : Q_mat 2 2 = x := rfl
      rw [Matrix.det_fin_three, hQ00, hQ01, hQ02, hQ10, hQ11, hQ12, hQ20, hQ21, hQ22]
      calc u 0 * (a' * p) * x - u 0 * (-y) * (a' * q) - (-b') * u 1 * x +
            (-b') * (-y) * u 2 + 0 * u 1 * (a' * q) - 0 * (a' * p) * u 2
          = (u 0 * a') * (p * x + q * y) + b' * (u 1 * x + u 2 * y) := by ring
        _ = (u 0 * a') * 1 + b' * (g * p * x + g * q * y) := by
            rw [hpxqy, hp_eq, hq_eq]
        _ = u 0 * a' + b' * g * (p * x + q * y) := by ring
        _ = 1 := by rw [hpxqy]; linarith
    let Q_inv := Matrix.adjugate Q_mat
    have hQQ1 : Q_mat * Q_inv = 1 := by
      rw [Matrix.mul_adjugate, hdetQ, one_smul]
    have hQQ2 : Q_inv * Q_mat = 1 := by
      rw [Matrix.adjugate_mul, hdetQ, one_smul]
    refine ⟨glOfIntInv Q_mat Q_inv hQQ1 hQQ2, ?_⟩
    ext i
    rw [glOfIntInv_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [Q_mat]

private theorem exists_primitive_fixed_vec_three (G : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (hpow3 : G ^ 3 = 1) (htr : Matrix.trace G.1 = 0) (hdet : G.1.det = 1) :
    ∃ u : Fin 3 → ℤ, (∃ a b c : ℤ, a * u 0 + b * u 1 + c * u 2 = 1) ∧ G.1 *ᵥ u = u := by
  have hG3_mat : G.1 ^ 3 = 1 := congr_arg Units.val hpow3
  have hG2_adj : G.1 ^ 2 = Matrix.adjugate G.1 := by
    have h1 : G.1 * G.1 ^ 2 = 1 := by rw [← pow_succ', hG3_mat]
    have h2 : G.1 * Matrix.adjugate G.1 = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    calc G.1 ^ 2 = (G⁻¹).1 * (G.1 * G.1 ^ 2) := by
          rw [← Matrix.mul_assoc]; change G.1 ^ 2 = ((G⁻¹ * G).1) * G.1 ^ 2; simp
      _ = (G⁻¹).1 * (G.1 * Matrix.adjugate G.1) := by rw [h1, h2]
      _ = Matrix.adjugate G.1 := by
          rw [← Matrix.mul_assoc]; change ((G⁻¹ * G).1) * Matrix.adjugate G.1 = _; simp
  have htr_adj : 2 * Matrix.trace (Matrix.adjugate G.1) =
      (Matrix.trace G.1) ^ 2 - Matrix.trace (G.1 ^ 2) := by
    have h00 : (Matrix.adjugate G.1) 0 0 = G.1 1 1 * G.1 2 2 - G.1 1 2 * G.1 2 1 := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]
      simp [Matrix.updateRow_apply]
    have h11 : (Matrix.adjugate G.1) 1 1 = G.1 0 0 * G.1 2 2 - G.1 0 2 * G.1 2 0 := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]
      simp [Matrix.updateRow_apply]
    have h22 : (Matrix.adjugate G.1) 2 2 = G.1 0 0 * G.1 1 1 - G.1 0 1 * G.1 1 0 := by
      rw [Matrix.adjugate_apply, Matrix.det_fin_three]
      simp [Matrix.updateRow_apply]
    have htr_G2 : Matrix.trace (G.1 ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3, G.1 i j * G.1 j i := by
      simp [Matrix.trace, pow_two, Matrix.mul_apply]
    have htr_G : Matrix.trace G.1 = G.1 0 0 + G.1 1 1 + G.1 2 2 := by
      rw [Matrix.trace, Fin.sum_univ_three]; rfl
    have htr_A : Matrix.trace (Matrix.adjugate G.1) =
        (Matrix.adjugate G.1) 0 0 + (Matrix.adjugate G.1) 1 1 + (Matrix.adjugate G.1) 2 2 := by
      rw [Matrix.trace, Fin.sum_univ_three]; rfl
    rw [htr_A, h00, h11, h22, htr_G, htr_G2, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  have htr_G2 : Matrix.trace (G.1 ^ 2) = 0 := by
    have h1 : Matrix.trace (Matrix.adjugate G.1) = Matrix.trace (G.1 ^ 2) :=
      congr_arg Matrix.trace hG2_adj.symm
    rw [h1, htr] at htr_adj
    omega
  let S : Matrix (Fin 3) (Fin 3) ℤ := 1 + G.1 + G.1 ^ 2
  have hS_ne : S ≠ 0 := by
    intro h0
    have htr0 := congr_arg Matrix.trace h0
    have htrS : Matrix.trace S = 3 := by
      simp only [S, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
      rw [htr, htr_G2]; norm_num
    rw [htrS, Matrix.trace_zero] at htr0
    exact (by decide : (3 : ℤ) ≠ 0) htr0
  obtain ⟨i₀, j₀, hij0⟩ : ∃ i₀ j₀ : Fin 3, S i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hS_ne
    ext i j; exact h i j
  let v : Fin 3 → ℤ := fun i ↦ S i j₀
  have hv_ne : v ≠ 0 := fun h0 ↦ hij0 (congr_fun h0 i₀)
  have hv_fix : G.1 *ᵥ v = v := by
    have hGS : G.1 * S = S := by
      calc G.1 * S = G.1 * (1 + G.1 + G.1 ^ 2) := rfl
        _ = G.1 * 1 + G.1 * G.1 + G.1 * G.1 ^ 2 := by rw [mul_add, mul_add]
        _ = G.1 + G.1 ^ 2 + G.1 ^ 3 := by rw [Matrix.mul_one, ← pow_two, ← pow_succ']
        _ = G.1 + G.1 ^ 2 + 1 := by rw [hG3_mat]
        _ = S := by simp only [S]; abel
    ext i
    have hij := congr_fun (congr_fun hGS i) j₀
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v] using hij
  let g_nat : ℕ := Int.gcd (v 0) (Int.gcd (v 1) (v 2))
  have hg_pos : 0 < g_nat := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    have h12 : v 1 = 0 ∧ v 2 = 0 := Int.gcd_eq_zero_iff.mp (Int.ofNat.inj (by simpa using h0.2))
    apply hv_ne
    ext i; fin_cases i <;> simp [h0.1, h12.1, h12.2]
  let g : ℤ := (g_nat : ℤ)
  have hg_posZ : 0 < g := Int.natCast_pos.mpr hg_pos
  let g₁₂_nat := Int.gcd (v 1) (v 2)
  have hdv0 : g ∣ v 0 := Int.gcd_dvd_left (v 0) (g₁₂_nat : ℤ)
  have hdv12 : g ∣ (g₁₂_nat : ℤ) := Int.gcd_dvd_right (v 0) (g₁₂_nat : ℤ)
  have hdv1 : g ∣ v 1 := dvd_trans hdv12 (Int.gcd_dvd_left (v 1) (v 2))
  have hdv2 : g ∣ v 2 := dvd_trans hdv12 (Int.gcd_dvd_right (v 1) (v 2))
  let u : Fin 3 → ℤ := fun i ↦ v i / g
  have hu_eq : g • u = v := by
    ext i; fin_cases i
    · exact Int.mul_ediv_cancel' hdv0
    · exact Int.mul_ediv_cancel' hdv1
    · exact Int.mul_ediv_cancel' hdv2
  have hu_prim : ∃ a b c : ℤ, a * u 0 + b * u 1 + c * u 2 = 1 := by
    let a := Int.gcdA (v 0) (g₁₂_nat : ℤ)
    let d := Int.gcdB (v 0) (g₁₂_nat : ℤ)
    let b' := Int.gcdA (v 1) (v 2)
    let c' := Int.gcdB (v 1) (v 2)
    have h1 : (g : ℤ) = v 0 * a + (g₁₂_nat : ℤ) * d := Int.gcd_eq_gcd_ab (v 0) (g₁₂_nat : ℤ)
    have h2 : (g₁₂_nat : ℤ) = v 1 * b' + v 2 * c' := Int.gcd_eq_gcd_ab (v 1) (v 2)
    have hlin : g * 1 = g * (a * u 0 + (d * b') * u 1 + (d * c') * u 2) := by
      calc g * 1 = v 0 * a + (v 1 * b' + v 2 * c') * d := by rw [← h2, ← h1, mul_one]
        _ = (g * u 0) * a + ((g * u 1) * b' + (g * u 2) * c') * d := by
            rw [Int.mul_ediv_cancel' hdv0, Int.mul_ediv_cancel' hdv1, Int.mul_ediv_cancel' hdv2]
        _ = g * (a * u 0 + (d * b') * u 1 + (d * c') * u 2) := by ring
    exact ⟨a, d * b', d * c', (mul_left_cancel₀ hg_posZ.ne' hlin).symm⟩
  have hu_fix : G.1 *ᵥ u = u := by
    have hgv : G.1 *ᵥ (g • u) = g • u := hu_eq ▸ hv_fix
    rw [Matrix.mulVec_smul] at hgv
    ext i
    exact mul_left_cancel₀ hg_posZ.ne' (congr_fun hgv i)
  exact ⟨u, hu_prim, hu_fix⟩

private theorem sl2_conj_order3_normal_form (C : Matrix (Fin 2) (Fin 2) ℤ)
    (htr : C 0 0 + C 1 1 = -1) (hdet : C.det = 1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      P⁻¹ * glOfIntInv C (Matrix.adjugate C) (by rw [Matrix.mul_adjugate, hdet, one_smul])
          (by rw [Matrix.adjugate_mul, hdet, one_smul]) * P =
        glOfIntInv (Matrix.of ![![0, 1], ![-1, -1]]) (Matrix.of ![![-1, -1], ![1, 0]])
          (by decide) (by decide) := by
  let c := C 0 0
  let d := C 0 1
  let e := C 1 0
  let f := C 1 1
  have hcf : f = -1 - c := by omega
  have hde : d * e = -(c ^ 2 + c + 1) := by
    have := hdet
    rw [Matrix.det_fin_two] at this
    change c * f - d * e = 1 at this
    rw [hcf] at this
    linarith
  have hpos_prod : 0 < -(e * d) := by nlinarith [sq_nonneg (2 * c + 1)]
  let sgn : ℤ := if 0 < d then 1 else -1
  let Q (x y : ℤ) : ℤ := sgn * (-e * x ^ 2 + (2 * c + 1) * x * y + d * y ^ 2)
  have hQ_pos : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → 0 < Q x y := by
    intro x y hxy
    have hsgn_d : 0 < sgn * d := by
      by_cases hd : 0 < d
      · simp [sgn, hd]
      · have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hpos_prod
        have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd) hd0
        simp [sgn, hd]; linarith
    have hiden : 4 * (sgn * d) * Q x y =
        (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x) ^ 2 + 3 * x ^ 2 := by
      have hsgn2 : sgn * sgn = 1 := by by_cases hd : 0 < d <;> simp [sgn, hd]
      calc 4 * (sgn * d) * Q x y
          = 4 * d * (sgn * sgn) * (-e * x ^ 2 + (2 * c + 1) * x * y + d * y ^ 2) := by
            simp only [Q]; ring
        _ = 4 * d * (-e * x ^ 2 + (2 * c + 1) * x * y + d * y ^ 2) := by rw [hsgn2, mul_one]
        _ = 4 * (-e * d) * x ^ 2 + 4 * d * (2 * c + 1) * x * y + 4 * d ^ 2 * y ^ 2 := by ring
        _ = 4 * (c ^ 2 + c + 1) * x ^ 2 + 4 * d * (2 * c + 1) * x * y + 4 * d ^ 2 * y ^ 2 := by
            nlinarith [hde]
        _ = (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x) ^ 2 + 3 * x ^ 2 := by
            calc _ = ((2 * d * y + (2 * c + 1) * x) ^ 2 + 3 * x ^ 2) := by ring
              _ = (sgn * sgn) * (2 * d * y + (2 * c + 1) * x) ^ 2 + 3 * x ^ 2 := by
                  rw [hsgn2, one_mul]
              _ = (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x) ^ 2 + 3 * x ^ 2 := by ring
    have hrhs_pos : 0 < (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x) ^ 2 + 3 * x ^ 2 := by
      rcases hxy with hx | hy
      · nlinarith [sq_nonneg (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x), sq_pos_of_ne_zero hx]
      · by_cases hx0 : x = 0
        · rw [hx0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          have hnz : 2 * (sgn * d) * y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hsgn_d.ne') hy
          exact sq_pos_of_ne_zero hnz
        · nlinarith [sq_nonneg (2 * (sgn * d) * y + (sgn * (2 * c + 1)) * x), sq_pos_of_ne_zero hx0]
    nlinarith
  let P_pred (m : ℕ) : Prop := 0 < m ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ Q x y = (m : ℤ)
  have hP_ex : ∃ m : ℕ, P_pred m := by
    have hpos1 : 0 < Q 1 0 := hQ_pos 1 0 (Or.inl one_ne_zero)
    refine ⟨(Q 1 0).toNat, by omega, 1, 0, Or.inl one_ne_zero, (Int.toNat_of_nonneg hpos1.le).symm⟩
  classical
  let m₀ := Nat.find hP_ex
  obtain ⟨hm₀_pos, x₀, y₀, hxy₀, hQx₀⟩ := Nat.find_spec hP_ex
  have hmin : ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → (m₀ : ℤ) ≤ Q x y := by
    intro x y hxy
    have hq_pos := hQ_pos x y hxy
    have hP : P_pred (Q x y).toNat :=
      ⟨by omega, x, y, hxy, (Int.toNat_of_nonneg hq_pos.le).symm⟩
    have hle := Nat.find_min' hP_ex hP
    omega
  have hgcd1 : Int.gcd x₀ y₀ = 1 := by
    by_contra hne
    let g_nat := Int.gcd x₀ y₀
    have hg_pos : 0 < g_nat := by
      apply Nat.pos_of_ne_zero; intro h0; rw [Int.gcd_eq_zero_iff] at h0
      exact hxy₀.elim (fun hx ↦ hx h0.1) (fun hy ↦ hy h0.2)
    have hg_gt1 : 1 < g_nat := lt_of_le_of_ne hg_pos (Ne.symm hne)
    let g : ℤ := (g_nat : ℤ)
    let x' := x₀ / g
    let y' := y₀ / g
    have hx' : g * x' = x₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_left x₀ y₀)
    have hy' : g * y' = y₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_right x₀ y₀)
    have hxy' : x' ≠ 0 ∨ y' ≠ 0 := by
      rcases hxy₀ with hx | hy
      · left; intro h0; apply hx; rw [← hx', h0, mul_zero]
      · right; intro h0; apply hy; rw [← hy', h0, mul_zero]
    have hQ_scale : Q x₀ y₀ = g ^ 2 * Q x' y' := by
      simp only [Q, ← hx', ← hy']; ring
    have hle_xy' := hmin x' y' hxy'
    have hg2 : (2 : ℤ) ≤ g := by omega
    have hg_sq : 2 ≤ g ^ 2 := by nlinarith
    have hpos_Q' := hQ_pos x' y' hxy'
    nlinarith
  have hm₀_one : m₀ = 1 := by
    let u₀ := -Int.gcdB x₀ y₀
    let v₀ := Int.gcdA x₀ y₀
    have huv : x₀ * v₀ - y₀ * u₀ = 1 := by
      have h := Int.gcd_eq_gcd_ab x₀ y₀
      rw [hgcd1] at h
      simp only [u₀, v₀]; norm_num at h; linarith
    let α₀ : ℤ := v₀ * (c * x₀ + d * y₀) - u₀ * (e * x₀ + f * y₀)
    let β : ℤ := -(sgn * (m₀ : ℤ))
    have hβ_eq : x₀ * (e * x₀ + f * y₀) - y₀ * (c * x₀ + d * y₀) = β := by
      have hsgn2 : sgn * sgn = 1 := by by_cases hd : 0 < d <;> simp [sgn, hd]
      calc x₀ * (e * x₀ + f * y₀) - y₀ * (c * x₀ + d * y₀)
          = -(-e * x₀ ^ 2 + (2 * c + 1) * x₀ * y₀ + d * y₀ ^ 2) := by rw [hcf]; ring
        _ = -(sgn * sgn * (-e * x₀ ^ 2 + (2 * c + 1) * x₀ * y₀ + d * y₀ ^ 2)) := by
            rw [hsgn2, one_mul]
        _ = -(sgn * Q x₀ y₀) := by simp only [Q]; ring
        _ = -(sgn * (m₀ : ℤ)) := by rw [hQx₀]
    let q₀ : ℤ := (2 * α₀ + 1 + (m₀ : ℤ)) / (2 * (m₀ : ℤ))
    let k' : ℤ := -(sgn * q₀)
    let u₂ : ℤ := u₀ + k' * x₀
    let v₂ : ℤ := v₀ + k' * y₀
    have huv₂ : x₀ * v₂ - y₀ * u₂ = 1 := by
      calc x₀ * v₂ - y₀ * u₂ = x₀ * v₀ - y₀ * u₀ := by simp only [u₂, v₂]; ring
        _ = 1 := huv
    have huv₂_ne : u₂ ≠ 0 ∨ v₂ ≠ 0 := by
      by_contra h0; push Not at h0; rw [h0.1, h0.2] at huv₂; norm_num at huv₂
    let α₂ : ℤ := v₂ * (c * x₀ + d * y₀) - u₂ * (e * x₀ + f * y₀)
    have hα₂_eq : 2 * α₂ + 1 = (2 * α₀ + 1) - 2 * (m₀ : ℤ) * q₀ := by
      have hsgn2 : sgn * sgn = 1 := by by_cases hd : 0 < d <;> simp [sgn, hd]
      calc 2 * α₂ + 1
          = 2 * (α₀ + k' * (y₀ * (c * x₀ + d * y₀) - x₀ * (e * x₀ + f * y₀))) + 1 := by
            simp only [α₂, α₀, u₂, v₂]; ring
        _ = 2 * α₀ + 1 + 2 * k' * (-β) := by rw [← hβ_eq]; ring
        _ = 2 * α₀ + 1 - 2 * (sgn * sgn) * q₀ * (m₀ : ℤ) := by
            simp only [k', β]; ring
        _ = (2 * α₀ + 1) - 2 * (m₀ : ℤ) * q₀ := by rw [hsgn2, mul_one]; ring
    have h_bound : -(m₀ : ℤ) ≤ 2 * α₂ + 1 ∧ 2 * α₂ + 1 ≤ (m₀ : ℤ) := by
      have hm_posZ : (0 : ℤ) < 2 * (m₀ : ℤ) := by omega
      have hrem_nn := Int.emod_nonneg (2 * α₀ + 1 + (m₀ : ℤ)) hm_posZ.ne'
      have hrem_lt := Int.emod_lt_of_pos (2 * α₀ + 1 + (m₀ : ℤ)) hm_posZ
      have hdivmod := Int.mul_ediv_add_emod (2 * α₀ + 1 + (m₀ : ℤ)) (2 * (m₀ : ℤ))
      change 2 * (m₀ : ℤ) * q₀ + (2 * α₀ + 1 + (m₀ : ℤ)) % (2 * (m₀ : ℤ)) =
        2 * α₀ + 1 + (m₀ : ℤ) at hdivmod
      omega
    have hsq_le : (2 * α₂ + 1) ^ 2 ≤ (m₀ : ℤ) ^ 2 := by
      nlinarith [h_bound.1, h_bound.2]
    let γ : ℤ := v₂ * (c * u₂ + d * v₂) - u₂ * (e * u₂ + f * v₂)
    have hdet_C' : α₂ * (-1 - α₂) - β * γ = 1 := by
      let δ₂ : ℤ := x₀ * (e * u₂ + f * v₂) - y₀ * (c * u₂ + d * v₂)
      have htr2 : α₂ + δ₂ = (x₀ * v₂ - y₀ * u₂) * (c + f) := by
        simp only [α₂, δ₂]; ring
      rw [huv₂, htr] at htr2
      have hδ₂ : δ₂ = -1 - α₂ := by omega
      have h1 : α₂ * δ₂ - β * γ = (x₀ * v₂ - y₀ * u₂) ^ 2 * (c * f - d * e) := by
        rw [← hβ_eq]
        simp only [α₂, δ₂, γ]
        ring
      have hcf_det : c * f - d * e = 1 := by
        have := hdet; rw [Matrix.det_fin_two] at this; exact this
      rw [hδ₂, huv₂, hcf_det] at h1
      simpa using h1
    have hQ₂_eq : sgn * γ = Q u₂ v₂ := by
      calc sgn * γ = sgn * (-e * u₂ ^ 2 + (c - f) * u₂ * v₂ + d * v₂ ^ 2) := by
            simp only [γ]; ring
        _ = sgn * (-e * u₂ ^ 2 + (2 * c + 1) * u₂ * v₂ + d * v₂ ^ 2) := by rw [hcf]; ring
        _ = Q u₂ v₂ := rfl
    have h4mQ : 4 * (m₀ : ℤ) * Q u₂ v₂ = (2 * α₂ + 1) ^ 2 + 3 := by
      have hnegβ : -β = sgn * (m₀ : ℤ) := by simp only [β]; ring
      have hquad : α₂ ^ 2 + α₂ + 1 = (-β) * γ := by linarith [hdet_C']
      calc 4 * (m₀ : ℤ) * Q u₂ v₂
          = 4 * (m₀ : ℤ) * (sgn * γ) := by rw [hQ₂_eq]
        _ = 4 * (sgn * (m₀ : ℤ)) * γ := by ring
        _ = 4 * ((-β) * γ) := by rw [← hnegβ]; ring
        _ = 4 * (α₂ ^ 2 + α₂ + 1) := by rw [hquad]
        _ = (2 * α₂ + 1) ^ 2 + 3 := by ring
    have hm_le_Q : (m₀ : ℤ) ≤ Q u₂ v₂ := hmin u₂ v₂ huv₂_ne
    have h4m2_le : 4 * (m₀ : ℤ) ^ 2 ≤ 4 * (m₀ : ℤ) * Q u₂ v₂ := by
      calc 4 * (m₀ : ℤ) ^ 2 = (4 * (m₀ : ℤ)) * (m₀ : ℤ) := by ring
        _ ≤ (4 * (m₀ : ℤ)) * Q u₂ v₂ := mul_le_mul_of_nonneg_left hm_le_Q (by omega)
        _ = 4 * (m₀ : ℤ) * Q u₂ v₂ := by ring
    have h3m2 : 3 * (m₀ : ℤ) ^ 2 ≤ 3 := by
      have : 4 * (m₀ : ℤ) ^ 2 ≤ (m₀ : ℤ) ^ 2 + 3 :=
        le_trans h4m2_le (by rw [h4mQ]; exact add_le_add_left hsq_le 3)
      omega
    have hm_le_1 : (m₀ : ℤ) ≤ 1 := by
      by_contra hm_gt
      have h2 : (2 : ℤ) ≤ (m₀ : ℤ) := by omega
      have hsq : 4 ≤ (m₀ : ℤ) ^ 2 := by
        have h22 : (2 : ℤ) * 2 ≤ (m₀ : ℤ) * (m₀ : ℤ) := mul_le_mul h2 h2 (by decide) (by omega)
        linarith [show (m₀ : ℤ) ^ 2 = (m₀ : ℤ) * (m₀ : ℤ) by ring]
      omega
    omega
  let w₀ : Fin 2 → ℤ := ![x₀, y₀]
  let w₁ : Fin 2 → ℤ := C *ᵥ w₀
  let P_mat : Matrix (Fin 2) (Fin 2) ℤ := ![![w₀ 0, w₁ 0], ![w₀ 1, w₁ 1]]
  have hP_det : P_mat.det = -sgn := by
    have hsgn2 : sgn * sgn = 1 := by by_cases hd : 0 < d <;> simp [sgn, hd]
    rw [Matrix.det_fin_two]
    have hw00 : P_mat 0 0 = x₀ := rfl
    have hw01 : P_mat 1 0 = y₀ := rfl
    have hw10 : P_mat 0 1 = c * x₀ + d * y₀ := by
      change (C *ᵥ w₀) 0 = c * x₀ + d * y₀
      simp [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, d]
    have hw11 : P_mat 1 1 = e * x₀ + f * y₀ := by
      change (C *ᵥ w₀) 1 = e * x₀ + f * y₀
      simp [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e, f]
    have hm_val : (Nat.find hP_ex : ℤ) = 1 := by exact_mod_cast hm₀_one
    rw [hw00, hw01, hw10, hw11]
    calc x₀ * (e * x₀ + f * y₀) - (c * x₀ + d * y₀) * y₀
        = -(-e * x₀ ^ 2 + (2 * c + 1) * x₀ * y₀ + d * y₀ ^ 2) := by rw [hcf]; ring
      _ = -(1 * (-e * x₀ ^ 2 + (2 * c + 1) * x₀ * y₀ + d * y₀ ^ 2)) := by ring
      _ = -((sgn * sgn) * (-e * x₀ ^ 2 + (2 * c + 1) * x₀ * y₀ + d * y₀ ^ 2)) := by rw [hsgn2]
      _ = -(sgn * Q x₀ y₀) := by simp only [Q]; ring
      _ = -sgn := by rw [hQx₀, hm_val]; norm_num
  have hP_det_sq : P_mat.det * P_mat.det = 1 := by
    rw [hP_det]; by_cases hd : 0 < d <;> simp [sgn, hd]
  let P_inv : Matrix (Fin 2) (Fin 2) ℤ := P_mat.det • Matrix.adjugate P_mat
  have hPP1 : P_mat * P_inv = 1 := by
    calc P_mat * P_inv = P_mat * (P_mat.det • Matrix.adjugate P_mat) := rfl
      _ = P_mat.det • (P_mat * Matrix.adjugate P_mat) := by rw [Matrix.mul_smul]
      _ = (P_mat.det * P_mat.det) • 1 := by rw [Matrix.mul_adjugate, smul_smul]
      _ = 1 := by rw [hP_det_sq, one_smul]
  have hPP2 : P_inv * P_mat = 1 := by
    calc P_inv * P_mat = (P_mat.det • Matrix.adjugate P_mat) * P_mat := rfl
      _ = P_mat.det • (Matrix.adjugate P_mat * P_mat) := by rw [Matrix.smul_mul]
      _ = (P_mat.det * P_mat.det) • 1 := by rw [Matrix.adjugate_mul, smul_smul]
      _ = 1 := by rw [hP_det_sq, one_smul]
  have hC2 : C ^ 2 + C + 1 = 0 := by
    have hc2_00 : (C ^ 2 + C + 1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by
      rw [Matrix.add_apply, Matrix.add_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      change c * c + d * e + c + 1 = 0
      calc c * c + d * e + c + 1 = c ^ 2 + c + 1 + d * e := by ring
        _ = 0 := by rw [hde]; ring
    have hc2_01 : (C ^ 2 + C + 1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      rw [Matrix.add_apply, Matrix.add_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      change c * d + d * f + d + 0 = 0
      rw [hcf]; ring
    have hc2_10 : (C ^ 2 + C + 1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [Matrix.add_apply, Matrix.add_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      change e * c + f * e + e + 0 = 0
      rw [hcf]; ring
    have hc2_11 : (C ^ 2 + C + 1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
      rw [Matrix.add_apply, Matrix.add_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      change e * d + f * f + f + 1 = 0
      rw [hcf]
      calc e * d + (-1 - c) * (-1 - c) + (-1 - c) + 1 = c ^ 2 + c + 1 + d * e := by ring
        _ = 0 := by rw [hde]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact hc2_00 | exact hc2_01 | exact hc2_10 | exact hc2_11
  let D_mat : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
  let D := glOfIntInv D_mat D_mat (by decide) (by decide)
  let P0 := glOfIntInv P_mat P_inv hPP1 hPP2
  refine ⟨P0 * D, ?_⟩
  apply gl_ext
  let M_target : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, -1]]
  have hCP : C * P_mat = P_mat * M_target := by
    have hCw1 : C *ᵥ w₁ = -w₀ - w₁ := by
      have h1 : (C ^ 2 + C + 1) *ᵥ w₀ = 0 := by rw [hC2, Matrix.zero_mulVec]
      have h2 : C *ᵥ w₁ + w₁ + w₀ = 0 := by
        simpa [w₁, pow_two, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec] using h1
      ext i; have hi := congr_fun h2 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
      simp only [Pi.sub_apply, Pi.neg_apply]; linarith
    have hP00 : P_mat 0 0 = w₀ 0 := rfl
    have hP01 : P_mat 0 1 = w₁ 0 := rfl
    have hP10 : P_mat 1 0 = w₀ 1 := rfl
    have hP11 : P_mat 1 1 = w₁ 1 := rfl
    have hM00 : M_target 0 0 = 0 := rfl
    have hM10 : M_target 1 0 = 1 := rfl
    have hM01 : M_target 0 1 = -1 := rfl
    have hM11 : M_target 1 1 = -1 := rfl
    have hw1_0 : (C *ᵥ w₀) 0 = w₁ 0 := rfl
    have hw1_1 : (C *ᵥ w₀) 1 = w₁ 1 := rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw1_0 hw1_1
    have hcw0 := congr_fun hCw1 0
    have hcw1 := congr_fun hCw1 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcw0 hcw1
    simp only [Pi.sub_apply, Pi.neg_apply] at hcw0 hcw1
    have hc00 : (C * P_mat) 0 0 = (P_mat * M_target) 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hP00, hP10, hP01, hM00, hM10]; linarith [hw1_0]
    have hc10 : (C * P_mat) 1 0 = (P_mat * M_target) 1 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hP00, hP10, hP11, hM00, hM10]; linarith [hw1_1]
    have hc01 : (C * P_mat) 0 1 = (P_mat * M_target) 0 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hP01, hP11, hP00, hM01, hM11]; linarith [hcw0]
    have hc11 : (C * P_mat) 1 1 = (P_mat * M_target) 1 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hP01, hP11, hP10, hM01, hM11]; linarith [hcw1]
    ext i j
    revert i j
    exact forall_fin2 (forall_fin2 hc00 hc01) (forall_fin2 hc10 hc11)
  have hPinvCP : P_inv * C * P_mat = M_target := by
    calc P_inv * C * P_mat = P_inv * (C * P_mat) := by rw [Matrix.mul_assoc]
      _ = (P_inv * P_mat) * M_target := by rw [hCP, Matrix.mul_assoc]
      _ = M_target := by rw [hPP2, Matrix.one_mul]
  simp only [mul_inv_rev, gl_mul_val, P0, D, glOfIntInv_val, glOfIntInv_inv_val]
  have hassoc : D_mat * P_inv * C * (P_mat * D_mat) = D_mat * (P_inv * C * P_mat) * D_mat := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hPinvCP]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  revert i j
  exact forall_fin2 (forall_fin2 rfl rfl) (forall_fin2 rfl rfl)

private def lift2GL (P : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv
    (Matrix.of ![![1, 0, 0], ![0, P.1 0 0, P.1 0 1], ![0, P.1 1 0, P.1 1 1]])
    (Matrix.of ![![1, 0, 0], ![0, (P⁻¹).1 0 0, (P⁻¹).1 0 1], ![0, (P⁻¹).1 1 0, (P⁻¹).1 1 1]])
    (by
      have hPP : P.1 * (P⁻¹).1 = 1 := by change (P * P⁻¹).1 = 1; simp
      have h00 := congr_fun (congr_fun hPP 0) 0
      have h01 := congr_fun (congr_fun hPP 0) 1
      have h10 := congr_fun (congr_fun hPP 1) 0
      have h11 := congr_fun (congr_fun hPP 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.one_apply]
      revert i j
      refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
        simp_all)
    (by
      have hPP : (P⁻¹).1 * P.1 = 1 := by change (P⁻¹ * P).1 = 1; simp
      have h00 := congr_fun (congr_fun hPP 0) 0
      have h01 := congr_fun (congr_fun hPP 0) 1
      have h10 := congr_fun (congr_fun hPP 1) 0
      have h11 := congr_fun (congr_fun hPP 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.one_apply]
      revert i j
      refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
        simp_all)

private theorem lift2GL_val (P : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (lift2GL P).1 =
      Matrix.of ![![1, 0, 0], ![0, P.1 0 0, P.1 0 1], ![0, P.1 1 0, P.1 1 1]] := rfl

private def lift2Hom :
    Matrix.GeneralLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 3) ℤ where
  toFun := lift2GL
  map_one' := by
    apply gl_ext
    rw [lift2GL_val, gl_one_val]
    ext i j
    revert i j
    exact forall_fin3 (forall_fin3 rfl rfl rfl) (forall_fin3 rfl rfl rfl)
      (forall_fin3 rfl rfl rfl)
  map_mul' A₁ A₂ := by
    apply gl_ext
    rw [gl_mul_val, lift2GL_val, lift2GL_val, lift2GL_val]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hmul2 : ∀ r s : Fin 2, (A₁ * A₂).1 r s = A₁.1 r 0 * A₂.1 0 s + A₁.1 r 1 * A₂.1 1 s :=
      fun r s ↦ by rw [gl_mul_val, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, hmul2]
    revert i j
    refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)

private def shift3 (k₁ k₂ : ℤ) : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv (Matrix.of ![![1, k₁, k₂], ![0, 1, 0], ![0, 0, 1]])
    (Matrix.of ![![1, -k₁, -k₂], ![0, 1, 0], ![0, 0, 1]])
    (by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.one_apply]
      revert i j
      refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
        simp)
    (by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.one_apply]
      revert i j
      refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
        simp)

private theorem shift3_conj_upper (a b k₁ k₂ : ℤ) {B₁ : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hB₁ : B₁.1 = Matrix.of ![![1, a, b], ![0, 0, 1], ![0, -1, -1]]) :
    ((shift3 k₁ k₂)⁻¹ * B₁ * shift3 k₁ k₂).1 =
      Matrix.of ![![1, a + k₁ + k₂, b - k₁ + 2 * k₂], ![0, 0, 1], ![0, -1, -1]] := by
  rw [gl_mul_val, gl_mul_val, hB₁]
  simp only [shift3, glOfIntInv_val, glOfIntInv_inv_val]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  revert i j
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring)

private def diag3Neg : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv (Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]])
    (Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]) (by decide) (by decide)

private theorem diag3Neg_conj_upper (a b : ℤ) {B₁ : Matrix.GeneralLinearGroup (Fin 3) ℤ}
    (hB₁ : B₁.1 = Matrix.of ![![1, a, b], ![0, 0, 1], ![0, -1, -1]]) :
    (diag3Neg⁻¹ * B₁ * diag3Neg).1 =
      Matrix.of ![![1, -a, -b], ![0, 0, 1], ![0, -1, -1]] := by
  rw [gl_mul_val, gl_mul_val, hB₁]
  simp only [diag3Neg, glOfIntInv_val, glOfIntInv_inv_val]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  revert i j
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring)

private def mat10m1 : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv (Matrix.of ![![1, 0, -1], ![0, 0, 1], ![0, -1, -1]])
    (Matrix.of ![![1, 1, 0], ![0, -1, -1], ![0, 1, 0]]) (by decide) (by decide)

private def conjW : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  glOfIntInv (Matrix.of ![![3, 1, -1], ![1, 0, 0], ![1, 0, -1]])
    (Matrix.of ![![0, 1, 0], ![1, -2, -1], ![0, 1, -1]]) (by decide) (by decide)

private theorem conjW_mat10m1 : conjW * mat10m1 * conjW⁻¹ = sym3One := by
  apply gl_ext
  have hsym : sym3One.1 = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![1, -1, -1]] := rfl
  simp only [conjW, mat10m1, gl_mul_val, glOfIntInv_val, glOfIntInv_inv_val, hsym]
  decide

/-- Every matrix `G ∈ GL₃(ℤ)` satisfying `G ^ 3 = 1`, `tr G = 0`, and `det G = 1` is
`GL₃(ℤ)`-conjugate to either `sym3Zero` or `sym3One`. -/
theorem exists_normal_form_order3_three (G : Matrix.GeneralLinearGroup (Fin 3) ℤ)
    (hpow3 : G ^ 3 = 1) (htr : Matrix.trace G.1 = 0) (hdet : G.1.det = 1) :
    ∃ X : Matrix.GeneralLinearGroup (Fin 3) ℤ,
      X⁻¹ * G * X = sym3Zero ∨ X⁻¹ * G * X = sym3One := by
  obtain ⟨u, hu_prim, hu_fix⟩ := exists_primitive_fixed_vec_three G hpow3 htr hdet
  obtain ⟨Q, hQ⟩ := primitive_basis_from_fixed_vec_three u hu_prim
  let B := Q⁻¹ * G * Q
  have hB0 : B.1 *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    have h1 : G.1 *ᵥ (Q.1 *ᵥ ![1, 0, 0]) = Q.1 *ᵥ ![1, 0, 0] := by rw [hQ, hu_fix]
    have h2 := congr_arg ((Q⁻¹).1 *ᵥ ·) h1
    simpa [B, Matrix.mulVec_mulVec, mul_assoc] using h2
  have hB_col0 : B.1 0 0 = 1 ∧ B.1 1 0 = 0 ∧ B.1 2 0 = 0 := by
    have h0 : B.1 0 0 * 1 + B.1 0 1 * 0 + B.1 0 2 * 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hB0 0
    have h1 : B.1 1 0 * 1 + B.1 1 1 * 0 + B.1 1 2 * 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hB0 1
    have h2 : B.1 2 0 * 1 + B.1 2 1 * 0 + B.1 2 2 * 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congr_fun hB0 2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB_tr : Matrix.trace B.1 = 0 := by
    have h1 : (Q⁻¹).1 * G.1 * Q.1 = B.1 := rfl
    rw [← h1, Matrix.trace_mul_cycle]
    have hQQ : Q.1 * (Q⁻¹).1 = 1 := by change (Q * Q⁻¹).1 = 1; simp
    rw [hQQ, Matrix.one_mul, htr]
  have hB_det : B.1.det = 1 := by
    have h1 : B.1.det = (Q⁻¹).1.det * G.1.det * Q.1.det := by simp [B, Matrix.det_mul, mul_assoc]
    have hQQ : (Q⁻¹).1.det * Q.1.det = 1 := by
      rw [← Matrix.det_mul]; change (Q⁻¹ * Q).1.det = 1; simp
    calc B.1.det = ((Q⁻¹).1.det * Q.1.det) * G.1.det := by rw [h1]; ring
      _ = 1 := by rw [hQQ, hdet]; norm_num
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![B.1 1 1, B.1 1 2], ![B.1 2 1, B.1 2 2]]
  have hC_tr : C 0 0 + C 1 1 = -1 := by
    have htr_B : B.1 0 0 + B.1 1 1 + B.1 2 2 = 0 := by
      rw [Matrix.trace, Fin.sum_univ_three] at hB_tr; exact hB_tr
    rw [hB_col0.1] at htr_B
    change B.1 1 1 + B.1 2 2 = -1
    omega
  have hC_det : C.det = 1 := by
    have h0 := hB_det
    rw [Matrix.det_fin_three, hB_col0.1, hB_col0.2.1, hB_col0.2.2] at h0
    rw [Matrix.det_fin_two]
    change B.1 1 1 * B.1 2 2 - B.1 1 2 * B.1 2 1 = 1
    linarith
  obtain ⟨P2, hP2⟩ := sl2_conj_order3_normal_form C hC_tr hC_det
  let B₁ := (lift2Hom P2)⁻¹ * B * lift2Hom P2
  have hB₁_eq : ∃ a b : ℤ, B₁.1 = Matrix.of ![![1, a, b], ![0, 0, 1], ![0, -1, -1]] := by
    have hP2_mat : (P2⁻¹).1 * C * P2.1 = Matrix.of ![![0, 1], ![-1, -1]] := by
      have h := congr_arg Units.val hP2
      change (P2⁻¹).1 * C * P2.1 = Matrix.of ![![0, 1], ![-1, -1]] at h
      exact h
    have h00 := congr_fun (congr_fun hP2_mat 0) 0
    have h01 := congr_fun (congr_fun hP2_mat 0) 1
    have h10 := congr_fun (congr_fun hP2_mat 1) 0
    have h11 := congr_fun (congr_fun hP2_mat 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two] at h00 h01 h10 h11
    have hC00 : C 0 0 = B.1 1 1 := rfl
    have hC01 : C 0 1 = B.1 1 2 := rfl
    have hC10 : C 1 0 = B.1 2 1 := rfl
    have hC11 : C 1 1 = B.1 2 2 := rfl
    rw [hC00, hC01, hC10, hC11] at h00 h01 h10 h11
    have h_inv : (lift2Hom P2)⁻¹ = lift2Hom (P2⁻¹) := (lift2Hom.map_inv P2).symm
    have hB₁_val : B₁.1 = (lift2Hom (P2⁻¹)).1 * B.1 * (lift2Hom P2).1 := by
      change ((lift2Hom P2)⁻¹).1 * B.1 * (lift2Hom P2).1 = _
      rw [h_inv]
    have hL00 : (lift2Hom (P2⁻¹)).1 0 0 = 1 := rfl
    have hL01 : (lift2Hom (P2⁻¹)).1 0 1 = 0 := rfl
    have hL02 : (lift2Hom (P2⁻¹)).1 0 2 = 0 := rfl
    have hL10 : (lift2Hom (P2⁻¹)).1 1 0 = 0 := rfl
    have hL11 : (lift2Hom (P2⁻¹)).1 1 1 = (P2⁻¹).1 0 0 := rfl
    have hL12 : (lift2Hom (P2⁻¹)).1 1 2 = (P2⁻¹).1 0 1 := rfl
    have hL20 : (lift2Hom (P2⁻¹)).1 2 0 = 0 := rfl
    have hL21 : (lift2Hom (P2⁻¹)).1 2 1 = (P2⁻¹).1 1 0 := rfl
    have hL22 : (lift2Hom (P2⁻¹)).1 2 2 = (P2⁻¹).1 1 1 := rfl
    have hR00 : (lift2Hom P2).1 0 0 = 1 := rfl
    have hR01 : (lift2Hom P2).1 0 1 = 0 := rfl
    have hR02 : (lift2Hom P2).1 0 2 = 0 := rfl
    have hR10 : (lift2Hom P2).1 1 0 = 0 := rfl
    have hR11 : (lift2Hom P2).1 1 1 = P2.1 0 0 := rfl
    have hR12 : (lift2Hom P2).1 1 2 = P2.1 0 1 := rfl
    have hR20 : (lift2Hom P2).1 2 0 = 0 := rfl
    have hR21 : (lift2Hom P2).1 2 1 = P2.1 1 0 := rfl
    have hR22 : (lift2Hom P2).1 2 2 = P2.1 1 1 := rfl
    have hb00 : B₁.1 0 0 = 1 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL00, hL01, hL02, hR00, hR10, hR20, hB_col0.1, hB_col0.2.1, hB_col0.2.2]
      norm_num
    have hb10 : B₁.1 1 0 = 0 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL10, hL11, hL12, hR00, hR10, hR20, hB_col0.1, hB_col0.2.1, hB_col0.2.2]
      norm_num
    have hb11 : B₁.1 1 1 = 0 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL10, hL11, hL12, hR01, hR11, hR21, hB_col0.2.1, hB_col0.2.2]
      calc (0 * B.1 0 0 + (P2⁻¹).1 0 0 * 0 + (P2⁻¹).1 0 1 * 0) * 0 +
            (0 * B.1 0 1 + (P2⁻¹).1 0 0 * B.1 1 1 + (P2⁻¹).1 0 1 * B.1 2 1) * P2.1 0 0 +
            (0 * B.1 0 2 + (P2⁻¹).1 0 0 * B.1 1 2 + (P2⁻¹).1 0 1 * B.1 2 2) * P2.1 1 0
          = ((P2⁻¹).1 0 0 * B.1 1 1 + (P2⁻¹).1 0 1 * B.1 2 1) * P2.1 0 0 +
            ((P2⁻¹).1 0 0 * B.1 1 2 + (P2⁻¹).1 0 1 * B.1 2 2) * P2.1 1 0 := by ring
        _ = (Matrix.of ![![0, 1], ![-1, -1]]) 0 0 := h00
        _ = 0 := rfl
    have hb12 : B₁.1 1 2 = 1 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL10, hL11, hL12, hR02, hR12, hR22, hB_col0.2.1, hB_col0.2.2]
      calc (0 * B.1 0 0 + (P2⁻¹).1 0 0 * 0 + (P2⁻¹).1 0 1 * 0) * 0 +
            (0 * B.1 0 1 + (P2⁻¹).1 0 0 * B.1 1 1 + (P2⁻¹).1 0 1 * B.1 2 1) * P2.1 0 1 +
            (0 * B.1 0 2 + (P2⁻¹).1 0 0 * B.1 1 2 + (P2⁻¹).1 0 1 * B.1 2 2) * P2.1 1 1
          = ((P2⁻¹).1 0 0 * B.1 1 1 + (P2⁻¹).1 0 1 * B.1 2 1) * P2.1 0 1 +
            ((P2⁻¹).1 0 0 * B.1 1 2 + (P2⁻¹).1 0 1 * B.1 2 2) * P2.1 1 1 := by ring
        _ = (Matrix.of ![![0, 1], ![-1, -1]]) 0 1 := h01
        _ = 1 := rfl
    have hb20 : B₁.1 2 0 = 0 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL20, hL21, hL22, hR00, hR10, hR20, hB_col0.1, hB_col0.2.1, hB_col0.2.2]
      norm_num
    have hb21 : B₁.1 2 1 = -1 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL20, hL21, hL22, hR01, hR11, hR21, hB_col0.2.1, hB_col0.2.2]
      calc (0 * B.1 0 0 + (P2⁻¹).1 1 0 * 0 + (P2⁻¹).1 1 1 * 0) * 0 +
            (0 * B.1 0 1 + (P2⁻¹).1 1 0 * B.1 1 1 + (P2⁻¹).1 1 1 * B.1 2 1) * P2.1 0 0 +
            (0 * B.1 0 2 + (P2⁻¹).1 1 0 * B.1 1 2 + (P2⁻¹).1 1 1 * B.1 2 2) * P2.1 1 0
          = ((P2⁻¹).1 1 0 * B.1 1 1 + (P2⁻¹).1 1 1 * B.1 2 1) * P2.1 0 0 +
            ((P2⁻¹).1 1 0 * B.1 1 2 + (P2⁻¹).1 1 1 * B.1 2 2) * P2.1 1 0 := by ring
        _ = (Matrix.of ![![0, 1], ![-1, -1]]) 1 0 := h10
        _ = -1 := rfl
    have hb22 : B₁.1 2 2 = -1 := by
      rw [hB₁_val, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      rw [hL20, hL21, hL22, hR02, hR12, hR22, hB_col0.2.1, hB_col0.2.2]
      calc (0 * B.1 0 0 + (P2⁻¹).1 1 0 * 0 + (P2⁻¹).1 1 1 * 0) * 0 +
            (0 * B.1 0 1 + (P2⁻¹).1 1 0 * B.1 1 1 + (P2⁻¹).1 1 1 * B.1 2 1) * P2.1 0 1 +
            (0 * B.1 0 2 + (P2⁻¹).1 1 0 * B.1 1 2 + (P2⁻¹).1 1 1 * B.1 2 2) * P2.1 1 1
          = ((P2⁻¹).1 1 0 * B.1 1 1 + (P2⁻¹).1 1 1 * B.1 2 1) * P2.1 0 1 +
            ((P2⁻¹).1 1 0 * B.1 1 2 + (P2⁻¹).1 1 1 * B.1 2 2) * P2.1 1 1 := by ring
        _ = (Matrix.of ![![0, 1], ![-1, -1]]) 1 1 := h11
        _ = -1 := rfl
    refine ⟨B₁.1 0 1, B₁.1 0 2, ?_⟩
    ext i j
    revert i j
    exact forall_fin3 (forall_fin3 hb00 rfl rfl) (forall_fin3 hb10 hb11 hb12)
      (forall_fin3 hb20 hb21 hb22)
  rcases hB₁_eq with ⟨a, b, hB₁_mat⟩
  have hr_cases : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · let k₂ : ℤ := -(a + b) / 3
    let k₁ : ℤ := -a - k₂
    have h01 : a + k₁ + k₂ = 0 := by omega
    have h02 : b - k₁ + 2 * k₂ = 0 := by omega
    refine ⟨Q * lift2Hom P2 * shift3 k₁ k₂, Or.inl ?_⟩
    have hMid : (shift3 k₁ k₂)⁻¹ * B₁ * shift3 k₁ k₂ = sym3Zero := by
      apply gl_ext
      rw [shift3_conj_upper a b k₁ k₂ hB₁_mat, h01, h02, sym3Zero_val]
      rfl
    calc (Q * lift2Hom P2 * shift3 k₁ k₂)⁻¹ * G * (Q * lift2Hom P2 * shift3 k₁ k₂)
        = (shift3 k₁ k₂)⁻¹ * B₁ * shift3 k₁ k₂ := by dsimp only [B₁, B]; group
      _ = sym3Zero := hMid
  · let k₂ : ℤ := (a + b - 1) / 3
    let k₁ : ℤ := a - k₂
    have h01 : -a + k₁ + k₂ = 0 := by omega
    have h02 : -b - k₁ + 2 * k₂ = -1 := by omega
    refine ⟨Q * lift2Hom P2 * diag3Neg * shift3 k₁ k₂ * conjW⁻¹, Or.inr ?_⟩
    have hD₃B₁ := diag3Neg_conj_upper a b hB₁_mat
    have hMid : (shift3 k₁ k₂)⁻¹ * (diag3Neg⁻¹ * B₁ * diag3Neg) * shift3 k₁ k₂ = mat10m1 := by
      apply gl_ext
      rw [shift3_conj_upper (-a) (-b) k₁ k₂ hD₃B₁, h01, h02]
      rfl
    calc (Q * lift2Hom P2 * diag3Neg * shift3 k₁ k₂ * conjW⁻¹)⁻¹ * G *
          (Q * lift2Hom P2 * diag3Neg * shift3 k₁ k₂ * conjW⁻¹)
        = conjW * ((shift3 k₁ k₂)⁻¹ * (diag3Neg⁻¹ * B₁ * diag3Neg) * shift3 k₁ k₂) * conjW⁻¹ := by
          dsimp only [B₁, B]; group
      _ = conjW * mat10m1 * conjW⁻¹ := by rw [hMid]
      _ = sym3One := conjW_mat10m1
  · let k₂ : ℤ := (-1 - (a + b)) / 3
    let k₁ : ℤ := -a - k₂
    have h01 : a + k₁ + k₂ = 0 := by omega
    have h02 : b - k₁ + 2 * k₂ = -1 := by omega
    refine ⟨Q * lift2Hom P2 * shift3 k₁ k₂ * conjW⁻¹, Or.inr ?_⟩
    have hMid : (shift3 k₁ k₂)⁻¹ * B₁ * shift3 k₁ k₂ = mat10m1 := by
      apply gl_ext
      rw [shift3_conj_upper a b k₁ k₂ hB₁_mat, h01, h02]
      rfl
    calc (Q * lift2Hom P2 * shift3 k₁ k₂ * conjW⁻¹)⁻¹ * G *
          (Q * lift2Hom P2 * shift3 k₁ k₂ * conjW⁻¹)
        = conjW * ((shift3 k₁ k₂)⁻¹ * B₁ * shift3 k₁ k₂) * conjW⁻¹ := by
          dsimp only [B₁, B]; group
      _ = conjW * mat10m1 * conjW⁻¹ := by rw [hMid]
      _ = sym3One := conjW_mat10m1

end Papers.arxiv_2205_15384
