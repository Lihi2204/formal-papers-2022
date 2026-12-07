module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v2), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2210_05046.Defs

/-!
# Multi-Input Brunovsky Canonical Form and Simultaneous Koopman Invariance

This module formalizes the multi-input feedback linearization extension (block-diagonal Brunovsky
canonical form, Kalman controllability, decoupling matrix, and per-channel plus simultaneous
closed-loop Koopman subspace invariance) for `arXiv:2210.05046v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05046.MimoIdx`, `Papers.arxiv_2210_05046.mimoBrunovskyA`,
  `Papers.arxiv_2210_05046.mimoBrunovskyB`: stacked channel-state sigma index and multi-input
  block-diagonal Brunovsky canonical matrices `A_c` and `B_c`.
* `Papers.arxiv_2210_05046.isControllable_mimoBrunovsky`: Kalman controllability of every
  multi-input Brunovsky canonical pair `(mimoBrunovskyA r, mimoBrunovskyB r)`.
* `Papers.arxiv_2210_05046.mimoClosedLoopField`,
  `Papers.arxiv_2210_05046.mimoDecouplingMatrix`,
  `Papers.arxiv_2210_05046.mimo_koopman_subspaces_invariant_and_brunovsky`,
  `Papers.arxiv_2210_05046.not_isUnit_mimoDecouplingMatrix_of_const_output`,
  `Papers.arxiv_2210_05046.remark1_scalar_output_counterexample`,
  `Papers.arxiv_2210_05046.mimo_koopman_witness_fin2`: multi-input
  closed-loop vector field, `m × m` Lie-derivative decoupling matrix, per-channel and simultaneous
  Koopman subspace invariance, block-diagonal Brunovsky closed-loop dynamics, single-output
  counterexamples, and a concrete `m = 2` witness.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v2`):
  - Subsection III-A, Remark 1 (*Multiple Inputs*, lines 835–858).

## Formalization notes

* Remark 1 (`main_2.tex:835-858`) writes a single scalar observable `h` with relative degree
  `r_i` for each of the `m` inputs. Multi-input decoupling into `m` Brunovsky blocks `A_c, B_c`
  requires an `m`-component vector output `h : Fin m → E → ℝ` with invertible decoupling matrix
  `mimoDecouplingMatrix` (`mimo_koopman_subspaces_invariant_and_brunovsky`); see
  `not_isUnit_mimoDecouplingMatrix_of_const_output` and `remark1_scalar_output_counterexample`
  for formal disproofs of the single-scalar-output formulation, and `mimo_koopman_witness_fin2`
  for a concrete `m = 2` witness.
-/

public section

namespace Papers.arxiv_2210_05046

open Set Matrix

section MultipleInputs

/-- Sigma index `Σ i : Fin m, Fin (r i)` enumerating stacked Brunovsky coordinates across `m`
channels with relative degrees `r : Fin m → ℕ`. -/
abbrev MimoIdx {m : ℕ} (r : Fin m → ℕ) : Type :=
  Σ i : Fin m, Fin (r i)

/-- Multi-input block-diagonal Brunovsky shift matrix `A_c = blkdiag(A_1, ..., A_m)`. -/
def mimoBrunovskyA {m : ℕ} (r : Fin m → ℕ) : Matrix (MimoIdx r) (MimoIdx r) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then brunovskyA (r p.1) p.2 (h ▸ q.2) else 0

theorem mimoBrunovskyA_def {m : ℕ} (r : Fin m → ℕ) :
    mimoBrunovskyA r =
      Matrix.of fun p q ↦ if h : p.1 = q.1 then brunovskyA (r p.1) p.2 (h ▸ q.2) else 0 := by
  rfl

@[simp, grind =]
theorem mimoBrunovskyA_diag {m : ℕ} (r : Fin m → ℕ) (i : Fin m) (a b : Fin (r i)) :
    mimoBrunovskyA r ⟨i, a⟩ ⟨i, b⟩ = brunovskyA (r i) a b := by
  simp [mimoBrunovskyA_def]

@[simp, grind =]
theorem mimoBrunovskyA_offDiag {m : ℕ} (r : Fin m → ℕ) {p q : MimoIdx r} (h : p.1 ≠ q.1) :
    mimoBrunovskyA r p q = 0 := by
  simp [mimoBrunovskyA_def, h]

/-- Multi-input block-diagonal Brunovsky input matrix `B_c = blkdiag(B_1, ..., B_m)`. -/
def mimoBrunovskyB {m : ℕ} (r : Fin m → ℕ) : Matrix (MimoIdx r) (Fin m) ℝ :=
  Matrix.of fun p j ↦ if p.1 = j then brunovskyBVec (r p.1) p.2 else 0

theorem mimoBrunovskyB_def {m : ℕ} (r : Fin m → ℕ) :
    mimoBrunovskyB r =
      Matrix.of fun p j ↦ if p.1 = j then brunovskyBVec (r p.1) p.2 else 0 := by rfl

@[simp, grind =]
theorem mimoBrunovskyB_apply {m : ℕ} (r : Fin m → ℕ) (p : MimoIdx r) (j : Fin m) :
    mimoBrunovskyB r p j = if p.1 = j then brunovskyBVec (r p.1) p.2 else 0 := by rfl

private lemma mimoBrunovskyA_mulVec_apply {m : ℕ} (r : Fin m → ℕ) (z : MimoIdx r → ℝ)
    (p : MimoIdx r) :
    (mimoBrunovskyA r *ᵥ z) p =
      (brunovskyA (r p.1) *ᵥ fun b : Fin (r p.1) ↦ z ⟨p.1, b⟩) p.2 := by
  rcases p with ⟨i, a⟩
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [mimoBrunovskyA_offDiag r hji.symm, zero_mul]
  · intro habs; exact absurd (Finset.mem_univ i) habs

private lemma mimoBrunovskyB_mulVec_apply {m : ℕ} (r : Fin m → ℕ) (v : Fin m → ℝ)
    (p : MimoIdx r) :
    (mimoBrunovskyB r *ᵥ v) p = brunovskyBVec (r p.1) p.2 * v p.1 := by
  simp only [mulVec, dotProduct, mimoBrunovskyB_apply]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro j _ hjp
    simp [hjp.symm]
  · intro habs; exact absurd (Finset.mem_univ p.1) habs

/-- Every multi-input Brunovsky canonical pair `(mimoBrunovskyA r, mimoBrunovskyB r)` is
Kalman-controllable. -/
theorem isControllable_mimoBrunovsky {m : ℕ} (r : Fin m → ℕ) :
    Matrix.IsControllable (mimoBrunovskyA r) (mimoBrunovskyB r) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro z
  have hz_sum : z = ∑ p : MimoIdx r, z p • Pi.single p (1 : ℝ) := by
    ext q; simp [Pi.single_apply]
  rw [hz_sum]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (z p) ?_
  rcases p with ⟨i, a⟩
  have ha_lt : (a : ℕ) < r i := a.isLt
  have hpow : ∀ k : ℕ, (hk : k < r i) →
      ((mimoBrunovskyA r) ^ k * mimoBrunovskyB r) *ᵥ Pi.single i (1 : ℝ) =
        Pi.single (⟨i, ⟨r i - 1 - k, by omega⟩⟩ : MimoIdx r) (1 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [pow_zero, Matrix.one_mul]
      ext ⟨j, b⟩
      have hb_lt : (b : ℕ) < r j := b.isLt
      rw [mimoBrunovskyB_mulVec_apply]
      by_cases hji : j = i
      · subst hji
        have hb_iff : (b = ⟨r j - 1, by omega⟩) ↔ (b : ℕ) + 1 = r j := by
          rw [Fin.ext_iff]
          dsimp
          omega
        simp [Pi.single_apply, brunovskyBVec_apply, hb_iff]
      · simp [hji]
    | succ k ih =>
      intro hk
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ih (by omega)]
      ext ⟨j, b⟩
      have hb_lt : (b : ℕ) < r j := b.isLt
      rw [mimoBrunovskyA_mulVec_apply, brunovskyA_mulVec_apply]
      dsimp only
      by_cases hji : j = i
      · subst hji
        split_ifs with hlt
        · have hb_iff :
              ((⟨(b : ℕ) + 1, hlt⟩ : Fin (r j)) = ⟨r j - 1 - k, by omega⟩) ↔
                b = ⟨r j - 1 - (k + 1), by omega⟩ := by
            rw [Fin.ext_iff, Fin.ext_iff]
            dsimp
            omega
          simp [Pi.single_apply, hb_iff]
        · have hne : (⟨j, b⟩ : MimoIdx r) ≠ ⟨j, ⟨r j - 1 - (k + 1), by omega⟩⟩ := by
            intro heq
            rcases Sigma.mk.inj_iff.mp heq with ⟨-, hbeq⟩
            have hval : (b : ℕ) = r j - 1 - (k + 1) := by
              have hfin : b = ⟨r j - 1 - (k + 1), by omega⟩ := eq_of_heq hbeq
              rw [Fin.ext_iff] at hfin
              simpa using hfin
            omega
          rw [Pi.single_eq_of_ne hne]
      · simp [hji]
  have ha_eq : (⟨i, a⟩ : MimoIdx r) =
      ⟨i, ⟨r i - 1 - (r i - 1 - (a : ℕ)), by omega⟩⟩ := by
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    dsimp
    omega
  rw [ha_eq, ← hpow (r i - 1 - (a : ℕ)) (by omega)]
  exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ _ _

/-- Multi-input closed-loop vector field `f(x) + ∑ j, α(x)_j • g_j(x)`. -/
def mimoClosedLoopField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (G_vf : Fin m → E → E) (α : E → Fin m → ℝ) (x : E) : E :=
  f x + ∑ j : Fin m, α x j • G_vf j x

theorem mimoClosedLoopField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (G_vf : Fin m → E → E) (α : E → Fin m → ℝ) :
    mimoClosedLoopField f G_vf α = fun x ↦ f x + ∑ j : Fin m, α x j • G_vf j x := by rfl

@[simp, grind =]
theorem mimoClosedLoopField_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (G_vf : Fin m → E → E) (α : E → Fin m → ℝ) (x : E) :
    mimoClosedLoopField f G_vf α x = f x + ∑ j : Fin m, α x j • G_vf j x := by rfl

/-- Multi-input `m × m` decoupling matrix `(i, j) ↦ L_{g_j} (L_f^{r_i - 1} h_i)(x)`. -/
noncomputable def mimoDecouplingMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (f : E → E) (G_vf : Fin m → E → E) (r : Fin m → ℕ) (h : Fin m → E → ℝ) (x : E) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ lieDeriv (G_vf j) ((lieDeriv f)^[r i - 1] (h i)) x

theorem mimoDecouplingMatrix_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (G_vf : Fin m → E → E) (r : Fin m → ℕ) (h : Fin m → E → ℝ) :
    mimoDecouplingMatrix f G_vf r h =
      fun x ↦ Matrix.of fun i j ↦ lieDeriv (G_vf j) ((lieDeriv f)^[r i - 1] (h i)) x := by rfl

@[simp, grind =]
theorem mimoDecouplingMatrix_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (f : E → E) (G_vf : Fin m → E → E) (r : Fin m → ℕ) (h : Fin m → E → ℝ) (x : E)
    (i j : Fin m) :
    mimoDecouplingMatrix f G_vf r h x i j =
      lieDeriv (G_vf j) ((lieDeriv f)^[r i - 1] (h i)) x := by rfl

private lemma koopmanGenOn_sum_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (V : ι → E → E) (U : Set E) :
    koopmanGenOn (fun y ↦ ∑ j ∈ s, V j y) U = ∑ j ∈ s, koopmanGenOn (V j) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change koopmanGenOn 0 U = 0
    exact koopmanGenOn_zero_left U
  | @insert j s hj ih =>
    have hfun : (fun y ↦ ∑ k ∈ insert j s, V k y) = V j + fun y ↦ ∑ k ∈ s, V k y := by
      ext y; simp [Finset.sum_insert hj]
    rw [hfun, koopmanGenOn_add_left, ih, Finset.sum_insert hj]

private lemma lieDeriv_sum_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (V : ι → E → E) (φ : E → ℝ) (x : E) :
    lieDeriv (fun y ↦ ∑ j ∈ s, V j y) φ x = ∑ j ∈ s, lieDeriv (V j) φ x := by
  simp [lieDeriv_apply, map_sum]

/-- Multi-input closed-loop Koopman subspace invariance (per-channel and simultaneous across all
channels) and block-diagonal Brunovsky dynamics under decoupling feedback. -/
theorem mimo_koopman_subspaces_invariant_and_brunovsky {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {U : Set E} (hU : IsOpen U) {f : E → E} {G_vf : Fin m → E → E}
    {r : Fin m → ℕ} {h : Fin m → E → ℝ} (hr : ∀ i, 1 ≤ r i)
    (hf : ∀ i, ContDiffOn ℝ (r i - 1 : ℕ) f U) (hh : ∀ i, ContDiffOn ℝ (r i : ℕ) (h i) U)
    (hzero : ∀ i j k, k + 1 < r i → ∀ x ∈ U, lieDeriv (G_vf j) ((lieDeriv f)^[k] (h i)) x = 0)
    (hunit : ∀ x ∈ U, IsUnit (mimoDecouplingMatrix f G_vf r h x)) :
    let α : E → Fin m → ℝ :=
      fun x ↦ -(mimoDecouplingMatrix f G_vf r h x)⁻¹ *ᵥ fun i ↦ (lieDeriv f)^[r i] (h i) x
    let z : E → MimoIdx r → ℝ := fun x p ↦ stateTransform f (r p.1) (h p.1) x p.2
    (∀ i : Fin m,
      IsInvariantSubspace (koopmanGenOn (mimoClosedLoopField f G_vf α) U)
        (cyclicSubspace (koopmanGenOn f U) (r i) (U.domRestrict (h i)))) ∧
      IsInvariantSubspace (koopmanGenOn (mimoClosedLoopField f G_vf α) U)
        (⨆ i : Fin m, cyclicSubspace (koopmanGenOn f U) (r i) (U.domRestrict (h i))) ∧
      ∀ (v : Fin m → ℝ), ∀ x ∈ U, ∀ p : MimoIdx r,
        lieDeriv
          (fun y ↦ f y + ∑ j : Fin m,
            (α y j + ((mimoDecouplingMatrix f G_vf r h y)⁻¹ *ᵥ v) j) • G_vf j y)
          (fun y ↦ z y p) x =
            (mimoBrunovskyA r *ᵥ z x + mimoBrunovskyB r *ᵥ v) p := by
  intro α z
  have hcancel_D : ∀ x ∈ U,
      mimoDecouplingMatrix f G_vf r h x * (mimoDecouplingMatrix f G_vf r h x)⁻¹ = 1 :=
    fun x hx ↦ Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hunit x hx))
  have hα_mul : ∀ x ∈ U, ∀ i : Fin m,
      (mimoDecouplingMatrix f G_vf r h x *ᵥ α x) i = -(lieDeriv f)^[r i] (h i) x := by
    intro x hx i
    dsimp only [α]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hcancel_D x hx,
      Matrix.one_mulVec]
    rfl
  have hinv_each : ∀ i : Fin m,
      IsInvariantSubspace (koopmanGenOn (mimoClosedLoopField f G_vf α) U)
        (cyclicSubspace (koopmanGenOn f U) (r i) (U.domRestrict (h i))) := by
    intro i
    rw [isInvariantSubspace_def, cyclicSubspace_def, Submodule.map_span_le]
    rintro _ ⟨k, rfl⟩
    change koopmanGenOn (mimoClosedLoopField f G_vf α) U
      (((koopmanGenOn f U) ^ (k : ℕ)) (U.domRestrict (h i))) ∈
        Submodule.span ℝ (Set.range fun q : Fin (r i) ↦
          ((koopmanGenOn f U) ^ (q : ℕ)) (U.domRestrict (h i)))
    rw [koopmanGenOn_pow_restrict_of_contDiffOn f hU
      ((hf i).of_le (by norm_cast; omega)) ((hh i).of_le (by norm_cast; omega))]
    have hc1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[(k : ℕ)] (h i)) U := by
      refine contDiffOn_lieDeriv_iterate hU 1 (k : ℕ) ((hf i).of_le ?_) ((hh i).of_le ?_) <;>
      · norm_cast; omega
    have hmimo_eval : ∀ x : U,
        koopmanGenOn (mimoClosedLoopField f G_vf α) U
          (U.domRestrict ((lieDeriv f)^[(k : ℕ)] (h i))) x =
            (lieDeriv f)^[(k : ℕ) + 1] (h i) x.1 +
              ∑ j : Fin m, α x.1 j * lieDeriv (G_vf j) ((lieDeriv f)^[(k : ℕ)] (h i)) x.1 := by
      intro x
      have hdiff : DifferentiableAt ℝ ((lieDeriv f)^[(k : ℕ)] (h i)) x.1 :=
        (hc1.contDiffAt (hU.mem_nhds x.2)).differentiableAt one_ne_zero
      have hdecomp : mimoClosedLoopField f G_vf α =
          f + fun y ↦ ∑ j : Fin m, α y j • G_vf j y := by
        ext y; exact mimoClosedLoopField_apply f G_vf α y
      rw [hdecomp, koopmanGenOn_add_left, LinearMap.add_apply, Pi.add_apply,
        koopmanGenOn_restrict_apply f hU x hdiff, ← lieDeriv_iterate_succ_apply,
        koopmanGenOn_sum_left]
      simp only [LinearMap.sum_apply, Finset.sum_apply,
        koopmanGenOn_restrict_apply _ hU x hdiff, lieDeriv_smul_left]
    by_cases hlt : (k : ℕ) + 1 < r i
    · have heq : koopmanGenOn (mimoClosedLoopField f G_vf α) U
          (U.domRestrict ((lieDeriv f)^[(k : ℕ)] (h i))) =
            ((koopmanGenOn f U) ^ ((k : ℕ) + 1)) (U.domRestrict (h i)) := by
        rw [koopmanGenOn_pow_restrict_of_contDiffOn f hU
          ((hf i).of_le (by norm_cast; omega)) ((hh i).of_le (by norm_cast; omega))]
        ext x
        rw [hmimo_eval x]
        have hsum0 : ∑ j : Fin m,
            α x.1 j * lieDeriv (G_vf j) ((lieDeriv f)^[(k : ℕ)] (h i)) x.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hzero i j (k : ℕ) hlt x.1 x.2, mul_zero]
        rw [hsum0, add_zero]
        rfl
      rw [heq]
      exact Submodule.subset_span ⟨⟨(k : ℕ) + 1, hlt⟩, rfl⟩
    · have hk_eq : (k : ℕ) = r i - 1 := by omega
      have hri_eq : (r i - 1) + 1 = r i := Nat.sub_add_cancel (hr i)
      have heq0 : koopmanGenOn (mimoClosedLoopField f G_vf α) U
          (U.domRestrict ((lieDeriv f)^[(k : ℕ)] (h i))) = 0 := by
        ext x
        rw [hmimo_eval x, hk_eq, hri_eq]
        have hsum :
            ∑ j : Fin m, α x.1 j * lieDeriv (G_vf j) ((lieDeriv f)^[r i - 1] (h i)) x.1 =
              (mimoDecouplingMatrix f G_vf r h x.1 *ᵥ α x.1) i := by
          simp [mulVec, dotProduct, mul_comm]
        rw [hsum, hα_mul x.1 x.2 i, add_neg_cancel]
        rfl
      rw [heq0]
      exact Submodule.zero_mem _
  have hinv_sup : IsInvariantSubspace (koopmanGenOn (mimoClosedLoopField f G_vf α) U)
      (⨆ i : Fin m, cyclicSubspace (koopmanGenOn f U) (r i) (U.domRestrict (h i))) := by
    rw [isInvariantSubspace_def, Submodule.map_iSup]
    exact iSup_mono fun i ↦ isInvariantSubspace_def _ _ |>.mp (hinv_each i)
  refine ⟨hinv_each, hinv_sup, fun v x hx p ↦ ?_⟩
  rcases p with ⟨i, a⟩
  have hfun : (fun y ↦ z y ⟨i, a⟩) = (lieDeriv f)^[(a : ℕ)] (h i) := by
    ext y; exact stateTransform_apply f (r i) (h i) y a
  have hv_add : (fun y ↦ f y + ∑ j : Fin m,
      (α y j + ((mimoDecouplingMatrix f G_vf r h y)⁻¹ *ᵥ v) j) • G_vf j y) =
        f + fun y ↦ ∑ j : Fin m,
          (α y j + ((mimoDecouplingMatrix f G_vf r h y)⁻¹ *ᵥ v) j) • G_vf j y := by
    ext y; rfl
  rw [hfun, hv_add, lieDeriv_add_left, lieDeriv_sum_left, ← lieDeriv_iterate_succ_apply]
  simp only [lieDeriv_smul_left, Pi.add_apply, mimoBrunovskyA_mulVec_apply,
    mimoBrunovskyB_mulVec_apply, brunovskyA_mulVec_apply, brunovskyBVec_apply]
  change (lieDeriv f)^[(a : ℕ) + 1] (h i) x +
      ∑ j : Fin m, (α x j + ((mimoDecouplingMatrix f G_vf r h x)⁻¹ *ᵥ v) j) *
        lieDeriv (G_vf j) ((lieDeriv f)^[(a : ℕ)] (h i)) x =
      (if hlt : (a : ℕ) + 1 < r i then z x ⟨i, ⟨(a : ℕ) + 1, hlt⟩⟩ else 0) +
        (if (a : ℕ) + 1 = r i then 1 else 0) * v i
  split_ifs with hlt heq1 heq2
  · exfalso; omega
  · have hsum0 : ∑ j : Fin m, (α x j + ((mimoDecouplingMatrix f G_vf r h x)⁻¹ *ᵥ v) j) *
        lieDeriv (G_vf j) ((lieDeriv f)^[(a : ℕ)] (h i)) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hzero i j (a : ℕ) hlt x hx, mul_zero]
    rw [hsum0, add_zero, zero_mul, add_zero]
    exact (stateTransform_apply f (r i) (h i) x ⟨(a : ℕ) + 1, hlt⟩).symm
  · have ha_eq : (a : ℕ) = r i - 1 := by omega
    have hri_eq : (r i - 1) + 1 = r i := Nat.sub_add_cancel (hr i)
    rw [ha_eq, hri_eq, zero_add, one_mul]
    have hsum : ∑ j : Fin m, (α x j + ((mimoDecouplingMatrix f G_vf r h x)⁻¹ *ᵥ v) j) *
        lieDeriv (G_vf j) ((lieDeriv f)^[r i - 1] (h i)) x =
          (mimoDecouplingMatrix f G_vf r h x *ᵥ α x) i +
            (mimoDecouplingMatrix f G_vf r h x *ᵥ
              ((mimoDecouplingMatrix f G_vf r h x)⁻¹ *ᵥ v)) i := by
      rw [← Pi.add_apply, ← Matrix.mulVec_add]
      simp [mulVec, dotProduct, mul_comm, Pi.add_apply]
    rw [hsum, hα_mul x hx i, Matrix.mulVec_mulVec, hcancel_D x hx, Matrix.one_mulVec]
    ring
  · exfalso
    have := a.2
    omega

/-- If a single scalar observable `h` is shared across two channels `i ≠ j` with equal relative
degree `r i = r j`, then rows `i` and `j` of `mimoDecouplingMatrix` coincide, so the decoupling
matrix has zero determinant and is not a unit. -/
theorem not_isUnit_mimoDecouplingMatrix_of_const_output {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (f : E → E) (G_vf : Fin m → E → E) (r : Fin m → ℕ)
    (h : E → ℝ) (x : E) {i j : Fin m} (hij : i ≠ j) (hr : r i = r j) :
    (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x).det = 0 ∧
      ¬ IsUnit (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x) := by
  have hrow : mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x i =
      mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x j := by
    ext k
    simp [mimoDecouplingMatrix_apply, hr]
  have hdet : (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x).det = 0 :=
    Matrix.det_zero_of_row_eq hij hrow
  refine ⟨hdet, fun hu ↦ ?_⟩
  have hunitDet : IsUnit (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [hdet] at hunitDet
  exact not_isUnit_zero hunitDet

/-- Disproof of the literal single-scalar-output formulation in Remark 1 (`main_2.tex:835-858`)
for `m = 2` and `r = ![1, 1]` on `ℝ²`: for any `(f, G_vf, h, x)`, the single-output decoupling
matrix is singular, and no feedback `u = α + β v` can yield
`mimoBrunovskyA r *ᵥ z + mimoBrunovskyB r *ᵥ v` simultaneously across both channels. -/
theorem remark1_scalar_output_counterexample
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G_vf : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let r : Fin 2 → ℕ := ![1, 1]
    (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x).det = 0 ∧
      ¬ IsUnit (mimoDecouplingMatrix f G_vf r (fun _ ↦ h) x) ∧
      ∀ (α : Fin 2 → ℝ) (β : Matrix (Fin 2) (Fin 2) ℝ),
        ¬ ∀ (v : Fin 2 → ℝ) (p : MimoIdx r),
          lieDeriv (fun y ↦ f y + ∑ j : Fin 2, (α j + (β *ᵥ v) j) • G_vf j y) h x =
            (mimoBrunovskyA r *ᵥ (fun _ : MimoIdx r ↦ h x) + mimoBrunovskyB r *ᵥ v) p := by
  intro r
  refine ⟨(not_isUnit_mimoDecouplingMatrix_of_const_output f G_vf r h x
      (by decide : (0 : Fin 2) ≠ 1) (by rfl)).1,
    (not_isUnit_mimoDecouplingMatrix_of_const_output f G_vf r h x
      (by decide : (0 : Fin 2) ≠ 1) (by rfl)).2,
    fun α β hdyn ↦ ?_⟩
  let v : Fin 2 → ℝ := ![1, 0]
  let p₀ : MimoIdx r := ⟨0, ⟨0, by simp [r]⟩⟩
  let p₁ : MimoIdx r := ⟨1, ⟨0, by simp [r]⟩⟩
  have h0 := hdyn v p₀
  have h1 := hdyn v p₁
  have hrhs0 : (mimoBrunovskyA r *ᵥ (fun _ : MimoIdx r ↦ h x) + mimoBrunovskyB r *ᵥ v) p₀ = 1 := by
    rw [Pi.add_apply, mimoBrunovskyA_mulVec_apply, mimoBrunovskyB_mulVec_apply]
    change (brunovskyA 1 *ᵥ fun _ : Fin 1 ↦ h x) 0 + brunovskyBVec 1 0 * v 0 = 1
    rw [brunovskyA_mulVec_apply]
    simp [brunovskyBVec_apply, v]
  have hrhs1 : (mimoBrunovskyA r *ᵥ (fun _ : MimoIdx r ↦ h x) + mimoBrunovskyB r *ᵥ v) p₁ = 0 := by
    rw [Pi.add_apply, mimoBrunovskyA_mulVec_apply, mimoBrunovskyB_mulVec_apply]
    change (brunovskyA 1 *ᵥ fun _ : Fin 1 ↦ h x) 0 + brunovskyBVec 1 0 * v 1 = 0
    rw [brunovskyA_mulVec_apply]
    simp [brunovskyBVec_apply, v]
  rw [hrhs0] at h0
  rw [hrhs1] at h1
  linarith [h0.symm.trans h1]

/-- Non-degenerate `m = 2` witness on `ℝ³` with `r = ![1, 2]` (`r₀ + r₁ = 3`), coupled drift
`f(x) = (x₁², x₂, 0)`, input fields `g₀(x) = (1, 0, x₀)` and `g₁(x) = (0, 0, 1)`, and vector
output `h(x) = (x₀, x₁)`, satisfying every hypothesis of
`mimo_koopman_subspaces_invariant_and_brunovsky` with non-diagonal invertible decoupling matrix
`![![1, 0], ![x₀, 1]]`. -/
theorem mimo_koopman_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 3)
    let f : E → E := fun x ↦ WithLp.toLp 2 ![(x 1) ^ 2, x 2, 0]
    let G_vf : Fin 2 → E → E :=
      ![fun x ↦ WithLp.toLp 2 ![1, 0, x 0], fun _ ↦ WithLp.toLp 2 ![0, 0, 1]]
    let r : Fin 2 → ℕ := ![1, 2]
    let h : Fin 2 → E → ℝ := ![fun x ↦ x 0, fun x ↦ x 1]
    (∀ i, 1 ≤ r i) ∧
      (∀ i, ContDiffOn ℝ (r i - 1 : ℕ) f Set.univ) ∧
      (∀ i, ContDiffOn ℝ (r i : ℕ) (h i) Set.univ) ∧
      (∀ i j k, k + 1 < r i → ∀ x ∈ (Set.univ : Set E),
        lieDeriv (G_vf j) ((lieDeriv f)^[k] (h i)) x = 0) ∧
      (∀ x ∈ (Set.univ : Set E),
        mimoDecouplingMatrix f G_vf r h x = Matrix.of ![![1, 0], ![x 0, 1]]) ∧
      (∀ x ∈ (Set.univ : Set E), IsUnit (mimoDecouplingMatrix f G_vf r h x)) := by
  intro E f G_vf r h
  have hr : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> simp [r]
  have hf_smooth : ContDiff ℝ (2 : ℕ) f := by
    let p1 : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    let p2 : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    let e0 : E := EuclideanSpace.single 0 1
    let e1 : E := EuclideanSpace.single 1 1
    have hfun : f = fun x : E ↦ ((p1 x) ^ 2) • e0 + p2.smulRight e1 x := by
      ext x i
      change (WithLp.toLp 2 ![(x 1) ^ 2, x 2, 0] : E) i =
        (((p1 x) ^ 2) • e0 + p2.smulRight e1 x) i
      rw [PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.smul_apply]
      dsimp only [p1, p2, e0, e1, EuclideanSpace.proj, PiLp.proj, EuclideanSpace.single,
        PiLp.single]
      fin_cases i
      · simp; rfl
      · simp; rfl
      · simp
    rw [hfun]
    exact ((p1.contDiff.pow 2).smul contDiff_const).add (p2.smulRight e1).contDiff
  have hf : ∀ i, ContDiffOn ℝ (r i - 1 : ℕ) f Set.univ := fun i ↦
    (hf_smooth.of_le (by norm_cast; fin_cases i <;> simp [r])).contDiffOn
  have hh : ∀ i, ContDiffOn ℝ (r i : ℕ) (h i) Set.univ := fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffOn
  have hcoord : ∀ (v : E → E) (c : Fin 3) (x : E),
      lieDeriv v (fun y ↦ y c) x = (v x) c := fun v c x ↦ by
    rw [lieDeriv_apply]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) c : E → ℝ) x (v x) = (v x) c
    rw [(EuclideanSpace.proj (𝕜 := ℝ) c : E →L[ℝ] ℝ).fderiv]
    rfl
  have hLf_x1 : (lieDeriv f)^[1] (h 1) = fun x : E ↦ x 2 := by
    ext x
    rw [Function.iterate_one]
    change lieDeriv f (fun y : E ↦ y 1) x = x 2
    rw [hcoord]
    rfl
  have hzero : ∀ i j k, k + 1 < r i → ∀ x ∈ (Set.univ : Set E),
      lieDeriv (G_vf j) ((lieDeriv f)^[k] (h i)) x = 0 := by
    intro i j k hk x _
    fin_cases i
    · simp [r] at hk
    · have hk0 : k = 0 := by simp [r] at hk; omega
      subst hk0
      rw [lieDeriv_iterate_zero]
      change lieDeriv (G_vf j) (fun y : E ↦ y 1) x = 0
      rw [hcoord]
      fin_cases j <;> simp [G_vf]
  have hD : ∀ x ∈ (Set.univ : Set E),
      mimoDecouplingMatrix f G_vf r h x = Matrix.of ![![1, 0], ![x 0, 1]] := by
    intro x _
    ext i j
    fin_cases i <;> fin_cases j
    · rw [mimoDecouplingMatrix_apply]
      change lieDeriv (G_vf 0) (fun y : E ↦ y 0) x = 1
      rw [hcoord]; simp [G_vf]
    · rw [mimoDecouplingMatrix_apply]
      change lieDeriv (G_vf 1) (fun y : E ↦ y 0) x = 0
      rw [hcoord]; simp [G_vf]
    · rw [mimoDecouplingMatrix_apply]
      change lieDeriv (G_vf 0) ((lieDeriv f)^[1] (h 1)) x = x 0
      rw [hLf_x1, hcoord]; simp [G_vf]
    · rw [mimoDecouplingMatrix_apply]
      change lieDeriv (G_vf 1) ((lieDeriv f)^[1] (h 1)) x = 1
      rw [hLf_x1, hcoord]; simp [G_vf]
  have hunit : ∀ x ∈ (Set.univ : Set E), IsUnit (mimoDecouplingMatrix f G_vf r h x) := by
    intro x hx
    rw [Matrix.isUnit_iff_isUnit_det, hD x hx, Matrix.det_fin_two]
    norm_num
  exact ⟨hr, hf, hh, hzero, hD, hunit⟩

end MultipleInputs

end Papers.arxiv_2210_05046

end
