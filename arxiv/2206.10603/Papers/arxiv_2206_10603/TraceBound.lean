module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Emanuele Viola, "Quasirandom
   groups enjoy interleaved mixing", arXiv:2206.10603, https://arxiv.org/abs/2206.10603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2206_10603.Fourier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Interleaved Product Distribution and Critical Trace Bound

This module formalizes the interleaved product distribution and the critical trace claim
(`\eqref{eq:main-claim}`) in Derksen–Viola (`arXiv:2206.10603`, lines 152–156, 175–196):

1. `interleavedProd t x y`: the interleaved product `x 0 * y 0 * ⋯ * x (t - 1) * y (t - 1)`
   in a (possibly non-abelian) monoid `G`.
2. `interleavedDist X Y`: distribution of `interleavedProd t x y` for independent `X, Y`.
3. `trace_fourierOp_interleavedDist_eq`: expresses `tr(Ẑ(m))` for `t = n + 1` as
   `|G|^{2t - 1} ∑_{a, b} X̂(m^{\otimes t})_{a, b} Ŷ(m^{\otimes t})_{b, σ(a)}`, where
   `σ(a)_k = a_{k + 1}`.
4. `norm_trace_fourierOp_interleavedDist_le` (`\eqref{eq:main-claim}`): Cauchy–Schwarz bound
   `‖tr(Ẑ(m))‖ ≤ |G|^{2t - 1} * |X̂(m^{\otimes t})|_2 * |Ŷ(m^{\otimes t})|_2`.

## Main declarations

* `Papers.arxiv_2206_10603.interleavedProd`
* `Papers.arxiv_2206_10603.interleavedDist`
* `Papers.arxiv_2206_10603.trace_fourierOp_interleavedDist_eq`
* `Papers.arxiv_2206_10603.norm_trace_fourierOp_interleavedDist_le`
-/

public section

namespace Papers.arxiv_2206_10603

open scoped InnerProductSpace

section InterleavedProduct

/-- The interleaved product `x 0 * y 0 * x 1 * y 1 * ⋯ * x (t - 1) * y (t - 1)` of two
`t`-tuples in a (possibly non-abelian) monoid `G`. -/
def interleavedProd {G : Type*} [MulOneClass G] (t : ℕ) (x y : Fin t → G) : G :=
  (List.ofFn fun k : Fin t ↦ x k * y k).prod

/-- Definitional unfolding of `interleavedProd`. -/
theorem interleavedProd_def {G : Type*} [MulOneClass G] (t : ℕ) (x y : Fin t → G) :
    interleavedProd t x y = (List.ofFn fun k : Fin t ↦ x k * y k).prod := by
  rw [interleavedProd]

@[simp]
lemma interleavedProd_zero {G : Type*} [MulOneClass G] (x y : Fin 0 → G) :
    interleavedProd 0 x y = 1 := by
  simp [interleavedProd]

@[simp]
lemma interleavedProd_one {G : Type*} [MulOneClass G] (x y : Fin 1 → G) :
    interleavedProd 1 x y = x 0 * y 0 := by
  simp [interleavedProd, List.ofFn_succ]

lemma interleavedProd_succ {G : Type*} [Monoid G] (n : ℕ) (x y : Fin (n + 1) → G) :
    interleavedProd (n + 1) x y =
      (x 0 * y 0) * interleavedProd n (fun k ↦ x k.succ) (fun k ↦ y k.succ) := by
  simp [interleavedProd, List.ofFn_succ]

/-- The distribution of `interleavedProd t x y` when `x` and `y` are drawn independently from
`X` and `Y`. -/
noncomputable def interleavedDist {G : Type*} [MulOneClass G] {t : ℕ}
    (X Y : PMF (Fin t → G)) : PMF G :=
  PMF.bind X fun x ↦ PMF.map (fun y ↦ interleavedProd t x y) Y

/-- Definitional unfolding of `interleavedDist`. -/
theorem interleavedDist_def {G : Type*} [MulOneClass G] {t : ℕ} (X Y : PMF (Fin t → G)) :
    interleavedDist X Y = PMF.bind X fun x ↦ PMF.map (fun y ↦ interleavedProd t x y) Y := by
  rw [interleavedDist]

/-- Entrywise evaluation of `interleavedDist`. -/
lemma interleavedDist_apply {G : Type*} [Fintype G] [DecidableEq G] [MulOneClass G] {t : ℕ}
    (X Y : PMF (Fin t → G)) (g : G) :
    (interleavedDist X Y g).toReal =
      ∑ x : Fin t → G, (X x).toReal *
        ∑ y : Fin t → G, if interleavedProd t x y = g then (Y y).toReal else 0 := by
  rw [interleavedDist_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦
      ENNReal.mul_ne_top (X.apply_ne_top x) ((PMF.map _ Y).apply_ne_top g))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> simp [Y.apply_ne_top y])]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  split_ifs <;> grind

lemma sum_toReal_interleavedDist_mul {G α : Type*} [Fintype G] [MulOneClass G]
    [AddCommMonoid α] [Module ℝ α] {t : ℕ} (X Y : PMF (Fin t → G)) (f : G → α) :
    ∑ g : G, (interleavedDist X Y g).toReal • f g =
      ∑ x : Fin t → G, ∑ y : Fin t → G,
        ((X x).toReal * (Y y).toReal) • f (interleavedProd t x y) := by
  classical
  simp_rw [interleavedDist_apply, Finset.sum_smul]
  simp_rw [Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (interleavedProd t x y)]
  · simp
  · intro g _ hg
    simp [Ne.symm hg]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end InterleavedProduct

section CriticalEquation

private lemma matrixCoeff_mul_eq_sum {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G)
    (A B : EuclideanSpace ℂ (Fin m.dim) →L[ℂ] EuclideanSpace ℂ (Fin m.dim))
    (u v : Fin m.dim) :
    ⟪A (B (m.basis v)), m.basis u⟫_ℂ =
      ∑ c : Fin m.dim, ⟪A (m.basis c), m.basis u⟫_ℂ * ⟪B (m.basis v), m.basis c⟫_ℂ := by
  have hrepr := m.basis.sum_repr' (B (m.basis v))
  conv_lhs => rw [← hrepr, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_conj_symm, mul_comm]

private lemma snoc_cons_zero {α : Type*} {n : ℕ} (w : α) (a : Fin n → α) (v : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) w a) v 0 = w := by
  change Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) w a) v
    (Fin.castSucc (0 : Fin (n + 1))) = w
  rw [Fin.snoc_castSucc, Fin.cons_zero]

private lemma snoc_cons_succ {α : Type*} {n : ℕ} (w : α) (a : Fin n → α) (v : α)
    (k : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) w a) v k.succ =
      Fin.snoc (α := fun _ ↦ α) a v k := by
  induction k using Fin.lastCases with
  | cast j =>
    have hsucc : (Fin.castSucc j).succ = Fin.castSucc j.succ := rfl
    rw [hsucc, Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  | last =>
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]

private lemma snoc_eq_cons_add_one {α : Type*} {n : ℕ} (u : α) (a : Fin n → α)
    (k : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) a u k = Fin.cons (α := fun _ ↦ α) u a (k + 1) := by
  induction k using Fin.lastCases with
  | cast j =>
    have hadd : Fin.castSucc j + (1 : Fin (n + 1)) = j.succ := by
      ext
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ]
      rcases n with _ | m
      · exact Fin.elim0 j
      · exact Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)
    rw [Fin.snoc_castSucc, hadd, Fin.cons_succ]
  | last =>
    have hadd : Fin.last n + (1 : Fin (n + 1)) = 0 := by
      ext
      simp
    rw [Fin.snoc_last, hadd, Fin.cons_zero]

private lemma matrixCoeff_interleavedProd_eq {G : Type*} [Group G] [TopologicalSpace G]
    (m : TauCeti.IrrepModel ℂ G) :
    ∀ (n : ℕ) (x y : Fin (n + 1) → G) (u v : Fin m.dim),
      ⟪m.rep (interleavedProd (n + 1) x y) (m.basis v), m.basis u⟫_ℂ =
        ∑ a : Fin n → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          (∏ k : Fin (n + 1),
            ⟪m.rep (x k) (m.basis (b k)),
              m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) u a k)⟫_ℂ) *
          (∏ k : Fin (n + 1),
            ⟪m.rep (y k) (m.basis (Fin.snoc (α := fun _ ↦ Fin m.dim) a v k)),
              m.basis (b k)⟫_ℂ)
  | 0, x, y, u, v => by
    rw [interleavedProd_one, map_mul, mul_apply_eq_comp, matrixCoeff_mul_eq_sum]
    conv_rhs => rw [Fintype.sum_unique]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m.dim)).symm _ _ fun c ↦ ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Equiv.funUnique_symm_apply]
    have hcs : Fin.cons (α := fun _ ↦ Fin m.dim) u
        (default : Fin 0 → Fin m.dim) 0 = u := Fin.cons_zero _ _
    have hsn : Fin.snoc (α := fun _ ↦ Fin m.dim)
        (default : Fin 0 → Fin m.dim) v (0 : Fin (0 + 1)) = v := by
      change Fin.snoc (α := fun _ ↦ Fin m.dim)
        (default : Fin 0 → Fin m.dim) v (Fin.last 0) = v
      rw [Fin.snoc_last]
    simp only [uniqueElim_const, hcs, hsn]
  | n + 1, x, y, u, v => by
    rw [interleavedProd_succ, mul_assoc, map_mul, mul_apply_eq_comp, matrixCoeff_mul_eq_sum]
    have hstep : ∀ b₀ : Fin m.dim,
        ⟪m.rep (y 0 * interleavedProd (n + 1) (fun k ↦ x k.succ) (fun k ↦ y k.succ))
            (m.basis v), m.basis b₀⟫_ℂ =
          ∑ w : Fin m.dim,
            ⟪m.rep (y 0) (m.basis w), m.basis b₀⟫_ℂ *
              ⟪m.rep (interleavedProd (n + 1) (fun k ↦ x k.succ) (fun k ↦ y k.succ))
                  (m.basis v), m.basis w⟫_ℂ := fun b₀ ↦ by
      rw [map_mul, mul_apply_eq_comp, matrixCoeff_mul_eq_sum]
    simp_rw [hstep, matrixCoeff_interleavedProd_eq m n, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, w]; rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin m.dim)) _ _ fun p ↦ ?_
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) ↦ Fin m.dim)) _ _ fun q ↦ ?_
    rw [Fin.consEquiv_apply, Fin.consEquiv_apply]
    have hX :
        (∏ k : Fin (n + 2),
          ⟪m.rep (x k) (m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) q.1 q.2 k)),
            m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) u
              (Fin.cons (α := fun _ ↦ Fin m.dim) p.1 p.2) k)⟫_ℂ) =
          ⟪m.rep (x 0) (m.basis q.1), m.basis u⟫_ℂ *
            ∏ k : Fin (n + 1),
              ⟪m.rep (x k.succ) (m.basis (q.2 k)),
                m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) p.1 p.2 k)⟫_ℂ := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero]
      congr 1
    have hY :
        (∏ k : Fin (n + 2),
          ⟪m.rep (y k) (m.basis (Fin.snoc (α := fun _ ↦ Fin m.dim)
              (Fin.cons (α := fun _ ↦ Fin m.dim) p.1 p.2) v k)),
            m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) q.1 q.2 k)⟫_ℂ) =
          ⟪m.rep (y 0) (m.basis p.1), m.basis q.1⟫_ℂ *
            ∏ k : Fin (n + 1),
              ⟪m.rep (y k.succ) (m.basis (Fin.snoc (α := fun _ ↦ Fin m.dim) p.2 v k)),
                m.basis (q.2 k)⟫_ℂ := by
      rw [Fin.prod_univ_succ, Fin.cons_zero, snoc_cons_zero]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.cons_succ, snoc_cons_succ]
    rw [hX, hY]
    ring

/-- Critical trace identity (Derksen–Viola lines 189–192): for `t = n + 1`,
`tr(Ẑ(m)) = |G|^{2t-1} ∑_{a, b} X̂(m^{\otimes t})_{a, b} Ŷ(m^{\otimes t})_{b, σ(a)}`,
where `σ(a)_k = a_{k + 1}`. -/
theorem trace_fourierOp_interleavedDist_eq {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (m : TauCeti.IrrepModel ℂ G) (n : ℕ) (X Y : PMF (Fin (n + 1) → G)) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        (m.fourierOp (pmfToContinuous (interleavedDist X Y))).toLinearMap =
      ((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) : ℂ) *
        ∑ a : Fin (n + 1) → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          tensorFourierCoeff m (n + 1) X a b *
            tensorFourierCoeff m (n + 1) Y b (fun k ↦ a (k + 1)) := by
  rw [trace_fourierOp_pmfToContinuous]
  have hsum_g :
      (∑ g : G, ((interleavedDist X Y g).toReal : ℂ) *
          ∑ u : Fin m.dim, ⟪m.rep g (m.basis u), m.basis u⟫_ℂ) =
        ∑ x : Fin (n + 1) → G, ∑ y : Fin (n + 1) → G,
          ((X x).toReal : ℂ) * ((Y y).toReal : ℂ) *
            ∑ u : Fin m.dim,
              ⟪m.rep (interleavedProd (n + 1) x y) (m.basis u), m.basis u⟫_ℂ := by
    have hr := sum_toReal_interleavedDist_mul (α := ℂ) X Y
      (fun g ↦ ∑ u : Fin m.dim, ⟪m.rep g (m.basis u), m.basis u⟫_ℂ)
    simpa [smul_eq_mul, Complex.ofReal_mul, mul_assoc] using hr
  rw [hsum_g]
  simp_rw [matrixCoeff_interleavedProd_eq m n]
  have hcombine :
      (∑ x : Fin (n + 1) → G, ∑ y : Fin (n + 1) → G,
          ((X x).toReal : ℂ) * ((Y y).toReal : ℂ) *
            ∑ u : Fin m.dim, ∑ a' : Fin n → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
              (∏ k : Fin (n + 1),
                ⟪m.rep (x k) (m.basis (b k)),
                  m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) u a' k)⟫_ℂ) *
              (∏ k : Fin (n + 1),
                ⟪m.rep (y k) (m.basis (Fin.snoc (α := fun _ ↦ Fin m.dim) a' u k)),
                  m.basis (b k)⟫_ℂ)) =
        ∑ a : Fin (n + 1) → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          (∑ x : Fin (n + 1) → G, ((X x).toReal : ℂ) *
            ∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
          (∑ y : Fin (n + 1) → G, ((Y y).toReal : ℂ) *
            ∏ k : Fin (n + 1), ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ) := by
    have hinner : ∀ x y : Fin (n + 1) → G,
        (∑ u : Fin m.dim, ∑ a' : Fin n → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          (∏ k : Fin (n + 1),
            ⟪m.rep (x k) (m.basis (b k)),
              m.basis (Fin.cons (α := fun _ ↦ Fin m.dim) u a' k)⟫_ℂ) *
          (∏ k : Fin (n + 1),
            ⟪m.rep (y k) (m.basis (Fin.snoc (α := fun _ ↦ Fin m.dim) a' u k)),
              m.basis (b k)⟫_ℂ)) =
        ∑ a : Fin (n + 1) → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          (∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
          (∏ k : Fin (n + 1), ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ) := by
      intro x y
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin m.dim)) _ _ fun p ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.consEquiv_apply]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hsn := snoc_eq_cons_add_one p.1 p.2 k
      rw [hsn]
    conv_lhs => tactic => simp_rw [hinner, Finset.mul_sum]
    have hsplit : ∀ a : Fin (n + 1) → Fin m.dim, ∀ b : Fin (n + 1) → Fin m.dim,
        (∑ x : Fin (n + 1) → G, ((X x).toReal : ℂ) *
            ∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
          (∑ y : Fin (n + 1) → G, ((Y y).toReal : ℂ) *
            ∏ k : Fin (n + 1), ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ) =
        ∑ x : Fin (n + 1) → G, ∑ y : Fin (n + 1) → G,
          ((X x).toReal : ℂ) * ((Y y).toReal : ℂ) *
            ((∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
              (∏ k : Fin (n + 1),
                ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ)) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    simp_rw [hsplit]
    calc
      (∑ x : Fin (n + 1) → G, ∑ y : Fin (n + 1) → G,
          ∑ a : Fin (n + 1) → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
            ((X x).toReal : ℂ) * ((Y y).toReal : ℂ) *
              ((∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
                (∏ k : Fin (n + 1),
                  ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ)))
          = ∑ p : (Fin (n + 1) → G) × (Fin (n + 1) → G),
              ∑ q : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
                ((X p.1).toReal : ℂ) * ((Y p.2).toReal : ℂ) *
                  ((∏ k : Fin (n + 1),
                      ⟪m.rep (p.1 k) (m.basis (q.2 k)), m.basis (q.1 k)⟫_ℂ) *
                    (∏ k : Fin (n + 1),
                      ⟪m.rep (p.2 k) (m.basis (q.1 (k + 1))), m.basis (q.2 k)⟫_ℂ)) := by
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Fintype.sum_prod_type']
      _ = ∑ q : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
            ∑ p : (Fin (n + 1) → G) × (Fin (n + 1) → G),
              ((X p.1).toReal : ℂ) * ((Y p.2).toReal : ℂ) *
                ((∏ k : Fin (n + 1),
                    ⟪m.rep (p.1 k) (m.basis (q.2 k)), m.basis (q.1 k)⟫_ℂ) *
                  (∏ k : Fin (n + 1),
                    ⟪m.rep (p.2 k) (m.basis (q.1 (k + 1))), m.basis (q.2 k)⟫_ℂ)) := by
            rw [Finset.sum_comm]
      _ = _ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Fintype.sum_prod_type]
  rw [hcombine]
  simp_rw [tensorFourierCoeff_def]
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hGt : (Fintype.card G : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hG
  have hpow : (Fintype.card G : ℂ) ^ (2 * (n + 1) - 1) *
      (((Fintype.card G : ℂ) ^ (n + 1))⁻¹ * ((Fintype.card G : ℂ) ^ (n + 1))⁻¹) =
      (Fintype.card G : ℂ)⁻¹ := by
    have hexp : 2 * (n + 1) - 1 + 1 = (n + 1) + (n + 1) := by omega
    have hmul : (Fintype.card G : ℂ) ^ (2 * (n + 1) - 1) * (Fintype.card G : ℂ) ^ 1 =
        (Fintype.card G : ℂ) ^ (n + 1) * (Fintype.card G : ℂ) ^ (n + 1) := by
      rw [← pow_add, hexp, pow_add]
    field_simp
    simpa [← sq, pow_one] using hmul
  push_cast
  have hfactor :
      ∀ a b : Fin (n + 1) → Fin m.dim,
        ((Fintype.card G : ℂ) ^ (n + 1))⁻¹ *
            (∑ x : Fin (n + 1) → G, ((X x).toReal : ℂ) *
              ∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
          (((Fintype.card G : ℂ) ^ (n + 1))⁻¹ *
            ∑ y : Fin (n + 1) → G, ((Y y).toReal : ℂ) *
              ∏ k : Fin (n + 1),
                ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ) =
          (((Fintype.card G : ℂ) ^ (n + 1))⁻¹ * ((Fintype.card G : ℂ) ^ (n + 1))⁻¹) *
            ((∑ x : Fin (n + 1) → G, ((X x).toReal : ℂ) *
                ∏ k : Fin (n + 1), ⟪m.rep (x k) (m.basis (b k)), m.basis (a k)⟫_ℂ) *
              ∑ y : Fin (n + 1) → G, ((Y y).toReal : ℂ) *
                ∏ k : Fin (n + 1),
                  ⟪m.rep (y k) (m.basis (a (k + 1))), m.basis (b k)⟫_ℂ) := by
    intro a b; ring
  simp_rw [hfactor]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, hpow]

private def cyclicPairEquiv (n d : ℕ) :
    ((Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d)) ≃
      ((Fin (n + 1) → Fin d) × (Fin (n + 1) → Fin d)) where
  toFun p := (p.2, fun k ↦ p.1 (k + 1))
  invFun q := (fun k ↦ q.2 (k - 1), q.1)
  left_inv p := by
    ext k
    · simp
    · rfl
  right_inv q := by
    ext k
    · rfl
    · simp

/-- Main claim (`eq:main-claim`, Derksen–Viola lines 155, 195–196): for `t = n + 1` and any
irreducible model `m`,
`‖tr(Ẑ(m))‖ ≤ |G|^{2t - 1} * |X̂(m^{\otimes t})|_2 * |Ŷ(m^{\otimes t})|_2`. -/
theorem norm_trace_fourierOp_interleavedDist_le {G : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (m : TauCeti.IrrepModel ℂ G) (n : ℕ) (X Y : PMF (Fin (n + 1) → G)) :
    ‖LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m.dim))
        (m.fourierOp (pmfToContinuous (interleavedDist X Y))).toLinearMap‖ ≤
      (Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) *
        Real.sqrt (tensorFourierSqNorm m (n + 1) X) *
        Real.sqrt (tensorFourierSqNorm m (n + 1) Y) := by
  rw [trace_fourierOp_interleavedDist_eq, norm_mul]
  have hcast : ‖((Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) : ℂ)‖ =
      (Fintype.card G : ℝ) ^ (2 * (n + 1) - 1) := by
    rw [norm_pow, Complex.norm_real, Real.norm_natCast]
  rw [hcast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri :
      ‖∑ a : Fin (n + 1) → Fin m.dim, ∑ b : Fin (n + 1) → Fin m.dim,
          tensorFourierCoeff m (n + 1) X a b *
            tensorFourierCoeff m (n + 1) Y b (fun k ↦ a (k + 1))‖ ≤
        ∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
          ‖tensorFourierCoeff m (n + 1) X p.1 p.2‖ *
            ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun b _ ↦ norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ :
      Finset ((Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim)))
    (fun p ↦ ‖tensorFourierCoeff m (n + 1) X p.1 p.2‖)
    (fun p ↦ ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖)
  have hcs_sqrt :
      (∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
          ‖tensorFourierCoeff m (n + 1) X p.1 p.2‖ *
            ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖) ≤
        Real.sqrt
            (∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
              ‖tensorFourierCoeff m (n + 1) X p.1 p.2‖ ^ 2) *
          Real.sqrt
            (∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
              ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt hcs
  have hXsq :
      (∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
          ‖tensorFourierCoeff m (n + 1) X p.1 p.2‖ ^ 2) =
        tensorFourierSqNorm m (n + 1) X := by
    rw [Fintype.sum_prod_type, tensorFourierSqNorm_def]
  have hYsq :
      (∑ p : (Fin (n + 1) → Fin m.dim) × (Fin (n + 1) → Fin m.dim),
          ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖ ^ 2) =
        tensorFourierSqNorm m (n + 1) Y := by
    have heq := Fintype.sum_equiv (cyclicPairEquiv n m.dim)
      (fun p ↦ ‖tensorFourierCoeff m (n + 1) Y p.2 (fun k ↦ p.1 (k + 1))‖ ^ 2)
      (fun q ↦ ‖tensorFourierCoeff m (n + 1) Y q.1 q.2‖ ^ 2)
      (fun p ↦ rfl)
    rw [heq, Fintype.sum_prod_type, tensorFourierSqNorm_def]
  rw [hXsq, hYsq] at hcs_sqrt
  exact htri.trans hcs_sqrt

end CriticalEquation

end Papers.arxiv_2206_10603
