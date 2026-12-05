module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2210_01183.AffineVariety

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Ideal.Cotangent.Localization
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Zariski Tangent Spaces and Lemma `lem:simple-stuff` (Parts 4–5)

This module formalizes Zariski tangent spaces (`main.tex:576-581`) and parts 4–5 of Lemma
`lem:simple-stuff` (`main.tex:663-664`):

1. Directional derivatives (`dirDeriv`) of multivariate polynomials and their chain rule under
   linear pullbacks (`dirDeriv_pullbackPoly`).
2. The Zariski tangent space `zariskiTangentSpace K V p` at $p \in K^\sigma$, monotonicity,
   linear-equivalence functoriality (`zariskiTangentSpace_image_linearEquiv`), tangent space of a
   linear subspace (`zariskiTangentSpace_submodule`), and intersection inclusion
   (`zariskiTangentSpace_inter_le`, Lemma `lem:simple-stuff` part 4).
3. The dimension inequality $\dim V \le \dim T_p V$ for every irreducible affine variety $V$ over
   an algebraically closed field $K$ and every $p \in V$
   (`varietyDim_le_finrank_zariskiTangentSpace`, Lemma `lem:simple-stuff` part 5), proved via
   first-order Taylor expansion, `TauCeti.height_eq_ringKrullDim_of_isMaximal`, Krull's height
   theorem on `Localization.AtPrime`, and `Ideal.finrank_cotangent_eq_finrank_cotangentSpace`.

## Main definitions

* `Papers.arxiv_2210_01183.dirDeriv`: directional derivative of a multivariate polynomial.
* `Papers.arxiv_2210_01183.zariskiTangentSpace`: Zariski tangent space $T_p V$
  (`main.tex:576-581`).

## Main results

* `Papers.arxiv_2210_01183.zariskiTangentSpace_inter_le`: Lemma `lem:simple-stuff` part 4
  ($T_p(V \cap W) \subseteq T_p V \cap T_p W$).
* `Papers.arxiv_2210_01183.zariskiTangentSpace_submodule`: $T_p L = L$ for a linear subspace.
* `Papers.arxiv_2210_01183.varietyDim_le_finrank_zariskiTangentSpace`: Lemma `lem:simple-stuff`
  part 5 ($\dim V \le \dim T_p V$ for irreducible $V$ and $p \in V$).
-/

public section

namespace Papers.arxiv_2210_01183

section TangentSpace

/-- Directional derivative
$\frac{\partial g}{\partial v}(p) = \sum_i v_i \frac{\partial g}{\partial x_i}(p)$
of a polynomial $g$ at $p$ in direction $v$. -/
noncomputable def dirDeriv {K σ : Type*} [Field K] [Fintype σ]
    (g : MvPolynomial σ K) (p v : σ → K) : K :=
  ∑ i : σ, v i * MvPolynomial.eval p (MvPolynomial.pderiv i g)

theorem dirDeriv_C {K σ : Type*} [Field K] [Fintype σ] (c : K) (p v : σ → K) :
    dirDeriv (MvPolynomial.C c) p v = 0 := by
  simp [dirDeriv]

theorem dirDeriv_X {K σ : Type*} [Field K] [Fintype σ] (i : σ) (p v : σ → K) :
    dirDeriv (MvPolynomial.X i) p v = v i := by
  classical
  simp [dirDeriv, MvPolynomial.pderiv_X, Pi.single_apply]

theorem dirDeriv_add {K σ : Type*} [Field K] [Fintype σ] (g h : MvPolynomial σ K) (p v : σ → K) :
    dirDeriv (g + h) p v = dirDeriv g p v + dirDeriv h p v := by
  simp [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]

theorem dirDeriv_sub {K σ : Type*} [Field K] [Fintype σ] (g h : MvPolynomial σ K) (p v : σ → K) :
    dirDeriv (g - h) p v = dirDeriv g p v - dirDeriv h p v := by
  simp [dirDeriv, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem dirDeriv_smul {K σ : Type*} [Field K] [Fintype σ] (c : K) (g : MvPolynomial σ K)
    (p v : σ → K) : dirDeriv (c • g) p v = c * dirDeriv g p v := by
  simp only [dirDeriv, ← MvPolynomial.C_mul', MvPolynomial.pderiv_C_mul, map_mul,
    MvPolynomial.eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dirDeriv_mul {K σ : Type*} [Field K] [Fintype σ] (g h : MvPolynomial σ K) (p v : σ → K) :
    dirDeriv (g * h) p v =
      MvPolynomial.eval p h * dirDeriv g p v + MvPolynomial.eval p g * dirDeriv h p v := by
  simp only [dirDeriv, MvPolynomial.pderiv_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem dirDeriv_pullbackPoly {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]
    (L : (τ → K) →ₗ[K] (σ → K)) (g : MvPolynomial σ K) (p v : τ → K) :
    dirDeriv (pullbackPoly L g) p v = dirDeriv g (L p) (L v) := by
  let _ := Classical.decEq τ
  induction g using MvPolynomial.induction_on with
  | C c => simp [dirDeriv_C]
  | add a b ha hb => simp [map_add, dirDeriv_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, dirDeriv_mul, dirDeriv_mul, eval_pullbackPoly, eval_pullbackPoly, ha]
    have hX : dirDeriv (pullbackPoly L (MvPolynomial.X i)) p v = L v i := by
      rw [pullbackPoly_X]
      have hsum :
          dirDeriv (∑ j : τ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j) p v =
            ∑ j : τ, L (Pi.single j 1) i * v j := by
        have hlin : ∀ s : Finset τ,
            dirDeriv (∑ j ∈ s, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j) p v =
              ∑ j ∈ s, L (Pi.single j 1) i * v j := by
          intro s
          induction s using Finset.induction with
          | empty => simp [dirDeriv]
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj, dirDeriv_add, ih,
              MvPolynomial.C_mul', dirDeriv_smul, dirDeriv_X]
        exact hlin Finset.univ
      rw [hsum]
      have hv : L v = ∑ j : τ, v j • L (Pi.single j 1) := by
        conv_lhs =>
          rw [show v = ∑ j : τ, v j • Pi.single j (1 : K) by
            funext k; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
      rw [hv, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hX, dirDeriv_X]

/-- The **Zariski tangent space** $T_p V$ to a subset $V \subseteq K^\sigma$ at $p \in K^\sigma$
(`main.tex:576-581`). -/
noncomputable def zariskiTangentSpace (K : Type*) [Field K] {σ : Type*} [Fintype σ]
    (V : Set (σ → K)) (p : σ → K) : Submodule K (σ → K) where
  carrier := {v : σ → K | ∀ g ∈ varietyIdeal K V, dirDeriv g p v = 0}
  add_mem' {u v} hu hv g hg := by
    change dirDeriv g p (u + v) = 0
    have hu' : dirDeriv g p u = 0 := hu g hg
    have hv' : dirDeriv g p v = 0 := hv g hg
    simp only [dirDeriv, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hu' hv' ⊢
    rw [hu', hv', add_zero]
  zero_mem' g _ := by simp [dirDeriv]
  smul_mem' c {v} hv g hg := by
    change dirDeriv g p (c • v) = 0
    have hv' : dirDeriv g p v = 0 := hv g hg
    simp only [dirDeriv, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hv' ⊢
    rw [hv', mul_zero]

theorem mem_zariskiTangentSpace_iff {K σ : Type*} [Field K] [Fintype σ]
    {V : Set (σ → K)} {p v : σ → K} :
    v ∈ zariskiTangentSpace K V p ↔ ∀ g ∈ varietyIdeal K V, dirDeriv g p v = 0 :=
  Iff.rfl

theorem zariskiTangentSpace_mono {K σ : Type*} [Field K] [Fintype σ]
    {V W : Set (σ → K)} (h : V ⊆ W) (p : σ → K) :
    zariskiTangentSpace K V p ≤ zariskiTangentSpace K W p :=
  fun _ hv g hg ↦ hv g (MvPolynomial.vanishingIdeal_anti_mono h hg)

/-- **Lemma `lem:simple-stuff` part 4 (`main.tex:663`)**:
$T_p(V \cap W) \subseteq T_p V \cap T_p W$. -/
theorem zariskiTangentSpace_inter_le {K σ : Type*} [Field K] [Fintype σ]
    (V W : Set (σ → K)) (p : σ → K) :
    zariskiTangentSpace K (V ∩ W) p ≤ zariskiTangentSpace K V p ⊓ zariskiTangentSpace K W p :=
  le_inf (zariskiTangentSpace_mono Set.inter_subset_left p)
    (zariskiTangentSpace_mono Set.inter_subset_right p)

/-- Linear-equivalence functoriality of Zariski tangent spaces:
$T_{e(p)}(e(V)) = e(T_p V)$. -/
theorem zariskiTangentSpace_image_linearEquiv {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]
    (e : (σ → K) ≃ₗ[K] (τ → K)) (V : Set (σ → K)) (p : σ → K) :
    zariskiTangentSpace K (e '' V) (e p) = (zariskiTangentSpace K V p).map e.toLinearMap := by
  ext w
  simp only [mem_zariskiTangentSpace_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hw
    refine ⟨e.symm w, fun g hg ↦ ?_, e.apply_symm_apply w⟩
    let q := pullbackPoly e.symm.toLinearMap g
    have hq : q ∈ varietyIdeal K (e '' V) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [MvPolynomial.aeval_eq_eval, eval_pullbackPoly, LinearEquiv.coe_coe,
        e.symm_apply_apply]
      have := hg x hx
      rwa [MvPolynomial.aeval_eq_eval] at this
    have h0 := hw q hq
    rw [dirDeriv_pullbackPoly, LinearEquiv.coe_coe, e.symm_apply_apply] at h0
    exact h0
  · rintro ⟨v, hv, rfl⟩ q hq
    let g := pullbackPoly e.toLinearMap q
    have hg : g ∈ varietyIdeal K V := fun x hx ↦ by
      rw [MvPolynomial.aeval_eq_eval, eval_pullbackPoly, LinearEquiv.coe_coe]
      have := hq (e x) ⟨x, hx, rfl⟩
      rwa [MvPolynomial.aeval_eq_eval] at this
    have h0 := hv g hg
    rwa [dirDeriv_pullbackPoly] at h0

private lemma exists_dual_ne_zero_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {x : V} (hx : x ≠ 0) :
    ∃ φ : Module.Dual K V, φ x ≠ 0 := by
  let b := Module.finBasis K V
  have hne : b.repr x ≠ 0 := fun h ↦ hx (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, hi⟩

/-- The Zariski tangent space to a linear subspace $L$ at any point $p \in L$ over an infinite
field is $L$ itself. -/
theorem zariskiTangentSpace_submodule {K σ : Type*} [Field K] [Infinite K] [Fintype σ]
    (L : Submodule K (σ → K)) {p : σ → K} (hp : p ∈ L) :
    zariskiTangentSpace K (L : Set (σ → K)) p = L := by
  classical
  apply le_antisymm
  · intro v hv
    by_contra hvL
    obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl L
    let π : (σ → K) →ₗ[K] C := C.projectionOnto L hcompl.symm
    have hπv : π v ≠ 0 := by
      intro h0
      have hmem : v ∈ C ⊔ L := by rw [hcompl.symm.sup_eq_top]; trivial
      obtain ⟨c₁, hc₁, u₁, hu₁, hcu⟩ := Submodule.mem_sup.mp hmem
      have h1 : π v = ⟨c₁, hc₁⟩ := by
        rw [← hcu, map_add, Submodule.projectionOnto_apply_left hcompl.symm ⟨c₁, hc₁⟩,
          Submodule.projectionOnto_apply_right hcompl.symm ⟨u₁, hu₁⟩, add_zero]
      have hc0 : c₁ = 0 := congrArg Subtype.val (h1.symm.trans h0)
      rw [← hcu, hc0, zero_add] at hvL
      exact hvL hu₁
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero_of_ne_zero (K := K) hπv
    let ψ : (σ → K) →ₗ[K] K := φ.comp π
    have hψL : ∀ u ∈ L, ψ u = 0 := fun u hu ↦ by
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, π]
      rw [Submodule.projectionOnto_apply_right hcompl.symm ⟨u, hu⟩, map_zero]
    let g : MvPolynomial σ K := ∑ i : σ, MvPolynomial.C (ψ (Pi.single i 1)) * MvPolynomial.X i
    have hg_eval (x : σ → K) : MvPolynomial.eval x g = ψ x := by
      have hx : x = ∑ i : σ, x i • Pi.single i (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      rw [map_sum]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hg_mem : g ∈ varietyIdeal K (L : Set (σ → K)) := fun x hx ↦ by
      rw [MvPolynomial.aeval_eq_eval, hg_eval]
      exact hψL x hx
    have hg_dir : dirDeriv g p v = ψ v := by
      have hlin : ∀ s : Finset σ,
          dirDeriv (∑ i ∈ s, MvPolynomial.C (ψ (Pi.single i 1)) * MvPolynomial.X i) p v =
            ∑ i ∈ s, ψ (Pi.single i 1) * v i := by
        intro s
        induction s using Finset.induction with
        | empty => simp [dirDeriv]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, dirDeriv_add, ih,
            MvPolynomial.C_mul', dirDeriv_smul, dirDeriv_X]
      rw [hlin Finset.univ]
      have hv' : v = ∑ i : σ, v i • Pi.single i (1 : K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv']
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    exact hφ (hg_dir.symm.trans (hv g hg_mem))
  · intro v hv g hg
    let line : MvPolynomial σ K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X
    have hline_eval (q : MvPolynomial σ K) (t : K) :
        (line q).eval t = MvPolynomial.eval (p + t • v) q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [line]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, Polynomial.eval_mul, ha, line, MvPolynomial.aeval_X,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hline_deriv (q : MvPolynomial σ K) :
        (Polynomial.derivative (line q)).eval 0 = dirDeriv q p v := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [line, dirDeriv_C]
      | add a b ha hb => simp [map_add, dirDeriv_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, ha, hline_eval a 0, zero_smul, add_zero, dirDeriv_mul, dirDeriv_X]
        have hX0 : (line (MvPolynomial.X i)).eval 0 = p i := by simp [line]
        have hXd : (Polynomial.derivative (line (MvPolynomial.X i))).eval 0 = v i := by
          simp [line]
        rw [hX0, hXd, MvPolynomial.eval_X]
        ring
    have hline_zero : line g = 0 := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_zero, hline_eval]
      have hmem : p + t • v ∈ L := L.add_mem hp (L.smul_mem t hv)
      have := hg (p + t • v) hmem
      rwa [MvPolynomial.aeval_eq_eval] at this
    rw [← hline_deriv g, hline_zero, map_zero, Polynomial.eval_zero]

private lemma taylor_sub_mem_sq {K σ : Type*} [Field K] [Fintype σ]
    (p : σ → K) (g : MvPolynomial σ K) :
    g - (MvPolynomial.C (MvPolynomial.eval p g) +
      ∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i g)) *
        (MvPolynomial.X i - MvPolynomial.C (p i))) ∈
      (MvPolynomial.vanishingIdeal K {p}) ^ 2 := by
  classical
  let m := MvPolynomial.vanishingIdeal K {p}
  let L (q : MvPolynomial σ K) : MvPolynomial σ K :=
    MvPolynomial.C (MvPolynomial.eval p q) +
      ∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i q)) *
        (MvPolynomial.X i - MvPolynomial.C (p i))
  change g - L g ∈ m ^ 2
  have hXmem (i : σ) : MvPolynomial.X i - MvPolynomial.C (p i) ∈ m := by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  induction g using MvPolynomial.induction_on with
  | C c =>
    have hL : L (MvPolynomial.C c) = MvPolynomial.C c := by simp [L]
    rw [hL, sub_self]
    exact Ideal.zero_mem _
  | add a b ha hb =>
    have hL : L (a + b) = L a + L b := by
      simp only [L, map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hL, show a + b - (L a + L b) = (a - L a) + (b - L b) by ring]
    exact Ideal.add_mem _ ha hb
  | mul_X a j ha =>
    let r := a - L a
    have hr : r ∈ m ^ 2 := ha
    have hquad : (∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i a)) *
        (MvPolynomial.X i - MvPolynomial.C (p i))) * (MvPolynomial.X j - MvPolynomial.C (p j)) ∈
        m ^ 2 := by
      rw [Finset.sum_mul]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [mul_assoc, pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (hXmem i) (hXmem j))
    have hL_eq : L (a * MvPolynomial.X j) =
        L a * MvPolynomial.C (p j) +
          MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X j - MvPolynomial.C (p j)) := by
      have hsum1 : ∑ i : σ,
          (MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i a)) * MvPolynomial.C (p j) +
            MvPolynomial.C (MvPolynomial.eval p a) *
              MvPolynomial.C (MvPolynomial.eval p (if j = i then (1 : MvPolynomial σ K)
                else 0))) * (MvPolynomial.X i - MvPolynomial.C (p i)) =
          (∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i a)) *
            (MvPolynomial.X i - MvPolynomial.C (p i))) * MvPolynomial.C (p j) +
          MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X j - MvPolynomial.C (p j)) := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        · have hite (i : σ) :
              MvPolynomial.C (MvPolynomial.eval p a) *
                MvPolynomial.C (MvPolynomial.eval p (if j = i then (1 : MvPolynomial σ K)
                  else 0)) * (MvPolynomial.X i - MvPolynomial.C (p i)) =
              if i = j then
                MvPolynomial.C (MvPolynomial.eval p a) * (MvPolynomial.X j - MvPolynomial.C (p j))
              else 0 := by
            by_cases hij : i = j
            · subst hij; simp
            · have hji : j ≠ i := Ne.symm hij
              simp [hij, hji]
          simp_rw [hite]
          simp
      simp only [L, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, Pi.single_apply]
      rw [hsum1]
      ring
    have hdecomp : a * MvPolynomial.X j - L (a * MvPolynomial.X j) =
        r * MvPolynomial.X j +
          (∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i a)) *
            (MvPolynomial.X i - MvPolynomial.C (p i))) *
            (MvPolynomial.X j - MvPolynomial.C (p j)) := by
      rw [hL_eq]
      dsimp only [r, L]
      ring
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr) hquad

private lemma dual_mem_span_of_ker_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (D : Submodule K (Module.Dual K V)) (ℓ : Module.Dual K V)
    (h : ∀ v : V, (∀ φ ∈ D, φ v = 0) → ℓ v = 0) : ℓ ∈ D := by
  classical
  by_contra hnot
  obtain ⟨E, hDE⟩ := Submodule.exists_isCompl D
  let πE : Module.Dual K V →ₗ[K] E := E.projectionOnto D hDE.symm
  have hπE_ne : πE ℓ ≠ 0 := by
    intro h0
    have hmem : ℓ ∈ E ⊔ D := by rw [hDE.symm.sup_eq_top]; trivial
    obtain ⟨e₁, he₁, d₁, hd₁, hed⟩ := Submodule.mem_sup.mp hmem
    have h1 : πE ℓ = ⟨e₁, he₁⟩ := by
      rw [← hed, map_add, Submodule.projectionOnto_apply_left hDE.symm ⟨e₁, he₁⟩,
        Submodule.projectionOnto_apply_right hDE.symm ⟨d₁, hd₁⟩, add_zero]
    have he0 : e₁ = 0 := congrArg Subtype.val (h1.symm.trans h0)
    rw [← hed, he0, zero_add] at hnot
    exact hnot hd₁
  obtain ⟨Ψ, hΨ⟩ := exists_dual_ne_zero_of_ne_zero (K := K) hπE_ne
  let Φ : Module.Dual K (Module.Dual K V) := Ψ.comp πE
  have hΦD : ∀ φ ∈ D, Φ φ = 0 := fun φ hφ ↦ by
    simp only [Φ, LinearMap.coe_comp, Function.comp_apply, πE]
    rw [Submodule.projectionOnto_apply_right hDE.symm ⟨φ, hφ⟩, map_zero]
  have hΦℓ : Φ ℓ ≠ 0 := hΨ
  let v : V := (Module.evalEquiv K V).symm Φ
  have hv_eval (φ : Module.Dual K V) : φ v = Φ φ := by
    have := LinearEquiv.apply_symm_apply (Module.evalEquiv K V) Φ
    exact congrFun (congrArg DFunLike.coe this) φ
  have hvD : ∀ φ ∈ D, φ v = 0 := fun φ hφ ↦ (hv_eval φ).trans (hΦD φ hφ)
  exact hΦℓ ((hv_eval ℓ).symm.trans (h v hvD))

/-- **Lemma `lem:simple-stuff` part 5 (`main.tex:664`)**: for any irreducible affine variety
$V \subseteq K^\sigma$ over an algebraically closed field $K$ and any $p \in V$,
$\dim V \le \dim T_p V$. -/
theorem varietyDim_le_finrank_zariskiTangentSpace {K σ : Type*} [Field K] [IsAlgClosed K]
    [Fintype σ] {V : Set (σ → K)} (hV : IsIrreducibleVariety K V) {p : σ → K} (hp : p ∈ V) :
    varietyDim K V ≤ Module.finrank K (zariskiTangentSpace K V p) := by
  classical
  let I : Ideal (MvPolynomial σ K) := varietyIdeal K V
  have hIprime : I.IsPrime := (isIrreducibleVariety_iff_isPrime hV.1).mp hV
  let A := MvPolynomial σ K ⧸ I
  have : IsDomain A := Ideal.Quotient.isDomain I
  have : Algebra.FiniteType K A := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let f : A →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval p) fun g hg ↦ hg p hp
  have hf_mk (g : MvPolynomial σ K) : f (Ideal.Quotient.mk I g) = MvPolynomial.eval p g := by
    rw [← MvPolynomial.aeval_eq_eval]
    rfl
  let m : Ideal A := RingHom.ker (f : A →+* K)
  have hf_surj : Function.Surjective (f : A →+* K) := fun c ↦
    ⟨algebraMap K A c, f.commutes c⟩
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (f : A →+* K) hf_surj
  -- Step 1: `varietyDim K V ≤ Module.finrank K m.Cotangent` via `Localization.AtPrime m`.
  let S := Localization.AtPrime m
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (M := m.primeCompl) (S := S) inferInstance
  have hdim_le_cot : varietyDim K V ≤ Module.finrank K m.Cotangent := by
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    have h1 : ((varietyDim K V : ℕ∞) : WithBot ℕ∞) = ringKrullDim A :=
      varietyDim_cast_eq_ringKrullDim hV.1 hV.2.1
    have h2 : (m.height : WithBot ℕ∞) = ringKrullDim A :=
      TauCeti.height_eq_ringKrullDim_of_isMaximal K m
    have h3 : ringKrullDim S = (m.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height m S
    have h4 : ringKrullDim S ≤
        (Module.finrank (IsLocalRing.ResidueField S)
          (IsLocalRing.CotangentSpace S) : WithBot ℕ∞) := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      exact ringKrullDim_le_spanFinrank_maximalIdeal S
    have h5 : Module.finrank (A ⧸ m) m.Cotangent =
        Module.finrank (IsLocalRing.ResidueField S) (IsLocalRing.CotangentSpace S) :=
      Ideal.finrank_cotangent_eq_finrank_cotangentSpace m S
    have h6 : Module.finrank K m.Cotangent = Module.finrank (A ⧸ m) m.Cotangent := by
      let eK : K ≃ₐ[K] A ⧸ m :=
        (Ideal.quotientKerAlgEquivOfRightInverse (f := f) (g := algebraMap K A)
          (fun r ↦ f.commutes r)).symm
      have hcard := lift_rank_eq_of_equiv_equiv (R := K) (R' := A ⧸ m)
        (M := m.Cotangent) (M' := m.Cotangent) eK.toRingEquiv (AddEquiv.refl m.Cotangent)
        eK.bijective fun r x ↦ by
          have hr : eK r = algebraMap K (A ⧸ m) r := eK.commutes r
          simp only [AlgEquiv.coe_toRingEquiv, AddEquiv.refl_apply, hr]
          rw [IsScalarTower.algebraMap_apply K A (A ⧸ m) r,
            algebraMap_smul (A ⧸ m) (algebraMap K A r) x, algebraMap_smul A r x]
      simpa only [Cardinal.toNat_lift, Module.finrank] using congrArg Cardinal.toNat hcard
    have hle : ((varietyDim K V : ℕ∞) : WithBot ℕ∞) ≤
        ((Module.finrank K m.Cotangent : ℕ∞) : WithBot ℕ∞) := by
      rw [h1, ← h2, ← h3, h6, h5]
      exact h4
    exact_mod_cast hle
  -- Step 2: injective `K`-linear map `m.Cotangent →ₗ[K] Dual K (zariskiTangentSpace K V p)`.
  let T := zariskiTangentSpace K V p
  have hdir_I (g : MvPolynomial σ K) (hg : g ∈ I) (v : T) : dirDeriv g p v.1 = 0 :=
    v.2 g hg
  let liftVal (a : m) : MvPolynomial σ K := Classical.choose (Ideal.Quotient.mk_surjective a.1)
  have hliftVal (a : m) : Ideal.Quotient.mk I (liftVal a) = a.1 :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective a.1)
  have hliftVal_eval (a : m) : MvPolynomial.eval p (liftVal a) = 0 := by
    rw [← hf_mk, hliftVal a]; exact a.2
  have hdir_well (g₁ g₂ : MvPolynomial σ K) (h : Ideal.Quotient.mk I g₁ = Ideal.Quotient.mk I g₂)
      (v : T) : dirDeriv g₁ p v.1 = dirDeriv g₂ p v.1 := by
    have hsub : g₁ - g₂ ∈ I := Ideal.Quotient.eq.mp h
    have h0 := hdir_I (g₁ - g₂) hsub v
    rw [dirDeriv_sub] at h0
    exact sub_eq_zero.mp h0
  let ψ : m →ₗ[K] Module.Dual K T :=
    { toFun := fun a ↦
        { toFun := fun v ↦ dirDeriv (liftVal a) p v.1
          map_add' := fun u v ↦ by
            simp only [dirDeriv, Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [dirDeriv, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, ← Finset.mul_sum] }
      map_add' := fun a b ↦ by
        ext v
        change dirDeriv (liftVal (a + b)) p v.1 =
          dirDeriv (liftVal a) p v.1 + dirDeriv (liftVal b) p v.1
        rw [← dirDeriv_add]
        refine hdir_well _ _ ?_ v
        rw [hliftVal, map_add, hliftVal, hliftVal]; rfl
      map_smul' := fun c a ↦ by
        ext v
        change dirDeriv (liftVal (c • a)) p v.1 = c * dirDeriv (liftVal a) p v.1
        rw [← dirDeriv_smul]
        refine hdir_well _ _ ?_ v
        rw [hliftVal, Submodule.coe_smul_of_tower, Algebra.smul_def, ← MvPolynomial.C_mul',
          map_mul, hliftVal]
        rfl }
  have hker_le : (m • ⊤ : Submodule A m).restrictScalars K ≤ LinearMap.ker ψ := by
    intro x hx
    change x ∈ (m • ⊤ : Submodule A m) at hx
    refine Submodule.smul_induction_on hx (fun r hr a _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · change ψ (r • a) = 0
      ext v
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective r
      have hg0 : MvPolynomial.eval p g = 0 := by rw [← hf_mk, hg]; exact hr
      have hprod_eq : Ideal.Quotient.mk I (liftVal (r • a)) =
          Ideal.Quotient.mk I (g * liftVal a) := by
        rw [hliftVal, map_mul, hg, hliftVal]; rfl
      change dirDeriv (liftVal (r • a)) p v.1 = 0
      rw [hdir_well _ _ hprod_eq v, dirDeriv_mul, hg0, hliftVal_eval a]
      ring
    · exact Submodule.add_mem _ hu hv
  let Φ : m.Cotangent →ₗ[K] Module.Dual K T :=
    Submodule.liftQ ((m • ⊤ : Submodule A m).restrictScalars K) ψ hker_le
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := m.toCotangent_surjective x
    rw [LinearMap.mem_ker] at hx
    have hψa : ψ a = 0 := hx
    rw [Ideal.toCotangent_eq_zero]
    let g := liftVal a
    have hg_eq : Ideal.Quotient.mk I g = a.1 := hliftVal a
    have hg0 : MvPolynomial.eval p g = 0 := hliftVal_eval a
    let dp (h : MvPolynomial σ K) : Module.Dual K (σ → K) :=
      { toFun := fun v ↦ dirDeriv h p v
        map_add' := fun u v ↦ by
          simp only [dirDeriv, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [dirDeriv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum] }
    let D : Submodule K (Module.Dual K (σ → K)) :=
      Submodule.span K {φ : Module.Dual K (σ → K) | ∃ h ∈ I, dp h = φ}
    have hdg_mem : dp g ∈ D := by
      refine dual_mem_span_of_ker_le D (dp g) fun v hvD ↦ ?_
      have hvT : v ∈ T := fun h hh ↦ hvD (dp h) (Submodule.subset_span ⟨h, hh, rfl⟩)
      exact congrFun (congrArg DFunLike.coe hψa) ⟨v, hvT⟩
    have hmap_sq : ((MvPolynomial.vanishingIdeal K {p}) ^ 2).map (Ideal.Quotient.mk I) ≤
        m ^ 2 := by
      have hmap_le : (MvPolynomial.vanishingIdeal K {p}).map (Ideal.Quotient.mk I) ≤ m := by
        rw [Ideal.map_le_iff_le_comap]
        intro q hq
        change f (Ideal.Quotient.mk I q) = 0
        rw [hf_mk]
        have := (MvPolynomial.mem_vanishingIdeal_singleton_iff p q).mp hq
        rwa [MvPolynomial.aeval_eq_eval] at this
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hmap_le 2
    have hlin_in_m2 : ∀ φ ∈ D,
        Ideal.Quotient.mk I
          (∑ i : σ, MvPolynomial.C (φ (Pi.single i 1)) * (MvPolynomial.X i - MvPolynomial.C (p i)))
          ∈ m ^ 2 := by
      intro φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨h, hh, rfl⟩
        have hh0 : MvPolynomial.eval p h = 0 := by
          have := hh p hp; rwa [MvPolynomial.aeval_eq_eval] at this
        have hmem_m2 := hmap_sq (Ideal.mem_map_of_mem _ (taylor_sub_mem_sq p h))
        rw [map_sub, map_add, hh0, map_zero, map_zero, zero_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr hh, zero_sub] at hmem_m2
        have hneg := Submodule.neg_mem (m ^ 2) hmem_m2
        rw [neg_neg] at hneg
        have hcoeff_eq (i : σ) :
            dp h (Pi.single i 1) = MvPolynomial.eval p (MvPolynomial.pderiv i h) := by
          simp [dp, dirDeriv, Pi.single_apply]
        simpa only [hcoeff_eq] using hneg
      · simp
      · intro φ₁ φ₂ _ _ h1 h2
        have hsum :
            (∑ i : σ, MvPolynomial.C ((φ₁ + φ₂) (Pi.single i 1)) *
              (MvPolynomial.X i - MvPolynomial.C (p i))) =
            (∑ i : σ, MvPolynomial.C (φ₁ (Pi.single i 1)) *
              (MvPolynomial.X i - MvPolynomial.C (p i))) +
            (∑ i : σ, MvPolynomial.C (φ₂ (Pi.single i 1)) *
              (MvPolynomial.X i - MvPolynomial.C (p i))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [LinearMap.add_apply, map_add, add_mul]
        rw [hsum, map_add]
        exact Ideal.add_mem _ h1 h2
      · intro c φ _ h1
        have hsmul :
            (∑ i : σ, MvPolynomial.C ((c • φ) (Pi.single i 1)) *
              (MvPolynomial.X i - MvPolynomial.C (p i))) =
            MvPolynomial.C c * (∑ i : σ, MvPolynomial.C (φ (Pi.single i 1)) *
              (MvPolynomial.X i - MvPolynomial.C (p i))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by
            simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        rw [hsmul, map_mul]
        exact Ideal.mul_mem_left _ _ h1
    have hLg : Ideal.Quotient.mk I
        (∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i g)) *
          (MvPolynomial.X i - MvPolynomial.C (p i))) ∈ m ^ 2 := by
      have h1 := hlin_in_m2 (dp g) hdg_mem
      have hcoeff_eq (i : σ) :
          dp g (Pi.single i 1) = MvPolynomial.eval p (MvPolynomial.pderiv i g) := by
        simp [dp, dirDeriv, Pi.single_apply]
      simpa only [hcoeff_eq] using h1
    have hrem : Ideal.Quotient.mk I g - Ideal.Quotient.mk I
        (∑ i : σ, MvPolynomial.C (MvPolynomial.eval p (MvPolynomial.pderiv i g)) *
          (MvPolynomial.X i - MvPolynomial.C (p i))) ∈ m ^ 2 := by
      have h1 := hmap_sq (Ideal.mem_map_of_mem _ (taylor_sub_mem_sq p g))
      rwa [map_sub, map_add, hg0, map_zero, map_zero, zero_add] at h1
    have hfin := Ideal.add_mem _ hrem hLg
    rw [sub_add_cancel, hg_eq] at hfin
    exact hfin
  have hcot_le : Module.finrank K m.Cotangent ≤ Module.finrank K T := by
    calc Module.finrank K m.Cotangent
        ≤ Module.finrank K (Module.Dual K T) := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      _ = Module.finrank K T := Subspace.dual_finrank_eq
  exact hdim_le_cot.trans hcot_le

end TangentSpace

end Papers.arxiv_2210_01183
