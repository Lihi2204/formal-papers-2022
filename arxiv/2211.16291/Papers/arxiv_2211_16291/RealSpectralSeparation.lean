module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.BlockDiagRealization

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Real Spectral Stable/Unstable Separation (`arxiv.tex` Section 4.2)

This module proves the real invariant subspace separation theorem
(`controller_stable_unstable_separation`, `arxiv.tex` Section 4.2, equations (7)–(8)):

- **`controller_stable_unstable_separation`**: constructs a real coordinate transformation `Q_K`
  splitting any controller `(A_K, B_K, C_K)` into a Hurwitz-stable part `(A_<, B_<, C_<)` and
  an anti-stable/marginal part `(A_≥, B_≥, C_≥)`, preserving minimality on both blocks and
  decomposing
  `transferMatrix A_K B_K C_K = transferMatrix A_< B_< C_< + transferMatrix A_≥ B_≥ C_≥`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Real Spectral Stable/Unstable Separation (`arxiv.tex` Section 4.2) -/

section SpectralSeparation

private lemma aeval_restrict_eq {q : Type*} (T : Module.End ℝ (q → ℝ)) (V : Submodule ℝ (q → ℝ))
    (hV : ∀ v ∈ V, T v ∈ V) (r : ℝ[X]) (x : V) :
    ((Polynomial.aeval (T.restrict hV) r x : V) : q → ℝ) = Polynomial.aeval T r (x : q → ℝ) := by
  induction r using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial k c =>
    have hpow : ∀ y : V, (((T.restrict hV) ^ k) y : q → ℝ) = (T ^ k) (y : q → ℝ) := fun y ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg T ih
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, Submodule.coe_smul_of_tower, hpow]

private lemma aeval_map_ofRealHom {r : Type*} [Fintype r] [DecidableEq r]
    (M : Matrix r r ℝ) (p : ℝ[X]) :
    (Polynomial.aeval M p).map Complex.ofRealHom =
      Polynomial.aeval (M.map Complex.ofRealHom) (p.map Complex.ofRealHom) := by
  have hmul_c : ∀ X Y : Matrix r r ℝ,
      (X * Y).map Complex.ofRealHom =
        X.map Complex.ofRealHom * Y.map Complex.ofRealHom := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, Polynomial.map_add, map_add, ← hf, ← hg]
    ext a b
    simp
  | monomial k c =>
    have hpow : (M ^ k).map Complex.ofRealHom = (M.map Complex.ofRealHom) ^ k := by
      induction k with
      | zero => ext a b; simp [Matrix.one_apply, apply_ite Complex.ofRealHom]
      | succ k ih => rw [pow_succ, pow_succ, hmul_c, ih]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, ← hpow]
    ext a b
    simp

private lemma aeval_mulVec_of_eigenvector {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℂ} {s : ℂ} {v : r → ℂ} (hmv : M *ᵥ v = s • v) (p : ℂ[X]) :
    Polynomial.aeval M p *ᵥ v = p.eval s • v := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k c =>
    have hpow : (M ^ k) *ᵥ v = s ^ k • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmv, smul_smul,
          mul_comm (s ^ k) s, ← pow_succ']
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, smul_smul]

private lemma eval_charpoly_zero_of_aeval_zero {r : Type*} [Fintype r] [DecidableEq r]
    {M : Matrix r r ℝ} {p : ℝ[X]} (haev : Polynomial.aeval M p = 0)
    {s : ℂ} (hs : Polynomial.aeval s M.charpoly = 0) :
    (p.map Complex.ofRealHom).eval s = 0 := by
  have haev_map : (M.charpoly.map Complex.ofRealHom).eval s = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hs
    exact hs
  have hchar_map : (M.map Complex.ofRealHom).charpoly.eval s = 0 := by rwa [Matrix.charpoly_map]
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by simpa [Matrix.eval_charpoly] using hchar_map)
  have hmv' : (M.map Complex.ofRealHom) *ᵥ v = s • v :=
    (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hmv)).symm
  have haev_C : Polynomial.aeval (M.map Complex.ofRealHom) (p.map Complex.ofRealHom) = 0 := by
    rw [← aeval_map_ofRealHom M p, haev]
    ext a b; simp
  have hmulv := aeval_mulVec_of_eigenvector hmv' (p.map Complex.ofRealHom)
  rw [haev_C, Matrix.zero_mulVec] at hmulv
  by_contra hnz
  exact hv ((smul_eq_zero.mp hmulv.symm).resolve_left hnz)

private lemma splits_real_charpoly_factor (f : ℝ[X]) (hf : f.Monic) :
    ∃ p₁ p₂ : ℝ[X], p₁.Monic ∧ p₂.Monic ∧ p₁ * p₂ = f ∧ IsCoprime p₁ p₂ ∧
      (∀ s : ℂ, (p₁.map Complex.ofRealHom).eval s = 0 → s.re < 0) ∧
      (∀ s : ℂ, (p₂.map Complex.ofRealHom).eval s = 0 → 0 ≤ s.re) := by
  classical
  set qC : ℂ[X] := f.map Complex.ofRealHom
  have hq_mon : qC.Monic := hf.map Complex.ofRealHom
  have hq_splits : qC.Splits := IsAlgClosed.splits qC
  set R₁ : Multiset ℂ := qC.roots.filter (fun z : ℂ ↦ z.re < 0)
  set R₂ : Multiset ℂ := qC.roots.filter (fun z : ℂ ↦ 0 ≤ z.re)
  have hR_sum : R₁ + R₂ = qC.roots := by
    have hnot : (fun z : ℂ ↦ ¬ z.re < 0) = (fun z : ℂ ↦ 0 ≤ z.re) := by
      ext z; simp [not_lt]
    simpa only [R₁, R₂, hnot] using Multiset.filter_add_not (fun z : ℂ ↦ z.re < 0) qC.roots
  set P₁ : ℂ[X] := (R₁.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod
  set P₂ : ℂ[X] := (R₂.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod
  have hP₁_mon : P₁.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP₂_mon : P₂.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_mul : P₁ * P₂ = qC := by
    calc P₁ * P₂
        = ((R₁ + R₂).map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod := by
          rw [Multiset.map_add, Multiset.prod_add]
      _ = (qC.roots.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod := by rw [hR_sum]
      _ = qC := (hq_splits.eq_prod_roots_of_monic hq_mon).symm
  have hq_conj : qC.map (starRingEnd ℂ) = qC := by ext k; simp [qC]
  have hroots_conj : qC.roots.map (starRingEnd ℂ) = qC.roots := by
    calc qC.roots.map (starRingEnd ℂ) = (qC.map (starRingEnd ℂ)).roots :=
          (hq_splits.roots_map (starRingEnd ℂ)).symm
      _ = qC.roots := by rw [hq_conj]
  have hR₁_conj : R₁.map (starRingEnd ℂ) = R₁ := by
    have heq : R₁.map (starRingEnd ℂ) =
        (qC.roots.map (starRingEnd ℂ)).filter (fun z : ℂ ↦ z.re < 0) := by
      rw [Multiset.filter_map]; congr 2
    rw [heq, hroots_conj]
  have hR₂_conj : R₂.map (starRingEnd ℂ) = R₂ := by
    have heq : R₂.map (starRingEnd ℂ) =
        (qC.roots.map (starRingEnd ℂ)).filter (fun z : ℂ ↦ 0 ≤ z.re) := by
      rw [Multiset.filter_map]; congr 2
    rw [heq, hroots_conj]
  have hconj_poly : ∀ (R : Multiset ℂ), R.map (starRingEnd ℂ) = R →
      ((R.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod).map (starRingEnd ℂ) =
        (R.map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a)).prod := by
    intro R hR
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have hmap_fn : ((fun q : ℂ[X] ↦ q.map (starRingEnd ℂ)) ∘
        fun a : ℂ ↦ Polynomial.X - Polynomial.C a) =
        ((fun a : ℂ ↦ Polynomial.X - Polynomial.C a) ∘ starRingEnd ℂ) := by
      ext a; simp [Function.comp_apply]
    change (Multiset.map _ R).prod = _
    rw [hmap_fn, ← Multiset.map_map, hR]
  have hP₁_conj := hconj_poly R₁ hR₁_conj
  have hP₂_conj := hconj_poly R₂ hR₂_conj
  let toRealPoly (P : ℂ[X]) : ℝ[X] :=
    ∑ i ∈ P.support, Polynomial.monomial i (P.coeff i).re
  have hcoeff_toReal (P : ℂ[X]) (k : ℕ) : (toRealPoly P).coeff k = (P.coeff k).re := by
    dsimp only [toRealPoly]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k
        (fun i _ hi ↦ by
          split_ifs with h
          · subst h; exact absurd rfl hi
          · rfl)
        (fun h ↦ absurd hk h)]
      simp
    · rw [Finset.sum_eq_zero
        (fun i hi ↦ by
          split_ifs with h
          · subst h; exact absurd hi hk
          · rfl)]
      simp [Polynomial.notMem_support_iff.mp hk]
  have hmap_toReal (P : ℂ[X]) (hP : P.map (starRingEnd ℂ) = P) :
      (toRealPoly P).map Complex.ofRealHom = P := by
    ext k
    rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, hcoeff_toReal]
    have him : (P.coeff k).im = 0 := by
      have hc := congrArg (fun q : ℂ[X] ↦ q.coeff k) hP
      rw [Polynomial.coeff_map, starRingEnd_apply] at hc
      have hc_im := congrArg Complex.im hc
      simp at hc_im
      linarith
    exact Complex.ext rfl (by simp [him])
  set p₁ : ℝ[X] := toRealPoly P₁
  set p₂ : ℝ[X] := toRealPoly P₂
  have hp₁_map : p₁.map Complex.ofRealHom = P₁ := hmap_toReal P₁ hP₁_conj
  have hp₂_map : p₂.map Complex.ofRealHom = P₂ := hmap_toReal P₂ hP₂_conj
  have hp₁_mon : p₁.Monic := (Polynomial.monic_map_iff (f := Complex.ofRealHom)).mp (by
    rw [hp₁_map]; exact hP₁_mon)
  have hp₂_mon : p₂.Monic := (Polynomial.monic_map_iff (f := Complex.ofRealHom)).mp (by
    rw [hp₂_map]; exact hP₂_mon)
  have hmul : p₁ * p₂ = f := Polynomial.map_injective Complex.ofRealHom
    Complex.ofRealHom.injective (by rw [Polynomial.map_mul, hp₁_map, hp₂_map, hP_mul])
  have hroots₁ : P₁.roots = R₁ := Polynomial.roots_multiset_prod_X_sub_C R₁
  have hroots₂ : P₂.roots = R₂ := Polynomial.roots_multiset_prod_X_sub_C R₂
  have hroot₁ : ∀ s : ℂ, (p₁.map Complex.ofRealHom).eval s = 0 → s.re < 0 := fun s hs ↦ by
    rw [hp₁_map] at hs
    have hmem : s ∈ P₁.roots := (Polynomial.mem_roots hP₁_mon.ne_zero).mpr hs
    rw [hroots₁, Multiset.mem_filter] at hmem
    exact hmem.2
  have hroot₂ : ∀ s : ℂ, (p₂.map Complex.ofRealHom).eval s = 0 → 0 ≤ s.re := fun s hs ↦ by
    rw [hp₂_map] at hs
    have hmem : s ∈ P₂.roots := (Polynomial.mem_roots hP₂_mon.ne_zero).mpr hs
    rw [hroots₂, Multiset.mem_filter] at hmem
    exact hmem.2
  have hcop : IsCoprime p₁ p₂ := by
    set g : ℝ[X] := EuclideanDomain.gcd p₁ p₂
    have hg1 : g ∣ p₁ := EuclideanDomain.gcd_dvd_left p₁ p₂
    have hg2 : g ∣ p₂ := EuclideanDomain.gcd_dvd_right p₁ p₂
    have hg_ne0 : g ≠ 0 := fun h0 ↦ hp₁_mon.ne_zero (zero_dvd_iff.mp (h0 ▸ hg1))
    have hg_deg0 : g.natDegree = 0 := by
      by_contra hpos
      have hdegℂ : 0 < (g.map Complex.ofRealHom).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
        exact Nat.pos_of_ne_zero hpos
      have hdeg_pos : 0 < (g.map Complex.ofRealHom).degree := by
        rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hg_ne0)]
        exact_mod_cast hdegℂ
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      have hz1 : (p₁.map Complex.ofRealHom).eval z = 0 := by
        obtain ⟨c₁, hc₁⟩ := hg1
        rw [hc₁, Polynomial.map_mul, Polynomial.eval_mul, hz, zero_mul]
      have hz2 : (p₂.map Complex.ofRealHom).eval z = 0 := by
        obtain ⟨c₂, hc₂⟩ := hg2
        rw [hc₂, Polynomial.map_mul, Polynomial.eval_mul, hz, zero_mul]
      linarith [hroot₁ z hz1, hroot₂ z hz2]
    set c : ℝ := g.coeff 0
    have hg_eqC : g = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hg_deg0
    have hc0 : c ≠ 0 := fun h0 ↦ hg_ne0 (by rw [hg_eqC, h0, Polynomial.C_0])
    refine ⟨EuclideanDomain.gcdA p₁ p₂ * Polynomial.C c⁻¹,
      EuclideanDomain.gcdB p₁ p₂ * Polynomial.C c⁻¹, ?_⟩
    have hbez : g = p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂ :=
      EuclideanDomain.gcd_eq_gcd_ab p₁ p₂
    calc EuclideanDomain.gcdA p₁ p₂ * Polynomial.C c⁻¹ * p₁ +
          EuclideanDomain.gcdB p₁ p₂ * Polynomial.C c⁻¹ * p₂
        = (p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂) *
            Polynomial.C c⁻¹ := by ring
      _ = g * Polynomial.C c⁻¹ := by rw [← hbez]
      _ = Polynomial.C c * Polynomial.C c⁻¹ := by rw [hg_eqC]
      _ = 1 := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  exact ⟨p₁, p₂, hp₁_mon, hp₂_mon, hmul, hcop, hroot₁, hroot₂⟩

/-- **`arxiv.tex` Section 4.2 controller separation** (`eq:Jordan-normal-form`,
`eq:controller-separation`, `eq:controller-separation-state-space`):
any real state-space controller `(A_K, B_K, C_K)` admits an invertible real similarity `Q_K`
and a partition into open-LHP poles `A_<` (Hurwitz stable) and closed-RHP poles `A_≥`,
preserving controllability and observability on both parts and decomposing
`transferMatrix A_K B_K C_K = transferMatrix A_< B_< C_< + transferMatrix A_≥ B_≥ C_≥`. -/
theorem controller_stable_unstable_separation {q m p : Type*}
    [Fintype q] [DecidableEq q] [Fintype p]
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    ∃ (n₁ n₂ : ℕ) (_hn : n₁ + n₂ = Fintype.card q) (e : Fin n₁ ⊕ Fin n₂ ≃ q)
      (Q_K : Matrix q q ℝ)
      (A_lt : Matrix (Fin n₁) (Fin n₁) ℝ) (A_ge : Matrix (Fin n₂) (Fin n₂) ℝ)
      (B_lt : Matrix (Fin n₁) p ℝ) (B_ge : Matrix (Fin n₂) p ℝ)
      (C_lt : Matrix m (Fin n₁) ℝ) (C_ge : Matrix m (Fin n₂) ℝ),
      IsUnit Q_K ∧
      A_K = Q_K * (Matrix.fromBlocks A_lt 0 0 A_ge).reindex e e * Q_K⁻¹ ∧
      (Q_K⁻¹ * A_K * Q_K).reindex e.symm e.symm = Matrix.fromBlocks A_lt 0 0 A_ge ∧
      (Q_K⁻¹ * B_K).reindex e.symm (Equiv.refl p) = Matrix.fromRows B_lt B_ge ∧
      (C_K * Q_K).reindex (Equiv.refl m) e.symm = Matrix.fromCols C_lt C_ge ∧
      A_lt.IsHurwitzStable ∧
      (∀ s : ℂ, Polynomial.aeval s A_ge.charpoly = 0 → 0 ≤ s.re) ∧
      A_lt.charpoly * A_ge.charpoly = A_K.charpoly ∧
      transferMatrix A_K B_K C_K =
        transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge ∧
      (A_K.IsControllable B_K → A_lt.IsControllable B_lt ∧ A_ge.IsControllable B_ge) ∧
      (A_K.IsObservable C_K → A_lt.IsObservable C_lt ∧ A_ge.IsObservable C_ge) := by
  classical
  obtain ⟨p₁, p₂, _, _, hmul_p, hcop, hroot₁, hroot₂⟩ :=
    splits_real_charpoly_factor A_K.charpoly A_K.charpoly_monic
  obtain ⟨a, b, hab⟩ := hcop
  let T_lin : Module.End ℝ (q → ℝ) := A_K.mulVecLin
  let V₁ : Submodule ℝ (q → ℝ) := LinearMap.ker (Polynomial.aeval T_lin p₁)
  let V₂ : Submodule ℝ (q → ℝ) := LinearMap.ker (Polynomial.aeval T_lin p₂)
  have hch : Polynomial.aeval T_lin A_K.charpoly = 0 := by
    let φ_alg : Matrix q q ℝ →ₐ[ℝ] Module.End ℝ (q → ℝ) := Matrix.toLinAlgEquiv'.toAlgHom
    change Polynomial.aeval (φ_alg A_K) A_K.charpoly = 0
    rw [Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have hcompl : IsCompl V₁ V₂ := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro v hv
      rcases hv with ⟨hv₁, hv₂⟩
      rw [Submodule.mem_bot]
      have h1 : Polynomial.aeval T_lin p₁ v = 0 := hv₁
      have h2 : Polynomial.aeval T_lin p₂ v = 0 := hv₂
      have hid : Polynomial.aeval T_lin (a * p₁ + b * p₂) v = v := by
        rw [hab, map_one, one_apply_eq_self]
      rw [← hid, map_add, map_mul, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, h1, h2, map_zero, map_zero, add_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv1 : Polynomial.aeval T_lin (b * p₂) v ∈ V₁ := by
        change Polynomial.aeval T_lin p₁ (Polynomial.aeval T_lin (b * p₂) v) = 0
        rw [← mul_apply_eq_comp, ← map_mul]
        have hfac : p₁ * (b * p₂) = b * A_K.charpoly := by rw [← hmul_p]; ring
        rw [hfac, map_mul, mul_apply_eq_comp, hch, LinearMap.zero_apply, map_zero]
      have hv2 : Polynomial.aeval T_lin (a * p₁) v ∈ V₂ := by
        change Polynomial.aeval T_lin p₂ (Polynomial.aeval T_lin (a * p₁) v) = 0
        rw [← mul_apply_eq_comp, ← map_mul]
        have hfac : p₂ * (a * p₁) = a * A_K.charpoly := by rw [← hmul_p]; ring
        rw [hfac, map_mul, mul_apply_eq_comp, hch, LinearMap.zero_apply, map_zero]
      have hsum : Polynomial.aeval T_lin (b * p₂) v + Polynomial.aeval T_lin (a * p₁) v = v := by
        have hid : Polynomial.aeval T_lin (a * p₁ + b * p₂) v = v := by
          rw [hab, map_one, one_apply_eq_self]
        rw [map_add, LinearMap.add_apply, add_comm] at hid
        exact hid
      rw [← hsum]
      exact Submodule.add_mem_sup hv1 hv2
  have hinv_ker (p : ℝ[X]) : ∀ v ∈ LinearMap.ker (Polynomial.aeval T_lin p),
      T_lin v ∈ LinearMap.ker (Polynomial.aeval T_lin p) := fun v hv ↦ by
    change Polynomial.aeval T_lin p (T_lin v) = 0
    have hcomm : Polynomial.aeval T_lin p * T_lin = T_lin * Polynomial.aeval T_lin p := by
      conv_lhs => arg 2; rw [← Polynomial.aeval_X (R := ℝ) T_lin]
      conv_rhs => arg 1; rw [← Polynomial.aeval_X (R := ℝ) T_lin]
      rw [← map_mul, ← map_mul, mul_comm p Polynomial.X]
    calc Polynomial.aeval T_lin p (T_lin v)
        = (Polynomial.aeval T_lin p * T_lin) v := rfl
      _ = (T_lin * Polynomial.aeval T_lin p) v := by rw [hcomm]
      _ = T_lin (Polynomial.aeval T_lin p v) := rfl
      _ = 0 := by rw [show Polynomial.aeval T_lin p v = 0 from hv, map_zero]
  have hinv₁ : ∀ v ∈ V₁, T_lin v ∈ V₁ := hinv_ker p₁
  have hinv₂ : ∀ v ∈ V₂, T_lin v ∈ V₂ := hinv_ker p₂
  let n₁ : ℕ := Module.finrank ℝ V₁
  let n₂ : ℕ := Module.finrank ℝ V₂
  have hn : n₁ + n₂ = Fintype.card q := by
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hfin
    exact hfin.symm
  let e : Fin n₁ ⊕ Fin n₂ ≃ q := Fintype.equivOfCardEq (by simp [hn])
  let b₁ : Module.Basis (Fin n₁) ℝ V₁ := Module.finBasis ℝ V₁
  let b₂ : Module.Basis (Fin n₂) ℝ V₂ := Module.finBasis ℝ V₂
  let eprod : (V₁ × V₂) ≃ₗ[ℝ] (q → ℝ) := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  let efun : (q → ℝ) ≃ₗ[ℝ] (Fin n₁ ⊕ Fin n₂ → ℝ) :=
    { toFun := fun v ↦ Sum.elim (b₁.equivFun (eprod.symm v).1) (b₂.equivFun (eprod.symm v).2)
      map_add' := fun u v ↦ by ext (i | j) <;> simp [map_add]
      map_smul' := fun c v ↦ by ext (i | j) <;> simp [map_smul]
      invFun := fun w ↦ eprod (b₁.equivFun.symm (w ∘ Sum.inl), b₂.equivFun.symm (w ∘ Sum.inr))
      left_inv := fun v ↦ by
        simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr,
          LinearEquiv.symm_apply_apply, Prod.mk.eta, LinearEquiv.apply_symm_apply]
      right_inv := fun w ↦ by
        ext (i | j) <;>
          simp only [LinearEquiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
            LinearEquiv.apply_symm_apply, Function.comp_def] }
  let b : Module.Basis (Fin n₁ ⊕ Fin n₂) ℝ (q → ℝ) := Module.Basis.ofEquivFun efun
  have hefun_app (v : q → ℝ) :
      efun v = Sum.elim (b₁.equivFun (eprod.symm v).1) (b₂.equivFun (eprod.symm v).2) := rfl
  have hb_inl (i : Fin n₁) : b (Sum.inl i) = (b₁ i : q → ℝ) := by
    apply efun.injective
    have heq : (b₁ i : q → ℝ) = eprod (b₁ i, 0) := by simp [eprod]
    ext (k | k)
    · change b.equivFun (b (Sum.inl i)) (Sum.inl k) = efun (b₁ i : q → ℝ) (Sum.inl k)
      rw [b.equivFun_self, heq, hefun_app, eprod.symm_apply_apply]
      simp [Finsupp.single_apply]
    · change b.equivFun (b (Sum.inl i)) (Sum.inr k) = efun (b₁ i : q → ℝ) (Sum.inr k)
      rw [b.equivFun_self, heq, hefun_app, eprod.symm_apply_apply]
      simp
  have hb_inr (j : Fin n₂) : b (Sum.inr j) = (b₂ j : q → ℝ) := by
    apply efun.injective
    have heq : (b₂ j : q → ℝ) = eprod (0, b₂ j) := by simp [eprod]
    ext (k | k)
    · change b.equivFun (b (Sum.inr j)) (Sum.inl k) = efun (b₂ j : q → ℝ) (Sum.inl k)
      rw [b.equivFun_self, heq, hefun_app, eprod.symm_apply_apply]
      simp
    · change b.equivFun (b (Sum.inr j)) (Sum.inr k) = efun (b₂ j : q → ℝ) (Sum.inr k)
      rw [b.equivFun_self, heq, hefun_app, eprod.symm_apply_apply]
      simp [Finsupp.single_apply]
  let T₁ : Module.End ℝ V₁ := T_lin.restrict hinv₁
  let T₂ : Module.End ℝ V₂ := T_lin.restrict hinv₂
  let A_lt : Matrix (Fin n₁) (Fin n₁) ℝ := LinearMap.toMatrix b₁ b₁ T₁
  let A_ge : Matrix (Fin n₂) (Fin n₂) ℝ := LinearMap.toMatrix b₂ b₂ T₂
  let bq : Module.Basis q ℝ (q → ℝ) := b.reindex e
  let b0 : Module.Basis q ℝ (q → ℝ) := Pi.basisFun ℝ q
  let φ : (q → ℝ) ≃ₗ[ℝ] (q → ℝ) := b0.equiv bq (Equiv.refl q)
  let Q_K : Matrix q q ℝ := LinearMap.toMatrix b0 b0 φ.toLinearMap
  let Q_inv : Matrix q q ℝ := LinearMap.toMatrix b0 b0 φ.symm.toLinearMap
  have hQ_r : Q_K * Q_inv = 1 := by
    change LinearMap.toMatrix b0 b0 φ.toLinearMap *
      LinearMap.toMatrix b0 b0 φ.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix_mul]
    change LinearMap.toMatrix b0 b0 (φ.toLinearMap ∘ₗ φ.symm.toLinearMap) = 1
    rw [LinearEquiv.comp_coe, φ.symm_trans_self, LinearEquiv.refl_toLinearMap,
      LinearMap.toMatrix_id]
  have hQ_u : IsUnit Q_K := (Matrix.isUnit_iff_isUnit_det Q_K).mpr
    (isUnit_det_of_right_inverse hQ_r)
  have hQ_inv_eq : Q_K⁻¹ = Q_inv := by
    calc Q_K⁻¹ = Q_K⁻¹ * (Q_K * Q_inv) := by rw [hQ_r, Matrix.mul_one]
      _ = (Q_K⁻¹ * Q_K) * Q_inv := (Matrix.mul_assoc _ _ _).symm
      _ = Q_inv := by rw [Matrix.nonsing_inv_mul Q_K ((Matrix.isUnit_iff_isUnit_det Q_K).mp hQ_u),
          Matrix.one_mul]
  have hAK_lin : LinearMap.toMatrix b0 b0 T_lin = A_K := by
    ext i j; simp [b0, T_lin]
  have hconj_lin : Q_K⁻¹ * A_K * Q_K =
      LinearMap.toMatrix b0 b0 (φ.symm.toLinearMap ∘ₗ T_lin ∘ₗ φ.toLinearMap) := by
    rw [hQ_inv_eq, ← hAK_lin, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    rfl
  have hconj_blk : (Q_K⁻¹ * A_K * Q_K).reindex e.symm e.symm = Matrix.fromBlocks A_lt 0 0 A_ge := by
    rw [hconj_lin]
    have hsum₁ (j : Fin n₁) : T₁ (b₁ j) = ∑ k : Fin n₁, A_lt k j • b₁ k := by
      have hr := LinearMap.toMatrix_mulVec_repr b₁ b₁ T₁ (b₁ j)
      rw [← b₁.sum_repr (T₁ (b₁ j))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [b₁.repr_self] at hr
      have hk : (b₁.repr (T₁ (b₁ j))) k = A_lt k j := by
        simpa [A_lt, Matrix.mulVec, dotProduct, Finsupp.single_apply] using (congrFun hr k).symm
      rw [hk]
    have hsum₂ (j : Fin n₂) : T₂ (b₂ j) = ∑ k : Fin n₂, A_ge k j • b₂ k := by
      have hr := LinearMap.toMatrix_mulVec_repr b₂ b₂ T₂ (b₂ j)
      rw [← b₂.sum_repr (T₂ (b₂ j))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [b₂.repr_self] at hr
      have hk : (b₂.repr (T₂ (b₂ j))) k = A_ge k j := by
        simpa [A_ge, Matrix.mulVec, dotProduct, Finsupp.single_apply] using (congrFun hr k).symm
      rw [hk]
    have hφ (y : Fin n₁ ⊕ Fin n₂) : φ (b0 (e y)) = b y := by
      change (b0.equiv bq (Equiv.refl q)) (b0 (e y)) = b y
      rw [Module.Basis.equiv_apply]
      simp [bq]
    have hφ_symm (y : Fin n₁ ⊕ Fin n₂) : φ.symm (b y) = b0 (e y) :=
      φ.symm_apply_eq.mpr (hφ y).symm
    have hrepr (x : q → ℝ) (i : Fin n₁ ⊕ Fin n₂) :
        (b0.repr (φ.symm x)) (e i) = b.repr x i := by
      change b0.equivFun (φ.symm x) (e i) = b.repr x i
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, hφ_symm, b0.equivFun_self, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy
        have hne : e y ≠ e i := fun h ↦ hy (e.injective h)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have hTlin₁ (j : Fin n₁) : T_lin (φ (b0 (e (Sum.inl j)))) =
        ∑ k : Fin n₁, A_lt k j • b (Sum.inl k) := by
      rw [hφ, hb_inl]
      change ((T₁ (b₁ j) : V₁) : q → ℝ) = _
      rw [hsum₁ j, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul_of_tower, ← hb_inl]
    have hTlin₂ (j : Fin n₂) : T_lin (φ (b0 (e (Sum.inr j)))) =
        ∑ k : Fin n₂, A_ge k j • b (Sum.inr k) := by
      rw [hφ, hb_inr]
      change ((T₂ (b₂ j) : V₂) : q → ℝ) = _
      rw [hsum₂ j, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul_of_tower, ← hb_inr]
    ext (i | i) (j | j)
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        LinearMap.toMatrix_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hrepr,
        Matrix.fromBlocks_apply₁₁, hTlin₁]
      simp [Finsupp.single_apply]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        LinearMap.toMatrix_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hrepr,
        Matrix.fromBlocks_apply₁₂, hTlin₂]
      simp
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        LinearMap.toMatrix_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hrepr,
        Matrix.fromBlocks_apply₂₁, hTlin₁]
      simp
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        LinearMap.toMatrix_apply]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hrepr,
        Matrix.fromBlocks_apply₂₂, hTlin₂]
      simp [Finsupp.single_apply]
  have hconj_eq : Q_K⁻¹ * A_K * Q_K = (Matrix.fromBlocks A_lt 0 0 A_ge).reindex e e := by
    ext i j
    have hij := congrFun (congrFun hconj_blk (e.symm i)) (e.symm j)
    simpa [Matrix.reindex_apply] using hij
  have hAK_eq : A_K = Q_K * (Matrix.fromBlocks A_lt 0 0 A_ge).reindex e e * Q_K⁻¹ := by
    rw [← hconj_eq]
    have hQQ : Q_K * Q_K⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Q_K ((Matrix.isUnit_iff_isUnit_det Q_K).mp hQ_u)
    calc A_K = (Q_K * Q_K⁻¹) * A_K * (Q_K * Q_K⁻¹) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q_K * (Q_K⁻¹ * A_K * Q_K) * Q_K⁻¹ := by simp only [Matrix.mul_assoc]
  have haev₁ : Polynomial.aeval A_lt p₁ = 0 := by
    have hT₁ : Polynomial.aeval T₁ p₁ = 0 := by
      apply LinearMap.ext
      intro v
      have hz := aeval_restrict_eq T_lin V₁ hinv₁ p₁ v
      have hv : Polynomial.aeval T_lin p₁ (v : q → ℝ) = 0 := v.2
      rw [hv] at hz
      exact Subtype.ext (hz.trans Submodule.coe_zero.symm)
    change Polynomial.aeval (LinearMap.toMatrixAlgEquiv b₁ T₁) p₁ = 0
    rw [Polynomial.aeval_algHom_apply, hT₁, map_zero]
  have haev₂ : Polynomial.aeval A_ge p₂ = 0 := by
    have hT₂ : Polynomial.aeval T₂ p₂ = 0 := by
      apply LinearMap.ext
      intro v
      have hz := aeval_restrict_eq T_lin V₂ hinv₂ p₂ v
      have hv : Polynomial.aeval T_lin p₂ (v : q → ℝ) = 0 := v.2
      rw [hv] at hz
      exact Subtype.ext (hz.trans Submodule.coe_zero.symm)
    change Polynomial.aeval (LinearMap.toMatrixAlgEquiv b₂ T₂) p₂ = 0
    rw [Polynomial.aeval_algHom_apply, hT₂, map_zero]
  have hAlt_hurw : A_lt.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro s hs
    exact hroot₁ s (eval_charpoly_zero_of_aeval_zero haev₁ hs)
  have hAge_rhp : ∀ s : ℂ, Polynomial.aeval s A_ge.charpoly = 0 → 0 ≤ s.re := fun s hs ↦
    hroot₂ s (eval_charpoly_zero_of_aeval_zero haev₂ hs)
  have hQinv_u : IsUnit Q_K⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det Q_K⁻¹).mpr (isUnit_det_of_left_inverse
      (Matrix.mul_nonsing_inv Q_K ((Matrix.isUnit_iff_isUnit_det Q_K).mp hQ_u)))
  have hQinv_inv : (Q_K⁻¹)⁻¹ = Q_K :=
    Matrix.nonsing_inv_nonsing_inv Q_K ((Matrix.isUnit_iff_isUnit_det Q_K).mp hQ_u)
  have hchar_mul : A_lt.charpoly * A_ge.charpoly = A_K.charpoly := by
    have h1 : (Matrix.fromBlocks A_lt 0 0 A_ge).charpoly = A_lt.charpoly * A_ge.charpoly :=
      Matrix.charpoly_fromBlocks_zero₂₁ A_lt 0 A_ge
    refine h1.symm.trans ?_
    rw [← hconj_blk, Matrix.charpoly_reindex]
    have hc := charpoly_conj_eq A_K hQinv_u
    rwa [hQinv_inv] at hc
  let B_hat : Matrix (Fin n₁ ⊕ Fin n₂) p ℝ := (Q_K⁻¹ * B_K).reindex e.symm (Equiv.refl p)
  let C_hat : Matrix m (Fin n₁ ⊕ Fin n₂) ℝ := (C_K * Q_K).reindex (Equiv.refl m) e.symm
  let B_lt : Matrix (Fin n₁) p ℝ := Matrix.of fun i j ↦ B_hat (Sum.inl i) j
  let B_ge : Matrix (Fin n₂) p ℝ := Matrix.of fun i j ↦ B_hat (Sum.inr i) j
  let C_lt : Matrix m (Fin n₁) ℝ := Matrix.of fun i j ↦ C_hat i (Sum.inl j)
  let C_ge : Matrix m (Fin n₂) ℝ := Matrix.of fun i j ↦ C_hat i (Sum.inr j)
  have hB_blk : B_hat = Matrix.fromRows B_lt B_ge := by ext (i | i) j <;> rfl
  have hC_blk : C_hat = Matrix.fromCols C_lt C_ge := by ext i (j | j) <;> rfl
  have htr_conj : transferMatrix (Q_K⁻¹ * A_K * Q_K) (Q_K⁻¹ * B_K) (C_K * Q_K) =
      transferMatrix A_K B_K C_K := by
    simpa [hQinv_inv] using transferMatrix_conj_eq A_K B_K C_K hQinv_u
  have htr_split : transferMatrix A_K B_K C_K =
      transferMatrix A_lt B_lt C_lt + transferMatrix A_ge B_ge C_ge := by
    rw [← htr_conj, ← transferMatrix_reindex_eq e, hconj_blk,
      show (Q_K⁻¹ * B_K).reindex e.symm (Equiv.refl p) = Matrix.fromRows B_lt B_ge from hB_blk,
      show (C_K * Q_K).reindex (Equiv.refl m) e.symm = Matrix.fromCols C_lt C_ge from hC_blk]
    exact transferMatrix_fromBlocks_diag A_lt A_ge B_lt B_ge C_lt C_ge
  refine ⟨n₁, n₂, hn, e, Q_K, A_lt, A_ge, B_lt, B_ge, C_lt, C_ge,
    hQ_u, hAK_eq, hconj_blk, hB_blk, hC_blk, hAlt_hurw, hAge_rhp, hchar_mul, htr_split, ?_, ?_⟩
  · intro hctrl
    have hc1 : (Q_K⁻¹ * A_K * Q_K).IsControllable (Q_K⁻¹ * B_K) := by
      simpa [hQinv_inv] using (isControllable_conj_iff A_K B_K hQinv_u).mpr hctrl
    have hc2 : (Matrix.fromBlocks A_lt 0 0 A_ge).IsControllable (Matrix.fromRows B_lt B_ge) := by
      rw [← hconj_blk, ← hB_blk]
      exact (isControllable_reindex_iff e _ _).mpr hc1
    exact isControllable_blocks_of_fromBlocks_diag hc2
  · intro hobs
    have ho1 : (Q_K⁻¹ * A_K * Q_K).IsObservable (C_K * Q_K) := by
      simpa [hQinv_inv] using (isObservable_conj_iff A_K C_K hQinv_u).mpr hobs
    have ho2 : (Matrix.fromBlocks A_lt 0 0 A_ge).IsObservable (Matrix.fromCols C_lt C_ge) := by
      rw [← hconj_blk, ← hC_blk]
      exact (isObservable_reindex_iff e _ _).mpr ho1
    exact isObservable_blocks_of_fromBlocks_diag ho2

end SpectralSeparation

end Papers.arxiv_2211_16291
