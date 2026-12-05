module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_04932.QuadraticClaims
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Projection Mapping `T_{α, V}` and Generic Non-Degeneracy

This module formalizes Section 2.3 of Peleg–Shpilka (arXiv:2202.04932): the projection algebra
homomorphism `projMap V hV b α` sending a basis `b` of `V` to `α_i z` and fixing `V⊥`, the
measure-zero theorem for zero sets of nonzero multivariate polynomials on `ℝ^Δ`, preservation of
coprimality modulo `ℂ[z]` (Claim 2.16), preservation of pairwise linear independence (Claim 2.17),
the rank lower bound under projection (Claim 2.18), and the dimension recovery bound from `Δ`
linearly independent projections (Claim 2.19).

## Main definitions

* `Papers.arxiv_2202_04932.zVar`: the fresh variable `X (Fin.last n)` in `ℂ[x₁,...,xₙ, z]`.
* `Papers.arxiv_2202_04932.unitCube`: the unit cube `[0, 1]^Δ ⊆ ℝ^Δ`.
* `Papers.arxiv_2202_04932.projMap`: the projection homomorphism `T_{α, V}` (Definition 2.15).

## Main results

* `Papers.arxiv_2202_04932.volume_aeval_eq_zero`: the zero set in `ℝ^Δ` of any nonzero complex
  multivariate polynomial has Lebesgue measure zero.
* `Papers.arxiv_2202_04932.projMap_common_factor_mem_z`: Claim 2.16 (`cla:res-z-ampping`).
* `Papers.arxiv_2202_04932.projMap_linearIndependent_ae`: Claim 2.17 (`cla:still-indep`).
* `Papers.arxiv_2202_04932.sRank_projMap_ge`: Claim 2.18 (`cla:z-map-rank`).
* `Papers.arxiv_2202_04932.finrank_minSpaceSet_le_of_projMap`: Claim 2.19 (`cla:z-map-dimension`).
* `Papers.arxiv_2202_04932.exists_linIndep_unitCube_avoiding`: existence of `Δ` linearly
  independent vectors in `[0, 1]^Δ` avoiding any measure-zero set.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial MeasureTheory

/-! ### Measure-zero theorem for zero sets of nonzero complex polynomials on `ℝ^Δ` -/

/-- The unit cube `[0, 1]^Δ ⊆ (Fin Δ → ℝ)`. -/
def unitCube (Δ : ℕ) : Set (Fin Δ → ℝ) :=
  Set.pi Set.univ fun _ : Fin Δ => Set.Icc (0 : ℝ) 1

lemma volume_unitCube (Δ : ℕ) : volume (unitCube Δ) = 1 := by
  rw [unitCube, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- The zero locus in `ℝ^Δ` of any nonzero polynomial `p ∈ ℂ[y₁, ..., y_Δ]` has Lebesgue
measure zero. -/
theorem volume_aeval_eq_zero : ∀ {Δ : ℕ} {p : MvPolynomial (Fin Δ) ℂ}, p ≠ 0 →
    volume {α : Fin Δ → ℝ | aeval (fun i => (α i : ℂ)) p = 0} = 0 := by
  intro Δ
  induction Δ with
  | zero =>
    intro p hp
    have hpC : p = C (p.coeff 0) := MvPolynomial.eq_C_of_isEmpty p
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hpC, h, map_zero])
    have hemp : {α : Fin 0 → ℝ | aeval (fun i => (α i : ℂ)) p = 0} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hpC, aeval_C]
      exact hc
    rw [hemp, measure_empty]
  | succ d ih =>
    intro p hp
    let q : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d p
    have hq0 : q ≠ 0 :=
      fun h => hp ((MvPolynomial.finSuccEquiv ℂ d).injective (by simpa [q] using h))
    let lc : MvPolynomial (Fin d) ℂ := q.leadingCoeff
    have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    let S : Set (Fin (d + 1) → ℝ) := {α | aeval (fun i => (α i : ℂ)) p = 0}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hS_meas : MeasurableSet S := by
      have hcont : Continuous (fun α : Fin (d + 1) → ℝ => aeval (fun i => (α i : ℂ)) p) := by
        have h1 : Continuous (fun α : Fin (d + 1) → ℝ => (fun i => (α i : ℂ))) :=
          continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
        exact (MvPolynomial.continuous_eval p).comp h1
      exact isClosed_eq hcont continuous_const |>.measurableSet
    let S' : Set (ℝ × (Fin d → ℝ)) := e.symm ⁻¹' S
    have hS'_meas : MeasurableSet S' := hS_meas.preimage e.symm.measurable
    have hvol : volume S = (volume.prod volume) S' := by
      rw [← hmp.measure_preimage hS'_meas.nullMeasurableSet]
      congr 1; ext α; simp [S']
    rw [hvol, Measure.prod_apply_symm hS'_meas]
    have hBad : volume {β : Fin d → ℝ | aeval (fun i => (β i : ℂ)) lc = 0} = 0 := ih hlc0
    have hae : ∀ᵐ β ∂(volume : Measure (Fin d → ℝ)),
        volume ((Prod.mk · β) ⁻¹' S') = 0 := by
      have hae_lc : ∀ᵐ β ∂(volume : Measure (Fin d → ℝ)),
          aeval (fun i => (β i : ℂ)) lc ≠ 0 := by
        rw [ae_iff]; simpa using hBad
      filter_upwards [hae_lc] with β hβ
      let qβ : Polynomial ℂ := q.map (eval (fun i => (β i : ℂ)))
      have hqβ0 : qβ ≠ 0 := by
        intro h0
        apply hβ
        have hcoeff := congrArg (fun r : Polynomial ℂ => r.coeff q.natDegree) h0
        simpa [qβ, Polynomial.coeff_map, lc, MvPolynomial.aeval_eq_eval] using hcoeff
      have hsub : ((Prod.mk · β) ⁻¹' S') ⊆ (Complex.ofReal ⁻¹' (qβ.roots.toFinset : Set ℂ)) := by
        intro t ht
        have ht' : aeval (fun i => (e.symm (t, β) i : ℂ)) p = 0 := ht
        have hp0 : eval (fun i => (e.symm (t, β) i : ℂ)) p = 0 := by
          simpa [MvPolynomial.aeval_eq_eval] using ht'
        have heval : qβ.eval (t : ℂ) = eval (fun i => (e.symm (t, β) i : ℂ)) p := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' (fun i => (β i : ℂ)) (t : ℂ) p
          have hcons : (fun i : Fin (d + 1) => (e.symm (t, β) i : ℂ)) =
              Fin.cons (t : ℂ) (fun i => (β i : ℂ)) := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [e]
            · simp [e]
          rw [hcons, h1]
        rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqβ0,
          Polynomial.IsRoot, heval, hp0]
      have hfin : (Complex.ofReal ⁻¹' (qβ.roots.toFinset : Set ℂ)).Finite :=
        (qβ.roots.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)
      exact measure_mono_null hsub (hfin.measure_zero volume)
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Given a set `Bad ⊆ ℝ^Δ` of Lebesgue measure zero, there exist `Δ` linearly independent vectors
`α : Fin Δ → Fin Δ → ℝ` in the unit cube `[0, 1]^Δ` all lying outside `Bad`. -/
theorem exists_linIndep_unitCube_avoiding {Δ : ℕ} {Bad : Set (Fin Δ → ℝ)} (hBad : volume Bad = 0) :
    ∃ α : Fin Δ → Fin Δ → ℝ,
      (∀ t, α t ∈ unitCube Δ) ∧ (∀ t, α t ∉ Bad) ∧
      LinearIndependent ℂ (fun t : Fin Δ => fun i : Fin Δ => (α t i : ℂ)) := by
  suffices ∀ k : ℕ, k ≤ Δ →
      ∃ α : Fin k → Fin Δ → ℝ,
        (∀ t, α t ∈ unitCube Δ) ∧ (∀ t, α t ∉ Bad) ∧
        LinearIndependent ℂ (fun t : Fin k => fun i : Fin Δ => (α t i : ℂ)) from
    this Δ le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk
    obtain ⟨α, hcube, hnotBad, hli⟩ := ih (by omega)
    let U : Submodule ℂ (Fin Δ → ℂ) :=
      Submodule.span ℂ (Set.range fun t : Fin k => fun i : Fin Δ => (α t i : ℂ))
    have hU_dim : Module.finrank ℂ U < Δ := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
    have hU_ne_top : U ≠ ⊤ := fun htop => by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hU_dim; omega
    obtain ⟨v0, hv0⟩ : ∃ v0 : Fin Δ → ℂ, v0 ∉ U := by
      by_contra hall; push Not at hall; exact hU_ne_top (eq_top_iff.mpr fun v _ => hall v)
    obtain ⟨φ, hφv0, hφU⟩ := Submodule.exists_le_ker_of_notMem hv0
    let p : MvPolynomial (Fin Δ) ℂ := ∑ i : Fin Δ, C (φ (Pi.single i 1)) * X i
    have hp0 : p ≠ 0 := by
      intro h0
      apply hφv0
      have hvi : v0 = ∑ i : Fin Δ, v0 i • Pi.single i 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvi, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      have hci : φ (Pi.single i 1) = 0 := by
        have hp_mk : p = mkLinearForm (fun j => φ (Pi.single j 1)) :=
          (mkLinearForm_apply _).symm
        have := congrFun (congrArg linearVec (hp_mk ▸ h0)) i
        simpa [linearVec_mkLinearForm] using this
      rw [hci, smul_zero]
    have hp_vol : volume {x : Fin Δ → ℝ | aeval (fun i => (x i : ℂ)) p = 0} = 0 :=
      volume_aeval_eq_zero hp0
    have hunion_vol : volume (Bad ∪ {x : Fin Δ → ℝ | aeval (fun i => (x i : ℂ)) p = 0}) = 0 :=
      measure_union_null hBad hp_vol
    have hne : (unitCube Δ \ (Bad ∪ {x : Fin Δ →
      ℝ | aeval (fun i => (x i : ℂ)) p = 0})).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : unitCube Δ ⊆ Bad ∪ {x : Fin Δ → ℝ | aeval (fun i => (x i : ℂ)) p = 0} :=
        Set.sdiff_eq_empty.mp hemp
      have h1 : volume (unitCube Δ) = 0 := measure_mono_null hsub hunion_vol
      rw [volume_unitCube] at h1
      exact one_ne_zero h1
    obtain ⟨x, hxCube, hxNot⟩ := hne
    have hxNotBad : x ∉ Bad := fun h => hxNot (Or.inl h)
    have hxp : aeval (fun i => (x i : ℂ)) p ≠ 0 := fun h => hxNot (Or.inr h)
    have hxNotU : (fun i : Fin Δ => (x i : ℂ)) ∉ U := by
      intro hxU
      apply hxp
      have hφx : φ (fun i => (x i : ℂ)) = 0 := LinearMap.mem_ker.mp (hφU hxU)
      have hrew : aeval (fun i => (x i : ℂ)) p = φ (fun i => (x i : ℂ)) := by
        have hx_exp : (fun i : Fin Δ => (x i : ℂ)) = ∑ i : Fin Δ, (x i : ℂ) • Pi.single i 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hx_exp, map_sum]
        simp only [p, map_sum, map_mul, aeval_C, aeval_X, map_smul, smul_eq_mul,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hrew, hφx]
    let α' : Fin (k + 1) → Fin Δ → ℝ := Fin.snoc α x
    refine ⟨α', fun t => ?_, fun t => ?_, ?_⟩
    · cases t using Fin.lastCases with
      | last => simpa [α'] using hxCube
      | cast j => simpa [α'] using hcube j
    · cases t using Fin.lastCases with
      | last => simpa [α'] using hxNotBad
      | cast j => simpa [α'] using hnotBad j
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : (∑ t : Fin k, g t.castSucc • (fun i => (α t i : ℂ))) +
          g (Fin.last k) • (fun i => (x i : ℂ)) = 0 := by
        simpa [Fin.sum_univ_castSucc, α'] using hg
      have hglast : g (Fin.last k) = 0 := by
        by_contra hne0
        apply hxNotU
        have hx_eq : (fun i => (x i : ℂ)) =
            (-(g (Fin.last k))⁻¹) • ∑ t : Fin k, g t.castSucc • (fun i => (α t i : ℂ)) := by
          have h1 : g (Fin.last k) • (fun i => (x i : ℂ)) =
              - ∑ t : Fin k, g t.castSucc • (fun i => (α t i : ℂ)) :=
            eq_neg_of_add_eq_zero_right hsplit
          rw [← inv_smul_smul₀ hne0 (fun i => (x i : ℂ)), h1, smul_neg, neg_smul]
        rw [hx_eq]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
      rw [hglast, zero_smul, add_zero] at hsplit
      have hrest := Fintype.linearIndependent_iff.mp hli (fun t => g t.castSucc) hsplit
      intro t
      cases t using Fin.lastCases with
      | last => exact hglast
      | cast j => exact hrest j

/-! ### Definition and basic properties of the projection mapping `T_{α, V}` -/

/-- The distinguished fresh variable `z = X (Fin.last n)` in `ℂ[x₁, ..., xₙ, z]`. -/
@[expose] noncomputable def zVar (n : ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  X (Fin.last n)

lemma zVar_mem_linearForms (n : ℕ) : zVar n ∈ LinearForms (n + 1) :=
  isHomogeneous_X ℂ (Fin.last n)

lemma zVar_ne_zero (n : ℕ) : zVar n ≠ 0 :=
  X_ne_zero (Fin.last n)

/-- Partial derivative of `zVar n` along any original variable `j.castSucc` vanishes. -/
lemma pderiv_castSucc_zVar {n : ℕ} (j : Fin n) : pderiv j.castSucc (zVar n) = 0 := by
  rw [zVar, pderiv_X, Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm]

/-- Partial derivative of `zVar n` along `Fin.last n` equals `1`. -/
lemma pderiv_last_zVar (n : ℕ) : pderiv (Fin.last n) (zVar n) = 1 := by
  rw [zVar, pderiv_X, Pi.single_eq_same]

/-- Evaluating an `aeval` homomorphism at `zVar n` returns the last coordinate value. -/
lemma aeval_zVar {n : ℕ} {R : Type*} [CommSemiring R] [Algebra ℂ R] (f : Fin (n + 1) → R) :
    aeval f (zVar n) = f (Fin.last n) :=
  aeval_X f (Fin.last n)

/-- Renaming variables sends `zVar n` to `X (f (Fin.last n))`. -/
lemma rename_zVar {n : ℕ} {σ : Type*} (f : Fin (n + 1) → σ) :
    rename f (zVar n) = X (f (Fin.last n)) :=
  rename_X f (Fin.last n)

/-- Monomial representation of `zVar n`. -/
lemma zVar_eq_monomial (n : ℕ) :
    zVar n = monomial (Finsupp.single (Fin.last n) 1) (1 : ℂ) :=
  rfl

/-- Monomial representation of `zVar n ^ k`. -/
lemma zVar_pow_eq_monomial (n k : ℕ) :
    zVar n ^ k = monomial (Finsupp.single (Fin.last n) k) (1 : ℂ) :=
  X_pow_eq_monomial

/-- The projection mapping `T_{α, V} : ℂ[x₁,...,xₙ] →ₐ[ℂ] ℂ[x₁,...,xₙ, z]` (Definition 2.15),
sending each basis vector `b k` of `V` to `α k • z` and acting as the canonical variable embedding
`Fin.castSucc` on `V⊥`. -/
noncomputable def projMap {n : ℕ} (V : Submodule ℂ (MvPolynomial (Fin n) ℂ))
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval fun i =>
    C (∑ k, α k * b.repr ⟨X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1,
      sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩⟩ k) * zVar n +
      rename Fin.castSucc (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1

lemma projMap_apply_linear {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {a : MvPolynomial (Fin n) ℂ} (ha : a ∈ LinearForms n) :
    projMap V hV b α a =
      C (∑ k, α k * b.repr ⟨a - (projPerp V hV ⟨a, ha⟩).1, sub_projPerp_mem hV ⟨a, ha⟩⟩ k) *
        zVar n + rename Fin.castSucc (projPerp V hV ⟨a, ha⟩).1 := by
  have ha_eq : a = ∑ i : Fin n, linearVec a i • X i := by
    simpa [mkLinearForm_apply, C_mul'] using (mkLinearForm_linearVec ha).symm
  have ha_sub : (⟨a, ha⟩ : LinearForms n) =
      ∑ i : Fin n, linearVec a i • (⟨X i, isHomogeneous_X ℂ i⟩ : LinearForms n) :=
    Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using ha_eq)
  have hproj_eq : (projPerp V hV ⟨a, ha⟩).1 =
      ∑ i : Fin n, linearVec a i • (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1 := by
    conv_lhs => rw [ha_sub, map_sum]
    simp
  have hv_eq : (⟨a - (projPerp V hV ⟨a, ha⟩).1, sub_projPerp_mem hV ⟨a, ha⟩⟩ : V) =
      ∑ i : Fin n, linearVec a i •
        (⟨X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1,
          sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩⟩ : V) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_sub, Finset.sum_sub_distrib]
    rw [← ha_eq, ← hproj_eq]
  conv_lhs => rw [ha_eq, map_sum]
  have hterm : ∀ i : Fin n, projMap V hV b α (linearVec a i • X i) =
      C (linearVec a i * ∑ k, α k * b.repr ⟨X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1,
        sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩⟩ k) * zVar n +
      linearVec a i • rename Fin.castSucc (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1 := by
    intro i
    rw [map_smul]
    unfold projMap
    rw [aeval_X, smul_add, ← C_mul', ← mul_assoc, ← map_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [hv_eq]
    let vL : Fin n → V := fun i =>
      ⟨X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1,
        sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩⟩
    have hrepr : b.repr (∑ i, linearVec a i • vL i) =
        ∑ i, b.repr (linearVec a i • vL i) := map_sum b.repr _ _
    change ∑ x, C (linearVec a x * ∑ k, α k * b.repr (vL x) k) * zVar n =
      C (∑ k, α k * b.repr (∑ i, linearVec a i • vL i) k) * zVar n
    rw [hrepr]
    have h1 : ∀ k, (∑ i, b.repr (linearVec a i • vL i)) k =
        ∑ i, linearVec a i * b.repr (vL i) k := fun k => by
      have hsum := map_sum (Finsupp.lapply (R := ℂ) k)
        (fun i => b.repr (linearVec a i • vL i)) Finset.univ
      simpa only [Finsupp.lapply_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] using hsum
    have hcoeff : ∑ k, α k * (∑ i, b.repr (linearVec a i • vL i)) k =
        ∑ i, linearVec a i * ∑ k, α k * b.repr (vL i) k := by
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcoeff, map_sum, Finset.sum_mul]
  · rw [hproj_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

lemma projMap_apply_mem_V {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {v : MvPolynomial (Fin n) ℂ} (hv : v ∈ V) :
    projMap V hV b α v = C (∑ k, α k * b.repr ⟨v, hv⟩ k) * zVar n := by
  rw [projMap_apply_linear hV b α (hV hv)]
  have hp0 : projPerp V hV ⟨v, hV hv⟩ = 0 := projPerp_eq_zero_of_mem hV hv
  simp [hp0]

lemma projMap_apply_basis {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) (k : Fin (Module.finrank ℂ V)) :
    projMap V hV b α (b k).1 = C (α k) * zVar n := by
  rw [projMap_apply_mem_V hV b α (b k).2]
  have hrep : b.repr ⟨(b k).1, (b k).2⟩ = Finsupp.single k 1 := b.repr_self k
  rw [hrep]
  simp [Finsupp.single_apply]

lemma projMap_apply_mem_perp {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {u : MvPolynomial (Fin n) ℂ} (hu : u ∈ perpSpace V) :
    projMap V hV b α u = rename Fin.castSucc u := by
  rw [projMap_apply_linear hV b α (perpSpace_le_linearForms V hu)]
  have hp : projPerp V hV ⟨u, perpSpace_le_linearForms V hu⟩ = ⟨u, perpSpace_le_linearForms V hu⟩ :=
    projPerp_eq_self_of_mem_perp hV hu
  have hsub0 : (⟨u - (projPerp V hV ⟨u, perpSpace_le_linearForms V hu⟩).1,
      sub_projPerp_mem hV ⟨u, perpSpace_le_linearForms V hu⟩⟩ : V) = 0 := by
    apply Subtype.ext; simp [hp]
  rw [hsub0, map_zero]
  simp [hp]

lemma projMap_isHomogeneous {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : (projMap V hV b α p).IsHomogeneous d := by
  unfold projMap
  simpa only [one_mul] using hp.aeval _ fun i =>
    ((zVar_mem_linearForms n).C_mul _).add
      ((perpSpace_le_linearForms V (projPerp_mem_perpSpace hV _)).rename_isHomogeneous)

/-- Setting `z = 0` after `projMap V hV b α` recovers `restrictPerp V hV` (renamed via
`Fin.castSucc`). -/
lemma evalZZero_comp_projMap {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) (0 : MvPolynomial (Fin n) ℂ))
      (projMap V hV b α p) = restrictPerp V hV p := by
  have hcomp :
      (aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0)).comp (projMap V hV b α) =
        restrictPerp V hV := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, projMap, aeval_X, map_add, map_mul, zVar,
      Fin.snoc_last, mul_zero, zero_add]
    have hren : ∀ q : MvPolynomial (Fin n) ℂ,
        aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) (rename Fin.castSucc q) = q := by
      intro q
      rw [aeval_rename]
      have hfun : (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) ∘ Fin.castSucc = X := by
        ext j; simp
      rw [hfun, aeval_X_left]; rfl
    rw [hren, restrictPerp_apply_linear hV (isHomogeneous_X ℂ i)]
  exact AlgHom.congr_fun hcomp p

/-- Claim 2.18 (`cla:z-map-rank`): for every quadratic polynomial `Q` and every `α ∈ ℂ^Δ`,
`rank_s(T_{α, V}(Q)) ≥ rank_s(Q) - Δ`. -/
theorem sRank_projMap_ge {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (α : Fin (Module.finrank ℂ V) → ℂ) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q.IsHomogeneous 2) :
    sRank Q ≤ sRank (projMap V hV b α Q) + Module.finrank ℂ V := by
  have hTQ2 : (projMap V hV b α Q).IsHomogeneous 2 := projMap_isHomogeneous hV b α hQ
  obtain ⟨f, g, hf, hg, hrep⟩ := hasQuadRep_sRank hTQ2
  let ψ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0)
  have hψ_lin : ∀ {a : MvPolynomial (Fin (n + 1)) ℂ}, a ∈ LinearForms (n + 1) →
      ψ a ∈ LinearForms n := by
    intro a ha
    have h1 := ha.aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) fun i => by
      cases i using Fin.lastCases with
      | last => simp [isHomogeneous_zero]
      | cast j => simp only [Fin.snoc_castSucc]; exact isHomogeneous_X ℂ j
    change (aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) ℂ) 0) a).IsHomogeneous 1
    simpa only [one_mul] using h1
  have hrep_r : HasQuadRep (restrictPerp V hV Q) (sRank (projMap V hV b α Q)) := by
    refine ⟨fun k => ψ (f k), fun k => ψ (g k), fun k => hψ_lin (hf k), fun k => hψ_lin (hg k), ?_⟩
    conv_lhs => rw [← evalZZero_comp_projMap hV b α Q, hrep, map_sum]
    refine Finset.sum_congr rfl fun k _ => map_mul ψ (f k) (g k)
  exact (sRank_restrictPerp_ge hQ hV).trans (Nat.add_le_add_right (sRank_le_of_hasQuadRep hrep_r) _)

/-! ### Adapted basis change and polynomial dependence on `α` -/

/-- Basis change sending `b k` (`k < Δ`) to `X k` and an orthogonal basis of `V⊥` to `X j`
(`Δ ≤ j < n`). -/
noncomputable def adaptedEquiv {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) :
    LinearForms n ≃ₗ[ℂ] LinearForms n := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  have := finiteDimensional_of_le_linearForms (perpSpace_le_linearForms V)
  set Δ := Module.finrank ℂ V
  set d2 := Module.finrank ℂ (perpSpace V)
  have hsum : Δ + d2 = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (perpSpace V)
    rw [sup_perpSpace_eq_linearForms V hV, inf_perpSpace_eq_bot V hV, finrank_bot, add_zero,
      linearForms_finrank] at h1
    exact h1.symm
  let bP : Module.Basis (Fin d2) ℂ (perpSpace V) := Module.finBasisOfFinrankEq ℂ (perpSpace V) rfl
  let eSplit : LinearForms n ≃ₗ[ℂ] (V × perpSpace V) :=
    { toFun := fun a =>
        (⟨a.1 - (projPerp V hV a).1, sub_projPerp_mem hV a⟩,
          ⟨(projPerp V hV a).1, projPerp_mem_perpSpace hV a⟩)
      map_add' := fun _ _ => by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun _ _ => by ext <;> simp [smul_sub]
      invFun := fun p => ⟨p.1.1 + p.2.1, add_mem (hV p.1.2) (perpSpace_le_linearForms V p.2.2)⟩
      left_inv := fun a => by ext; simp
      right_inv := fun p => by
        have hp1 : projPerp V hV ⟨p.1.1, hV p.1.2⟩ = 0 := projPerp_eq_zero_of_mem hV p.1.2
        have hp2 : projPerp V hV ⟨p.2.1, perpSpace_le_linearForms V p.2.2⟩ =
            ⟨p.2.1, perpSpace_le_linearForms V p.2.2⟩ :=
          projPerp_eq_self_of_mem_perp hV p.2.2
        have hadd : projPerp V hV
            ⟨p.1.1 + p.2.1, add_mem (hV p.1.2) (perpSpace_le_linearForms V p.2.2)⟩ =
            ⟨p.2.1, perpSpace_le_linearForms V p.2.2⟩ := by
          have : (⟨p.1.1 + p.2.1, add_mem (hV p.1.2) (perpSpace_le_linearForms V p.2.2)⟩ :
              LinearForms n) = ⟨p.1.1, hV p.1.2⟩ + ⟨p.2.1, perpSpace_le_linearForms V p.2.2⟩ :=
            rfl
          rw [this, map_add, hp1, hp2, zero_add]
        ext <;> simp [hadd] }
  let eCoord : (V × perpSpace V) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun p i =>
        if hi : i.val < Δ then b.repr p.1 ⟨i.val, hi⟩ else bP.repr p.2 ⟨i.val - Δ, by omega⟩
      map_add' := fun p q => by ext i; by_cases hi : i.val < Δ <;> simp [hi]
      map_smul' := fun c p => by ext i; by_cases hi : i.val < Δ <;> simp [hi]
      invFun := fun f =>
        (b.repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨k.val, by omega⟩),
          bP.repr.symm (Finsupp.equivFunOnFinite.symm fun k => f ⟨Δ + k.val, by omega⟩))
      left_inv := fun p => by
        apply Prod.ext
        · apply b.repr.injective; ext k; simp
        · apply bP.repr.injective; ext k; simp
      right_inv := fun f => by
        ext i; dsimp only
        split_ifs with hi
        · simp
        · simp only [LinearEquiv.apply_symm_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
          congr 1; apply Fin.ext; dsimp; omega }
  exact (eSplit.trans eCoord).trans (linearFormsEquiv n).symm

/-- Canonical coordinate projection `coordProj α` sending `X i` (`i < Δ`) to `C (α i) * z` and
`X i` (`Δ ≤ i`) to `X i.castSucc`. -/
@[expose] noncomputable def coordProj {n Δ : ℕ} (α : Fin Δ → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval fun i =>
    if hi : i.val < Δ then C (α ⟨i.val, hi⟩) * zVar n else X i.castSucc

/-- Action of `coordProj α` on a variable `X i`. -/
lemma coordProj_X {n Δ : ℕ} (α : Fin Δ → ℂ) (i : Fin n) :
    coordProj α (X i) = if hi : i.val < Δ then C (α ⟨i.val, hi⟩) * zVar n else X i.castSucc :=
  aeval_X _ i

/-- `coordProj α` fixes constant polynomials `C c`. -/
lemma coordProj_C {n Δ : ℕ} (α : Fin Δ → ℂ) (c : ℂ) :
    coordProj (n := n) α (C c) = C c :=
  aeval_C _ c

/-- Extend a linear automorphism `e` of `LinearForms n` to `LinearForms (n + 1)` fixing `zVar n`. -/
noncomputable def extendAlgEquiv {n : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n) :
    MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  let φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    MvPolynomial.aeval (Fin.snoc (fun i => rename Fin.castSucc (e ⟨X i, isHomogeneous_X ℂ i⟩).1)
      (zVar n))
  let ψ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    MvPolynomial.aeval (Fin.snoc (fun i => rename Fin.castSucc (e.symm ⟨X i,
      isHomogeneous_X ℂ i⟩).1)
      (zVar n))
  AlgEquiv.ofAlgHom φ ψ
    (by
      apply MvPolynomial.algHom_ext
      intro j
      cases j using Fin.lastCases with
      | last => simp [φ, ψ, zVar]
      | cast i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, aeval_X, Fin.snoc_castSucc]
        have hcomp : φ.comp (rename Fin.castSucc) =
            (rename Fin.castSucc).comp (algHomOfLinearMap e.toLinearMap) := by
          apply MvPolynomial.algHom_ext; intro k; simp [φ, algHomOfLinearMap_X]
        have h1 := AlgHom.congr_fun hcomp (e.symm ⟨X i, isHomogeneous_X ℂ i⟩).1
        simp only [AlgHom.comp_apply] at h1
        rw [h1, algHomOfLinearMap_apply_linear e.toLinearMap (e.symm _).2]
        simp)
    (by
      apply MvPolynomial.algHom_ext
      intro j
      cases j using Fin.lastCases with
      | last => simp [φ, ψ, zVar]
      | cast i =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, aeval_X, Fin.snoc_castSucc]
        have hcomp : ψ.comp (rename Fin.castSucc) =
            (rename Fin.castSucc).comp (algHomOfLinearMap e.symm.toLinearMap) := by
          apply MvPolynomial.algHom_ext; intro k; simp [ψ, algHomOfLinearMap_X]
        have h1 := AlgHom.congr_fun hcomp (e ⟨X i, isHomogeneous_X ℂ i⟩).1
        simp only [AlgHom.comp_apply] at h1
        rw [h1, algHomOfLinearMap_apply_linear e.symm.toLinearMap (e _).2]
        simp)

lemma coordProj_isHomogeneous {n Δ d : ℕ} (α : Fin Δ → ℂ) {p : MvPolynomial (Fin n) ℂ}
    (hp : p.IsHomogeneous d) : (coordProj α p).IsHomogeneous d := by
  have h := hp.aeval
    (fun i : Fin n => if hi : i.val < Δ then C (α ⟨i.val, hi⟩) * zVar n else X i.castSucc)
    fun i => by
      by_cases hi : i.val < Δ
      · simp only [hi, ↓reduceDIte]; exact (zVar_mem_linearForms n).C_mul _
      · simp only [hi, ↓reduceDIte]; exact isHomogeneous_X ℂ i.castSucc
  rwa [one_mul] at h

lemma extendAlgEquiv_zVar {n : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n) :
    extendAlgEquiv e (zVar n) = zVar n := by
  simp [extendAlgEquiv, zVar]

lemma extendAlgEquiv_isHomogeneous {n d : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n)
    {p : MvPolynomial (Fin (n + 1)) ℂ} (hp : p.IsHomogeneous d) :
    (extendAlgEquiv e p).IsHomogeneous d := by
  have h := hp.aeval
    (Fin.snoc (fun i => rename Fin.castSucc (e ⟨X i, isHomogeneous_X ℂ i⟩).1) (zVar n))
    fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact zVar_mem_linearForms n
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact (e ⟨X i, isHomogeneous_X ℂ i⟩).2.rename_isHomogeneous
  rw [one_mul] at h
  exact h

lemma extendAlgEquiv_symm_isHomogeneous {n d : ℕ} (e : LinearForms n ≃ₗ[ℂ] LinearForms n)
    {p : MvPolynomial (Fin (n + 1)) ℂ} (hp : p.IsHomogeneous d) :
    ((extendAlgEquiv e).symm p).IsHomogeneous d := by
  have h := hp.aeval
    (Fin.snoc (fun i => rename Fin.castSucc (e.symm ⟨X i, isHomogeneous_X ℂ i⟩).1) (zVar n))
    fun j => by
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact zVar_mem_linearForms n
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact (e.symm ⟨X i, isHomogeneous_X ℂ i⟩).2.rename_isHomogeneous
  rw [one_mul] at h
  exact h

lemma adaptedEquiv_apply_basis {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (hΔ : Module.finrank ℂ V ≤ n) (k : Fin (Module.finrank ℂ V)) :
    (adaptedEquiv hV b ⟨(b k).1, hV (b k).2⟩).1 = X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ := by
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  have := finiteDimensional_of_le_linearForms (perpSpace_le_linearForms V)
  have hsub_eq : adaptedEquiv hV b ⟨(b k).1, hV (b k).2⟩ =
      ⟨X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩, isHomogeneous_X ℂ _⟩ := by
    apply (linearFormsEquiv n).injective
    ext j
    have hproj : projPerp V hV ⟨(b k).1, hV (b k).2⟩ = 0 := projPerp_eq_zero_of_mem hV (b k).2
    have hsub : (⟨(b k).1 - (projPerp V hV ⟨(b k).1, hV (b k).2⟩).1,
        sub_projPerp_mem hV ⟨(b k).1, hV (b k).2⟩⟩ : V) = b k :=
      Subtype.ext (by simp [hproj])
    have hperp0 : (⟨(projPerp V hV ⟨(b k).1, hV (b k).2⟩).1,
        projPerp_mem_perpSpace hV ⟨(b k).1, hV (b k).2⟩⟩ : perpSpace V) = 0 :=
      Subtype.ext (by simp [hproj])
    have hX : (linearFormsEquiv n) ⟨X ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩, isHomogeneous_X ℂ _⟩ j =
        Pi.single (M := fun _ => ℂ) (⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ : Fin n) (1 : ℂ) j := by
      rw [linearFormsEquiv_apply]
      exact congrFun (linearVec_X (⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ : Fin n)) j
    rw [hX]
    simp only [adaptedEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hsub, hperp0, map_zero]
    split_ifs with hj
    · simp [Finsupp.single_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
    · have hne : j ≠ ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩ := fun h =>
        hj (by rw [h]; exact k.isLt)
      simp [hne]
  exact congrArg Subtype.val hsub_eq

lemma adaptedEquiv_apply_perp_lt {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    {u : MvPolynomial (Fin n) ℂ} (hu : u ∈ perpSpace V) (i : Fin n)
    (hi : i.val < Module.finrank ℂ V) :
    linearVec (adaptedEquiv hV b ⟨u, perpSpace_le_linearForms V hu⟩).1 i = 0 := by
  have hproj : projPerp V hV ⟨u, perpSpace_le_linearForms V hu⟩ =
      ⟨u, perpSpace_le_linearForms V hu⟩ := projPerp_eq_self_of_mem_perp hV hu
  have hsub0 : (⟨u - (projPerp V hV ⟨u, perpSpace_le_linearForms V hu⟩).1,
      sub_projPerp_mem hV ⟨u, perpSpace_le_linearForms V hu⟩⟩ : V) = 0 :=
    Subtype.ext (by simp [hproj])
  rw [← linearFormsEquiv_apply]
  simp only [adaptedEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hsub0, hi,
    ↓reduceDIte, map_zero, Finsupp.zero_apply]

lemma extendAlgEquiv_comp_projMap {n : ℕ} {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)}
    (hV : V ≤ LinearForms n) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
    (hΔ : Module.finrank ℂ V ≤ n) (α : Fin (Module.finrank ℂ V) → ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    extendAlgEquiv (adaptedEquiv hV b) (projMap V hV b α p) =
      coordProj α (algEquivOfLinearEquiv (adaptedEquiv hV b) p) := by
  let e := adaptedEquiv hV b
  have hcomp : (extendAlgEquiv e).toAlgHom.comp (projMap V hV b α) =
      (coordProj α).comp (algEquivOfLinearEquiv e).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hsplit : X i = (X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1) +
        (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1 := by ring
    set v := X i - (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1
    set u := (projPerp V hV ⟨X i, isHomogeneous_X ℂ i⟩).1
    have hv : v ∈ V := sub_projPerp_mem hV ⟨X i, isHomogeneous_X ℂ i⟩
    have hu : u ∈ perpSpace V := projPerp_mem_perpSpace hV ⟨X i, isHomogeneous_X ℂ i⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [hsplit, map_add, map_add, map_add, map_add]
    congr 1
    · have hv_exp : v = ∑ k : Fin (Module.finrank ℂ V), b.repr ⟨v, hv⟩ k • (b k).1 := by
        have h1 : (∑ k : Fin (Module.finrank ℂ V), b.repr ⟨v, hv⟩ k • b k : V) = ⟨v, hv⟩ :=
          b.sum_repr ⟨v, hv⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
      rw [hv_exp, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, map_smul, map_smul, projMap_apply_basis hV b α k,
        algEquivOfLinearEquiv_apply_linear e (hV (b k).2), adaptedEquiv_apply_basis hV b hΔ k,
        map_mul, show extendAlgEquiv e (C (α k)) = C (α k) from (extendAlgEquiv e).commutes (α k)]
      simp [extendAlgEquiv, coordProj, zVar, k.isLt]
    · rw [projMap_apply_mem_perp hV b α hu]
      have hlhs : extendAlgEquiv e (rename Fin.castSucc u) =
          rename Fin.castSucc (algEquivOfLinearEquiv e u) := by
        have hcr : (extendAlgEquiv e).toAlgHom.comp (rename Fin.castSucc) =
            (rename Fin.castSucc).comp (algEquivOfLinearEquiv e).toAlgHom := by
          apply MvPolynomial.algHom_ext; intro j
          simp [extendAlgEquiv, algEquivOfLinearEquiv_apply_linear e (isHomogeneous_X ℂ j)]
        exact AlgHom.congr_fun hcr u
      rw [hlhs, algEquivOfLinearEquiv_apply_linear e (perpSpace_le_linearForms V hu)]
      have heu_lin := (e ⟨u, perpSpace_le_linearForms V hu⟩).2
      conv_lhs => rw [← mkLinearForm_linearVec heu_lin, mkLinearForm_apply]
      conv_rhs => rw [← mkLinearForm_linearVec heu_lin, mkLinearForm_apply]
      simp only [map_sum, map_mul, rename_C, rename_X, coordProj, aeval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (aeval (fun i : Fin n => if hi : i.val < Module.finrank ℂ V then
          C (α ⟨i.val, hi⟩) * zVar n else X i.castSucc))
          (C (linearVec (e ⟨u, perpSpace_le_linearForms V hu⟩).1 j)) =
          C (linearVec (e ⟨u, perpSpace_le_linearForms V hu⟩).1 j) from aeval_C _ _]
      split_ifs with hj
      · have hz := adaptedEquiv_apply_perp_lt hV b hu j hj
        simp [e, hz]
      · rfl
  exact AlgHom.congr_fun hcomp p

/-- For any nonzero polynomial `p ∈ ℂ[x₁,...,xₙ]`, the set of `α ∈ ℝ^Δ` for which
`coordProj (fun i => (α i : ℂ)) p = 0` has Lebesgue measure zero. -/
lemma volume_coordProj_eq_zero {n Δ : ℕ} (hΔ : Δ ≤ n) {p : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) :
    volume {α : Fin Δ → ℝ | coordProj (fun i => (α i : ℂ)) p = 0} = 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.exists_coeff_ne_zero hp
  let d₀ : ℕ := ∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m₀ i
  let mTail : Fin n →₀ ℕ := m₀.filter fun i : Fin n => Δ ≤ i.val
  let mTarget : Fin (n + 1) →₀ ℕ :=
    Finsupp.single (Fin.last n) d₀ + mTail.mapDomain Fin.castSucc
  let q : MvPolynomial (Fin Δ) ℂ :=
    ∑ m ∈ p.support.filter (fun m =>
        (∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m i) = d₀ ∧
        m.filter (fun i : Fin n => Δ ≤ i.val) = mTail),
      monomial (Finsupp.equivFunOnFinite.symm fun k : Fin Δ => m ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩)
        (p.coeff m)
  have hq0 : q ≠ 0 := by
    intro h0
    let k₀ : Fin Δ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin Δ =>
      m₀ ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩
    have hc := congrArg (fun r : MvPolynomial (Fin Δ) ℂ => r.coeff k₀) h0
    simp only [q, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · exact hm₀ (by simpa [k₀] using hc)
    · intro m hm hmne
      have hne_k : (Finsupp.equivFunOnFinite.symm fun k : Fin Δ =>
          m ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩) ≠ k₀ := by
        intro heq
        apply hmne
        ext i
        by_cases hi : i.val < Δ
        · have := congrFun (congrArg DFunLike.coe heq) ⟨i.val, hi⟩
          simpa [k₀] using this
        · have htail := (mem_filter.mp hm).2.2
          have := congrFun (congrArg DFunLike.coe htail) i
          simpa [mTail, Finsupp.filter_apply, Nat.le_of_not_lt hi] using this
      simp [coeff_monomial, hne_k]
    · intro hnot
      exact absurd (mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hm₀, rfl, rfl⟩) hnot
  have hsub : {α : Fin Δ → ℝ | coordProj (fun i => (α i : ℂ)) p = 0} ⊆
      {α : Fin Δ → ℝ | aeval (fun i => (α i : ℂ)) q = 0} := by
    intro α hα
    have hcoeff : (coordProj (fun i => (α i : ℂ)) p).coeff mTarget =
        aeval (fun i => (α i : ℂ)) q := by
      have hmon : ∀ m : Fin n →₀ ℕ,
          coordProj (fun i => (α i : ℂ)) (monomial m (p.coeff m)) =
            monomial (Finsupp.single (Fin.last n)
                (∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m i) +
              (m.filter fun i : Fin n => Δ ≤ i.val).mapDomain Fin.castSucc)
              (p.coeff m * ∏ k : Fin Δ, (α k : ℂ) ^ m ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩) := by
        intro m
        rw [monomial_eq, map_mul,
          show coordProj (fun i => (α i : ℂ)) (C (p.coeff m)) = C (p.coeff m) from
            (coordProj (fun i => (α i : ℂ))).commutes _,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          map_prod,
          ← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n => i.val < Δ)]
        have hleft : ∏ i ∈ univ.filter (fun i : Fin n => i.val < Δ),
            coordProj (fun k => (α k : ℂ)) (X i) ^ m i =
            C (∏ k : Fin Δ, (α k : ℂ) ^ m ⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩) *
              zVar n ^ (∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m i) := by
          have h1 : ∏ i ∈ univ.filter (fun i : Fin n => i.val < Δ),
              coordProj (fun k => (α k : ℂ)) (X i) ^ m i =
              (∏ i ∈ univ.filter (fun i : Fin n => i.val < Δ),
                C (if hi : i.val < Δ then (α ⟨i.val, hi⟩ : ℂ) ^ m i else 1)) *
              (∏ i ∈ univ.filter (fun i : Fin n => i.val < Δ), zVar n ^ m i) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hlt : i.val < Δ := (mem_filter.mp hi).2
            simp [coordProj, hlt, mul_pow, map_pow]
          rw [h1, Finset.prod_pow_eq_pow_sum, ← map_prod]
          congr 2
          refine Finset.prod_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin Δ → ℕ) h))
            (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hΔ⟩, mem_filter.mpr ⟨mem_univ _, k.isLt⟩,
              Fin.ext rfl⟩)
            (fun i hi => by simp [(mem_filter.mp hi).2])
        have hright : ∏ i ∈ univ.filter (fun i : Fin n => ¬ i.val < Δ),
            coordProj (fun k => (α k : ℂ)) (X i) ^ m i =
            monomial ((m.filter fun i : Fin n => Δ ≤ i.val).mapDomain Fin.castSucc) 1 := by
          rw [monomial_eq, map_one, one_mul,
            Finsupp.prod_mapDomain_index_inj (Fin.castSucc_injective n),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n => Δ ≤ i.val)]
          have hzero : ∏ i ∈ univ.filter (fun i : Fin n => ¬ Δ ≤ i.val),
              (X i.castSucc : MvPolynomial (Fin (n + 1)) ℂ) ^
                (m.filter fun j : Fin n => Δ ≤ j.val) i = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hni : ¬ Δ ≤ i.val := (mem_filter.mp hi).2
              simp [hni]
          rw [hzero, mul_one]
          have hfeq : univ.filter (fun i : Fin n => ¬ i.val < Δ) =
              univ.filter (fun i : Fin n => Δ ≤ i.val) := by
            ext i; simp [not_lt]
          rw [hfeq]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hge : Δ ≤ i.val := (mem_filter.mp hi).2
          simp [coordProj, Nat.not_lt_of_ge hge, hge]
        simp_rw [map_pow]
        rw [hleft, hright, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, zVar,
          X_pow_eq_monomial, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
      simp_rw [hmon, coeff_monomial]
      rw [← Finset.sum_filter, map_sum]
      have hfilt_eq : p.support.filter (fun m =>
          Finsupp.single (Fin.last n)
            (∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m i) +
            (m.filter fun i : Fin n => Δ ≤ i.val).mapDomain Fin.castSucc = mTarget) =
          p.support.filter (fun m =>
            (∑ i ∈ univ.filter (fun i : Fin n => i.val < Δ), m i) = d₀ ∧
            m.filter (fun i : Fin n => Δ ≤ i.val) = mTail) := by
        ext m
        simp only [mem_filter, and_congr_right_iff]
        intro _
        constructor
        · intro heq
          have hlast := congrFun (congrArg DFunLike.coe heq) (Fin.last n)
          have hnot_last : ∀ f : Fin n →₀ ℕ, f.mapDomain Fin.castSucc (Fin.last n) = 0 := fun f =>
            Finsupp.mapDomain_of_notMem_range f _ (by
              rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
          simp only [mTarget, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hnot_last,
            add_zero] at hlast
          refine ⟨hlast, Finsupp.ext fun i => ?_⟩
          have hi := congrFun (congrArg DFunLike.coe heq) i.castSucc
          simp only [mTarget, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), zero_add,
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n)] at hi
          exact hi
        · rintro ⟨h1, h2⟩; simp [mTarget, h1, h2]
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
        (fun _ _ => pow_zero _)]
      simp
    change aeval (fun i => (α i : ℂ)) q = 0
    have hα0 : coordProj (fun i => (α i : ℂ)) p = 0 := hα
    rw [← hcoeff, hα0]
    simp
  exact measure_mono_null hsub (volume_aeval_eq_zero hq0)

end Papers.arxiv_2202_04932

end
