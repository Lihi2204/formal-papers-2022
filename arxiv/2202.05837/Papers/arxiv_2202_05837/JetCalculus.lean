module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.RingTheory.MvPolynomial.SeparateVariable

/-!
# Smooth Jet Calculus, Leibniz Bubble Vanishing, Hermite–Lagrange, and Hyperplane Division

Jet calculus and hyperplane-division foundations for 3D and 4D $C^m$-$P_k^{(n)}$ finite elements in
`main.tex`: globally $C^\infty$ functions (`smoothFunSubmodule`),
directional derivative functionals (`dirJetLM`, `polyDirJetLM`), span-based jet vanishing,
Leibniz/hyperplane bubble vanishing, `MvPolynomial.hasseDeriv` peeling, 1D Hermite–Lagrange
unisolvency (`isUnisolvent_degreeLE_hermiteLagrange`), and coordinate/affine hyperplane division.

## Main declarations

* `Papers.arxiv_2202_05837.smoothFunSubmodule`, `dirJetLM`, `polyDirJetLM`: smooth functions and
  iterated directional jet functionals.
* `Papers.arxiv_2202_05837.iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span`,
  `iteratedFDeriv_eq_zero_on_affineSubspace_of_normal`: spanning-set and subspace jet vanishing.
* `Papers.arxiv_2202_05837.iteratedFDeriv_pow_mul_eq_zero_of_eq_zero`,
  `iteratedFDeriv_prod_pow_mul_eq_zero_of_eq_zero`, `iteratedFDerivAlong_pow_mul_eq`,
  `eval_hasseDeriv_eq_zero_of_prod_X_pow_mul`: analytic and `hasseDeriv` bubble peeling.
* `Papers.arxiv_2202_05837.isUnisolvent_degreeLE_hermiteLagrange`,
  `exists_polyFunSubmodule_pow_mul_of_vanish`,
  `polyFunSubmodule_eq_zero_on_hyperplane_of_openSubset`: 1D Hermite–Lagrange unisolvency,
  affine hyperplane division, and hyperplane open-subset extension.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology


section SmoothFunctions
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real vector submodule of globally $C^\infty$ functions `E → ℝ`. -/
@[nolint defsWithUnderscore]
def smoothFunSubmodule : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ (∞ : ℕ∞ω) f}
  zero_mem' := (contDiff_zero_fun : ContDiff ℝ (∞ : ℕ∞ω) (0 : E → ℝ))
  add_mem' hf hg := ContDiff.add (mem_ofPred_eq.mp hf) (mem_ofPred_eq.mp hg)
  smul_mem' c _ hf := (contDiff_const (c := c)).smul (mem_ofPred_eq.mp hf)

/-- Carrier type of globally $C^\infty$ functions `E → ℝ`. -/
@[nolint defsWithUnderscore]
abbrev SmoothFun := smoothFunSubmodule E
variable {E}

@[simp, grind =] theorem mem_smoothFunSubmodule_iff {f : E → ℝ} :
    f ∈ smoothFunSubmodule E ↔ ContDiff ℝ (∞ : ℕ∞ω) f := Iff.rfl

/-- Every continuous affine map is `C^n` for any `n : ℕ∞ω`. -/
theorem contDiff_continuousAffineMap {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : G →ᴬ[ℝ] F) (n : ℕ∞ω) : ContDiff ℝ n A := by
  rw [show (A : G → F) = fun x ↦ A 0 + A.contLinear x from funext fun x ↦ by
    simpa [vadd_eq_add, add_comm] using A.toAffineMap.map_vadd (0 : G) x]
  exact contDiff_const.add A.contLinear.contDiff

/-- Every multivariate polynomial evaluation is `C^n` on `σ → ℝ`. -/
theorem contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : σ → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).contDiff

/-- Every polynomial function `f ∈ Module.polyFunSubmodule E k` is `C^n` on `E`. -/
theorem contDiff_of_mem_polyFunSubmodule [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) (n : ℕ∞ω) : ContDiff ℝ n f := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨p, _, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  rw [show f = (fun x ↦ MvPolynomial.eval x p) ∘ e.toLinearMap.toContinuousLinearMap from
    funext hfp]
  exact (contDiff_eval_mvPolynomial p n).comp e.toLinearMap.toContinuousLinearMap.contDiff

/-- `Module.polyFunSubmodule E k` is contained in `smoothFunSubmodule E`. -/
theorem polyFunSubmodule_le_smoothFunSubmodule [FiniteDimensional ℝ E] (k : ℕ) :
    Module.polyFunSubmodule E k ≤ smoothFunSubmodule E :=
  fun _ hf ↦ mem_smoothFunSubmodule_iff.mpr (contDiff_of_mem_polyFunSubmodule hf ∞)

/-- Canonical linear embedding `Module.polyFunSubmodule E k →ₗ[ℝ] SmoothFun E`. -/
@[nolint defsWithUnderscore]
def polyFunToSmooth [FiniteDimensional ℝ E] (k : ℕ) :
    Module.polyFunSubmodule E k →ₗ[ℝ] SmoothFun E where
  toFun f := ⟨f.1, polyFunSubmodule_le_smoothFunSubmodule k f.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
end SmoothFunctions

section DirectionalJets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top

/-- Iterated directional derivative at `x` along `vs` as a linear functional on `SmoothFun E`. -/
@[nolint defsWithUnderscore]
noncomputable def dirJetLM (x : E) (vs : List E) : SmoothFun E →ₗ[ℝ] ℝ where
  toFun f := TauCeti.iteratedFDerivAlong ℝ vs f.1 x
  map_add' f g := congrFun (TauCeti.iteratedFDerivAlong_add (mem_smoothFunSubmodule_iff.mp f.2)
    (mem_smoothFunSubmodule_iff.mp g.2) vs (WithTop.coe_le_coe.mpr le_top)) x
  map_smul' c f := by simpa [smul_eq_mul] using congrFun (TauCeti.iteratedFDerivAlong_const_smul
    (mem_smoothFunSubmodule_iff.mp f.2) c vs (WithTop.coe_le_coe.mpr le_top)) x

@[simp, grind =] theorem dirJetLM_apply (x : E) (vs : List E) (f : SmoothFun E) :
    dirJetLM x vs f = TauCeti.iteratedFDerivAlong ℝ vs f.1 x := by rfl
theorem dirJetLM_nil (x : E) (f : SmoothFun E) : dirJetLM x [] f = f.1 x :=
  congrFun (TauCeti.iteratedFDerivAlong_nil f.1) x
theorem dirJetLM_cons (x v : E) (vs : List E) (f : SmoothFun E) :
    dirJetLM x (v :: vs) f = fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f.1) x v :=
  TauCeti.iteratedFDerivAlong_cons_apply v vs f.1 x
theorem dirJetLM_perm (x : E) {vs ws : List E} (h : vs.Perm ws) (f : SmoothFun E) :
    dirJetLM x vs f = dirJetLM x ws f :=
  congrFun (h.iteratedFDerivAlong_eq (mem_smoothFunSubmodule_iff.mp f.2)
    (natCast_le_infty vs.length)) x

/-- Restriction of `dirJetLM` to `Module.polyFunSubmodule E k`. -/
@[nolint defsWithUnderscore]
noncomputable def polyDirJetLM [FiniteDimensional ℝ E] (k : ℕ) (x : E) (vs : List E) :
    Module.polyFunSubmodule E k →ₗ[ℝ] ℝ := (dirJetLM x vs).comp (polyFunToSmooth k)
@[simp, grind =] theorem polyDirJetLM_apply [FiniteDimensional ℝ E] (k : ℕ) (x : E) (vs : List E)
    (f : Module.polyFunSubmodule E k) :
    polyDirJetLM k x vs f = TauCeti.iteratedFDerivAlong ℝ vs f.1 x := by rfl

/-- A continuous multilinear map vanishing on `S` vanishes on `Submodule.span ℝ S`. -/
theorem continuousMultilinearMap_eq_zero_of_span {r : ℕ} (M : E [×r]→L[ℝ] ℝ)
    (S : Set E) (hM : ∀ m : Fin r → E, (∀ i, m i ∈ S) → M m = 0)
    {m : Fin r → E} (hm : ∀ i, m i ∈ Submodule.span ℝ S) : M m = 0 := by
  classical
  have step : ∀ k : ℕ, k ≤ r → ∀ m : Fin r → E, (∀ i : Fin r, i.1 < k → m i ∈ Submodule.span ℝ S) →
      (∀ i : Fin r, k ≤ i.1 → m i ∈ S) → M m = 0 := fun k ↦ by
    induction k with
    | zero => intro _ m _ hS; exact hM m fun i ↦ hS i (Nat.zero_le _)
    | succ k ih =>
      intro hkr m hm₁ hm₂; let ik : Fin r := ⟨k, hkr⟩
      simpa only [Function.update_eq_self] using Submodule.span_induction
        (p := fun v _ ↦ M (Function.update m ik v) = 0)
        (fun v hv ↦ ih (Nat.le_of_lt hkr) _
          (fun i hi ↦ by rcases eq_or_ne i ik with rfl | hne; · dsimp [ik] at hi; omega
                         · rw [Function.update_of_ne hne]; exact hm₁ i (Nat.lt_succ_of_lt hi))
          (fun i hi ↦ by rcases eq_or_ne i ik with rfl | hne; · simpa [ik] using hv
                         · rw [Function.update_of_ne hne]
                           exact hm₂ i (by have h' : i.1 ≠ k := fun h ↦ hne (Fin.ext h); omega)))
        (M.map_update_zero m ik) (fun _ _ _ _ hu hv ↦ by rw [M.map_update_add, hu, hv, add_zero])
        (fun _ _ _ hv ↦ by rw [M.map_update_smul, hv, smul_zero]) (hm₁ ik (Nat.lt_succ_self k))
  exact step r le_rfl m (fun i _ ↦ hm i) (fun i hi ↦ absurd i.2 (not_lt.mpr hi))

/-- If all `r`-th directional derivatives along `S` vanish at `x`, so do those along `span ℝ S`. -/
theorem iteratedFDerivAlong_eq_zero_of_span {n : ℕ∞ω} {f : E → ℝ} (hf : ContDiff ℝ n f)
    {r : ℕ} (hr : (r : ℕ∞ω) ≤ n) (S : Set E) {x : E}
    (hvan : ∀ vs : List E, vs.length = r → (∀ v ∈ vs, v ∈ S) →
      TauCeti.iteratedFDerivAlong ℝ vs f x = 0)
    {vs : List E} (hvs : vs.length = r) (hv : ∀ v ∈ vs, v ∈ Submodule.span ℝ S) :
    TauCeti.iteratedFDerivAlong ℝ vs f x = 0 := by
  subst hvs; rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun i : Fin vs.length ↦ vs[i]) = vs),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le hr) _ x]
  refine continuousMultilinearMap_eq_zero_of_span (iteratedFDeriv ℝ vs.length f x) S
    (fun m' hm' ↦ ?_) (fun i ↦ hv (vs[i]) (List.getElem_mem ..))
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le hr) m' x]
  exact hvan (List.ofFn m') (by simp) fun v hv' ↦ by
    rw [List.mem_ofFn] at hv'; rcases hv' with ⟨i, rfl⟩; exact hm' i

/-- **Spanning-set jet vanishing**. -/
theorem iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span {n : ℕ∞ω} {f : E → ℝ}
    (hf : ContDiff ℝ n f) {r : ℕ} (hr : (r : ℕ∞ω) ≤ n) {S : Set E} (hspan : Submodule.span ℝ S = ⊤)
    {x : E} (hvan : ∀ vs : List E, vs.length = r → (∀ v ∈ vs, v ∈ S) →
      TauCeti.iteratedFDerivAlong ℝ vs f x = 0) : iteratedFDeriv ℝ r f x = 0 := by
  ext m; rw [zero_apply, ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le hr) m x]
  exact iteratedFDerivAlong_eq_zero_of_span hf hr S hvan (by simp)
    fun _ _ ↦ hspan ▸ Submodule.mem_top

/-- **Full `m`-jet vanishing from a spanning set**. -/
theorem forall_iteratedFDeriv_eq_zero_of_forall_dirJet_span {n : ℕ∞ω} {f : E → ℝ}
    (hf : ContDiff ℝ n f) {m : ℕ} (hm : (m : ℕ∞ω) ≤ n) {S : Set E} (hspan : Submodule.span ℝ S = ⊤)
    {x : E} (hvan : ∀ vs : List E, vs.length ≤ m → (∀ v ∈ vs, v ∈ S) →
      TauCeti.iteratedFDerivAlong ℝ vs f x = 0) :
    ∀ k ≤ m, iteratedFDeriv ℝ k f x = 0 := fun _k hk ↦
  iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf ((Nat.cast_le.mpr hk).trans hm)
    hspan fun vs hlen hv ↦ hvan vs (hlen ▸ hk) hv

/-- Affine equivalences preserve vanishing of `iteratedFDeriv`. -/
theorem iteratedFDeriv_comp_affineEquiv_eq_zero_iff {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] (A : G ≃ᵃ[ℝ] E)
    {n : ℕ∞ω} {f : E → ℝ} (hf : ContDiff ℝ n f) {r : ℕ} (hr : (r : ℕ∞ω) ≤ n) (z : G) :
    iteratedFDeriv ℝ r (fun y ↦ f (A y)) z = 0 ↔ iteratedFDeriv ℝ r f (A z) = 0 := by
  let Ac : G →ᴬ[ℝ] E := ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hcd : ContDiff ℝ n (fun y ↦ f (Ac y)) := hf.comp (contDiff_continuousAffineMap Ac n)
  have hderiv : ∀ m : Fin r → G, iteratedFDeriv ℝ r (fun y ↦ f (A y)) z m =
      iteratedFDeriv ℝ r f (A z) (fun i ↦ A.linear (m i)) := fun m ↦ by
    change iteratedFDeriv ℝ r (fun y ↦ f (Ac y)) z m = _
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hcd.of_le hr) m z,
      TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hf (List.ofFn m)
        (by simpa using hr) z,
      List.map_ofFn, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le hr)]; rfl
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · ext v; have hm := congrArg (fun M : G [×r]→L[ℝ] ℝ ↦ M (fun i ↦ A.linear.symm (v i))) h0
    rw [zero_apply, hderiv] at hm; simpa using hm
  · ext m; rw [hderiv, h0]; simp

private lemma perm_filter_append {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun a ↦ !p a))
  | [] => List.Perm.refl []
  | a :: l => by
    cases hpa : p a
    · exact (List.Perm.cons a (perm_filter_append p l)).trans
        (by simpa [hpa] using List.perm_middle.symm)
    · simpa [hpa] using List.Perm.cons a (perm_filter_append p l)

/-- Differentiating a `C^n` function vanishing on `S` along `S.direction` vanishes on `S`. -/
theorem iteratedFDerivAlong_eq_zero_of_vanish_on_affineSubspace {n : ℕ∞ω}
    (S : AffineSubspace ℝ E) {h : E → ℝ} (hh : ContDiff ℝ n h) (us : List E)
    (hus : (us.length : ℕ∞ω) ≤ n) (hzero : ∀ y ∈ S, h y = 0)
    (hu : ∀ u ∈ us, u ∈ S.direction) : ∀ y ∈ S, TauCeti.iteratedFDerivAlong ℝ us h y = 0 := by
  induction us generalizing n with
  | nil => intro y hy; simpa [TauCeti.iteratedFDerivAlong_nil] using hzero y hy
  | cons u us ih =>
    intro y hy; have hlt : (us.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self us.length) hus
    have hderiv :=
      ((by simpa using ((hh.differentiable_iteratedFDerivAlong us hlt) y).hasFDerivAt :
        HasFDerivAt (TauCeti.iteratedFDerivAlong ℝ us h)
          (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ us h) y) (y + (0 : ℝ) • u))).comp_hasDerivAt 0
        (by simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y :
          HasDerivAt (fun t : ℝ ↦ y + t • u) u 0)
    rw [show (TauCeti.iteratedFDerivAlong ℝ us h ∘ fun t ↦ y + t • u) = fun _ ↦ 0 from
      funext fun t ↦ ih hh hlt.le (fun v hv ↦ hu v (List.mem_cons_of_mem u hv)) _ (by
        change y + t • u ∈ S; rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (S.direction.smul_mem t (hu u List.mem_cons_self)) hy)] at hderiv
    rw [TauCeti.iteratedFDerivAlong_cons_apply]; exact hderiv.unique (hasDerivAt_const (0 : ℝ) 0)

/-- **Subspace splitting criterion for jet vanishing**. -/
theorem iteratedFDeriv_eq_zero_on_affineSubspace_of_normal {n : ℕ∞ω} (S : AffineSubspace ℝ E)
    {N : Set E} (hsplit : S.direction ⊔ Submodule.span ℝ N = ⊤) {f : E → ℝ}
    (hf : ContDiff ℝ n f) {m : ℕ} (hm : (m : ℕ∞ω) ≤ n)
    (hnorm : ∀ ws : List E, ws.length ≤ m → (∀ w ∈ ws, w ∈ N) →
      ∀ y ∈ S, TauCeti.iteratedFDerivAlong ℝ ws f y = 0) :
    ∀ k ≤ m, ∀ x ∈ S, iteratedFDeriv ℝ k f x = 0 := by
  classical
  have hspan : Submodule.span ℝ ((S.direction : Set E) ∪ N) = ⊤ := by
    rw [Submodule.span_union, Submodule.span_coe_eq_restrictScalars,
      Submodule.restrictScalars_self]; exact hsplit
  intro k hk x hx
  refine iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf
    ((Nat.cast_le.mpr hk).trans hm) hspan fun vs hlen hmem ↦ ?_
  let p : E → Bool := fun v ↦ decide (v ∈ S.direction); let us := vs.filter p
  let ws := vs.filter (fun v ↦ !p v); have hperm : vs.Perm (us ++ ws) := perm_filter_append p vs
  rw [hperm.iteratedFDerivAlong_eq hf ((Nat.cast_le.mpr (hlen ▸ hk)).trans hm),
    TauCeti.iteratedFDerivAlong_append]
  have hlen_sum := hperm.length_eq; rw [List.length_append] at hlen_sum
  have hws_len : ws.length ≤ m := by omega
  have hf_ws := hf.iteratedFDerivAlong ws ((by exact_mod_cast Nat.sub_add_cancel hws_len :
      ((m - ws.length : ℕ) : ℕ∞ω) + ws.length = m).le.trans hm)
  exact iteratedFDerivAlong_eq_zero_of_vanish_on_affineSubspace S hf_ws us
    (by exact_mod_cast (by omega : us.length ≤ m - ws.length))
    (hnorm ws hws_len fun w hw ↦ (hmem w (List.mem_filter.mp hw).1).resolve_left
      (by simpa [p] using (List.mem_filter.mp hw).2))
    (fun u hu ↦ by simpa [p] using (List.mem_filter.mp hu).2) x hx
end DirectionalJets

/-! ### 2. Leibniz Rules and Bubble Vanishing on Hyperplanes, Edges, and Vertices -/

section BubbleVanishing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `iteratedDeriv` of a univariate polynomial evaluation `t ↦ p.eval t`. -/
theorem iteratedDeriv_eval_polynomial (p : Polynomial ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ p.eval s) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, show (deriv fun s ↦ p.eval s) =
      fun s ↦ p.derivative.eval s from funext fun s ↦ (p.hasDerivAt s).deriv, ih p.derivative]

private lemma iteratedFDerivAlong_one_eq_iteratedDeriv (g : ℝ → ℝ) :
    ∀ (k : ℕ) {n : ℕ∞ω}, ContDiff ℝ n g → (k : ℕ∞ω) ≤ n → ∀ t : ℝ,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate k (1 : ℝ)) g t = iteratedDeriv k g t
  | 0, _, _, _, _ => by simp
  | k + 1, n, hg, hk, t => by
    have hlt : (k : ℕ∞ω) < n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    rw [List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply,
      funext (iteratedFDerivAlong_one_eq_iteratedDeriv g k hg hlt.le),
      fderiv_apply_one_eq_deriv, iteratedDeriv_succ]

/-- Along `t ↦ x₀ + t • v`, iterated directional derivatives match univariate `iteratedDeriv`. -/
theorem iteratedFDerivAlong_replicate_eq_iteratedDeriv {n : ℕ∞ω} {f : E → ℝ}
    (hf : ContDiff ℝ n f) {k : ℕ} (hk : (k : ℕ∞ω) ≤ n) (x₀ v : E) (t : ℝ) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate k v) f (x₀ + t • v) =
      iteratedDeriv k (fun s ↦ f (x₀ + s • v)) t := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hγ : ∀ s : ℝ, HasFDerivAt (fun u : ℝ ↦ x₀ + u • v) L s := fun s ↦
    ((hasFDerivAt_id s).smul_const v).const_add x₀
  have hcomp := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hγ hf (List.replicate k (1 : ℝ))
    (by simp [hk]) t
  rw [show (List.replicate k (1 : ℝ)).map L = List.replicate k v by simp [L]] at hcomp
  rw [← hcomp]
  exact iteratedFDerivAlong_one_eq_iteratedDeriv (fun s ↦ f (x₀ + s • v)) k
    (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) hk t

/-- Restricting `f ∈ Module.polyFunSubmodule E k` along `t ↦ x₀ + t • v` yields a polynomial
in `Polynomial.degreeLE ℝ k`. -/
theorem exists_polynomial_line_of_mem_polyFunSubmodule [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (x₀ v : E) :
    ∃ p ∈ Polynomial.degreeLE ℝ k, (∀ t : ℝ, f (x₀ + t • v) = p.eval t) ∧
      (∀ (j : ℕ) (t : ℝ), TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f (x₀ + t • v) =
        (Polynomial.derivative^[j] p).eval t) := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨P, hP, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  let g : Fin (Module.finrank ℝ E) → Polynomial ℝ :=
    fun i ↦ Polynomial.C (e x₀ i) + Polynomial.C (e v i) * Polynomial.X
  have hg_deg : ∀ i, (g i).degree ≤ (1 : ℕ) := fun i ↦
    (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_C_le (a := e x₀ i)).trans
      (WithBot.coe_le_coe.mpr (Nat.zero_le 1))) ((Polynomial.degree_mul_le _ _).trans (by
      simpa using add_le_add (Polynomial.degree_C_le : (Polynomial.C (e v i)).degree ≤ (0 : ℕ))
        (Polynomial.degree_X_le (R := ℝ)))))
  have hp_mem : MvPolynomial.aeval g P ∈ Polynomial.degreeLE ℝ k := by
    rw [Polynomial.mem_degreeLE, MvPolynomial.as_sum P, map_sum]
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
      ((Polynomial.degree_prod_le (s := Finset.univ) (f := fun i ↦ g i ^ m i)).trans
        ((Finset.sum_le_sum fun i _ ↦ (Polynomial.degree_pow_le _ _).trans (by
          simpa using nsmul_le_nsmul_right (hg_deg i) (m i))).trans <| by
          norm_cast
          have hsum_m : ∑ i, m i = m.sum fun _ c ↦ c :=
            (Finsupp.sum_fintype m (fun _ c ↦ c) (fun _ ↦ rfl)).symm
          rw [hsum_m]
          exact (MvPolynomial.le_totalDegree hm).trans
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP)))).trans_eq (zero_add _))
  have hev : ∀ q : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ, ∀ t : ℝ,
      (MvPolynomial.aeval g q).eval t = MvPolynomial.eval (fun i ↦ (g i).eval t) q := fun q t ↦ by
    induction q using MvPolynomial.induction_on with
    | C a => simp | add p₁ p₂ h₁ h₂ => simp [h₁, h₂] | mul_X p₁ i h₁ => simp [h₁]
  have hpeval : ∀ t : ℝ, f (x₀ + t • v) = (MvPolynomial.aeval g P).eval t := fun t ↦ by
    rw [hfP (x₀ + t • v), hev P t]
    exact congrArg (fun z ↦ MvPolynomial.eval z P)
      (funext fun i ↦ by simp [g, map_add, map_smul]; ring)
  refine ⟨MvPolynomial.aeval g P, hp_mem, hpeval, fun j t ↦ ?_⟩
  rw [iteratedFDerivAlong_replicate_eq_iteratedDeriv (contDiff_of_mem_polyFunSubmodule hf ∞)
    (natCast_le_infty j) x₀ v t, show (fun s ↦ f (x₀ + s • v)) =
      fun s ↦ (MvPolynomial.aeval g P).eval s from funext hpeval, iteratedDeriv_eval_polynomial]

private lemma iteratedFDeriv_pow_eq_zero_of_eq_zero (ℓ : E →ᴬ[ℝ] ℝ) {x : E} (hx : ℓ x = 0) :
    ∀ r j : ℕ, j < r → iteratedFDeriv ℝ j (fun y ↦ (ℓ y) ^ r) x = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, j, hj => by
    rw [show (fun y ↦ (ℓ y) ^ (r + 1)) = fun y ↦ ℓ y * (ℓ y) ^ r from funext fun _ ↦ pow_succ' _ _]
    refine TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add
      (contDiff_continuousAffineMap ℓ j).contDiffAt
      ((contDiff_continuousAffineMap ℓ j).pow r).contDiffAt (m := 1) (n := r) (fun i hi ↦ ?_)
      (fun i hi ↦ iteratedFDeriv_pow_eq_zero_of_eq_zero ℓ hx r i hi) (by omega) le_rfl
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; ext m; simp [iteratedFDeriv_zero_apply, hx]

/-- **Hyperplane bubble vanishing**. -/
theorem iteratedFDeriv_pow_mul_eq_zero_of_eq_zero (ℓ : E →ᴬ[ℝ] ℝ) {q : E → ℝ} {x : E}
    (hx : ℓ x = 0) {r j : ℕ} (hj : j < r) (hq : ContDiffAt ℝ (j : ℕ∞ω) q x) :
    iteratedFDeriv ℝ j (fun y ↦ (ℓ y) ^ r * q y) x = 0 :=
  TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add
    ((contDiff_continuousAffineMap ℓ j).pow r).contDiffAt
    hq (m := r) (n := 0) (fun i hi ↦ iteratedFDeriv_pow_eq_zero_of_eq_zero ℓ hx r i hi)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by omega) le_rfl

/-- **Multi-hyperplane bubble vanishing** at intersections of hyperplanes. -/
theorem iteratedFDeriv_prod_pow_mul_eq_zero_of_eq_zero {ι : Type*} (I : Finset ι)
    (ℓ : ι → E →ᴬ[ℝ] ℝ) (r : ι → ℕ) {q : E → ℝ} {x : E} (hx : ∀ i ∈ I, ℓ i x = 0)
    {j : ℕ} (hj : j < ∑ i ∈ I, r i) (hq : ContDiffAt ℝ (j : ℕ∞ω) q x) :
    iteratedFDeriv ℝ j (fun y ↦ (∏ i ∈ I, (ℓ i y) ^ r i) * q y) x = 0 := by
  classical
  have hprod : ∀ s : Finset ι, (∀ i ∈ s, ℓ i x = 0) → ∀ k < ∑ i ∈ s, r i,
      iteratedFDeriv ℝ k (fun y ↦ ∏ i ∈ s, (ℓ i y) ^ r i) x = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _ k hk; simp at hk
    | @insert a s ha ih =>
      intro hxs k hk; rw [Finset.sum_insert ha] at hk
      rw [show (fun y ↦ ∏ i ∈ insert a s, (ℓ i y) ^ r i) =
        fun y ↦ (ℓ a y) ^ r a * ∏ i ∈ s, (ℓ i y) ^ r i from funext fun _ ↦ Finset.prod_insert ha]
      exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add
        ((contDiff_continuousAffineMap (ℓ a) k).pow (r a)).contDiffAt
        (contDiffAt_prod fun i _ ↦ ((contDiff_continuousAffineMap (ℓ i) k).pow (r i)).contDiffAt)
        (fun i hi ↦ iteratedFDeriv_pow_eq_zero_of_eq_zero (ℓ a)
          (hxs a (Finset.mem_insert_self a s)) (r a) i hi)
        (fun i hi ↦ ih (fun b hb ↦ hxs b (Finset.mem_insert_of_mem hb)) i hi) hk le_rfl
  exact TauCeti.iteratedFDeriv_mul_eq_zero_of_lt_add
    (contDiffAt_prod fun i _ ↦ ((contDiff_continuousAffineMap (ℓ i) j).pow (r i)).contDiffAt) hq
    (m := ∑ i ∈ I, r i) (n := 0) (fun i hi ↦ hprod I hx i hi)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (by omega) le_rfl

/-- Differentiating along `ker ℓ.contLinear` commutes with `(ℓ y) ^ r`. -/
theorem iteratedFDerivAlong_pow_mul_of_ker (ℓ : E →ᴬ[ℝ] ℝ) (r : ℕ) {n : ℕ∞ω} {q : E → ℝ}
    (hq : ContDiff ℝ n q) (us : List E) (hus : (us.length : ℕ∞ω) ≤ n)
    (hu : ∀ u ∈ us, ℓ.contLinear u = 0) (y : E) :
    TauCeti.iteratedFDerivAlong ℝ us (fun z ↦ (ℓ z) ^ r * q z) y =
      (ℓ y) ^ r * TauCeti.iteratedFDerivAlong ℝ us q y := by
  induction us generalizing n y with
  | nil => simp
  | cons u us ih =>
    have hlt : (us.length : ℕ∞ω) < n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self us.length) hus
    rw [TauCeti.iteratedFDerivAlong_cons_apply,
      funext (ih hq hlt.le fun v hv ↦ hu v (List.mem_cons_of_mem u hv))]
    have hmul := ((by simpa [mul_smul] using (ℓ.hasFDerivAt.pow r) :
      HasFDerivAt (fun z ↦ (ℓ z) ^ r) (((r : ℝ) * (ℓ y) ^ (r - 1)) • ℓ.contLinear) y).mul
      (hq.differentiable_iteratedFDerivAlong us hlt y).hasFDerivAt).fderiv
    change fderiv ℝ (fun x ↦ ℓ x ^ r * TauCeti.iteratedFDerivAlong ℝ us q x) y = _ at hmul
    rw [hmul]; simp [hu u List.mem_cons_self, TauCeti.iteratedFDerivAlong_cons_apply]

private lemma iteratedDeriv_t_pow_mul_zero (r : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (r : ℕ∞ω) g) :
    iteratedDeriv r (fun t : ℝ ↦ t ^ r * g t) 0 = (r.factorial : ℝ) * g 0 := by
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ ↦ t ^ r) (g := g)
    (contDiff_id.pow r).contDiffAt hg.contDiffAt, Finset.sum_eq_single r]
  · rw [show (fun t : ℝ ↦ t ^ r) = fun t ↦ (Polynomial.X ^ r : Polynomial ℝ).eval t from by simp,
      iteratedDeriv_eval_polynomial, Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
    simp [Nat.descFactorial_self]
  · intro l hl hne
    rw [show (fun t : ℝ ↦ t ^ r) = fun t ↦ (Polynomial.X ^ r : Polynomial ℝ).eval t from by simp,
      iteratedDeriv_eval_polynomial, Polynomial.iterate_derivative_X_pow_eq_natCast_mul]
    simp [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hl)) hne))]
  · intro h; simp at h

/-- **Exact normal-and-tangential derivative formula** for `y ↦ (ℓ y) ^ r * q y` at `ℓ x = 0`. -/
theorem iteratedFDerivAlong_pow_mul_eq (ℓ : E →ᴬ[ℝ] ℝ) (r : ℕ) {n : ℕ∞ω} {q : E → ℝ}
    (hq : ContDiff ℝ n q) {c : ℝ} {x v : E} (hx : ℓ x = 0)
    (hv : ℓ.contLinear v = c) (us : List E)
    (hqr : ((r + us.length : ℕ) : ℕ∞ω) ≤ n) (hu : ∀ u ∈ us, ℓ.contLinear u = 0) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate r v ++ us) (fun y ↦ (ℓ y) ^ r * q y) x =
      (r.factorial : ℝ) * c ^ r * TauCeti.iteratedFDerivAlong ℝ us q x := by
  rw [TauCeti.iteratedFDerivAlong_append, funext (iteratedFDerivAlong_pow_mul_of_ker ℓ r hq us
    ((Nat.cast_le.mpr (Nat.le_add_left us.length r)).trans hqr) hu)]
  set q₀ : E → ℝ := TauCeti.iteratedFDerivAlong ℝ us q
  have hq₀ : ContDiff ℝ (r : ℕ∞ω) q₀ := hq.iteratedFDerivAlong us
    ((by norm_cast : (r : ℕ∞ω) + us.length = (r + us.length : ℕ)).le.trans hqr)
  have hline := iteratedFDerivAlong_replicate_eq_iteratedDeriv
    (((contDiff_continuousAffineMap ℓ r).pow r).mul hq₀) le_rfl x v 0
  simp only [zero_smul, add_zero] at hline; rw [hline]
  rw [show (fun s : ℝ ↦ (ℓ (x + s • v)) ^ r * q₀ (x + s • v)) =
    fun s : ℝ ↦ s ^ r * (c ^ r * q₀ (x + s • v)) from funext fun s ↦ by
      rw [show ℓ (x + s • v) = c * s by rw [add_comm, ← vadd_eq_add, ℓ.map_vadd, vadd_eq_add, hx,
        add_zero, map_smul, hv, smul_eq_mul, mul_comm], mul_pow]; ring]
  simpa [zero_smul, add_zero, mul_assoc] using iteratedDeriv_t_pow_mul_zero r
    (contDiff_const.mul (hq₀.comp (contDiff_const.add (contDiff_id.smul contDiff_const))))

section MvPolynomialBubble
variable {σ R : Type*}

/-- **Monomial bubble peeling in `MvPolynomial.hasseDeriv`**. -/
theorem eval_hasseDeriv_monomial_mul [CommSemiring R] {m : σ →₀ ℕ} {a : σ → R}
    (ha : ∀ i, m i ≠ 0 → a i = 0) (d : σ →₀ ℕ) (Q : MvPolynomial σ R) :
    MvPolynomial.eval a (MvPolynomial.hasseDeriv (d + m) (MvPolynomial.monomial m 1 * Q)) =
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d Q) := by
  classical
  rw [MvPolynomial.hasseDeriv_mul, map_sum, Finset.sum_eq_single (m, d)]
  · simp [MvPolynomial.hasseDeriv_monomial, Finsupp.prod]
  · rintro ⟨x, y⟩ hxy hne; rw [Finset.mem_antidiagonal] at hxy
    rw [map_mul, MvPolynomial.hasseDeriv_monomial, mul_one]; by_cases hxm : x ≤ m
    · obtain ⟨i, hi⟩ : ∃ i, (m - x) i ≠ 0 := by
        by_contra! h; have hxm' : x = m := le_antisymm hxm fun i ↦ by
          have := h i; simp only [Finsupp.tsub_apply] at this; omega
        exact hne (Prod.ext hxm' (add_left_cancel (by
          simpa [hxm', add_comm d m] using hxy : m + y = m + d)))
      have hmi : m i ≠ 0 := by simp only [Finsupp.tsub_apply] at hi; omega
      have hzero : (m - x).prod (fun n e ↦ a n ^ e) = 0 := by
        rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
          (by rw [ha i hmi, zero_pow hi])]
      simp [MvPolynomial.eval_monomial, hzero]
    · simp [Finsupp.prod_choose_eq_zero hxm]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_comm m d)) h

/-- Vanishing of `hasseDeriv` supported in `I` cancels unit factors `U` with `eval a U ≠ 0`. -/
theorem eval_hasseDeriv_eq_zero_of_unit_mul [CommRing R] [IsDomain R] {I : Set σ}
    {U Q : MvPolynomial σ R} {a : σ → R} (hU : MvPolynomial.eval a U ≠ 0) {s : ℕ}
    (hUQ : ∀ d : σ →₀ ℕ, (↑d.support : Set σ) ⊆ I → d.degree ≤ s →
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d (U * Q)) = 0) :
    ∀ d : σ →₀ ℕ, (↑d.support : Set σ) ⊆ I → d.degree ≤ s →
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d Q) = 0 := by
  classical
  have key : ∀ deg : ℕ, deg ≤ s → ∀ d : σ →₀ ℕ, (↑d.support : Set σ) ⊆ I → d.degree = deg →
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d Q) = 0 := fun deg ↦ by
    induction deg using Nat.strong_induction_on with
    | ind deg ih =>
      intro hdeg d hdI hddeg; have h0 := hUQ d hdI (hddeg ▸ hdeg)
      rw [MvPolynomial.hasseDeriv_mul, map_sum, Finset.sum_eq_single (0, d)] at h0
      · simp only [MvPolynomial.hasseDeriv_zero, map_mul, mul_eq_zero] at h0
        exact h0.resolve_left hU
      · rintro ⟨x, y⟩ hxy hne; rw [Finset.mem_antidiagonal] at hxy
        have hx0 : x ≠ 0 := fun hx ↦ hne (Prod.ext hx (by simpa [hx] using hxy))
        have hsum_deg : x.degree + y.degree = deg := by
          rw [← hddeg, ← hxy]; dsimp only [Finsupp.degree]
          exact (@Finsupp.sum_add_index' _ _ _ _ _ x y (fun _ n ↦ n)
            (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm ▸ rfl
        have hy_deg : y.degree < deg := by
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
          have hxpos : 0 < x.degree := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨i, hi, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
          omega
        simp [ih y.degree hy_deg (hy_deg.le.trans hdeg) y (fun i hi ↦ by
          apply hdI; rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi ⊢
          have hle := Finsupp.le_def.mp (by rw [← hxy]; exact le_add_self : y ≤ d) i; omega) rfl]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h
  exact fun d hdI hds ↦ key d.degree hds d hdI rfl

/-- **Sub-simplex algebraic bubble peeling** for `P = monomial m 1 * (U * Q)`. -/
theorem eval_hasseDeriv_eq_zero_of_prod_X_pow_mul [CommRing R] [IsDomain R] {I : Set σ}
    {m : σ →₀ ℕ} {U Q P : MvPolynomial σ R} {a : σ → R}
    (hP : P = MvPolynomial.monomial m 1 * (U * Q)) (ha : ∀ i, m i ≠ 0 → a i = 0)
    (hU : MvPolynomial.eval a U ≠ 0) {s : ℕ} (hvan : ∀ d : σ →₀ ℕ, (↑d.support : Set σ) ⊆ I →
      d.degree ≤ s → MvPolynomial.eval a (MvPolynomial.hasseDeriv (d + m) P) = 0) :
    ∀ d : σ →₀ ℕ, (↑d.support : Set σ) ⊆ I → d.degree ≤ s →
      MvPolynomial.eval a (MvPolynomial.hasseDeriv d Q) = 0 :=
  eval_hasseDeriv_eq_zero_of_unit_mul hU fun d hdI hds ↦ by
    rw [← eval_hasseDeriv_monomial_mul ha d (U * Q), ← hP]; exact hvan d hdI hds
end MvPolynomialBubble
end BubbleVanishing

/-! ### 3. Univariate Hermite–Lagrange Determination and Hyperplane Division -/

section HermiteAndDivision

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α] (s : Finset α)
    (m : Multiset α) : ∑ x ∈ s, m.count x ≤ m.card := by
  let sub : Multiset α := ∑ x ∈ s, Multiset.replicate (m.count x) x
  have hle : sub ≤ m := Multiset.le_iff_count.mpr fun a ↦ by
    simp only [sub, Multiset.count_sum', Multiset.count_replicate]
    by_cases ha : a ∈ s
    · rw [Finset.sum_eq_single a] <;> simp_all
    · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)]]
      exact Nat.zero_le _
  calc ∑ x ∈ s, m.count x = sub.card := by simp [sub]
    _ ≤ m.card := Multiset.card_le_card hle

/-- **General 1D Hermite–Lagrange vanishing**. -/
theorem polynomial_eq_zero_of_finset_deriv_eq_zero {K : Type*} [Field K] [CharZero K]
    (s : Finset K) (mult : K → ℕ) (p : Polynomial K) (hdeg : p.natDegree < ∑ x ∈ s, mult x)
    (hvan : ∀ x ∈ s, ∀ k < mult x, (Polynomial.derivative^[k] p).eval x = 0) : p = 0 := by
  classical
  by_contra hp
  have hmult : ∀ x ∈ s, mult x ≤ p.roots.count x := fun x hx ↦ by
    rw [Polynomial.count_roots]; by_cases hmx : mult x = 0; · rw [hmx]; exact Nat.zero_le _
    have := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative (n := mult x - 1) hp
      fun k hk ↦ hvan x hx k (by omega)
    omega
  have := (Finset.sum_le_sum hmult).trans
    ((sum_multiset_count_le_card s p.roots).trans (Polynomial.card_roots' p))
  omega

/-- Iterated formal derivative on `Polynomial ℝ` as a linear map. -/
@[nolint defsWithUnderscore]
noncomputable def derivIterLM (k : ℕ) : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ where
  toFun p := Polynomial.derivative^[k] p
  map_add' p q := by induction k generalizing p q <;>
    simp [Function.iterate_succ_apply', Polynomial.derivative_add, *]
  map_smul' c p := by induction k generalizing p <;> simp [Function.iterate_succ_apply', *]

/-- **1D Hermite–Lagrange unisolvency** on `Polynomial.degreeLE ℝ d`. -/
theorem isUnisolvent_degreeLE_hermiteLagrange (s : Finset ℝ) (mult : ℝ → ℕ) (d : ℕ)
    (hcard : ∑ x ∈ s, mult x = d + 1) :
    (Polynomial.degreeLE ℝ d).IsUnisolvent
      (fun idx : Σ x : s, Fin (mult x.1) ↦
        (Polynomial.leval idx.1.1).comp (derivIterLM idx.2.1)) := by
  have huniv := Polynomial.isUnisolvent_degreeLE_principalNode
    (Affine.Simplex.intervalSimplex 0 1 zero_ne_one) d
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ d) := huniv.finite
  have hfin : Module.finrank ℝ (Polynomial.degreeLE ℝ d) =
      Fintype.card (Σ x : s, Fin (mult x.1)) := by
    rw [huniv.finrank_eq, MvPolynomial.card_principalLattice, Fintype.card_sigma,
      Finset.univ_eq_attach]
    simp [Finset.sum_attach s mult, hcard, Nat.add_comm 1 d, Nat.choose_succ_self_right]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hfin]; intro p hp hzero
  exact polynomial_eq_zero_of_finset_deriv_eq_zero s mult p (hcard ▸ Nat.lt_succ_of_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))) fun x hx k hk ↦ by
    simpa [derivIterLM] using hzero ⟨⟨x, hx⟩, ⟨k, hk⟩⟩

/-- **Line-restriction Hermite–Lagrange vanishing** for `f ∈ Module.polyFunSubmodule E k`. -/
theorem polyFunSubmodule_line_eq_zero_of_hermiteLagrange {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) (x₀ v : E) (s : Finset ℝ) (mult : ℝ → ℕ)
    (hcard : k < ∑ t ∈ s, mult t) (hvan : ∀ t ∈ s, ∀ j < mult t,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f (x₀ + t • v) = 0) :
    ∀ t : ℝ, f (x₀ + t • v) = 0 := by
  obtain ⟨p, hp, hpeval, hpder⟩ := exists_polynomial_line_of_mem_polyFunSubmodule hf x₀ v
  have hp0 := polynomial_eq_zero_of_finset_deriv_eq_zero s mult p
    ((Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)).trans_lt hcard)
    fun t ht j hj ↦ by rw [← hpder j t]; exact hvan t ht j hj
  intro t; rw [hpeval t, hp0, Polynomial.eval_zero]

/-- Two-endpoint plus interior Hermite–Lagrange vanishing along an affine line. -/
theorem polyFunSubmodule_line_eq_zero_of_endpoints_and_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) (x₀ v : E) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (r₀ r₁ : ℕ) (pts : Finset ℝ) (hpts₀ : t₀ ∉ pts) (hpts₁ : t₁ ∉ pts)
    (hcard : k < (r₀ + 1) + (r₁ + 1) + pts.card)
    (h₀ : ∀ j ≤ r₀, TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f (x₀ + t₀ • v) = 0)
    (h₁ : ∀ j ≤ r₁, TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f (x₀ + t₁ • v) = 0)
    (hpts : ∀ t ∈ pts, f (x₀ + t • v) = 0) : ∀ t : ℝ, f (x₀ + t • v) = 0 := by
  classical
  let mult : ℝ → ℕ := fun t ↦ if t = t₀ then r₀ + 1 else if t = t₁ then r₁ + 1 else 1
  have h1 : ∀ t ∈ pts, mult t = 1 := fun t ht' ↦ by
    have ht0 : t ≠ t₀ := fun h ↦ hpts₀ (h ▸ ht')
    have ht1 : t ≠ t₁ := fun h ↦ hpts₁ (h ▸ ht')
    simp [mult, ht0, ht1]
  have hsum : ∑ t ∈ insert t₀ (insert t₁ pts), mult t = (r₀ + 1) + (r₁ + 1) + pts.card := by
    rw [Finset.sum_insert (by simp [ht, hpts₀]), Finset.sum_insert hpts₁,
      Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    simp only [mult, ↓reduceIte, ht.symm]; ring
  refine polyFunSubmodule_line_eq_zero_of_hermiteLagrange hf x₀ v _ mult (hsum.symm ▸ hcard)
    fun t htm j hj ↦ ?_
  rcases Finset.mem_insert.mp htm with rfl | htm'
  · exact h₀ j (Nat.lt_succ_iff.mp (by simpa [mult] using hj))
  · rcases Finset.mem_insert.mp htm' with rfl | htm''
    · exact h₁ j (Nat.lt_succ_iff.mp (by simpa [mult, ht.symm] using hj))
    · obtain rfl : j = 0 := by rw [h1 t htm''] at hj; exact Nat.lt_one_iff.mp hj
      simpa using hpts t htm''

section CoordinateDivision
variable {σ : Type*}

private lemma coeff_X_mul {R : Type*} [CommSemiring R] (i : σ) (q : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (MvPolynomial.X i * q).coeff (m + Finsupp.single i 1) = q.coeff m := by
  classical
  rw [mul_comm, MvPolynomial.X, MvPolynomial.coeff_mul_monomial']; simp

private lemma restrictTotalDegree_of_X_mul {R : Type*} [CommRing R]
    {i : σ} {k : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ MvPolynomial.restrictTotalDegree σ R k) (heq : p = MvPolynomial.X i * q) :
    q ∈ MvPolynomial.restrictTotalDegree σ R (k - 1) ∧ (k = 0 → p = 0) := by
  classical
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  have hle_m : ∀ m ∈ q.support, m.sum (fun _ c ↦ c) + 1 ≤ p.totalDegree := fun m hm ↦ by
    have h := MvPolynomial.le_totalDegree (show m + Finsupp.single i 1 ∈ p.support by
      rw [heq, MvPolynomial.mem_support_iff, coeff_X_mul]
      exact MvPolynomial.mem_support_iff.mp hm)
    rwa [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl] at h
  refine ⟨(Finset.sup_le fun m hm ↦ by have := hle_m m hm; omega).trans
    (Nat.sub_le_sub_right hp 1), fun hk ↦ ?_⟩
  subst hk; by_contra hpne
  have hqne : q ≠ 0 := fun h ↦ hpne (by rw [heq, h, mul_zero])
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hqne
  have := hle_m m hm; omega

/-- **Coordinate hyperplane division in `MvPolynomial σ ℝ`**. -/
theorem mvPolynomial_X_dvd_of_eval_eq_zero (P : MvPolynomial σ ℝ) (i : σ) :
    (∀ x : σ → ℝ, x i = 0 → MvPolynomial.eval x P = 0) ↔ MvPolynomial.X i ∣ P := by
  classical
  constructor
  · intro hvan; obtain ⟨Q, hQ, hPQ⟩ := P.exists_eq_sum_mul_X_pow i
    have hQ0 : Q 0 = 0 := MvPolynomial.funext fun x ↦ by
      have hev := hvan (Function.update x i 0) (Function.update_self i 0 x)
      rw [hPQ, map_sum, Finset.sum_eq_single 0] at hev
      · have hconst : MvPolynomial.eval (Function.update x i 0) (Q 0) =
            MvPolynomial.eval x (Q 0) := by
          simp only [MvPolynomial.eval_eq]
          refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.prod_congr rfl fun v hv ↦ ?_)
          rw [Function.update_of_ne (fun h ↦
            (hQ 0).1 ((MvPolynomial.mem_vars_iff_mem_support i).mpr
              ⟨m, hm, by rw [← h]; exact hv⟩))]
        simpa [hconst] using hev
      · intro j _ hj0; obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0; simp
      · intro h; simp at h
    rw [hPQ]; refine Finset.dvd_sum fun j _ ↦ ?_
    rcases j with _ | j; · simp [hQ0]
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero j)) _
  · rintro ⟨Q, rfl⟩ x hx; simp [hx]

/-- **Iterated coordinate hyperplane division**. -/
theorem mvPolynomial_X_pow_dvd_of_pderiv_eq_zero :
    ∀ (r : ℕ) (P : MvPolynomial σ ℝ) (i : σ),
      (∀ j < r, ∀ x : σ → ℝ, x i = 0 → MvPolynomial.eval x ((MvPolynomial.pderiv i)^[j] P) = 0) →
      MvPolynomial.X i ^ r ∣ P
  | 0, P, _, _ => by simp
  | r + 1, P, i, hvan => by
    classical
    obtain ⟨Q, hPQ⟩ := (mvPolynomial_X_dvd_of_eval_eq_zero P i).mp (hvan 0 (Nat.succ_pos r))
    have hstep : ∀ s : ℕ, (MvPolynomial.pderiv i)^[s] (MvPolynomial.X i * Q) =
        MvPolynomial.X i * (MvPolynomial.pderiv i)^[s] Q +
          MvPolynomial.C (s : ℝ) * ((MvPolynomial.pderiv i)^[s - 1] Q) := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [Function.iterate_succ_apply', ihs, map_add, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, one_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
          zero_mul, zero_add]
        cases s with
        | zero => simp; ring
        | succ s' =>
          simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, map_add, map_one]
          rw [← Function.iterate_succ_apply' (MvPolynomial.pderiv i) (s' + 1) Q,
            ← Function.iterate_succ_apply' (MvPolynomial.pderiv i) s' Q]; ring
    obtain ⟨R, rfl⟩ := mvPolynomial_X_pow_dvd_of_pderiv_eq_zero r Q i fun j hj x hx ↦ by
      have h0 := hvan (j + 1) (Nat.succ_lt_succ hj) x hx; rw [hPQ, hstep (j + 1)] at h0
      simp only [map_add, map_mul, MvPolynomial.eval_X, hx, zero_mul, zero_add,
        MvPolynomial.eval_C, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, mul_eq_zero] at h0
      exact h0.resolve_left (by positivity)
    exact ⟨R, by rw [hPQ, pow_succ', mul_assoc]⟩

/-- Degree bound for iterated coordinate hyperplane division in `restrictTotalDegree`. -/
theorem exists_restrictTotalDegree_X_pow_mul {k r : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree σ ℝ k) (i : σ)
    (hdvd : MvPolynomial.X i ^ r ∣ P) :
    (∃ Q ∈ MvPolynomial.restrictTotalDegree σ ℝ (k - r), P = MvPolynomial.X i ^ r * Q) ∧
      (k < r → P = 0) := by
  classical
  induction r generalizing k P with
  | zero => simp only [pow_zero, one_mul, Nat.sub_zero, Nat.not_lt_zero, IsEmpty.forall_iff,
      and_true]; exact ⟨P, hP, rfl⟩
  | succ r ih =>
    obtain ⟨Q₁, hPQ₁⟩ := dvd_trans ⟨MvPolynomial.X i ^ r, by rw [pow_succ']⟩ hdvd
    obtain ⟨hQ₁mem, hk0⟩ := restrictTotalDegree_of_X_mul hP hPQ₁
    obtain ⟨R, hR⟩ := hdvd
    obtain ⟨⟨Q, hQmem, hQeq⟩, hlt⟩ := ih hQ₁mem ⟨R, mul_left_cancel₀ (MvPolynomial.X_ne_zero i)
      (by rw [← hPQ₁, hR, pow_succ']; ring)⟩
    refine ⟨⟨Q, by rwa [show k - (r + 1) = k - 1 - r by omega],
      by rw [hPQ₁, hQeq, pow_succ', mul_assoc]⟩, fun hkr ↦ ?_⟩
    by_cases hk : k = 0; · exact hk0 hk
    · rw [hPQ₁, hlt (by omega), mul_zero]
end CoordinateDivision

section AffineDivision
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasFDerivAt_eval_mvPolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (a : σ → ℝ) :
    HasFDerivAt (fun x : σ → ℝ ↦ MvPolynomial.eval x P)
      (∑ i : σ, MvPolynomial.eval a (MvPolynomial.pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i) a := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const c a
  | add p q hp hq =>
    simpa only [map_add, MvPolynomial.eval_add, Finset.sum_add_distrib, add_smul]
      using hp.fun_add hq
  | mul_X p j hp =>
    let proj_j := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j
    rw [show (fun x : σ → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X j)) =
      fun x ↦ MvPolynomial.eval x p * proj_j x from funext fun x ↦ by simp [proj_j]]
    refine (hp.fun_mul proj_j.hasFDerivAt).congr_fderiv ?_; ext v
    simp only [proj_j, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, add_apply,
      smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_add, map_mul,
      MvPolynomial.eval_X, mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib]
    rw [show ∑ x : σ, MvPolynomial.eval a (MvPolynomial.pderiv x p) * a j * v x =
        a j * ∑ x : σ, MvPolynomial.eval a (MvPolynomial.pderiv x p) * v x from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ x : σ, MvPolynomial.eval a (if j = x then p else 0) * v x =
        MvPolynomial.eval a p * v j from by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hne; simp [hne.symm]
      · simp]
    ring

/-- Differentiating `f ∈ Module.polyFunSubmodule E k` along `vs` lowers degree by `vs.length`. -/
theorem iteratedFDerivAlong_mem_polyFunSubmodule [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (vs : List E) :
    TauCeti.iteratedFDerivAlong ℝ vs f ∈ Module.polyFunSubmodule E (k - vs.length) ∧
      (k < vs.length → TauCeti.iteratedFDerivAlong ℝ vs f = 0) := by
  induction vs generalizing k f with
  | nil => simp [hf]
  | cons v vs ih =>
    have hsub : (fun x ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x v) ∈
        Module.polyFunSubmodule E ((k - vs.length) - 1) ∧
        (k - vs.length = 0 → (fun x ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x v) = 0) := by
      let g := TauCeti.iteratedFDerivAlong ℝ vs f; let e := (Module.finBasis ℝ E).equivFun
      obtain ⟨P, hP, hgP⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp (ih hf).1
      let Q := ∑ i : Fin (Module.finrank ℝ E),
        MvPolynomial.C (e v i) * MvPolynomial.pderiv i P
      have hQ : Q ∈ MvPolynomial.restrictTotalDegree _ ℝ ((k - vs.length) - 1) := by
        rw [MvPolynomial.mem_restrictTotalDegree] at hP ⊢
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_pderiv_le i P).trans (Nat.sub_le_sub_right hP 1))
      have hgfderiv : ∀ x : E, fderiv ℝ g x v = MvPolynomial.eval (e x) Q := fun x ↦ by
        have hd := ((hasFDerivAt_eval_mvPolynomial P (e x)).comp x
          e.toLinearMap.toContinuousLinearMap.hasFDerivAt).fderiv
        rw [← (funext hgP : g = (fun y ↦ MvPolynomial.eval y P) ∘ e)] at hd
        rw [hd]; simp [Q, mul_comm]
      refine ⟨(Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mpr ⟨Q, hQ, hgfderiv⟩,
        fun h0 ↦ ?_⟩
      have hP0 : P.totalDegree = 0 := by
        have h := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP; omega
      ext x; rw [hgfderiv x, show Q = 0 from by
        dsimp [Q]; rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP0]; simp]; simp
    rw [TauCeti.iteratedFDerivAlong_cons]
    refine ⟨by simpa [List.length_cons, Nat.sub_sub, add_comm] using hsub.1, fun hlt ↦ ?_⟩
    by_cases hle : k < vs.length; · rw [(ih hf).2 hle]; ext x; simp
    · exact hsub.2 (by simp only [List.length_cons] at hlt; omega)

/-- Adapted affine equivalence `e : E ≃ᵃ[ℝ] (Fin (d' + 1) → ℝ)` with `e x 0 = ℓ x`. -/
theorem exists_adapted_affineEquiv_of_transverse [FiniteDimensional ℝ E]
    (ℓ : E →ᵃ[ℝ] ℝ) {v : E} (hv : ℓ.linear v ≠ 0) :
    ∃ (d' : ℕ) (_ : Module.finrank ℝ E = d' + 1) (e : E ≃ᵃ[ℝ] (Fin (d' + 1) → ℝ)),
      (∀ x : E, e x 0 = ℓ x) ∧ (e.linear v = Pi.single 0 (ℓ.linear v)) := by
  let K : Submodule ℝ E := LinearMap.ker ℓ.linear; let d' := Module.finrank ℝ K
  let bK : Module.Basis (Fin d') ℝ K := Module.finBasis ℝ K; let v₀ : E := (ℓ.linear v)⁻¹ • v
  have hv₀ : ℓ.linear v₀ = 1 := by simp [v₀, hv]
  let projSub : E →ₗ[ℝ] K :=
    { toFun := fun x ↦ ⟨x - ℓ.linear x • v₀, by simp [K, hv₀]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul, smul_sub]) }
  let fL : E →ₗ[ℝ] (Fin (d' + 1) → ℝ) :=
    LinearMap.pi (Fin.cases ℓ.linear fun j ↦ (bK.coord j).comp projSub)
  let gL : (Fin (d' + 1) → ℝ) →ₗ[ℝ] E := (LinearMap.smulRight (LinearMap.proj 0) v₀) +
    ∑ j : Fin d', LinearMap.smulRight (LinearMap.proj j.succ) (bK j : E)
  have hgf : gL.comp fL = LinearMap.id := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, fL, gL,
      LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.pi_apply, Fin.cases_zero,
      Fin.cases_succ, LinearMap.id_apply]
    have hsum := congrArg Subtype.val (bK.sum_repr (projSub x))
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    rw [show ∑ j : Fin d', (bK.coord j) (projSub x) • (bK j : E) = x - ℓ.linear x • v₀ from
      hsum, add_sub_cancel]
  have hfg : fL.comp gL = LinearMap.id := LinearMap.ext fun y ↦ funext fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [fL, gL, hv₀, show ∀ j : Fin d', ℓ.linear (bK j : E) = 0 from fun j ↦ (bK j).2]
    | succ j =>
      have hsub : projSub (gL y) = ∑ t : Fin d', y t.succ • bK t := Subtype.ext (by
        simp [projSub, gL, hv₀, show ∀ t : Fin d', ℓ.linear (bK t : E) = 0 from fun t ↦ (bK t).2])
      simp [fL, hsub, bK.coord_apply, Finsupp.single_apply]
  let L : E ≃ₗ[ℝ] (Fin (d' + 1) → ℝ) := LinearEquiv.ofLinearMap fL gL hfg hgf
  let e : E ≃ᵃ[ℝ] (Fin (d' + 1) → ℝ) :=
    (AffineEquiv.vaddConst ℝ ((ℓ 0) • v₀)).trans L.toAffineEquiv
  refine ⟨d', by rw [L.finrank_eq]; simp, e, fun x ↦ ?_, funext fun i ↦ ?_⟩
  · change fL (x + (ℓ 0) • v₀) 0 = ℓ x
    simp only [fL, LinearMap.pi_apply, Fin.cases_zero, map_add, map_smul, hv₀, smul_eq_mul,
      mul_one]
    simpa [vadd_eq_add, add_comm] using (ℓ.map_vadd (0 : E) x).symm
  · change fL v i = (Pi.single 0 (ℓ.linear v) : Fin (d' + 1) → ℝ) i
    cases i using Fin.cases with
    | zero => simp [fL]
    | succ j => simp [fL, show projSub v = 0 from
        Subtype.ext (by simp [projSub, v₀, smul_smul, mul_inv_cancel₀ hv])]

/-- **Uniqueness of affine-factor division** for continuous functions. -/
theorem eq_of_affine_mul_eq {ℓ : E →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x : E, ℓ x * f x = ℓ x * g x) :
    f = g := by
  obtain ⟨v, hv⟩ : ∃ v : E, ℓ.linear v ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  have hdense : Dense {x : E | ℓ x ≠ 0} := Metric.dense_iff.mpr fun x r hr ↦ by
    by_cases hx : ℓ x = 0
    · let t : ℝ := r / (2 * (‖v‖ + 1)); have ht : 0 < t := div_pos hr (by positivity)
      refine ⟨x + t • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        have : t * (‖v‖ + 1) = r / 2 := by dsimp [t]; field_simp
        linarith [mul_lt_mul_of_pos_left (lt_add_one ‖v‖) ht]
      · rw [mem_ofPred_eq, show ℓ (x + t • v) = t * ℓ.linear v from by
          rw [add_comm, ← vadd_eq_add, ℓ.map_vadd, vadd_eq_add, hx, add_zero, map_smul,
            smul_eq_mul]]
        exact mul_ne_zero ht.ne' hv
    · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  exact Continuous.ext_on hdense hf hg fun x hx ↦ mul_left_cancel₀ hx (hfg x)

/-- **Affine hyperplane division in `Module.polyFunSubmodule E k` (multiplicity `r`)**. -/
theorem exists_polyFunSubmodule_pow_mul_of_vanish [FiniteDimensional ℝ E] {k r : ℕ}
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (ℓ : E →ᵃ[ℝ] ℝ) {v : E}
    (hv : ℓ.linear v ≠ 0) (hvan : ∀ j < r, ∀ x : E, ℓ x = 0 →
      TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) f x = 0) :
    (∃ g ∈ Module.polyFunSubmodule E (k - r), ∀ x : E, f x = (ℓ x) ^ r * g x) ∧
      (k < r → f = 0) := by
  obtain ⟨d', _, e, he0, hev⟩ := exists_adapted_affineEquiv_of_transverse ℓ hv
  obtain ⟨P, hPmem, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hf
  let ec : E →ᴬ[ℝ] (Fin (d' + 1) → ℝ) := ⟨e.toAffineMap, e.continuous_of_finiteDimensional⟩
  have hdir : ∀ s : ℕ, ∀ z : Fin (d' + 1) → ℝ,
      TauCeti.iteratedFDerivAlong ℝ (List.replicate s (Pi.single 0 (ℓ.linear v)))
        (fun w ↦ MvPolynomial.eval w P) z =
        (ℓ.linear v) ^ s * MvPolynomial.eval z ((MvPolynomial.pderiv 0)^[s] P) := fun s ↦ by
    induction s with
    | zero => intro z; simp
    | succ s ihs =>
      intro z; rw [List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply, funext ihs,
        ((hasFDerivAt_eval_mvPolynomial ((MvPolynomial.pderiv 0)^[s] P) z).const_mul
          ((ℓ.linear v) ^ s)).fderiv]
      simp [Pi.single_apply, Function.iterate_succ_apply', pow_succ']; ring
  have hP_van : ∀ j < r, ∀ y : Fin (d' + 1) → ℝ, y 0 = 0 →
      MvPolynomial.eval y ((MvPolynomial.pderiv 0)^[j] P) = 0 := fun j hj y hy ↦ by
    have hfj := hvan j hj (e.symm y) (by rw [← he0 (e.symm y), e.apply_symm_apply]; exact hy)
    have hcomp := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ ec.hasFDerivAt)
      (contDiff_eval_mvPolynomial P ∞) (List.replicate j v) (by simp) (e.symm y)
    rw [show f = (fun z ↦ MvPolynomial.eval z P) ∘ ec from funext hfP] at hfj
    change TauCeti.iteratedFDerivAlong ℝ (List.replicate j v) (fun z ↦ MvPolynomial.eval (ec z) P)
      (e.symm y) = 0 at hfj
    rw [hcomp, List.map_replicate, show ec.contLinear v = Pi.single 0 (ℓ.linear v) from hev,
      show ec (e.symm y) = y from e.apply_symm_apply y, hdir j y, mul_eq_zero] at hfj
    exact hfj.resolve_left (pow_ne_zero j hv)
  obtain ⟨⟨Q, hQmem, hPQ⟩, hlt⟩ := exists_restrictTotalDegree_X_pow_mul hPmem 0
    (mvPolynomial_X_pow_dvd_of_pderiv_eq_zero r P 0 hP_van)
  refine ⟨⟨fun x ↦ MvPolynomial.eval (e x) Q,
    (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr ⟨Q, hQmem, fun _ ↦ rfl⟩,
    fun x ↦ by rw [hfP x, hPQ, map_mul, map_pow, MvPolynomial.eval_X, he0 x]⟩,
    fun hkr ↦ funext fun x ↦ by rw [hfP x, hlt hkr, map_zero, Pi.zero_apply]⟩

/-- **Single hyperplane division in `Module.polyFunSubmodule E k`**. -/
theorem exists_polyFunSubmodule_mul_of_vanish_on_hyperplane [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (ℓ : E →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0)
    (hvan : ∀ x : E, ℓ x = 0 → f x = 0) :
    (∃ g ∈ Module.polyFunSubmodule E (k - 1), ∀ x : E, f x = ℓ x * g x) ∧ (k = 0 → f = 0) := by
  obtain ⟨v, hv⟩ : ∃ v : E, ℓ.linear v ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  obtain ⟨⟨g, hg, hfg⟩, h0⟩ := exists_polyFunSubmodule_pow_mul_of_vanish (r := 1) hf ℓ hv
    fun j hj x hx ↦ by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simpa using hvan x hx
  exact ⟨⟨g, hg, fun x ↦ by simpa using hfg x⟩, fun hk ↦ h0 (by omega)⟩

/-- **Open-subset extension on a hyperplane**. -/
theorem polyFunSubmodule_eq_zero_on_hyperplane_of_openSubset [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k) (ℓ : E →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0)
    {S : Set E} (hS_sub : S ⊆ {x | ℓ x = 0})
    (hS_open : ∃ (x₀ : E), x₀ ∈ S ∧ ∃ δ > 0, Metric.ball x₀ δ ∩ {x | ℓ x = 0} ⊆ S)
    (hvan : ∀ x ∈ S, f x = 0) : ∀ x : E, ℓ x = 0 → f x = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : E, ℓ.linear v ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  obtain ⟨d', _, e, he0, _⟩ := exists_adapted_affineEquiv_of_transverse ℓ hv
  obtain ⟨P, hP, hfP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hf
  obtain ⟨x₀, hx₀S, δ, hδ, hball⟩ := hS_open
  let y₀ : Fin d' → ℝ := fun j ↦ e x₀ j.succ
  let L : (Fin d' → ℝ) → E := fun z ↦ e.symm (Fin.cons 0 z)
  have hL_y₀ : L y₀ = x₀ := e.injective <| by
    simp only [L, e.apply_symm_apply]; ext i
    cases i using Fin.cases with | zero => rw [he0 x₀]; exact (hS_sub hx₀S).symm | succ j => rfl
  have hL_cont : Continuous L := e.symm.continuous_of_finiteDimensional.comp <|
    continuous_pi fun i ↦
      by cases i using Fin.cases <;> [exact continuous_const; exact continuous_apply _]
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp ((hL_cont.isOpen_preimage _
    (Metric.isOpen_ball (x := x₀) (ε := δ))).mem_nhds (show y₀ ∈ L ⁻¹' Metric.ball x₀ δ by
      rw [Set.mem_preimage, Metric.mem_ball, hL_y₀, dist_self]; exact hδ))
  let g : Fin (d' + 1) → MvPolynomial (Fin d') ℝ := Fin.cons 0 MvPolynomial.X
  have hpoly_rest : (fun z : Fin d' → ℝ ↦ f (L z)) ∈ Module.polyFunSubmodule (Fin d' → ℝ) k := by
    refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv
      (AffineEquiv.refl ℝ (Fin d' → ℝ))).mpr ⟨MvPolynomial.aeval g P,
      MvPolynomial.aeval_mem_restrictTotalDegree (fun i ↦ by
        cases i using Fin.cases with
        | zero => simp [g]
        | succ j =>
          rcases subsingleton_or_nontrivial ℝ with _ | _
          · simp [g, Subsingleton.elim (MvPolynomial.X j : MvPolynomial (Fin d') ℝ) 0]
          · exact (MvPolynomial.totalDegree_X j).le) hP, fun z ↦ ?_⟩
    rw [hfP (L z), AffineEquiv.refl_apply, show L z = e.symm (Fin.cons 0 z) from rfl,
      e.apply_symm_apply]
    have hev : ∀ q : MvPolynomial (Fin (d' + 1)) ℝ, MvPolynomial.eval (Fin.cons 0 z) q =
        MvPolynomial.eval z (MvPolynomial.aeval g q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C c => simp | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => cases i using Fin.cases <;> simp [g, hp]
    exact hev P
  have hzero := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    ⟨y₀, mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds y₀ hε)⟩ hpoly_rest
    fun z hz ↦ hvan (L z) (hball ⟨hεsub hz, by change ℓ (L z) = 0; rw [← he0 (L z)]; simp [L]⟩)
  intro x hx
  rw [show x = L (fun j ↦ e x j.succ) from e.injective (by
    simp only [L, e.apply_symm_apply]; ext i
    cases i using Fin.cases with | zero => simp [he0 x, hx] | succ j => rfl)]
  exact congrFun hzero _
end AffineDivision
end HermiteAndDivision

end Papers.arxiv_2202_05837
