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

public import Papers.arxiv_2202_05837.PolyDetTransport
public import Papers.arxiv_2202_05837.SimplicialGluing
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Papers.arxiv_2202_05837.JetCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Directional Multi-Indices, Vertex Vanishing, and Bubble Jet Peeling

Jet-vanishing predicates and `MvPolynomial.hasseDeriv` bubble-peeling lemmas for vertices and
edges on `stdSimplex` in `main.tex`.

## Main declarations

* `Papers.arxiv_2202_05837.axisDirList`, `VanishesAtVertices`: directional multi-index lists
  and vertex jet vanishing up to order `c`.
* `Papers.arxiv_2202_05837.vanishesAtVertices_of_bubble_mul`: vertex jet peeling under
  simplicial bubble multiplication `(∏ i, (baryCoord i)^r) * g`.
* `Papers.arxiv_2202_05837.vanishesFullJet_of_bubble_mul_edge`: full-jet peeling along an edge
  under simplicial bubble multiplication `(∏ i, (baryCoord i)^r) * g`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff Topology

/-! ### 1. Directional Multi-Indices and Vertex Jet Vanishing -/

/-- Flattened list of basis directions `(v j)` repeated `α j` times. -/
@[nolint defsWithUnderscore]
def axisDirList {E : Type*} {d : ℕ} (v : Fin d → E) (α : Fin d → ℕ) : List E :=
  (List.finRange d).flatMap fun j ↦ List.replicate (α j) (v j)

theorem axisDirList_def {E : Type*} {d : ℕ} (v : Fin d → E) (α : Fin d → ℕ) :
    axisDirList v α = (List.finRange d).flatMap fun j ↦ List.replicate (α j) (v j) := by rfl

theorem length_axisDirList {E : Type*} {d : ℕ} (v : Fin d → E) (α : Fin d → ℕ) :
    (axisDirList v α).length = ∑ j : Fin d, α j := by
  simp [axisDirList_def, List.length_flatMap, Fin.sum_univ_def]

theorem mem_axisDirList_subset {E : Type*} {d : ℕ} (v : Fin d → E) (α : Fin d → ℕ)
    {u : E} (hu : u ∈ axisDirList v α) : u ∈ Set.range v := by
  simp only [axisDirList_def, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_replicate] at hu
  rcases hu with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩

/-- `f` vanishes to all orders `< c` at every vertex of `T`. -/
@[nolint defsWithUnderscore]
def VanishesAtVertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) (c : ℕ) (f : E → ℝ) : Prop :=
  ∀ i : Fin (d + 1), ∀ vs : List E, vs.length < c →
    TauCeti.iteratedFDerivAlong ℝ vs f (T.points i) = 0

theorem vanishesAtVertices_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {T : Affine.Simplex ℝ E d} {c : ℕ} {f : E → ℝ} :
    VanishesAtVertices T c f ↔
      ∀ i : Fin (d + 1), ∀ vs : List E, vs.length < c →
        TauCeti.iteratedFDerivAlong ℝ vs f (T.points i) = 0 := by rfl

theorem vanishesAtVertices_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) (f : E → ℝ) : VanishesAtVertices T 0 f :=
  fun _ _ h ↦ absurd h (Nat.not_lt_zero _)

theorem vanishesAtVertices_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (T : Affine.Simplex ℝ E d) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) {f : E → ℝ}
    (hf : VanishesAtVertices T c₂ f) : VanishesAtVertices T c₁ f :=
  fun i vs hlen ↦ hf i vs (lt_of_lt_of_le hlen hc)

private lemma perm_cons_axisDirList {E : Type*} {d : ℕ} (v : Fin d → E) (β : Fin d → ℕ)
    (j : Fin d) :
    (v j :: axisDirList v β).Perm (axisDirList v (Function.update β j (β j + 1))) := by
  have hperm_flat : ∀ (L : List (Fin d)), L.Nodup → j ∈ L →
      ((v j) :: L.flatMap fun t ↦ List.replicate (β t) (v t)).Perm
        (L.flatMap fun t ↦ List.replicate (Function.update β j (β j + 1) t) (v t)) := by
    intro L hnd hjL
    induction L with
    | nil => simp at hjL
    | cons a L ihL =>
      simp only [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hjL with rfl | hjL'
      · have hmap : L.map (fun t ↦ List.replicate (β t) (v t)) =
            L.map (fun t ↦ List.replicate (Function.update β j (β j + 1) t) (v t)) :=
          List.map_congr_left fun t ht ↦ by
            have hne : t ≠ j := fun h ↦ hnd.1 (h ▸ ht)
            simp [Function.update_of_ne hne]
        have hrest : (L.flatMap fun t ↦ List.replicate (β t) (v t)) =
            L.flatMap fun t ↦ List.replicate (Function.update β j (β j + 1) t) (v t) := by
          change (L.map fun t ↦ List.replicate (β t) (v t)).flatten =
            (L.map fun t ↦ List.replicate (Function.update β j (β j + 1) t) (v t)).flatten
          rw [hmap]
        simp only [List.flatMap_cons, Function.update_self, List.replicate_succ, hrest]
        exact List.Perm.refl _
      · have ha : a ≠ j := fun h ↦ hnd.1 (h ▸ hjL')
        simp only [List.flatMap_cons, Function.update_of_ne ha]
        exact List.perm_middle.symm.trans ((List.perm_append_left_iff _).mpr (ihL hnd.2 hjL'))
  exact hperm_flat (List.finRange d) (List.nodup_finRange d) (List.mem_finRange j)

/-- Every list of vectors drawn from `Set.range v` is a permutation of `axisDirList v β` for some
multi-index `β`. -/
theorem exists_perm_axisDirList {E : Type*} {d : ℕ} (v : Fin d → E) (l : List E)
    (hl : ∀ w ∈ l, w ∈ Set.range v) : ∃ β : Fin d → ℕ, l.Perm (axisDirList v β) := by
  induction l with
  | nil => exact ⟨0, by simp [axisDirList_def]⟩
  | cons u ls ih =>
    obtain ⟨j, rfl⟩ := hl u List.mem_cons_self
    obtain ⟨β, hβ⟩ := ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)
    exact ⟨Function.update β j (β j + 1),
      (List.Perm.cons (v j) hβ).trans (perm_cons_axisDirList v β j)⟩

theorem axisDirList_fin_one {E : Type*} (v : Fin 1 → E) (j : ℕ)
    (β : Fin 1 → ℕ) (hβ : ∑ t : Fin 1, β t = j) :
    axisDirList v β = List.replicate j (v 0) := by
  have hβ0 : β 0 = j := by simpa using hβ
  have hfr : List.finRange 1 = [0] := rfl
  rw [axisDirList_def, hfr, List.flatMap_cons, List.flatMap_nil, List.append_nil, hβ0]

theorem vanishesAtVertices_iff_axisDirList {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (T : Affine.Simplex ℝ E d) (basis : Module.Basis (Fin d) ℝ E) (c : ℕ)
    {f : E → ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    VanishesAtVertices T c f ↔
      ∀ i : Fin (d + 1), ∀ α : Fin d → ℕ, ∑ j : Fin d, α j < c →
        TauCeti.iteratedFDerivAlong ℝ (axisDirList basis α) f (T.points i) = 0 := by
  refine ⟨fun h i α hsum ↦ h i (axisDirList basis α) ((length_axisDirList basis α).trans_lt hsum),
    fun h i vs hlen ↦ ?_⟩
  have hzero : ∀ ws : List E, ws.length = vs.length → (∀ w ∈ ws, w ∈ Set.range basis) →
      TauCeti.iteratedFDerivAlong ℝ ws f (T.points i) = 0 := fun ws hwslen hws ↦ by
    obtain ⟨β, hβ⟩ := exists_perm_axisDirList basis ws hws
    have hsum_β : ∑ j : Fin d, β j < c := by
      rw [← length_axisDirList basis β, ← hβ.length_eq, hwslen]; exact hlen
    rw [hβ.iteratedFDerivAlong_eq hf (WithTop.coe_le_coe.mpr le_top)]
    exact h i β hsum_β
  have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hf
    (r := vs.length) (WithTop.coe_le_coe.mpr le_top) basis.span_eq hzero
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun t : Fin vs.length ↦ vs[t]) = vs),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)) _ (T.points i), hfull]
  simp

theorem vanishesAtVertices_comp_affineEquiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {d : ℕ} (T : Affine.Simplex ℝ E d) (A : G ≃ᵃ[ℝ] E) (c : ℕ) {f : E → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    VanishesAtVertices (T.map A.symm.toAffineMap A.symm.injective) c (fun y ↦ f (A y)) ↔
      VanishesAtVertices T c f := by
  let Ac : G →ᴬ[ℝ] E := ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hcomp : ∀ i : Fin (d + 1), ∀ vs : List G,
      TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f (A y)) (A.symm (T.points i)) =
        TauCeti.iteratedFDerivAlong ℝ (vs.map A.linear) f (T.points i) := fun i vs ↦ by
    change TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ f (Ac y)) (A.symm (T.points i)) = _
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hf vs
      (WithTop.coe_le_coe.mpr le_top)]
    have hAc : Ac (A.symm (T.points i)) = T.points i := A.apply_symm_apply (T.points i)
    rw [hAc]; rfl
  constructor
  · intro h i ws hlen
    have heq : ws = (ws.map A.linear.symm).map A.linear := by
      simp [List.map_map, Function.comp_def]
    rw [heq, ← hcomp i (ws.map A.linear.symm)]
    exact h i (ws.map A.linear.symm) (by simpa using hlen)
  · intro h i vs hlen
    have hm : (T.map A.symm.toAffineMap A.symm.injective).points i = A.symm (T.points i) := rfl
    rw [hm, hcomp i vs]
    exact h i (vs.map A.linear) (by simpa using hlen)

/-! ### 2. `MvPolynomial.hasseDeriv` Alignment and Bubble Peeling -/

private lemma hasFDerivAt_eval_mvPolynomial_local {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (z : σ → ℝ) :
    HasFDerivAt (fun y : σ → ℝ ↦ MvPolynomial.eval y P)
      (∑ i : σ, MvPolynomial.eval z (MvPolynomial.pderiv i P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a z
  | add p q hp hq =>
    simpa only [map_add, MvPolynomial.eval_add, Finset.sum_add_distrib, add_smul]
      using hp.fun_add hq
  | mul_X p j hp =>
    let proj_j := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j
    rw [show (fun y : σ → ℝ ↦ MvPolynomial.eval y (p * MvPolynomial.X j)) =
      fun y ↦ MvPolynomial.eval y p * proj_j y from funext fun y ↦ by simp [proj_j]]
    refine (hp.fun_mul proj_j.hasFDerivAt).congr_fderiv ?_; ext v
    simp only [proj_j, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, add_apply,
      smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_add, map_mul,
      MvPolynomial.eval_X, mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib]
    rw [show ∑ x : σ, MvPolynomial.eval z (MvPolynomial.pderiv x p) * z j * v x =
        z j * ∑ x : σ, MvPolynomial.eval z (MvPolynomial.pderiv x p) * v x from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ x : σ, MvPolynomial.eval z (if j = x then p else 0) * v x =
        MvPolynomial.eval z p * v j from by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hne; simp [hne.symm]
      · simp]
    ring

private lemma iteratedFDerivAlong_replicate_pderiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (j : σ) (m : ℕ) (P : MvPolynomial σ ℝ) (z : σ → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate m (Pi.single j (1 : ℝ)))
      (fun y ↦ MvPolynomial.eval y P) z =
      MvPolynomial.eval z ((MvPolynomial.pderiv j)^[m] P) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, TauCeti.iteratedFDerivAlong_cons_apply, funext ih,
      (hasFDerivAt_eval_mvPolynomial_local ((MvPolynomial.pderiv j)^[m] P) z).fderiv]
    simp [Function.iterate_succ_apply', Pi.single_apply]

theorem iteratedFDerivAlong_axisDirList_mvPolynomial {d : ℕ} (α : Fin d → ℕ)
    (P : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) :
    TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) α)
      (fun y ↦ MvPolynomial.eval y P) z =
      ((∏ j : Fin d, (α j).factorial : ℕ) : ℝ) *
        MvPolynomial.eval z (MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm α) P) := by
  have hpi : ∀ j : Fin d, Pi.basisFun ℝ (Fin d) j = Pi.single j (1 : ℝ) := fun j ↦ by
    ext t; simp [Pi.basisFun_apply, Pi.single_apply]
  have hd : ∀ (L : List (Fin d)), L.Nodup → ∀ (Q : MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ),
      TauCeti.iteratedFDerivAlong ℝ
        (L.flatMap fun j ↦ List.replicate (α j) (Pi.single j (1 : ℝ)))
        (fun y ↦ MvPolynomial.eval y Q) z =
      ((∏ j ∈ L.toFinset, (α j).factorial : ℕ) : ℝ) *
        MvPolynomial.eval z (MvPolynomial.hasseDeriv
          (Finsupp.equivFunOnFinite.symm fun j ↦ if j ∈ L then α j else 0) Q) := by
    intro L hnd Q z
    induction L generalizing Q z with
    | nil =>
      have h0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin d ↦ 0) : Fin d →₀ ℕ) = 0 := by
        ext; simp
      simp [h0, MvPolynomial.hasseDeriv_zero]
    | cons j L ih =>
      simp only [List.nodup_cons] at hnd
      let μL : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t ↦ if t ∈ L then α t else 0
      let cL : ℝ := ((∏ t ∈ L.toFinset, (α t).factorial : ℕ) : ℝ)
      have ih_fun : TauCeti.iteratedFDerivAlong ℝ
          (L.flatMap fun t ↦ List.replicate (α t) (Pi.single t (1 : ℝ)))
          (fun y ↦ MvPolynomial.eval y Q) =
          cL • fun y ↦ MvPolynomial.eval y (MvPolynomial.hasseDeriv μL Q) :=
        funext fun y ↦ ih hnd.2 Q y
      rw [List.flatMap_cons, TauCeti.iteratedFDerivAlong_append, ih_fun,
        TauCeti.iteratedFDerivAlong_const_smul
          (contDiff_eval_mvPolynomial (MvPolynomial.hasseDeriv μL Q) ∞) cL _
          (WithTop.coe_le_coe.mpr le_top), Pi.smul_apply, smul_eq_mul,
        iteratedFDerivAlong_replicate_pderiv j (α j) (MvPolynomial.hasseDeriv μL Q) z]
      have hfac : (α j).factorial •
            MvPolynomial.hasseDeriv (Finsupp.single j (α j)) (MvPolynomial.hasseDeriv μL Q) =
          (MvPolynomial.pderiv j)^[α j] (MvPolynomial.hasseDeriv μL Q) :=
        MvPolynomial.factorial_smul_hasseDeriv_single j (α j) (MvPolynomial.hasseDeriv μL Q)
      rw [← hfac, map_nsmul, nsmul_eq_mul]
      have hcomp := LinearMap.congr_fun
        (MvPolynomial.hasseDeriv_comp (R := ℝ) (Finsupp.single j (α j)) μL) Q
      simp only [LinearMap.comp_apply, nsmul_eq_mul] at hcomp
      have hdisj : ∀ t : Fin d, ((Finsupp.single j (α j)) t + μL t).choose
          ((Finsupp.single j (α j)) t) = 1 := fun t ↦ by
        by_cases ht : t = j
        · subst ht; have h0 : μL t = 0 := by simp [μL, hnd.1]
          simp [h0]
        · have h0 : (Finsupp.single j (α j)) t = 0 := by simp [ht]
          simp [h0]
      have hprod1 : ((Finsupp.single j (α j)).prod fun t k ↦ (k + μL t).choose k) = 1 :=
        Finset.prod_eq_one fun t _ ↦ hdisj t
      rw [hprod1, Nat.cast_one, one_mul] at hcomp
      have hadd : Finsupp.single j (α j) + μL =
          Finsupp.equivFunOnFinite.symm fun t ↦ if t ∈ j :: L then α t else 0 := by
        ext t; by_cases ht : t = j
        · subst ht; simp [μL, hnd.1]
        · simp [μL, ht]
      rw [hcomp, hadd]
      simp only [cL, List.toFinset_cons, Finset.prod_insert (List.mem_toFinset.not.mpr hnd.1),
        Nat.cast_mul]; ring
  have hL := hd (List.finRange d) (List.nodup_finRange d) P z
  have hfin : (List.finRange d).toFinset = Finset.univ := by ext j; simp
  have hfun : (fun j : Fin d ↦ if j ∈ List.finRange d then α j else 0) = α := by
    ext j; simp
  rw [hfin, hfun] at hL
  simpa [axisDirList, hpi] using hL

private lemma mem_polyFunSubmodule_fin_iff {d k : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ Module.polyFunSubmodule (Fin d → ℝ) k ↔
      ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        ∀ x : Fin d → ℝ, f x = MvPolynomial.eval x P :=
  Module.mem_polyFunSubmodule_iff_of_affineEquiv (AffineEquiv.refl ℝ (Fin d → ℝ))

private lemma mvPolynomial_monomial_sum_X_pow {d : ℕ} (s : Finset (Fin d)) (r : ℕ) :
    (MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j r) (1 : ℝ)) =
      ∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma finsupp_degree_eq_sum {d : ℕ} (δ : Fin d →₀ ℕ) :
    δ.degree = ∑ j : Fin d, δ j :=
  Finsupp.sum_fintype δ (fun _ c ↦ c) (fun _ ↦ rfl)

private lemma finsupp_degree_symm {d : ℕ} (α : Fin d → ℕ) :
    (Finsupp.equivFunOnFinite.symm α).degree = ∑ j : Fin d, α j := by
  rw [finsupp_degree_eq_sum]; rfl

/-- **Vertex jet peeling** on `stdSimplex d`: if `f = (∏ i, (baryCoord i) ^ r) * g` vanishes at
all vertices to order `< c`, then `g` vanishes at all vertices to order `< c - d * r`. -/
theorem vanishesAtVertices_of_bubble_mul {d r c k : ℕ}
    {f g : (Fin d → ℝ) → ℝ} (hg : g ∈ Module.polyFunSubmodule (Fin d → ℝ) k)
    (hfg : ∀ x, f x = (∏ i : Fin (d + 1),
      (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i x) ^ r) * g x)
    (hvan : VanishesAtVertices (stdSimplex d) c f) :
    VanishesAtVertices (stdSimplex d) (c - d * r) g := by
  classical
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hg ∞
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f := by
    rw [show f = fun x ↦ (∏ i : Fin (d + 1),
        (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i x) ^ r) * g x from funext hfg]
    refine (contDiff_prod fun i _ ↦ (contDiff_continuousAffineMap
      ⟨baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i,
        (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i).continuous_of_finiteDimensional⟩
      ∞).pow r).mul hg_cd
  rw [vanishesAtVertices_iff_axisDirList _ (Pi.basisFun ℝ (Fin d)) _ hg_cd]
  intro i₀ α hα
  by_cases hcr : c ≤ d * r
  · have : c - d * r = 0 := Nat.sub_eq_zero_of_le hcr; omega
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap (Fin.last d) i₀
  let A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := simplexPermEquiv d σ
  let Ac : (Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hA0 : A 0 = stdSimplexPts d i₀ := by simp [A, simplexPermEquiv_zero, σ]
  have hf_comp_eq : ∀ y : Fin d → ℝ, f (A y) =
      (∏ j : Fin d, y j ^ r) * ((1 - ∑ j : Fin d, y j) ^ r * g (A y)) := fun y ↦ by
    rw [hfg (A y), prod_baryCoord_simplexPermEquiv, Fin.prod_univ_castSucc]
    simp_rw [baryCoord_stdSimplex_castSucc, baryCoord_stdSimplex_last]; ring
  have hgA_mem : (fun y ↦ g (A y)) ∈ Module.polyFunSubmodule (Fin d → ℝ) k :=
    (Module.mem_polyFunSubmodule_iff_of_affineEquiv A).mpr (by
      obtain ⟨Q, hQ, hgQ⟩ := mem_polyFunSubmodule_fin_iff.mp hg
      exact ⟨Q, hQ, fun y ↦ hgQ (A y)⟩)
  obtain ⟨Q, _, hQeq⟩ := mem_polyFunSubmodule_fin_iff.mp hgA_mem
  let m : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ r)
  let U : MvPolynomial (Fin d) ℝ := (1 - ∑ j : Fin d, MvPolynomial.X j) ^ r
  let P : MvPolynomial (Fin d) ℝ := MvPolynomial.monomial m 1 * (U * Q)
  have hm_eq : m = ∑ j : Fin d, Finsupp.single j r := by
    ext j; simp [m, Finset.sum_apply, Finsupp.single_apply]
  have hPeq : ∀ y : Fin d → ℝ, f (A y) = MvPolynomial.eval y P := fun y ↦ by
    rw [hf_comp_eq y, hQeq y]
    simp only [P, hm_eq, mvPolynomial_monomial_sum_X_pow, U, map_mul, map_prod, map_pow,
      MvPolynomial.eval_X, map_sub, map_one, map_sum]
  have hU0 : MvPolynomial.eval (0 : Fin d → ℝ) U ≠ 0 := by simp [U]
  have hP_van : ∀ δ : Fin d →₀ ℕ, (↑δ.support : Set (Fin d)) ⊆ Set.univ →
      δ.degree ≤ c - d * r - 1 →
      MvPolynomial.eval (0 : Fin d → ℝ) (MvPolynomial.hasseDeriv (δ + m) P) = 0 := by
    intro δ _ hδ
    let β : Fin d → ℕ := fun j ↦ δ j + r
    have hβ_eq : Finsupp.equivFunOnFinite.symm β = δ + m := by ext j; simp [β, m]
    have hlen : (axisDirList (Pi.basisFun ℝ (Fin d)) β).length < c := by
      rw [length_axisDirList]
      have hsumβ : ∑ j : Fin d, β j = δ.degree + d * r := by
        simp only [β, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          ← finsupp_degree_eq_sum]
      omega
    have hcomp_deriv := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
      (fun _ ↦ Ac.hasFDerivAt) hf_cd (axisDirList (Pi.basisFun ℝ (Fin d)) β)
      (WithTop.coe_le_coe.mpr le_top) (0 : Fin d → ℝ)
    have hvan0 : TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
        (fun y ↦ f (A y)) 0 = 0 := by
      change TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
        (fun z ↦ f (Ac z)) 0 = 0
      rw [hcomp_deriv, show Ac 0 = (stdSimplex d).points i₀ by
        rw [stdSimplex_points]; exact hA0]
      exact hvan i₀ _ (by simpa using hlen)
    rw [show (fun y ↦ f (A y)) = fun y ↦ MvPolynomial.eval y P from funext hPeq,
      iteratedFDerivAlong_axisDirList_mvPolynomial, hβ_eq, mul_eq_zero] at hvan0
    exact hvan0.resolve_left (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.factorial_ne_zero _))
  let bA : Module.Basis (Fin d) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).map A.linear
  have hvan_all_sub : ∀ (β : Fin d → ℕ), ∑ j : Fin d, β j ≤ c - d * r - 1 →
      TauCeti.iteratedFDerivAlong ℝ (axisDirList bA β) g ((stdSimplex d).points i₀) = 0 := by
    intro β hβ
    have hQβ := eval_hasseDeriv_eq_zero_of_prod_X_pow_mul (R := ℝ) (I := Set.univ)
      (a := (0 : Fin d → ℝ)) rfl (fun j _ ↦ rfl) hU0 hP_van
      (Finsupp.equivFunOnFinite.symm β) (Set.subset_univ _) (by
        rw [finsupp_degree_symm]; exact hβ)
    have hcomp_β := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
      (fun _ ↦ Ac.hasFDerivAt) hg_cd (axisDirList (Pi.basisFun ℝ (Fin d)) β)
      (WithTop.coe_le_coe.mpr le_top) (0 : Fin d → ℝ)
    have h0' : TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
        (fun y ↦ g (A y)) 0 = 0 := by
      rw [show (fun y ↦ g (A y)) = fun y ↦ MvPolynomial.eval y Q from funext hQeq,
        iteratedFDerivAlong_axisDirList_mvPolynomial, hQβ, mul_zero]
    change TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
      (fun z ↦ g (Ac z)) 0 = 0 at h0'
    rw [hcomp_β, show Ac 0 = (stdSimplex d).points i₀ by
      rw [stdSimplex_points]; exact hA0] at h0'
    have hlist_eq : (axisDirList (Pi.basisFun ℝ (Fin d)) β).map Ac.contLinear =
        axisDirList bA β := by
      simp [bA, axisDirList, List.map_flatMap, List.map_replicate]; rfl
    rw [hlist_eq] at h0'; exact h0'
  have hvan_bA : ∀ ws : List (Fin d → ℝ),
      ws.length = (axisDirList (Pi.basisFun ℝ (Fin d)) α).length →
      (∀ w ∈ ws, w ∈ Set.range bA) →
      TauCeti.iteratedFDerivAlong ℝ ws g ((stdSimplex d).points i₀) = 0 := fun ws hwslen hws ↦ by
    obtain ⟨β, hβ⟩ := exists_perm_axisDirList bA ws hws
    have hsum_β : ∑ j : Fin d, β j ≤ c - d * r - 1 := by
      rw [← length_axisDirList bA β, ← hβ.length_eq, hwslen, length_axisDirList]; omega
    rw [hβ.iteratedFDerivAlong_eq hg_cd (WithTop.coe_le_coe.mpr le_top)]
    exact hvan_all_sub β hsum_β
  have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hg_cd
    (r := (axisDirList (Pi.basisFun ℝ (Fin d)) α).length) (WithTop.coe_le_coe.mpr le_top)
    bA.span_eq hvan_bA
  rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
      List.ofFn (fun t : Fin (axisDirList (Pi.basisFun ℝ (Fin d)) α).length ↦
        (axisDirList (Pi.basisFun ℝ (Fin d)) α)[t]) = axisDirList (Pi.basisFun ℝ (Fin d)) α),
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ ((stdSimplex d).points i₀), hfull]
  simp

/-- **Full-jet peeling along an edge** on `stdSimplex d` (`2 ≤ d`): if
`f = (∏ i, (baryCoord i) ^ r) * g` has ALL directional derivatives of order `< w` vanishing at
an interior point `x` of edge `{u, v}`, then `g` has ALL directional derivatives of order
`< w - (d - 1) * r` vanishing at `x`. -/
theorem vanishesFullJet_of_bubble_mul_edge {d r w k : ℕ} (hd2 : 2 ≤ d)
    {f g : (Fin d → ℝ) → ℝ} (hg : g ∈ Module.polyFunSubmodule (Fin d → ℝ) k)
    (hfg : ∀ x, f x = (∏ i : Fin (d + 1),
      (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i x) ^ r) * g x)
    {u v : Fin (d + 1)} (huv : u ≠ v) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hvan : ∀ ws : List (Fin d → ℝ), ws.length < w →
      TauCeti.iteratedFDerivAlong ℝ ws f
        ((1 - t) • stdSimplexPts d u + t • stdSimplexPts d v) = 0) :
    ∀ ws : List (Fin d → ℝ), ws.length < w - (d - 1) * r →
      TauCeti.iteratedFDerivAlong ℝ ws g
        ((1 - t) • stdSimplexPts d u + t • stdSimplexPts d v) = 0 := by
  classical
  have : NeZero d := ⟨by omega⟩
  by_cases hwr : w ≤ (d - 1) * r
  · intro ws hlen; omega
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hg ∞
  have hf_cd : ContDiff ℝ (∞ : ℕ∞ω) f := by
    rw [show f = fun x ↦ (∏ i : Fin (d + 1),
        (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i x) ^ r) * g x from funext hfg]
    refine (contDiff_prod fun i _ ↦ (contDiff_continuousAffineMap
      ⟨baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i,
        (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i).continuous_of_finiteDimensional⟩
      ∞).pow r).mul hg_cd
  let s_uv : Finset (Fin (d + 1)) := {u, v}
  have hs_uv : s_uv.card = 2 := Finset.card_pair huv
  have hcomp_c : (s_uvᶜ : Finset (Fin (d + 1))).card = d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hs_uv]; omega
  let e_c := (s_uvᶜ : Finset (Fin (d + 1))).orderIsoOfFin hcomp_c
  let σ_fun : Fin (d + 1) → Fin (d + 1) := Fin.lastCases u fun j ↦
    if hj0 : j.1 = 0 then v else (e_c ⟨j.1 - 1, by omega⟩).1
  have hσ_inj : Function.Injective σ_fun := by
    intro a b hab
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [σ_fun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        split_ifs at hab with hj0
        · exact absurd hab huv
        · have hm := (e_c ⟨j.1 - 1, by omega⟩).2
          simp only [Finset.mem_compl, s_uv, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact absurd hab.symm hm.1
    | cast i =>
      cases b using Fin.lastCases with
      | last =>
        simp only [σ_fun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        split_ifs at hab with hi0
        · exact absurd hab.symm huv
        · have hm := (e_c ⟨i.1 - 1, by omega⟩).2
          simp only [Finset.mem_compl, s_uv, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact absurd hab hm.1
      | cast j =>
        simp only [σ_fun, Fin.lastCases_castSucc] at hab
        split_ifs at hab with hi0 hj0 hj0
        · congr 1; ext; omega
        · have hm := (e_c ⟨j.1 - 1, by omega⟩).2
          simp only [Finset.mem_compl, s_uv, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact absurd hab.symm hm.2
        · have hm := (e_c ⟨i.1 - 1, by omega⟩).2
          simp only [Finset.mem_compl, s_uv, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact absurd hab hm.2
        · have he := congrArg Fin.val (e_c.injective (Subtype.ext hab))
          congr 1; ext; dsimp at he; omega
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective σ_fun
    ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_last : σ (Fin.last d) = u := by simp [σ, σ_fun]
  have hσ_zero : σ (Fin.castSucc (0 : Fin d)) = v := by
    change σ_fun (Fin.castSucc 0) = v; dsimp only [σ_fun]; rw [Fin.lastCases_castSucc]; simp
  let A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := simplexPermEquiv d σ
  let Ac : (Fin d → ℝ) →ᴬ[ℝ] (Fin d → ℝ) := ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  let z₀ : Fin d → ℝ := Pi.single (0 : Fin d) t
  have hAz₀ : A z₀ = (1 - t) • stdSimplexPts d u + t • stdSimplexPts d v := by
    have h1 : A z₀ =
        (1 - ∑ j : Fin d, z₀ j) • stdSimplexPts d (σ (Fin.last d)) +
          ∑ j : Fin d, z₀ j • stdSimplexPts d (σ (Fin.castSucc j)) :=
      simplexPermEquiv_apply d σ z₀
    rw [h1, Finset.sum_eq_single (0 : Fin d) (fun j _ hj ↦ by simp [z₀, hj]) (by simp),
      Finset.sum_eq_single (0 : Fin d) (fun j _ hj ↦ by simp [z₀, hj]) (by simp)]
    simp only [z₀, Pi.single_eq_same, hσ_last, hσ_zero]
  have hgA_mem : (fun y ↦ g (A y)) ∈ Module.polyFunSubmodule (Fin d → ℝ) k :=
    (Module.mem_polyFunSubmodule_iff_of_affineEquiv A).mpr (by
      obtain ⟨Q, hQ, hgQ⟩ := mem_polyFunSubmodule_fin_iff.mp hg
      exact ⟨Q, hQ, fun y ↦ hgQ (A y)⟩)
  obtain ⟨Q, _, hQeq⟩ := mem_polyFunSubmodule_fin_iff.mp hgA_mem
  let m : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (fun j ↦ if j = (0 : Fin d) then 0 else r)
  let U : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.X (0 : Fin d) ^ r * (1 - ∑ j : Fin d, MvPolynomial.X j) ^ r
  let P : MvPolynomial (Fin d) ℝ := MvPolynomial.monomial m 1 * (U * Q)
  have hm_prod : MvPolynomial.monomial m (1 : ℝ) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ (0 : Fin d)),
        (MvPolynomial.X j : MvPolynomial (Fin d) ℝ) ^ r := by
    have h1 : m = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ (0 : Fin d)),
        Finsupp.single j r := by
      ext j
      change (if j = (0 : Fin d) then 0 else r) =
        (Finsupp.applyAddHom (M := ℕ) j : (Fin d →₀ ℕ) →+ ℕ)
          (∑ x ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ (0 : Fin d)), Finsupp.single x r)
      rw [map_sum]
      change (if j = (0 : Fin d) then 0 else r) =
        ∑ x ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ (0 : Fin d)), (Finsupp.single x r) j
      by_cases hj : j = (0 : Fin d)
      · subst hj; simp only [↓reduceIte]; symm
        exact Finset.sum_eq_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
          simp [hx0]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim, Finset.sum_eq_single j]
        · simp
        · intro b _ hbs; simp [hbs]
        · intro hj_mem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj_mem
    rw [h1, mvPolynomial_monomial_sum_X_pow]
  have hf_comp_eq : ∀ y : Fin d → ℝ, f (A y) = MvPolynomial.eval y P := fun y ↦ by
    rw [hfg (A y), prod_baryCoord_simplexPermEquiv, Fin.prod_univ_castSucc]
    simp_rw [baryCoord_stdSimplex_castSucc, baryCoord_stdSimplex_last]
    have hprod_split : (∏ j : Fin d, y j ^ r) =
        y (0 : Fin d) ^ r *
          ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j ≠ (0 : Fin d)), y j ^ r := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ y j ^ r) (Finset.mem_univ _)]
      congr 1; refine Finset.prod_congr (by ext j; simp [Finset.mem_erase]) fun _ _ ↦ rfl
    rw [hprod_split, hQeq y]
    simp only [P, hm_prod, U, map_mul, map_prod, map_pow, MvPolynomial.eval_X, map_sub, map_one,
      map_sum]; ring
  have hUz0 : MvPolynomial.eval z₀ U ≠ 0 := by
    have hsum_z₀ : ∑ j : Fin d, z₀ j = t := by
      rw [Finset.sum_eq_single (0 : Fin d)]
      · simp [z₀]
      · intro j _ hj; simp [z₀, hj]
      · simp
    simp only [U, map_mul, map_pow, MvPolynomial.eval_X, map_sub, map_one, map_sum, hsum_z₀]
    have hz00 : z₀ (0 : Fin d) = t := by simp [z₀]
    rw [hz00]
    exact mul_ne_zero (pow_ne_zero r ht0.ne') (pow_ne_zero r (sub_ne_zero.mpr ht1.ne'))
  have hz0_m : ∀ j, m j ≠ 0 → z₀ j = 0 := fun j hj ↦ by
    have hj0 : j ≠ (0 : Fin d) := fun h ↦ hj (by simp [m, h])
    simp [z₀, hj0]
  have hP_van : ∀ δ : Fin d →₀ ℕ, (↑δ.support : Set (Fin d)) ⊆ Set.univ →
      δ.degree ≤ w - (d - 1) * r - 1 →
      MvPolynomial.eval z₀ (MvPolynomial.hasseDeriv (δ + m) P) = 0 := by
    intro δ _ hδ
    let β : Fin d → ℕ := fun j ↦ (δ + m) j
    have hβ_eq : Finsupp.equivFunOnFinite.symm β = δ + m := by ext j; simp [β]
    have hdeg_m : m.degree = (d - 1) * r := by
      rw [finsupp_degree_eq_sum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
      have hm0 : m (0 : Fin d) = 0 := by simp [m]
      rw [hm0, zero_add, Finset.sum_congr rfl fun j hj ↦ (by
        have hj0 : j ≠ (0 : Fin d) := (Finset.mem_erase.mp hj).1
        simp [m, hj0] : m j = r), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, smul_eq_mul]
    have hlen : (axisDirList (Pi.basisFun ℝ (Fin d)) β).length < w := by
      rw [length_axisDirList]
      have hsumβ : ∑ j : Fin d, β j = δ.degree + m.degree := by
        change ∑ j : Fin d, (δ j + m j) = _
        rw [Finset.sum_add_distrib, finsupp_degree_eq_sum, finsupp_degree_eq_sum]
      omega
    have hcomp_deriv := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
      (fun _ ↦ Ac.hasFDerivAt) hf_cd (axisDirList (Pi.basisFun ℝ (Fin d)) β)
      (WithTop.coe_le_coe.mpr le_top) z₀
    have hvan0 : TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
        (fun y ↦ f (A y)) z₀ = 0 := by
      change TauCeti.iteratedFDerivAlong ℝ (axisDirList (Pi.basisFun ℝ (Fin d)) β)
        (fun z ↦ f (Ac z)) z₀ = 0
      rw [hcomp_deriv, show Ac z₀ = (1 - t) • stdSimplexPts d u + t • stdSimplexPts d v from hAz₀]
      exact hvan _ (by simpa using hlen)
    rw [show (fun y ↦ f (A y)) = fun y ↦ MvPolynomial.eval y P from funext hf_comp_eq,
      iteratedFDerivAlong_axisDirList_mvPolynomial, hβ_eq, mul_eq_zero] at hvan0
    exact hvan0.resolve_left (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Nat.factorial_ne_zero _))
  have hQ_van := eval_hasseDeriv_eq_zero_of_prod_X_pow_mul (R := ℝ) (I := Set.univ)
    (a := z₀) rfl hz0_m hUz0 hP_van
  intro ws hws_len
  let vs : List (Fin d → ℝ) := ws.map A.linear.symm
  have hvs_len : vs.length < w - (d - 1) * r := by simpa [vs] using hws_len
  have hgA_cd : ContDiff ℝ (∞ : ℕ∞ω) (fun y ↦ g (A y)) :=
    hg_cd.comp (contDiff_continuousAffineMap Ac ∞)
  have hS_van : ∀ us : List (Fin d → ℝ), us.length = vs.length →
      (∀ u' ∈ us, u' ∈ Set.range (Pi.basisFun ℝ (Fin d))) →
      TauCeti.iteratedFDerivAlong ℝ us (fun y ↦ g (A y)) z₀ = 0 := fun us huslen hus ↦ by
    obtain ⟨γ, hγ⟩ := exists_perm_axisDirList (Pi.basisFun ℝ (Fin d)) us hus
    rw [hγ.iteratedFDerivAlong_eq hgA_cd (WithTop.coe_le_coe.mpr le_top),
      show (fun y ↦ g (A y)) = fun y ↦ MvPolynomial.eval y Q from funext hQeq,
      iteratedFDerivAlong_axisDirList_mvPolynomial]
    have hdegγ : (Finsupp.equivFunOnFinite.symm γ).degree ≤ w - (d - 1) * r - 1 := by
      rw [finsupp_degree_symm, ← length_axisDirList (Pi.basisFun ℝ (Fin d)) γ, ← hγ.length_eq,
        huslen]; omega
    rw [hQ_van (Finsupp.equivFunOnFinite.symm γ) (Set.subset_univ _) hdegγ, mul_zero]
  have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hgA_cd
    (r := vs.length) (WithTop.coe_le_coe.mpr le_top) (Pi.basisFun ℝ (Fin d)).span_eq hS_van
  have hvs0 : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ g (A y)) z₀ = 0 := by
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun s : Fin vs.length ↦ vs[s]) = vs),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hgA_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ z₀, hfull]
    simp
  have hcomp_ws := TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
    (fun _ ↦ Ac.hasFDerivAt) hg_cd vs (WithTop.coe_le_coe.mpr le_top) z₀
  have hmap_vs : vs.map Ac.contLinear = ws := by
    simp [vs, Ac, List.map_map, Function.comp_def]
  rw [← hmap_vs, ← hAz₀]
  change TauCeti.iteratedFDerivAlong ℝ (vs.map Ac.contLinear) g (Ac z₀) = 0
  rw [← hcomp_ws]
  exact hvs0

end Papers.arxiv_2202_05837

end
