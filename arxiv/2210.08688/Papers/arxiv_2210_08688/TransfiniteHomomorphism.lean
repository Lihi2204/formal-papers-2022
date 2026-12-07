module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.SelectiveFamily
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2210_08688.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2210_08688.ArcHomomorphism
import Papers.arxiv_2210_08688.UltrapowerPLim

/-!
# Transfinite Extension of Homomorphisms on $\mathbb{Q}^{(\kappa)}$

This module proves Theorem 3.10, extending partial homomorphisms from countable
or cardinal initial coordinate segments to all of $\mathbb{Q}^{(\kappa)} \to \mathbb{T}$ while
preserving prescribed $p_\xi$-limits along a family of pairwise Rudin–Keisler incomparable
selective ultrafilters $(p_\xi)_{\omega \le \xi < \kappa}$:

- `ratPiHom`: the canonical additive homomorphism $q \mapsto [q \pi] \in \mathbb{T}$ on
  $\mathbb{Q}$.
- `transfinite_hom_nonzero` (Theorem 3.10(a)–(b)): given a nonzero $d \in \mathbb{Q}^{(\kappa)}$,
  constructs $\varphi : \mathbb{Q}^{(\kappa)} \to+ \mathbb{T}$ with $\varphi(d) \neq 0$ satisfying
  the $p_\xi$-limit equations on every $\beta \in A_\xi$.
- `transfinite_hom_prescribed_lt` and `transfinite_hom_prescribed` (Theorem 3.10(c)–(d)): given an
  ordinal $\alpha_0 \ge \omega$ (in particular $\alpha_0 = \alpha.\mathrm{ord}$ for an infinite
  cardinal $\alpha$) below all $A_\xi$ and a subset $B \subseteq \alpha_0$, constructs
  $\psi : \mathbb{Q}^{(\kappa)} \to+ \mathbb{T}$ taking value $[\pi]$ on $\chi_\beta$ for
  $\beta \in B$, vanishing on $\mathbb{Q}^{(\alpha_0 \setminus B)}$, and satisfying the
  $p_\xi$-limit equations on every $\beta \in A_\xi$.

## Main declarations

- `Papers.arxiv_2210_08688.ratPiHom`, `Papers.arxiv_2210_08688.ratPiHom_def`,
  `Papers.arxiv_2210_08688.ratPiHom_apply`, `Papers.arxiv_2210_08688.ratPiHom_one`
- `Papers.arxiv_2210_08688.transfinite_hom_nonzero`
- `Papers.arxiv_2210_08688.transfinite_hom_prescribed_lt`
- `Papers.arxiv_2210_08688.transfinite_hom_prescribed`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Theorem 3.10, parts (a)–(b) -> `Papers.arxiv_2210_08688.transfinite_hom_nonzero`
  - Theorem 3.10, parts (c)–(d) ->
    `Papers.arxiv_2210_08688.transfinite_hom_prescribed_lt`,
    `Papers.arxiv_2210_08688.transfinite_hom_prescribed`

## Formalization Notes

None.
-/

public section

open Filter Function Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

section RatPiHom

/-- The additive group homomorphism `ℚ →+ UnitAddCircle` mapping `q` to `[q * π]`. -/
noncomputable def ratPiHom : ℚ →+ UnitAddCircle where
  toFun q := (((q : ℝ) * Real.pi : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' q r := by
    rw [Rat.cast_add, add_mul, AddCircle.coe_add]

/-- Equational unfolding of `ratPiHom`. -/
lemma ratPiHom_def :
    ⇑ratPiHom = fun q : ℚ ↦ (((q : ℝ) * Real.pi : ℝ) : UnitAddCircle) := by
  rfl

/-- Pointwise evaluation of `ratPiHom` at `q : ℚ`. -/
@[simp]
theorem ratPiHom_apply (q : ℚ) :
    ratPiHom q = (((q : ℝ) * Real.pi : ℝ) : UnitAddCircle) := by
  rfl

/-- Evaluation of `ratPiHom` at `1` equals `[π]`. -/
theorem ratPiHom_one : ratPiHom 1 = ((Real.pi : ℝ) : UnitAddCircle) := by
  simp

private lemma pi_coe_unitAddCircle_ne_zero_aux :
    ((Real.pi : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h0
  rw [AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  exact irrational_pi ⟨(m : ℚ), by simpa using hm⟩

end RatPiHom

section TransfiniteExtension

private noncomputable def finsuppEvalAddHom {ι : Type*}
    (h : ι → (ℚ →+ UnitAddCircle)) : (ι →₀ ℚ) →+ UnitAddCircle where
  toFun v := v.sum (fun i q ↦ h i q)
  map_zero' := by simp
  map_add' _ _ := Finsupp.sum_add_index' (fun i ↦ map_zero (h i))
    (fun i q₁ q₂ ↦ map_add (h i) q₁ q₂)

private lemma finsuppEvalAddHom_apply {ι : Type*}
    (h : ι → (ℚ →+ UnitAddCircle)) (v : ι →₀ ℚ) :
    finsuppEvalAddHom h v = v.sum (fun i q ↦ h i q) :=
  rfl

private lemma finsuppEvalAddHom_smul_chi {ι : Type*}
    (h : ι → (ℚ →+ UnitAddCircle)) (i : ι) (q : ℚ) :
    finsuppEvalAddHom h (q • chi i) = h i q := by
  have hsingle : q • chi i = Finsupp.single i q := by
    change q • Finsupp.single i (1 : ℚ) = Finsupp.single i q
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [finsuppEvalAddHom_apply, hsingle]
  exact Finsupp.sum_single_index (h_zero := map_zero (h i))

private lemma finsuppEvalAddHom_chi {ι : Type*}
    (h : ι → (ℚ →+ UnitAddCircle)) (i : ι) :
    finsuppEvalAddHom h (chi i) = h i 1 := by
  simpa only [one_smul] using finsuppEvalAddHom_smul_chi h i 1

private lemma ultrafilter_tendsto_limUnder_unitAddCircle
    (q : Ultrafilter ℕ) (u : ℕ → UnitAddCircle) :
    Filter.Tendsto u (q : Filter ℕ) (𝓝 ((q : Filter ℕ).limUnder u)) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (q.map u)
    (Filter.mem_map.mpr (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private theorem extendHomFromPrefix
    (κ : Cardinal.{0})
    {p : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (f : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      ℕ → ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ))
    (hf_supp : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (θ : {θ : Ordinal.{0} // θ < κ.ord}), θ ∈ (f ξ n).support → θ.1 < ξ.1.1)
    (A : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < κ.ord})
    (hA_ge : ∀ ξ, ∀ β ∈ A ξ, Ordinal.omega0 ≤ β.1)
    (hA_disj : Pairwise (Disjoint on A))
    (C₀ : Set {θ : Ordinal.{0} // θ < κ.ord})
    (hC₀_closed : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1}),
      ξ.1 ∈ C₀ → ∀ (n : ℕ) (θ : {θ : Ordinal.{0} // θ < κ.ord}),
        θ ∈ (f ξ n).support → θ ∈ C₀)
    (φ₀ : suppSubmodule C₀ →+ UnitAddCircle)
    (hφ₀_lim : ∀ (ξ) (β : {θ : Ordinal.{0} // θ < κ.ord})
      (hβA : β ∈ A ξ) (hβC : β ∈ C₀) (N : ℕ), 0 < N →
      Filter.Tendsto
        (fun n ↦ φ₀ ⟨((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβA⟩ n,
          (suppSubmodule C₀).smul_mem _ (mem_suppSubmodule_iff.mpr
            (fun θ hθ ↦ hC₀_closed ⟨β, hA_ge ξ β hβA⟩ hβC n θ hθ))⟩)
        (p ξ : Filter ℕ)
        (𝓝 (φ₀ ⟨((N : ℚ)⁻¹) • chi β,
          (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hβC)⟩))) :
    ∃ φ : ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ) →+ UnitAddCircle,
      (∀ x : suppSubmodule C₀, φ x.1 = φ₀ x) ∧
      ∀ (ξ) (β : {θ : Ordinal.{0} // θ < κ.ord}) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))
          (p ξ : Filter ℕ)
          (𝓝 (φ (((N : ℚ)⁻¹) • chi β))) := by
  classical
  let I := {θ : Ordinal.{0} // θ < κ.ord}
  let wf : WellFounded (fun a b : I ↦ a.1 < b.1) :=
    InvImage.wf Subtype.val (wellFounded_lt (α := Ordinal.{0}))
  let step : ∀ x : I, (∀ y : I, y.1 < x.1 → (ℚ →+ UnitAddCircle)) → (ℚ →+ UnitAddCircle) :=
    fun x prev ↦
      if hxC : x ∈ C₀ then
        { toFun := fun q ↦
            φ₀ ⟨q • chi x, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hxC)⟩
          map_zero' := by
            simp only [zero_smul]
            exact map_zero φ₀
          map_add' := fun q₁ q₂ ↦ by
            have hadd :
                (⟨(q₁ + q₂) • chi x, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hxC)⟩ :
                  suppSubmodule C₀) =
                ⟨q₁ • chi x, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hxC)⟩ +
                ⟨q₂ • chi x, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hxC)⟩ := by
              ext i
              simp [add_smul]
            rw [hadd, map_add] }
      else if hxA : ∃ ξ, x ∈ A ξ then
        let ξ := hxA.choose
        let x' := ⟨x, hA_ge ξ x hxA.choose_spec⟩
        let prevFun : I → (ℚ →+ UnitAddCircle) := fun y ↦
          if hy : y.1 < x.1 then prev y hy else 0
        let prevHom : (I →₀ ℚ) →+ UnitAddCircle := finsuppEvalAddHom prevFun
        { toFun := fun q ↦ ((p ξ : Filter ℕ).limUnder fun n ↦ prevHom (q • f x' n))
          map_zero' := by
            simp only [zero_smul, map_zero]
            exact tendsto_const_nhds.limUnder_eq
          map_add' := fun q₁ q₂ ↦ by
            let u₁ : ℕ → UnitAddCircle := fun n ↦ prevHom (q₁ • f x' n)
            let u₂ : ℕ → UnitAddCircle := fun n ↦ prevHom (q₂ • f x' n)
            have h₁ := ultrafilter_tendsto_limUnder_unitAddCircle (p ξ) u₁
            have h₂ := ultrafilter_tendsto_limUnder_unitAddCircle (p ξ) u₂
            have hsum :
                Filter.Tendsto (fun n ↦ prevHom ((q₁ + q₂) • f x' n)) (p ξ : Filter ℕ)
                  (𝓝 ((p ξ : Filter ℕ).limUnder u₁ + (p ξ : Filter ℕ).limUnder u₂)) := by
              have hcongr : (fun n ↦ prevHom ((q₁ + q₂) • f x' n)) = fun n ↦ u₁ n + u₂ n := by
                funext n
                rw [add_smul, map_add]
              rw [hcongr]
              exact h₁.add h₂
            exact hsum.limUnder_eq }
      else 0
  let eval : I → (ℚ →+ UnitAddCircle) := wf.fix step
  have eval_eq : ∀ x : I, eval x = step x (fun y _ ↦ eval y) := fun x ↦ wf.fix_eq step x
  let φ : (I →₀ ℚ) →+ UnitAddCircle := finsuppEvalAddHom eval
  have hφ_sub : ∀ x : suppSubmodule C₀, φ x.1 = φ₀ x := by
    intro x
    have hx_sum : x.1 = ∑ i ∈ x.1.support, x.1 i • chi i := by
      conv_lhs => rw [← Finsupp.sum_single x.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.single i (x.1 i) = x.1 i • Finsupp.single i (1 : ℚ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsub_sum :
        x = ∑ i ∈ x.1.support.attach,
          ⟨x.1 i.1 • chi i.1,
            (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule (x.2 i.2))⟩ := by
      rw [← SetLike.coe_eq_coe, Submodule.coe_sum]
      exact hx_sum.trans (Finset.sum_attach x.1.support (fun i ↦ x.1 i • chi i)).symm
    have hφ_eval : φ x.1 =
        ∑ i ∈ x.1.support.attach,
          φ₀ ⟨x.1 i.1 • chi i.1,
            (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule (x.2 i.2))⟩ := by
      conv_lhs => rw [hx_sum]
      rw [map_sum, ← Finset.sum_attach x.1.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change finsuppEvalAddHom eval (x.1 i.1 • chi i.1) = _
      rw [finsuppEvalAddHom_smul_chi, eval_eq i.1]
      dsimp only [step]
      rw [dite_eq_left (x.2 i.2)]
      rfl
    rw [hφ_eval, ← map_sum, ← hsub_sum]
  refine ⟨φ, hφ_sub, fun ξ β hβ N hN ↦ ?_⟩
  by_cases hβC : β ∈ C₀
  · have hlim := hφ₀_lim ξ β hβ hβC N hN
    have hlhs : (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n)) =
        fun n ↦ φ₀ ⟨((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n,
          (suppSubmodule C₀).smul_mem _ (mem_suppSubmodule_iff.mpr
            (fun θ hθ ↦ hC₀_closed ⟨β, hA_ge ξ β hβ⟩ hβC n θ hθ))⟩ := by
      funext n
      exact hφ_sub ⟨((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n,
        (suppSubmodule C₀).smul_mem _ (mem_suppSubmodule_iff.mpr
          (fun θ hθ ↦ hC₀_closed ⟨β, hA_ge ξ β hβ⟩ hβC n θ hθ))⟩
    have hrhs : φ (((N : ℚ)⁻¹) • chi β) =
        φ₀ ⟨((N : ℚ)⁻¹) • chi β, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hβC)⟩ :=
      hφ_sub ⟨((N : ℚ)⁻¹) • chi β, (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hβC)⟩
    rw [hlhs, hrhs]
    exact hlim
  · have hβA : ∃ ξ', β ∈ A ξ' := ⟨ξ, hβ⟩
    have hξ_eq : hβA.choose = ξ := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) hβA.choose_spec hβ
    have hprev_eq : ∀ (n : ℕ),
        finsuppEvalAddHom (fun y : I ↦ if hy : y.1 < β.1 then eval y else 0)
            (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n) =
          φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n) := by
      intro n
      change (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n).sum _ =
        (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n).sum _
      refine Finsupp.sum_congr fun y hy ↦ ?_
      have hyf : y ∈ (f ⟨β, hA_ge ξ β hβ⟩ n).support := Finsupp.support_smul hy
      have hylt : y.1 < β.1 := hf_supp ⟨β, hA_ge ξ β hβ⟩ n y hyf
      dsimp only
      rw [dite_eq_left hylt]
    have hchi_eq :
        φ (((N : ℚ)⁻¹) • chi β) =
          (p ξ : Filter ℕ).limUnder (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n)) := by
      change finsuppEvalAddHom eval (((N : ℚ)⁻¹) • chi β) = _
      rw [finsuppEvalAddHom_smul_chi, eval_eq β]
      dsimp only [step]
      rw [dite_eq_right hβC, dite_eq_left hβA]
      have hfun :
          (fun n ↦ finsuppEvalAddHom (fun y : I ↦ if hy : y.1 < β.1 then eval y else 0)
            (((N : ℚ)⁻¹) • f ⟨β, hA_ge hβA.choose β hβA.choose_spec⟩ n)) =
            fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n) := by
        funext n
        have hf_eq : f ⟨β, hA_ge hβA.choose β hβA.choose_spec⟩ n =
            f ⟨β, hA_ge ξ β hβ⟩ n := rfl
        rw [hf_eq, hprev_eq n]
      change ((p hβA.choose : Filter ℕ).limUnder _) = _
      rw [hfun]
      congr 1
      exact congrArg (fun ξ' ↦ (p ξ' : Filter ℕ)) hξ_eq
    rw [hchi_eq]
    exact ultrafilter_tendsto_limUnder_unitAddCircle (p ξ)
      (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))

end TransfiniteExtension

section MainTheorems

/-- Theorem 3.10(a)–(b): given an infinite cardinal $\kappa \ge \aleph_0$, a
family of pairwise Rudin–Keisler incomparable selective ultrafilters $(p_\xi)_{\omega \le \xi <
\kappa}$, sequences $f_\xi : \mathbb{N} \to \mathbb{Q}^{(\kappa)}$ supported strictly below $\xi$,
and pairwise disjoint subsets $A_\xi \subseteq [\omega, \kappa)$ such that $\{[f_\beta]_{p_\xi}
\mid \beta \in A_\xi\} \cup \{[\chi_\mu]_{p_\xi} \mid \mu < \kappa\}$ is $\mathbb{Q}$-linearly
independent in $\mathrm{Ult}_{p_\xi}(\mathbb{Q}^{(\kappa)})$, every nonzero $d \in
\mathbb{Q}^{(\kappa)}$ admits a homomorphism $\varphi : \mathbb{Q}^{(\kappa)} \to+ \mathbb{T}$
with $\varphi(d) \neq 0$ satisfying $p_\xi\text{-}\lim_n \varphi(N^{-1} f_\beta(n)) =
\varphi(N^{-1} \chi_\beta)$ for all $\xi \in [\omega, \kappa)$, $\beta \in A_\xi$, and
$N > 0$. -/
theorem transfinite_hom_nonzero
    (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    {p : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (hp_sel : ∀ ξ, (p ξ).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (f : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      ℕ → ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ))
    (hf_supp : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (θ : {θ : Ordinal.{0} // θ < κ.ord}), θ ∈ (f ξ n).support → θ.1 < ξ.1.1)
    (A : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < κ.ord})
    (hA_ge : ∀ ξ, ∀ β ∈ A ξ, Ordinal.omega0 ≤ β.1)
    (hA_disj : Pairwise (Disjoint on A))
    (hA_LI : ∀ ξ, LinearIndependent ℚ
      (Sum.elim
        (fun β : A ξ ↦ (f ⟨β.1, hA_ge ξ β.1 β.2⟩ :
          Filter.Germ (p ξ : Filter ℕ) ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ)))
        (fun μ : {θ : Ordinal.{0} // θ < κ.ord} ↦
          (constSeq (chi μ) :
            Filter.Germ (p ξ : Filter ℕ) ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ)))))
    {d : {θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ} (hd : d ≠ 0) :
    ∃ φ : ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ) →+ UnitAddCircle,
      φ d ≠ 0 ∧
      ∀ (ξ) (β : {θ : Ordinal.{0} // θ < κ.ord}) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))
          (p ξ : Filter ℕ)
          (𝓝 (φ (((N : ℚ)⁻¹) • chi β))) := by
  classical
  let I := {θ : Ordinal.{0} // θ < κ.ord}
  let I_ge := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  rcases eq_or_lt_of_le hκ with hκ_eq | hκ_lt
  · obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hd0 : d i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    let φ : (I →₀ ℚ) →+ UnitAddCircle :=
      { toFun := fun v ↦ ratPiHom ((d i₀)⁻¹ * v i₀)
        map_zero' := by simp
        map_add' := fun v w ↦ by simp [mul_add, map_add] }
    refine ⟨φ, ?_, fun ξ ↦ ?_⟩
    · change ratPiHom ((d i₀)⁻¹ * d i₀) ≠ 0
      rw [inv_mul_cancel₀ hd0, ratPiHom_one]
      exact pi_coe_unitAddCircle_ne_zero_aux
    · exfalso
      have hord : κ.ord = Ordinal.omega0 := by rw [← hκ_eq, Cardinal.ord_aleph0]
      exact (ξ.1.2.trans_eq hord).not_ge ξ.2
  · have hω_lt : Ordinal.omega0 < κ.ord := by
      rwa [Cardinal.lt_ord, Ordinal.card_omega0]
    let C_step : ℕ → Set I := Nat.rec (d.support : Set I) fun _ S ↦
      S ∪ ⋃ x ∈ S,
        if hx : Ordinal.omega0 ≤ x.1 then ⋃ n : ℕ, ((f ⟨x, hx⟩ n).support : Set I) else ∅
    have hC_step_cnt : ∀ k : ℕ, (C_step k).Countable := by
      intro k
      induction k with
      | zero => exact d.support.finite_toSet.countable
      | succ k ih =>
        refine ih.union (ih.biUnion fun x _ ↦ ?_)
        split_ifs with hx
        · exact Set.countable_iUnion fun n ↦ (f ⟨x, hx⟩ n).support.finite_toSet.countable
        · exact Set.countable_empty
    let C₀ : Set I := ⋃ k : ℕ, C_step k
    have hC₀_cnt : C₀.Countable := Set.countable_iUnion hC_step_cnt
    have hdC₀ : (d.support : Set I) ⊆ C₀ := Set.subset_iUnion C_step 0
    have hC₀_closed : ∀ (ξ : I_ge), ξ.1 ∈ C₀ → ∀ (n : ℕ) (θ : I),
        θ ∈ (f ξ n).support → θ ∈ C₀ := by
      intro ξ hξC₀ n θ hθ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hξC₀
      refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_biUnion hk ?_)⟩
      rw [dite_eq_left ξ.2]
      exact Set.mem_iUnion.mpr ⟨n, hθ⟩
    let I₀ : Set I_ge := {ξ : I_ge | (A ξ ∩ C₀).Nonempty}
    have hI₀_cnt : I₀.Countable := by
      let βOf : I₀ → C₀ := fun ξ ↦ ⟨ξ.2.some, ξ.2.some_mem.2⟩
      have hβOf_inj : Function.Injective βOf := by
        intro ξ₁ ξ₂ hEq
        have hval : ξ₁.2.some = ξ₂.2.some := congrArg Subtype.val hEq
        have h₁ : ξ₁.2.some ∈ A ξ₁.1 := ξ₁.2.some_mem.1
        have h₂ : ξ₁.2.some ∈ A ξ₂.1 := hval ▸ ξ₂.2.some_mem.1
        have hξ_eq : ξ₁.1 = ξ₂.1 := by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) h₁ h₂
        exact Subtype.ext hξ_eq
      let _ : Countable C₀ := hC₀_cnt.to_subtype
      exact Set.countable_coe_iff.mp hβOf_inj.countable
    let seqK : ℕ → I_ge := fun n ↦
      ⟨⟨Ordinal.omega0 + (n : Ordinal.{0}),
        Ordinal.isPrincipal_add_ord hκ hω_lt ((Ordinal.natCast_lt_omega0 n).trans hω_lt)⟩,
        le_self_add⟩
    have hseqK_inj : Function.Injective seqK := by
      intro n₁ n₂ h
      have hval : Ordinal.omega0 + (n₁ : Ordinal.{0}) = Ordinal.omega0 + (n₂ : Ordinal.{0}) :=
        congrArg (fun x : I_ge ↦ x.1.1) h
      exact Nat.cast_injective (add_left_cancel hval)
    let K : Set I_ge := Set.range seqK
    let S : Set I_ge := I₀ ∪ K
    have hS_cnt : S.Countable := hI₀_cnt.union (Set.countable_range seqK)
    have hS_inf : S.Infinite :=
      (Set.infinite_range_of_injective hseqK_inj).mono Set.subset_union_right
    obtain ⟨hden⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp ⟨hS_cnt, hS_inf⟩
    let e : ℕ ≃ S := (@Denumerable.eqv S hden).symm
    let g : ℕ → I_ge := fun n ↦ (e n).1
    have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
    have hg_mem : ∀ ξ ∈ I₀, ∃ n : ℕ, g n = ξ := by
      intro ξ hξ
      obtain ⟨n, hn⟩ := e.surjective ⟨ξ, Or.inl hξ⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    let p_seq : ℕ → Ultrafilter ℕ := fun n ↦ p (g n)
    have hp_seq_sel : ∀ n : ℕ, (p_seq n).IsSelective := fun n ↦ hp_sel (g n)
    have hp_seq_inc : Ultrafilter.PairwiseRKIncomparable p_seq :=
      fun m n hmn ↦ hp_inc (hg_inj.ne hmn)
    let F_seq : ℕ → Set (ℕ → (I →₀ ℚ)) := fun n ↦
      Set.range (fun β : {θ : I // θ ∈ A (g n) ∧ θ ∈ C₀} ↦ f ⟨β.1, hA_ge (g n) β.1 β.2.1⟩)
    have hF_cnt : ∀ n : ℕ, (F_seq n).Countable := fun n ↦ by
      have hsub : Set.Countable {θ : I | θ ∈ A (g n) ∧ θ ∈ C₀} :=
        hC₀_cnt.mono fun _ h ↦ h.2
      let _ : Countable {θ : I // θ ∈ A (g n) ∧ θ ∈ C₀} := hsub.to_subtype
      exact Set.countable_range _
    have hF_LI : ∀ n : ℕ, LinearIndependent ℚ
        (Sum.elim (fun h : F_seq n ↦ (h.1 : Filter.Germ (p_seq n : Filter ℕ) (I →₀ ℚ)))
          (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p_seq n : Filter ℕ) (I →₀ ℚ)))) := by
      intro n
      let ι : F_seq n → A (g n) := fun h ↦ ⟨h.2.choose.1, h.2.choose.2.1⟩
      have hι_inj : Function.Injective ι := fun h₁ h₂ hEq ↦ by
        have hβ : h₁.2.choose.1 = h₂.2.choose.1 := congrArg (fun x : A (g n) ↦ x.1) hEq
        have hchoose : h₁.2.choose = h₂.2.choose := Subtype.ext hβ
        exact Subtype.ext (h₁.2.choose_spec.symm.trans
          ((congrArg (fun β : {θ : I // θ ∈ A (g n) ∧ θ ∈ C₀} ↦
            f ⟨β.1, hA_ge (g n) β.1 β.2.1⟩) hchoose).trans h₂.2.choose_spec))
      have hcomp :
          Sum.elim (fun h : F_seq n ↦ (h.1 : Filter.Germ (p_seq n : Filter ℕ) (I →₀ ℚ)))
              (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p_seq n : Filter ℕ) (I →₀ ℚ))) =
            (Sum.elim
              (fun β : A (g n) ↦ (f ⟨β.1, hA_ge (g n) β.1 β.2⟩ :
                Filter.Germ (p (g n) : Filter ℕ) (I →₀ ℚ)))
              (fun μ : I ↦ (constSeq (chi μ) :
                Filter.Germ (p (g n) : Filter ℕ) (I →₀ ℚ)))) ∘
              Sum.map ι id := by
        funext z
        cases z with
        | inl h =>
          exact congrArg (Filter.Germ.ofFun (l := (p (g n) : Filter ℕ))) h.2.choose_spec.symm
        | inr μ => rfl
      rw [hcomp]
      exact (hA_LI (g n)).comp (Sum.map ι id) (hι_inj.sumMap Function.injective_id)
    have hF_suppC : ∀ n : ℕ, ∀ h ∈ F_seq n, ∀ k : ℕ, ((h k).support : Set I) ⊆ C₀ := by
      rintro n h ⟨β, rfl⟩ k θ hθ
      exact hC₀_closed ⟨β.1, hA_ge (g n) β.1 β.2.1⟩ β.2.2 k θ hθ
    let defaultI : I := ⟨0, Ordinal.omega0_pos.trans hω_lt⟩
    let ξ_target : ℕ → (ℕ → (I →₀ ℚ)) → I := fun n h ↦
      if hh : h ∈ F_seq n then hh.choose.1 else defaultI
    have hξ_C : ∀ n : ℕ, ∀ h ∈ F_seq n, ξ_target n h ∈ C₀ := fun n h hh ↦ by
      dsimp only [ξ_target]
      rw [dite_eq_left hh]
      exact hh.choose.2.2
    obtain ⟨φ₀, hφ₀_d, hφ₀_lim⟩ := lemma_homoenume hp_seq_sel hp_seq_inc F_seq hF_cnt hF_LI hd C₀
      hC₀_cnt hdC₀ hF_suppC ξ_target hξ_C
    have hφ₀_lim' : ∀ (ξ) (β : I) (hβA : β ∈ A ξ) (hβC : β ∈ C₀) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun n ↦ φ₀ ⟨((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβA⟩ n,
            (suppSubmodule C₀).smul_mem _ (mem_suppSubmodule_iff.mpr
              (fun θ hθ ↦ hC₀_closed ⟨β, hA_ge ξ β hβA⟩ hβC n θ hθ))⟩)
          (p ξ : Filter ℕ)
          (𝓝 (φ₀ ⟨((N : ℚ)⁻¹) • chi β,
            (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hβC)⟩)) := by
      intro ξ β hβA hβC N hN
      obtain ⟨m, hm⟩ := hg_mem ξ ⟨β, hβA, hβC⟩
      subst hm
      let h : ℕ → (I →₀ ℚ) := f ⟨β, hA_ge (g m) β hβA⟩
      have hh : h ∈ F_seq m := ⟨⟨β, hβA, hβC⟩, rfl⟩
      have hξ_eq : ξ_target m h = β := by
        have hξ_A : ξ_target m h ∈ A (g m) := by
          dsimp only [ξ_target]
          rw [dite_eq_left hh]
          exact hh.choose.2.1
        have hξ_val : ξ_target m h = hh.choose.1 := by
          dsimp only [ξ_target]
          exact dite_eq_left hh
        have hchoose_eq : f ⟨ξ_target m h, hA_ge (g m) _ hξ_A⟩ = h := by
          have hpair : (⟨ξ_target m h, hA_ge (g m) _ hξ_A⟩ : I_ge) =
              ⟨hh.choose.1, hA_ge (g m) _ hh.choose.2.1⟩ := Subtype.ext hξ_val
          rw [hpair]
          exact hh.choose_spec
        have hmk_eq :
            (f ⟨ξ_target m h, hA_ge (g m) _ hξ_A⟩ :
                Filter.Germ (p (g m) : Filter ℕ) (I →₀ ℚ)) =
              (f ⟨β, hA_ge (g m) β hβA⟩ : Filter.Germ (p (g m) : Filter ℕ) (I →₀ ℚ)) :=
          congrArg (Filter.Germ.ofFun (l := (p (g m) : Filter ℕ))) hchoose_eq
        have hinj := (hA_LI (g m)).injective
        have hsum_eq := hinj (a₁ := Sum.inl ⟨ξ_target m h, hξ_A⟩) (a₂ := Sum.inl ⟨β, hβA⟩) hmk_eq
        exact congrArg Subtype.val (Sum.inl.inj hsum_eq)
      have hlim := hφ₀_lim m h hh N hN
      simpa only [hξ_eq] using hlim
    obtain ⟨φ, hφ_sub, hφ_lim⟩ :=
      extendHomFromPrefix κ f hf_supp A hA_ge hA_disj C₀ hC₀_closed φ₀ hφ₀_lim'
    refine ⟨φ, ?_, hφ_lim⟩
    rw [hφ_sub ⟨d, mem_suppSubmodule_iff.mpr hdC₀⟩]
    exact hφ₀_d

/-- Ordinal-general Theorem 3.10(c)–(d): given an ordinal
$\alpha_0 \ge \omega$ below every $A_\xi$ and any subset $B \subseteq \alpha_0$, there exists a
homomorphism $\psi : \mathbb{Q}^{(\kappa)} \to+ \mathbb{T}$ with
$\{\beta < \alpha_0 \mid \psi(\chi_\beta) = [\pi]\} = B$, vanishing on
$\mathbb{Q}^{(\alpha_0 \setminus B)}$, and satisfying the $p_\xi$-limit equations on every
$\beta \in A_\xi$. -/
theorem transfinite_hom_prescribed_lt
    (κ : Cardinal.{0})
    {p : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (f : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      ℕ → ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ))
    (hf_supp : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (θ : {θ : Ordinal.{0} // θ < κ.ord}), θ ∈ (f ξ n).support → θ.1 < ξ.1.1)
    (A : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < κ.ord})
    (hA_disj : Pairwise (Disjoint on A))
    {α₀ : Ordinal.{0}} (hα₀_ge : Ordinal.omega0 ≤ α₀)
    (hA_α₀ : ∀ ξ, ∀ β ∈ A ξ, α₀ ≤ β.1)
    (B : Set {θ : Ordinal.{0} // θ < κ.ord}) (hB : ∀ β ∈ B, β.1 < α₀) :
    ∃ ψ : ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ) →+ UnitAddCircle,
      {β : {θ : Ordinal.{0} // θ < κ.ord} |
        β.1 < α₀ ∧ ψ (chi β) = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
      (∀ x ∈ suppSubmodule ({β : {θ : Ordinal.{0} // θ < κ.ord} | β.1 < α₀} \ B),
        ψ x = 0) ∧
      ∀ (ξ) (β : {θ : Ordinal.{0} // θ < κ.ord}) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun n ↦ ψ (((N : ℚ)⁻¹) • f ⟨β, hα₀_ge.trans (hA_α₀ ξ β hβ)⟩ n))
          (p ξ : Filter ℕ)
          (𝓝 (ψ (((N : ℚ)⁻¹) • chi β))) := by
  classical
  let I := {θ : Ordinal.{0} // θ < κ.ord}
  let C₀ : Set I := {θ : I | θ.1 < α₀}
  have hA_ge : ∀ ξ, ∀ β ∈ A ξ, Ordinal.omega0 ≤ β.1 := fun ξ β hβ ↦ hα₀_ge.trans (hA_α₀ ξ β hβ)
  have hC₀_closed : ∀ (ξ : {ξ : I // Ordinal.omega0 ≤ ξ.1}),
      ξ.1 ∈ C₀ → ∀ (n : ℕ) (θ : I), θ ∈ (f ξ n).support → θ ∈ C₀ :=
    fun ξ hξC₀ n θ hθ ↦ (hf_supp ξ n θ hθ).trans hξC₀
  let evalB : I → (ℚ →+ UnitAddCircle) := fun β ↦ if β ∈ B then ratPiHom else 0
  let φ₀_amb : (I →₀ ℚ) →+ UnitAddCircle := finsuppEvalAddHom evalB
  let φ₀ : suppSubmodule C₀ →+ UnitAddCircle :=
    φ₀_amb.comp (suppSubmodule C₀).subtype.toAddMonoidHom
  have hφ₀_lim : ∀ (ξ) (β : I) (hβA : β ∈ A ξ) (hβC : β ∈ C₀) (N : ℕ), 0 < N →
      Filter.Tendsto
        (fun n ↦ φ₀ ⟨((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβA⟩ n,
          (suppSubmodule C₀).smul_mem _ (mem_suppSubmodule_iff.mpr
            (fun θ hθ ↦ hC₀_closed ⟨β, hA_ge ξ β hβA⟩ hβC n θ hθ))⟩)
        (p ξ : Filter ℕ)
        (𝓝 (φ₀ ⟨((N : ℚ)⁻¹) • chi β,
          (suppSubmodule C₀).smul_mem _ (chi_mem_suppSubmodule hβC)⟩)) :=
    fun ξ β hβA hβC ↦ False.elim (not_lt.mpr (hA_α₀ ξ β hβA) hβC)
  obtain ⟨ψ, hψ_sub, hψ_lim⟩ :=
    extendHomFromPrefix κ f hf_supp A hA_ge hA_disj C₀ hC₀_closed φ₀ hφ₀_lim
  refine ⟨ψ, ?_, ?_, hψ_lim⟩
  · ext β
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hβα₀, hψβ⟩
      by_contra hnotB
      have h0 : ψ (chi β) = 0 := by
        rw [hψ_sub ⟨chi β, chi_mem_suppSubmodule hβα₀⟩]
        change finsuppEvalAddHom evalB (chi β) = 0
        rw [finsuppEvalAddHom_chi]
        simp [evalB, hnotB]
      rw [h0] at hψβ
      exact pi_coe_unitAddCircle_ne_zero_aux hψβ.symm
    · intro hβB
      have hβα₀ : β.1 < α₀ := hB β hβB
      refine ⟨hβα₀, ?_⟩
      rw [hψ_sub ⟨chi β, chi_mem_suppSubmodule hβα₀⟩]
      change finsuppEvalAddHom evalB (chi β) = ((Real.pi : ℝ) : UnitAddCircle)
      rw [finsuppEvalAddHom_chi]
      simp [evalB, hβB]
  · intro x hx
    have hxC₀ : x ∈ suppSubmodule C₀ :=
      fun θ hθ ↦ (mem_suppSubmodule_iff.mp hx hθ).1
    rw [hψ_sub ⟨x, hxC₀⟩]
    change finsuppEvalAddHom evalB x = 0
    rw [finsuppEvalAddHom_apply]
    refine Finset.sum_eq_zero fun θ hθ ↦ ?_
    have hnotB : θ ∉ B := (mem_suppSubmodule_iff.mp hx hθ).2
    simp [evalB, hnotB]

/-- Theorem 3.10(c)–(d): for any infinite cardinal $\alpha$, if
$A_\xi \subseteq [\alpha.\mathrm{ord}, \kappa.\mathrm{ord})$ for all $\xi$ and
$B \subseteq \alpha.\mathrm{ord}$, there exists a homomorphism $\psi : \mathbb{Q}^{(\kappa)} \to+
\mathbb{T}$ with $\{\beta < \alpha.\mathrm{ord} \mid \psi(\chi_\beta) = [\pi]\} = B$, vanishing
on $\mathbb{Q}^{(\alpha.\mathrm{ord} \setminus B)}$, and satisfying the $p_\xi$-limit equations on
every $\beta \in A_\xi$. -/
theorem transfinite_hom_prescribed
    (κ : Cardinal.{0})
    {p : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (f : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      ℕ → ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ))
    (hf_supp : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (θ : {θ : Ordinal.{0} // θ < κ.ord}), θ ∈ (f ξ n).support → θ.1 < ξ.1.1)
    (A : {ξ : {θ : Ordinal.{0} // θ < κ.ord} // Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < κ.ord})
    (hA_disj : Pairwise (Disjoint on A))
    {α : Cardinal.{0}} (hα_ge : ℵ₀ ≤ α)
    (hA_α : ∀ ξ, ∀ β ∈ A ξ, α.ord ≤ β.1)
    (B : Set {θ : Ordinal.{0} // θ < κ.ord}) (hB : ∀ β ∈ B, β.1 < α.ord) :
    ∃ ψ : ({θ : Ordinal.{0} // θ < κ.ord} →₀ ℚ) →+ UnitAddCircle,
      {β : {θ : Ordinal.{0} // θ < κ.ord} |
        β.1 < α.ord ∧ ψ (chi β) = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
      (∀ x ∈ suppSubmodule ({β : {θ : Ordinal.{0} // θ < κ.ord} | β.1 < α.ord} \ B),
        ψ x = 0) ∧
      ∀ (ξ) (β : {θ : Ordinal.{0} // θ < κ.ord}) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
        Filter.Tendsto
          (fun n ↦
            ψ (((N : ℚ)⁻¹) • f ⟨β, (Cardinal.omega0_le_ord.mpr hα_ge).trans (hA_α ξ β hβ)⟩ n))
          (p ξ : Filter ℕ)
          (𝓝 (ψ (((N : ℚ)⁻¹) • chi β))) :=
  transfinite_hom_prescribed_lt κ f hf_supp A hA_disj
    (Cardinal.omega0_le_ord.mpr hα_ge) hA_α B hB

end MainTheorems

end Papers.arxiv_2210_08688
