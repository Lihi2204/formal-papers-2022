module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.BoundedDerivDiffeo
public import Papers.arxiv_2202_04911.NonSimplicity
public import PaperLib.Dynamics.Circle.ProjectiveCover

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Periodic-Lift Diffeomorphisms and Semidirect Embeddings into $\mathrm{QI}(\mathbb{R})$

This module formalizes the periodic-lift subgroup $\mathrm{Diff}_{\mathbb{Z}}(\mathbb{R})$ and the
semidirect product $H \rtimes \mathrm{Diff}_{\mathbb{Z}}(\mathbb{R})$ in Section 2.1 of Ye and Zhao
(`arXiv:2202.04911`), under standard Lean axioms:
1. Containment $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R}) \le W^k(\mathbb{R})$ ($k \ge 1$) and
   faithful embeddings into $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}(\mathbb{R})$, yielding a
   faithful embedding of $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ into $\mathrm{QI}([0, \infty))$.
2. Disjointness of the image of $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ from the normal
   sublinear-growth subgroup $H \trianglelefteq \mathrm{QI}([0, \infty))$, yielding injective
   embeddings of $H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ into
   $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}(\mathbb{R})$.

## Main declarations

- `periodicLiftDiffeoSubgroup`, `diffZToQIReal`, `diffZToQIPos`, `diffZToQIPos_approx`,
  `injective_diffZToQIPos`, `injective_diffZToQIReal`, `corollary_2_4`: embeddings of
  $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ into $\mathrm{QI}([0, \infty))$ and
  $\mathrm{QI}(\mathbb{R})$.
- `diffeoTranslate`, `psl2CoverToDiffZ`, `psl2CoverToQIPos`, `injective_psl2CoverToQIPos`,
  `psl2CoverToDiffZ_translate`: smooth translation lifts and faithful embedding of
  $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ into $\mathrm{QI}([0, \infty))$.
- `disjoint_diffZToQIPos_range_sublinearQISubgroup`, `diffZConjSublinearAut`,
  `diffZSemidirectToQIPos`, `injective_diffZSemidirectToQIPos`, `diffZSemidirectToQIReal`,
  `injective_diffZSemidirectToQIReal`, `lemma_2_5`: embeddings of
  $H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ into $\mathrm{QI}([0, \infty))$ and
  $\mathrm{QI}(\mathbb{R})$.

## Source correspondence

- `main.tex`, Section 2.1:
  - Corollary 2.4 (`\label{corsar}`, lines 242–260): `periodicLiftDiffeoSubgroup`, `diffZToQIReal`,
    `diffZToQIPos`, `injective_diffZToQIPos`, `injective_diffZToQIReal`, `corollary_2_4`,
    `psl2CoverToDiffZ`, `psl2CoverToQIPos`, `injective_psl2CoverToQIPos`.
  - Lemma 2.5 (lines 262–281): `disjoint_diffZToQIPos_range_sublinearQISubgroup`,
    `diffZConjSublinearAut`, `diffZSemidirectToQIPos`, `diffZSemidirectToQIReal`, `lemma_2_5`.

-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold NNReal

namespace Papers.arxiv_2202_04911

/-! ### Periodic-Lift Subgroup $\mathrm{Diff}_{\mathbb{Z}}(\mathbb{R})$ -/

section PeriodicLiftDiffeo

/-- The subgroup $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R}) \le \mathrm{Diff}^k(\mathbb{R})$ of
$C^k$ diffeomorphisms commuting with unit translation: $f(x + 1) = f(x) + 1$ for all
$x \in \mathbb{R}$. -/
def periodicLiftDiffeoSubgroup (k : ℕ∞ω) : Subgroup (ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) where
  carrier := {f | ∀ x : ℝ, f (x + 1) = f x + 1}
  one_mem' _ := rfl
  mul_mem' {f g} hf hg x := by change f (g (x + 1)) = f (g x) + 1; rw [hg x, hf (g x)]
  inv_mem' {f} hf y := f.injective (by
    change f (f.symm (y + 1)) = f (f.symm y + 1)
    rw [hf (f.symm y), f.apply_symm_apply, f.apply_symm_apply])

/-- Definitional unfolding of `periodicLiftDiffeoSubgroup`. -/
theorem periodicLiftDiffeoSubgroup_def (k : ℕ∞ω) :
    (periodicLiftDiffeoSubgroup k : Set (ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)) =
      {f | ∀ x : ℝ, f (x + 1) = f x + 1} := by
  rfl

/-- Membership characterization for `periodicLiftDiffeoSubgroup`. -/
@[simp, grind =]
theorem mem_periodicLiftDiffeoSubgroup_iff {k : ℕ∞ω} {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} :
    f ∈ periodicLiftDiffeoSubgroup k ↔ ∀ x : ℝ, f (x + 1) = f x + 1 := by
  rfl

/-- Every $f \in \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ commutes with all integer translations:
$f(x + n) = f(x) + n$ for all $x \in \mathbb{R}$ and $n \in \mathbb{Z}$. -/
theorem periodicLiftDiffeoSubgroup_add_int {k : ℕ∞ω} (f : periodicLiftDiffeoSubgroup k)
    (x : ℝ) (n : ℤ) :
    (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (x + n) = (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢; rw [← add_assoc, f.2 (x + i), ih, add_assoc]
  | pred i ih =>
    have hsub : ∀ z : ℝ, (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (z - 1) =
        (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) z - 1 := fun z ↦ by
      have h1 := f.2 (z - 1); rw [sub_add_cancel] at h1; linarith
    push_cast at ih ⊢; rw [← add_sub_assoc, hsub (x + -(i : ℝ)), ih, add_sub_assoc]

/-- Every diffeomorphism in `periodicLiftDiffeoSubgroup k` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_of_mem_periodicLiftDiffeoSubgroup {k : ℕ∞ω} {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ}
    (hf : f ∈ periodicLiftDiffeoSubgroup k) : StrictMono f := by
  rcases f.toHomeomorph.continuous.strictMono_of_inj f.toHomeomorph.injective with hm | ha
  · exact hm
  · exfalso
    have hlt : f (0 + 1) < f 0 := ha (by norm_num : (0 : ℝ) < 0 + 1)
    linarith [hf 0]

private lemma bounded_of_continuous_periodic {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hper : ∀ x : ℝ, φ (x + 1) = φ x) : ∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M := by
  have hper_int : ∀ (x : ℝ) (n : ℤ), φ (x + n) = φ x := by
    intro x n; induction n using Int.induction_on with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [← add_assoc, hper, ih]
    | pred i ih =>
      push_cast at ih ⊢; rw [← add_sub_assoc]
      have h1 := hper (x + -(i : ℝ) - 1); rw [sub_add_cancel] at h1; rw [← h1, ih]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨M, fun x ↦ ?_⟩
  rw [← Int.fract_add_floor x, hper_int]
  simpa only [Real.norm_eq_abs] using hM (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Every $C^k$ diffeomorphism ($k \ge 1$) commuting with unit translation lies in
`boundedDerivDistSubgroup hk`. -/
theorem periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup {k : ℕ∞ω} (hk : 1 ≤ k) :
    periodicLiftDiffeoSubgroup k ≤ boundedDerivDistSubgroup hk := by
  intro f hf
  have hderiv_periodic : ∀ {g : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ}, g ∈ periodicLiftDiffeoSubgroup k →
      ∃ M : ℝ, ∀ x : ℝ, |deriv (g : ℝ → ℝ) x| ≤ M := by
    intro g hg
    have hcd : ContDiff ℝ 1 (g : ℝ → ℝ) := g.contDiff.of_le hk
    refine bounded_of_continuous_periodic (hcd.continuous_deriv le_rfl) fun x ↦ ?_
    have hd1 : HasDerivAt ((g : ℝ → ℝ) ∘ fun t : ℝ ↦ t + 1)
        (deriv (g : ℝ → ℝ) (x + 1) * 1) x :=
      ((hcd.differentiable (by simp) (x + 1)).hasDerivAt).comp x
        ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (g : ℝ → ℝ) t + 1) (deriv (g : ℝ → ℝ) x) x := by
      simpa using ((hcd.differentiable (by simp) x).hasDerivAt).add_const 1
    have hfun : ((g : ℝ → ℝ) ∘ fun t : ℝ ↦ t + 1) = fun t : ℝ ↦ (g : ℝ → ℝ) t + 1 :=
      funext hg
    rw [hfun] at hd1
    exact hd1.unique hd2
  obtain ⟨B, hB⟩ := bounded_of_continuous_periodic (f.continuous.sub continuous_id) fun x ↦ by
    change f (x + 1) - (x + 1) = f x - x; rw [hf x]; ring
  rw [mem_boundedDerivDistSubgroup_iff]
  exact ⟨⟨B, fun x ↦ by simpa [Real.dist_eq] using hB x⟩,
    hderiv_periodic hf, hderiv_periodic ((periodicLiftDiffeoSubgroup k).inv_mem hf)⟩

/-- Group homomorphism $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R}) \to^* \mathrm{QI}(\mathbb{R})$
($k \ge 1$) obtained by restricting `boundedDerivDistToQIReal hk`. -/
noncomputable def diffZToQIReal {k : ℕ∞ω} (hk : 1 ≤ k) :
    periodicLiftDiffeoSubgroup k →* Metric.QuasiIsometryGroup ℝ :=
  (boundedDerivDistToQIReal hk).comp
    (Subgroup.inclusion (periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk))

/-- Definitional unfolding of `diffZToQIReal`. -/
theorem diffZToQIReal_def {k : ℕ∞ω} (hk : 1 ≤ k) (f : periodicLiftDiffeoSubgroup k) :
    diffZToQIReal hk f = boundedDerivDistToQIReal hk
      ⟨f.1, periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk f.2⟩ := by
  rfl

/-- Every element in the image of `diffZToQIReal` is orientation-preserving. -/
theorem diffZToQIReal_mem_orientationPreservingQI {k : ℕ∞ω} (hk : 1 ≤ k)
    (f : periodicLiftDiffeoSubgroup k) :
    diffZToQIReal hk f ∈ orientationPreservingQI := by
  obtain ⟨K, hK, hspec⟩ := boundedDerivDistToQIReal_spec hk
    ⟨f.1, periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk f.2⟩
  rw [diffZToQIReal_def, hspec, mem_orientationPreservingQI_ofBiLipschitzHomeomorph hK]
  exact fun _ _ hxy ↦ strictMono_expPiecewiseHomeo
    (strictMono_of_mem_periodicLiftDiffeoSubgroup f.2 (strictMono_expPiecewiseHomeo_symm hxy))

/-- Group homomorphism $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R}) \to^* \mathrm{QI}([0, \infty))$
($k \ge 1$) projecting `diffZToQIReal` onto the positive half-line factor of
$\mathrm{QI}^+(\mathbb{R})$. -/
noncomputable def diffZToQIPos {k : ℕ∞ω} (hk : 1 ≤ k) :
    periodicLiftDiffeoSubgroup k →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  ((MonoidHom.fst (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
      (Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ)))).comp
    orientationPreservingQIMulEquivProd.toMonoidHom).comp
    ((diffZToQIReal hk).codRestrict orientationPreservingQI
      (diffZToQIReal_mem_orientationPreservingQI hk))

/-- Definitional unfolding of `diffZToQIPos`. -/
theorem diffZToQIPos_def {k : ℕ∞ω} (hk : 1 ≤ k) (f : periodicLiftDiffeoSubgroup k) :
    diffZToQIPos hk f = (orientationPreservingQIMulEquivProd
      ⟨diffZToQIReal hk f, diffZToQIReal_mem_orientationPreservingQI hk f⟩).1 := by
  rfl

/-- Asymptotic formula for `diffZToQIPos`: any representative $f_a$ of `diffZToQIPos hk f` lies
within bounded distance on $[e, \infty)$ of $x \mapsto \exp(f(\ln x))$. -/
theorem diffZToQIPos_approx {k : ℕ∞ω} (hk : 1 ≤ k) (f : periodicLiftDiffeoSubgroup k)
    (fa : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)))
    (hfa : Metric.QuasiIsometryGroup.mk fa = diffZToQIPos hk f) :
    ∃ B : ℝ, ∀ (x : ℝ) (hx : Real.exp 1 ≤ x),
      |(fa ⟨x, (Real.exp_pos 1).le.trans hx⟩ : ℝ) -
        Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x))| ≤ B := by
  let q : orientationPreservingQI :=
    ⟨diffZToQIReal hk f, diffZToQIReal_mem_orientationPreservingQI hk f⟩
  set p := orientationPreservingQIMulEquivProd q
  have hp1 : p.1 = Metric.QuasiIsometryGroup.mk fa := hfa.symm
  obtain ⟨fb, hfb⟩ := Metric.QuasiIsometryGroup.exists_rep p.2
  have hsymm : (orientationPreservingQIMulEquivProd.symm p : Metric.QuasiIsometryGroup ℝ) =
      diffZToQIReal hk f :=
    congrArg Subtype.val (orientationPreservingQIMulEquivProd.symm_apply_apply q)
  rw [orientationPreservingQIMulEquivProd_symm_apply, hp1, ← hfb, extPosHom_mk, extNegHom_mk,
    Metric.QuasiIsometryGroup.mk_mul_mk] at hsymm
  obtain ⟨_, _, hspec⟩ := boundedDerivDistToQIReal_spec hk
    ⟨f.1, periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk f.2⟩
  rw [diffZToQIReal_def, hspec, Metric.QuasiIsometryGroup.mk_eq_iff] at hsymm
  obtain ⟨B₁, hB₁⟩ := hsymm
  have hmem := periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk f.2
  rw [mem_boundedDerivDistSubgroup_iff] at hmem
  obtain ⟨⟨B₀_raw, hB₀_raw⟩, _, _⟩ := hmem
  set B₀ : ℝ := max B₀_raw 0
  have hB₀ : ∀ u : ℝ, |(f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) u - u| ≤ B₀ := fun u ↦
    (by simpa [Real.dist_eq] using hB₀_raw u : |(f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) u - u| ≤ B₀_raw).trans
      (le_max_left _ 0)
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ 0
  refine ⟨B₁ + 2 * Real.exp (1 + B₀), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx_nn : 0 ≤ x := hx_pos.le
  have h1x := hB₁ x
  have hext : extPosSelf fa (extNegSelf fb x) = (fa ⟨x, hx_nn⟩ : ℝ) := by
    rw [extNegSelf_apply, extPosSelf_apply]
    split_ifs
    · exfalso; linarith
    · exfalso; linarith
    · exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (fa z : ℝ)) (Subtype.ext (max_eq_left hx_nn))
  rw [Metric.SelfQuasiIsometry.comp_apply, hext, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply]
    at h1x
  change |(fa ⟨x, hx_nn⟩ : ℝ) -
    expPiecewiseHomeo ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (expPiecewiseHomeo.symm x))| ≤ B₁ at h1x
  rw [expPiecewiseHomeo_symm_of_exp_one_le hx] at h1x
  set z : ℝ := (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x)
  have htail : |expPiecewiseHomeo z - Real.exp z| ≤ 2 * Real.exp (1 + B₀) := by
    by_cases hz1 : 1 ≤ z
    · rw [expPiecewiseHomeo_of_one_le hz1, sub_self, abs_zero]; positivity
    · push Not at hz1
      have hlog1 : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
      have hz_lo : -(1 + B₀) ≤ z := by linarith [(abs_sub_le_iff.mp (hB₀ (Real.log x))).2]
      have hz_hi : z ≤ 1 + B₀ := by linarith
      have hh_hi : expPiecewiseHomeo z ≤ Real.exp (1 + B₀) :=
        (strictMono_expPiecewiseHomeo.monotone hz_hi).trans
          (expPiecewiseHomeo_of_one_le (by linarith)).le
      have hh_lo : -Real.exp (1 + B₀) ≤ expPiecewiseHomeo z := by
        calc -Real.exp (1 + B₀) = expPiecewiseHomeo (-(1 + B₀)) := by
              rw [expPiecewiseHomeo_neg, expPiecewiseHomeo_of_one_le (by linarith)]
          _ ≤ expPiecewiseHomeo z := strictMono_expPiecewiseHomeo.monotone hz_lo
      have habs_h : |expPiecewiseHomeo z| ≤ Real.exp (1 + B₀) := abs_le.mpr ⟨hh_lo, hh_hi⟩
      have habs_e : |Real.exp z| ≤ Real.exp (1 + B₀) := by
        rw [abs_of_pos (Real.exp_pos z)]; exact Real.exp_le_exp.mpr hz_hi
      linarith [abs_sub (expPiecewiseHomeo z) (Real.exp z)]
  have htri := abs_add_le ((fa ⟨x, hx_nn⟩ : ℝ) - expPiecewiseHomeo z)
    (expPiecewiseHomeo z - Real.exp z)
  rw [sub_add_sub_cancel] at htri; linarith

/-- The homomorphism `diffZToQIPos hk` embedding $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ into
$\mathrm{QI}([0, \infty))$ ($k \ge 1$) is injective. -/
theorem injective_diffZToQIPos {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective (diffZToQIPos hk) := by
  rw [injective_iff_map_eq_one]
  intro f hf1
  obtain ⟨B, hB⟩ := diffZToQIPos_approx hk f (Metric.SelfQuasiIsometry.id (Set.Ici (0 : ℝ)))
    (Metric.QuasiIsometryGroup.one_eq_mk_id.symm.trans hf1.symm)
  ext x₀
  change (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x₀ = x₀
  by_contra hne
  set c : ℝ := |Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x₀) - Real.exp x₀|
  have hc_pos : 0 < c := abs_pos.mpr (sub_ne_zero.mpr (Real.exp_injective.ne hne))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 - x₀) (|B| / c))
  have hx_n : 1 ≤ x₀ + (n : ℝ) := by linarith [le_max_left (1 - x₀) (|B| / c)]
  have hB_n : |B| < c * Real.exp (n : ℝ) := by
    have hmul : |B| < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    have hexp_n : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
    nlinarith
  set y : ℝ := Real.exp (x₀ + (n : ℝ))
  have hBy := hB y (Real.exp_le_exp.mpr hx_n)
  rw [Metric.SelfQuasiIsometry.id_apply] at hBy
  change |y - Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log y))| ≤ B at hBy
  have hf_add : (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log y) =
      (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x₀ + (n : ℝ) := by
    dsimp only [y]; rw [Real.log_exp]; simpa using periodicLiftDiffeoSubgroup_add_int f x₀ (n : ℤ)
  have hdiff_eq : |y - Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log y))| =
      c * Real.exp (n : ℝ) := by
    rw [abs_sub_comm, hf_add]; dsimp only [y, c]
    rw [Real.exp_add, Real.exp_add, ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hdiff_eq] at hBy; linarith [le_abs_self B]

/-- The homomorphism `diffZToQIReal hk` embedding $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ into
$\mathrm{QI}(\mathbb{R})$ ($k \ge 1$) is injective. -/
theorem injective_diffZToQIReal {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective (diffZToQIReal hk) := fun _ _ h12 ↦
  injective_diffZToQIPos hk (congrArg
    (fun q : orientationPreservingQI ↦ (orientationPreservingQIMulEquivProd q).1)
    (Subtype.ext h12))

/-- $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) is contained in $W^k(\mathbb{R})$ and
embeds faithfully into both $\mathrm{QI}([0, \infty))$ and $\mathrm{QI}(\mathbb{R})$. -/
theorem corollary_2_4 {k : ℕ∞ω} (hk : 1 ≤ k) :
    periodicLiftDiffeoSubgroup k ≤ boundedDerivDistSubgroup hk ∧
      Function.Injective (diffZToQIPos hk) ∧
      Function.Injective (diffZToQIReal hk) :=
  ⟨periodicLiftDiffeoSubgroup_le_boundedDerivDistSubgroup hk,
    injective_diffZToQIPos hk, injective_diffZToQIReal hk⟩

/-- Rigid translation $x \mapsto x + a$ as an element of `periodicLiftDiffeoSubgroup k`. -/
noncomputable def diffeoTranslate (k : ℕ∞ω) (a : ℝ) : periodicLiftDiffeoSubgroup k :=
  ⟨{ toFun := fun x ↦ x + a
     invFun := fun x ↦ x - a
     left_inv := fun x ↦ by ring
     right_inv := fun x ↦ by ring
     contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
     contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff },
   fun x ↦ by change (x + 1) + a = (x + a) + 1; ring⟩

/-- Pointwise evaluation of `diffeoTranslate`. -/
@[simp, grind =]
theorem diffeoTranslate_apply (k : ℕ∞ω) (a x : ℝ) :
    (diffeoTranslate k a : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x = x + a := by
  rfl

/-- `diffeoTranslate` at $0$ is the identity element. -/
@[simp]
theorem diffeoTranslate_zero (k : ℕ∞ω) : diffeoTranslate k 0 = 1 := by ext x; simp

/-- `diffeoTranslate` converts addition in $\mathbb{R}$ to multiplication in
`periodicLiftDiffeoSubgroup k`. -/
theorem diffeoTranslate_add (k : ℕ∞ω) (a b : ℝ) :
    diffeoTranslate k (a + b) = diffeoTranslate k a * diffeoTranslate k b := by
  ext x; simp [add_assoc, add_comm b a]

/-- Canonical faithful smooth embedding $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \to^*
\mathrm{Diff}_{\mathbb{Z}}^\infty(\mathbb{R})$. -/
noncomputable def psl2CoverToDiffZ :
    Dynamics.UniversalCoverPSL2 →* periodicLiftDiffeoSubgroup ∞ :=
  Dynamics.UniversalCoverPSL2.toDiffeomorphHom.codRestrict (periodicLiftDiffeoSubgroup ∞)
    fun γ x ↦ Dynamics.UniversalCoverPSL2.toDiffeomorphHom_add_one γ x

/-- Pointwise evaluation of `psl2CoverToDiffZ`. -/
@[simp, grind =]
theorem psl2CoverToDiffZ_apply (γ : Dynamics.UniversalCoverPSL2) (x : ℝ) :
    (psl2CoverToDiffZ γ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x =
      ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) x := by
  rfl

/-- `psl2CoverToDiffZ` is injective. -/
theorem injective_psl2CoverToDiffZ : Function.Injective psl2CoverToDiffZ :=
  fun _ _ h ↦ Dynamics.UniversalCoverPSL2.injective_toDiffeomorphHom (congrArg Subtype.val h)

/-- Canonical faithful group homomorphism embedding $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ into
$\mathrm{QI}([0, \infty))$. -/
noncomputable def psl2CoverToQIPos :
    Dynamics.UniversalCoverPSL2 →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  (diffZToQIPos (by simp : (1 : ℕ∞ω) ≤ ∞)).comp psl2CoverToDiffZ

/-- Definitional unfolding of `psl2CoverToQIPos`. -/
theorem psl2CoverToQIPos_def (γ : Dynamics.UniversalCoverPSL2) :
    psl2CoverToQIPos γ = diffZToQIPos (by simp : (1 : ℕ∞ω) ≤ ∞) (psl2CoverToDiffZ γ) := by
  rfl

/-- `psl2CoverToQIPos` is injective. -/
theorem injective_psl2CoverToQIPos : Function.Injective psl2CoverToQIPos := by
  change Function.Injective (diffZToQIPos (by simp : (1 : ℕ∞ω) ≤ ∞) ∘ psl2CoverToDiffZ)
  exact (injective_diffZToQIPos _).comp injective_psl2CoverToDiffZ

/-- `psl2CoverToDiffZ` maps the one-parameter translation `UniversalCoverPSL2.translate` to
`diffeoTranslate ∞`. -/
@[simp]
theorem psl2CoverToDiffZ_translate (a : ℝ) :
    psl2CoverToDiffZ (Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd a)) =
      diffeoTranslate ∞ a := by
  ext x; simp [add_comm]

end PeriodicLiftDiffeo

/-! ### Semidirect Product $H \rtimes \mathrm{Diff}_{\mathbb{Z}}(\mathbb{R})$ -/

section DiffZSemidirect

/-- An element $f \in \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) maps into the
sublinear-growth subgroup $H \le \mathrm{QI}([0, \infty))$ under `diffZToQIPos` if and only if
$f = 1$. -/
@[simp]
theorem diffZToQIPos_mem_sublinearQISubgroup_iff {k : ℕ∞ω} (hk : 1 ≤ k)
    (f : periodicLiftDiffeoSubgroup k) :
    diffZToQIPos hk f ∈ sublinearQISubgroup ↔ f = 1 := by
  refine ⟨fun hmem ↦ ?_, fun hf ↦ by rw [hf, map_one]; exact sublinearQISubgroup.one_mem⟩
  obtain ⟨fa, hfa⟩ := Metric.QuasiIsometryGroup.exists_rep (diffZToQIPos hk f)
  have htend_fa : Tendsto (fun x : ℝ ↦
      ((fa ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x) atTop (𝓝 0) :=
    mem_sublinearQISubgroup_mk_iff.mp (hfa.symm ▸ hmem)
  obtain ⟨B, hB⟩ := diffZToQIPos_approx hk f fa hfa
  have hdiff_tend : Tendsto (fun x : ℝ ↦
      ((Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x)) - x) / x) -
        (((fa ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := |B|)).div_atTop tendsto_id))
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hsub_eq : (fa ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) =
        (fa ⟨x, hx_pos.le⟩ : ℝ) :=
      congrArg (fun z : Set.Ici (0 : ℝ) ↦ (fa z : ℝ)) (Subtype.ext (max_eq_left hx_pos.le))
    have hrew : (Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x)) - x) / x -
        (((fa ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x) =
        (Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x)) - (fa ⟨x, hx_pos.le⟩ : ℝ)) / x := by
      rw [hsub_eq]; field_simp [hx_pos.ne']; ring
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hx_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_right ((hB x hx).trans (le_abs_self B)) hx_pos.le
  have htend_exp : Tendsto (fun x : ℝ ↦
      (Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log x)) - x) / x) atTop (𝓝 0) := by
    simpa using htend_fa.add hdiff_tend
  ext y
  change (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y = y
  have hseq_zero : Tendsto (fun n : ℕ ↦
      (Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log (Real.exp (y + (n : ℝ))))) -
        Real.exp (y + (n : ℝ))) / Real.exp (y + (n : ℝ))) atTop (𝓝 0) :=
    htend_exp.comp (Real.tendsto_exp_atTop.comp
      (Filter.tendsto_atTop_add_const_left atTop y tendsto_natCast_atTop_atTop))
  have hconst : (fun n : ℕ ↦
      (Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (Real.log (Real.exp (y + (n : ℝ))))) -
        Real.exp (y + (n : ℝ))) / Real.exp (y + (n : ℝ))) =
      fun _ : ℕ ↦ Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y - y) - 1 := by
    ext n; rw [Real.log_exp]
    have hf_add : (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (y + (n : ℝ)) =
        (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y + (n : ℝ) := by
      simpa using periodicLiftDiffeoSubgroup_add_int f y (n : ℤ)
    rw [hf_add, show Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y + (n : ℝ)) =
      Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y - y) * Real.exp (y + (n : ℝ)) by
        rw [← Real.exp_add]; ring_nf]
    field_simp [(Real.exp_pos (y + (n : ℝ))).ne']
  rw [hconst] at hseq_zero
  have heq0 : Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y - y) - 1 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hseq_zero
  have hexp1 : Real.exp ((f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) y - y) = Real.exp 0 := by
    rw [Real.exp_zero]; linarith
  linarith [Real.exp_injective hexp1]

/-- The image of $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) in
$\mathrm{QI}([0, \infty))$ intersects the normal subgroup `sublinearQISubgroup` trivially. -/
theorem disjoint_diffZToQIPos_range_sublinearQISubgroup {k : ℕ∞ω} (hk : 1 ≤ k) :
    Disjoint (diffZToQIPos hk).range sublinearQISubgroup := by
  rw [Subgroup.disjoint_def]
  rintro q ⟨f, rfl⟩ hq
  rw [(diffZToQIPos_mem_sublinearQISubgroup_iff hk f).mp hq, map_one]

/-- Conjugation action of `periodicLiftDiffeoSubgroup k` ($k \ge 1$) on the normal subgroup
`sublinearQISubgroup` via `diffZToQIPos hk`. -/
noncomputable def diffZConjSublinearAut {k : ℕ∞ω} (hk : 1 ≤ k) :
    periodicLiftDiffeoSubgroup k →* MulAut sublinearQISubgroup :=
  MulAut.conjNormal.comp (diffZToQIPos hk)

/-- Definitional unfolding of `diffZConjSublinearAut`. -/
theorem diffZConjSublinearAut_def {k : ℕ∞ω} (hk : 1 ≤ k) :
    diffZConjSublinearAut hk = MulAut.conjNormal.comp (diffZToQIPos hk) := by
  rfl

/-- Coercion evaluation of `diffZConjSublinearAut`. -/
@[simp, grind =]
theorem coe_diffZConjSublinearAut_apply {k : ℕ∞ω} (hk : 1 ≤ k)
    (f : periodicLiftDiffeoSubgroup k) (h : sublinearQISubgroup) :
    (diffZConjSublinearAut hk f h : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) =
      diffZToQIPos hk f * (h : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) *
        (diffZToQIPos hk f)⁻¹ := by
  rfl

/-- Canonical group homomorphism from the semidirect product
$H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) into
$\mathrm{QI}([0, \infty))$. -/
noncomputable def diffZSemidirectToQIPos {k : ℕ∞ω} (hk : 1 ≤ k) :
    (sublinearQISubgroup ⋊[diffZConjSublinearAut hk] periodicLiftDiffeoSubgroup k) →*
      Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  SemidirectProduct.lift sublinearQISubgroup.subtype (diffZToQIPos hk) fun _ ↦ by ext _; rfl

/-- Evaluation of `diffZSemidirectToQIPos` on the normal factor `sublinearQISubgroup`. -/
@[simp, grind =]
theorem diffZSemidirectToQIPos_inl {k : ℕ∞ω} (hk : 1 ≤ k) (h : sublinearQISubgroup) :
    diffZSemidirectToQIPos hk (SemidirectProduct.inl h) = h :=
  SemidirectProduct.lift_inl _ _ _ h

/-- Evaluation of `diffZSemidirectToQIPos` on the quotient factor
`periodicLiftDiffeoSubgroup k`. -/
@[simp, grind =]
theorem diffZSemidirectToQIPos_inr {k : ℕ∞ω} (hk : 1 ≤ k) (f : periodicLiftDiffeoSubgroup k) :
    diffZSemidirectToQIPos hk (SemidirectProduct.inr f) = diffZToQIPos hk f :=
  SemidirectProduct.lift_inr _ _ _ f

/-- The semidirect-product homomorphism `diffZSemidirectToQIPos hk` into
$\mathrm{QI}([0, \infty))$ ($k \ge 1$) is injective. -/
theorem injective_diffZSemidirectToQIPos {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective (diffZSemidirectToQIPos hk) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmul : (x.left : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) *
      diffZToQIPos hk x.right = 1 := hx
  have hmem : diffZToQIPos hk x.right ∈ sublinearQISubgroup := by
    rw [eq_inv_of_mul_eq_one_right hmul]; exact sublinearQISubgroup.inv_mem x.left.2
  have hr : x.right = 1 := (diffZToQIPos_mem_sublinearQISubgroup_iff hk x.right).mp hmem
  have hl : x.left = 1 := by rw [hr, map_one, mul_one] at hmul; exact Subtype.ext hmul
  exact SemidirectProduct.ext hl hr

/-- Canonical group homomorphism from the semidirect product
$H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ ($k \ge 1$) into $\mathrm{QI}(\mathbb{R})$,
obtained by composing `diffZSemidirectToQIPos hk` with `extPosHom`. -/
noncomputable def diffZSemidirectToQIReal {k : ℕ∞ω} (hk : 1 ≤ k) :
    (sublinearQISubgroup ⋊[diffZConjSublinearAut hk] periodicLiftDiffeoSubgroup k) →*
      Metric.QuasiIsometryGroup ℝ :=
  extPosHom.comp (diffZSemidirectToQIPos hk)

/-- Definitional unfolding of `diffZSemidirectToQIReal`. -/
theorem diffZSemidirectToQIReal_def {k : ℕ∞ω} (hk : 1 ≤ k) :
    diffZSemidirectToQIReal hk = extPosHom.comp (diffZSemidirectToQIPos hk) := by
  rfl

/-- The semidirect-product homomorphism `diffZSemidirectToQIReal hk` into $\mathrm{QI}(\mathbb{R})$
($k \ge 1$) is injective. -/
theorem injective_diffZSemidirectToQIReal {k : ℕ∞ω} (hk : 1 ≤ k) :
    Function.Injective (diffZSemidirectToQIReal hk) :=
  injective_extPosHom.comp (injective_diffZSemidirectToQIPos hk)

/-- For every $k \ge 1$, the image of $\mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ in
$\mathrm{QI}([0, \infty))$ intersects $H$ trivially, and the semidirect product
$H \rtimes \mathrm{Diff}_{\mathbb{Z}}^k(\mathbb{R})$ embeds faithfully into both
$\mathrm{QI}([0, \infty))$ and $\mathrm{QI}(\mathbb{R})$. -/
theorem lemma_2_5 {k : ℕ∞ω} (hk : 1 ≤ k) :
    Disjoint (diffZToQIPos hk).range sublinearQISubgroup ∧
      Function.Injective (diffZSemidirectToQIPos hk) ∧
      Function.Injective (diffZSemidirectToQIReal hk) :=
  ⟨disjoint_diffZToQIPos_range_sublinearQISubgroup hk,
    injective_diffZSemidirectToQIPos hk,
    injective_diffZSemidirectToQIReal hk⟩

end DiffZSemidirect

end Papers.arxiv_2202_04911

end
