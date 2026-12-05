module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Perturbation Composition Operators and Unconditional $C^0$/$C^1$ Bounds

Algebraic and low-order analytic machinery for finite compositions of perturbations of the
identity $\mathrm{id}_\Omega + f_j$ on compact subsets $\Omega \subseteq E$ of a real normed space
$E$, following Section 4 of Celledoni, Glöckner, Riseth, and Schmeding (`arXiv:2207.11141v2`):

* Exponential inequalities (`prod_one_add_le_exp_sum`, `exp_sub_one_le_mul_exp`) and bounded
  linear operator product chains (`compPerturbCLM`, `compPerturbCLMFin`, `norm_prod_id_add_le`,
  `norm_prod_id_add_sub_id_chain`) for $(\mathrm{id}_E + \alpha_L) \circ \cdots \circ
  (\mathrm{id}_E + \alpha_1)$.
* Perturbation composition `compPerturb` ($f * g = (\mathrm{id}_\Omega + f) \circ
  (\mathrm{id}_\Omega + g) - \mathrm{id}_\Omega$) and finite iteration `compPerturbFin`
  ($f_L * \cdots * f_1$), with exact displacement formulas under `CompactDiffeomorph.kappa` and
  closure of $\kappa(\mathrm{Diff}_\partial^{C^m}(\Omega))$.
* Optimal Lipschitz constant `lipConst` on `CompactContDiffMap m Ω F`, identification
  `lipConst = derivNorm 1` on compact convex bodies, and unconditional $k = 0$ and $k = 1$
  composition inequality chains (Remark 4.4 and the $k \in \{0, 1\}$ cases of Proposition 4.1).

## Main declarations

* `Papers.arxiv_2207_11141.prod_one_add_le_exp_sum`,
  `Papers.arxiv_2207_11141.exp_sub_one_le_mul_exp`,
  `Papers.arxiv_2207_11141.compPerturbCLM`, `Papers.arxiv_2207_11141.compPerturbCLMFin`,
  `Papers.arxiv_2207_11141.norm_prod_id_add_le`,
  `Papers.arxiv_2207_11141.norm_prod_id_add_sub_id_chain`.
* `Papers.arxiv_2207_11141.compPerturb`, `Papers.arxiv_2207_11141.compPerturbFin`,
  `Papers.arxiv_2207_11141.id_add_compPerturbFin_eq_fold`,
  `Papers.arxiv_2207_11141.compPerturbFin_apply_eq_fold_sub_id`,
  `Papers.arxiv_2207_11141.kappa_mul_eq_compPerturb`,
  `Papers.arxiv_2207_11141.kappa_prod_eq_compPerturbFin`,
  `Papers.arxiv_2207_11141.diffeomorph_prod_apply_eq_id_add_compPerturbFin`,
  `Papers.arxiv_2207_11141.compPerturbFin_mem_kappa_boundaryFixing`.
* `Papers.arxiv_2207_11141.lipConst`, `Papers.arxiv_2207_11141.lipConst_eq_derivNorm_one`,
  `Papers.arxiv_2207_11141.lipschitzOnWith_iff_lipConst_le`,
  `Papers.arxiv_2207_11141.ckNorm_zero_compPerturbFin_le`,
  `Papers.arxiv_2207_11141.derivNorm_one_compPerturbFin_chain`,
  `Papers.arxiv_2207_11141.lipConst_compPerturbFin_chain`,
  `Papers.arxiv_2207_11141.ckNorm_one_compPerturbFin_chain`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, ):
  * Remark 4.4 (, , –,
    eqs. (4.4)–(4.8), lines 712–745): `lipConst`, `lipConst_eq_derivNorm_one`,
    `lipschitzOnWith_iff_lipConst_le`, `ckNorm_zero_compPerturbFin_le`,
    `lipConst_compPerturbFin_chain`.
  * Section 4 preliminaries (, , ,
    –, eqs. (4.9)–(4.15), lines 753–857):
    `prod_one_add_le_exp_sum`, `exp_sub_one_le_mul_exp`, `compPerturbCLM`, `compPerturbCLMFin`,
    `norm_prod_id_add_le`, `norm_prod_id_add_sub_id_chain`.
  * Proof of Proposition 4.1 for $k \in \{0, 1\}$ (, eq. (4.16), lines 859–918):
    `compPerturb`, `compPerturbFin`, `kappa_mul_eq_compPerturb`, `kappa_prod_eq_compPerturbFin`,
    `derivNorm_zero_compPerturbFin_le`, `derivNorm_one_compPerturbFin_chain`,
    `ckNorm_one_compPerturbFin_chain`.

## Formalization notes

None.
-/

public noncomputable section

open Set Function LocallyConvex LocallyConvex.CompactContDiffMap LocallyConvex.CompactDiffeomorph
open scoped ContDiff NNReal

namespace Papers.arxiv_2207_11141

/-! ### 1. Exponential and Bounded-Operator Perturbation Chains -/

section ExpAndOperatorChains

/-- For nonnegative reals `x i` (`i ∈ s`), `∏ i ∈ s, (1 + x i) ≤ exp (∑ i ∈ s, x i)`
(`main.tex`, eq. (4.10) , lines 814–816). -/
theorem prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  refine (Finset.prod_le_prod₀ (fun i hi ↦ add_nonneg zero_le_one (hx i hi))
    fun i _ ↦ (add_comm 1 (x i)).le.trans (Real.add_one_le_exp (x i))).trans ?_
  rw [Real.exp_sum]

/-- Mean-value exponential inequality `exp x - 1 ≤ exp x * x` for `x ≥ 0`
(`main.tex`, eq. (4.11) , lines 820–822). -/
theorem exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : Real.exp x - 1 ≤ Real.exp x * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope Real.exp hx_pos
      Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
    rw [Real.deriv_exp, Real.exp_zero, sub_zero, eq_div_iff hx_pos.ne'] at hξ_eq
    rw [← hξ_eq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hξ_mem.2.le) hx_pos.le

private lemma sum_le_prod_one_add_sub_one {L : ℕ} (a : Fin L → ℝ) (ha : ∀ j : Fin L, 0 ≤ a j) :
    ∑ j : Fin L, a j ≤ (∏ j : Fin L, (1 + a j)) - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hge1 : 1 ≤ ∏ j : Fin L, (1 + a j.castSucc) :=
      Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right (ha j.castSucc)
    have hih := ih (fun j ↦ a j.castSucc) (fun j ↦ ha j.castSucc)
    have hmul : a (Fin.last L) ≤ (∏ j : Fin L, (1 + a j.castSucc)) * a (Fin.last L) :=
      le_mul_of_one_le_left (ha (Fin.last L)) hge1
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]; linarith

private lemma prod_sub_one_exp_chain {L : ℕ} (a : Fin L → ℝ) (ha : ∀ j : Fin L, 0 ≤ a j) :
    (∏ j : Fin L, (1 + a j)) - 1 ≤ Real.exp (∑ j : Fin L, a j) - 1 ∧
      Real.exp (∑ j : Fin L, a j) - 1 ≤ Real.exp (∑ j : Fin L, a j) * ∑ j : Fin L, a j :=
  ⟨sub_le_sub_right (prod_one_add_le_exp_sum Finset.univ a fun j _ ↦ ha j) 1,
    exp_sub_one_le_mul_exp (Finset.sum_nonneg fun j _ ↦ ha j)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition `(id_E + α_1) ∘ ⋯ ∘ (id_E + α_L)` of bounded linear perturbations along a list. -/
def compPerturbCLM : List (E →L[ℝ] E) → (E →L[ℝ] E)
  | [] => ContinuousLinearMap.id ℝ E
  | α :: αs => (ContinuousLinearMap.id ℝ E + α).comp (compPerturbCLM αs)

@[simp, grind =]
theorem compPerturbCLM_nil :
    compPerturbCLM ([] : List (E →L[ℝ] E)) = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
theorem compPerturbCLM_cons (α : E →L[ℝ] E) (αs : List (E →L[ℝ] E)) :
    compPerturbCLM (α :: αs) = (ContinuousLinearMap.id ℝ E + α).comp (compPerturbCLM αs) := by rfl

/-- `compPerturbCLM αs` equals the monoid product of `αs.map (id_E + ·)` in `E →L[ℝ] E`. -/
theorem compPerturbCLM_eq_map_prod (αs : List (E →L[ℝ] E)) :
    compPerturbCLM αs = (αs.map fun α ↦ ContinuousLinearMap.id ℝ E + α).prod := by
  induction αs with
  | nil => rfl
  | cons α αs ih => rw [compPerturbCLM_cons, List.map_cons, List.prod_cons, ← ih]; rfl

/-- Operator-norm bound `‖compPerturbCLM αs‖ ≤ ∏ α ∈ αs, (1 + ‖α‖)`. -/
theorem norm_compPerturbCLM_le (αs : List (E →L[ℝ] E)) :
    ‖compPerturbCLM αs‖ ≤ (αs.map fun α ↦ 1 + ‖α‖).prod := by
  induction αs with
  | nil =>
    rw [compPerturbCLM_nil, List.map_nil, List.prod_nil]
    exact ContinuousLinearMap.norm_id_le
  | cons α αs ih =>
    rw [compPerturbCLM_cons, List.map_cons, List.prod_cons]
    have h1 : ‖ContinuousLinearMap.id ℝ E + α‖ ≤ 1 + ‖α‖ :=
      (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le le_rfl)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h1 ih (norm_nonneg _) (by positivity))

/-- Operator-norm bound `‖compPerturbCLM αs - id_E‖ ≤ ∏ α ∈ αs, (1 + ‖α‖) - 1`. -/
theorem norm_compPerturbCLM_sub_id_le (αs : List (E →L[ℝ] E)) :
    ‖compPerturbCLM αs - ContinuousLinearMap.id ℝ E‖ ≤ (αs.map fun α ↦ 1 + ‖α‖).prod - 1 := by
  induction αs with
  | nil => simp
  | cons α αs ih =>
    rw [compPerturbCLM_cons, List.map_cons, List.prod_cons]
    have hsplit : (ContinuousLinearMap.id ℝ E + α).comp (compPerturbCLM αs) -
        ContinuousLinearMap.id ℝ E =
        (compPerturbCLM αs - ContinuousLinearMap.id ℝ E) + α.comp (compPerturbCLM αs) := by
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, add_sub_right_comm]
    have hprod : ‖α.comp (compPerturbCLM αs)‖ ≤ ‖α‖ * (αs.map fun β ↦ 1 + ‖β‖).prod :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_compPerturbCLM_le αs) (norm_nonneg α))
    rw [hsplit]
    calc ‖(compPerturbCLM αs - ContinuousLinearMap.id ℝ E) + α.comp (compPerturbCLM αs)‖
        ≤ ‖compPerturbCLM αs - ContinuousLinearMap.id ℝ E‖ + ‖α.comp (compPerturbCLM αs)‖ :=
          norm_add_le _ _
      _ ≤ ((αs.map fun β ↦ 1 + ‖β‖).prod - 1) + ‖α‖ * (αs.map fun β ↦ 1 + ‖β‖).prod :=
          add_le_add ih hprod
      _ = (1 + ‖α‖) * (αs.map fun β ↦ 1 + ‖β‖).prod - 1 := by ring

/-- Iterated composition `(id_E + α_{L-1}) ∘ ⋯ ∘ (id_E + α_0)` of bounded operators on `Fin L`. -/
def compPerturbCLMFin : ∀ {L : ℕ}, (Fin L → E →L[ℝ] E) → (E →L[ℝ] E)
  | 0, _ => ContinuousLinearMap.id ℝ E
  | L + 1, α => (ContinuousLinearMap.id ℝ E + α (Fin.last L)).comp
      (compPerturbCLMFin fun j : Fin L ↦ α j.castSucc)

@[simp, grind =]
theorem compPerturbCLMFin_zero (α : Fin 0 → E →L[ℝ] E) :
    compPerturbCLMFin α = ContinuousLinearMap.id ℝ E := by rfl

@[simp, grind =]
theorem compPerturbCLMFin_succ {L : ℕ} (α : Fin (L + 1) → E →L[ℝ] E) :
    compPerturbCLMFin α = (ContinuousLinearMap.id ℝ E + α (Fin.last L)).comp
      (compPerturbCLMFin fun j : Fin L ↦ α j.castSucc) := by rfl

/-- `compPerturbCLMFin α` coincides with `compPerturbCLM (List.ofFn α).reverse`. -/
theorem compPerturbCLMFin_eq_compPerturbCLM {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    compPerturbCLMFin α = compPerturbCLM (List.ofFn α).reverse := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [compPerturbCLMFin_succ, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, compPerturbCLM_cons, ih]

/-- `compPerturbCLMFin α` equals the ordered operator product `(id_E + α_{L-1}) * ⋯ * (id_E + α_0)`.
-/
theorem compPerturbCLMFin_eq_reverse_prod {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    compPerturbCLMFin α =
      (List.ofFn fun j : Fin L ↦ ContinuousLinearMap.id ℝ E + α j).reverse.prod := by
  rw [compPerturbCLMFin_eq_compPerturbCLM, compPerturbCLM_eq_map_prod, List.map_reverse,
    List.map_ofFn]
  rfl

/-- Operator-norm bound `‖(id_E + α_{L-1}) ∘ ⋯ ∘ (id_E + α_0)‖ ≤ ∏ j, (1 + ‖α j‖)`
(`main.tex`, eq. (4.12) , lines 829–832). -/
theorem norm_prod_id_add_le {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    ‖compPerturbCLMFin α‖ ≤ ∏ j : Fin L, (1 + ‖α j‖) := by
  rw [compPerturbCLMFin_eq_compPerturbCLM]
  refine (norm_compPerturbCLM_le _).trans_eq ?_
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]; rfl

/-- Operator-norm bound `‖compPerturbCLMFin α - id_E‖ ≤ ∏ j, (1 + ‖α j‖) - 1`
(`main.tex`, eq. (4.13) , lines 835–838). -/
theorem norm_prod_id_add_sub_id_le {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    ‖compPerturbCLMFin α - ContinuousLinearMap.id ℝ E‖ ≤ (∏ j : Fin L, (1 + ‖α j‖)) - 1 := by
  rw [compPerturbCLMFin_eq_compPerturbCLM]
  refine (norm_compPerturbCLM_sub_id_le _).trans_eq ?_
  rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]; rfl

/-- Full bounded-operator perturbation inequality chain (`main.tex`, eqs. (4.13)–(4.15)
–, lines 835–842):
`‖((id_E + α_{L-1}) ∘ ⋯ ∘ (id_E + α_0)) - id_E‖ ≤ ∏ (1 + ‖α_j‖) - 1 ≤ exp(∑ ‖α_j‖) - 1 ≤
exp(∑ ‖α_j‖) * ∑ ‖α_j‖`. -/
theorem norm_prod_id_add_sub_id_chain {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    ‖compPerturbCLMFin α - ContinuousLinearMap.id ℝ E‖ ≤ (∏ j : Fin L, (1 + ‖α j‖)) - 1 ∧
      (∏ j : Fin L, (1 + ‖α j‖)) - 1 ≤ Real.exp (∑ j : Fin L, ‖α j‖) - 1 ∧
      Real.exp (∑ j : Fin L, ‖α j‖) - 1 ≤
        Real.exp (∑ j : Fin L, ‖α j‖) * ∑ j : Fin L, ‖α j‖ :=
  ⟨norm_prod_id_add_sub_id_le α, prod_sub_one_exp_chain (fun j ↦ ‖α j‖) fun j ↦ norm_nonneg (α j)⟩

/-- Direct linear-exponential operator bound (`main.tex`, eq. (4.15) ,
lines 840–841). -/
theorem norm_prod_id_add_sub_id_le_mul_exp {L : ℕ} (α : Fin L → E →L[ℝ] E) :
    ‖compPerturbCLMFin α - ContinuousLinearMap.id ℝ E‖ ≤
      Real.exp (∑ j : Fin L, ‖α j‖) * ∑ j : Fin L, ‖α j‖ := by
  obtain ⟨h1, h2, h3⟩ := norm_prod_id_add_sub_id_chain α; exact (h1.trans h2).trans h3

end ExpAndOperatorChains

/-! ### 2. Perturbation Composition `compPerturb`, `compPerturbFin`, and `kappa` Bridge -/

section PerturbationComposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- Identity-perturbation composition `f * g := (id_Ω + f) ∘ (id_Ω + g) - id_Ω =
g + f ∘ (id_Ω + g)` on `CompactContDiffMap m Ω E` (`main.tex`, line 863). -/
def compPerturb (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) : CompactContDiffMap m Ω E where
  toFun x := g x + f ⟨x.1 + g x, (g.extend_coe x) ▸ hg x.2⟩
  contDiffOn' := by
    have hφ : ContDiffOn ℝ (m : ℕ∞ω) (fun x : E ↦ x + g.extend x) Ω :=
      contDiffOn_id.add g.contDiffOn_extend
    have hcomp : ContDiffOn ℝ (m : ℕ∞ω) (fun x : E ↦ g.extend x + f.extend (x + g.extend x)) Ω :=
      g.contDiffOn_extend.add (f.contDiffOn_extend.comp hφ hg)
    refine contDiffOn_extend_of_eqOn hcomp fun x ↦ ?_
    have hx_mem : x.1 + g.extend x.1 ∈ Ω := hg x.2
    have hsub : (⟨x.1 + g x, (g.extend_coe x) ▸ hg x.2⟩ : Ω) = ⟨x.1 + g.extend x.1, hx_mem⟩ := by
      ext; dsimp only; rw [g.extend_coe x]
    rw [hsub, ← f.extend_apply_of_mem hx_mem]; congr 1; exact (g.extend_coe x).symm

@[simp, grind =]
theorem compPerturb_apply (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) (x : Ω) :
    compPerturb f g hg x = g x + f ⟨x.1 + g x, (g.extend_coe x) ▸ hg x.2⟩ := by rfl

/-- Right-argument congruence for `compPerturb`. -/
theorem compPerturb_congr_right {f g₁ g₂ : CompactContDiffMap m Ω E} (h : g₁ = g₂)
    (hg₁ : MapsTo (fun x ↦ x + g₁.extend x) Ω Ω) (hg₂ : MapsTo (fun x ↦ x + g₂.extend x) Ω Ω) :
    compPerturb f g₁ hg₁ = compPerturb f g₂ hg₂ := by subst h; rfl

/-- Pointwise evaluation of `id_Ω + compPerturb f g hg`. -/
theorem id_add_compPerturb_apply (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) (x : Ω) :
    x.1 + compPerturb f g hg x = (x.1 + g x) + f ⟨x.1 + g x, (g.extend_coe x) ▸ hg x.2⟩ := by
  rw [compPerturb_apply, add_assoc]

/-- On `Ω`, `(compPerturb f g hg).extend` agrees with `x ↦ g.extend x + f.extend (x + g.extend x)`.
-/
theorem extend_compPerturb_eqOn (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    EqOn (compPerturb f g hg).extend (fun x ↦ g.extend x + f.extend (x + g.extend x)) Ω := by
  intro x hx
  have hx_mem : x + g.extend x ∈ Ω := hg hx
  have hsub : (⟨x + g ⟨x, hx⟩, (g.extend_coe ⟨x, hx⟩) ▸ hg hx⟩ : Ω) = ⟨x + g.extend x, hx_mem⟩ := by
    ext; dsimp only; rw [g.extend_coe ⟨x, hx⟩]
  rw [extend_apply_of_mem _ hx, compPerturb_apply, hsub, ← f.extend_apply_of_mem hx_mem]
  dsimp only; rw [← extend_apply_of_mem g hx]

/-- On `Ω`, `id + (compPerturb f g hg).extend` agrees with `(id + f.extend) ∘ (id + g.extend)`. -/
theorem id_add_extend_compPerturb_eqOn (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    EqOn (fun x ↦ x + (compPerturb f g hg).extend x)
      ((fun y ↦ y + f.extend y) ∘ (fun x ↦ x + g.extend x)) Ω := by
  intro x hx; simp only [Function.comp_apply, extend_compPerturb_eqOn f g hg hx]; rw [add_assoc]

/-- Domain invariance of `id + (compPerturb f g hg).extend` on `Ω`. -/
theorem mapsTo_id_add_compPerturb {f g : CompactContDiffMap m Ω E}
    (hf : MapsTo (fun x ↦ x + f.extend x) Ω Ω) (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    MapsTo (fun x ↦ x + (compPerturb f g hg).extend x) Ω Ω := fun x hx ↦ by
  rw [id_add_extend_compPerturb_eqOn f g hg hx]; exact hf (hg hx)

private def compPerturbFinAux :
    ∀ {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E),
      (∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) →
      { h : CompactContDiffMap m Ω E // MapsTo (fun x ↦ x + h.extend x) Ω Ω }
  | 0, _, _ => ⟨0, fun x hx ↦ by simpa [CompactContDiffMap.extend_zero] using hx⟩
  | L + 1, f, hf =>
      let prev := compPerturbFinAux (fun j : Fin L ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
      ⟨compPerturb (f (Fin.last L)) prev.1 prev.2,
        mapsTo_id_add_compPerturb (hf (Fin.last L)) prev.2⟩

/-- Iterated identity-perturbation composition `f_{L-1} * ⋯ * f_0` (`main.tex`, lines 869–888). -/
def compPerturbFin {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) : CompactContDiffMap m Ω E :=
  (compPerturbFinAux f hf).1

/-- `id + (compPerturbFin f hf).extend` maps `Ω` into `Ω`. -/
theorem mapsTo_id_add_compPerturbFin {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    MapsTo (fun x ↦ x + (compPerturbFin f hf).extend x) Ω Ω :=
  (compPerturbFinAux f hf).2

/-- Congruence for `compPerturbFin` in the map family `f`. -/
theorem compPerturbFin_congr {L : ℕ} {f₁ f₂ : Fin L → CompactContDiffMap m Ω E} (h : f₁ = f₂)
    (hf₁ : ∀ j, MapsTo (fun x ↦ x + (f₁ j).extend x) Ω Ω)
    (hf₂ : ∀ j, MapsTo (fun x ↦ x + (f₂ j).extend x) Ω Ω) :
    compPerturbFin f₁ hf₁ = compPerturbFin f₂ hf₂ := by subst h; rfl

@[simp, grind =]
theorem compPerturbFin_zero (f : Fin 0 → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin 0, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    compPerturbFin f hf = 0 := by rfl

@[simp, grind =]
theorem compPerturbFin_succ {L : ℕ} (f : Fin (L + 1) → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin (L + 1), MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    compPerturbFin f hf = compPerturb (f (Fin.last L))
      (compPerturbFin (fun j : Fin L ↦ f j.castSucc) (fun j ↦ hf j.castSucc))
      (mapsTo_id_add_compPerturbFin _ _) := by rfl

/-- One-factor identity `compPerturbFin f hf = f 0` (`L = 1`). -/
@[grind =]
theorem compPerturbFin_one (f : Fin 1 → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin 1, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    compPerturbFin f hf = f 0 := by
  ext x; rw [compPerturbFin_succ, compPerturb_apply]
  have h0 : compPerturbFin (fun j : Fin 0 ↦ f j.castSucc) (fun j ↦ hf j.castSucc) = 0 :=
    compPerturbFin_zero _ _
  have hsub : (⟨x.1 + (compPerturbFin (fun j : Fin 0 ↦ f j.castSucc)
        (fun j ↦ hf j.castSucc)) x,
      ((compPerturbFin (fun j : Fin 0 ↦ f j.castSucc)
        (fun j ↦ hf j.castSucc)).extend_coe x) ▸
        mapsTo_id_add_compPerturbFin _ _ x.2⟩ : Ω) = x := by
    ext; dsimp only; rw [h0]; simp
  rw [hsub, h0, Fin.last_zero]; simp

/-- Two-factor identity `compPerturbFin f hf = compPerturb (f 1) (f 0) (hf 0)` (`L = 2`). -/
theorem compPerturbFin_two (f : Fin 2 → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin 2, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    compPerturbFin f hf = compPerturb (f 1) (f 0) (hf 0) := by
  rw [compPerturbFin_succ]; exact compPerturb_congr_right (compPerturbFin_one _ _) _ _

/-- On `Ω`, `x + (compPerturbFin f hf).extend x = ((id + f_{L-1}) ∘ ⋯ ∘ (id + f_0)) x`
(`main.tex`, line 879). -/
theorem id_add_compPerturbFin_eq_fold {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    x + (compPerturbFin f hf).extend x =
      (List.ofFn fun j : Fin L ↦ fun y : E ↦ y + (f j).extend y).reverse.foldr (· ∘ ·) id x := by
  induction L with
  | zero => simp [CompactContDiffMap.extend_zero]
  | succ L ih =>
    let f' : Fin L → CompactContDiffMap m Ω E := fun j ↦ f j.castSucc
    let hf' : ∀ j : Fin L, MapsTo (fun y ↦ y + (f' j).extend y) Ω Ω := fun j ↦ hf j.castSucc
    have hid := id_add_extend_compPerturb_eqOn (f (Fin.last L)) (compPerturbFin f' hf')
      (mapsTo_id_add_compPerturbFin f' hf') hx
    dsimp only [Function.comp_apply] at hid
    rw [compPerturbFin_succ, hid, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldr_cons, Function.comp_apply,
      ih f' hf']

/-- Pointwise evaluation `(f_{L-1} * ⋯ * f_0)(x) = ((id + f_{L-1}) ∘ ⋯ ∘ (id + f_0))(x) - x` on
`Ω` (`main.tex`, line 879). -/
theorem compPerturbFin_apply_eq_fold_sub_id {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) (x : Ω) :
    compPerturbFin f hf x =
      (List.ofFn fun j : Fin L ↦ fun y : E ↦ y + (f j).extend y).reverse.foldr (· ∘ ·) id x.1 -
        x.1 := by
  have h := id_add_compPerturbFin_eq_fold f hf x.2
  rw [(compPerturbFin f hf).extend_coe x] at h; exact eq_sub_of_add_eq' h

/-- For every `φ : CompactDiffeomorph m Ω`, `id + (kappa φ).extend` maps `Ω` into `Ω`. -/
theorem mapsTo_id_add_kappa (φ : CompactDiffeomorph m Ω) :
    MapsTo (fun x ↦ x + (kappa φ).extend x) Ω Ω := fun x hx ↦ by
  dsimp only; rw [extend_apply_of_mem _ hx, kappa_apply, add_sub_cancel]; exact (φ ⟨x, hx⟩).2

/-- Displacement of a composite self-diffeomorphism:
`kappa (φ * ψ) = compPerturb (kappa φ) (kappa ψ) (mapsTo_id_add_kappa ψ)`. -/
theorem kappa_mul_eq_compPerturb (φ ψ : CompactDiffeomorph m Ω) :
    kappa (φ * ψ) = compPerturb (kappa φ) (kappa ψ) (mapsTo_id_add_kappa ψ) := by
  ext x; rw [kappa_mul_formula, compPerturb_apply]
  congr 2; apply Subtype.ext; dsimp only; rw [kappa_apply, add_sub_cancel]

/-- Displacement of an ordered `L`-fold product `φ_{L-1} * ⋯ * φ_0`:
`kappa (List.ofFn φ).reverse.prod = compPerturbFin (kappa ∘ φ) _`. -/
theorem kappa_prod_eq_compPerturbFin {L : ℕ} (φ : Fin L → CompactDiffeomorph m Ω) :
    kappa (List.ofFn φ).reverse.prod =
      compPerturbFin (fun j ↦ kappa (φ j)) (fun j ↦ mapsTo_id_add_kappa (φ j)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, kappa_mul_eq_compPerturb, compPerturbFin_succ]
    exact compPerturb_congr_right (ih fun j ↦ φ j.castSucc) _ _

/-- Pointwise evaluation of `(List.ofFn φ).reverse.prod` as `id_Ω + compPerturbFin (kappa ∘ φ)`. -/
theorem diffeomorph_prod_apply_eq_id_add_compPerturbFin {L : ℕ}
    (φ : Fin L → CompactDiffeomorph m Ω) (x : Ω) :
    ((List.ofFn φ).reverse.prod x : E) =
      x.1 + compPerturbFin (fun j ↦ kappa (φ j)) (fun j ↦ mapsTo_id_add_kappa (φ j)) x := by
  rw [← kappa_prod_eq_compPerturbFin, kappa_apply, add_sub_cancel]

/-- Pointwise evaluation of `(List.ofFn φ).reverse.prod` as `(id + κ(φ_{L-1})) ∘ ⋯ ∘ (id + κ(φ_0))`.
-/
theorem diffeomorph_prod_apply_eq_fold {L : ℕ} (φ : Fin L → CompactDiffeomorph m Ω) (x : Ω) :
    ((List.ofFn φ).reverse.prod x : E) =
      (List.ofFn fun j : Fin L ↦ fun y : E ↦ y + (kappa (φ j)).extend y).reverse.foldr
        (· ∘ ·) id x.1 := by
  rw [diffeomorph_prod_apply_eq_id_add_compPerturbFin,
    ← (compPerturbFin (fun j ↦ kappa (φ j)) (fun j ↦ mapsTo_id_add_kappa (φ j))).extend_coe x]
  exact id_add_compPerturbFin_eq_fold _ _ x.2

/-- Every displacement `f ∈ κ(Diff_∂^{C^m}(Ω))` maps `Ω` into `Ω` under `id + f.extend`. -/
theorem mapsTo_id_add_of_mem_kappa_boundaryFixing {f : CompactContDiffMap m Ω E}
    (hf : ∃ φ ∈ boundaryFixingSubgroup m Ω, kappa φ = f) : MapsTo (fun x ↦ x + f.extend x) Ω Ω := by
  rcases hf with ⟨φ, _, rfl⟩; exact mapsTo_id_add_kappa φ

/-- Every displacement `f ∈ κ(Diff_∂^{C^m}(Ω))` vanishes on `frontier Ω`. -/
theorem mem_boundaryVanishing_of_mem_kappa_boundaryFixing {f : CompactContDiffMap m Ω E}
    (hf : ∃ φ ∈ boundaryFixingSubgroup m Ω, kappa φ = f) :
    f ∈ boundaryVanishingSubmodule m Ω E := by
  rcases hf with ⟨φ, hφ, rfl⟩; exact kappa_mem_boundaryVanishing_iff.mpr hφ

/-- Closure of `κ(Diff_∂^{C^m}(Ω))` under binary `compPerturb` (`main.tex`, line 865). -/
theorem compPerturb_mem_kappa_boundaryFixing {f g : CompactContDiffMap m Ω E}
    (hf : ∃ φ ∈ boundaryFixingSubgroup m Ω, kappa φ = f)
    (hg : ∃ ψ ∈ boundaryFixingSubgroup m Ω, kappa ψ = g) :
    ∃ χ ∈ boundaryFixingSubgroup m Ω,
      kappa χ = compPerturb f g (mapsTo_id_add_of_mem_kappa_boundaryFixing hg) := by
  rcases hf with ⟨φ, hφ, rfl⟩; rcases hg with ⟨ψ, hψ, rfl⟩
  exact ⟨φ * ψ, (boundaryFixingSubgroup m Ω).mul_mem hφ hψ, kappa_mul_eq_compPerturb φ ψ⟩

/-- Closure of `κ(Diff_∂^{C^m}(Ω))` under finite `compPerturbFin`. -/
theorem compPerturbFin_mem_kappa_boundaryFixing {L : ℕ} {f : Fin L → CompactContDiffMap m Ω E}
    (hf : ∀ j, ∃ φ ∈ boundaryFixingSubgroup m Ω, kappa φ = f j) :
    ∃ ψ ∈ boundaryFixingSubgroup m Ω,
      kappa ψ = compPerturbFin f (fun j ↦ mapsTo_id_add_of_mem_kappa_boundaryFixing (hf j)) := by
  refine ⟨(List.ofFn fun j ↦ (hf j).choose).reverse.prod, Subgroup.list_prod_mem _ fun g hg ↦ ?_,
    (kappa_prod_eq_compPerturbFin _).trans
      (compPerturbFin_congr (funext fun j ↦ (hf j).choose_spec.2) _ _)⟩
  rw [List.mem_reverse, List.mem_ofFn] at hg; rcases hg with ⟨j, rfl⟩; exact (hf j).choose_spec.1

end PerturbationComposition

/-! ### 3. Optimal Lipschitz Constant and Unconditional $k = 0, 1$ Composition Bounds -/

section LipConstAndLowOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞} {Ω : Set E}

/-- Optimal (infimal) Lipschitz constant `Lip(f)` on `Ω` (`main.tex`, Remark 4.4). -/
def lipConst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CompactContDiffMap m Ω F) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ LipschitzOnWith (Real.toNNReal K) f.extend Ω}

theorem lipConst_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CompactContDiffMap m Ω F) :
    lipConst f = sInf {K : ℝ | 0 ≤ K ∧ LipschitzOnWith (Real.toNNReal K) f.extend Ω} := by rfl

/-- `lipConst f` is always nonnegative. -/
theorem lipConst_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CompactContDiffMap m Ω F) : 0 ≤ lipConst f :=
  Real.sInf_nonneg fun _ hK ↦ hK.1

/-- On compact convex `Ω` with nonempty interior and `1 ≤ m`, `lipConst f = derivNorm 1 f`. -/
theorem lipConst_eq_derivNorm_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω F) : lipConst f = derivNorm 1 f := by
  have hbdd : BddBelow {K : ℝ | 0 ≤ K ∧ LipschitzOnWith (Real.toNNReal K) f.extend Ω} :=
    ⟨0, fun _ hK ↦ hK.1⟩
  have hmem : derivNorm 1 f ∈ {K : ℝ | 0 ≤ K ∧ LipschitzOnWith (Real.toNNReal K) f.extend Ω} :=
    ⟨derivNorm_nonneg 1 f, lipschitzOnWith_of_derivNorm_one hΩc hΩv hΩi h1m f⟩
  refine le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨derivNorm 1 f, hmem⟩ ?_)
  rintro K ⟨hK0, hlip⟩
  have hle := derivNorm_one_le_of_lipschitzOnWith hΩc hΩv hΩi h1m hlip
  rwa [Real.coe_toNNReal K hK0] at hle

/-- On compact convex `Ω` with dense interior (`closure (interior Ω) = Ω`) and `1 ≤ m`,
`lipConst f = derivNorm 1 f`. -/
theorem lipConst_eq_derivNorm_one_of_dense_interior {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩd : closure (interior Ω) = Ω)
    (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) : lipConst f = derivNorm 1 f := by
  by_cases hne : Ω.Nonempty
  · refine lipConst_eq_derivNorm_one hΩc hΩv ?_ h1m f
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, closure_empty] at hΩd
    exact hne.ne_empty hΩd.symm
  · have hemp : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hne; subst hemp
    have hbdd : BddBelow {K : ℝ | 0 ≤ K ∧ LipschitzOnWith (Real.toNNReal K) f.extend ∅} :=
      ⟨0, fun _ hK ↦ hK.1⟩
    have h0 : lipConst f = 0 := le_antisymm
      (csInf_le hbdd ⟨le_rfl, lipschitzOnWith_empty _ f.extend⟩) (lipConst_nonneg f)
    rw [h0, derivNorm_def, Set.image_empty, Real.sSup_empty]

/-- Characterization `LipschitzOnWith K f.extend Ω ↔ lipConst f ≤ (K : ℝ)` on compact convex `Ω`
with nonempty interior (`1 ≤ m`). -/
theorem lipschitzOnWith_iff_lipConst_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω F) (K : ℝ≥0) :
    LipschitzOnWith K f.extend Ω ↔ lipConst f ≤ (K : ℝ) := by
  rw [lipConst_eq_derivNorm_one hΩc hΩv hΩi h1m f]
  refine ⟨derivNorm_one_le_of_lipschitzOnWith hΩc hΩv hΩi h1m, fun hle ↦
    (lipschitzOnWith_of_derivNorm_one hΩc hΩv hΩi h1m f).weaken ?_⟩
  rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ (derivNorm_nonneg 1 f)]

private lemma norm_apply_le_derivNorm_zero_of_isCompact (hΩ : IsCompact Ω)
    (f : CompactContDiffMap m Ω E) (x : Ω) : ‖f x‖ ≤ derivNorm 0 f := by
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ 0 f.extend Ω y‖) Ω := by
    simpa only [norm_iteratedFDerivWithin_zero] using f.contDiffOn_extend.continuousOn.norm
  have hle : ‖iteratedFDerivWithin ℝ 0 f.extend Ω x.1‖ ≤ derivNorm 0 f :=
    le_csSup (hΩ.image_of_continuousOn hcont).bddAbove ⟨x.1, x.2, rfl⟩
  rwa [norm_iteratedFDerivWithin_zero, f.extend_coe] at hle

/-- Unconditional $C^0$ bound for a binary composition (`main.tex`, line 867). -/
theorem derivNorm_zero_compPerturb_le (hΩ : IsCompact Ω) (f g : CompactContDiffMap m Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) :
    derivNorm 0 (compPerturb f g hg) ≤ derivNorm 0 f + derivNorm 0 g := by
  refine derivNorm_le_of_forall_le _
    (add_nonneg (derivNorm_nonneg 0 f) (derivNorm_nonneg 0 g)) fun x hx ↦ ?_
  rw [norm_iteratedFDerivWithin_zero, extend_apply_of_mem _ hx, compPerturb_apply]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm (derivNorm 0 f)]
  exact add_le_add (norm_apply_le_derivNorm_zero_of_isCompact hΩ g ⟨x, hx⟩)
    (norm_apply_le_derivNorm_zero_of_isCompact hΩ f _)

/-- Unconditional supremum-norm bound `derivNorm 0 (compPerturbFin f hf) ≤ ∑ j, derivNorm 0 (f j)`
(`main.tex`, eq. (4.16) , line 874). -/
theorem derivNorm_zero_compPerturbFin_le (hΩ : IsCompact Ω) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    derivNorm 0 (compPerturbFin f hf) ≤ ∑ j : Fin L, derivNorm 0 (f j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [compPerturbFin_succ, Fin.sum_univ_castSucc,
      add_comm (∑ j : Fin L, derivNorm 0 (f j.castSucc))]
    exact (derivNorm_zero_compPerturb_le hΩ _ _ _).trans
      (add_le_add le_rfl (ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)))

/-- Unconditional $C^0$ (`ckNorm 0`) bound for an `L`-fold composition
(`main.tex`, eqs. (4.4) and (4.16), , ). -/
theorem ckNorm_zero_compPerturbFin_le (hΩ : IsCompact Ω) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    ckNorm 0 (compPerturbFin f hf) ≤ ∑ j : Fin L, ckNorm 0 (f j) := by
  simpa only [ckNorm_zero] using derivNorm_zero_compPerturbFin_le hΩ f hf

private lemma differentiableWithinAt_id_add (h1m : (1 : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω E) {x : E} (hx : x ∈ Ω) :
    DifferentiableWithinAt ℝ (fun y ↦ y + f.extend y) Ω x := by
  have h1m' : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
  exact ((contDiffOn_id.add (f.contDiffOn_extend.of_le h1m')).differentiableOn one_ne_zero) x hx

/-- Within-set Fréchet derivative of `id + f.extend` on `Ω`. -/
theorem fderivWithin_id_add_eq (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω E) {x : E} (hx : x ∈ Ω) :
    fderivWithin ℝ (fun y ↦ y + f.extend y) Ω x =
      ContinuousLinearMap.id ℝ E + fderivWithin ℝ f.extend Ω x := by
  have h1m' : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
  have hf := ((f.contDiffOn_extend.of_le h1m').differentiableOn one_ne_zero) x hx
  rw [show (fun y ↦ y + f.extend y) = (id : E → E) + f.extend by rfl,
    fderivWithin_add (hΩu x hx) differentiableWithinAt_id hf, fderivWithin_id (hΩu x hx)]

/-- Operator-norm bound `‖fderivWithin ℝ (id + f.extend) Ω x‖ ≤ 1 + derivNorm 1 f` on compact `Ω`.
-/
theorem norm_fderivWithin_id_add_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω E) {x : E} (hx : x ∈ Ω) :
    ‖fderivWithin ℝ (fun y ↦ y + f.extend y) Ω x‖ ≤ 1 + derivNorm 1 f := by
  rw [fderivWithin_id_add_eq hΩu h1m f hx]
  exact (norm_add_le _ _).trans
    (add_le_add ContinuousLinearMap.norm_id_le (norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m f hx))

private lemma fderivWithin_id_add_compPerturb_eq (hΩu : UniqueDiffOn ℝ Ω) (h1m : (1 : ℕ∞) ≤ m)
    (f g : CompactContDiffMap m Ω E) (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω)
    {x : E} (hx : x ∈ Ω) :
    fderivWithin ℝ (fun y ↦ y + (compPerturb f g hg).extend y) Ω x =
      (ContinuousLinearMap.id ℝ E + fderivWithin ℝ f.extend Ω (x + g.extend x)).comp
        (fderivWithin ℝ (fun y ↦ y + g.extend y) Ω x) := by
  rw [fderivWithin_congr (id_add_extend_compPerturb_eqOn f g hg)
      (id_add_extend_compPerturb_eqOn f g hg hx),
    fderivWithin_comp x (differentiableWithinAt_id_add h1m f (hg hx))
      (differentiableWithinAt_id_add h1m g hx) hg (hΩu x hx),
    fderivWithin_id_add_eq hΩu h1m f (hg hx)]

private lemma exists_fderivWithin_id_add_compPerturbFin_eq (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    ∃ α : Fin L → E →L[ℝ] E,
      (∀ j : Fin L, ∃ y ∈ Ω, α j = fderivWithin ℝ (f j).extend Ω y) ∧
      fderivWithin ℝ (fun y ↦ y + (compPerturbFin f hf).extend y) Ω x = compPerturbCLMFin α := by
  induction L with
  | zero =>
    refine ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
    have hcongr : fderivWithin ℝ (fun y ↦ y + (compPerturbFin f hf).extend y) Ω x =
        fderivWithin ℝ (id : E → E) Ω x := by
      refine fderivWithin_congr (fun y _ ↦ ?_) ?_ <;>
        simp [compPerturbFin_zero, CompactContDiffMap.extend_zero]
    rw [hcongr, fderivWithin_id (hΩu x hx), compPerturbCLMFin_zero]
  | succ L ih =>
    let f' : Fin L → CompactContDiffMap m Ω E := fun j ↦ f j.castSucc
    let hf' : ∀ j : Fin L, MapsTo (fun y ↦ y + (f' j).extend y) Ω Ω := fun j ↦ hf j.castSucc
    let g := compPerturbFin f' hf'
    let hg := mapsTo_id_add_compPerturbFin f' hf'
    obtain ⟨α₀, hα₀, hfd⟩ := ih f' hf'
    let y₀ : E := x + g.extend x
    let β : E →L[ℝ] E := fderivWithin ℝ (f (Fin.last L)).extend Ω y₀
    refine ⟨Fin.snoc α₀ β, fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ⟨y₀, hg hx, by simp [β]⟩ (fun i ↦ ?_) j
      obtain ⟨y, hy, heq⟩ := hα₀ i; exact ⟨y, hy, by simp [f', heq]⟩
    · rw [compPerturbFin_succ, fderivWithin_id_add_compPerturb_eq hΩu h1m (f (Fin.last L)) g hg hx,
        hfd, compPerturbCLMFin_succ]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, β, y₀, g]

/-- Pointwise operator-norm bound for the derivative of `id + (compPerturbFin f hf).extend` on `Ω`:
`‖D_Ω(id + f_{L-1} * ⋯ * f_0)(x)‖ ≤ ∏ j, (1 + derivNorm 1 (f j))`. -/
theorem norm_fderivWithin_id_add_compPerturbFin_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    ‖fderivWithin ℝ (fun y ↦ y + (compPerturbFin f hf).extend y) Ω x‖ ≤
      ∏ j : Fin L, (1 + derivNorm 1 (f j)) := by
  obtain ⟨α, hα, hfd⟩ := exists_fderivWithin_id_add_compPerturbFin_eq hΩu h1m f hf hx
  rw [hfd]; refine (norm_prod_id_add_le α).trans (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_)
  intro j _; obtain ⟨y, hy, heq⟩ := hα j; rw [heq]
  exact add_le_add le_rfl (norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m (f j) hy)

private lemma norm_fderivWithin_compPerturbFin_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) {x : E} (hx : x ∈ Ω) :
    ‖fderivWithin ℝ (compPerturbFin f hf).extend Ω x‖ ≤
      (∏ j : Fin L, (1 + derivNorm 1 (f j))) - 1 := by
  obtain ⟨α, hα, hfd⟩ := exists_fderivWithin_id_add_compPerturbFin_eq hΩu h1m f hf hx
  have hsub : (compPerturbFin f hf).extend =
      (fun y ↦ y + (compPerturbFin f hf).extend y) - (id : E → E) := by ext y; simp
  rw [hsub, fderivWithin_sub (hΩu x hx)
      (differentiableWithinAt_id_add h1m (compPerturbFin f hf) hx) differentiableWithinAt_id,
    hfd, fderivWithin_id (hΩu x hx)]
  refine (norm_prod_id_add_sub_id_le α).trans (sub_le_sub_right ?_ 1)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  obtain ⟨y, hy, heq⟩ := hα j; rw [heq]
  exact add_le_add le_rfl (norm_fderivWithin_le_derivNorm_one hΩ hΩu h1m (f j) hy)

/-- Unconditional first-derivative product bound:
`derivNorm 1 (compPerturbFin f hf) ≤ ∏ j, (1 + derivNorm 1 (f j)) - 1` (`main.tex`, line 902). -/
theorem derivNorm_one_compPerturbFin_le_prod_sub_one (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    derivNorm 1 (compPerturbFin f hf) ≤ (∏ j : Fin L, (1 + derivNorm 1 (f j))) - 1 := by
  have hnonneg : 0 ≤ (∏ j : Fin L, (1 + derivNorm 1 (f j))) - 1 :=
    sub_nonneg.mpr (Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right (derivNorm_nonneg 1 (f j)))
  refine derivNorm_le_of_forall_le _ hnonneg fun x hx ↦ ?_
  rw [norm_iteratedFDerivWithin_one _ (hΩu x hx)]
  exact norm_fderivWithin_compPerturbFin_le hΩ hΩu h1m f hf hx

/-- Unconditional first-derivative inequality chain (`main.tex`, eqs. (4.6)–(4.8)
–, lines 900–905). -/
theorem derivNorm_one_compPerturbFin_chain (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    derivNorm 1 (compPerturbFin f hf) ≤ (∏ j : Fin L, (1 + derivNorm 1 (f j))) - 1 ∧
      (∏ j : Fin L, (1 + derivNorm 1 (f j))) - 1 ≤
        Real.exp (∑ j : Fin L, derivNorm 1 (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, derivNorm 1 (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, derivNorm 1 (f j)) * ∑ j : Fin L, derivNorm 1 (f j) :=
  ⟨derivNorm_one_compPerturbFin_le_prod_sub_one hΩ hΩu h1m f hf,
    prod_sub_one_exp_chain (fun j ↦ derivNorm 1 (f j)) fun j ↦ derivNorm_nonneg 1 (f j)⟩

/-- Optimal Lipschitz inequality chain on compact convex `Ω` with nonempty interior (`main.tex`,
Remark 4.4, eqs. (4.6)–(4.8), –). -/
theorem lipConst_compPerturbFin_chain (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {L : ℕ}
    (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    lipConst (compPerturbFin f hf) ≤ (∏ j : Fin L, (1 + lipConst (f j))) - 1 ∧
      (∏ j : Fin L, (1 + lipConst (f j))) - 1 ≤ Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, lipConst (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, lipConst (f j)) * ∑ j : Fin L, lipConst (f j) := by
  simp only [lipConst_eq_derivNorm_one hΩc hΩv hΩi h1m]
  exact derivNorm_one_compPerturbFin_chain hΩc (uniqueDiffOn_convex hΩv hΩi) h1m f hf

/-- Unconditional $C^1$ product bound `ckNorm 1 (compPerturbFin f hf) ≤ ∏ (1 + ckNorm 1 (f j)) - 1`
(`main.tex`, line 908). -/
theorem ckNorm_one_compPerturbFin_le_prod_sub_one (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    ckNorm 1 (compPerturbFin f hf) ≤ (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 := by
  rw [ckNorm_le_iff]; intro j hj
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · exact ((derivNorm_zero_compPerturbFin_le hΩ f hf).trans
      (Finset.sum_le_sum fun i _ ↦ derivNorm_le_ckNorm (by omega) (f i))).trans
      (sum_le_prod_one_add_sub_one (fun i ↦ ckNorm 1 (f i)) fun i ↦ ckNorm_nonneg 1 (f i))
  · refine (derivNorm_one_compPerturbFin_le_prod_sub_one hΩ hΩu h1m f hf).trans
      (sub_le_sub_right ?_ 1)
    exact Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (derivNorm_nonneg 1 (f i)))
      fun i _ ↦ add_le_add le_rfl (derivNorm_le_ckNorm le_rfl (f i))

/-- Unconditional $C^1$ inequality chain (`main.tex`, lines 907–916):
`‖f_L * ⋯ * f_1‖_{C^1} ≤ ∏ (1 + ‖f_j‖_{C^1}) - 1 ≤ exp(∑ ‖f_j‖_{C^1}) - 1 ≤
exp(∑ ‖f_j‖_{C^1}) * ∑ ‖f_j‖_{C^1}`. -/
theorem ckNorm_one_compPerturbFin_chain (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    ckNorm 1 (compPerturbFin f hf) ≤ (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ∧
      (∏ j : Fin L, (1 + ckNorm 1 (f j))) - 1 ≤ Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ∧
      Real.exp (∑ j : Fin L, ckNorm 1 (f j)) - 1 ≤
        Real.exp (∑ j : Fin L, ckNorm 1 (f j)) * ∑ j : Fin L, ckNorm 1 (f j) :=
  ⟨ckNorm_one_compPerturbFin_le_prod_sub_one hΩ hΩu h1m f hf,
    prod_sub_one_exp_chain (fun j ↦ ckNorm 1 (f j)) fun j ↦ ckNorm_nonneg 1 (f j)⟩

/-- Direct linear-exponential $C^1$ bound (case $k = 1$ of Proposition 4.1 without smallness,
`main.tex`, lines 912–918). -/
theorem ckNorm_one_compPerturbFin_le_mul_exp (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) {L : ℕ} (f : Fin L → CompactContDiffMap m Ω E)
    (hf : ∀ j : Fin L, MapsTo (fun x ↦ x + (f j).extend x) Ω Ω) :
    ckNorm 1 (compPerturbFin f hf) ≤
      Real.exp (∑ j : Fin L, ckNorm 1 (f j)) * ∑ j : Fin L, ckNorm 1 (f j) := by
  obtain ⟨h1, h2, h3⟩ := ckNorm_one_compPerturbFin_chain hΩ hΩu h1m f hf
  exact (h1.trans h2).trans h3

end LipConstAndLowOrder

end Papers.arxiv_2207_11141
