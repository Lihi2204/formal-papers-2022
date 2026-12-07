module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v2), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2203_15146.HookBasis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbit Harmonics and the Adin–Remmel–Roichman Artin Basis for Hook Garsia–Haiman Modules

This module proves under standard Lean axioms that for every hook Young diagram
$\mu = (a, 1^\ell)$ ($a \ge 1$), the Artin inversion monomials
$\{\varphi_S(X, Y) : S \in \mathrm{SF}(a, 1^\ell)\}$ form a $\mathbb{Q}$-basis of the
Garsia–Haiman module $\mathcal{H}_{(a, 1^\ell)}$ (hence $\dim_{\mathbb{Q}} \mathcal{H}_{(a, 1^\ell)}
= (a + \ell)!$ from first principles):

1. **Hook Garsia–Haiman realization on `Fin (a + ℓ) ⊕ Fin (a + ℓ)`**: `hookCells`, `hookDelta`,
   `hookIdeal`, `HookGHModule`, and the $\mathbb{Q}$-algebra isomorphism `hookGHModuleEquiv` onto
   `(hookDiagram a ℓ).GarsiaHaimanModule`.
2. **Orbit evaluation isomorphism on `orbitIdeal`**: linear independence of
   $(\psi_S(p_T))_{S, T}$ from strict upper-triangularity and diagonal nonvanishing, surjectivity
   of `orbitEvalAlgHom`, and the interpolation basis `psiOrbitBasis` of
   $\mathbb{Q}[X, Y] / J_\mu$ of dimension $(a + \ell)!$.
3. **Alternating orbit functional and nondegenerate pairing**: the $\mathfrak{S}_n$-alternating
   functional `orbitAltForm`, nondegenerate symmetric pairing `orbitPairing` on
   $\mathbb{Q}[X, Y] / J_\mu$, vanishing of `orbitAltForm` below degree $N = b(\mu) + b(\mu')$,
   block-Vandermonde nonvanishing of $\Delta_\mu(p_{T_0})$, and exact proportionality between
   `orbitAltForm` and constant-term apolarity $P(\partial_X, \partial_Y)\Delta_\mu(0)$ in total
   degree $\le N$.
4. **Degree filtration squeeze and Artin basis**: equality of the degree filtration and
   $\psi$-span filtration on $\mathbb{Q}[X, Y] / J_\mu$, inclusion $\mathrm{gr}(J_\mu) \subseteq
   \mathfrak{I}_\mu$, and the Artin monomial basis `artinBasisHook`,
   `artinBasisGarsiaHaimanModule`, `finrank_garsiaHaimanModule_hookDiagram`, `phiPoly_injective`,
   `linearIndependent_phiPoly`, and `artinSubspace` / `artinSubspaceEquivHookGHModule`.

## Main declarations

* `Papers.arxiv_2203_15146.hookDelta`, `Papers.arxiv_2203_15146.hookIdeal`,
  `Papers.arxiv_2203_15146.HookGHModule`, `Papers.arxiv_2203_15146.hookGHModuleEquiv`
* `Papers.arxiv_2203_15146.orbitIdeal`, `Papers.arxiv_2203_15146.psiOrbitBasis`,
  `Papers.arxiv_2203_15146.orbitAltForm`,
  `Papers.arxiv_2203_15146.eval_orbitPoint_hookDelta_ne_zero`
* `Papers.arxiv_2203_15146.artinBasisHook`,
  `Papers.arxiv_2203_15146.artinBasisGarsiaHaimanModule`,
  `Papers.arxiv_2203_15146.finrank_garsiaHaimanModule_hookDiagram`,
  `Papers.arxiv_2203_15146.phiPoly_injective`,
  `Papers.arxiv_2203_15146.linearIndependent_phiPoly`,
  `Papers.arxiv_2203_15146.artinSubspace`,
  `Papers.arxiv_2203_15146.artinSubspaceBasis`,
  `Papers.arxiv_2203_15146.finrank_artinSubspace`,
  `Papers.arxiv_2203_15146.artinSubspaceEquivHookGHModule`

## Source correspondence

* Section 3 (lines 247–267 of `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v2`): Adin–Remmel–
  Roichman Artin basis theorem (Adin–Remmel–Roichman, Corollary 1.7; Theorem 3.3) proved via the
  Garsia–Haiman orbit-harmonics method of Remark 3.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

/-- Bivariate polynomial ring $\mathbb{Q}[x_0, \ldots, x_{a+\ell-1}, y_0, \ldots, y_{a+\ell-1}]$
attached to the hook shape $(a, 1^\ell)$. -/
abbrev HookPoly (a ℓ : ℕ) : Type := MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ

/-! ### 1. Hook Garsia–Haiman Realization on `Fin (a + ℓ) ⊕ Fin (a + ℓ)` -/

section HookGHRealization

/-- Canonical biexponent enumeration of the $a + \ell$ cells of $(a, 1^\ell)$ ($1 \le a$),
listing `(0, 0), ..., (0, a - 1)` followed by `(1, 0), ..., (ℓ, 0)`. -/
def hookCells (a ℓ : ℕ) (j : Fin (a + ℓ)) : ℕ × ℕ :=
  if j.1 < a then (0, j.1) else (j.1 - a + 1, 0)

/-- Definitional expansion of `hookCells`. -/
theorem hookCells_def (a ℓ : ℕ) (j : Fin (a + ℓ)) :
    hookCells a ℓ j = if j.1 < a then (0, j.1) else (j.1 - a + 1, 0) := by rfl

/-- When $1 \le a$, `hookCells a ℓ j` agrees with `(canonicalHookFilling ha).symm j`. -/
theorem hookCells_eq_canonicalHookFilling {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin (a + ℓ)) :
    hookCells a ℓ j = ((canonicalHookFilling (ℓ := ℓ) ha).symm j : ℕ × ℕ) :=
  (coe_canonicalHookFilling_symm ha j).symm

/-- Row coordinates of `canonicalHookFilling ha` match `hookCells a ℓ`. -/
theorem rowOf_canonicalHookFilling {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin (a + ℓ)) :
    rowOf (canonicalHookFilling (ℓ := ℓ) ha) j = (hookCells a ℓ j).1 := by
  rw [rowOf_def, hookCells_eq_canonicalHookFilling ha]

/-- Column coordinates of `canonicalHookFilling ha` match `hookCells a ℓ`. -/
theorem colOf_canonicalHookFilling {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin (a + ℓ)) :
    colOf (canonicalHookFilling (ℓ := ℓ) ha) j = (hookCells a ℓ j).2 := by
  rw [colOf_def, hookCells_eq_canonicalHookFilling ha]

/-- `hookCells a ℓ` is injective when $1 \le a$. -/
theorem hookCells_injective {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Function.Injective (hookCells a ℓ) := fun _ _ h ↦ by
  rw [hookCells_eq_canonicalHookFilling ha, hookCells_eq_canonicalHookFilling ha] at h
  exact (canonicalHookFilling ha).symm.injective (Subtype.ext h)

/-- Sum of first coordinates of `hookCells a ℓ` equals `(hookDiagram a ℓ).garsiaHaimanBidegX`. -/
theorem sum_fst_hookCells {a ℓ : ℕ} (ha : 1 ≤ a) :
    ∑ j : Fin (a + ℓ), (hookCells a ℓ j).1 = (hookDiagram a ℓ).garsiaHaimanBidegX := by
  simp_rw [hookCells_eq_canonicalHookFilling ha]
  rw [YoungDiagram.garsiaHaimanBidegX_def,
    ← Finset.sum_coe_sort (hookDiagram a ℓ).cells (fun c ↦ (c : ℕ × ℕ).1)]
  exact Equiv.sum_comp (canonicalHookFilling ha).symm
    (fun c : ↥(hookDiagram a ℓ).cells ↦ (c : ℕ × ℕ).1)

/-- Sum of second coordinates of `hookCells a ℓ` equals `(hookDiagram a ℓ).garsiaHaimanBidegY`. -/
theorem sum_snd_hookCells {a ℓ : ℕ} (ha : 1 ≤ a) :
    ∑ j : Fin (a + ℓ), (hookCells a ℓ j).2 = (hookDiagram a ℓ).garsiaHaimanBidegY := by
  simp_rw [hookCells_eq_canonicalHookFilling ha]
  rw [YoungDiagram.garsiaHaimanBidegY_def,
    ← Finset.sum_coe_sort (hookDiagram a ℓ).cells (fun c ↦ (c : ℕ × ℕ).2)]
  exact Equiv.sum_comp (canonicalHookFilling ha).symm
    (fun c : ↥(hookDiagram a ℓ).cells ↦ (c : ℕ × ℕ).2)

/-- Garsia–Haiman determinant polynomial $\Delta_{(a, 1^\ell)}$ in `HookPoly a ℓ`. -/
noncomputable def hookDelta (a ℓ : ℕ) : HookPoly a ℓ :=
  MvPolynomial.biexponentDelta (hookCells a ℓ)

/-- Definitional expansion of `hookDelta`. -/
theorem hookDelta_def (a ℓ : ℕ) :
    hookDelta a ℓ = MvPolynomial.biexponentDelta (hookCells a ℓ) := by rfl

/-- Annihilator ideal $\mathfrak{I}_{(a, 1^\ell)} \subseteq \mathbb{Q}[X, Y]$ in `HookPoly a ℓ`. -/
noncomputable def hookIdeal (a ℓ : ℕ) : Ideal (HookPoly a ℓ) :=
  MvPolynomial.biexponentIdeal (hookCells a ℓ)

/-- Definitional expansion of `hookIdeal`. -/
theorem hookIdeal_def (a ℓ : ℕ) :
    hookIdeal a ℓ = MvPolynomial.biexponentIdeal (hookCells a ℓ) := by rfl

/-- Membership criterion for `hookIdeal a ℓ`. -/
@[simp, grind =] theorem mem_hookIdeal_iff {a ℓ : ℕ} {f : HookPoly a ℓ} :
    f ∈ hookIdeal a ℓ ↔ MvPolynomial.diffOpAlgHom f (hookDelta a ℓ) = 0 := by
  rw [hookIdeal_def, hookDelta_def, MvPolynomial.mem_biexponentIdeal_iff]

/-- Garsia–Haiman module $\mathcal{H}_{(a, 1^\ell)} = \mathbb{Q}[X, Y] / \mathfrak{I}_{(a, 1^\ell)}$
realized directly over variables `Fin (a + ℓ) ⊕ Fin (a + ℓ)`. -/
abbrev HookGHModule (a ℓ : ℕ) : Type := HookPoly a ℓ ⧸ hookIdeal a ℓ

/-- `hookDelta a ℓ` is nonzero for $1 \le a$. -/
theorem hookDelta_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) : hookDelta a ℓ ≠ 0 :=
  MvPolynomial.biexponentDelta_ne_zero (hookCells_injective ha ℓ)

/-- `hookDelta a ℓ` is homogeneous of total degree `b(μ) + b(μ')` when $1 \le a$. -/
theorem isHomogeneous_hookDelta {a ℓ : ℕ} (ha : 1 ≤ a) :
    (hookDelta a ℓ).IsHomogeneous
      ((hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) := by
  have hwh := MvPolynomial.isWeightedHomogeneous_biexponentDelta (hookCells a ℓ)
  rw [sum_fst_hookCells ha, sum_snd_hookCells ha] at hwh
  intro e he
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, ← MvPolynomial.weight_bivarWeight_fst_add_snd,
    hwh he]

/-- Total degree of `hookDelta a ℓ` equals `b(μ) + b(μ')` when $1 \le a$. -/
@[simp, grind =] theorem totalDegree_hookDelta {a ℓ : ℕ} (ha : 1 ≤ a) :
    (hookDelta a ℓ).totalDegree =
      (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY :=
  (isHomogeneous_hookDelta ha).totalDegree (hookDelta_ne_zero ha)

private noncomputable def hookVarRenameEquiv {a ℓ : ℕ} (ha : 1 ≤ a) :
    HookPoly a ℓ ≃ₐ[ℚ] MvPolynomial (Fin (hookDiagram a ℓ).card ⊕ Fin (hookDiagram a ℓ).card) ℚ :=
  let e := finCongr (card_hookDiagram ha ℓ).symm
  MvPolynomial.renameEquiv ℚ (Equiv.sumCongr e e)

private theorem hookVarRenameEquiv_mem_ideal_iff {a ℓ : ℕ} (ha : 1 ≤ a) (f : HookPoly a ℓ) :
    hookVarRenameEquiv ha f ∈ (hookDiagram a ℓ).garsiaHaimanIdeal ↔ f ∈ hookIdeal a ℓ := by
  let e : Fin (a + ℓ) ≃ Fin (hookDiagram a ℓ).card := finCongr (card_hookDiagram ha ℓ).symm
  let cellEq : Fin (hookDiagram a ℓ).card ≃ ↥(hookDiagram a ℓ).cells :=
    e.symm.trans (canonicalHookFilling ha).symm
  rw [← (hookDiagram a ℓ).biexponentIdeal_equiv_cells cellEq,
    MvPolynomial.mem_biexponentIdeal_iff, mem_hookIdeal_iff]
  have hΔ : hookVarRenameEquiv ha (hookDelta a ℓ) =
      MvPolynomial.biexponentDelta (fun j ↦ (cellEq j : ℕ × ℕ)) := by
    let N : Matrix (Fin (hookDiagram a ℓ).card) (Fin (hookDiagram a ℓ).card)
        (MvPolynomial (Fin (hookDiagram a ℓ).card ⊕ Fin (hookDiagram a ℓ).card) ℚ) :=
      Matrix.of fun i j ↦
        MvPolynomial.X (.inl i) ^ (cellEq j : ℕ × ℕ).1 *
          MvPolynomial.X (.inr i) ^ (cellEq j : ℕ × ℕ).2
    rw [MvPolynomial.biexponentDelta_def]
    change (hookVarRenameEquiv ha).toAlgHom.toRingHom (hookDelta a ℓ) = N.det
    rw [hookDelta_def, MvPolynomial.biexponentDelta_def, RingHom.map_det]
    have hmat : (RingHom.mapMatrix (hookVarRenameEquiv ha).toAlgHom.toRingHom)
        (Matrix.of fun i j : Fin (a + ℓ) ↦
          MvPolynomial.X (.inl i) ^ (hookCells a ℓ j).1 *
            MvPolynomial.X (.inr i) ^ (hookCells a ℓ j).2) =
        Matrix.reindex e.symm e.symm N := by
      ext i j; simp [hookVarRenameEquiv, N, cellEq, e, hookCells_eq_canonicalHookFilling ha]
    rw [hmat, Matrix.det_reindex_self]
  have hdiff : hookVarRenameEquiv ha (MvPolynomial.diffOpAlgHom f (hookDelta a ℓ)) =
      MvPolynomial.diffOpAlgHom (hookVarRenameEquiv ha f)
        (MvPolynomial.biexponentDelta (fun j ↦ (cellEq j : ℕ × ℕ))) := by
    rw [← hΔ]
    exact MvPolynomial.rename_diffOpAlgHom (Equiv.sumCongr e e).injective f (hookDelta a ℓ)
  rw [← hdiff]
  exact ⟨fun h ↦ (hookVarRenameEquiv ha).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Canonical $\mathbb{Q}$-algebra isomorphism identifying `HookGHModule a ℓ` with
`(hookDiagram a ℓ).GarsiaHaimanModule` for $1 \le a$. -/
noncomputable def hookGHModuleEquiv {a ℓ : ℕ} (ha : 1 ≤ a) :
    HookGHModule a ℓ ≃ₐ[ℚ] (hookDiagram a ℓ).GarsiaHaimanModule :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (hookIdeal a ℓ)
      ((Ideal.Quotient.mkₐ ℚ (hookDiagram a ℓ).garsiaHaimanIdeal).comp
        (hookVarRenameEquiv ha).toAlgHom)
      fun f hf ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (hookVarRenameEquiv_mem_ideal_iff ha f).mpr hf)
    (Ideal.Quotient.liftₐ (hookDiagram a ℓ).garsiaHaimanIdeal
      ((Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)).comp (hookVarRenameEquiv ha).symm.toAlgHom)
      fun g hg ↦ by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact (hookVarRenameEquiv_mem_ideal_iff ha _).mp (by simpa using hg))
    (by
      ext x; obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (hookVarRenameEquiv ha ((hookVarRenameEquiv ha).symm g)) = _
      simp)
    (by
      ext x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ ((hookVarRenameEquiv ha).symm (hookVarRenameEquiv ha f)) = _
      simp)

/-- Action of `hookGHModuleEquiv ha` on a quotient class `Ideal.Quotient.mk _ f`. -/
@[simp, grind =] theorem hookGHModuleEquiv_mk {a ℓ : ℕ} (ha : 1 ≤ a) (f : HookPoly a ℓ) :
    hookGHModuleEquiv ha (Ideal.Quotient.mk (hookIdeal a ℓ) f) =
      Ideal.Quotient.mk (hookDiagram a ℓ).garsiaHaimanIdeal
        (MvPolynomial.rename
          (Equiv.sumCongr (finCongr (card_hookDiagram ha ℓ).symm)
            (finCongr (card_hookDiagram ha ℓ).symm)) f) := by rfl

end HookGHRealization

/-! ### 2. Orbit Vanishing Ideal `orbitIdeal` and Interpolation Basis `psiOrbitBasis` -/

section OrbitEvaluation

/-- Multi-point evaluation $\mathbb{Q}$-algebra homomorphism sending $f \in \mathbb{Q}[X, Y]$ to
`fun T : HookFilling a ℓ ↦ eval (orbitPoint T) f`. -/
noncomputable def orbitEvalAlgHom (a ℓ : ℕ) : HookPoly a ℓ →ₐ[ℚ] (HookFilling a ℓ → ℚ) :=
  AlgHom.pi (fun T : HookFilling a ℓ ↦ MvPolynomial.aeval (orbitPoint T))

@[simp, grind =] theorem orbitEvalAlgHom_apply (a ℓ : ℕ) (f : HookPoly a ℓ)
    (T : HookFilling a ℓ) :
    orbitEvalAlgHom a ℓ f T = MvPolynomial.eval (orbitPoint T) f := by rfl

/-- Vanishing ideal $J_\mu = \{f \in \mathbb{Q}[X, Y] : \forall T \in \mathrm{SF}(a, 1^\ell),\,
f(p_T) = 0\}$ of the rational hook orbit. -/
noncomputable def orbitIdeal (a ℓ : ℕ) : Ideal (HookPoly a ℓ) :=
  RingHom.ker (orbitEvalAlgHom a ℓ).toRingHom

/-- Coordinate ring quotient $\mathbb{Q}[X, Y] / J_\mu$ of the rational hook orbit. -/
abbrev OrbitQuot (a ℓ : ℕ) : Type := HookPoly a ℓ ⧸ orbitIdeal a ℓ

/-- Membership criterion for `orbitIdeal a ℓ`. -/
@[simp, grind =] theorem mem_orbitIdeal_iff {a ℓ : ℕ} {f : HookPoly a ℓ} :
    f ∈ orbitIdeal a ℓ ↔ ∀ T : HookFilling a ℓ, MvPolynomial.eval (orbitPoint T) f = 0 := by
  rw [orbitIdeal, RingHom.mem_ker, funext_iff]; rfl

/-- Linear independence of `fun S ↦ orbitEvalAlgHom a ℓ (psiPoly ha S)` in `HookFilling a ℓ → ℚ`,
proved via strict upper-triangularity with respect to `orbitKey`. -/
theorem linearIndependent_psiPoly_eval {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    LinearIndependent ℚ
      (fun S : HookFilling a ℓ ↦ orbitEvalAlgHom a ℓ (psiPoly ha S)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc S₁
  by_contra hS₁
  let supp : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ c S ≠ 0)
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ :=
    supp.exists_min_image orbitKey ⟨S₁, Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, hS₁⟩⟩
  have hcS₀ : c S₀ ≠ 0 := (Finset.mem_filter.mp hS₀_mem).2
  have heval0 : (∑ S : HookFilling a ℓ, c S • orbitEvalAlgHom a ℓ (psiPoly ha S)) S₀ = 0 := by
    rw [hc]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single S₀] at heval0
  · simp only [Pi.smul_apply, orbitEvalAlgHom_apply, smul_eq_mul, mul_eq_zero] at heval0
    exact hcS₀ (heval0.resolve_right (eval_orbitPoint_psiPoly_self_ne_zero ha S₀))
  · intro S _ hne_S
    simp only [Pi.smul_apply, orbitEvalAlgHom_apply, smul_eq_mul]
    by_cases hcS : c S = 0
    · simp [hcS]
    · suffices MvPolynomial.eval (orbitPoint S₀) (psiPoly ha S) = 0 by simp [this]
      by_contra hval
      exact not_lt_of_ge (hS₀_min S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcS⟩))
        (orbitKey_lt_of_eval_psiPoly_ne_zero ha hne_S hval)
  · intro hnot; exact absurd (Finset.mem_univ S₀) hnot

/-- The evaluated interpolation polynomials form a $\mathbb{Q}$-basis of `HookFilling a ℓ → ℚ`. -/
noncomputable def psiEvalBasis {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (HookFilling a ℓ → ℚ) :=
  have : Nonempty (HookFilling a ℓ) := ⟨canonicalHookFilling ha⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_psiPoly_eval ha ℓ)
    (Module.finrank_fintype_fun_eq_card ℚ).symm

@[simp, grind =] theorem psiEvalBasis_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (S : HookFilling a ℓ) :
    psiEvalBasis ha ℓ S = orbitEvalAlgHom a ℓ (psiPoly ha S) := by
  have : Nonempty (HookFilling a ℓ) := ⟨canonicalHookFilling ha⟩
  rw [psiEvalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Multi-point evaluation `orbitEvalAlgHom a ℓ` is surjective onto `HookFilling a ℓ → ℚ`
for $1 \le a$. -/
theorem orbitEvalAlgHom_surjective {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Function.Surjective (orbitEvalAlgHom a ℓ) := by
  intro φ
  let w := (psiEvalBasis ha ℓ).repr φ
  refine ⟨∑ S : HookFilling a ℓ, w S • psiPoly ha S, ?_⟩
  have hsum := (psiEvalBasis ha ℓ).sum_repr φ
  simp only [psiEvalBasis_apply] at hsum
  simpa [map_sum, map_smul] using hsum

/-- Induced $\mathbb{Q}$-linear isomorphism `OrbitQuot a ℓ ≃ₗ[ℚ] (HookFilling a ℓ → ℚ)`. -/
noncomputable def orbitEvalQuotEquiv {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    OrbitQuot a ℓ ≃ₗ[ℚ] (HookFilling a ℓ → ℚ) :=
  let L := (orbitEvalAlgHom a ℓ).toLinearMap
  have hker : (orbitIdeal a ℓ).restrictScalars ℚ = LinearMap.ker L := rfl
  (Submodule.quotEquivOfEq _ _ hker).trans
    (LinearMap.quotKerEquivOfSurjective L (orbitEvalAlgHom_surjective ha ℓ))

@[simp, grind =] theorem orbitEvalQuotEquiv_mk {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (f : HookPoly a ℓ) :
    orbitEvalQuotEquiv ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) f) = orbitEvalAlgHom a ℓ f := by
  rfl

/-- The cosets of `psiPoly ha S` modulo `orbitIdeal a ℓ` form a $\mathbb{Q}$-basis of
`OrbitQuot a ℓ`. -/
noncomputable def psiOrbitBasis {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (OrbitQuot a ℓ) :=
  (psiEvalBasis ha ℓ).map (orbitEvalQuotEquiv ha ℓ).symm

@[simp, grind =] theorem psiOrbitBasis_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (S : HookFilling a ℓ) :
    psiOrbitBasis ha ℓ S = Ideal.Quotient.mk (orbitIdeal a ℓ) (psiPoly ha S) := by
  apply (orbitEvalQuotEquiv ha ℓ).injective; simp [psiOrbitBasis]

/-- Finite-dimensionality of `OrbitQuot a ℓ` for $1 \le a$. -/
theorem finiteDimensional_quot_orbitIdeal {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    FiniteDimensional ℚ (OrbitQuot a ℓ) :=
  Module.Finite.of_basis (psiOrbitBasis ha ℓ)

/-- Dimension of `OrbitQuot a ℓ` equals `(a + ℓ).factorial` for $1 \le a$. -/
theorem finrank_quot_orbitIdeal {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.finrank ℚ (OrbitQuot a ℓ) = (a + ℓ).factorial := by
  rw [Module.finrank_eq_card_basis (psiOrbitBasis ha ℓ), card_hookFilling ha]

end OrbitEvaluation

/-! ### 3. Alternating Orbit Functional, Nondegeneracy, and Apolarity in Degree `\le N` -/

section AlternatingFunctional

/-- Alternating orbit linear functional
$\Lambda(P) = \sum_{\sigma \in \mathfrak{S}_{a + \ell}} \mathrm{sgn}(\sigma)\,
P(p_{T_0 \circ \sigma^{-1}})$ on `HookPoly a ℓ`. -/
noncomputable def orbitAltForm {a ℓ : ℕ} (ha : 1 ≤ a) : HookPoly a ℓ →ₗ[ℚ] ℚ :=
  ∑ σ : Equiv.Perm (Fin (a + ℓ)),
    ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      (MvPolynomial.aeval (orbitPoint ((canonicalHookFilling ha).trans σ⁻¹))).toLinearMap

/-- Pointwise evaluation of `orbitAltForm`. -/
theorem orbitAltForm_apply {a ℓ : ℕ} (ha : 1 ≤ a) (P : HookPoly a ℓ) :
    orbitAltForm ha P = ∑ σ : Equiv.Perm (Fin (a + ℓ)),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        MvPolynomial.eval (orbitPoint ((canonicalHookFilling ha).trans σ⁻¹)) P := by
  rw [orbitAltForm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      MvPolynomial.aeval (orbitPoint ((canonicalHookFilling ha).trans σ⁻¹)) P = _
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl

/-- Diagonal $\mathfrak{S}_{a + \ell}$-alternation of `orbitAltForm`. -/
theorem orbitAltForm_bivarDiagRename {a ℓ : ℕ} (ha : 1 ≤ a)
    (τ : Equiv.Perm (Fin (a + ℓ))) (P : HookPoly a ℓ) :
    orbitAltForm ha (MvPolynomial.bivarDiagRename τ P) =
      Equiv.Perm.sign τ • orbitAltForm ha P := by
  rw [orbitAltForm_apply, orbitAltForm_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ,
    smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
  rw [eval_orbitPoint_bivarDiagRename]
  have htrans : ((canonicalHookFilling (ℓ := ℓ) ha).trans σ⁻¹).trans τ⁻¹ =
      (canonicalHookFilling ha).trans (σ * τ)⁻¹ := by
    ext c; simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℚ) =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) * ((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm ((Equiv.Perm.sign σ : ℤ) : ℚ),
      ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  change ((Equiv.Perm.sign σ : ℤ) : ℚ) * _ =
    ((Equiv.Perm.sign τ : ℤ) : ℚ) * (((Equiv.Perm.sign (σ * τ) : ℤ) : ℚ) * _)
  rw [htrans, hsign, mul_assoc]; rfl

/-- Nondegeneracy characterization: `f ∈ orbitIdeal a ℓ` if and only if
`orbitAltForm ha (q * f) = 0` for all polynomials `q`. -/
theorem mem_orbitIdeal_iff_forall_orbitAltForm_mul_eq_zero {a ℓ : ℕ} (ha : 1 ≤ a)
    (f : HookPoly a ℓ) :
    f ∈ orbitIdeal a ℓ ↔ ∀ q : HookPoly a ℓ, orbitAltForm ha (q * f) = 0 := by
  constructor
  · intro hf q; rw [orbitAltForm_apply]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [map_mul, mem_orbitIdeal_iff.mp hf _, mul_zero, mul_zero]
  · intro h
    rw [mem_orbitIdeal_iff]
    intro T₁
    classical
    obtain ⟨q, hq⟩ := orbitEvalAlgHom_surjective ha ℓ (fun T ↦ if T = T₁ then 1 else 0)
    let T₀ := canonicalHookFilling (ℓ := ℓ) ha
    let σ₁ : Equiv.Perm (Fin (a + ℓ)) := T₁.symm.trans T₀
    have hT₁ : T₀.trans σ₁⁻¹ = T₁ := by ext c; simp [Equiv.Perm.inv_def, σ₁, T₀]
    have h0 := h q
    rw [orbitAltForm_apply, Finset.sum_eq_single σ₁] at h0
    · have hq₁ : MvPolynomial.eval (orbitPoint T₁) q = 1 := by
        have hfun := congrFun hq T₁
        rw [orbitEvalAlgHom_apply, ite_eq_left rfl] at hfun
        exact hfun
      rw [map_mul, hT₁, hq₁, one_mul, mul_eq_zero] at h0
      exact h0.resolve_left (Int.cast_ne_zero.mpr (Units.ne_zero _))
    · intro σ _ hne
      have hT_ne : T₀.trans σ⁻¹ ≠ T₁ := fun heq ↦ hne <| Equiv.ext fun k ↦ by
        have hsymm := congrArg (fun E : HookFilling a ℓ ↦ T₀ (E.symm k)) heq
        simpa [Equiv.Perm.inv_def, σ₁, T₀] using hsymm
      have hqσ : MvPolynomial.eval (orbitPoint (T₀.trans σ⁻¹)) q = 0 := by
        have hfun := congrFun hq (T₀.trans σ⁻¹)
        rw [orbitEvalAlgHom_apply, ite_eq_right hT_ne] at hfun
        exact hfun
      rw [map_mul, hqσ, zero_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ σ₁) hnot

private noncomputable def orbitPairingRight {a ℓ : ℕ} (ha : 1 ≤ a)
    (u : HookPoly a ℓ) : OrbitQuot a ℓ →ₗ[ℚ] ℚ :=
  Submodule.liftQ ((orbitIdeal a ℓ).restrictScalars ℚ)
    ((orbitAltForm ha).comp (LinearMap.mulLeft ℚ u))
    fun v hv ↦ (mem_orbitIdeal_iff_forall_orbitAltForm_mul_eq_zero ha v).mp hv u

private noncomputable def orbitPairingLinear {a ℓ : ℕ} (ha : 1 ≤ a) :
    HookPoly a ℓ →ₗ[ℚ] Module.Dual ℚ (OrbitQuot a ℓ) where
  toFun := orbitPairingRight ha
  map_add' u₁ u₂ := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    change orbitAltForm ha ((u₁ + u₂) * v) = orbitAltForm ha (u₁ * v) + orbitAltForm ha (u₂ * v)
    rw [add_mul, map_add]
  map_smul' c u := LinearMap.ext fun x ↦ by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    change orbitAltForm ha ((c • u) * v) = c • orbitAltForm ha (u * v)
    rw [smul_mul_assoc, map_smul]

/-- Symmetric bilinear pairing `B(mk u, mk v) = orbitAltForm ha (u * v)` on `OrbitQuot a ℓ`. -/
noncomputable def orbitPairing {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    OrbitQuot a ℓ →ₗ[ℚ] Module.Dual ℚ (OrbitQuot a ℓ) :=
  Submodule.liftQ ((orbitIdeal a ℓ).restrictScalars ℚ) (orbitPairingLinear ha) fun u hu ↦
    LinearMap.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
      change orbitAltForm ha (u * v) = 0
      rw [mul_comm]
      exact (mem_orbitIdeal_iff_forall_orbitAltForm_mul_eq_zero ha u).mp hu v

@[simp, grind =] theorem orbitPairing_mk {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (u v : HookPoly a ℓ) :
    orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) u)
      (Ideal.Quotient.mk (orbitIdeal a ℓ) v) = orbitAltForm ha (u * v) := by rfl

/-- Symmetry of `orbitPairing ha ℓ`. -/
theorem orbitPairing_symm {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) (x y : OrbitQuot a ℓ) :
    orbitPairing ha ℓ x y = orbitPairing ha ℓ y x := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [orbitPairing_mk, orbitPairing_mk, mul_comm]

/-- `orbitPairing ha ℓ` is injective into `Module.Dual ℚ (OrbitQuot a ℓ)`. -/
theorem orbitPairing_injective {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Function.Injective (orbitPairing ha ℓ) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem,
    mem_orbitIdeal_iff_forall_orbitAltForm_mul_eq_zero ha]
  intro q
  have h0 := LinearMap.congr_fun hx (Ideal.Quotient.mk (orbitIdeal a ℓ) q)
  rw [orbitPairing_mk, mul_comm] at h0
  exact h0

private noncomputable def orbitPairingEquiv {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    OrbitQuot a ℓ ≃ₗ[ℚ] Module.Dual ℚ (OrbitQuot a ℓ) := by
  have : FiniteDimensional ℚ (OrbitQuot a ℓ) := finiteDimensional_quot_orbitIdeal ha ℓ
  refine LinearEquiv.ofBijective (orbitPairing ha ℓ) ⟨orbitPairing_injective ha ℓ, ?_⟩
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj (orbitPairing_injective ha ℓ), Subspace.dual_finrank_eq]

private noncomputable def orbitOrthogonal {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (W : Submodule ℚ (OrbitQuot a ℓ)) : Submodule ℚ (OrbitQuot a ℓ) :=
  W.dualAnnihilator.map (orbitPairingEquiv ha ℓ).symm.toLinearMap

private theorem mem_orbitOrthogonal_iff {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    {W : Submodule ℚ (OrbitQuot a ℓ)} {x : OrbitQuot a ℓ} :
    x ∈ orbitOrthogonal ha ℓ W ↔ ∀ w ∈ W, orbitPairing ha ℓ x w = 0 := by
  rw [orbitOrthogonal, Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩ w hw
    have happ := LinearMap.congr_fun ((orbitPairingEquiv ha ℓ).apply_symm_apply φ) w
    exact happ.trans ((Submodule.mem_dualAnnihilator φ).mp hφ w hw)
  · intro hx
    refine ⟨orbitPairingEquiv ha ℓ x, ?_, (orbitPairingEquiv ha ℓ).symm_apply_apply x⟩
    rw [Submodule.mem_dualAnnihilator]; exact hx

private theorem finrank_add_finrank_orbitOrthogonal {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (W : Submodule ℚ (OrbitQuot a ℓ)) :
    Module.finrank ℚ W + Module.finrank ℚ (orbitOrthogonal ha ℓ W) = (a + ℓ).factorial := by
  have : FiniteDimensional ℚ (OrbitQuot a ℓ) := finiteDimensional_quot_orbitIdeal ha ℓ
  rw [orbitOrthogonal, LinearEquiv.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq,
    finrank_quot_orbitIdeal ha ℓ]

/-! #### Monomial Determinant Analysis, Block-Vandermonde, and Apolarity -/

private noncomputable def orbitMonomialMatrix {a ℓ : ℕ} (ha : 1 ≤ a)
    (p : Fin (a + ℓ) → ℕ × ℕ) : Matrix (Fin (a + ℓ)) (Fin (a + ℓ)) ℚ :=
  Matrix.of fun i j ↦
    (rowOf (canonicalHookFilling ha) i : ℚ) ^ (p j).1 *
      (colOf (canonicalHookFilling ha) i : ℚ) ^ (p j).2

private lemma orbitAltForm_monomial_eq_det {a ℓ : ℕ} (ha : 1 ≤ a)
    (m : Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ) :
    orbitAltForm ha (MvPolynomial.monomial m 1) =
      (orbitMonomialMatrix ha (fun j ↦ (m (.inl j), m (.inr j)))).det := by
  rw [orbitAltForm_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul]; congr 1
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [orbitMonomialMatrix]

private lemma eval_canonical_hookDelta_eq_det {a ℓ : ℕ} (ha : 1 ≤ a) :
    MvPolynomial.eval (orbitPoint (canonicalHookFilling ha)) (hookDelta a ℓ) =
      (orbitMonomialMatrix ha (hookCells a ℓ)).det := by
  rw [hookDelta_def, MvPolynomial.biexponentDelta_def, RingHom.map_det]
  congr 1; ext i j; simp [orbitMonomialMatrix]

/-- Evaluating `hookDelta a ℓ` at `orbitPoint (canonicalHookFilling ha)` yields a nonzero rational
number (product of row and column Vandermonde determinants). -/
theorem eval_orbitPoint_hookDelta_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) :
    MvPolynomial.eval (orbitPoint (canonicalHookFilling ha)) (hookDelta a ℓ) ≠ 0 := by
  rw [eval_canonical_hookDelta_eq_det ha, ← Matrix.det_reindex_self finSumFinEquiv.symm]
  let B₁₁ : Matrix (Fin a) (Fin a) ℚ := Matrix.vandermonde (fun i : Fin a ↦ (i.1 : ℚ))
  let B₂₁ : Matrix (Fin ℓ) (Fin a) ℚ :=
    Matrix.of fun r j ↦ ((r.1 + 1 : ℕ) : ℚ) ^ (0 : ℕ) * (0 : ℚ) ^ j.1
  let D₂ : Matrix (Fin ℓ) (Fin ℓ) ℚ := Matrix.diagonal (fun r : Fin ℓ ↦ ((r.1 + 1 : ℕ) : ℚ))
  let V₂ : Matrix (Fin ℓ) (Fin ℓ) ℚ := Matrix.vandermonde (fun r : Fin ℓ ↦ ((r.1 + 1 : ℕ) : ℚ))
  have hblocks : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (orbitMonomialMatrix ha (hookCells a ℓ)) =
      Matrix.fromBlocks B₁₁ 0 B₂₁ (D₂ * V₂) := by
    ext x y
    rcases x with i | r <;> rcases y with j | s
    · simp [Matrix.reindex_apply, orbitMonomialMatrix, rowOf_canonicalHookFilling ha,
        colOf_canonicalHookFilling ha, hookCells_def, i.2, j.2, B₁₁]
    · have hs_not_lt : ¬ (a + s.1 < a) := by omega
      simp [Matrix.reindex_apply, orbitMonomialMatrix, rowOf_canonicalHookFilling ha,
        colOf_canonicalHookFilling ha, hookCells_def, i.2, hs_not_lt]
    · have hr_not_lt : ¬ (a + r.1 < a) := by omega
      simp [Matrix.reindex_apply, orbitMonomialMatrix, rowOf_canonicalHookFilling ha,
        colOf_canonicalHookFilling ha, hookCells_def, hr_not_lt, j.2, B₂₁]
    · have hr_not_lt : ¬ (a + r.1 < a) := by omega
      have hs_not_lt : ¬ (a + s.1 < a) := by omega
      simp [Matrix.reindex_apply, orbitMonomialMatrix, rowOf_canonicalHookFilling ha,
        colOf_canonicalHookFilling ha, hookCells_def, hr_not_lt, hs_not_lt, D₂, V₂, pow_succ']
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
      Fin.ext (Nat.cast_injective (R := ℚ) h)
  · rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro r _; exact_mod_cast Nat.succ_ne_zero r.1
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ h ↦
      Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := ℚ) h))

private lemma sum_finset_pos_ge :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ x ∈ s, 1 ≤ x) →
      k * (k + 1) / 2 ≤ ∑ x ∈ s, x ∧
        (∑ x ∈ s, x = k * (k + 1) / 2 → s = Finset.Ico 1 (k + 1)) := by
  intro k; induction k with
  | zero => intro s hs _; rw [Finset.card_eq_zero.mp hs]; simp
  | succ k ih =>
    intro s hs hpos
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    let s' := s.erase m
    have hs'_card : s'.card = k := by rw [Finset.card_erase_of_mem hm_mem, hs]; rfl
    obtain ⟨hge, heq_imp⟩ := ih s' hs'_card (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx))
    have hs'_sub : s' ⊆ Finset.Ico 1 m := fun x hx ↦ by
      obtain ⟨hx_ne, hx_in⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_Ico.mpr ⟨hpos x hx_in, lt_of_le_of_ne (Finset.le_max' s x hx_in) hx_ne⟩
    have hm_ge : k + 1 ≤ m := by
      have hcard_le := Finset.card_le_card hs'_sub
      rw [hs'_card, Nat.card_Ico] at hcard_le
      have hm1 : 1 ≤ m := hpos m hm_mem; omega
    have hsum_s : ∑ x ∈ s, x = (∑ x ∈ s', x) + m :=
      (Finset.add_sum_erase s id hm_mem).symm.trans (add_comm _ _)
    have htri : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 1 + 1) / 2 := by
      obtain ⟨q, hq⟩ : ∃ q, k * (k + 1) = 2 * q := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * j + 1), by ring⟩
        · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
      have hstep : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      have hq2 : (k + 1) * (k + 1 + 1) = 2 * (q + (k + 1)) := by omega
      rw [hq, hq2, Nat.mul_div_right _ (by decide : 0 < 2),
        Nat.mul_div_right _ (by decide : 0 < 2)]
    refine ⟨by omega, fun hsum_eq ↦ ?_⟩
    have hm_eq : m = k + 1 := by omega
    have hs'_eq : s' = Finset.Ico 1 (k + 1) := heq_imp (by omega)
    have hins : insert m s' = s := Finset.insert_erase hm_mem
    rw [← hins, hs'_eq, hm_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega

private lemma orbitMonomialMatrix_det_analysis {a ℓ : ℕ} (ha : 1 ≤ a)
    (p : Fin (a + ℓ) → ℕ × ℕ) (hdet : (orbitMonomialMatrix ha p).det ≠ 0) :
    (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY ≤
        ∑ j : Fin (a + ℓ), ((p j).1 + (p j).2) ∧
      (∑ j : Fin (a + ℓ), ((p j).1 + (p j).2) =
          (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY →
        ∃ τ : Equiv.Perm (Fin (a + ℓ)), p = hookCells a ℓ ∘ τ) := by
  classical
  let T₀ := canonicalHookFilling (ℓ := ℓ) ha
  have hinj_p : Function.Injective p := fun j₁ j₂ hp ↦ by
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun i ↦ by simp [orbitMonomialMatrix, hp])
  have hex_perm : ∃ π : Equiv.Perm (Fin (a + ℓ)),
      ∀ j : Fin (a + ℓ), orbitMonomialMatrix ha p (π j) j ≠ 0 := by
    by_contra hall; push Not at hall; refine hdet ?_
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    obtain ⟨j, hj⟩ := hall π
    have hprod0 : (∏ i : Fin (a + ℓ), orbitMonomialMatrix ha p (π i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hprod0, smul_zero]
  obtain ⟨π, hπ⟩ := hex_perm
  have hp_orth : ∀ j : Fin (a + ℓ), (p j).1 = 0 ∨ (p j).2 = 0 := fun j ↦ by
    by_contra hboth; push Not at hboth
    have hent := hπ j; simp only [orbitMonomialMatrix, Matrix.of_apply] at hent
    rcases rowOf_eq_zero_or_colOf_eq_zero T₀ (π j) with hr0 | hc0
    · rw [hr0, Nat.cast_zero, zero_pow hboth.1, zero_mul] at hent; exact hent rfl
    · rw [hc0, Nat.cast_zero, zero_pow hboth.2, mul_zero] at hent; exact hent rfl
  let SX : Finset (Fin (a + ℓ)) := Finset.univ.filter (fun j ↦ 1 ≤ (p j).1)
  let SY : Finset (Fin (a + ℓ)) := Finset.univ.filter (fun j ↦ 1 ≤ (p j).2)
  let SZ : Finset (Fin (a + ℓ)) := Finset.univ.filter (fun j ↦ (p j).1 = 0 ∧ (p j).2 = 0)
  have hSX_le : SX.card ≤ ℓ := by
    refine (Finset.card_le_card_of_injOn π (fun j hj ↦ ?_) π.injective.injOn).trans
      (card_filter_one_le_rowOf ha T₀).le
    have h1 : 1 ≤ (p j).1 := (Finset.mem_filter.mp hj).2
    have hent := hπ j; simp only [orbitMonomialMatrix, Matrix.of_apply] at hent
    have hne : rowOf T₀ (π j) ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero, zero_pow (by omega), zero_mul] at hent; exact hent rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hSY_le : SY.card ≤ a - 1 := by
    refine (Finset.card_le_card_of_injOn π (fun j hj ↦ ?_) π.injective.injOn).trans
      (card_filter_one_le_colOf ha T₀).le
    have h2 : 1 ≤ (p j).2 := (Finset.mem_filter.mp hj).2
    have hent := hπ j; simp only [orbitMonomialMatrix, Matrix.of_apply] at hent
    have hne : colOf T₀ (π j) ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero, zero_pow (by omega), mul_zero] at hent; exact hent rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hSZ_le : SZ.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
    exact hinj_p (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
  have hpart_card : SX.card + SY.card + SZ.card = a + ℓ := by
    have hdisj_XY : Disjoint SX SY := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have := (Finset.mem_filter.mp hj1).2; have := (Finset.mem_filter.mp hj2).2
      rcases hp_orth j with h | h <;> omega
    have hdisj_XYZ : Disjoint (SX ∪ SY) SZ := by
      rw [Finset.disjoint_left]; intro j hj12 hj3
      have := (Finset.mem_filter.mp hj3).2
      rcases Finset.mem_union.mp hj12 with hj1 | hj2
      · have := (Finset.mem_filter.mp hj1).2; omega
      · have := (Finset.mem_filter.mp hj2).2; omega
    have hunion : (SX ∪ SY) ∪ SZ = Finset.univ := by
      ext j
      simp only [SX, SY, SZ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_XYZ, Finset.card_union_of_disjoint hdisj_XY,
      Finset.card_fin] at hc
    exact hc
  have hSX_card : SX.card = ℓ := by omega
  have hSY_card : SY.card = a - 1 := by omega
  have hinj_X : Set.InjOn (fun j ↦ (p j).1) ↑SX := fun j₁ hj₁ j₂ hj₂ heq ↦
    hinj_p (Prod.ext heq
      (((hp_orth j₁).resolve_left (by have := (Finset.mem_filter.mp hj₁).2; omega)).trans
        ((hp_orth j₂).resolve_left (by have := (Finset.mem_filter.mp hj₂).2; omega)).symm))
  have hinj_Y : Set.InjOn (fun j ↦ (p j).2) ↑SY := fun j₁ hj₁ j₂ hj₂ heq ↦
    hinj_p (Prod.ext
      (((hp_orth j₁).resolve_right (by have := (Finset.mem_filter.mp hj₁).2; omega)).trans
        ((hp_orth j₂).resolve_right (by have := (Finset.mem_filter.mp hj₂).2; omega)).symm) heq)
  let ImgX := SX.image (fun j ↦ (p j).1)
  let ImgY := SY.image (fun j ↦ (p j).2)
  obtain ⟨hsumX_ge, hsumX_eq_imp⟩ :=
    sum_finset_pos_ge ℓ ImgX ((Finset.card_image_of_injOn hinj_X).trans hSX_card) fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hj).2
  obtain ⟨hsumY_ge, hsumY_eq_imp⟩ :=
    sum_finset_pos_ge (a - 1) ImgY ((Finset.card_image_of_injOn hinj_Y).trans hSY_card)
      fun y hy ↦ by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp hj).2
  have hsumX_tot : ∑ x ∈ ImgX, x = ∑ j : Fin (a + ℓ), (p j).1 := by
    rw [Finset.sum_image hinj_X]
    refine Finset.sum_subset (Finset.subset_univ SX) fun j _ hj ↦ ?_
    simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  have hsumY_tot : ∑ y ∈ ImgY, y = ∑ j : Fin (a + ℓ), (p j).2 := by
    rw [Finset.sum_image hinj_Y]
    refine Finset.sum_subset (Finset.subset_univ SY) fun j _ hj ↦ ?_
    simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  have htot_split : ∑ j : Fin (a + ℓ), ((p j).1 + (p j).2) =
      (∑ j : Fin (a + ℓ), (p j).1) + (∑ j : Fin (a + ℓ), (p j).2) := Finset.sum_add_distrib
  have hbX := garsiaHaimanBidegX_hookDiagram ha ℓ
  have hbY : (hookDiagram a ℓ).garsiaHaimanBidegY = (a - 1) * (a - 1 + 1) / 2 := by
    rw [garsiaHaimanBidegY_hookDiagram ha ℓ, Nat.sub_add_cancel ha]
  refine ⟨by omega, fun htot_eq ↦ ?_⟩
  have hImgX_eq : ImgX = Finset.Ico 1 (ℓ + 1) := hsumX_eq_imp (by omega)
  have hImgY_eq : ImgY = Finset.Ico 1 a := by
    have h := hsumY_eq_imp (by omega); rwa [Nat.sub_add_cancel ha] at h
  have hp_mem_cells : ∀ j : Fin (a + ℓ), p j ∈ hookDiagram a ℓ := fun j ↦ by
    rw [mem_hookDiagram_iff ha]
    rcases Nat.eq_zero_or_pos (p j).1 with hp10 | hp1pos
    · rcases Nat.eq_zero_or_pos (p j).2 with hp20 | hp2pos
      · exact Or.inl ⟨hp10, by omega⟩
      · have hmemY : (p j).2 ∈ ImgY :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp2pos⟩)
        rw [hImgY_eq, Finset.mem_Ico] at hmemY; exact Or.inl ⟨hp10, hmemY.2⟩
    · have hp20 : (p j).2 = 0 := (hp_orth j).resolve_left (by omega)
      have hmemX : (p j).1 ∈ ImgX :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp1pos⟩)
      rw [hImgX_eq, Finset.mem_Ico] at hmemX; exact Or.inr ⟨hp20, hmemX.2⟩
  let pToCells : Fin (a + ℓ) → ↥(hookDiagram a ℓ).cells :=
    fun j ↦ ⟨p j, (YoungDiagram.mem_cells _).mpr (hp_mem_cells j)⟩
  have hp_bij : Function.Bijective pToCells :=
    (Fintype.bijective_iff_injective_and_card pToCells).mpr
      ⟨fun _ _ h ↦ hinj_p (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe, ← YoungDiagram.card, card_hookDiagram ha]⟩
  let τ : Equiv.Perm (Fin (a + ℓ)) := (Equiv.ofBijective pToCells hp_bij).trans T₀
  refine ⟨τ, funext fun j ↦ ?_⟩
  change p j = hookCells a ℓ (T₀ (pToCells j))
  rw [hookCells_eq_canonicalHookFilling ha]
  change p j = (T₀.symm (T₀ (pToCells j)) : ℕ × ℕ)
  rw [Equiv.symm_apply_apply]

/-- `orbitAltForm ha` vanishes on every monomial of total degree strictly below `b(μ) + b(μ')`. -/
theorem orbitAltForm_monomial_eq_zero_of_degree_lt {a ℓ : ℕ} (ha : 1 ≤ a)
    {m : Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ}
    (hm : m.degree < (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) :
    orbitAltForm ha (MvPolynomial.monomial m 1) = 0 := by
  by_contra hne
  rw [orbitAltForm_monomial_eq_det ha] at hne
  have hle := (orbitMonomialMatrix_det_analysis ha _ hne).1
  dsimp only at hle
  have hdeg : m.degree = ∑ j : Fin (a + ℓ), (m (.inl j) + m (.inr j)) := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finset.sum_add_distrib]
  omega

/-- `orbitAltForm ha` vanishes on every polynomial whose support monomials all have total degree
strictly below `b(μ) + b(μ')`. -/
theorem orbitAltForm_eq_zero_of_totalDegree_lt {a ℓ : ℕ} (ha : 1 ≤ a) {P : HookPoly a ℓ}
    (hP : ∀ m ∈ P.support,
      m.degree < (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) :
    orbitAltForm ha P = 0 := by
  classical
  rw [P.as_sum, map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hsmul : MvPolynomial.monomial m (P.coeff m) =
      (P.coeff m) • (MvPolynomial.monomial m 1 : HookPoly a ℓ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, orbitAltForm_monomial_eq_zero_of_degree_lt ha (hP m hm), smul_zero]

private def hookFactorialProd (a ℓ : ℕ) : ℚ :=
  ∏ k : Fin (a + ℓ), (((hookCells a ℓ k).1.factorial : ℚ) * ((hookCells a ℓ k).2.factorial : ℚ))

private lemma hookFactorialProd_ne_zero (a ℓ : ℕ) : hookFactorialProd a ℓ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma coeff_hookDelta_perm {a ℓ : ℕ} (ha : 1 ≤ a) (m : Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ) :
    (∀ τ : Equiv.Perm (Fin (a + ℓ)),
      (∀ j, (m (.inl j), m (.inr j)) = hookCells a ℓ (τ j)) →
      (hookDelta a ℓ).coeff m = ((Equiv.Perm.sign τ : ℤ) : ℚ)) ∧
    ((¬ ∃ τ : Equiv.Perm (Fin (a + ℓ)),
        ∀ j, (m (.inl j), m (.inr j)) = hookCells a ℓ (τ j)) → (hookDelta a ℓ).coeff m = 0) := by
  classical
  let expσ : Equiv.Perm (Fin (a + ℓ)) → (Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ) := fun σ ↦
    ∑ i : Fin (a + ℓ), (Finsupp.single (.inl (σ i)) (hookCells a ℓ i).1 +
      Finsupp.single (.inr (σ i)) (hookCells a ℓ i).2)
  have hexp_inl : ∀ σ k, expσ σ (.inl (σ k)) = (hookCells a ℓ k).1 := fun σ k ↦ by
    simp [expσ, Finsupp.single_apply, σ.injective.eq_iff]
  have hexp_inr : ∀ σ k, expσ σ (.inr (σ k)) = (hookCells a ℓ k).2 := fun σ k ↦ by
    simp [expσ, Finsupp.single_apply, σ.injective.eq_iff]
  have hΔ_sum : hookDelta a ℓ = ∑ σ : Equiv.Perm (Fin (a + ℓ)),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) • MvPolynomial.monomial (expσ σ) 1 := by
    rw [hookDelta_def, MvPolynomial.biexponentDelta_def, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]; congr 1
    have hterm : ∀ i : Fin (a + ℓ), (MvPolynomial.X (.inl (σ i)) ^ (hookCells a ℓ i).1 *
        MvPolynomial.X (.inr (σ i)) ^ (hookCells a ℓ i).2 : HookPoly a ℓ) =
        MvPolynomial.monomial (Finsupp.single (.inl (σ i)) (hookCells a ℓ i).1 +
          Finsupp.single (.inr (σ i)) (hookCells a ℓ i).2) 1 := fun i ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    simp_rw [Matrix.of_apply, hterm]
    have hprod_mon : ∀ (s : Finset (Fin (a + ℓ)))
        (f : Fin (a + ℓ) → Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ),
        (∏ i ∈ s, (MvPolynomial.monomial (f i) 1 : HookPoly a ℓ)) =
          MvPolynomial.monomial (∑ i ∈ s, f i) 1 := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hxs ih =>
        rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact hprod_mon Finset.univ _
  refine ⟨fun τ hτ ↦ ?_, fun hnot ↦ ?_⟩
  · rw [hΔ_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single τ⁻¹]
    · have hm_eq : expσ τ⁻¹ = m := by
        ext w; rcases w with j | j
        · have := hexp_inl τ⁻¹ (τ j); simp at this
          exact this.trans (congrArg Prod.fst (hτ j)).symm
        · have := hexp_inr τ⁻¹ (τ j); simp at this
          exact this.trans (congrArg Prod.snd (hτ j)).symm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left hm_eq,
        Equiv.Perm.sign_inv, smul_eq_mul, mul_one]
    · intro σ _ hne
      have hexp_ne : expσ σ ≠ m := fun heq ↦ hne <| Equiv.ext fun k ↦ by
        have h1 := DFunLike.congr_fun heq (.inl (σ k))
        have h2 := DFunLike.congr_fun heq (.inr (σ k))
        rw [hexp_inl] at h1; rw [hexp_inr] at h2
        have hk := hookCells_injective ha ℓ
          ((hτ (σ k)).symm.trans (Prod.ext h1.symm h2.symm))
        have hinv : τ⁻¹ k = σ k := by conv_lhs => rw [← hk]; simp
        exact hinv.symm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right hexp_ne, smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ τ⁻¹) hmem
  · rw [hΔ_sum, MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hexp_ne : expσ σ ≠ m := fun heq ↦ hnot ⟨σ⁻¹, fun j ↦ by
      have h1 := DFunLike.congr_fun heq.symm (.inl j)
      have h2 := DFunLike.congr_fun heq.symm (.inr j)
      have hσj : σ (σ⁻¹ j) = j := by simp
      conv_rhs at h1 => rw [← hσj, hexp_inl]
      conv_rhs at h2 => rw [← hσj, hexp_inr]
      exact Prod.ext h1 h2⟩
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_right hexp_ne, smul_zero]

private lemma orbitAltForm_eq_const_diffOp_of_totalDegree_le {a ℓ : ℕ} (ha : 1 ≤ a)
    {P : HookPoly a ℓ} (hP : P.totalDegree ≤
      (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) :
    orbitAltForm ha P * hookFactorialProd a ℓ =
      MvPolynomial.eval (orbitPoint (canonicalHookFilling ha)) (hookDelta a ℓ) *
        MvPolynomial.constantCoeff (MvPolynomial.diffOpAlgHom P (hookDelta a ℓ)) := by
  classical
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  have hmon_case : ∀ (m : Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ), m.degree ≤ N →
      orbitAltForm ha (MvPolynomial.monomial m 1) * hookFactorialProd a ℓ =
        MvPolynomial.eval (orbitPoint (canonicalHookFilling ha)) (hookDelta a ℓ) *
          MvPolynomial.constantCoeff
            (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) (hookDelta a ℓ)) := by
    intro m hm_le; rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
    · rw [orbitAltForm_monomial_eq_zero_of_degree_lt ha hm_lt, zero_mul]
      have hhom : (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1)
          (hookDelta a ℓ)).IsHomogeneous (N - m.degree) :=
        isHomogeneous_diffOpAlgHom (MvPolynomial.isHomogeneous_monomial _ rfl)
          (isHomogeneous_hookDelta ha) hm_le
      have hcc0 : MvPolynomial.constantCoeff
          (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) (hookDelta a ℓ)) = 0 := by
        change (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) (hookDelta a ℓ)).coeff 0 = 0
        by_contra hne; have hw := hhom hne; simp only [map_zero] at hw; omega
      rw [hcc0, mul_zero]
    · let p : Fin (a + ℓ) → ℕ × ℕ := fun j ↦ (m (.inl j), m (.inr j))
      rw [constantCoeff_diffOp_homogeneous_eq (isHomogeneous_hookDelta ha) hm_eq]
      by_cases hperm : ∃ τ : Equiv.Perm (Fin (a + ℓ)), p = hookCells a ℓ ∘ τ
      · obtain ⟨τ, hτ⟩ := hperm
        have halt : orbitAltForm ha (MvPolynomial.monomial m 1) =
            ((Equiv.Perm.sign τ : ℤ) : ℚ) *
              MvPolynomial.eval (orbitPoint (canonicalHookFilling ha)) (hookDelta a ℓ) := by
          rw [orbitAltForm_monomial_eq_det ha, eval_canonical_hookDelta_eq_det ha]
          change (orbitMonomialMatrix ha p).det = _
          have hsub : orbitMonomialMatrix ha p =
              (orbitMonomialMatrix ha (hookCells a ℓ)).submatrix id τ := by
            ext i j; simp [orbitMonomialMatrix, hτ]
          rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
            Matrix.det_transpose]
        have hcoeff := (coeff_hookDelta_perm ha m).1 τ (fun j ↦ congrFun hτ j)
        have hfac : (∏ v : Fin (a + ℓ) ⊕ Fin (a + ℓ), ((m v).factorial : ℚ)) =
            hookFactorialProd a ℓ := by
          rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, hookFactorialProd]
          have hfac_j : ∀ j : Fin (a + ℓ),
              ((m (.inl j)).factorial : ℚ) * ((m (.inr j)).factorial : ℚ) =
                ((hookCells a ℓ (τ j)).1.factorial : ℚ) *
                  ((hookCells a ℓ (τ j)).2.factorial : ℚ) := fun j ↦ by
            have hj := congrFun hτ j
            change ((p j).1.factorial : ℚ) * ((p j).2.factorial : ℚ) = _; rw [hj]; rfl
          simp_rw [hfac_j]; exact Equiv.prod_comp τ
            (fun k ↦ ((hookCells a ℓ k).1.factorial : ℚ) * ((hookCells a ℓ k).2.factorial : ℚ))
        rw [halt, hcoeff, hfac]; ring
      · have hdet0 : (orbitMonomialMatrix ha p).det = 0 := by
          by_contra hdet_ne
          have hsum_deg : ∑ j : Fin (a + ℓ), ((p j).1 + (p j).2) = N := by
            rw [← hm_eq, Finsupp.degree_eq_sum, Fintype.sum_sum_type, Finset.sum_add_distrib]
          exact hperm ((orbitMonomialMatrix_det_analysis ha p hdet_ne).2 hsum_deg)
        have hcoeff0 := (coeff_hookDelta_perm ha m).2 (fun ⟨τ, hτ⟩ ↦ hperm ⟨τ, funext hτ⟩)
        rw [orbitAltForm_monomial_eq_det ha, hdet0, zero_mul, hcoeff0, zero_mul, mul_zero]
  rw [P.as_sum, map_sum, Finset.sum_mul, map_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : m.degree ≤ N := by
    have hle := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
    rw [Finsupp.degree_eq_sum]; exact hle.trans hP
  have hsm : MvPolynomial.monomial m (P.coeff m) =
      (P.coeff m) • (MvPolynomial.monomial m 1 : HookPoly a ℓ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, map_smul, LinearMap.smul_apply, MvPolynomial.constantCoeff_smul,
    smul_eq_mul, smul_eq_mul, mul_assoc, hmon_case m hm_deg]; ring

end AlternatingFunctional

/-! ### 4. Degree Filtration Squeeze and the ARR Artin Basis Theorem -/

section ArtinBasis

private noncomputable def orbitFiltration (a ℓ d : ℕ) : Submodule ℚ (OrbitQuot a ℓ) :=
  (MvPolynomial.restrictTotalDegree (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ d).map
    (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)).toLinearMap

private noncomputable def psiFiltration {a : ℕ} (ha : 1 ≤ a) (ℓ d : ℕ) :
    Submodule ℚ (OrbitQuot a ℓ) :=
  Submodule.span ℚ ((psiOrbitBasis ha ℓ) '' {S : HookFilling a ℓ | hookInvDeg ha S ≤ d})

private lemma psiFiltration_le_orbitFiltration {a : ℕ} (ha : 1 ≤ a) (ℓ d : ℕ) :
    psiFiltration ha ℓ d ≤ orbitFiltration a ℓ d := by
  rw [psiFiltration, Submodule.span_le]; rintro _ ⟨S, hS, rfl⟩
  rw [SetLike.mem_coe, psiOrbitBasis_apply, orbitFiltration, Submodule.mem_map]
  refine ⟨psiPoly ha S, ?_, rfl⟩
  have hmem := psiPoly_mem_restrictTotalDegree ha S
  rw [MvPolynomial.mem_restrictTotalDegree] at hmem ⊢; exact hmem.trans hS

private lemma finrank_psiFiltration {a : ℕ} (ha : 1 ≤ a) (ℓ d : ℕ) :
    Module.finrank ℚ (psiFiltration ha ℓ d) =
      (Finset.univ.filter (fun S : HookFilling a ℓ ↦ hookInvDeg ha S ≤ d)).card := by
  classical
  let s : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ hookInvDeg ha S ≤ d)
  have hset : ((psiOrbitBasis ha ℓ) '' {S : HookFilling a ℓ | hookInvDeg ha S ≤ d}) =
      Set.range ((psiOrbitBasis ha ℓ) ∘ (Subtype.val : ↥s → HookFilling a ℓ)) := by ext v; simp [s]
  rw [psiFiltration, hset,
    finrank_span_eq_card ((psiOrbitBasis ha ℓ).linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_coe]

private lemma finrank_psiFiltration_add_complement {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) {u v : ℕ}
    (huv : u + v + 1 = (hookDiagram a ℓ).garsiaHaimanBidegX +
      (hookDiagram a ℓ).garsiaHaimanBidegY) :
    Module.finrank ℚ (psiFiltration ha ℓ u) + Module.finrank ℚ (psiFiltration ha ℓ v) =
      (a + ℓ).factorial := by
  classical
  rw [finrank_psiFiltration ha ℓ u, finrank_psiFiltration ha ℓ v]
  have hcomp_card : (Finset.univ.filter (fun S : HookFilling a ℓ ↦ hookInvDeg ha S ≤ v)).card =
      (Finset.univ.filter (fun S : HookFilling a ℓ ↦ ¬ hookInvDeg ha S ≤ u)).card := by
    refine Finset.card_bij (fun S _ ↦ complementFilling S) (fun S hS ↦ ?_)
      (fun _ _ _ _ h ↦ (complementFilling_bijective a ℓ).injective h)
      (fun T hT ↦ ⟨complementFilling T, ?_, complementFilling_complementFilling T⟩)
    · have hdeg_S := (Finset.mem_filter.mp hS).2
      have hsum := hookInvDeg_add_complementFilling ha S
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · have hdeg_T := (Finset.mem_filter.mp hT).2
      have hsum := hookInvDeg_add_complementFilling ha (complementFilling T)
      rw [complementFilling_complementFilling] at hsum
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  rw [hcomp_card, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_hookFilling ha]

private lemma orbitFiltration_le_orthogonal {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) {d : ℕ}
    (hd : d < (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) :
    orbitFiltration a ℓ
        ((hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY - 1 - d) ≤
      orbitOrthogonal ha ℓ (orbitFiltration a ℓ d) := by
  intro y hy; rw [mem_orbitOrthogonal_iff]; intro x hx
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
  rw [MvPolynomial.mem_restrictTotalDegree] at hf hg
  change orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) g)
    (Ideal.Quotient.mk (orbitIdeal a ℓ) f) = 0
  rw [orbitPairing_mk]; refine orbitAltForm_eq_zero_of_totalDegree_lt ha fun m hm ↦ ?_
  have hle := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle; rw [Finsupp.degree_eq_sum]
  have hmul := (MvPolynomial.totalDegree_mul g f).trans (Nat.add_le_add hg hf); omega

private lemma psiFiltration_eq_orbitFiltration {a : ℕ} (ha : 1 ≤ a) (ℓ d : ℕ) :
    psiFiltration ha ℓ d = orbitFiltration a ℓ d := by
  classical
  have : FiniteDimensional ℚ (OrbitQuot a ℓ) := finiteDimensional_quot_orbitIdeal ha ℓ
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  by_cases hd : d < N
  · apply Submodule.eq_of_le_of_finrank_eq (psiFiltration_le_orbitFiltration ha ℓ d)
    have hle1 := Submodule.finrank_mono (psiFiltration_le_orbitFiltration ha ℓ d)
    have hle2 := Submodule.finrank_mono (psiFiltration_le_orbitFiltration ha ℓ (N - 1 - d))
    have horth := Submodule.finrank_mono (orbitFiltration_le_orthogonal ha ℓ hd)
    have hsum_orth := finrank_add_finrank_orbitOrthogonal ha ℓ (orbitFiltration a ℓ d)
    have hsum_psi := finrank_psiFiltration_add_complement ha ℓ (u := d) (v := N - 1 - d) (by omega)
    dsimp only [N] at *; omega
  · have htop : psiFiltration ha ℓ d = ⊤ := by
      have hset : {S : HookFilling a ℓ | hookInvDeg ha S ≤ d} = Set.univ := by
        ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hsum := hookInvDeg_add_complementFilling ha S; omega
      rw [psiFiltration, hset, Set.image_univ, (psiOrbitBasis ha ℓ).span_eq]
    exact le_antisymm (psiFiltration_le_orbitFiltration ha ℓ d) (htop.symm ▸ le_top)

private lemma orbitOrthogonal_filtration_eq {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) {d : ℕ} (hd1 : 1 ≤ d)
    (hdN : d ≤ (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY) :
    orbitOrthogonal ha ℓ (orbitFiltration a ℓ
      ((hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY - d)) =
      orbitFiltration a ℓ (d - 1) := by
  classical
  have : FiniteDimensional ℚ (OrbitQuot a ℓ) := finiteDimensional_quot_orbitIdeal ha ℓ
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  have hlt : N - d < N := by omega
  have hsub : (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY - 1 -
      (N - d) = d - 1 := by omega
  have hle : orbitFiltration a ℓ (d - 1) ≤ orbitOrthogonal ha ℓ (orbitFiltration a ℓ (N - d)) := by
    have h := orbitFiltration_le_orthogonal ha ℓ hlt; rwa [hsub] at h
  symm; apply Submodule.eq_of_le_of_finrank_eq hle
  have hsum_orth := finrank_add_finrank_orbitOrthogonal ha ℓ (orbitFiltration a ℓ (N - d))
  have h1 : Module.finrank ℚ (orbitFiltration a ℓ (N - d)) =
      Module.finrank ℚ (psiFiltration ha ℓ (N - d)) := by rw [psiFiltration_eq_orbitFiltration ha ℓ]
  have h2 : Module.finrank ℚ (orbitFiltration a ℓ (d - 1)) =
      Module.finrank ℚ (psiFiltration ha ℓ (d - 1)) := by rw [psiFiltration_eq_orbitFiltration ha ℓ]
  have hsum_psi := finrank_psiFiltration_add_complement ha ℓ (u := N - d) (v := d - 1) (by omega)
  dsimp only [N] at *; omega

private lemma psiPoly_eq_phiPoly_of_hookInvDeg_eq_zero {a ℓ : ℕ} (ha : 1 ≤ a)
    {S : HookFilling a ℓ} (hdeg0 : hookInvDeg ha S = 0) : psiPoly ha S = phiPoly ha S := by
  apply sub_eq_zero.mp; by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hne
  have hlt :=
    degree_lt_of_mem_support_psiPoly_sub_phiPoly ha S (MvPolynomial.mem_support_iff.mpr hm)
  omega

private lemma mem_hookIdeal_of_homogeneous_of_mod_orbitFiltration {a ℓ : ℕ} (ha : 1 ≤ a)
    {g : HookPoly a ℓ} {d : ℕ} (hg : g.IsHomogeneous d)
    (hmod : if d = 0 then Ideal.Quotient.mk (orbitIdeal a ℓ) g = 0
      else Ideal.Quotient.mk (orbitIdeal a ℓ) g ∈ orbitFiltration a ℓ (d - 1)) :
    g ∈ hookIdeal a ℓ := by
  rw [mem_hookIdeal_iff]
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  by_cases hdN : N < d
  · exact hg.diffOpAlgHom_eq_zero_of_totalDegree_lt ((totalDegree_hookDelta ha).trans_lt hdN)
  · push Not at hdN
    let q := MvPolynomial.diffOpAlgHom g (hookDelta a ℓ)
    have hq_hom : q.IsHomogeneous (N - d) :=
      isHomogeneous_diffOpAlgHom hg (isHomogeneous_hookDelta ha) hdN
    have hq_deg : q.totalDegree ≤ N - d := hq_hom.totalDegree_le
    have hg_deg : g.totalDegree ≤ d := hg.totalDegree_le
    have halt0 : orbitAltForm ha (g * q) = 0 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [↓reduceIte, Ideal.Quotient.eq_zero_iff_mem] at hmod
        have hmem : g * q ∈ orbitIdeal a ℓ := Ideal.mul_mem_right q _ hmod
        rw [orbitAltForm_apply]
        exact Finset.sum_eq_zero fun σ _ ↦ by rw [mem_orbitIdeal_iff.mp hmem _, mul_zero]
      · have hd_ne : d ≠ 0 := by omega
        simp only [hd_ne, ↓reduceIte] at hmod
        obtain ⟨h, hh_deg, hh_eq⟩ := Submodule.mem_map.mp hmod
        rw [MvPolynomial.mem_restrictTotalDegree] at hh_deg
        have hpair : orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) g)
            (Ideal.Quotient.mk (orbitIdeal a ℓ) q) =
          orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) h)
            (Ideal.Quotient.mk (orbitIdeal a ℓ) q) := by
          change orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) g) _ =
            orbitPairing ha ℓ ((Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)).toLinearMap h) _; rw [hh_eq]
        rw [orbitPairing_mk, orbitPairing_mk] at hpair; rw [hpair]
        refine orbitAltForm_eq_zero_of_totalDegree_lt ha fun m hm ↦ ?_
        have hle := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle; rw [Finsupp.degree_eq_sum]
        have hmul := (MvPolynomial.totalDegree_mul h q).trans (Nat.add_le_add hh_deg hq_deg); omega
    have hgq_deg : (g * q).totalDegree ≤ N := by
      have hmul := (MvPolynomial.totalDegree_mul g q).trans (Nat.add_le_add hg_deg hq_deg); omega
    have hid := orbitAltForm_eq_const_diffOp_of_totalDegree_le ha hgq_deg
    rw [halt0, zero_mul, mul_comm g q, MvPolynomial.diffOpAlgHom_mul_apply] at hid
    have hcc0 : MvPolynomial.constantCoeff (MvPolynomial.diffOpAlgHom q q) = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left (eval_orbitPoint_hookDelta_ne_zero ha)
    exact homogeneous_eq_zero_of_constantCoeff_diffOp_self hq_hom hcc0

private lemma homogeneousComponent_mem_hookIdeal {a ℓ : ℕ} (ha : 1 ≤ a)
    {P : HookPoly a ℓ} (hP : P ∈ hookIdeal a ℓ) (d : ℕ) :
    MvPolynomial.homogeneousComponent d P ∈ hookIdeal a ℓ := by
  classical
  rw [mem_hookIdeal_iff] at hP ⊢
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  have hcomp_hom : (MvPolynomial.homogeneousComponent d P).IsHomogeneous d :=
    MvPolynomial.homogeneousComponent_isHomogeneous d P
  by_cases hdN : N < d
  · exact hcomp_hom.diffOpAlgHom_eq_zero_of_totalDegree_lt ((totalDegree_hookDelta ha).trans_lt hdN)
  · push Not at hdN
    have h0 := congrArg (MvPolynomial.homogeneousComponent (N - d)) hP; rw [map_zero] at h0
    conv_lhs at h0 => rw [P.as_sum, map_sum, LinearMap.sum_apply, map_sum]
    have hcomp_sum : MvPolynomial.homogeneousComponent d P =
        ∑ m ∈ P.support.filter (fun m ↦ m.degree = d), MvPolynomial.monomial m (P.coeff m) := by
      ext e; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      split_ifs with he
      · by_cases he_supp : e ∈ P.support
        · rw [Finset.sum_eq_single e]
          · simp
          · intro m _ hne; simp [MvPolynomial.coeff_monomial, hne]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he_supp, he⟩) hnot
        · rw [Finset.sum_eq_zero]
          · exact MvPolynomial.notMem_support_iff.mp he_supp
          · intro m hm; simp [MvPolynomial.coeff_monomial,
              show m ≠ e from fun hme ↦ he_supp (hme ▸ (Finset.mem_filter.mp hm).1)]
      · symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp [MvPolynomial.coeff_monomial,
          show m ≠ e from fun hme ↦ he (hme ▸ (Finset.mem_filter.mp hm).2)]
    rw [hcomp_sum, map_sum, LinearMap.sum_apply, ← h0,
      ← Finset.sum_filter_add_sum_filter_not P.support (fun m ↦ m.degree = d)]
    have hvan : ∑ m ∈ P.support.filter (fun m ↦ ¬ m.degree = d),
        MvPolynomial.homogeneousComponent (N - d) (MvPolynomial.diffOpAlgHom
          (MvPolynomial.monomial m (P.coeff m)) (hookDelta a ℓ)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_ne : m.degree ≠ d := (Finset.mem_filter.mp hm).2
      by_cases hmN : N < m.degree
      · rw [MvPolynomial.diffOpAlgHom_monomial_eq_zero_of_totalDegree_lt _
          ((totalDegree_hookDelta ha).trans_lt hmN), map_zero]
      · push Not at hmN
        have hq_hom := isHomogeneous_diffOpAlgHom
          (MvPolynomial.isHomogeneous_monomial (r := P.coeff m) rfl)
          (isHomogeneous_hookDelta ha) hmN
        ext e; rw [MvPolynomial.coeff_homogeneousComponent]; simp only [AddMonoidAlgebra.coeff_zero]
        split_ifs with he
        · by_contra hne; have hw := hq_hom hne
          rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hw; omega
        · rfl
    rw [hvan, add_zero]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_eq : m.degree = d := (Finset.mem_filter.mp hm).2
    have hq_hom : (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m (P.coeff m))
        (hookDelta a ℓ)).IsHomogeneous (N - d) :=
      hm_eq ▸ isHomogeneous_diffOpAlgHom (MvPolynomial.isHomogeneous_monomial _ rfl)
        (isHomogeneous_hookDelta ha) (hm_eq.symm ▸ hdN)
    ext e; rw [MvPolynomial.coeff_homogeneousComponent]; split_ifs with he
    · rfl
    · symm; by_contra hne; have hw := hq_hom (Ne.symm hne)
      rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hw; exact he hw

private lemma span_phiPoly_quot_eq_top {a ℓ : ℕ} (ha : 1 ≤ a) :
    ⊤ ≤ Submodule.span ℚ
      (Set.range fun S : HookFilling a ℓ ↦ Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S)) := by
  classical
  let W := Submodule.span ℚ
    (Set.range fun S : HookFilling a ℓ ↦ Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S))
  have hhom_mem : ∀ (d : ℕ) (f : HookPoly a ℓ),
      f.IsHomogeneous d → Ideal.Quotient.mk (hookIdeal a ℓ) f ∈ W := by
    intro d f hf
    have hf_orb : Ideal.Quotient.mk (orbitIdeal a ℓ) f ∈ psiFiltration ha ℓ d := by
      rw [psiFiltration_eq_orbitFiltration ha ℓ d]
      exact ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf.totalDegree_le, rfl⟩
    let sLe : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ hookInvDeg ha S ≤ d)
    have hspan_sLe : psiFiltration ha ℓ d =
        Submodule.span ℚ (Set.range fun S : ↥sLe ↦ psiOrbitBasis ha ℓ S.1) := by
      rw [psiFiltration]; congr 1; ext v; simp [sLe]
    rw [hspan_sLe, Submodule.mem_span_range_iff_exists_fun] at hf_orb; obtain ⟨c, hc⟩ := hf_orb
    let cFull : HookFilling a ℓ → ℚ := fun S ↦ if hS : S ∈ sLe then c ⟨S, hS⟩ else 0
    have hc_sum : ∑ S ∈ sLe, cFull S • Ideal.Quotient.mk (orbitIdeal a ℓ) (psiPoly ha S) =
        Ideal.Quotient.mk (orbitIdeal a ℓ) f := by
      rw [← hc, ← Finset.sum_attach sLe]; exact Finset.sum_congr rfl fun x _ ↦ by simp [cFull, x.2]
    let sEq : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ hookInvDeg ha S = d)
    let sLt : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ hookInvDeg ha S < d)
    have hs_split : sLe = sEq ∪ sLt := by
      ext S; simp only [sLe, sEq, sLt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    have hs_disj : Disjoint sEq sLt := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    let g := f - ∑ S ∈ sEq, cFull S • phiPoly ha S
    have hg_hom : g.IsHomogeneous d := by
      refine hf.sub (MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS ↦ ?_)
      have hdeg : hookInvDeg ha S = d := (Finset.mem_filter.mp hS).2
      rw [← MvPolynomial.C_mul']; exact (hdeg ▸ isHomogeneous_phiPoly ha S).C_mul _
    have hg_ideal : g ∈ hookIdeal a ℓ := by
      refine mem_hookIdeal_of_homogeneous_of_mod_orbitFiltration ha hg_hom ?_
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [↓reduceIte]
        have hsLt_empty : sLt = ∅ := by ext S; simp [sLt]
        have hmk : Ideal.Quotient.mk (orbitIdeal a ℓ) g =
            Ideal.Quotient.mk (orbitIdeal a ℓ) f -
              ∑ S ∈ sLe, cFull S • Ideal.Quotient.mk (orbitIdeal a ℓ) (psiPoly ha S) := by
          rw [hs_split, hsLt_empty, Finset.union_empty]
          change (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)) g = _; rw [map_sub, map_sum]; congr 1
          exact Finset.sum_congr rfl fun S hS ↦ by
            rw [map_smul, Ideal.Quotient.mkₐ_eq_mk,
              psiPoly_eq_phiPoly_of_hookInvDeg_eq_zero ha (Finset.mem_filter.mp hS).2]
        rw [hmk, hc_sum, sub_self]
      · have hd_ne : d ≠ 0 := by omega
        simp only [hd_ne, ↓reduceIte]
        let rem := (∑ S ∈ sEq, cFull S • (psiPoly ha S - phiPoly ha S)) +
          (∑ S ∈ sLt, cFull S • psiPoly ha S)
        have hrem_deg : rem ∈
            MvPolynomial.restrictTotalDegree (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ (d - 1) := by
          refine Submodule.add_mem _ (Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _
              (psiPoly_sub_phiPoly_mem_restrictTotalDegree ha S hd_pos (Finset.mem_filter.mp hS).2))
            (Submodule.sum_mem _ fun S hS ↦ ?_)
          have hlt : hookInvDeg ha S ≤ d - 1 := by have := (Finset.mem_filter.mp hS).2; omega
          refine Submodule.smul_mem _ _ ?_; have hmem := psiPoly_mem_restrictTotalDegree ha S
          rw [MvPolynomial.mem_restrictTotalDegree] at hmem ⊢; exact hmem.trans hlt
        refine ⟨rem, hrem_deg, ?_⟩; symm; apply sub_eq_zero.mp
        change (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)) (g - rem) = 0
        have hgr : g - rem = f - ∑ S ∈ sLe, cFull S • psiPoly ha S := by
          rw [hs_split, Finset.sum_union hs_disj]
          dsimp only [g, rem]; simp_rw [smul_sub, Finset.sum_sub_distrib]; abel
        rw [hgr, map_sub, map_sum]; simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk]
        rw [hc_sum, sub_self]
    have hmod_eq : Ideal.Quotient.mk (hookIdeal a ℓ) f =
        ∑ S ∈ sEq, cFull S • Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S) := by
      apply sub_eq_zero.mp
      have h0 : Ideal.Quotient.mk (hookIdeal a ℓ) g = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hg_ideal
      change (Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)) g = 0 at h0
      rw [map_sub, map_sum] at h0; simpa [map_smul] using h0
    rw [hmod_eq]
    exact Submodule.sum_mem W fun S _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨S, rfl⟩)
  intro x _; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [f.as_sum]; change (Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)) _ ∈ W; rw [map_sum]
  refine Submodule.sum_mem W fun m _ ↦ ?_
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact hhom_mem m.degree _ (MvPolynomial.isHomogeneous_monomial _ rfl)

private lemma linearIndependent_phiPoly_quot {a ℓ : ℕ} (ha : 1 ≤ a) :
    LinearIndependent ℚ
      (fun S : HookFilling a ℓ ↦ Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc S₀; by_contra hcS₀
  have hP_mem : (∑ S : HookFilling a ℓ, c S • phiPoly ha S) ∈ hookIdeal a ℓ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)) _ = 0; rw [map_sum]; simpa [map_smul] using hc
  let d := hookInvDeg ha S₀
  let N := (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY
  have hd_le_N : d ≤ N := by have := hookInvDeg_add_complementFilling ha S₀; omega
  let sEq : Finset (HookFilling a ℓ) := Finset.univ.filter (fun S ↦ hookInvDeg ha S = d)
  let g := ∑ S ∈ sEq, c S • phiPoly ha S
  have hcomp_eq : MvPolynomial.homogeneousComponent d
      (∑ S : HookFilling a ℓ, c S • phiPoly ha S) = g := by
    rw [map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ hookInvDeg ha S = d)]
    have h2 : ∑ S ∈ Finset.univ.filter (fun S : HookFilling a ℓ ↦ ¬ hookInvDeg ha S = d),
        MvPolynomial.homogeneousComponent d (c S • phiPoly ha S) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne_deg : hookInvDeg ha S ≠ d := (Finset.mem_filter.mp hS).2
      rw [LinearMap.map_smul]
      suffices MvPolynomial.homogeneousComponent d (phiPoly ha S) = 0 by rw [this, smul_zero]
      ext m; rw [MvPolynomial.coeff_homogeneousComponent]; simp only [AddMonoidAlgebra.coeff_zero]
      split_ifs with hm
      · by_contra hne; have hw := isHomogeneous_phiPoly ha S hne
        rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hw; exact hne_deg (hw.symm.trans hm)
      · rfl
    rw [h2, add_zero]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hdeg_eq : hookInvDeg ha S = d := (Finset.mem_filter.mp hS).2
    rw [LinearMap.map_smul]; congr 1; ext m; rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · symm; by_contra hne; have hw := isHomogeneous_phiPoly ha S hne
      rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, hdeg_eq] at hw; exact hm hw
  have hg_mem : g ∈ hookIdeal a ℓ := hcomp_eq ▸ homogeneousComponent_mem_hookIdeal ha hP_mem d
  have hg_deg : g.totalDegree ≤ d := by
    refine MvPolynomial.IsHomogeneous.totalDegree_le (n := d)
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS ↦ ?_)
    have hdeg_eq : hookInvDeg ha S = d := (Finset.mem_filter.mp hS).2
    rw [← MvPolynomial.C_mul']; exact (hdeg_eq ▸ isHomogeneous_phiPoly ha S).C_mul _
  have hg_orth : Ideal.Quotient.mk (orbitIdeal a ℓ) g ∈
      orbitOrthogonal ha ℓ (orbitFiltration a ℓ (N - d)) := by
    rw [mem_orbitOrthogonal_iff]; intro w hw; obtain ⟨q, hq_deg, rfl⟩ := Submodule.mem_map.mp hw
    rw [MvPolynomial.mem_restrictTotalDegree] at hq_deg
    change orbitPairing ha ℓ (Ideal.Quotient.mk (orbitIdeal a ℓ) g)
      (Ideal.Quotient.mk (orbitIdeal a ℓ) q) = 0; rw [orbitPairing_mk]
    have hgq_deg : (g * q).totalDegree ≤ N := by
      have hmul := (MvPolynomial.totalDegree_mul g q).trans (Nat.add_le_add hg_deg hq_deg); omega
    have hid := orbitAltForm_eq_const_diffOp_of_totalDegree_le ha hgq_deg
    have hdiff0 : MvPolynomial.diffOpAlgHom (g * q) (hookDelta a ℓ) = 0 := by
      rw [mul_comm g q, MvPolynomial.diffOpAlgHom_mul_apply, mem_hookIdeal_iff.mp hg_mem, map_zero]
    rw [hdiff0, map_zero, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right (hookFactorialProd_ne_zero a ℓ)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have htop : orbitFiltration a ℓ (N - d) = ⊤ := by
      rw [hd0, Nat.sub_zero, ← psiFiltration_eq_orbitFiltration ha ℓ N]
      have hset : {S : HookFilling a ℓ | hookInvDeg ha S ≤ N} = Set.univ := by
        ext S; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have := hookInvDeg_add_complementFilling ha S; omega
      rw [psiFiltration, hset, Set.image_univ, (psiOrbitBasis ha ℓ).span_eq]
    rw [htop] at hg_orth
    have hmk_g0 : Ideal.Quotient.mk (orbitIdeal a ℓ) g = 0 := by
      apply orbitPairing_injective ha ℓ; rw [map_zero]
      exact LinearMap.ext fun w ↦ (mem_orbitOrthogonal_iff ha ℓ).mp hg_orth w trivial
    have hrel : ∑ S : HookFilling a ℓ,
        (if S ∈ sEq then c S else 0) • psiOrbitBasis ha ℓ S = 0 := by
      simp_rw [ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hsum_eq : ∑ x ∈ sEq, c x • psiOrbitBasis ha ℓ x =
          Ideal.Quotient.mk (orbitIdeal a ℓ) g := by
        change _ = (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)) g; rw [map_sum]
        exact Finset.sum_congr rfl fun S hS ↦ by
          rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, psiOrbitBasis_apply,
            psiPoly_eq_phiPoly_of_hookInvDeg_eq_zero ha ((Finset.mem_filter.mp hS).2.trans hd0)]
      rw [hsum_eq, hmk_g0]
    have h0 := Fintype.linearIndependent_iff.mp (psiOrbitBasis ha ℓ).linearIndependent _ hrel S₀
    have hS₀_in : S₀ ∈ sEq := Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, rfl⟩
    rw [ite_eq_left hS₀_in] at h0; exact hcS₀ h0
  · rw [orbitOrthogonal_filtration_eq ha ℓ hd_pos hd_le_N,
      ← psiFiltration_eq_orbitFiltration ha ℓ (d - 1)] at hg_orth
    have hrem_mem : (∑ S ∈ sEq, c S • (psiPoly ha S - phiPoly ha S)) ∈
        MvPolynomial.restrictTotalDegree (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ (d - 1) :=
      Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _
        (psiPoly_sub_phiPoly_mem_restrictTotalDegree ha S hd_pos (Finset.mem_filter.mp hS).2)
    have hrem_psi : Ideal.Quotient.mk (orbitIdeal a ℓ)
        (∑ S ∈ sEq, c S • (psiPoly ha S - phiPoly ha S)) ∈ psiFiltration ha ℓ (d - 1) := by
      rw [psiFiltration_eq_orbitFiltration ha ℓ (d - 1)]; exact ⟨_, hrem_mem, rfl⟩
    have hsum_psi_mem : ∑ S ∈ sEq, c S • psiOrbitBasis ha ℓ S ∈ psiFiltration ha ℓ (d - 1) := by
      have heq : ∑ S ∈ sEq, c S • psiOrbitBasis ha ℓ S = Ideal.Quotient.mk (orbitIdeal a ℓ) g +
          Ideal.Quotient.mk (orbitIdeal a ℓ) (∑ S ∈ sEq, c S • (psiPoly ha S - phiPoly ha S)) := by
        change _ = (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)) g +
          (Ideal.Quotient.mkₐ ℚ (orbitIdeal a ℓ)) _; rw [← map_add]
        have hadd : g + ∑ S ∈ sEq, c S • (psiPoly ha S - phiPoly ha S) =
            ∑ S ∈ sEq, c S • psiPoly ha S := by
          dsimp only [g]; simp_rw [smul_sub, Finset.sum_sub_distrib]; abel
        rw [hadd, map_sum]; exact Finset.sum_congr rfl fun S _ ↦ by
          rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, psiOrbitBasis_apply]
      rw [heq]; exact Submodule.add_mem _ hg_orth hrem_psi
    let sLt : Finset (HookFilling a ℓ) := Finset.univ.filter (fun T ↦ hookInvDeg ha T ≤ d - 1)
    have hspan_sLt : psiFiltration ha ℓ (d - 1) =
        Submodule.span ℚ (Set.range fun T : ↥sLt ↦ psiOrbitBasis ha ℓ T.1) := by
      rw [psiFiltration]; congr 1; ext v; simp [sLt]
    rw [hspan_sLt, Submodule.mem_span_range_iff_exists_fun] at hsum_psi_mem
    obtain ⟨b, hb⟩ := hsum_psi_mem
    let coeffFn : HookFilling a ℓ → ℚ := fun S ↦
      if S ∈ sEq then c S else if hT : S ∈ sLt then - b ⟨S, hT⟩ else 0
    have hrel : ∑ S : HookFilling a ℓ, coeffFn S • psiOrbitBasis ha ℓ S = 0 := by
      have hdisj : Disjoint sEq sLt := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hsplit_univ : ∑ S : HookFilling a ℓ, coeffFn S • psiOrbitBasis ha ℓ S =
          (∑ S ∈ sEq, coeffFn S • psiOrbitBasis ha ℓ S) +
            (∑ S ∈ sLt, coeffFn S • psiOrbitBasis ha ℓ S) := by
        symm; rw [← Finset.sum_union hdisj]; refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro S _ hnot; rw [Finset.mem_union] at hnot; push Not at hnot
        simp [coeffFn, hnot.1, hnot.2]
      have h1 : ∑ S ∈ sEq, coeffFn S • psiOrbitBasis ha ℓ S =
          ∑ S ∈ sEq, c S • psiOrbitBasis ha ℓ S :=
        Finset.sum_congr rfl fun S hS ↦ by simp [coeffFn, hS]
      have h2 : ∑ S ∈ sLt, coeffFn S • psiOrbitBasis ha ℓ S =
          - ∑ x : ↥sLt, b x • psiOrbitBasis ha ℓ x.1 := by
        rw [← Finset.sum_attach sLt, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [coeffFn, Finset.disjoint_right.mp hdisj x.2, x.2, neg_smul]
      rw [hsplit_univ, h1, h2, hb, add_neg_cancel]
    have h0 :=
      Fintype.linearIndependent_iff.mp (psiOrbitBasis ha ℓ).linearIndependent coeffFn hrel S₀
    have hS₀_in : S₀ ∈ sEq := Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, rfl⟩
    dsimp only [coeffFn] at h0; rw [ite_eq_left hS₀_in] at h0; exact hcS₀ h0

/-! ### 5. Exported Public API: Artin Basis and Monomial Subspace Realization -/

/-- The Adin–Remmel–Roichman Artin basis of the hook Garsia–Haiman module `HookGHModule a ℓ`,
sending each standard filling `S : HookFilling a ℓ` to the coset of `phiPoly ha S` modulo
`hookIdeal a ℓ`. -/
noncomputable def artinBasisHook {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (HookGHModule a ℓ) :=
  Module.Basis.mk (linearIndependent_phiPoly_quot ha) (span_phiPoly_quot_eq_top ha)

/-- Pointwise evaluation of `artinBasisHook ha ℓ` on `S : HookFilling a ℓ`. -/
@[simp, grind =] theorem artinBasisHook_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (S : HookFilling a ℓ) :
    artinBasisHook ha ℓ S = Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S) := by
  rw [artinBasisHook, Module.Basis.coe_mk]

/-- The $\mathbb{Q}$-dimension of `HookGHModule a ℓ` equals `(a + ℓ).factorial` for $1 \le a$. -/
theorem finrank_hookGHModule {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.finrank ℚ (HookGHModule a ℓ) = (a + ℓ).factorial := by
  rw [Module.finrank_eq_card_basis (artinBasisHook ha ℓ), card_hookFilling ha]

/-- Transported Artin basis on `(hookDiagram a ℓ).GarsiaHaimanModule` for $1 \le a$. -/
noncomputable def artinBasisGarsiaHaimanModule {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (hookDiagram a ℓ).GarsiaHaimanModule :=
  (artinBasisHook ha ℓ).map (hookGHModuleEquiv ha).toLinearEquiv

/-- Pointwise evaluation of `artinBasisGarsiaHaimanModule ha ℓ`. -/
@[simp, grind =] theorem artinBasisGarsiaHaimanModule_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (S : HookFilling a ℓ) :
    artinBasisGarsiaHaimanModule ha ℓ S =
      hookGHModuleEquiv ha (Ideal.Quotient.mk (hookIdeal a ℓ) (phiPoly ha S)) := by
  simp [artinBasisGarsiaHaimanModule]

/-- Hook-shape $n!$ theorem under standard Lean axioms: for every hook diagram
$\mu = (a, 1^\ell)$ with $1 \le a$, `Module.finrank ℚ (hookDiagram a ℓ).GarsiaHaimanModule` equals
`(a + ℓ).factorial`. -/
theorem finrank_garsiaHaimanModule_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.finrank ℚ (hookDiagram a ℓ).GarsiaHaimanModule = (a + ℓ).factorial := by
  rw [← (hookGHModuleEquiv (ℓ := ℓ) ha).toLinearEquiv.finrank_eq, finrank_hookGHModule ha ℓ]

/-- Distinct standard fillings of $(a, 1^\ell)$ ($1 \le a$) yield distinct Artin monomials
`phiPoly ha S`. -/
theorem phiPoly_injective {a ℓ : ℕ} (ha : 1 ≤ a) :
    Function.Injective (phiPoly (ℓ := ℓ) ha) := fun _ _ h ↦
  (artinBasisHook ha ℓ).injective (by simp [h])

/-- Distinct standard fillings of $(a, 1^\ell)$ ($1 \le a$) have distinct inversion-multiplicity
exponent vectors `phiExp ha S`. -/
theorem phiExp_injective {a ℓ : ℕ} (ha : 1 ≤ a) :
    Function.Injective (phiExp (ℓ := ℓ) ha) := fun _ _ h ↦
  phiPoly_injective ha (by rw [phiPoly_eq_monomial, phiPoly_eq_monomial, h])

/-- The Artin monomials `phiPoly ha S` ($S \in \mathrm{SF}(a, 1^\ell)$) are $\mathbb{Q}$-linearly
independent in `HookPoly a ℓ`. -/
theorem linearIndependent_phiPoly {a ℓ : ℕ} (ha : 1 ≤ a) :
    LinearIndependent ℚ (phiPoly (ℓ := ℓ) ha) :=
  LinearIndependent.of_comp (Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)).toLinearMap
    (linearIndependent_phiPoly_quot ha)

/-- Artin monomial subspace spanned over $\mathbb{Q}$ by $\{\varphi_S(X, Y) : S \in
\mathrm{SF}(a, 1^\ell)\}$ inside `HookPoly a ℓ`. -/
noncomputable def artinSubspace (a ℓ : ℕ) (ha : 1 ≤ a) : Submodule ℚ (HookPoly a ℓ) :=
  Submodule.span ℚ (Set.range (phiPoly (ℓ := ℓ) ha))

/-- Definitional expansion of `artinSubspace`. -/
theorem artinSubspace_def (a ℓ : ℕ) (ha : 1 ≤ a) :
    artinSubspace a ℓ ha = Submodule.span ℚ (Set.range (phiPoly (ℓ := ℓ) ha)) := by rfl

/-- Canonical monomial basis of `artinSubspace a ℓ ha` indexed by `HookFilling a ℓ`. -/
noncomputable def artinSubspaceBasis {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.Basis (HookFilling a ℓ) ℚ (artinSubspace a ℓ ha) :=
  Module.Basis.span (linearIndependent_phiPoly ha)

/-- Coercion of `artinSubspaceBasis ha ℓ S` to `MvPolynomial` recovers `phiPoly ha S`. -/
@[simp, grind =] theorem coe_artinSubspaceBasis_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (S : HookFilling a ℓ) :
    ((artinSubspaceBasis ha ℓ S : artinSubspace a ℓ ha) : HookPoly a ℓ) = phiPoly ha S := by
  rw [artinSubspaceBasis]; exact Module.Basis.coe_span_apply (linearIndependent_phiPoly ha) S

/-- Finite-dimensionality of `artinSubspace a ℓ ha` over `ℚ`. -/
instance instFiniteDimensionalArtinSubspace {a ℓ : ℕ} (ha : 1 ≤ a) :
    FiniteDimensional ℚ (artinSubspace a ℓ ha) :=
  Module.Finite.of_basis (artinSubspaceBasis ha ℓ)

/-- The $\mathbb{Q}$-dimension of `artinSubspace a ℓ ha` equals `(a + ℓ).factorial`. -/
theorem finrank_artinSubspace {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    Module.finrank ℚ (artinSubspace a ℓ ha) = (a + ℓ).factorial := by
  rw [Module.finrank_eq_card_basis (artinSubspaceBasis ha ℓ), card_hookFilling ha]

/-- Canonical $\mathbb{Q}$-linear isomorphism `artinSubspace a ℓ ha ≃ₗ[ℚ] HookGHModule a ℓ`
induced by quotient projection modulo `hookIdeal a ℓ`. -/
noncomputable def artinSubspaceEquivHookGHModule {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    artinSubspace a ℓ ha ≃ₗ[ℚ] HookGHModule a ℓ :=
  (artinSubspaceBasis ha ℓ).equiv (artinBasisHook ha ℓ) (Equiv.refl _)

/-- `artinSubspaceEquivHookGHModule ha ℓ` acts on every element of `artinSubspace a ℓ ha` as the
canonical quotient projection `Ideal.Quotient.mk (hookIdeal a ℓ)`. -/
@[simp, grind =] theorem artinSubspaceEquivHookGHModule_apply {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ)
    (x : artinSubspace a ℓ ha) :
    artinSubspaceEquivHookGHModule ha ℓ x = Ideal.Quotient.mk (hookIdeal a ℓ) x.1 := by
  let proj : artinSubspace a ℓ ha →ₗ[ℚ] HookGHModule a ℓ :=
    ((Ideal.Quotient.mkₐ ℚ (hookIdeal a ℓ)).toLinearMap).comp (artinSubspace a ℓ ha).subtype
  have heq : (artinSubspaceEquivHookGHModule ha ℓ).toLinearMap = proj := by
    apply (artinSubspaceBasis ha ℓ).ext
    intro S; simp [artinSubspaceEquivHookGHModule, proj]
  exact LinearMap.congr_fun heq x

end ArtinBasis

end Papers.arxiv_2203_15146
