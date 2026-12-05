module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15260.PastroPartners

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite-Grid Adjoint Operators and Operator Derivation of Pastro Biorthogonal Partners

Formalization of the operator-adjoint derivation of the biorthogonal partners $R_n(x_s)$ of the
truncated Pastro polynomials on the $N$-point $q$-grid $x_s = q^{s+1}$ under standard Lean axioms,
following Section 5.2 of V. V. Chea, L. Vinet, M. Zaimi, and
A. Zhedanov, *An algebraic treatment of the Pastro polynomials on the real line*
(`main.tex`, `arXiv:2210.15260v1`).

## Main declarations

* **Grid scalar product & adjoint GEVP**: `gridInner`, `gridInner_comm`, `gridInner_add_left`,
  `gridInner_smul_left`, `gridInner_add_right`, `gridInner_smul_right`, `IsGridAdjoint`,
  `IsGridAdjoint.symm`, `IsGridAdjoint.unique`, `gridInner_eq_zero_of_gevp_of_adjoint_gevp`.
* **Restricted grid operators & intertwining**: `gridShiftPlus`, `gridShiftMinus`, `gridOpX`,
  `gridOpY`, `gridOpX_comp_qGrid`, `gridOpY_comp_qGrid`, `gridOpX_evalLaurent`,
  `gridOpY_evalLaurent`, `gridOpX_eval_poly`, `gridOpY_eval_poly`, `grid_pastroPoly_gevp`,
  `gridOpX_pastroPoly`, `gridOpX_pastroPoly_eq_paramShiftS`.
* **Weight ratios & explicit adjoints**: `pastroWeight_step`, `pastroWeight_pred_div`,
  `pastroWeight_succ_div`, `gridShiftPlusAdj`, `gridShiftMinusAdj`,
  `isGridAdjoint_gridShiftPlus`, `isGridAdjoint_gridShiftMinus`, `gridOpXAdj`, `gridOpYAdj`,
  `isGridAdjoint_gridOpX`, `isGridAdjoint_gridOpY`.
* **Involution $\tau$, 1D characterization of $P_n^*$, and recovery of $R_n(x_s)$**: `tauParam`,
  `tauParam_involutive`, `gridRevLinearEquiv`, `tauGrid`, `tauGrid_involutive`,
  `tauGrid_eq_paramShiftS_paramTransformT`, `tauGrid_paramShiftS_eq_paramTransformT`, `tauEnd`,
  `tauEnd_involutive`, `tauEnd_shiftPlus`, `tauEnd_shiftMinus`, `tauGrid_apply_op`,
  `gridOpXAdj_eq_tauEnd`, `gridOpYAdj_eq_tauEnd`, `pastroEigenvalue_tauParam`,
  `adjoint_gevp_iff_tauEnd_gevp`, `tauEnd_gevp_tauGrid_pastroPoly`,
  `adjoint_gevp_tauGrid_pastroPoly`, `adjoint_gevp_iff_exists_smul_tauGrid_pastroPoly`,
  `gridOpXAdj_smul_tauGrid_eq`, `tauGrid_gridOpX_pastroPoly_eq_transformT`,
  `gridOpXAdj_tauGrid_pastroPoly_eq_transformT`, `pastroPartnerPrefactor_trunc_eq`,
  `evalLaurent_pastroPartnerLaurent_eq_mul_transformT`,
  `gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent`,
  `gridInner_pastroPoly_pastroPartnerLaurent_eq_zero`.

## Source correspondence

* `main.tex` (`\label{ssec:operators}`, standard Lean axioms):
  `\label{scalar prod}`–`\label{eq R}` (`gridInner`, `IsGridAdjoint`,
  `gridInner_eq_zero_of_gevp_of_adjoint_gevp`); `\label{restric def X}`–`\label{restric ctg rel X}`
  (`gridShiftPlus`, `gridShiftMinus`, `gridOpX`, `gridOpY`, `gridOpX_pastroPoly_eq_paramShiftS`);
  `\label{adj Tp}`–`\label{adj Tm}` and explicit $X^*, Y^*$ (`pastroWeight_pred_div`,
  `pastroWeight_succ_div`, `gridShiftPlusAdj`, `gridShiftMinusAdj`, `gridOpXAdj`, `gridOpYAdj`);
  `\label{tranf tau}`–`\label{RnPn}` (`tauParam`, `tauGrid`, `tauEnd`, `gridOpXAdj_eq_tauEnd`,
  `gridOpYAdj_eq_tauEnd`, `adjoint_gevp_iff_exists_smul_tauGrid_pastroPoly`,
  `tauGrid_gridOpX_pastroPoly_eq_transformT`, `gridOpXAdj_tauGrid_pastroPoly_eq_transformT`,
  `evalLaurent_pastroPartnerLaurent_eq_mul_transformT`,
  `gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent`).

## Formalization Notes

* Recovery of the explicit biorthogonal partners $R_n(x_s)$ at $a = q^{1 - N}$ requires the
  finite-level parameter non-degeneracy $(b q^{-1}; q)_{N + 1} \ne 0$ alongside $b \ne 0$,
  $q \ne 0$, and $(q; q)_N \ne 0$; see Note 2 in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_15260

noncomputable section

variable {K : Type*} [Field K]

/-! ### 1. Weighted Grid Scalar Product and Adjoint GEVP Biorthogonality -/

/-- Weighted discrete scalar product $(f, g) = \sum_{s = 0}^{N - 1} w_s f(x_s) g(x_s)$ on the
$N$-point finite $q$-grid. -/
def gridInner (N : ℕ) (b q : K) (f g : Fin N → K) : K :=
  ∑ s : Fin N, pastroWeight N b q s * f s * g s

/-- Unfolding identity for `gridInner`. -/
theorem gridInner_def (N : ℕ) (b q : K) (f g : Fin N → K) :
    gridInner N b q f g = ∑ s : Fin N, pastroWeight N b q s * f s * g s := by rfl

/-- Symmetry of the weighted grid scalar product. -/
theorem gridInner_comm (N : ℕ) (b q : K) (f g : Fin N → K) :
    gridInner N b q f g = gridInner N b q g f := by
  rw [gridInner_def, gridInner_def]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Left additivity of `gridInner`. -/
theorem gridInner_add_left (N : ℕ) (b q : K) (f₁ f₂ g : Fin N → K) :
    gridInner N b q (f₁ + f₂) g = gridInner N b q f₁ g + gridInner N b q f₂ g := by
  rw [gridInner_def, gridInner_def, gridInner_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.add_apply]; ring

/-- Left `K`-homogeneity of `gridInner`. -/
theorem gridInner_smul_left (N : ℕ) (b q c : K) (f g : Fin N → K) :
    gridInner N b q (c • f) g = c * gridInner N b q f g := by
  rw [gridInner_def, gridInner_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Right additivity of `gridInner`. -/
theorem gridInner_add_right (N : ℕ) (b q : K) (f g₁ g₂ : Fin N → K) :
    gridInner N b q f (g₁ + g₂) = gridInner N b q f g₁ + gridInner N b q f g₂ := by
  rw [gridInner_comm, gridInner_add_left, gridInner_comm N b q g₁, gridInner_comm N b q g₂]

/-- Right `K`-homogeneity of `gridInner`. -/
theorem gridInner_smul_right (N : ℕ) (b q c : K) (f g : Fin N → K) :
    gridInner N b q f (c • g) = c * gridInner N b q f g := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

/-- Left zero evaluation for `gridInner`. -/
@[simp, grind =]
theorem gridInner_zero_left (N : ℕ) (b q : K) (g : Fin N → K) : gridInner N b q 0 g = 0 := by
  rw [gridInner_def]; exact Finset.sum_eq_zero fun s _ ↦ by simp

/-- Right zero evaluation for `gridInner`. -/
@[simp, grind =]
theorem gridInner_zero_right (N : ℕ) (b q : K) (f : Fin N → K) : gridInner N b q f 0 = 0 := by
  rw [gridInner_comm, gridInner_zero_left]

/-- Predicate asserting that `WStar` is the adjoint of `W` with respect to `gridInner N b q`:
$(W f, g) = (f, W^* g)$ for all $f, g : \mathrm{Fin}\, N \to K$. -/
def IsGridAdjoint (N : ℕ) (b q : K) (W WStar : Module.End K (Fin N → K)) : Prop :=
  ∀ f g : Fin N → K, gridInner N b q (W f) g = gridInner N b q f (WStar g)

/-- Definitional equality for `IsGridAdjoint`. -/
theorem isGridAdjoint_def (N : ℕ) (b q : K) (W WStar : Module.End K (Fin N → K)) :
    IsGridAdjoint N b q W WStar =
      ∀ f g : Fin N → K, gridInner N b q (W f) g = gridInner N b q f (WStar g) := by rfl

/-- Characterization of `IsGridAdjoint` via the defining bilinear identity. -/
theorem isGridAdjoint_iff (N : ℕ) (b q : K) (W WStar : Module.End K (Fin N → K)) :
    IsGridAdjoint N b q W WStar ↔
      ∀ f g : Fin N → K, gridInner N b q (W f) g = gridInner N b q f (WStar g) := by rfl

/-- Symmetry of the grid-adjoint relation. -/
theorem IsGridAdjoint.symm {N : ℕ} {b q : K} {W WStar : Module.End K (Fin N → K)}
    (h : IsGridAdjoint N b q W WStar) : IsGridAdjoint N b q WStar W := by
  rw [isGridAdjoint_iff] at h ⊢
  intro f g; rw [gridInner_comm, ← h g f, gridInner_comm]

/-- Uniqueness of the grid adjoint when every weight `pastroWeight N b q s` is nonzero. -/
theorem IsGridAdjoint.unique {N : ℕ} {b q : K} {W W₁ W₂ : Module.End K (Fin N → K)}
    (hw : ∀ s : Fin N, pastroWeight N b q s ≠ 0)
    (h₁ : IsGridAdjoint N b q W W₁) (h₂ : IsGridAdjoint N b q W W₂) : W₁ = W₂ := by
  rw [isGridAdjoint_iff] at h₁ h₂
  refine LinearMap.ext fun g ↦ funext fun s ↦ ?_
  have hsing : ∀ h : Fin N → K,
      gridInner N b q (Pi.single s (1 : K)) h = pastroWeight N b q s * h s := fun h ↦ by
    rw [gridInner_def, Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [Pi.single_eq_of_ne hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have heq : gridInner N b q (Pi.single s (1 : K)) (W₁ g) =
      gridInner N b q (Pi.single s (1 : K)) (W₂ g) := by
    rw [← h₁ (Pi.single s (1 : K)) g, h₂ (Pi.single s (1 : K)) g]
  rw [hsing, hsing] at heq
  exact mul_left_cancel₀ (hw s) heq

/-- General adjoint GEVP biorthogonality: if $X^*, Y^*$ are grid adjoints of $X, Y$,
$Y f = \lambda X f$, $Y^* g^* = \mu X^* g^*$, and $\lambda \ne \mu$, then $(f, X^* g^*) = 0$. -/
theorem gridInner_eq_zero_of_gevp_of_adjoint_gevp {N : ℕ} {b q lam mu : K}
    {Xop XAdj Yop YAdj : Module.End K (Fin N → K)} {f gStar : Fin N → K}
    (hX : IsGridAdjoint N b q Xop XAdj) (hY : IsGridAdjoint N b q Yop YAdj)
    (hf : Yop f = lam • Xop f) (hg : YAdj gStar = mu • XAdj gStar) (hne : lam ≠ mu) :
    gridInner N b q f (XAdj gStar) = 0 := by
  rw [isGridAdjoint_iff] at hX hY
  have h1 : lam * gridInner N b q f (XAdj gStar) = mu * gridInner N b q f (XAdj gStar) := calc
    lam * gridInner N b q f (XAdj gStar)
      = lam * gridInner N b q (Xop f) gStar := by rw [hX f gStar]
    _ = gridInner N b q (lam • Xop f) gStar := (gridInner_smul_left N b q lam (Xop f) gStar).symm
    _ = gridInner N b q (Yop f) gStar := by rw [hf]
    _ = gridInner N b q f (YAdj gStar) := hY f gStar
    _ = gridInner N b q f (mu • XAdj gStar) := by rw [hg]
    _ = mu * gridInner N b q f (XAdj gStar) := gridInner_smul_right N b q mu f (XAdj gStar)
  have hsub : (lam - mu) * gridInner N b q f (XAdj gStar) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-! ### 2. Restricted Finite-Grid Shifts and $q$-Difference Operators -/

/-- Forward shift operator $T^+$ on `Fin N → K` with zero right-boundary convention
$f(x_N) = 0$. -/
def gridShiftPlus (N : ℕ) : Module.End K (Fin N → K) where
  toFun f s := if h : (s : ℕ) + 1 < N then f ⟨(s : ℕ) + 1, h⟩ else 0
  map_add' f g := by ext s; dsimp; split_ifs <;> simp
  map_smul' c f := by ext s; dsimp; split_ifs <;> simp

/-- Function-level unfolding identity for `gridShiftPlus`. -/
theorem gridShiftPlus_def (N : ℕ) (f : Fin N → K) :
    gridShiftPlus (K := K) N f =
      fun s : Fin N ↦ if h : (s : ℕ) + 1 < N then f ⟨(s : ℕ) + 1, h⟩ else 0 := by rfl

/-- Pointwise evaluation formula for `gridShiftPlus`. -/
@[simp, grind =]
theorem gridShiftPlus_apply (N : ℕ) (f : Fin N → K) (s : Fin N) :
    gridShiftPlus (K := K) N f s =
      if h : (s : ℕ) + 1 < N then f ⟨(s : ℕ) + 1, h⟩ else 0 := by rfl

/-- Backward shift operator $T^-$ on `Fin N → K` with zero left-boundary convention
$f(x_{-1}) = 0$. -/
def gridShiftMinus (N : ℕ) : Module.End K (Fin N → K) where
  toFun f s := if h : 0 < (s : ℕ) then f ⟨(s : ℕ) - 1, by omega⟩ else 0
  map_add' f g := by ext s; dsimp; split_ifs <;> simp
  map_smul' c f := by ext s; dsimp; split_ifs <;> simp

/-- Function-level unfolding identity for `gridShiftMinus`. -/
theorem gridShiftMinus_def (N : ℕ) (f : Fin N → K) :
    gridShiftMinus (K := K) N f =
      fun s : Fin N ↦ if h : 0 < (s : ℕ) then f ⟨(s : ℕ) - 1, by omega⟩ else 0 := by rfl

/-- Pointwise evaluation formula for `gridShiftMinus`. -/
@[simp, grind =]
theorem gridShiftMinus_apply (N : ℕ) (f : Fin N → K) (s : Fin N) :
    gridShiftMinus (K := K) N f s =
      if h : 0 < (s : ℕ) then f ⟨(s : ℕ) - 1, by omega⟩ else 0 := by rfl

/-- Restricted $q$-difference operator $X = q(q^s - 1) T^- + q(1 - b q^s) \mathcal{I}$ acting
on `Fin N → K`. -/
def gridOpX (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s := q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s + q * (1 - b * q ^ (s : ℕ)) * f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridOpX`. -/
theorem gridOpX_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridOpX N b q f = fun s : Fin N ↦
      q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s + q * (1 - b * q ^ (s : ℕ)) * f s := by rfl

/-- Pointwise evaluation formula for `gridOpX`. -/
@[simp, grind =]
theorem gridOpX_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridOpX N b q f s =
      q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s + q * (1 - b * q ^ (s : ℕ)) * f s := by rfl

/-- Restricted $q$-difference operator
$Y = (q^{s+1} - q^N) T^+ + (q^N - b^{-1} q^{s+1}) \mathcal{I}$ acting on `Fin N → K` at
truncation $a = q^{1 - N}$. -/
def gridOpY (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s :=
    (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s + (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridOpY`. -/
theorem gridOpY_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridOpY N b q f = fun s : Fin N ↦
      (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s +
        (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s := by rfl

/-- Pointwise evaluation formula for `gridOpY`. -/
@[simp, grind =]
theorem gridOpY_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridOpY N b q f s =
      (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s +
        (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s := by rfl

/-- Restriction of `opXFun b q` to `qGrid q` agrees with `gridOpX N b q` whenever `q ≠ 0`. -/
theorem gridOpX_comp_qGrid {N : ℕ} {b q : K} (hq : q ≠ 0) (F : K → K) (s : Fin N) :
    gridOpX N b q (fun t ↦ F (qGrid q t)) s = opXFun b q F (qGrid q s) := by
  rw [gridOpX_apply, gridShiftMinus_apply, opXFun_apply, qGrid_apply]
  split_ifs with hs
  · have hqinv : q⁻¹ * q ^ ((s : ℕ) + 1) = q ^ (((s : ℕ) - 1) + 1) := by
      rw [Nat.sub_add_cancel hs, pow_succ', inv_mul_cancel_left₀ hq]
    rw [qGrid_apply, hqinv, pow_succ']; ring
  · have hs0 : (s : ℕ) = 0 := by omega
    rw [hs0]; simp only [pow_zero, zero_add, pow_one, sub_self, mul_zero, zero_mul, zero_add]; ring

/-- Restriction of `opYFun (q ^ (1 - N)) b q` to `qGrid q` agrees with `gridOpY N b q` whenever
`q ≠ 0`. -/
theorem gridOpY_comp_qGrid {N : ℕ} {b q : K} (hq : q ≠ 0) (F : K → K) (s : Fin N) :
    gridOpY N b q (fun t ↦ F (qGrid q t)) s =
      opYFun (q ^ (1 - (N : ℤ))) b q F (qGrid q s) := by
  have haq : (q ^ (1 - (N : ℤ)))⁻¹ * q = q ^ N := by
    rw [← zpow_neg, ← zpow_add_one₀ hq, ← zpow_natCast q N]; congr 1; ring
  rw [gridOpY_apply, gridShiftPlus_apply, opYFun_apply, haq, qGrid_apply]
  split_ifs with hs
  · rw [qGrid_apply, ← pow_succ' q ((s : ℕ) + 1)]
  · have hsN : (s : ℕ) + 1 = N := by omega
    rw [hsN]; simp

/-- Exact intertwining between `gridOpX` and `opXLaurent` on `qGrid q`. -/
theorem gridOpX_evalLaurent {N : ℕ} {b q : K} (hq : q ≠ 0) (L : LaurentPolynomial K) (s : Fin N) :
    gridOpX N b q (fun t ↦ evalLaurent (qGrid q t) L) s =
      evalLaurent (qGrid q s) (opXLaurent b q L) := by
  rw [gridOpX_comp_qGrid hq (fun y ↦ evalLaurent y L),
    evalLaurent_opXLaurent b q L (qGrid_ne_zero hq s)]

/-- Exact intertwining between `gridOpY` and `opYLaurent (q ^ (1 - N))` on `qGrid q`. -/
theorem gridOpY_evalLaurent {N : ℕ} {b q : K} (hq : q ≠ 0) (L : LaurentPolynomial K) (s : Fin N) :
    gridOpY N b q (fun t ↦ evalLaurent (qGrid q t) L) s =
      evalLaurent (qGrid q s) (opYLaurent (q ^ (1 - (N : ℤ))) b q L) := by
  rw [gridOpY_comp_qGrid hq (fun y ↦ evalLaurent y L),
    evalLaurent_opYLaurent (q ^ (1 - (N : ℤ))) b q L (qGrid_ne_zero hq s)]

/-- Exact intertwining between `gridOpX` and `opXPoly` on `qGrid q`. -/
theorem gridOpX_eval_poly {N : ℕ} {b q : K} (hq : q ≠ 0) (p : Polynomial K) (s : Fin N) :
    gridOpX N b q (fun t ↦ p.eval (qGrid q t)) s = (opXPoly b q p).eval (qGrid q s) := by
  rw [gridOpX_comp_qGrid hq (fun y ↦ p.eval y), eval_opXPoly]

/-- Exact intertwining between `gridOpY` and `opYPoly (q ^ (1 - N))` on `qGrid q`. -/
theorem gridOpY_eval_poly {N : ℕ} {b q : K} (hq : q ≠ 0) (p : Polynomial K) (s : Fin N) :
    gridOpY N b q (fun t ↦ p.eval (qGrid q t)) s =
      (opYPoly (q ^ (1 - (N : ℤ))) b q p).eval (qGrid q s) := by
  rw [gridOpY_comp_qGrid hq (fun y ↦ p.eval y), eval_opYPoly]

/-- The truncated Pastro polynomials satisfy the finite-grid GEVP $Y P_n = \lambda_n X P_n$
on `Fin N → K` under non-degenerate parameters. -/
theorem grid_pastroPoly_gevp {N n : ℕ} {b q : K} (hb₀ : b ≠ 0) (hq : q ≠ 0)
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hz : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) :
    gridOpY N b q (fun t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q t)) =
      pastroEigenvalue b q n •
        gridOpX N b q (fun t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q t)) := by
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, gridOpY_eval_poly hq, gridOpX_eval_poly hq]
  rw [pastroPoly_gevp (zpow_ne_zero _ hq) hb₀ hq hb hz hqq, Polynomial.eval_smul, smul_eq_mul]

/-- Restricted contiguity relation for `gridOpX` acting on the truncated Pastro polynomials on
the finite $q$-grid. -/
theorem gridOpX_pastroPoly {N n : ℕ} {b q : K} (hq : q ≠ 0)
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (s : Fin N) :
    gridOpX N b q (fun t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q t)) s =
      (q ^ (-(n : ℤ)) - b) * q ^ ((s : ℕ) + 1) *
        (pastroPoly (q ^ (1 - (N : ℤ))) (b * q) q n).eval (qGrid q s) := by
  rw [gridOpX_eval_poly hq, opXPoly_pastroPoly (zpow_ne_zero _ hq) hq hb hbq hz hzq hqq,
    Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_X, smul_eq_mul, qGrid_apply]
  have hfac : q ^ (-(n : ℤ)) * (1 - b * q ^ n) = q ^ (-(n : ℤ)) - b := by
    rw [mul_sub, mul_one, mul_left_comm, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hq),
      mul_one]
  rw [hfac, mul_assoc]

/-- Restricted contiguity relation for `gridOpX` written with the parameter shift `paramShiftS`:
$X P_n(x_s) = (q^{-n} - b) q^{s + 1} \mathcal{S} P_n(x_s)$. -/
theorem gridOpX_pastroPoly_eq_paramShiftS {N n : ℕ} {b q : K} (hq : q ≠ 0)
    (hb : TauCeti.qPochhammer b q n ≠ 0)
    (hbq : TauCeti.qPochhammer (b * q) q n ≠ 0)
    (hz : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hzq : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * (b * q) * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hqq : TauCeti.qPochhammer q q n ≠ 0) (s : Fin N) :
    gridOpX N b q (fun t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q t)) s =
      (q ^ (-(n : ℤ)) - b) * q ^ ((s : ℕ) + 1) *
        paramShiftS q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b s := by
  rw [paramShiftS_apply, gridOpX_pastroPoly hq hb hbq hz hzq hqq]

/-! ### 3. Weight Ratios, Adjoint Shift Operators, and Explicit Adjoints $X^*, Y^*$ -/

private lemma one_sub_pow_ne_zero_of_qPochhammer {q : K} {N k : ℕ}
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hk0 : 0 < k) (hkN : k ≤ N) : 1 - q ^ k ≠ 0 := by
  have hk : k = (k - 1) + 1 := by omega
  rw [hk, pow_succ']
  exact sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp hqq (k - 1) (by omega)))

private lemma pow_sub_pow_ne_zero_of_qPochhammer {q : K} {N k : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hk0 : 0 < k) (hkN : k < N) : q ^ N - q ^ k ≠ 0 := by
  have hfac : q ^ N - q ^ k = -(q ^ k * (1 - q ^ (N - k))) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hkN.le]; ring
  rw [hfac]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero k hq₀)
    (one_sub_pow_ne_zero_of_qPochhammer hqq (by omega) (by omega)))

/-- Multiplicative step relation between adjacent discrete Pastro weights:
$q (1 - q^{s + 1}) w_{s + 1} = b (q^N - q^{s + 1}) w_s$. -/
theorem pastroWeight_step {N s : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hs : s + 1 < N) :
    q * (1 - q ^ (s + 1)) * pastroWeight N b q ⟨s + 1, hs⟩ =
      b * (q ^ N - q ^ (s + 1)) * pastroWeight N b q ⟨s, Nat.lt_of_succ_lt hs⟩ := by
  have h1q : 1 - q ^ (s + 1) ≠ 0 :=
    one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.succ_pos s) hs.le
  have hqq_s : TauCeti.qPochhammer q q s ≠ 0 := qPochhammer_ne_zero_of_le hqq (by omega)
  have hqfac : q * (1 - q ^ (1 - (N : ℤ)) * q ^ s) * (b * q ^ ((N : ℤ) - 1)) =
      b * (q ^ N - q ^ (s + 1)) := by
    have h1 : q * q ^ ((N : ℤ) - 1) = q ^ N := by
      rw [← zpow_one_add₀ hq₀, ← zpow_natCast q N]; congr 1; ring
    have h2 : q * (q ^ (1 - (N : ℤ)) * q ^ s) * q ^ ((N : ℤ) - 1) = q ^ (s + 1) := by
      rw [← zpow_natCast q s, ← zpow_add₀ hq₀, ← zpow_one_add₀ hq₀, ← zpow_add₀ hq₀,
        ← zpow_natCast q (s + 1)]
      congr 1; push_cast; ring
    calc
      q * (1 - q ^ (1 - (N : ℤ)) * q ^ s) * (b * q ^ ((N : ℤ) - 1))
        = b * (q * q ^ ((N : ℤ) - 1) - q * (q ^ (1 - (N : ℤ)) * q ^ s) * q ^ ((N : ℤ) - 1)) := by
          ring
      _ = b * (q ^ N - q ^ (s + 1)) := by rw [h1, h2]
  rw [pastroWeight_def, pastroWeight_def]
  change q * (1 - q ^ (s + 1)) *
      ((TauCeti.qPochhammer b q (N - 1))⁻¹ *
        (TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q (s + 1) / TauCeti.qPochhammer q q (s + 1)) *
        (b * q ^ ((N : ℤ) - 1)) ^ (s + 1)) = _
  rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ' q s,
    pow_succ (b * q ^ ((N : ℤ) - 1)) s]
  calc
    q * (1 - q ^ (s + 1)) *
        ((TauCeti.qPochhammer b q (N - 1))⁻¹ *
          (TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q s * (1 - q ^ (1 - (N : ℤ)) * q ^ s) /
            (TauCeti.qPochhammer q q s * (1 - q ^ (s + 1)))) *
          ((b * q ^ ((N : ℤ) - 1)) ^ s * (b * q ^ ((N : ℤ) - 1))))
      = (q * (1 - q ^ (1 - (N : ℤ)) * q ^ s) * (b * q ^ ((N : ℤ) - 1))) *
          ((TauCeti.qPochhammer b q (N - 1))⁻¹ *
            (TauCeti.qPochhammer (q ^ (1 - (N : ℤ))) q s / TauCeti.qPochhammer q q s) *
            (b * q ^ ((N : ℤ) - 1)) ^ s) := by field_simp [h1q, hqq_s]
    _ = _ := by rw [hqfac]

private lemma pastroWeight_step_pred {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) {s : Fin N} (hs : 0 < (s : ℕ)) :
    q * (1 - q ^ (s : ℕ)) * pastroWeight N b q s =
      b * (q ^ N - q ^ (s : ℕ)) * pastroWeight N b q ⟨(s : ℕ) - 1, by omega⟩ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hs)
  rw [Nat.succ_eq_add_one] at hm
  have hstep := pastroWeight_step (b := b) hq₀ hqq (show m + 1 < N by omega)
  have hfin1 : (⟨m + 1, by omega⟩ : Fin N) = s := Fin.ext (by dsimp; omega)
  have hfin2 : (⟨m, by omega⟩ : Fin N) = ⟨(s : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin1, hfin2, ← hm] at hstep
  exact hstep

/-- Backward weight ratio $w_{s - 1} / w_s = \frac{q(1 - q^s)}{b(q^N - q^s)}$ for `0 < s`. -/
theorem pastroWeight_pred_div {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) (s : Fin N) (hs : 0 < (s : ℕ)) :
    pastroWeight N b q ⟨(s : ℕ) - 1, by omega⟩ / pastroWeight N b q s =
      q * (1 - q ^ (s : ℕ)) / (b * (q ^ N - q ^ (s : ℕ))) := by
  have hstep := pastroWeight_step_pred (b := b) hq₀ hqq hs
  have hws : pastroWeight N b q s ≠ 0 := pastroWeight_ne_zero hq₀ hqq hb₀ hb s
  have hden : b * (q ^ N - q ^ (s : ℕ)) ≠ 0 :=
    mul_ne_zero hb₀ (pow_sub_pow_ne_zero_of_qPochhammer hq₀ hqq hs s.isLt)
  rw [div_eq_div_iff hws hden]
  linear_combination -hstep

/-- Forward weight ratio $w_{s + 1} / w_s = \frac{b(q^N - q^{s + 1})}{q(1 - q^{s + 1})}$ for
`s + 1 < N`. -/
theorem pastroWeight_succ_div {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q (N - 1) ≠ 0) (s : Fin N) (hs : (s : ℕ) + 1 < N) :
    pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ / pastroWeight N b q s =
      b * (q ^ N - q ^ ((s : ℕ) + 1)) / (q * (1 - q ^ ((s : ℕ) + 1))) := by
  have hstep := pastroWeight_step (b := b) hq₀ hqq hs
  have hws : pastroWeight N b q s ≠ 0 := pastroWeight_ne_zero hq₀ hqq hb₀ hb s
  have hden : q * (1 - q ^ ((s : ℕ) + 1)) ≠ 0 :=
    mul_ne_zero hq₀ (one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.succ_pos _) hs.le)
  rw [div_eq_div_iff hws hden]
  linear_combination hstep

private lemma sum_fin_shiftPlus (N : ℕ) (F : Fin N → Fin N → K) :
    ∑ s : Fin N, (if h : (s : ℕ) + 1 < N then F s ⟨(s : ℕ) + 1, h⟩ else 0) =
      ∑ s : Fin N, (if h : 0 < (s : ℕ) then F ⟨(s : ℕ) - 1, by omega⟩ s else 0) := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, Fin.val_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_lt_succ_iff, i.isLt, ↓reduceDIte,
      Nat.succ_pos, Nat.add_sub_cancel]
    rfl

private lemma isGridAdjoint_shiftMinus_add_diag {N : ℕ} {b q : K}
    (c₁ c₂ d : Fin N → K)
    (hc : ∀ (s : Fin N) (hs : (s : ℕ) + 1 < N),
      pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ * c₁ ⟨(s : ℕ) + 1, hs⟩ =
        pastroWeight N b q s * c₂ s)
    (W WStar : Module.End K (Fin N → K))
    (hW : ∀ f s, W f s = c₁ s * gridShiftMinus N f s + d s * f s)
    (hWStar : ∀ f s, WStar f s = c₂ s * gridShiftPlus N f s + d s * f s) :
    IsGridAdjoint N b q W WStar := by
  rw [isGridAdjoint_iff]
  intro f g
  rw [gridInner_def, gridInner_def]
  have hL : ∑ s : Fin N, pastroWeight N b q s * W f s * g s =
      (∑ s : Fin N, if h : 0 < (s : ℕ) then
        pastroWeight N b q s * c₁ s * f ⟨(s : ℕ) - 1, by omega⟩ * g s else 0) +
      ∑ s : Fin N, pastroWeight N b q s * d s * f s * g s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hW f s, gridShiftMinus_apply]; split_ifs <;> ring
  have hR : ∑ s : Fin N, pastroWeight N b q s * f s * WStar g s =
      (∑ s : Fin N, if h : (s : ℕ) + 1 < N then
        pastroWeight N b q s * c₂ s * f s * g ⟨(s : ℕ) + 1, h⟩ else 0) +
      ∑ s : Fin N, pastroWeight N b q s * d s * f s * g s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hWStar g s, gridShiftPlus_apply]; split_ifs <;> ring
  rw [hL, hR, ← sum_fin_shiftPlus N (fun s t ↦ pastroWeight N b q t * c₁ t * f s * g t)]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hs
  · rw [hc s hs]
  · rfl

/-- Explicit adjoint $(T^+)^* = \frac{q(1 - q^s)}{b(q^N - q^s)} T^-$ of `gridShiftPlus N`. -/
def gridShiftPlusAdj (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s := (q * (1 - q ^ (s : ℕ)) / (b * (q ^ N - q ^ (s : ℕ)))) * gridShiftMinus N f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridShiftPlusAdj`. -/
theorem gridShiftPlusAdj_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridShiftPlusAdj N b q f = fun s : Fin N ↦
      (q * (1 - q ^ (s : ℕ)) / (b * (q ^ N - q ^ (s : ℕ)))) * gridShiftMinus N f s := by rfl

/-- Pointwise evaluation formula for `gridShiftPlusAdj`. -/
@[simp, grind =]
theorem gridShiftPlusAdj_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridShiftPlusAdj N b q f s =
      (q * (1 - q ^ (s : ℕ)) / (b * (q ^ N - q ^ (s : ℕ)))) * gridShiftMinus N f s := by rfl

/-- Explicit adjoint $(T^-)^* = \frac{b(q^N - q^{s + 1})}{q(1 - q^{s + 1})} T^+$ of
`gridShiftMinus N`. -/
def gridShiftMinusAdj (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s :=
    (b * (q ^ N - q ^ ((s : ℕ) + 1)) / (q * (1 - q ^ ((s : ℕ) + 1)))) * gridShiftPlus N f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridShiftMinusAdj`. -/
theorem gridShiftMinusAdj_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridShiftMinusAdj N b q f = fun s : Fin N ↦
      (b * (q ^ N - q ^ ((s : ℕ) + 1)) / (q * (1 - q ^ ((s : ℕ) + 1)))) *
        gridShiftPlus N f s := by rfl

/-- Pointwise evaluation formula for `gridShiftMinusAdj`. -/
@[simp, grind =]
theorem gridShiftMinusAdj_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridShiftMinusAdj N b q f s =
      (b * (q ^ N - q ^ ((s : ℕ) + 1)) / (q * (1 - q ^ ((s : ℕ) + 1)))) *
        gridShiftPlus N f s := by rfl

/-- `gridShiftPlusAdj N b q` is the weighted grid adjoint of `gridShiftPlus N`. -/
theorem isGridAdjoint_gridShiftPlus {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) :
    IsGridAdjoint N b q (gridShiftPlus N) (gridShiftPlusAdj N b q) := by
  refine (isGridAdjoint_shiftMinus_add_diag
    (fun s ↦ q * (1 - q ^ (s : ℕ)) / (b * (q ^ N - q ^ (s : ℕ)))) (fun _ ↦ 1) (fun _ ↦ 0)
    ?_ (gridShiftPlusAdj N b q) (gridShiftPlus N)
    (fun f s ↦ by rw [gridShiftPlusAdj_apply, zero_mul, add_zero])
    (fun f s ↦ by rw [one_mul, zero_mul, add_zero])).symm
  intro s hs
  have hstep := pastroWeight_step (b := b) hq₀ hqq hs
  have hden : b * (q ^ N - q ^ ((s : ℕ) + 1)) ≠ 0 :=
    mul_ne_zero hb₀ (pow_sub_pow_ne_zero_of_qPochhammer hq₀ hqq (Nat.succ_pos _) hs)
  change pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ *
      (q * (1 - q ^ ((s : ℕ) + 1)) / (b * (q ^ N - q ^ ((s : ℕ) + 1)))) =
    pastroWeight N b q s * 1
  rw [mul_one, mul_div_assoc', div_eq_iff hden]
  linear_combination hstep

/-- `gridShiftMinusAdj N b q` is the weighted grid adjoint of `gridShiftMinus N`. -/
theorem isGridAdjoint_gridShiftMinus {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) :
    IsGridAdjoint N b q (gridShiftMinus N) (gridShiftMinusAdj N b q) := by
  refine isGridAdjoint_shiftMinus_add_diag (fun _ ↦ 1)
    (fun s ↦ b * (q ^ N - q ^ ((s : ℕ) + 1)) / (q * (1 - q ^ ((s : ℕ) + 1)))) (fun _ ↦ 0)
    ?_ (gridShiftMinus N) (gridShiftMinusAdj N b q)
    (fun f s ↦ by rw [one_mul, zero_mul, add_zero])
    (fun f s ↦ by rw [gridShiftMinusAdj_apply, zero_mul, add_zero])
  intro s hs
  have hstep := pastroWeight_step (b := b) hq₀ hqq hs
  have hden : q * (1 - q ^ ((s : ℕ) + 1)) ≠ 0 :=
    mul_ne_zero hq₀ (one_sub_pow_ne_zero_of_qPochhammer hqq (Nat.succ_pos _) hs.le)
  rw [mul_one, mul_div_assoc', eq_div_iff hden]
  linear_combination hstep

/-- Explicit adjoint operator $X^* = b(q^{s + 1} - q^N) T^+ + q(1 - b q^s) \mathcal{I}$ of
`gridOpX N b q`. -/
def gridOpXAdj (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s :=
    b * (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s + q * (1 - b * q ^ (s : ℕ)) * f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridOpXAdj`. -/
theorem gridOpXAdj_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridOpXAdj N b q f = fun s : Fin N ↦
      b * (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s +
        q * (1 - b * q ^ (s : ℕ)) * f s := by rfl

/-- Pointwise evaluation formula for `gridOpXAdj`. -/
@[simp, grind =]
theorem gridOpXAdj_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridOpXAdj N b q f s =
      b * (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s +
        q * (1 - b * q ^ (s : ℕ)) * f s := by rfl

/-- Explicit adjoint operator
$Y^* = b^{-1} q(q^s - 1) T^- + (q^N - b^{-1} q^{s + 1}) \mathcal{I}$ of `gridOpY N b q`. -/
def gridOpYAdj (N : ℕ) (b q : K) : Module.End K (Fin N → K) where
  toFun f s :=
    b⁻¹ * q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s + (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s
  map_add' f g := by ext s; simp only [map_add, Pi.add_apply]; ring
  map_smul' c f := by
    ext s; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Function-level unfolding identity for `gridOpYAdj`. -/
theorem gridOpYAdj_def (N : ℕ) (b q : K) (f : Fin N → K) :
    gridOpYAdj N b q f = fun s : Fin N ↦
      b⁻¹ * q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s +
        (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s := by rfl

/-- Pointwise evaluation formula for `gridOpYAdj`. -/
@[simp, grind =]
theorem gridOpYAdj_apply (N : ℕ) (b q : K) (f : Fin N → K) (s : Fin N) :
    gridOpYAdj N b q f s =
      b⁻¹ * q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s +
        (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s := by rfl

/-- `gridOpXAdj N b q` is the weighted grid adjoint of `gridOpX N b q`. -/
theorem isGridAdjoint_gridOpX {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) :
    IsGridAdjoint N b q (gridOpX N b q) (gridOpXAdj N b q) := by
  refine isGridAdjoint_shiftMinus_add_diag (fun s ↦ q * (q ^ (s : ℕ) - 1))
    (fun s ↦ b * (q ^ ((s : ℕ) + 1) - q ^ N)) (fun s ↦ q * (1 - b * q ^ (s : ℕ))) ?_
    (gridOpX N b q) (gridOpXAdj N b q)
    (fun f s ↦ gridOpX_apply N b q f s) (fun f s ↦ gridOpXAdj_apply N b q f s)
  intro s hs
  have hstep := pastroWeight_step (b := b) hq₀ hqq hs
  change pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ * (q * (q ^ ((s : ℕ) + 1) - 1)) = _
  linear_combination -hstep

/-- `gridOpYAdj N b q` is the weighted grid adjoint of `gridOpY N b q`. -/
theorem isGridAdjoint_gridOpY {N : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0) :
    IsGridAdjoint N b q (gridOpY N b q) (gridOpYAdj N b q) := by
  refine (isGridAdjoint_shiftMinus_add_diag (fun s ↦ b⁻¹ * q * (q ^ (s : ℕ) - 1))
    (fun s ↦ q ^ ((s : ℕ) + 1) - q ^ N) (fun s ↦ q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) ?_
    (gridOpYAdj N b q) (gridOpY N b q)
    (fun f s ↦ gridOpYAdj_apply N b q f s) (fun f s ↦ gridOpY_apply N b q f s)).symm
  intro s hs
  have hstep := pastroWeight_step (b := b) hq₀ hqq hs
  change pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ * (b⁻¹ * q * (q ^ ((s : ℕ) + 1) - 1)) = _
  apply mul_left_cancel₀ hb₀
  calc
    b * (pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩ * (b⁻¹ * q * (q ^ ((s : ℕ) + 1) - 1)))
      = -(q * (1 - q ^ ((s : ℕ) + 1)) * pastroWeight N b q ⟨(s : ℕ) + 1, hs⟩) := by
        field_simp [hb₀]; ring
    _ = -(b * (q ^ N - q ^ ((s : ℕ) + 1)) * pastroWeight N b q s) := by rw [hstep]
    _ = b * (pastroWeight N b q s * (q ^ ((s : ℕ) + 1) - q ^ N)) := by ring

/-! ### 4. Involution $\tau$, Transformed GEVP, 1D Characterization, and Recovery of $R_n(x_s)$ -/

/-- The parameter involution $b \mapsto b^{-1} q^{1 - N}$ underlying $\tau$. -/
def tauParam (N : ℕ) (q b : K) : K := b⁻¹ * q ^ (1 - (N : ℤ))

/-- Unfolding identity for `tauParam`. -/
theorem tauParam_def (N : ℕ) (q b : K) : tauParam N q b = b⁻¹ * q ^ (1 - (N : ℤ)) := by rfl

/-- `tauParam N q b` is nonzero whenever `b ≠ 0` and `q ≠ 0`. -/
theorem tauParam_ne_zero {N : ℕ} {q b : K} (hb : b ≠ 0) (hq : q ≠ 0) : tauParam N q b ≠ 0 := by
  rw [tauParam_def]; exact mul_ne_zero (inv_ne_zero hb) (zpow_ne_zero _ hq)

/-- `tauParam N q` is an involution whenever `q ≠ 0`. -/
theorem tauParam_involutive {N : ℕ} {q : K} (hq : q ≠ 0) (b : K) :
    tauParam N q (tauParam N q b) = b := by
  simp only [tauParam_def, mul_inv, inv_inv, ← zpow_neg]
  rw [mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]

/-- The grid-reversal linear involution $f \mapsto f \circ \mathrm{gridRev}$ on `Fin N → K`. -/
def gridRevLinearEquiv (N : ℕ) : (Fin N → K) ≃ₗ[K] (Fin N → K) where
  toFun f s := f (gridRev s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f s := f (gridRev s)
  left_inv f := by ext s; simp
  right_inv f := by ext s; simp

/-- Function-level unfolding identity for `gridRevLinearEquiv`. -/
theorem gridRevLinearEquiv_def (N : ℕ) (f : Fin N → K) :
    gridRevLinearEquiv (K := K) N f = fun s ↦ f (gridRev s) := by rfl

/-- Pointwise evaluation formula for `gridRevLinearEquiv`. -/
@[simp, grind =]
theorem gridRevLinearEquiv_apply (N : ℕ) (f : Fin N → K) (s : Fin N) :
    gridRevLinearEquiv (K := K) N f s = f (gridRev s) := by rfl

/-- Pointwise evaluation formula for `(gridRevLinearEquiv N).symm`. -/
@[simp, grind =]
theorem gridRevLinearEquiv_symm_apply (N : ℕ) (f : Fin N → K) (s : Fin N) :
    (gridRevLinearEquiv (K := K) N).symm f s = f (gridRev s) := by rfl

/-- The involution $\tau : (b, s) \mapsto (b^{-1} q^{1 - N}, N - 1 - s)$ acting on $b$-dependent
grid functions `F : K → Fin N → K`. -/
def tauGrid (N : ℕ) (q : K) (F : K → Fin N → K) (b : K) (s : Fin N) : K :=
  F (tauParam N q b) (gridRev s)

/-- Unfolding identity for `tauGrid`. -/
theorem tauGrid_def (N : ℕ) (q : K) (F : K → Fin N → K) (b : K) (s : Fin N) :
    tauGrid N q F b s = F (tauParam N q b) (gridRev s) := by rfl

/-- Pointwise evaluation formula for `tauGrid`. -/
@[simp, grind =]
theorem tauGrid_apply (N : ℕ) (q : K) (F : K → Fin N → K) (b : K) (s : Fin N) :
    tauGrid N q F b s = F (tauParam N q b) (gridRev s) := by rfl

/-- Applying `tauGrid N q` twice is the identity whenever `q ≠ 0`. -/
theorem tauGrid_involutive {N : ℕ} {q : K} (hq : q ≠ 0) (F : K → Fin N → K) :
    tauGrid N q (tauGrid N q F) = F := by
  ext b s; rw [tauGrid_apply, tauGrid_apply, tauParam_involutive hq, gridRev_gridRev]

/-- Composition identity $\tau = \mathcal{S} \circ \mathcal{T}$ on `K → Fin N → K`. -/
theorem tauGrid_eq_paramShiftS_paramTransformT {N : ℕ} {q : K} (hq : q ≠ 0) (F : K → Fin N → K)
    (b : K) (s : Fin N) :
    tauGrid N q F b s = paramShiftS q (paramTransformT q F) b s := by
  rw [tauGrid_apply, tauParam_def, paramShiftS_apply, paramTransformT_apply, mul_inv, mul_assoc]
  have hexp : q⁻¹ * q ^ (2 - (N : ℤ)) = q ^ (1 - (N : ℤ)) := by
    rw [← zpow_neg_one q, ← zpow_add₀ hq]; congr 1; ring
  rw [hexp]

/-- Composition identity $\tau \circ \mathcal{S} = \mathcal{T}$ on `K → Fin N → K`. -/
theorem tauGrid_paramShiftS_eq_paramTransformT {N : ℕ} {q : K} (hq : q ≠ 0) (F : K → Fin N → K)
    (b : K) (s : Fin N) :
    tauGrid N q (paramShiftS q F) b s = paramTransformT q F b s := by
  rw [tauGrid_apply, tauParam_def, paramShiftS_apply, paramTransformT_apply, mul_assoc]
  have hexp : q ^ (1 - (N : ℤ)) * q = q ^ (2 - (N : ℤ)) := by
    rw [← zpow_add_one₀ hq]; congr 1; ring
  rw [hexp]

/-- Conjugation action of $\tau$ on $b$-dependent linear endomorphisms of `Fin N → K`:
$(\tau(W)_b f)(s) = (W_{\tau(b)} (f \circ \mathrm{gridRev}))(\mathrm{gridRev}\, s)$. -/
def tauEnd (N : ℕ) (q : K) (W : K → Module.End K (Fin N → K)) (b : K) :
    Module.End K (Fin N → K) where
  toFun f s := W (tauParam N q b) (gridRevLinearEquiv N f) (gridRev s)
  map_add' f g := by ext s; simp [map_add]
  map_smul' c f := by ext s; simp [map_smul]

/-- Function-level unfolding identity for `tauEnd`. -/
theorem tauEnd_def (N : ℕ) (q : K) (W : K → Module.End K (Fin N → K)) (b : K) (f : Fin N → K) :
    tauEnd N q W b f = fun s ↦ W (tauParam N q b) (gridRevLinearEquiv N f) (gridRev s) := by rfl

/-- Pointwise evaluation formula for `tauEnd`. -/
@[simp, grind =]
theorem tauEnd_apply (N : ℕ) (q : K) (W : K → Module.End K (Fin N → K)) (b : K) (f : Fin N → K)
    (s : Fin N) :
    tauEnd N q W b f s = W (tauParam N q b) (gridRevLinearEquiv N f) (gridRev s) := by rfl

/-- Applying `tauEnd N q` twice returns the original operator family whenever `q ≠ 0`. -/
theorem tauEnd_involutive {N : ℕ} {q : K} (hq : q ≠ 0) (W : K → Module.End K (Fin N → K)) (b : K) :
    tauEnd N q (tauEnd N q W) b = W b := by
  refine LinearMap.ext fun f ↦ funext fun s ↦ ?_
  rw [tauEnd_apply, tauEnd_apply, tauParam_involutive hq, gridRev_gridRev]
  refine congrFun (congrArg (W b) ?_) s
  ext t; simp

/-- $\tau(T^+) = T^-$ on `Fin N → K`. -/
theorem tauEnd_shiftPlus (N : ℕ) (q b : K) :
    tauEnd N q (fun _ ↦ gridShiftPlus N) b = gridShiftMinus N := by
  refine LinearMap.ext fun f ↦ funext fun s ↦ ?_
  rw [tauEnd_apply, gridShiftPlus_apply, gridShiftMinus_apply]
  split_ifs with h1 h2 h2
  · rw [gridRevLinearEquiv_apply]; congr 1; ext; simp only [coe_gridRev]; omega
  · simp only [coe_gridRev] at h1; omega
  · simp only [coe_gridRev] at h1; omega
  · rfl

/-- $\tau(T^-) = T^+$ on `Fin N → K`. -/
theorem tauEnd_shiftMinus (N : ℕ) (q b : K) :
    tauEnd N q (fun _ ↦ gridShiftMinus N) b = gridShiftPlus N := by
  refine LinearMap.ext fun f ↦ funext fun s ↦ ?_
  rw [tauEnd_apply, gridShiftMinus_apply, gridShiftPlus_apply]
  split_ifs with h1 h2 h2
  · rw [gridRevLinearEquiv_apply]; congr 1; ext; simp only [coe_gridRev]; omega
  · simp only [coe_gridRev] at h1; omega
  · simp only [coe_gridRev] at h1; omega
  · rfl

/-- Equivariance identity $\tau(W f(x_s)) = \tau(W) \tau(f(x_s))$ on `Fin N → K`. -/
theorem tauGrid_apply_op (N : ℕ) (q : K) (W : K → Module.End K (Fin N → K)) (F : K → Fin N → K)
    (b : K) :
    tauGrid N q (fun b' ↦ W b' (F b')) b = tauEnd N q W b (tauGrid N q F b) := by
  ext s
  rw [tauGrid_apply, tauEnd_apply]
  refine congrFun (congrArg (W (tauParam N q b)) ?_) (gridRev s)
  ext t; simp

/-- Relation between $X^*$ and $\tau(X)$: $X^* = -b q^s \tau(X)$ on `Fin N → K`. -/
theorem gridOpXAdj_eq_tauEnd {N : ℕ} {b q : K} (hb : b ≠ 0) (hq : q ≠ 0) (f : Fin N → K)
    (s : Fin N) :
    gridOpXAdj N b q f s = -b * q ^ (s : ℕ) * tauEnd N q (gridOpX N · q) b f s := by
  have hshift : gridShiftMinus N (gridRevLinearEquiv N f) (gridRev s) = gridShiftPlus N f s := by
    have h := congrFun (congrArg (fun T : Module.End K (Fin N → K) ↦ T f)
      (tauEnd_shiftMinus N q b)) s
    simpa [tauEnd_apply] using h
  have hqN : q ^ (s : ℕ) * (q * q ^ (N - 1 - (s : ℕ))) = q ^ N := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hqs : q ^ (s : ℕ) * (q ^ (1 - (N : ℤ)) * q ^ (N - 1 - (s : ℕ))) = 1 := by
    rw [← zpow_natCast q (s : ℕ), ← zpow_natCast q (N - 1 - (s : ℕ)), ← zpow_add₀ hq,
      ← zpow_add₀ hq, show ((s : ℕ) : ℤ) + (1 - (N : ℤ) + ((N - 1 - (s : ℕ) : ℕ) : ℤ)) = 0 by
        omega, zpow_zero]
  rw [gridOpXAdj_apply, tauEnd_apply, gridOpX_apply, hshift, gridRevLinearEquiv_apply,
    gridRev_gridRev, coe_gridRev, tauParam_def]
  calc
    b * (q ^ ((s : ℕ) + 1) - q ^ N) * gridShiftPlus N f s + q * (1 - b * q ^ (s : ℕ)) * f s
      = b * (q ^ (s : ℕ) * q - q ^ (s : ℕ) * (q * q ^ (N - 1 - (s : ℕ)))) * gridShiftPlus N f s +
          q * ((b * b⁻¹) * (q ^ (s : ℕ) * (q ^ (1 - (N : ℤ)) * q ^ (N - 1 - (s : ℕ)))) -
            b * q ^ (s : ℕ)) * f s := by
        rw [hqN, hqs, mul_inv_cancel₀ hb, mul_one, pow_succ]
    _ = _ := by ring

/-- Relation between $Y^*$ and $\tau(Y)$: $Y^* = -b^{-1} q^{s + 1 - N} \tau(Y)$ on `Fin N → K`. -/
theorem gridOpYAdj_eq_tauEnd {N : ℕ} {b q : K} (hb : b ≠ 0) (hq : q ≠ 0) (f : Fin N → K)
    (s : Fin N) :
    gridOpYAdj N b q f s =
      -b⁻¹ * q ^ ((s : ℕ) + 1 - (N : ℤ)) * tauEnd N q (gridOpY N · q) b f s := by
  have hshift : gridShiftPlus N (gridRevLinearEquiv N f) (gridRev s) = gridShiftMinus N f s := by
    have h := congrFun (congrArg (fun T : Module.End K (Fin N → K) ↦ T f)
      (tauEnd_shiftPlus N q b)) s
    simpa [tauEnd_apply] using h
  have hr : N - 1 - (s : ℕ) + 1 = N - (s : ℕ) := by omega
  have hq1 : q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ (N - (s : ℕ)) = q := by
    rw [← zpow_natCast q (N - (s : ℕ)), ← zpow_add₀ hq,
      show ((s : ℕ) : ℤ) + 1 - (N : ℤ) + ((N - (s : ℕ) : ℕ) : ℤ) = 1 by omega, zpow_one]
  have hq2 : q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ N = q ^ ((s : ℕ) + 1) := by
    rw [← zpow_natCast q N, ← zpow_add₀ hq, ← zpow_natCast q ((s : ℕ) + 1)]
    congr 1; push_cast; ring
  have hq3 : q ^ ((s : ℕ) + 1 - (N : ℤ)) * ((q ^ (1 - (N : ℤ)))⁻¹ * q ^ (N - (s : ℕ))) = q ^ N := by
    rw [← zpow_neg, ← zpow_natCast q (N - (s : ℕ)), ← zpow_add₀ hq, ← zpow_add₀ hq,
      ← zpow_natCast q N]
    congr 1; omega
  rw [gridOpYAdj_apply, tauEnd_apply, gridOpY_apply, hshift, gridRevLinearEquiv_apply,
    gridRev_gridRev, coe_gridRev, hr, tauParam_def, mul_inv, inv_inv]
  calc
    b⁻¹ * q * (q ^ (s : ℕ) - 1) * gridShiftMinus N f s +
        (q ^ N - b⁻¹ * q ^ ((s : ℕ) + 1)) * f s
      = b⁻¹ * (q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ N -
          q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ (N - (s : ℕ))) * gridShiftMinus N f s +
          ((b⁻¹ * b) * (q ^ ((s : ℕ) + 1 - (N : ℤ)) *
            ((q ^ (1 - (N : ℤ)))⁻¹ * q ^ (N - (s : ℕ)))) -
            b⁻¹ * (q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ N)) * f s := by
        rw [hq1, hq2, hq3, inv_mul_cancel₀ hb, one_mul, pow_succ']; ring
    _ = _ := by ring

/-- Action of $\tau$ on the generalized eigenvalue: $\tau(\lambda_n) = -b q^{n + N - 1}$. -/
theorem pastroEigenvalue_tauParam {N n : ℕ} {b q : K} (hq : q ≠ 0) :
    pastroEigenvalue (tauParam N q b) q n = -b * q ^ ((n : ℤ) + (N : ℤ) - 1) := by
  rw [pastroEigenvalue_def, tauParam_def, mul_inv, inv_inv, ← zpow_neg, ← zpow_natCast q n,
    ← neg_mul, mul_assoc, ← zpow_add₀ hq]
  congr 2; ring

/-- Equivalence between the adjoint GEVP $Y^* P^* = \lambda_n X^* P^*$ and the $\tau$-transformed
GEVP $\tau(Y) P^* = \tau(\lambda_n) \tau(X) P^*$. -/
theorem adjoint_gevp_iff_tauEnd_gevp {N n : ℕ} {b q : K} (hb : b ≠ 0) (hq : q ≠ 0)
    (PStar : Fin N → K) :
    gridOpYAdj N b q PStar = pastroEigenvalue b q n • gridOpXAdj N b q PStar ↔
      tauEnd N q (gridOpY N · q) b PStar =
        pastroEigenvalue (tauParam N q b) q n • tauEnd N q (gridOpX N · q) b PStar := by
  have hfactor : ∀ s : Fin N,
      pastroEigenvalue b q n * (-b * q ^ (s : ℕ)) =
        (-b⁻¹ * q ^ ((s : ℕ) + 1 - (N : ℤ))) * pastroEigenvalue (tauParam N q b) q n := fun s ↦ by
    rw [pastroEigenvalue_def, pastroEigenvalue_tauParam hq]
    have hqeq :
        q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ ((n : ℤ) + (N : ℤ) - 1) = q ^ n * q ^ (s : ℕ) := by
      rw [← zpow_add₀ hq, ← zpow_natCast q n, ← zpow_natCast q (s : ℕ), ← zpow_add₀ hq]
      congr 1; ring
    calc
      -b⁻¹ * q ^ n * (-b * q ^ (s : ℕ)) = (b⁻¹ * b) * (q ^ n * q ^ (s : ℕ)) := by ring
      _ = (b⁻¹ * b) * (q ^ ((s : ℕ) + 1 - (N : ℤ)) * q ^ ((n : ℤ) + (N : ℤ) - 1)) := by rw [hqeq]
      _ = _ := by ring
  constructor
  · intro h; ext s
    have hs := congrFun h s
    simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [gridOpYAdj_eq_tauEnd hb hq, gridOpXAdj_eq_tauEnd hb hq] at hs
    have hmul : (-b⁻¹ * q ^ ((s : ℕ) + 1 - (N : ℤ))) *
        (tauEnd N q (gridOpY N · q) b PStar s -
          pastroEigenvalue (tauParam N q b) q n * tauEnd N q (gridOpX N · q) b PStar s) = 0 := by
      linear_combination hs + tauEnd N q (gridOpX N · q) b PStar s * hfactor s
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb)) (zpow_ne_zero _ hq)))
  · intro h; ext s
    have hs := congrFun h s
    simp only [Pi.smul_apply, smul_eq_mul] at hs ⊢
    rw [gridOpYAdj_eq_tauEnd hb hq, gridOpXAdj_eq_tauEnd hb hq]
    linear_combination (-b⁻¹ * q ^ ((s : ℕ) + 1 - (N : ℤ))) * hs -
      tauEnd N q (gridOpX N · q) b PStar s * hfactor s

private lemma one_sub_tauParam_mul_pow_ne_zero {b q : K} {N k : ℕ} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hk : k < N) :
    1 - tauParam N q b * q ^ k ≠ 0 := by
  intro h0
  have h1 : b⁻¹ * q ^ (1 - (N : ℤ)) * q ^ k = 1 := by
    rw [← tauParam_def]; exact (sub_eq_zero.mp h0).symm
  have hq0 : q ^ (1 - (N : ℤ)) * q ^ k * q ^ (N - 1 - k) = 1 := by
    rw [← zpow_natCast q k, ← zpow_natCast q (N - 1 - k), ← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
      show 1 - (N : ℤ) + (k : ℤ) + ((N - 1 - k : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hbk : b * q ^ (N - 1 - k) = 1 := calc
    b * q ^ (N - 1 - k) = b * q ^ (N - 1 - k) * (b⁻¹ * q ^ (1 - (N : ℤ)) * q ^ k) := by
      rw [h1, mul_one]
    _ = (b * b⁻¹) * (q ^ (1 - (N : ℤ)) * q ^ k * q ^ (N - 1 - k)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hb₀, hq0, mul_one]
  exact TauCeti.qPochhammer_ne_zero_iff.mp hb (N - 1 - k) (by omega) hbk

private lemma qPochhammer_tauParam_ne_zero {N n : ℕ} {b q : K} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n ≤ N) :
    TauCeti.qPochhammer (tauParam N q b) q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦
    one_sub_tauParam_mul_pow_ne_zero hq₀ hb₀ hb (lt_of_lt_of_le hk hn) (by rw [h1, sub_self])

private lemma qPochhammer_tauParam_z_ne_zero {N n : ℕ} {b q : K} (hq₀ : q ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n ≤ N) :
    TauCeti.qPochhammer
      ((q ^ (1 - (N : ℤ)))⁻¹ * tauParam N q b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
  have harg :
      (q ^ (1 - (N : ℤ)))⁻¹ * tauParam N q b * q ^ (1 - (n : ℤ)) = b⁻¹ * q ^ (1 - (n : ℤ)) := by
    rw [tauParam_def]
    calc
      (q ^ (1 - (N : ℤ)))⁻¹ * (b⁻¹ * q ^ (1 - (N : ℤ))) * q ^ (1 - (n : ℤ))
        = b⁻¹ * ((q ^ (1 - (N : ℤ)))⁻¹ * q ^ (1 - (N : ℤ))) * q ^ (1 - (n : ℤ)) := by ring
      _ = b⁻¹ * q ^ (1 - (n : ℤ)) := by rw [inv_mul_cancel₀ (zpow_ne_zero _ hq₀), mul_one]
  rw [harg]
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
  have hq0 : q ^ (1 - (n : ℤ)) * q ^ k * q ^ (n - 1 - k) = 1 := by
    rw [← zpow_natCast q k, ← zpow_natCast q (n - 1 - k), ← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
      show 1 - (n : ℤ) + (k : ℤ) + ((n - 1 - k : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hbk : b * q ^ (n - 1 - k) = 1 := calc
    b * q ^ (n - 1 - k) = b * q ^ (n - 1 - k) * (b⁻¹ * q ^ (1 - (n : ℤ)) * q ^ k) := by
      rw [h1, mul_one]
    _ = (b * b⁻¹) * (q ^ (1 - (n : ℤ)) * q ^ k * q ^ (n - 1 - k)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hb₀, hq0, mul_one]
  exact TauCeti.qPochhammer_ne_zero_iff.mp hb (n - 1 - k) (by omega) hbk

private lemma qPochhammer_trunc_z_ne_zero {N n : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n ≤ N) :
    TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
  have hparam : (q ^ (1 - (N : ℤ)))⁻¹ * b * q ^ (1 - (n : ℤ)) = b * q ^ (N - n) := by
    rw [← zpow_neg, mul_right_comm, ← zpow_add₀ hq₀, mul_comm, ← zpow_natCast q (N - n)]
    congr 2; omega
  rw [hparam]
  have hsplit : TauCeti.qPochhammer b q N =
      TauCeti.qPochhammer b q (N - n) * TauCeti.qPochhammer (b * q ^ (N - n)) q n := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, TauCeti.qPochhammer_add]
  exact right_ne_zero_of_mul (hsplit ▸ hb)

/-- Applying $\tau$ to the grid GEVP of $P_n(x_s)$ produces
$\tau(Y) \tau(P_n) = \tau(\lambda_n) \tau(X) \tau(P_n)$ for `n ≤ N`. -/
theorem tauEnd_gevp_tauGrid_pastroPoly {N n : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n ≤ N) :
    tauEnd N q (gridOpY N · q) b
        (tauGrid N q (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) =
      pastroEigenvalue (tauParam N q b) q n •
        tauEnd N q (gridOpX N · q) b
          (tauGrid N q
            (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) := by
  rw [← tauGrid_apply_op, ← tauGrid_apply_op]
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, tauGrid_apply]
  have hgevp := congrFun (grid_pastroPoly_gevp (N := N) (tauParam_ne_zero (N := N) hb₀ hq₀) hq₀
    (qPochhammer_tauParam_ne_zero hq₀ hb₀ hb hn)
    (qPochhammer_tauParam_z_ne_zero hq₀ hb₀ hb hn)
    (qPochhammer_ne_zero_of_le hqq hn)) (gridRev s)
  simpa only [Pi.smul_apply, smul_eq_mul] using hgevp

/-- Existence of adjoint GEVP solutions: $\tau(P_n)$ satisfies
$Y^* \tau(P_n) = \lambda_n X^* \tau(P_n)$ for `n ≤ N`. -/
theorem adjoint_gevp_tauGrid_pastroPoly {N n : ℕ} {b q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb₀ : b ≠ 0)
    (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n ≤ N) :
    gridOpYAdj N b q
        (tauGrid N q (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) =
      pastroEigenvalue b q n •
        gridOpXAdj N b q
          (tauGrid N q
            (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) :=
  (adjoint_gevp_iff_tauEnd_gevp hb₀ hq₀ _).mpr (tauEnd_gevp_tauGrid_pastroPoly hq₀ hqq hb₀ hb hn)

private lemma pastroEigenvalue_ne_of_ne {b q : K} {N m n : ℕ} (hb : b ≠ 0) (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    pastroEigenvalue b q m ≠ pastroEigenvalue b q n := by
  intro heq
  rw [pastroEigenvalue_def, pastroEigenvalue_def] at heq
  have hpow : q ^ m = q ^ n := mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hb)) heq
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hmul : q ^ m * 1 = q ^ m * q ^ (n - m) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hlt.le, hpow]
    have h1 : q ^ (n - m) = 1 := (mul_left_cancel₀ (pow_ne_zero m hq₀) hmul).symm
    exact one_sub_pow_ne_zero_of_qPochhammer (k := n - m) hqq (by omega) (by omega)
      (by rw [h1, sub_self])
  · have hmul : q ^ n * 1 = q ^ n * q ^ (m - n) := by
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hgt.le, hpow]
    have h1 : q ^ (m - n) = 1 := (mul_left_cancel₀ (pow_ne_zero n hq₀) hmul).symm
    exact one_sub_pow_ne_zero_of_qPochhammer (k := m - n) hqq (by omega) (by omega)
      (by rw [h1, sub_self])

private lemma qPochhammer_neg_nat_ne_zero {q : K} {N n : ℕ} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hn : n ≤ N) :
    TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
  have hmul : q ^ (-(n : ℤ)) * q ^ k * q ^ (n - k) = 1 := by
    rw [← zpow_natCast q k, ← zpow_natCast q (n - k), ← zpow_add₀ hq₀, ← zpow_add₀ hq₀,
      show -(n : ℤ) + (k : ℤ) + ((n - k : ℕ) : ℤ) = 0 by omega, zpow_zero]
  rw [h1, one_mul] at hmul
  exact one_sub_pow_ne_zero_of_qPochhammer (k := n - k) hqq (by omega) (by omega)
    (by rw [hmul, sub_self])

private lemma qPochhammer_inv_mul_zpow_ne_zero {b q : K} {N n : ℕ} {d : ℤ} (hq₀ : q ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    (hlo : ∀ k < n, (-1 : ℤ) ≤ -d - (k : ℤ)) (hhi : ∀ k < n, -d - (k : ℤ) < (N : ℤ)) :
    TauCeti.qPochhammer (b⁻¹ * q ^ d) q n ≠ 0 := by
  refine TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦ ?_
  have hlo' := hlo k hk; have hhi' := hhi k hk
  set m : ℕ := Int.toNat (1 - d - (k : ℤ))
  have hm_cast : (m : ℤ) = 1 - d - (k : ℤ) := Int.toNat_of_nonneg (by omega)
  have hq0 : q⁻¹ * q ^ d * q ^ k * q ^ m = 1 := by
    rw [← zpow_neg_one q, ← zpow_natCast q k, ← zpow_natCast q m, ← zpow_add₀ hq₀,
      ← zpow_add₀ hq₀, ← zpow_add₀ hq₀, hm_cast,
      show (-1 : ℤ) + d + (k : ℤ) + (1 - d - (k : ℤ)) = 0 by ring, zpow_zero]
  have hbm : b * q⁻¹ * q ^ m = 1 := calc
    b * q⁻¹ * q ^ m = b * q⁻¹ * q ^ m * (b⁻¹ * q ^ d * q ^ k) := by rw [h1, mul_one]
    _ = (b * b⁻¹) * (q⁻¹ * q ^ d * q ^ k * q ^ m) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hb₀, hq0, mul_one]
  exact TauCeti.qPochhammer_ne_zero_iff.mp hb_ext m (by omega) hbm

private lemma grid_gevp_eq_smul_pastroPoly {N n : ℕ} {b' q : K} (hq₀ : q ≠ 0)
    (hqq : TauCeti.qPochhammer q q N ≠ 0) (hb'₀ : b' ≠ 0)
    (h1b' : ∀ m < N, 1 - b' * q ^ m ≠ 0)
    (hz' : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b' * q ^ (1 - (n : ℤ))) q n ≠ 0)
    (hn : n < N) {g : Fin N → K}
    (hg : gridOpY N b' q g = pastroEigenvalue b' q n • gridOpX N b' q g) :
    ∃ ν : K, ∀ s : Fin N,
      g s = ν * (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q s) := by
  classical
  have hinj : Set.InjOn (qGrid q (N := N)) (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)) :=
    (qGrid_injective hq₀ hqq).injOn
  set a : K := q ^ (1 - (N : ℤ))
  have ha : a ≠ 0 := zpow_ne_zero _ hq₀
  set p : Polynomial K := Lagrange.interpolate Finset.univ (qGrid q) g
  have hp_deg : p.degree < (N : WithBot ℕ) := by
    have h := Lagrange.degree_interpolate_lt (r := g) hinj
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hp_eval : ∀ s : Fin N, p.eval (qGrid q s) = g s := fun s ↦
    Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ s)
  set D : Polynomial K := opYPoly a b' q p - pastroEigenvalue b' q n • opXPoly b' q p
  have hD_deg_le : D.degree ≤ (N : WithBot ℕ) := by
    have hp1 : p.degree + 1 ≤ (N : WithBot ℕ) := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg ⊢
        have hdN : p.natDegree < N := by exact_mod_cast hp_deg
        exact_mod_cast Nat.succ_le_of_lt hdN
    exact (Polynomial.degree_sub_le _ _).trans (max_le ((degree_opYPoly_le a b' q p).trans hp1)
      ((Polynomial.degree_smul_le _ _).trans ((degree_opXPoly_le b' q p).trans hp1)))
  set S : Finset K := insert (0 : K) (Finset.univ.image (qGrid q))
  have h0_not_mem : (0 : K) ∉ Finset.univ.image (qGrid q (N := N)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun s hs ↦ qGrid_ne_zero hq₀ s hs
  have hD_zero : D = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S ?_ ?_
    · rw [Finset.card_insert_of_notMem h0_not_mem,
        Finset.card_image_of_injective _ (qGrid_injective hq₀ hqq), Finset.card_univ,
        Fintype.card_fin]
      exact lt_of_le_of_lt hD_deg_le (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · simp only [D, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul, eval_opYPoly,
          eval_opXPoly, opYFun_apply, opXFun_apply, mul_zero]; ring
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx_img
        have hgs := congrFun hg s
        simp only [Pi.smul_apply, smul_eq_mul] at hgs
        have hpfun : (fun t ↦ p.eval (qGrid q t)) = g := funext hp_eval
        simp only [D, a, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul,
          ← gridOpY_eval_poly hq₀, ← gridOpX_eval_poly hq₀, hpfun, hgs, sub_self]
  have hp_gevp : opYPoly a b' q p = pastroEigenvalue b' q n • opXPoly b' q p :=
    sub_eq_zero.mp hD_zero
  have hb'_poch : TauCeti.qPochhammer b' q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk h1 ↦
      h1b' k (lt_trans hk hn) (by rw [h1, sub_self])
  have hqq_n : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_le hqq hn.le
  have hPn_coeff : (pastroPoly a b' q n).coeff n = 1 := by
    rw [coeff_pastroPoly, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact pastroCoeff_self (qPochhammer_neg_nat_ne_zero hq₀ hqq hn.le) hb'_poch hz' hqq_n
  set r : Polynomial K := p - p.coeff n • pastroPoly a b' q n
  have hr_deg : r.degree < (N : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt (max_lt hp_deg
      ((Polynomial.degree_smul_le _ _).trans_lt
        ((degree_pastroPoly_le a b' q n).trans_lt (WithBot.coe_lt_coe.mpr hn))))
  have hr_gevp : opYPoly a b' q r = pastroEigenvalue b' q n • opXPoly b' q r := by
    dsimp only [r]
    rw [map_sub, map_sub, map_smul, map_smul, smul_sub, hp_gevp,
      pastroPoly_gevp ha hb'₀ hq₀ hb'_poch hz' hqq_n, smul_comm (p.coeff n)]
  have hr_coeff_n : r.coeff n = 0 := by
    simp only [r, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hPn_coeff,
      mul_one, sub_self]
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hm_lt : r.natDegree < N := by
      have hdeg := hr_deg
      rw [Polynomial.degree_eq_natDegree hr_ne] at hdeg
      exact_mod_cast hdeg
    have hcoeff_m : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr_ne
    have hmn : r.natDegree ≠ n := fun h ↦ hcoeff_m (h ▸ hr_coeff_n)
    exact pastroEigenvalue_ne_of_ne hb'₀ hq₀ hqq hn hm_lt hmn.symm
      (eq_pastroEigenvalue_of_gevp ha hb'₀ hq₀ (h1b' r.natDegree hm_lt)
        Polynomial.degree_le_natDegree hcoeff_m hr_gevp)
  refine ⟨p.coeff n, fun s ↦ ?_⟩
  have hp_eq : p = p.coeff n • pastroPoly a b' q n := sub_eq_zero.mp hr_zero
  rw [← hp_eval s]
  conv_lhs => rw [hp_eq]
  rw [Polynomial.eval_smul, smul_eq_mul]

/-- Complete 1D characterization of the adjoint GEVP solutions $P_n^*$ on `Fin N → K`: for `n < N`,
$P^*$ solves $Y^* P^* = \lambda_n X^* P^*$ if and only if $P^* = \nu \tau(P_n)$ for some scalar
$\nu \in K$ independent of $s$. -/
theorem adjoint_gevp_iff_exists_smul_tauGrid_pastroPoly {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb : TauCeti.qPochhammer b q N ≠ 0) (hn : n < N) (PStar : Fin N → K) :
    gridOpYAdj N b q PStar = pastroEigenvalue b q n • gridOpXAdj N b q PStar ↔
      ∃ ν : K, ∀ s : Fin N,
        PStar s = ν * tauGrid N q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b s := by
  constructor
  · intro hgevp
    have htau := (adjoint_gevp_iff_tauEnd_gevp hb₀ hq₀ PStar).mp hgevp
    set b' : K := tauParam N q b
    have hg : gridOpY N b' q (gridRevLinearEquiv N PStar) =
        pastroEigenvalue b' q n • gridOpX N b' q (gridRevLinearEquiv N PStar) := by
      ext t; simpa only [tauEnd_apply, Pi.smul_apply, smul_eq_mul, gridRev_gridRev] using
        congrFun htau (gridRev t)
    obtain ⟨ν, hν⟩ := grid_gevp_eq_smul_pastroPoly hq₀ hqq (tauParam_ne_zero hb₀ hq₀)
      (fun m hm ↦ one_sub_tauParam_mul_pow_ne_zero hq₀ hb₀ hb hm)
      (qPochhammer_tauParam_z_ne_zero hq₀ hb₀ hb hn.le) hn hg
    refine ⟨ν, fun s ↦ ?_⟩
    simpa only [gridRevLinearEquiv_apply, gridRev_gridRev, tauGrid_apply] using hν (gridRev s)
  · rintro ⟨ν, hν⟩
    have hP : PStar = ν • tauGrid N q
        (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b := by
      ext s; simpa only [Pi.smul_apply, smul_eq_mul] using hν s
    rw [hP, map_smul, map_smul, adjoint_gevp_tauGrid_pastroPoly hq₀ hqq hb₀ hb hn.le, smul_comm]

/-- Action of $X^*$ on $\nu \tau(F)$ in terms of $\tau(X F)$:
$X^* (\nu \tau(F))(x_s) = -b q^s \nu \tau(X F)(x_s)$. -/
theorem gridOpXAdj_smul_tauGrid_eq {N : ℕ} {b q : K} (hb : b ≠ 0) (hq : q ≠ 0) (ν : K)
    (F : K → Fin N → K) (s : Fin N) :
    gridOpXAdj N b q (ν • tauGrid N q F b) s =
      -b * q ^ (s : ℕ) * ν * tauGrid N q (fun b' ↦ gridOpX N b' q (F b')) b s := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul, gridOpXAdj_eq_tauEnd hb hq, ← tauGrid_apply_op]; ring

private lemma trunc_partner_param_eqs {N n : ℕ} {b q : K} (hq₀ : q ≠ 0) :
    q ^ (1 - (N : ℤ)) * b⁻¹ * q = b⁻¹ * q ^ (2 - (N : ℤ)) ∧
    (q ^ (1 - (N : ℤ)))⁻¹ * (b⁻¹ * q ^ (2 - (N : ℤ))) * q ^ (1 - (n : ℤ)) =
      b⁻¹ * q ^ (2 - (n : ℤ)) ∧
    q ^ 2 * (q ^ (1 - (N : ℤ)))⁻¹ = q ^ (N + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      q ^ (1 - (N : ℤ)) * b⁻¹ * q = b⁻¹ * (q ^ (1 - (N : ℤ)) * q) := by ring
      _ = b⁻¹ * q ^ (2 - (N : ℤ)) := by rw [← zpow_add_one₀ hq₀]; congr 2; ring
  · calc
      (q ^ (1 - (N : ℤ)))⁻¹ * (b⁻¹ * q ^ (2 - (N : ℤ))) * q ^ (1 - (n : ℤ))
        = b⁻¹ * ((q ^ (1 - (N : ℤ)))⁻¹ * q ^ (2 - (N : ℤ)) * q ^ (1 - (n : ℤ))) := by ring
      _ = b⁻¹ * q ^ (2 - (n : ℤ)) := by
          rw [← zpow_neg, ← zpow_add₀ hq₀, ← zpow_add₀ hq₀]; congr 2; ring
  · rw [← zpow_neg, ← zpow_natCast q 2, ← zpow_add₀ hq₀, ← zpow_natCast q (N + 1)]
    congr 1; push_cast; ring

/-- Transformed contiguity relation:
$\tau(X P_n(x_s)) = q^{-s} (q^{N - n} - b^{-1} q) \mathcal{T} P_n(x_s)$. -/
theorem tauGrid_gridOpX_pastroPoly_eq_transformT {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    (hn : n < N) (s : Fin N) :
    tauGrid N q
        (fun b' ↦ gridOpX N b' q
          (fun t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t))) b s =
      q ^ (-((s : ℕ) : ℤ)) * (q ^ (N - n) - b⁻¹ * q) *
        paramTransformT q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b s := by
  set b' : K := tauParam N q b
  have hb'q_eq : b' * q = b⁻¹ * q ^ (2 - (N : ℤ)) := by
    dsimp only [b']; rw [tauParam_def, mul_assoc, ← zpow_add_one₀ hq₀]; congr 2; ring
  have hz'_eq : (q ^ (1 - (N : ℤ)))⁻¹ * b' * q ^ (1 - (n : ℤ)) = b⁻¹ * q ^ (1 - (n : ℤ)) := by
    dsimp only [b']; rw [tauParam_def]
    calc
      (q ^ (1 - (N : ℤ)))⁻¹ * (b⁻¹ * q ^ (1 - (N : ℤ))) * q ^ (1 - (n : ℤ))
        = b⁻¹ * ((q ^ (1 - (N : ℤ)))⁻¹ * q ^ (1 - (N : ℤ))) * q ^ (1 - (n : ℤ)) := by ring
      _ = b⁻¹ * q ^ (1 - (n : ℤ)) := by rw [inv_mul_cancel₀ (zpow_ne_zero _ hq₀), mul_one]
  have hzq'_eq : (q ^ (1 - (N : ℤ)))⁻¹ * (b' * q) * q ^ (1 - (n : ℤ)) =
      b⁻¹ * q ^ (2 - (n : ℤ)) := by
    rw [hb'q_eq]; exact (trunc_partner_param_eqs (N := N) (n := n) (b := b) hq₀).2.1
  have hb' : TauCeti.qPochhammer b' q n ≠ 0 := by
    dsimp only [b']; rw [tauParam_def]
    exact qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega)
      (fun k hk ↦ by omega)
  have hbq' : TauCeti.qPochhammer (b' * q) q n ≠ 0 := by
    rw [hb'q_eq]; exact qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega)
      (fun k hk ↦ by omega)
  have hz' : TauCeti.qPochhammer ((q ^ (1 - (N : ℤ)))⁻¹ * b' * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
    rw [hz'_eq]; exact qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega)
      (fun k hk ↦ by omega)
  have hzq' : TauCeti.qPochhammer
      ((q ^ (1 - (N : ℤ)))⁻¹ * (b' * q) * q ^ (1 - (n : ℤ))) q n ≠ 0 := by
    rw [hzq'_eq]; exact qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega)
      (fun k hk ↦ by omega)
  rw [tauGrid_apply, gridOpX_pastroPoly_eq_paramShiftS hq₀ hb' hbq' hz' hzq'
    (qPochhammer_ne_zero_of_le hqq hn.le) (gridRev s)]
  have hT : paramShiftS q
        (fun b'' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b'' q n).eval (qGrid q t)) b' (gridRev s) =
      paramTransformT q
        (fun b'' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b'' q n).eval (qGrid q t)) b s := by
    simpa only [tauGrid_apply] using tauGrid_paramShiftS_eq_paramTransformT (N := N) hq₀
      (fun b'' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b'' q n).eval (qGrid q t)) b s
  rw [hT]; congr 1
  have hr : (gridRev s : ℕ) + 1 = N - (s : ℕ) := by simp only [coe_gridRev]; omega
  rw [hr, show b' = b⁻¹ * q ^ (1 - (N : ℤ)) by dsimp only [b']; rw [tauParam_def]]
  have h1 : q ^ (-(n : ℤ)) * q ^ (N - (s : ℕ)) = q ^ (-((s : ℕ) : ℤ)) * q ^ (N - n) := by
    rw [← zpow_natCast q (N - (s : ℕ)), ← zpow_natCast q (N - n),
      ← zpow_add₀ hq₀, ← zpow_add₀ hq₀]
    congr 1; omega
  have h2 : q ^ (1 - (N : ℤ)) * q ^ (N - (s : ℕ)) = q ^ (-((s : ℕ) : ℤ)) * q := by
    rw [← zpow_natCast q (N - (s : ℕ)), ← zpow_add₀ hq₀, ← zpow_add_one₀ hq₀]; congr 1; omega
  calc
    (q ^ (-(n : ℤ)) - b⁻¹ * q ^ (1 - (N : ℤ))) * q ^ (N - (s : ℕ))
      = q ^ (-(n : ℤ)) * q ^ (N - (s : ℕ)) - b⁻¹ * (q ^ (1 - (N : ℤ)) * q ^ (N - (s : ℕ))) := by
        ring
    _ = q ^ (-((s : ℕ) : ℤ)) * q ^ (N - n) - b⁻¹ * (q ^ (-((s : ℕ) : ℤ)) * q) := by rw [h1, h2]
    _ = _ := by ring

/-- Operator derivation of the biorthogonal partners $R_n(x_s) = X^* P_n^*(x_s)$:
$X^* (\tau(P_n))(x_s) = (q - b q^{N - n}) \mathcal{T} P_n(x_s)$. -/
theorem gridOpXAdj_tauGrid_pastroPoly_eq_transformT {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    (hn : n < N) (s : Fin N) :
    gridOpXAdj N b q
        (tauGrid N q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) s =
      (q - b * q ^ (N - n)) *
        paramTransformT q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b s := by
  have h1 := gridOpXAdj_smul_tauGrid_eq hb₀ hq₀ 1
    (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) s
  rw [one_smul, mul_one, tauGrid_gridOpX_pastroPoly_eq_transformT hq₀ hqq hb₀ hb_ext hn s] at h1
  rw [h1, ← mul_assoc]; congr 1
  have hqs : q ^ (s : ℕ) * q ^ (-((s : ℕ) : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq₀)]
  calc
    -b * q ^ (s : ℕ) * (q ^ (-((s : ℕ) : ℤ)) * (q ^ (N - n) - b⁻¹ * q))
      = (-b) * (q ^ (s : ℕ) * q ^ (-((s : ℕ) : ℤ))) * (q ^ (N - n) - b⁻¹ * q) := by ring
    _ = (b * b⁻¹) * q - b * q ^ (N - n) := by rw [hqs]; ring
    _ = q - b * q ^ (N - n) := by rw [mul_inv_cancel₀ hb₀, one_mul]

/-- Exact prefactor ratio between `pastroPartnerLaurent` and the $\mathcal{T}$-transformed Pastro
polynomial at truncation $a = q^{1 - N}$:
`pastroPartnerPrefactor (q ^ (1 - N)) b q n = ((q ^ (N + 1)) ^ n)⁻¹ * pastroPrefactor ...`. -/
theorem pastroPartnerPrefactor_trunc_eq {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) (hn : n < N) :
    pastroPartnerPrefactor (q ^ (1 - (N : ℤ))) b q n =
      ((q ^ (N + 1)) ^ n)⁻¹ *
        pastroPrefactor (q ^ (1 - (N : ℤ))) (b⁻¹ * q ^ (2 - (N : ℤ))) q n := by
  set a : K := q ^ (1 - (N : ℤ))
  set b' : K := b⁻¹ * q ^ (2 - (N : ℤ))
  obtain ⟨hab_eq, hz_eq, hqa⟩ := trunc_partner_param_eqs (N := N) (n := n) (b := b) hq₀
  have hab_eq' : a * b⁻¹ * q = b' := hab_eq
  have hz_eq' : a⁻¹ * b' * q ^ (1 - (n : ℤ)) = b⁻¹ * q ^ (2 - (n : ℤ)) := hz_eq
  have hqa' : q ^ 2 * a⁻¹ = q ^ (N + 1) := hqa
  have hqq_n : TauCeti.qPochhammer q q n ≠ 0 := qPochhammer_ne_zero_of_le hqq hn.le
  have hqn_n : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n ≠ 0 :=
    qPochhammer_neg_nat_ne_zero hq₀ hqq hn.le
  have hb'_n : TauCeti.qPochhammer b' q n ≠ 0 :=
    qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega) (fun k hk ↦ by omega)
  have hbq_n : TauCeti.qPochhammer (b * q⁻¹) q n ≠ 0 :=
    qPochhammer_ne_zero_of_le hb_ext (by omega)
  have hz_n : TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n ≠ 0 :=
    qPochhammer_inv_mul_zpow_ne_zero hq₀ hb₀ hb_ext (fun k hk ↦ by omega) (fun k hk ↦ by omega)
  have hRself :=
    pastroPartnerCoeff_self (a := a) (zpow_ne_zero _ hq₀) hb₀ hq₀ hqq_n (hab_eq' ▸ hb'_n) hbq_n
  have hPself := pastroCoeff_self hqn_n hb'_n (hz_eq'.symm ▸ hz_n) hqq_n
  rw [pastroPartnerCoeff_def, hab_eq', hqa'] at hRself
  rw [pastroCoeff_def, hz_eq'] at hPself
  set S : K := (TauCeti.qPochhammer (q ^ (-(n : ℤ))) q n * TauCeti.qPochhammer b' q n) /
    (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q n * TauCeti.qPochhammer q q n)
  have hS : S ≠ 0 := div_ne_zero (mul_ne_zero hqn_n hb'_n) (mul_ne_zero hz_n hqq_n)
  have hmul : pastroPartnerPrefactor a b q n * (q ^ (N + 1)) ^ n = pastroPrefactor a b' q n := by
    apply mul_right_cancel₀ hS
    calc
      pastroPartnerPrefactor a b q n * (q ^ (N + 1)) ^ n * S
        = pastroPartnerPrefactor a b q n * S * (q ^ (N + 1)) ^ n := by ring
      _ = 1 := hRself
      _ = pastroPrefactor a b' q n * S := hPself.symm
  rw [← hmul, mul_comm (pastroPartnerPrefactor a b q n),
    inv_mul_cancel_left₀ (pow_ne_zero n (pow_ne_zero (N + 1) hq₀))]

/-- Explicit identification of `pastroPartnerLaurent` on `qGrid q` as a nonzero $s$-independent
scalar multiple of $\mathcal{T} P_n(x_s)$:
$R_n(x_s) = (q^{N + 1})^{-n} P_n(q^{N - s}; q^{1 - N}, b^{-1} q^{2 - N}; q)$. -/
theorem evalLaurent_pastroPartnerLaurent_eq_mul_transformT {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) (hn : n < N)
    (s : Fin N) :
    evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q n) =
      ((q ^ (N + 1)) ^ n)⁻¹ *
        paramTransformT q
          (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b s := by
  set a : K := q ^ (1 - (N : ℤ))
  set b' : K := b⁻¹ * q ^ (2 - (N : ℤ))
  obtain ⟨hab_eq, hz_eq, hqa⟩ := trunc_partner_param_eqs (N := N) (n := n) (b := b) hq₀
  rw [evalLaurent_pastroPartnerLaurent, paramTransformT_apply, pastroPoly_def,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [pastroPartnerCoeff_def, pastroCoeff_def, hab_eq, hz_eq, hqa,
    pastroPartnerPrefactor_trunc_eq hq₀ hqq hb₀ hb_ext hn]
  have harg : (q ^ (N + 1)) ^ k * ((qGrid q s) ^ k)⁻¹ = (qGrid q (gridRev s)) ^ k := by
    rw [← inv_pow, ← mul_pow, ← qGrid_gridRev_eq_mul_inv hq₀ s]
  calc
    ((q ^ (N + 1)) ^ n)⁻¹ * pastroPrefactor a b' q n *
        ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer b' q k) /
          (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k * TauCeti.qPochhammer q q k)) *
        (q ^ (N + 1)) ^ k * ((qGrid q s) ^ k)⁻¹
      = ((q ^ (N + 1)) ^ n)⁻¹ *
          (pastroPrefactor a b' q n *
            ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * TauCeti.qPochhammer b' q k) /
              (TauCeti.qPochhammer (b⁻¹ * q ^ (2 - (n : ℤ))) q k * TauCeti.qPochhammer q q k)) *
            ((q ^ (N + 1)) ^ k * ((qGrid q s) ^ k)⁻¹)) := by ring
    _ = _ := by rw [harg]

/-- Complete recovery of the explicit Laurent partner `pastroPartnerLaurent` on the $q$-grid as
$R_n(x_s) = X^* P_n^*(x_s)$ for the normalized adjoint GEVP solution
$P_n^* = ((q^{N + 1})^n (q - b q^{N - n}))^{-1} \tau(P_n)$. -/
theorem gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent {N n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0) (hn : n < N)
    (s : Fin N) :
    gridOpXAdj N b q
        ((((q ^ (N + 1)) ^ n * (q - b * q ^ (N - n)))⁻¹) •
          tauGrid N q
            (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q n).eval (qGrid q t)) b) s =
      evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q n) := by
  have hbN : TauCeti.qPochhammer b q N ≠ 0 := qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext
  have hqsub : q - b * q ^ (N - n) ≠ 0 := by
    have hfac : q - b * q ^ (N - n) = q * (1 - b * q ^ (N - n - 1)) := by
      have hexp : N - n = (N - n - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
      ring
    rw [hfac]
    exact mul_ne_zero hq₀
      (sub_ne_zero.mpr (Ne.symm (TauCeti.qPochhammer_ne_zero_iff.mp hbN (N - n - 1) (by omega))))
  rw [map_smul, Pi.smul_apply, smul_eq_mul,
    gridOpXAdj_tauGrid_pastroPoly_eq_transformT hq₀ hqq hb₀ hb_ext hn s,
    evalLaurent_pastroPartnerLaurent_eq_mul_transformT hq₀ hqq hb₀ hb_ext hn s,
    mul_inv, mul_assoc (((q ^ (N + 1)) ^ n)⁻¹), ← mul_assoc ((q - b * q ^ (N - n))⁻¹),
    inv_mul_cancel₀ hqsub, one_mul]

/-- Operator-adjoint proof of discrete biorthogonality on the $q$-grid: for distinct degrees
$m, n < N$, $(P_n(x_s), R_m(x_s)) = 0$. -/
theorem gridInner_pastroPoly_pastroPartnerLaurent_eq_zero {N m n : ℕ} {b q : K}
    (hq₀ : q ≠ 0) (hqq : TauCeti.qPochhammer q q N ≠ 0)
    (hb₀ : b ≠ 0) (hb_ext : TauCeti.qPochhammer (b * q⁻¹) q (N + 1) ≠ 0)
    (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    gridInner N b q
        (fun s ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b q n).eval (qGrid q s))
        (fun s ↦ evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q m)) = 0 := by
  have hbN : TauCeti.qPochhammer b q N ≠ 0 := qPochhammer_ne_zero_of_mul_inv_succ hq₀ hb_ext
  set ν : K := ((q ^ (N + 1)) ^ m * (q - b * q ^ (N - m)))⁻¹
  set PStar : Fin N → K := ν • tauGrid N q
    (fun b' t ↦ (pastroPoly (q ^ (1 - (N : ℤ))) b' q m).eval (qGrid q t)) b
  have hR : (fun s ↦ evalLaurent (qGrid q s) (pastroPartnerLaurent (q ^ (1 - (N : ℤ))) b q m)) =
      gridOpXAdj N b q PStar :=
    funext fun s ↦ (gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent hq₀ hqq hb₀ hb_ext hm s).symm
  have hPStar_gevp :
      gridOpYAdj N b q PStar = pastroEigenvalue b q m • gridOpXAdj N b q PStar := by
    dsimp only [PStar]
    rw [map_smul, map_smul, adjoint_gevp_tauGrid_pastroPoly hq₀ hqq hb₀ hbN hm.le, smul_comm]
  rw [hR]
  exact gridInner_eq_zero_of_gevp_of_adjoint_gevp (isGridAdjoint_gridOpX hq₀ hqq)
    (isGridAdjoint_gridOpY hq₀ hqq hb₀)
    (grid_pastroPoly_gevp hb₀ hq₀ (qPochhammer_ne_zero_of_le hbN hn.le)
      (qPochhammer_trunc_z_ne_zero hq₀ hbN hn.le) (qPochhammer_ne_zero_of_le hqq hn.le))
    hPStar_gevp (pastroEigenvalue_ne_of_ne hb₀ hq₀ hqq hn hm hmn.symm)

end

end Papers.arxiv_2210_15260
