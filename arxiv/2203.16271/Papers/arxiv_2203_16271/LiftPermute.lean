module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang, "Alternating
   direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271 (v1), https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16271.Core

/-!
# Lift-and-Permute Scheme of ADMM: Lifted Dual, Permutations, and Subproblems (`arXiv:2203.16271v1`)

Formalization of the Section 3 setup of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction
method of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`),
under standard Lean axioms:

- **Lifted dual formulation (Eq. (26)) & augmented Lagrangian**: feasible set
  `dualLiftFeasible`, lifted dual objective identity `dualLift_obj_eq_neg_dualObj`, augmented
  Lagrangian `dualLiftLag` ($\mathcal{L}_{\beta_1,\beta_2}$), and proximal-regularized objective
  `dualLiftProxLag` ($\mathcal{L}_{\beta_1,\beta_2}^k$).
- **Five-block lift-and-permute framework (Scheme 1) & Table 1 classification**:
  block tags `DualLiftBlock`, five-block state `DualLiftState`, single-block
  and cycle transition predicates (`IsScheme1BlockStep`, `IsScheme1ListStep`,
  `IsScheme1CycleStep`), cyclic-shift equivalence `scheme1_cyclic_rotate` ($5! = 120 \to 4! = 24$),
  block-independence commutation `isScheme1BlockStep_swap_ux_ly` (Eqs. (27)–(29)),
  order-equivalence semantic trajectory theorem `scheme1OrderEquiv_exists_traj_iff`,
  and classification `scheme1_table1_classification` of the 20 Table 1 orders into the 4 canonical
  Column II update orders (`scheme1CanonicalOrders`).
- **Subproblem first-order optimality characterizations**: `isMinOn_dualLiftLag_u_iff`,
  `isMinOn_dualLiftLag_v_iff`, `isMinOn_dualLiftLag_lam_iff`, `isMaxOn_dualLiftProxLag_xBar_iff`,
  and `isMaxOn_dualLiftProxLag_yBar_iff`.
-/

public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_16271

/-! ### Private EReal minimization and quadratic optimality helpers -/

section PrivateHelpers

private lemma isMinOn_univ_add_coe_iff {E : Type*} (g : E → EReal) (c : ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ g x + (c : EReal)) Set.univ x₀ ↔ IsMinOn g Set.univ x₀ := by
  simp only [isMinOn_univ_iff]
  refine forall_congr' fun x ↦ ?_; cases g x <;> cases g x₀ <;> simp [← EReal.coe_add]

private lemma isMinOn_univ_sub_coe_iff {E : Type*} (g : E → EReal) (c : ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ g x - (c : EReal)) Set.univ x₀ ↔ IsMinOn g Set.univ x₀ := by
  simpa only [sub_eq_add_neg, ← EReal.coe_neg] using isMinOn_univ_add_coe_iff g (-c) x₀

private lemma isMinOn_const_add_coe_iff {E : Type*} (C : EReal) (hbot : C ≠ ⊥) (htop : C ≠ ⊤)
    (g : E → ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ C + ((g x : ℝ) : EReal)) Set.univ x₀ ↔
      IsMinOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ := by
  rw [← EReal.coe_toReal htop hbot]
  simpa only [add_comm] using isMinOn_univ_add_coe_iff (fun x ↦ ((g x : ℝ) : EReal)) C.toReal x₀

private lemma isMaxOn_univ_neg_iff {E : Type*} (g : E → EReal) (x₀ : E) :
    IsMaxOn (fun x ↦ -g x) Set.univ x₀ ↔ IsMinOn g Set.univ x₀ := by
  simp only [isMaxOn_univ_iff, isMinOn_univ_iff, EReal.neg_le_neg_iff]

private lemma isMaxOn_univ_iff_isMinOn_neg {E : Type*} (g : E → EReal) (x₀ : E) :
    IsMaxOn g Set.univ x₀ ↔ IsMinOn (fun x ↦ -g x) Set.univ x₀ := by
  simp only [isMaxOn_univ_iff, isMinOn_univ_iff, EReal.neg_le_neg_iff]

private lemma ereal_sub_coe_add_eq_neg (L : EReal) (a b : ℝ) :
    L - ((a + b : ℝ) : EReal) = -((-L + (a : EReal)) + (b : EReal)) := by
  cases L <;> simp [← EReal.coe_add, ← EReal.coe_neg, sub_eq_add_neg]; ring

private lemma isMaxOn_univ_coe_iff {E : Type*} (g : E → ℝ) (x₀ : E) :
    IsMaxOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ ↔ ∀ x, g x ≤ g x₀ := by
  simp only [isMaxOn_univ_iff, EReal.coe_le_coe_iff]

private lemma isMinOn_univ_coe_iff {E : Type*} (g : E → ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ ↔ ∀ x, g x₀ ≤ g x := by
  simp only [isMinOn_univ_iff, EReal.coe_le_coe_iff]

private lemma isMinOn_univ_coe_iff_real {E : Type*} (g : E → ℝ) (x₀ : E) :
    IsMinOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ ↔ IsMinOn g Set.univ x₀ := by
  simp only [isMinOn_univ_iff, EReal.coe_le_coe_iff]

private lemma forall_inner_add_quad_nonneg_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E) (Q : E → ℝ) (hQ_nonneg : ∀ d, 0 ≤ Q d)
    (hQ_smul : ∀ (t : ℝ) (d : E), Q (t • d) = t ^ 2 * Q d) :
    (∀ d : E, 0 ≤ ⟪d, g⟫_ℝ + Q d) ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun hg d ↦ by rw [hg, inner_zero_right, zero_add]; exact hQ_nonneg d⟩
  by_contra hg
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hQg : 0 ≤ Q g := hQ_nonneg g
  set t : ℝ := ‖g‖ ^ 2 / (2 * (Q g + 1))
  have ht_pos : 0 < t := div_pos hg_pos (by linarith)
  have hspec := h (-t • g)
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hQ_smul] at hspec
  have ht_eq : 2 * (Q g + 1) * t = ‖g‖ ^ 2 := by
    dsimp only [t]; field_simp [(by linarith : 2 * (Q g + 1) ≠ 0)]
  have hmul : 2 * (Q g + 1) * (-t * ‖g‖ ^ 2 + (-t) ^ 2 * Q g) < 0 := by
    nlinarith [sq_pos_of_pos ht_pos]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (Q g + 1) by linarith) hspec]

end PrivateHelpers

/-! ### Lifted Dual Problem Eq. (26), Augmented Lagrangian, and Scheme 1 -/

section LiftedDualAndScheme1

variable {n m : ℕ}

/-- Feasible set $\{(u, v, \lambda) \mid -A^\top v = u,\; v = \lambda\}$ of the lifted dual
problem Eq. (26). -/
def dualLiftFeasible (A : Matrix (Fin m) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | -Aᵀ.toEuclideanLin p.2.1 = p.1 ∧ p.2.1 = p.2.2}

/-- Definitional unfolding of `dualLiftFeasible`. -/
theorem dualLiftFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) :
    dualLiftFeasible A = {p | -Aᵀ.toEuclideanLin p.2.1 = p.1 ∧ p.2.1 = p.2.2} := by
  rfl

/-- Membership characterization for `dualLiftFeasible`. -/
theorem mem_dualLiftFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n)} {v lam : EuclideanSpace ℝ (Fin m)} :
    (u, v, lam) ∈ dualLiftFeasible A ↔ -Aᵀ.toEuclideanLin v = u ∧ v = lam := by
  exact Iff.rfl

/-- On `dualLiftFeasible A`, the lifted dual objective $f^*(u) + \langle \lambda, b \rangle$ in
Eq. (26) equals the negated dual objective `-dualObj f A b lam` of Eq. (25). -/
theorem dualLift_obj_eq_neg_dualObj {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m))
    {u : EuclideanSpace ℝ (Fin n)} {v lam : EuclideanSpace ℝ (Fin m)}
    (hfeas : (u, v, lam) ∈ dualLiftFeasible A) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪lam, b⟫_ℝ : ℝ) : EReal) = -dualObj f A b lam := by
  rw [mem_dualLiftFeasible_iff] at hfeas; rw [dualObj_def, neg_neg, ← hfeas.1, hfeas.2]

/-- Augmented Lagrangian $\mathcal{L}_{\beta_1,\beta_2}(u, v, \lambda, \bar{x}, \bar{y})$ of the
lifted dual problem Eq. (26). -/
def dualLiftLag (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
    ((⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v - lam⟫_ℝ +
      (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `dualLiftLag`. -/
theorem dualLiftLag_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    dualLiftLag f A b β₁ β₂ u v lam xBar yBar =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v - lam⟫_ℝ +
          (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Proximal-regularized lifted dual augmented Lagrangian $\mathcal{L}_{\beta_1,\beta_2}^k$ in the
five-block lift-and-permute scheme. -/
def dualLiftProxLag (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (xBarPrev : EuclideanSpace ℝ (Fin n))
    (yBarPrev : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) : EReal :=
  dualLiftLag f A b β₁ β₂ u v lam xBar yBar -
    (((1 / (2 * β₁)) * ‖xBar - xBarPrev‖ ^ 2 +
      (1 / (2 * β₂)) * ‖yBar - yBarPrev‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `dualLiftProxLag`. -/
theorem dualLiftProxLag_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (xBarPrev : EuclideanSpace ℝ (Fin n)) (yBarPrev : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    dualLiftProxLag f A b β₁ β₂ xBarPrev yBarPrev u v lam xBar yBar =
      dualLiftLag f A b β₁ β₂ u v lam xBar yBar -
        (((1 / (2 * β₁)) * ‖xBar - xBarPrev‖ ^ 2 +
          (1 / (2 * β₂)) * ‖yBar - yBarPrev‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Coordinate block index $\{u, v, \lambda, \bar{x}, \bar{y}\}$ in the five-block
lift-and-permute scheme. -/
inductive DualLiftBlock : Type
  | u | v | lam | xBar | yBar
  deriving DecidableEq, Repr

/-- Five-block state $(u, v, \lambda, \bar{x}, \bar{y})$ of the lifted dual augmented Lagrangian
iteration. -/
@[ext]
structure DualLiftState (n m : ℕ) where
  /-- Dual conjugate variable $u \in \mathbb{R}^n$. -/
  u : EuclideanSpace ℝ (Fin n)
  /-- Auxiliary lifted dual multiplier $v \in \mathbb{R}^m$. -/
  v : EuclideanSpace ℝ (Fin m)
  /-- Dual multiplier $\lambda \in \mathbb{R}^m$. -/
  lam : EuclideanSpace ℝ (Fin m)
  /-- Primal-dual multiplier $\bar{x} \in \mathbb{R}^n$ for $u + A^\top v = 0$. -/
  xBar : EuclideanSpace ℝ (Fin n)
  /-- Multiplier $\bar{y} \in \mathbb{R}^m$ for $v - \lambda = 0$. -/
  yBar : EuclideanSpace ℝ (Fin m)

/-- Single-block update relation $s \mapsto s'$ for block `blk` with proximal anchor `anchor`
in the five-block lift-and-permute scheme: minimizes $\mathcal{L}_{\beta_1,\beta_2}^k$ in
$u, v, \lambda$ and maximizes $\mathcal{L}_{\beta_1,\beta_2}^k$ in $\bar{x}, \bar{y}$. -/
def IsScheme1BlockStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (anchor s s' : DualLiftState n m) :
    DualLiftBlock → Prop
  | .u => ∃ u', IsMinOn (fun u ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u s.v s.lam s.xBar s.yBar)
      Set.univ u' ∧ s' = { s with u := u' }
  | .v => ∃ v', IsMinOn (fun v ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u v s.lam s.xBar s.yBar)
      Set.univ v' ∧ s' = { s with v := v' }
  | .lam => ∃ lam', IsMinOn (fun lam ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v lam s.xBar s.yBar)
      Set.univ lam' ∧ s' = { s with lam := lam' }
  | .xBar => ∃ xBar', IsMaxOn (fun xBar ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v s.lam xBar s.yBar)
      Set.univ xBar' ∧ s' = { s with xBar := xBar' }
  | .yBar => ∃ yBar', IsMaxOn (fun yBar ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v s.lam s.xBar yBar)
      Set.univ yBar' ∧ s' = { s with yBar := yBar' }

/-- Sequential execution of a list of block updates under fixed proximal anchor `anchor`. -/
def IsScheme1ListStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (anchor s s' : DualLiftState n m) :
    List DualLiftBlock → Prop
  | [] => s' = s
  | blk :: rest => ∃ sMid : DualLiftState n m,
      IsScheme1BlockStep f A b β₁ β₂ anchor s sMid blk ∧
      IsScheme1ListStep f A b β₁ β₂ anchor sMid s' rest

/-- Definitional characterization of `IsScheme1BlockStep`. -/
theorem isScheme1BlockStep_iff_match (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor s s' : DualLiftState n m) (blk : DualLiftBlock) :
    IsScheme1BlockStep f A b β₁ β₂ anchor s s' blk ↔
      match blk with
      | .u => ∃ u', IsMinOn (fun u ↦
          dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u s.v s.lam s.xBar s.yBar)
          Set.univ u' ∧ s' = { s with u := u' }
      | .v => ∃ v', IsMinOn (fun v ↦
          dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u v s.lam s.xBar s.yBar)
          Set.univ v' ∧ s' = { s with v := v' }
      | .lam => ∃ lam', IsMinOn (fun lam ↦
          dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v lam s.xBar s.yBar)
          Set.univ lam' ∧ s' = { s with lam := lam' }
      | .xBar => ∃ xBar', IsMaxOn (fun xBar ↦
          dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v s.lam xBar s.yBar)
          Set.univ xBar' ∧ s' = { s with xBar := xBar' }
      | .yBar => ∃ yBar', IsMaxOn (fun yBar ↦
          dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar s.u s.v s.lam s.xBar yBar)
          Set.univ yBar' ∧ s' = { s with yBar := yBar' } := by
  cases blk <;> exact Iff.rfl

/-- Definitional base case of `IsScheme1ListStep`. -/
theorem isScheme1ListStep_iff_nil (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor s s' : DualLiftState n m) :
    IsScheme1ListStep f A b β₁ β₂ anchor s s' [] ↔ s' = s := by
  exact Iff.rfl

/-- Definitional recursive case of `IsScheme1ListStep`. -/
theorem isScheme1ListStep_iff_cons (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor s s' : DualLiftState n m) (blk : DualLiftBlock) (rest : List DualLiftBlock) :
    IsScheme1ListStep f A b β₁ β₂ anchor s s' (blk :: rest) ↔
      ∃ sMid : DualLiftState n m,
        IsScheme1BlockStep f A b β₁ β₂ anchor s sMid blk ∧
        IsScheme1ListStep f A b β₁ β₂ anchor sMid s' rest := by
  exact Iff.rfl

/-- One full cycle $s^k \mapsto s^{k+1}$ of the five-block lift-and-permute scheme along an
update order `l : List DualLiftBlock`, using $s^k$ as the proximal anchor. -/
def IsScheme1CycleStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (l : List DualLiftBlock)
    (s s' : DualLiftState n m) : Prop :=
  IsScheme1ListStep f A b β₁ β₂ s s s' l

/-- Definitional unfolding of `IsScheme1CycleStep`. -/
theorem isScheme1CycleStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (l : List DualLiftBlock) (s s' : DualLiftState n m) :
    IsScheme1CycleStep f A b β₁ β₂ l s s' = IsScheme1ListStep f A b β₁ β₂ s s s' l := by
  rfl

/-- Appending two block lists composes `IsScheme1ListStep`. -/
theorem isScheme1ListStep_append {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor s s' : DualLiftState n m} {l₁ l₂ : List DualLiftBlock} :
    IsScheme1ListStep f A b β₁ β₂ anchor s s' (l₁ ++ l₂) ↔
      ∃ sMid, IsScheme1ListStep f A b β₁ β₂ anchor s sMid l₁ ∧
        IsScheme1ListStep f A b β₁ β₂ anchor sMid s' l₂ := by
  induction l₁ generalizing s with
  | nil =>
    simp only [List.nil_append, IsScheme1ListStep]
    exact ⟨fun h ↦ ⟨s, rfl, h⟩, fun ⟨_, hs, h⟩ ↦ hs ▸ h⟩
  | cons blk rest ih =>
    simp only [List.cons_append, IsScheme1ListStep]
    exact ⟨fun ⟨s₁, hblk, hrest⟩ ↦ let ⟨sMid, h₁, h₂⟩ := ih.mp hrest; ⟨sMid, ⟨s₁, hblk, h₁⟩, h₂⟩,
      fun ⟨sMid, ⟨s₁, hblk, h₁⟩, h₂⟩ ↦ ⟨s₁, hblk, ih.mpr ⟨sMid, h₁, h₂⟩⟩⟩

private lemma isScheme1BlockStep_preserves_other {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor s s' : DualLiftState n m} {blk : DualLiftBlock}
    (hstep : IsScheme1BlockStep f A b β₁ β₂ anchor s s' blk) :
    (blk ≠ .u → s'.u = s.u) ∧ (blk ≠ .v → s'.v = s.v) ∧
      (blk ≠ .lam → s'.lam = s.lam) ∧ (blk ≠ .xBar → s'.xBar = s.xBar) ∧
      (blk ≠ .yBar → s'.yBar = s.yBar) := by
  cases blk <;> rcases hstep with ⟨_, _, rfl⟩ <;> simp

private lemma isScheme1ListStep_preserves_not_mem {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor s s' : DualLiftState n m} {l : List DualLiftBlock}
    (hstep : IsScheme1ListStep f A b β₁ β₂ anchor s s' l) :
    (.u ∉ l → s'.u = s.u) ∧ (.v ∉ l → s'.v = s.v) ∧
      (.lam ∉ l → s'.lam = s.lam) ∧ (.xBar ∉ l → s'.xBar = s.xBar) ∧
      (.yBar ∉ l → s'.yBar = s.yBar) := by
  induction l generalizing s with
  | nil => simp [IsScheme1ListStep] at hstep; simp [hstep]
  | cons blk rest ih =>
    rcases hstep with ⟨sMid, hblk, hrest⟩
    have hp₁ := isScheme1BlockStep_preserves_other hblk; have hp₂ := ih hrest
    simp only [List.mem_cons, not_or]
    exact ⟨fun h ↦ (hp₂.1 h.2).trans (hp₁.1 (Ne.symm h.1)),
      fun h ↦ (hp₂.2.1 h.2).trans (hp₁.2.1 (Ne.symm h.1)),
      fun h ↦ (hp₂.2.2.1 h.2).trans (hp₁.2.2.1 (Ne.symm h.1)),
      fun h ↦ (hp₂.2.2.2.1 h.2).trans (hp₁.2.2.2.1 (Ne.symm h.1)),
      fun h ↦ (hp₂.2.2.2.2 h.2).trans (hp₁.2.2.2.2 (Ne.symm h.1))⟩

private lemma isScheme1BlockStep_anchor_congr {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {a₁ a₂ s s' : DualLiftState n m} {blk : DualLiftBlock}
    (hx : blk = .xBar → a₁.xBar = a₂.xBar) (hy : blk = .yBar → a₁.yBar = a₂.yBar) :
    IsScheme1BlockStep f A b β₁ β₂ a₁ s s' blk ↔ IsScheme1BlockStep f A b β₁ β₂ a₂ s s' blk := by
  cases blk
  all_goals simp only [IsScheme1BlockStep, dualLiftProxLag_def]
  · refine exists_congr fun u' ↦ and_congr_left fun _ ↦ ?_; simp only [isMinOn_univ_sub_coe_iff]
  · refine exists_congr fun v' ↦ and_congr_left fun _ ↦ ?_; simp only [isMinOn_univ_sub_coe_iff]
  · refine exists_congr fun lam' ↦ and_congr_left fun _ ↦ ?_; simp only [isMinOn_univ_sub_coe_iff]
  · simp only [hx rfl]; refine exists_congr fun xBar' ↦ and_congr_left fun _ ↦ ?_
    simp_rw [ereal_sub_coe_add_eq_neg]
    rw [isMaxOn_univ_neg_iff, isMaxOn_univ_neg_iff,
      isMinOn_univ_add_coe_iff, isMinOn_univ_add_coe_iff]
  · simp only [hy rfl]; refine exists_congr fun yBar' ↦ and_congr_left fun _ ↦ ?_
    simp_rw [add_comm ((1 / (2 * β₁)) * ‖s.xBar - _‖ ^ 2), ereal_sub_coe_add_eq_neg]
    rw [isMaxOn_univ_neg_iff, isMaxOn_univ_neg_iff,
      isMinOn_univ_add_coe_iff, isMinOn_univ_add_coe_iff]

private lemma isScheme1ListStep_anchor_congr {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {a₁ a₂ s s' : DualLiftState n m} {l : List DualLiftBlock}
    (hx : .xBar ∈ l → a₁.xBar = a₂.xBar) (hy : .yBar ∈ l → a₁.yBar = a₂.yBar) :
    IsScheme1ListStep f A b β₁ β₂ a₁ s s' l ↔ IsScheme1ListStep f A b β₁ β₂ a₂ s s' l := by
  induction l generalizing s with
  | nil => rfl
  | cons blk rest ih =>
    simp only [IsScheme1ListStep]
    exact exists_congr fun sMid ↦ and_congr
      (isScheme1BlockStep_anchor_congr (fun h ↦ hx (List.mem_cons.mpr (.inl h.symm)))
        (fun h ↦ hy (List.mem_cons.mpr (.inl h.symm))))
      (ih (fun h ↦ hx (List.mem_cons.mpr (.inr h))) (fun h ↦ hy (List.mem_cons.mpr (.inr h))))

/-- **Cyclic shift equivalence** for the five-block lift-and-permute scheme: rotating an update
order `blk :: rest` (where `blk ∉ rest`, in particular any permutation of `{u, v, λ, x̄, ȳ}`) to
`rest ++ [blk]` shifts the iterate sequence by one partial block step, reducing $5! = 120$ orders
to $4! = 24$ orders starting with $u$. -/
theorem scheme1_cyclic_rotate {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {blk : DualLiftBlock} {rest : List DualLiftBlock} (hnotmem : blk ∉ rest)
    {s₀ sMid s₁ s₁Mid : DualLiftState n m}
    (hfirst : IsScheme1BlockStep f A b β₁ β₂ s₀ s₀ sMid blk)
    (hrest : IsScheme1ListStep f A b β₁ β₂ s₀ sMid s₁ rest)
    (hnext : IsScheme1BlockStep f A b β₁ β₂ s₁ s₁ s₁Mid blk) :
    IsScheme1CycleStep f A b β₁ β₂ (blk :: rest) s₀ s₁ ∧
      IsScheme1CycleStep f A b β₁ β₂ (rest ++ [blk]) sMid s₁Mid := by
  refine ⟨⟨sMid, hfirst, hrest⟩, ?_⟩
  rw [isScheme1CycleStep_def, isScheme1ListStep_append]
  have hp₀ := isScheme1BlockStep_preserves_other hfirst
  have hp₁ := isScheme1ListStep_preserves_not_mem hrest
  refine ⟨s₁, ?_, ⟨s₁Mid, ?_, rfl⟩⟩
  · exact (isScheme1ListStep_anchor_congr
      (fun hx ↦ (hp₀.2.2.2.1 (fun h ↦ hnotmem (h ▸ hx))).symm)
      (fun hy ↦ (hp₀.2.2.2.2 (fun h ↦ hnotmem (h ▸ hy))).symm)).mp hrest
  · exact (isScheme1BlockStep_anchor_congr
      (fun hx ↦ hp₁.2.2.2.1 (hx ▸ hnotmem)) (fun hy ↦ hp₁.2.2.2.2 (hy ▸ hnotmem))).mp hnext

private lemma dualLiftProxLag_sep (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor : DualLiftState n m) (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam xBar yBar =
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 -
          (1 / (2 * β₁)) * ‖xBar - anchor.xBar‖ ^ 2 : ℝ) : EReal)) +
      ((⟪lam, b⟫_ℝ + ⟪yBar, v - lam⟫_ℝ + (β₂ / 2) * ‖v - lam‖ ^ 2 -
        (1 / (2 * β₂)) * ‖yBar - anchor.yBar‖ ^ 2 : ℝ) : EReal) := by
  rw [dualLiftProxLag_def, dualLiftLag_def]
  cases TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u <;>
    simp [← EReal.coe_add, ← EReal.coe_neg, sub_eq_add_neg]; ring

private lemma fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor : DualLiftState n m} {v lam : EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar : EuclideanSpace ℝ (Fin m)}
    {u' : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦
      dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam xBar yBar) Set.univ u') :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u' ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := (fenchelConjugate_isClosedProperConvex hf).1.exists_ne_top
  rw [isMinOn_univ_iff] at hmin; have hle := hmin u₀; intro htop
  rw [dualLiftProxLag_def, dualLiftLag_def, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
    EReal.top_sub (EReal.coe_ne_top _), top_le_iff] at hle
  rw [dualLiftProxLag_def, dualLiftLag_def, sub_eq_add_neg, ← EReal.coe_neg, add_assoc,
    ← EReal.coe_add] at hle
  exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _) hle

private lemma isMinOn_dualLiftProxLag_u_indep (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor : DualLiftState n m) (v lam₁ lam₂ : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar₁ yBar₂ : EuclideanSpace ℝ (Fin m))
    (u' : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam₁ xBar yBar₁)
        Set.univ u' ↔
      IsMinOn (fun u ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam₂ xBar yBar₂)
        Set.univ u' := by
  simp_rw [dualLiftProxLag_sep, isMinOn_univ_add_coe_iff]

private lemma neg_dualLiftProxLag_sep (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor : DualLiftState n m) (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    -dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam xBar yBar =
      -(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 -
          (1 / (2 * β₁)) * ‖xBar - anchor.xBar‖ ^ 2 : ℝ) : EReal)) +
      ((-(⟪lam, b⟫_ℝ + ⟪yBar, v - lam⟫_ℝ + (β₂ / 2) * ‖v - lam‖ ^ 2 -
        (1 / (2 * β₂)) * ‖yBar - anchor.yBar‖ ^ 2) : ℝ) : EReal) := by
  rw [dualLiftProxLag_sep,
    EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
    sub_eq_add_neg, EReal.coe_neg]

private lemma isMaxOn_dualLiftProxLag_xBar_indep (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor : DualLiftState n m) (u : EuclideanSpace ℝ (Fin n))
    (v lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) (yBar₁ yBar₂ : EuclideanSpace ℝ (Fin m))
    (xBar' : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (fun xBar ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam₁ xBar yBar₁)
        Set.univ xBar' ↔
      IsMaxOn (fun xBar ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u v lam₂ xBar yBar₂)
        Set.univ xBar' := by
  rw [isMaxOn_univ_iff_isMinOn_neg, isMaxOn_univ_iff_isMinOn_neg]
  simp_rw [neg_dualLiftProxLag_sep, isMinOn_univ_add_coe_iff]

private lemma fenchelConjugate_add_coe_ne_bot_top {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (u : EuclideanSpace ℝ (Fin n))
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤) (r : ℝ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u + (r : EReal) ≠ ⊥ ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u + (r : EReal) ≠ ⊤ := by
  have hfconj := fenchelConjugate_isClosedProperConvex hf
  cases hu_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u with
  | bot => exact absurd hu_eq (hfconj.1.ne_bot u)
  | top => exact absurd hu_eq hu
  | coe r₀ => simp [← EReal.coe_add]

private lemma isMinOn_dualLiftProxLag_lam_indep {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β₁ β₂ : ℝ) (anchor : DualLiftState n m) {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u₁ ≠ ⊤)
    (hu₂ : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u₂ ≠ ⊤)
    (v : EuclideanSpace ℝ (Fin m)) (xBar₁ xBar₂ : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) (lam' : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun lam ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u₁ v lam xBar₁ yBar)
        Set.univ lam' ↔
      IsMinOn (fun lam ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u₂ v lam xBar₂ yBar)
        Set.univ lam' := by
  have h₁ := fenchelConjugate_add_coe_ne_bot_top hf u₁ hu₁
    (⟪xBar₁, u₁ + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u₁ + Aᵀ.toEuclideanLin v‖ ^ 2 -
      (1 / (2 * β₁)) * ‖xBar₁ - anchor.xBar‖ ^ 2)
  have h₂ := fenchelConjugate_add_coe_ne_bot_top hf u₂ hu₂
    (⟪xBar₂, u₂ + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u₂ + Aᵀ.toEuclideanLin v‖ ^ 2 -
      (1 / (2 * β₁)) * ‖xBar₂ - anchor.xBar‖ ^ 2)
  simp_rw [dualLiftProxLag_sep]
  rw [isMinOn_const_add_coe_iff _ h₁.1 h₁.2, isMinOn_const_add_coe_iff _ h₂.1 h₂.2]

private lemma isMaxOn_dualLiftProxLag_yBar_indep {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β₁ β₂ : ℝ) (anchor : DualLiftState n m) {u₁ u₂ : EuclideanSpace ℝ (Fin n)}
    (hu₁ : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u₁ ≠ ⊤)
    (hu₂ : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u₂ ≠ ⊤)
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar₁ xBar₂ : EuclideanSpace ℝ (Fin n))
    (yBar' : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (fun yBar ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u₁ v lam xBar₁ yBar)
        Set.univ yBar' ↔
      IsMaxOn (fun yBar ↦ dualLiftProxLag f A b β₁ β₂ anchor.xBar anchor.yBar u₂ v lam xBar₂ yBar)
        Set.univ yBar' := by
  have h₁ := fenchelConjugate_add_coe_ne_bot_top hf u₁ hu₁
    (⟪xBar₁, u₁ + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u₁ + Aᵀ.toEuclideanLin v‖ ^ 2 -
      (1 / (2 * β₁)) * ‖xBar₁ - anchor.xBar‖ ^ 2)
  have h₂ := fenchelConjugate_add_coe_ne_bot_top hf u₂ hu₂
    (⟪xBar₂, u₂ + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u₂ + Aᵀ.toEuclideanLin v‖ ^ 2 -
      (1 / (2 * β₁)) * ‖xBar₂ - anchor.xBar‖ ^ 2)
  rw [isMaxOn_univ_iff_isMinOn_neg, isMaxOn_univ_iff_isMinOn_neg]; simp_rw [neg_dualLiftProxLag_sep]
  rw [isMinOn_const_add_coe_iff _ (by simpa using h₁.2) (by simpa using h₁.1),
    isMinOn_const_add_coe_iff _ (by simpa using h₂.2) (by simpa using h₂.1)]

/-- Adjacent block-independence equivalence (Eqs. (27)–(29)): updating $\lambda$ or
$\bar{y}$ depends only on $(v, \lambda, \bar{y})$ and not on $(u, \bar{x})$, while updating $u$ or
$\bar{x}$ depends only on $(u, v, \bar{x})$ and not on $(\lambda, \bar{y})$. -/
theorem isScheme1BlockStep_swap_ux_ly {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (anchor s s' : DualLiftState n m)
    (hs_dom : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s.u ≠ ⊤)
    {b₁ b₂ : DualLiftBlock}
    (hpair : ((b₁ = .u ∨ b₁ = .xBar) ∧ (b₂ = .lam ∨ b₂ = .yBar)) ∨
      ((b₁ = .lam ∨ b₁ = .yBar) ∧ (b₂ = .u ∨ b₂ = .xBar))) :
    IsScheme1ListStep f A b β₁ β₂ anchor s s' [b₁, b₂] ↔
      IsScheme1ListStep f A b β₁ β₂ anchor s s' [b₂, b₁] := by
  suffices hdir : ∀ {a c : DualLiftBlock} {t t' : DualLiftState n m},
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f t.u ≠ ⊤ →
      (a = .u ∨ a = .xBar) → (c = .lam ∨ c = .yBar) →
      (IsScheme1ListStep f A b β₁ β₂ anchor t t' [a, c] ↔
        IsScheme1ListStep f A b β₁ β₂ anchor t t' [c, a]) by
    rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hdir hs_dom h₁ h₂
    · exact (hdir hs_dom h₂ h₁).symm
  intro a c t t' ht_dom ha hc
  have hu_ind := isMinOn_dualLiftProxLag_u_indep f A b β₁ β₂ anchor t.v
  have hx_ind := isMaxOn_dualLiftProxLag_xBar_indep f A b β₁ β₂ anchor t.u t.v
  have hl_ind := @isMinOn_dualLiftProxLag_lam_indep n m f hf A b β₁ β₂ anchor
  have hy_ind := @isMaxOn_dualLiftProxLag_yBar_indep n m f hf A b β₁ β₂ anchor
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [IsScheme1ListStep, IsScheme1BlockStep] <;>
    refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, ht'⟩; subst ht'
    have hd := fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hx'
    exact ⟨_, ⟨y', (hl_ind hd ht_dom t.v t.xBar t.xBar t.yBar y').mp hy', rfl⟩,
      _, ⟨x', (hu_ind t.lam y' t.xBar t.yBar t.yBar x').mp hx', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, _, ⟨x', hx', rfl⟩, ht'⟩; subst ht'
    have hd := fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hx'
    exact ⟨_, ⟨x', (hu_ind t.lam y' t.xBar t.yBar t.yBar x').mpr hx', rfl⟩,
      _, ⟨y', (hl_ind hd ht_dom t.v t.xBar t.xBar t.yBar y').mpr hy', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, ht'⟩; subst ht'
    have hd := fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hx'
    exact ⟨_, ⟨y', (hy_ind hd ht_dom t.v t.lam t.xBar t.xBar y').mp hy', rfl⟩,
      _, ⟨x', (hu_ind t.lam t.lam t.xBar t.yBar y' x').mp hx', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, _, ⟨x', hx', rfl⟩, ht'⟩; subst ht'
    have hd := fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hx'
    exact ⟨_, ⟨x', (hu_ind t.lam t.lam t.xBar t.yBar y' x').mpr hx', rfl⟩,
      _, ⟨y', (hy_ind hd ht_dom t.v t.lam t.xBar t.xBar y').mpr hy', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, ht'⟩; subst ht'
    exact ⟨_, ⟨y', (hl_ind ht_dom ht_dom t.v x' t.xBar t.yBar y').mp hy', rfl⟩,
      _, ⟨x', (hx_ind t.lam y' t.yBar t.yBar x').mp hx', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, _, ⟨x', hx', rfl⟩, ht'⟩; subst ht'
    exact ⟨_, ⟨x', (hx_ind t.lam y' t.yBar t.yBar x').mpr hx', rfl⟩,
      _, ⟨y', (hl_ind ht_dom ht_dom t.v x' t.xBar t.yBar y').mpr hy', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, ht'⟩; subst ht'
    exact ⟨_, ⟨y', (hy_ind ht_dom ht_dom t.v t.lam x' t.xBar y').mp hy', rfl⟩,
      _, ⟨x', (hx_ind t.lam t.lam t.yBar y' x').mp hx', rfl⟩, by ext <;> rfl⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, _, ⟨x', hx', rfl⟩, ht'⟩; subst ht'
    exact ⟨_, ⟨x', (hx_ind t.lam t.lam t.yBar y' x').mpr hx', rfl⟩,
      _, ⟨y', (hy_ind ht_dom ht_dom t.v t.lam x' t.xBar y').mpr hy', rfl⟩, by ext <;> rfl⟩

/-- Canonical four update orders of Column II in Table 1:
`[u, xBar, v, lam, yBar]`, `[u, v, lam, xBar, yBar]`, `[u, xBar, lam, v, yBar]`, and
`[u, lam, v, xBar, yBar]`. -/
@[expose] def scheme1CanonicalOrders : List (List DualLiftBlock) :=
  [[.u, .xBar, .v, .lam, .yBar], [.u, .v, .lam, .xBar, .yBar],
   [.u, .xBar, .lam, .v, .yBar], [.u, .lam, .v, .xBar, .yBar]]

/-- All twenty five-block update orders in Table 1 (`main.tex:527-557`) of Section 3. -/
@[expose] def scheme1Table1Orders : List (List DualLiftBlock) :=
  [ [.u, .xBar, .lam, .yBar, .v], [.u, .xBar, .yBar, .v, .lam],
    [.u, .lam, .xBar, .yBar, .v], [.u, .lam, .yBar, .xBar, .v],
    [.u, .yBar, .xBar, .v, .lam], [.u, .xBar, .v, .yBar, .lam],
    [.u, .xBar, .yBar, .lam, .v], [.u, .lam, .xBar, .v, .yBar],
    [.u, .yBar, .xBar, .lam, .v], [.u, .yBar, .lam, .xBar, .v],
    [.u, .v, .lam, .yBar, .xBar], [.u, .v, .xBar, .lam, .yBar],
    [.u, .lam, .yBar, .v, .xBar], [.u, .yBar, .v, .xBar, .lam],
    [.u, .yBar, .v, .lam, .xBar], [.u, .v, .xBar, .yBar, .lam],
    [.u, .v, .yBar, .lam, .xBar], [.u, .v, .yBar, .xBar, .lam],
    [.u, .lam, .v, .yBar, .xBar], [.u, .yBar, .lam, .v, .xBar] ]

/-- Equivalence relation on update orders generated solely by semantically proved cyclic shifts
(`scheme1_cyclic_rotate`) and adjacent commutation of `{u, x̄}` with `{λ, ȳ}`
(`isScheme1BlockStep_swap_ux_ly`, Eqs. (27)–(29)). -/
inductive Scheme1OrderEquiv : List DualLiftBlock → List DualLiftBlock → Prop
  | refl (l) : Scheme1OrderEquiv l l
  | symm {l₁ l₂} : Scheme1OrderEquiv l₁ l₂ → Scheme1OrderEquiv l₂ l₁
  | trans {l₁ l₂ l₃} : Scheme1OrderEquiv l₁ l₂ → Scheme1OrderEquiv l₂ l₃ → Scheme1OrderEquiv l₁ l₃
  | rotate (blk : DualLiftBlock) (rest : List DualLiftBlock) (h : blk ∉ rest) :
      Scheme1OrderEquiv (blk :: rest) (rest ++ [blk])
  | swap_ux_ly (l₁ l₂ : List DualLiftBlock) (a c : DualLiftBlock)
      (ha : a = .u ∨ a = .xBar) (hc : c = .lam ∨ c = .yBar) :
      Scheme1OrderEquiv (l₁ ++ [a, c] ++ l₂) (l₁ ++ [c, a] ++ l₂)

private lemma isScheme1BlockStep_fenchelConjugate_ne_top
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor s s' : DualLiftState n m} {blk : DualLiftBlock}
    (hs : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s.u ≠ ⊤)
    (hstep : IsScheme1BlockStep f A b β₁ β₂ anchor s s' blk) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s'.u ≠ ⊤ := by
  cases blk with
  | u =>
    rcases hstep with ⟨u', hu', rfl⟩
    exact fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hu'
  | v | lam | xBar | yBar => rcases hstep with ⟨_, _, rfl⟩; exact hs

private lemma isScheme1ListStep_fenchelConjugate_ne_top
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {anchor s s' : DualLiftState n m} {l : List DualLiftBlock}
    (hs : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s.u ≠ ⊤)
    (hstep : IsScheme1ListStep f A b β₁ β₂ anchor s s' l) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s'.u ≠ ⊤ := by
  induction l generalizing s with
  | nil => simp only [IsScheme1ListStep] at hstep; rwa [hstep]
  | cons blk rest ih =>
    rcases hstep with ⟨sMid, hblk, hrest⟩
    exact ih (isScheme1BlockStep_fenchelConjugate_ne_top hf hs hblk) hrest

private lemma isScheme1ListStep_swap_ux_ly_ctx
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (anchor s s' : DualLiftState n m)
    (hs_dom : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f s.u ≠ ⊤)
    (l₁ l₂ : List DualLiftBlock) {a c : DualLiftBlock}
    (ha : a = .u ∨ a = .xBar) (hc : c = .lam ∨ c = .yBar) :
    IsScheme1ListStep f A b β₁ β₂ anchor s s' (l₁ ++ [a, c] ++ l₂) ↔
      IsScheme1ListStep f A b β₁ β₂ anchor s s' (l₁ ++ [c, a] ++ l₂) := by
  simp only [List.append_assoc, isScheme1ListStep_append]
  refine exists_congr fun s₁ ↦ ?_
  by_cases hl₁ : IsScheme1ListStep f A b β₁ β₂ anchor s s₁ l₁
  · have hs₁ := isScheme1ListStep_fenchelConjugate_ne_top hf hs_dom hl₁
    refine and_congr_right fun _ ↦ exists_congr fun s₂ ↦ and_congr_left fun _ ↦
      isScheme1BlockStep_swap_ux_ly hf A b β₁ β₂ anchor s₁ s₂ hs₁ (.inl ⟨ha, hc⟩)
  · simp [hl₁]

private lemma scheme1_cyclic_rotate_rev {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {blk : DualLiftBlock} {rest : List DualLiftBlock} (hnotmem : blk ∉ rest)
    {t₀ tMid t₁ t₁Mid : DualLiftState n m}
    (hfirst : IsScheme1ListStep f A b β₁ β₂ t₀ t₀ tMid rest)
    (hlast : IsScheme1BlockStep f A b β₁ β₂ t₀ tMid t₁ blk)
    (hnext : IsScheme1ListStep f A b β₁ β₂ t₁ t₁ t₁Mid rest) :
    IsScheme1CycleStep f A b β₁ β₂ (blk :: rest) tMid t₁Mid := by
  have hp₀ := isScheme1ListStep_preserves_not_mem hfirst
  have hp₁ := isScheme1BlockStep_preserves_other hlast
  refine ⟨t₁, ?_, ?_⟩
  · exact (isScheme1BlockStep_anchor_congr
      (fun hx ↦ (hp₀.2.2.2.1 (hx ▸ hnotmem)).symm)
      (fun hy ↦ (hp₀.2.2.2.2 (hy ▸ hnotmem)).symm)).mp hlast
  · exact (isScheme1ListStep_anchor_congr
      (fun hx ↦ hp₁.2.2.2.1 (fun h ↦ hnotmem (h ▸ hx)))
      (fun hy ↦ hp₁.2.2.2.2 (fun h ↦ hnotmem (h ▸ hy)))).mp hnext

/-- **Semantic trajectory equivalence for `Scheme1OrderEquiv`**: whenever two update orders
`l₁` and `l₂` satisfy `Scheme1OrderEquiv l₁ l₂`, the existence of an `IsScheme1CycleStep`
trajectory with initial dual domain $f^*(u^0) < \infty$ is equivalent between `l₁` and `l₂`. -/
theorem scheme1OrderEquiv_exists_traj_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β₁ β₂ : ℝ) {l₁ l₂ : List DualLiftBlock} (heq : Scheme1OrderEquiv l₁ l₂) :
    (∃ s : ℕ → DualLiftState n m,
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f (s 0).u ≠ ⊤ ∧
      ∀ k, IsScheme1CycleStep f A b β₁ β₂ l₁ (s k) (s (k + 1))) ↔
    (∃ s : ℕ → DualLiftState n m,
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f (s 0).u ≠ ⊤ ∧
      ∀ k, IsScheme1CycleStep f A b β₁ β₂ l₂ (s k) (s (k + 1))) := by
  induction heq with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rotate blk rest hnotmem =>
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs0, hstep⟩
      choose sMid hsMid_first hsMid_rest using fun k ↦ hstep k
      refine ⟨sMid, isScheme1BlockStep_fenchelConjugate_ne_top hf hs0 (hsMid_first 0), fun k ↦ ?_⟩
      exact (scheme1_cyclic_rotate hnotmem (hsMid_first k) (hsMid_rest k) (hsMid_first (k + 1))).2
    · rintro ⟨t, ht0, hstep⟩
      have hsplit : ∀ k, ∃ tMid,
          IsScheme1ListStep f A b β₁ β₂ (t k) (t k) tMid rest ∧
          IsScheme1BlockStep f A b β₁ β₂ (t k) tMid (t (k + 1)) blk := fun k ↦ by
        rcases (isScheme1ListStep_append (l₁ := rest) (l₂ := [blk])).mp (hstep k) with
          ⟨tMid, hrest, t', hblk, hnil⟩
        simp only [IsScheme1ListStep] at hnil
        exact ⟨tMid, hrest, hnil ▸ hblk⟩
      choose tMid htMid_rest htMid_blk using hsplit
      refine ⟨tMid, isScheme1ListStep_fenchelConjugate_ne_top hf ht0 (htMid_rest 0), fun k ↦ ?_⟩
      exact scheme1_cyclic_rotate_rev hnotmem (htMid_rest k) (htMid_blk k) (htMid_rest (k + 1))
  | swap_ux_ly l₁ l₂ a c ha hc =>
    have hdir : ∀ {b₁ b₂ : DualLiftBlock},
        (b₁ = .u ∨ b₁ = .xBar) → (b₂ = .lam ∨ b₂ = .yBar) →
        ∀ s : ℕ → DualLiftState n m,
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f (s 0).u ≠ ⊤ →
        (∀ k, IsScheme1CycleStep f A b β₁ β₂ (l₁ ++ [b₁, b₂] ++ l₂) (s k) (s (k + 1))) →
        ∀ k, IsScheme1CycleStep f A b β₁ β₂ (l₁ ++ [b₂, b₁] ++ l₂) (s k) (s (k + 1)) := by
      intro b₁ b₂ hb₁ hb₂ s hs0 hstep k
      have hdom : ∀ j, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f (s j).u ≠ ⊤ :=
        fun j ↦ by
          induction j with
          | zero => exact hs0
          | succ j ih => exact isScheme1ListStep_fenchelConjugate_ne_top hf ih (hstep j)
      exact (isScheme1ListStep_swap_ux_ly_ctx hf A b β₁ β₂ (s k) (s k) (s (k + 1)) (hdom k)
        l₁ l₂ hb₁ hb₂).mp (hstep k)
    refine ⟨fun ⟨s, hs0, hstep⟩ ↦ ⟨s, hs0, hdir ha hc s hs0 hstep⟩,
      fun ⟨s, hs0, hstep⟩ ↦ ⟨s, hs0, fun k ↦ ?_⟩⟩
    have hdom : ∀ j, TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f (s j).u ≠ ⊤ :=
      fun j ↦ by
        induction j with
        | zero => exact hs0
        | succ j ih => exact isScheme1ListStep_fenchelConjugate_ne_top hf ih (hstep j)
    exact (isScheme1ListStep_swap_ux_ly_ctx hf A b β₁ β₂ (s k) (s k) (s (k + 1)) (hdom k)
      l₁ l₂ ha hc).mpr (hstep k)

/-- Every permutation in Table 1 (`main.tex:527-557`) reduces under `Scheme1OrderEquiv` (using
only `rotate` and `swap_ux_ly`) to one of the four canonical Column II update orders. -/
theorem scheme1_table1_classification :
    ∀ l ∈ scheme1Table1Orders, ∃ c ∈ scheme1CanonicalOrders, Scheme1OrderEquiv l c := by
  have hrot := Scheme1OrderEquiv.rotate; have hux := Scheme1OrderEquiv.swap_ux_ly
  have htr := @Scheme1OrderEquiv.trans
  have hxl := fun l₁ l₂ ↦ hux l₁ l₂ .xBar .lam (.inr rfl) (.inl rfl)
  have hxy := fun l₁ l₂ ↦ hux l₁ l₂ .xBar .yBar (.inr rfl) (.inr rfl)
  have hul := fun l₁ l₂ ↦ hux l₁ l₂ .u .lam (.inl rfl) (.inl rfl)
  have huy := fun l₁ l₂ ↦ hux l₁ l₂ .u .yBar (.inl rfl) (.inr rfl)
  have h1 := htr (hxy [.u] [.v, .lam]) (htr (huy [] [.xBar, .v, .lam])
    (hrot .yBar [.u, .xBar, .v, .lam] (by decide)))
  have h2 := htr (hxl [.u] [.yBar, .v]) (htr (hul [] [.xBar, .yBar, .v])
    (htr (hrot .lam [.u, .xBar, .yBar, .v] (by decide)) h1))
  have h3 := htr (huy [] [.xBar, .lam, .v]) (hrot .yBar [.u, .xBar, .lam, .v] (by decide))
  have h4 := hxl [.u, .v] [.yBar]
  have h5 := (hxy [.u, .v, .lam] []).symm
  -- `[.u, .xBar, .v, .yBar, .lam] ~> [.u, .xBar, .lam, .v, .yBar]` via 3 rotations, 2 swaps,
  -- 1 rotation
  have hrow6 : Scheme1OrderEquiv [.u, .xBar, .v, .yBar, .lam] [.u, .xBar, .lam, .v, .yBar] :=
    htr (hrot .u [.xBar, .v, .yBar, .lam] (by decide))
      (htr (hrot .xBar [.v, .yBar, .lam, .u] (by decide))
        (htr (hrot .v [.yBar, .lam, .u, .xBar] (by decide))
          (htr (hul [.yBar] [.xBar, .v]).symm
            (htr (hxl [.yBar, .u] [.v]).symm
              (hrot .yBar [.u, .xBar, .lam, .v] (by decide))))))
  -- `[.u, .v, .yBar, .lam, .xBar] ~> [.u, .lam, .v, .xBar, .yBar]` via rotations and swaps
  have h6 : Scheme1OrderEquiv [.u, .v, .yBar, .lam, .xBar] [.u, .lam, .v, .xBar, .yBar] :=
    htr (hrot .u [.v, .yBar, .lam, .xBar] (by decide))
      (htr (hrot .v [.yBar, .lam, .xBar, .u] (by decide))
        (htr (hxl [.yBar] [.u, .v]).symm
          (htr (hul [.yBar, .xBar] [.v]).symm
            (htr (hrot .yBar [.xBar, .u, .lam, .v] (by decide))
              (htr (hrot .xBar [.u, .lam, .v, .yBar] (by decide))
                (hxy [.u, .lam, .v] []).symm)))))
  have h7 := htr (huy [] [.v, .xBar, .lam]) (htr (hrot .yBar [.u, .v, .xBar, .lam] (by decide)) h4)
  intro l hl
  simp only [scheme1Table1Orders, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by decide, h2⟩
  · exact ⟨_, by decide, h1⟩
  · exact ⟨_, by decide, htr (hxl [.u] [.yBar, .v]).symm h2⟩
  · exact ⟨_, by decide, htr (hxy [.u, .lam] [.v]).symm (htr (hxl [.u] [.yBar, .v]).symm h2)⟩
  · exact ⟨_, by decide, htr (hxy [.u] [.v, .lam]).symm h1⟩
  · exact ⟨_, by decide, hrow6⟩
  · exact ⟨_, by decide, htr (hxy [.u] [.lam, .v]) h3⟩
  · exact ⟨_, by decide, (hxl [.u] [.v, .yBar]).symm⟩
  · exact ⟨_, by decide, h3⟩
  · exact ⟨_, by decide, htr (hxl [.u, .yBar] [.v]).symm h3⟩
  · exact ⟨_, by decide, h5⟩
  · exact ⟨_, by decide, h4⟩
  · exact ⟨_, by decide, htr (hul [] [.yBar, .v, .xBar])
      (htr (hrot .lam [.u, .yBar, .v, .xBar] (by decide)) h7)⟩
  · exact ⟨_, by decide, h7⟩
  · exact ⟨_, by decide, htr (huy [] [.v, .lam, .xBar])
      (hrot .yBar [.u, .v, .lam, .xBar] (by decide))⟩
  · exact ⟨_, by decide, htr (hxy [.u, .v] [.lam]) (htr (hxl [.u, .v, .yBar] []) h6)⟩
  · exact ⟨_, by decide, h6⟩
  · exact ⟨_, by decide, htr (hxl [.u, .v, .yBar] []) h6⟩
  · exact ⟨_, by decide, (hxy [.u, .lam, .v] []).symm⟩
  · exact ⟨_, by decide, htr (huy [] [.lam, .v, .xBar])
      (hrot .yBar [.u, .lam, .v, .xBar] (by decide))⟩

end LiftedDualAndScheme1

/-! ### Subproblem First-Order Optimality Characterizations -/

section SubproblemOptimality

variable {n m : ℕ}

private lemma isMaxOn_inner_sub_inv_two_mul_norm_sq_add_coe_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : ℝ} (hβ : 0 < β) (c x₀ x' : E) (C : ℝ) :
    IsMaxOn (fun x ↦ ((⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) + (C : EReal))
        Set.univ x' ↔ x' = x₀ + β • c := by
  rw [show IsMaxOn (fun x ↦ ((⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) +
      (C : EReal)) Set.univ x' ↔
      ∀ x, ⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 ≤ ⟪x', c⟫_ℝ - (1 / (2 * β)) * ‖x' - x₀‖ ^ 2 by
    simp only [isMaxOn_univ_iff, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_add_iff_right]]
  set g : E := β⁻¹ • (x' - x₀) - c; set Q : E → ℝ := fun d ↦ (1 / (2 * β)) * ‖d‖ ^ 2
  have hquad : ∀ x : E,
      (⟪x', c⟫_ℝ - (1 / (2 * β)) * ‖x' - x₀‖ ^ 2) - (⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2) =
        ⟪x - x', g⟫_ℝ + Q (x - x') := by
    intro x; set d : E := x - x'
    have h1 : ⟪x', c⟫_ℝ - ⟪x, c⟫_ℝ = -⟪d, c⟫_ℝ := by
      rw [show x = x' + d by dsimp only [d]; module, inner_add_left]; ring
    have h2 : (1 / (2 * β)) * ‖x - x₀‖ ^ 2 - (1 / (2 * β)) * ‖x' - x₀‖ ^ 2 =
        ⟪d, β⁻¹ • (x' - x₀)⟫_ℝ + (1 / (2 * β)) * ‖d‖ ^ 2 := by
      rw [show x - x₀ = (x' - x₀) + d by dsimp only [d]; module, norm_add_sq_real,
        inner_smul_right, real_inner_comm (x' - x₀) d]; field_simp [hβ.ne']; ring
    dsimp only [g, Q]; rw [inner_sub_right]; linarith
  have hiff : (∀ x, ⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 ≤
      ⟪x', c⟫_ℝ - (1 / (2 * β)) * ‖x' - x₀‖ ^ 2) ↔ ∀ d : E, 0 ≤ ⟪d, g⟫_ℝ + Q d :=
    ⟨fun h d ↦ by have := h (x' + d); have hq := hquad (x' + d); rw [add_sub_cancel_left] at hq
                  linarith,
     fun h x ↦ by have := h (x - x'); have hq := hquad x; linarith⟩
  rw [hiff, forall_inner_add_quad_nonneg_iff g Q (fun d ↦ by dsimp only [Q]; positivity)
    (fun t d ↦ by dsimp only [Q]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring)]
  refine ⟨fun hg ↦ ?_, fun hx ↦ ?_⟩
  · have hg0 : β⁻¹ • (x' - x₀) = c := sub_eq_zero.mp hg
    calc x' = x₀ + β • (β⁻¹ • (x' - x₀)) := by
          rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]; module
      _ = x₀ + β • c := by rw [hg0]
  · dsimp only [g]
    rw [hx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul, sub_self]

private lemma isMinOn_quad_v_iff (A : Matrix (Fin m) (Fin n) ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (a : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (lam v' : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun v : EuclideanSpace ℝ (Fin m) ↦
        ⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2)
        Set.univ v' ↔
      a + β₁ • A.toEuclideanLin u + β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v') +
        β₂ • (v' - lam) = 0 := by
  simp only [isMinOn_univ_iff]
  set g : EuclideanSpace ℝ (Fin m) := a + β₁ • A.toEuclideanLin u +
    β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v') + β₂ • (v' - lam)
  set Q : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun d ↦ (β₁ / 2) * ‖Aᵀ.toEuclideanLin d‖ ^ 2 + (β₂ / 2) * ‖d‖ ^ 2
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin m),
      (⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2) -
      (⟪a, v'⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 + (β₂ / 2) * ‖v' - lam‖ ^ 2) =
      ⟪v - v', g⟫_ℝ + Q (v - v') := by
    intro v; set d : EuclideanSpace ℝ (Fin m) := v - v'
    have hv : v = v' + d := by dsimp only [d]; module
    have h1 : ⟪a, v⟫_ℝ - ⟪a, v'⟫_ℝ = ⟪d, a⟫_ℝ := by
      rw [hv, inner_add_right, real_inner_comm a d]; ring
    have hcross : ⟪u + Aᵀ.toEuclideanLin v', Aᵀ.toEuclideanLin d⟫_ℝ =
        ⟪d, A.toEuclideanLin u + A.toEuclideanLin (Aᵀ.toEuclideanLin v')⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose,
        map_add, real_inner_comm]
    have h3 : (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 -
        (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 =
        ⟪d, β₁ • A.toEuclideanLin u + β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v')⟫_ℝ +
          (β₁ / 2) * ‖Aᵀ.toEuclideanLin d‖ ^ 2 := by
      rw [show u + Aᵀ.toEuclideanLin v = (u + Aᵀ.toEuclideanLin v') + Aᵀ.toEuclideanLin d by
          rw [hv, map_add]; module,
        norm_add_sq_real, hcross]
      simp only [inner_add_right, inner_smul_right]; ring
    have h4 : (β₂ / 2) * ‖v - lam‖ ^ 2 - (β₂ / 2) * ‖v' - lam‖ ^ 2 =
        ⟪d, β₂ • (v' - lam)⟫_ℝ + (β₂ / 2) * ‖d‖ ^ 2 := by
      rw [show v - lam = (v' - lam) + d by rw [hv]; module,
        norm_add_sq_real, inner_smul_right, real_inner_comm (v' - lam) d]; ring
    dsimp only [g, Q]; simp only [inner_add_right] at h3 ⊢; linarith
  have hiff : (∀ v,
      ⟪a, v'⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v'‖ ^ 2 + (β₂ / 2) * ‖v' - lam‖ ^ 2 ≤
      ⟪a, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2) ↔
      ∀ d : EuclideanSpace ℝ (Fin m), 0 ≤ ⟪d, g⟫_ℝ + Q d :=
    ⟨fun h d ↦ by have := h (v' + d); have hq := hdiff (v' + d); rw [add_sub_cancel_left] at hq
                  linarith,
     fun h v ↦ by have := h (v - v'); have hq := hdiff v; linarith⟩
  rw [hiff, forall_inner_add_quad_nonneg_iff g Q (fun d ↦ by dsimp only [Q]; positivity)
    (fun t d ↦ by dsimp only [Q]; rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs]; ring)]

/-- First-order optimality characterization of the $u$-subproblem
$\arg\min_u \mathcal{L}_{\beta_1,\beta_2}(u, v, \lambda, \bar{x}, \bar{y})$ for closed proper
convex $f$ and $\beta_1 > 0$. -/
theorem isMinOn_dualLiftLag_u_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m))
    (u' : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) Set.univ u' ↔
      -(xBar + β₁ • (u' + Aᵀ.toEuclideanLin v)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u' := by
  have hfconj := fenchelConjugate_isClosedProperConvex hf
  have hβ₁_inv : 0 < β₁⁻¹ := inv_pos.mpr hβ₁
  have hτ : (0 : ℝ≥0) < Real.toNNReal β₁⁻¹ := by simpa [Real.toNNReal_pos] using hβ₁_inv
  have hτ_coe : ((Real.toNNReal β₁⁻¹ : ℝ≥0) : ℝ) = β₁⁻¹ := Real.coe_toNNReal β₁⁻¹ hβ₁_inv.le
  set c : EuclideanSpace ℝ (Fin n) := -(β₁⁻¹ • xBar + Aᵀ.toEuclideanLin v)
  set C : ℝ := ⟪lam, b⟫_ℝ + ⟪yBar, v - lam⟫_ℝ + (β₂ / 2) * ‖v - lam‖ ^ 2 -
    (1 / (2 * β₁)) * ‖xBar‖ ^ 2
  have hsq : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v - lam⟫_ℝ +
        (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 =
      ‖u - c‖ ^ 2 / (2 * (Real.toNNReal β₁⁻¹ : ℝ)) + C := by
    intro u
    rw [hτ_coe, show u - c = (u + Aᵀ.toEuclideanLin v) + β₁⁻¹ • xBar by dsimp only [c]; module,
      norm_add_sq_real (u + Aᵀ.toEuclideanLin v) (β₁⁻¹ • xBar), inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβ₁_inv.le, mul_pow, real_inner_comm xBar (u + Aᵀ.toEuclideanLin v)]
    dsimp only [C]; field_simp [hβ₁.ne']; ring
  have hrew : (fun u ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) =
      fun u ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        (((edist c u ^ 2 / (2 * (Real.toNNReal β₁⁻¹ : ℝ≥0)) : ℝ≥0∞) : EReal))) + (C : EReal) := by
    funext u; rw [dualLiftLag_def, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ c u,
      dist_comm, dist_eq_norm, hsq u, EReal.coe_add, ← add_assoc]
  rw [hrew, isMinOn_univ_add_coe_iff, ← TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    VariationalAnalysis.mem_moreauYosidaResolvent_iff_mem_subdifferential hτ hfconj.1.ne_bot
      hfconj.2.1 hfconj.1.exists_ne_top, hτ_coe, inv_inv]
  rw [show β₁ • (c - u') = -(xBar + β₁ • (u' + Aᵀ.toEuclideanLin v)) by
    dsimp only [c]; rw [smul_sub, smul_neg, smul_add, smul_smul, mul_inv_cancel₀ hβ₁.ne', one_smul]
    module]

/-- First-order optimality characterization of the $v$-subproblem
$\arg\min_v \mathcal{L}_{\beta_1,\beta_2}(u, v, \lambda, \bar{x}, \bar{y})$ when $f^*(u) < \infty$
and $\beta_1, \beta_2 > 0$. -/
theorem isMinOn_dualLiftLag_v_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {u : EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤)
    (lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar v' : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun v ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) Set.univ v' ↔
      A.toEuclideanLin xBar + yBar + β₁ • A.toEuclideanLin u +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v') + β₂ • (v' - lam) = 0 := by
  have hfin := fenchelConjugate_add_coe_ne_bot_top hf u hu
    (⟪lam, b⟫_ℝ + ⟪xBar, u⟫_ℝ - ⟪yBar, lam⟫_ℝ)
  have hrew : (fun v ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) =
      fun v ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪lam, b⟫_ℝ + ⟪xBar, u⟫_ℝ - ⟪yBar, lam⟫_ℝ : ℝ) : EReal)) +
        ((⟪A.toEuclideanLin xBar + yBar, v⟫_ℝ +
          (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 : ℝ) : EReal) := by
    funext v
    rw [dualLiftLag_def,
      add_assoc (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u),
      ← EReal.coe_add]
    congr 2
    rw [inner_add_left, inner_add_right, inner_sub_right,
      Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose]; ring
  rw [hrew, isMinOn_const_add_coe_iff _ hfin.1 hfin.2, isMinOn_univ_coe_iff_real]
  exact isMinOn_quad_v_iff A hβ₁ hβ₂ (A.toEuclideanLin xBar + yBar) u lam v'

/-- First-order optimality characterization of the $\lambda$-subproblem
$\arg\min_\lambda \mathcal{L}_{\beta_1,\beta_2}(u, v, \lambda, \bar{x}, \bar{y})$ when
$f^*(u) < \infty$ and $\beta_2 > 0$. -/
theorem isMinOn_dualLiftLag_lam_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) {u : EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤)
    (v : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar lam' : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun lam ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) Set.univ lam' ↔
      b - yBar - β₂ • (v - lam') = 0 := by
  have hfin := fenchelConjugate_add_coe_ne_bot_top hf u hu
    (⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2)
  have hrew : (fun lam ↦ dualLiftLag f A b β₁ β₂ u v lam xBar yBar) =
      fun lam ↦ (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v⟫_ℝ +
          (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 : ℝ) : EReal)) +
        ((⟪b - yBar, lam⟫_ℝ + (1 / 2) * ‖(0 : EuclideanSpace ℝ (Fin n)) +
          (0 : Matrix (Fin m) (Fin n) ℝ)ᵀ.toEuclideanLin lam‖ ^ 2 +
          (β₂ / 2) * ‖lam - v‖ ^ 2 : ℝ) : EReal) := by
    funext lam
    rw [dualLiftLag_def,
      add_assoc (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u),
      ← EReal.coe_add]
    congr 2
    rw [inner_sub_left, inner_sub_right, real_inner_comm lam b, real_inner_comm lam yBar,
      norm_sub_rev]; simp; ring
  rw [hrew, isMinOn_const_add_coe_iff _ hfin.1 hfin.2, isMinOn_univ_coe_iff_real,
    isMinOn_quad_v_iff (0 : Matrix (Fin m) (Fin n) ℝ) zero_lt_one hβ₂ (b - yBar) 0 v lam']
  simp [sub_eq_add_neg, add_assoc, add_left_comm]

private lemma isMaxOn_dualLiftProxLag_coord_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤)
    {β : ℝ} (hβ : 0 < β) (c x₀ x' : E) (C : ℝ) (g : E → EReal)
    (hg : ∀ x, g x = TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
      ((⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 + C : ℝ) : EReal)) :
    IsMaxOn g Set.univ x' ↔ x' = x₀ + β • c := by
  have hfconj := fenchelConjugate_isClosedProperConvex hf
  have hu_eq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u =
      ((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u).toReal : EReal) :=
    (EReal.coe_toReal hu (hfconj.1.ne_bot u)).symm
  have hval : g = fun x ↦ ((⟪x, c⟫_ℝ - (1 / (2 * β)) * ‖x - x₀‖ ^ 2 : ℝ) : EReal) +
      (((TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u).toReal +
        C : ℝ) : EReal) := by
    funext x
    conv_lhs => rw [hg, hu_eq, ← EReal.coe_add]
    conv_rhs => rw [← EReal.coe_add]
    refine congrArg ((↑) : ℝ → EReal) ?_; ring
  rw [hval, isMaxOn_inner_sub_inv_two_mul_norm_sq_add_coe_iff hβ]

/-- First-order optimality characterization of the $\bar{x}$-maximization subproblem
$\arg\max_{\bar{x}} \mathcal{L}_{\beta_1,\beta_2}^k(u, v, \lambda, \bar{x}, \bar{y})$ when
$f^*(u) < \infty$ and $\beta_1 > 0$. -/
theorem isMaxOn_dualLiftProxLag_xBar_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (xBarPrev : EuclideanSpace ℝ (Fin n))
    (yBarPrev : EuclideanSpace ℝ (Fin m)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤)
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar' : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (fun xBar ↦ dualLiftProxLag f A b β₁ β₂ xBarPrev yBarPrev u v lam xBar yBar)
        Set.univ xBar' ↔ xBar' = xBarPrev + β₁ • (u + Aᵀ.toEuclideanLin v) :=
  isMaxOn_dualLiftProxLag_coord_iff hf hu hβ₁ (u + Aᵀ.toEuclideanLin v) xBarPrev xBar'
    (⟪lam, b⟫_ℝ + ⟪yBar, v - lam⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 +
      (β₂ / 2) * ‖v - lam‖ ^ 2 - (1 / (2 * β₂)) * ‖yBar - yBarPrev‖ ^ 2) _
    (fun xBar ↦ by
      rw [dualLiftProxLag_def, dualLiftLag_def, sub_eq_add_neg, ← EReal.coe_neg, add_assoc,
        ← EReal.coe_add]
      congr 2; ring)

/-- First-order optimality characterization of the $\bar{y}$-maximization subproblem
$\arg\max_{\bar{y}} \mathcal{L}_{\beta_1,\beta_2}^k(u, v, \lambda, \bar{x}, \bar{y})$ when
$f^*(u) < \infty$ and $\beta_2 > 0$. -/
theorem isMaxOn_dualLiftProxLag_yBar_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (xBarPrev : EuclideanSpace ℝ (Fin n))
    (yBarPrev : EuclideanSpace ℝ (Fin m)) {u : EuclideanSpace ℝ (Fin n)}
    (hu : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u ≠ ⊤)
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar' : EuclideanSpace ℝ (Fin m)) :
    IsMaxOn (fun yBar ↦ dualLiftProxLag f A b β₁ β₂ xBarPrev yBarPrev u v lam xBar yBar)
        Set.univ yBar' ↔ yBar' = yBarPrev + β₂ • (v - lam) :=
  isMaxOn_dualLiftProxLag_coord_iff hf hu hβ₂ (v - lam) yBarPrev yBar'
    (⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 +
      (β₂ / 2) * ‖v - lam‖ ^ 2 - (1 / (2 * β₁)) * ‖xBar - xBarPrev‖ ^ 2) _
    (fun yBar ↦ by
      rw [dualLiftProxLag_def, dualLiftLag_def, sub_eq_add_neg, ← EReal.coe_neg, add_assoc,
        ← EReal.coe_add]
      congr 2; ring)

end SubproblemOptimality

section IntendedDomainWitness

/-- Non-vacuity trajectory witness on `EuclideanSpace ℝ (Fin 2)` inhabiting
`scheme1OrderEquiv_exists_traj_iff` for the canonical order `[.u, .xBar, .v, .lam, .yBar]`
with `0 < β₁`, `0 < β₂`, `f^*(s 0).u ≠ ⊤`, `b ≠ 0`, and `(s 0).xBar ≠ 0`. -/
theorem exists_nontrivial_scheme1_traj_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (β₁ β₂ : ℝ) (s : ℕ → DualLiftState 2 2),
      IsClosedProperConvex f ∧ 0 < β₁ ∧ 0 < β₂ ∧ b ≠ 0 ∧ (s 0).xBar ≠ 0 ∧
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f (s 0).u ≠ ⊤ ∧
        ∀ k, IsScheme1CycleStep f A b β₁ β₂ [.u, .xBar, .v, .lam, .yBar] (s k) (s (k + 1)) := by
  let f : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 f :=
    VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 2)) 1
  have hf : IsClosedProperConvex f :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, hsc.convex_epigraph zero_le_one,
      Continuous.lowerSemicontinuous
        (EReal.continuous_coe_iff.mpr (continuous_const.mul (continuous_norm.pow 2)))⟩
  have hA_one : ∀ z : EuclideanSpace ℝ (Fin 2), A.toEuclideanLin z = z := fun z ↦ by
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hAT_one : ∀ z : EuclideanSpace ℝ (Fin 2), Aᵀ.toEuclideanLin z = z := fun z ↦ by
    simp [A, Matrix.transpose_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hsub_f : b ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f b := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply]
    have hid : (1 / 2 : ℝ) * ‖b‖ ^ 2 + ⟪z - b, b⟫_ℝ + (1 / 2 : ℝ) * ‖z - b‖ ^ 2 =
        (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real z b, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - b‖ ^ 2 := by positivity
    linarith
  have hsub_conj :
      b ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f) b :=
    (mem_subdifferential_iff_mem_subdifferential_conjugate hf b b).mp hsub_f
  let s₀ : DualLiftState 2 2 := ⟨b, -b, -b, -b, b⟩
  let s : ℕ → DualLiftState 2 2 := fun _ ↦ s₀
  have hu_min : IsMinOn
      (fun u ↦ dualLiftProxLag f A b 1 1 s₀.xBar s₀.yBar u s₀.v s₀.lam s₀.xBar s₀.yBar)
      Set.univ b := by
    simp_rw [dualLiftProxLag_def, isMinOn_univ_sub_coe_iff]
    refine (isMinOn_dualLiftLag_u_iff hf A b one_pos s₀.v s₀.lam s₀.xBar s₀.yBar b).mpr ?_
    simpa [s₀, hAT_one] using hsub_conj
  have hu_dom : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) f s₀.u ≠ ⊤ :=
    fenchelConjugate_ne_top_of_isMinOn_dualLiftProxLag hf hu_min
  have hx_max : IsMaxOn
      (fun xBar ↦ dualLiftProxLag f A b 1 1 s₀.xBar s₀.yBar s₀.u s₀.v s₀.lam xBar s₀.yBar)
      Set.univ (-b) := by
    refine (isMaxOn_dualLiftProxLag_xBar_iff hf A b one_pos s₀.xBar s₀.yBar hu_dom
      s₀.v s₀.lam (-b) s₀.yBar).mpr ?_
    simp [s₀, hAT_one]
  have hv_min : IsMinOn
      (fun v ↦ dualLiftProxLag f A b 1 1 s₀.xBar s₀.yBar s₀.u v s₀.lam s₀.xBar s₀.yBar)
      Set.univ (-b) := by
    simp_rw [dualLiftProxLag_def, isMinOn_univ_sub_coe_iff]
    refine (isMinOn_dualLiftLag_v_iff hf A b one_pos one_pos hu_dom
      s₀.lam s₀.xBar s₀.yBar (-b)).mpr ?_
    simp [s₀, hA_one, hAT_one]
  have hlam_min : IsMinOn
      (fun lam ↦ dualLiftProxLag f A b 1 1 s₀.xBar s₀.yBar s₀.u s₀.v lam s₀.xBar s₀.yBar)
      Set.univ (-b) := by
    simp_rw [dualLiftProxLag_def, isMinOn_univ_sub_coe_iff]
    refine (isMinOn_dualLiftLag_lam_iff hf A b 1 one_pos hu_dom
      s₀.v s₀.xBar s₀.yBar (-b)).mpr ?_
    simp [s₀]
  have hy_max : IsMaxOn
      (fun yBar ↦ dualLiftProxLag f A b 1 1 s₀.xBar s₀.yBar s₀.u s₀.v s₀.lam s₀.xBar yBar)
      Set.univ b := by
    refine (isMaxOn_dualLiftProxLag_yBar_iff hf A b 1 one_pos s₀.xBar s₀.yBar hu_dom
      s₀.v s₀.lam s₀.xBar b).mpr ?_
    simp [s₀]
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb0
    simp [b] at h0
  have hx_ne : (s 0).xBar ≠ 0 := neg_ne_zero.mpr hb_ne
  refine ⟨f, A, b, 1, 1, s, hf, one_pos, one_pos, hb_ne, hx_ne, hu_dom, fun _ ↦ ?_⟩
  exact ⟨s₀, ⟨b, hu_min, by ext <;> rfl⟩,
    s₀, ⟨-b, hx_max, by ext <;> rfl⟩,
    s₀, ⟨-b, hv_min, by ext <;> rfl⟩,
    s₀, ⟨-b, hlam_min, by ext <;> rfl⟩,
    s₀, ⟨b, hy_max, by ext <;> rfl⟩, rfl⟩

end IntendedDomainWitness

end Papers.arxiv_2203_16271
