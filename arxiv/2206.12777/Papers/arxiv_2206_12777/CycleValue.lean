module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12777.Defs
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Mixed Walks, Mixed Cycle Values, and Modular Classification

Mixed walk weights, forward/backward arc counts, real cycle values $\nu(C) = wt(C) +
\overline{wt(C)}$, cyclic rotation and reversal invariance, and the modular characterization in
$\{2, -2, 1, -1\}$, adapted from Sections 2.1–2.2 (Equation (2.1) and Observation 2.2) of
Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of mixed multigraphs*
(`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.MixedMultigraph.walkWeight`,
  `Papers.arxiv_2206_12777.MixedMultigraph.forwardArcCount`,
  `Papers.arxiv_2206_12777.MixedMultigraph.backwardArcCount`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue`: mixed walk weight $wt(W)$, arc counts
  $f, b$, and cycle value $\nu(C) = 2\cos((f - b)\pi/3)$.
* `Papers.arxiv_2206_12777.MixedMultigraph.walkWeight_rotate`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_rotate`: invariance of cycle weight
  under cyclic shifting of the base vertex and invariance of $\nu(C)$ under orientation reversal.
* `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_eq_two_iff_mod_six`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_eq_neg_two_iff_mod_six`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_eq_one_iff_mod_six`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_eq_neg_one_iff_mod_six`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_mem_set`,
  `Papers.arxiv_2206_12777.MixedMultigraph.cycleValue_ne_zero`: complete Observation 2.2
  classification of $\nu(C)$ in terms of $|f - b| \bmod 6$ and $wt(C) \in \mathfrak{W}$.

## Source correspondence

* Section 2.1 (lines 204–232, Equation (2.1)): `MixedMultigraph.walkWeight`,
  `MixedMultigraph.forwardArcCount`, `MixedMultigraph.backwardArcCount`,
  `MixedMultigraph.cycleValue`, `MixedMultigraph.walkWeight_reverse`,
  `MixedMultigraph.walkWeight_eq_sixthRootOmega_pow_mul_star_pow`,
  `MixedMultigraph.cycleValue_eq_two_mul_cos`, `MixedMultigraph.cycleValue_reverse`,
  `MixedMultigraph.walkWeight_rotate`, `MixedMultigraph.cycleValue_rotate`.
* Section 2.2, Observation 2.2 `\label{obser0}` (lines 250–262):
  `MixedMultigraph.cycleValue_eq_two_iff_mod_six`,
  `MixedMultigraph.cycleValue_eq_two_iff_walkWeight`,
  `MixedMultigraph.cycleValue_eq_neg_two_iff_mod_six`,
  `MixedMultigraph.cycleValue_eq_neg_two_iff_walkWeight`,
  `MixedMultigraph.cycleValue_eq_one_iff_mod_six`,
  `MixedMultigraph.cycleValue_eq_one_iff_walkWeight`,
  `MixedMultigraph.cycleValue_eq_neg_one_iff_mod_six`,
  `MixedMultigraph.cycleValue_eq_neg_one_iff_walkWeight`,
  `MixedMultigraph.cycleValue_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph

universe u v

namespace MixedMultigraph

section WalkAndCycle

variable {α : Type u} {β : Type v}

/-- Weight $wt(W)$ of a mixed walk `p` in `M`: product of `M.edgeWeight e x y` along `p`. -/
noncomputable def walkWeight (M : MixedMultigraph α β) {u v : α} :
    M.underlyingGraph.Walk u v → ℂ
  | .nil => 1
  | .cons (x := x) (y := y) e _ p => M.edgeWeight e x y * M.walkWeight p

/-- Number $f$ of forward directed arcs along a mixed walk `p`. -/
noncomputable def forwardArcCount (M : MixedMultigraph α β) {u v : α} :
    M.underlyingGraph.Walk u v → ℕ
  | .nil => 0
  | .cons (x := x) (y := y) e _ p =>
    @ite ℕ (M.isArc e x y) (Classical.propDecidable _) 1 0 + M.forwardArcCount p

/-- Number $b$ of backward directed arcs along a mixed walk `p`. -/
noncomputable def backwardArcCount (M : MixedMultigraph α β) {u v : α} :
    M.underlyingGraph.Walk u v → ℕ
  | .nil => 0
  | .cons (x := x) (y := y) e _ p =>
    @ite ℕ (M.isArc e y x) (Classical.propDecidable _) 1 0 + M.backwardArcCount p

/-- Real value $\nu(C) = \mathrm{Re}(wt(C) + \overline{wt(C)})$ of a closed mixed walk. -/
noncomputable def cycleValue (M : MixedMultigraph α β) {v : α}
    (p : M.underlyingGraph.Walk v v) : ℝ :=
  (M.walkWeight p + star (M.walkWeight p)).re

section WithMixedGraph

variable (M : MixedMultigraph α β)

@[simp, grind =] theorem walkWeight_nil (u : α) :
    M.walkWeight (.nil : M.underlyingGraph.Walk u u) = 1 := (rfl)
@[simp, grind =] theorem walkWeight_cons {u v w : α} (e : β)
    (h : M.underlyingGraph.IsLink e u v) (p : M.underlyingGraph.Walk v w) :
    M.walkWeight (.cons e h p) = M.edgeWeight e u v * M.walkWeight p := (rfl)
@[simp, grind =] theorem walkWeight_toWalk {u v : α} {e : β}
    (h : M.underlyingGraph.IsLink e u v) :
    M.walkWeight h.toWalk = M.edgeWeight e u v := by
  rw [h.toWalk_eq_cons, walkWeight_cons, walkWeight_nil, mul_one]
@[simp] theorem walkWeight_copy {u v u' v' : α} (p : M.underlyingGraph.Walk u v)
    (hu : u = u') (hv : v = v') : M.walkWeight (p.copy hu hv) = M.walkWeight p := by
  subst hu; subst hv; rw [Graph.Walk.copy_rfl_rfl]
@[simp, grind =] theorem walkWeight_append {u v w : α} (p : M.underlyingGraph.Walk u v)
    (q : M.underlyingGraph.Walk v w) :
    M.walkWeight (p.append q) = M.walkWeight p * M.walkWeight q := by
  induction p with | nil => simp | cons _ _ _ ih => simp [ih, mul_assoc]
@[simp, grind =] theorem walkWeight_reverse {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p.reverse = star (M.walkWeight p) := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => rw [Graph.Walk.reverse_cons, walkWeight_append, walkWeight_toWalk, ih,
      walkWeight_cons, star_mul, M.edgeWeight_symm]

/-- Cyclic rotation invariance of closed-walk weights: `wt(q.append p) = wt(p.append q)`. -/
theorem walkWeight_rotate {u v : α} (p : M.underlyingGraph.Walk u v)
    (q : M.underlyingGraph.Walk v u) :
    M.walkWeight (q.append p) = M.walkWeight (p.append q) := by
  rw [walkWeight_append, walkWeight_append, mul_comm]

theorem walkWeight_mem_sixthRootsSet {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p ∈ sixthRootsSet := by
  induction p with
  | nil => exact one_mem_sixthRootsSet
  | cons _ h _ ih => exact mul_mem_sixthRootsSet (M.edgeWeight_mem_sixthRootsSet h) ih
@[simp] theorem walkWeight_ne_zero {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p ≠ 0 := ne_zero_of_mem_sixthRootsSet (M.walkWeight_mem_sixthRootsSet p)
@[grind =] theorem walkWeight_mul_reverse {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p * M.walkWeight p.reverse = 1 := by
  rw [walkWeight_reverse]
  exact mul_star_of_mem_sixthRootsSet (M.walkWeight_mem_sixthRootsSet p)

@[simp, grind =] theorem forwardArcCount_nil (u : α) :
    M.forwardArcCount (.nil : M.underlyingGraph.Walk u u) = 0 := (rfl)
@[simp] theorem forwardArcCount_cons {u v w : α} (e : β) (h : M.underlyingGraph.IsLink e u v)
    (p : M.underlyingGraph.Walk v w) : M.forwardArcCount (.cons e h p) =
      @ite ℕ (M.isArc e u v) (Classical.propDecidable _) 1 0 + M.forwardArcCount p := (rfl)
@[simp, grind =] theorem forwardArcCount_append {u v w : α} (p : M.underlyingGraph.Walk u v)
    (q : M.underlyingGraph.Walk v w) :
    M.forwardArcCount (p.append q) = M.forwardArcCount p + M.forwardArcCount q := by
  induction p with
  | nil => rw [Graph.Walk.nil_append, forwardArcCount_nil, zero_add]
  | cons _ _ _ ih => rw [Graph.Walk.cons_append, forwardArcCount_cons, forwardArcCount_cons, ih,
      add_assoc]
@[simp] theorem forwardArcCount_toWalk {u v : α} {e : β} (h : M.underlyingGraph.IsLink e u v) :
    M.forwardArcCount h.toWalk = @ite ℕ (M.isArc e u v) (Classical.propDecidable _) 1 0 := by
  rw [h.toWalk_eq_cons, forwardArcCount_cons, forwardArcCount_nil, add_zero]
@[simp, grind =] theorem backwardArcCount_nil (u : α) :
    M.backwardArcCount (.nil : M.underlyingGraph.Walk u u) = 0 := (rfl)
@[simp] theorem backwardArcCount_cons {u v w : α} (e : β) (h : M.underlyingGraph.IsLink e u v)
    (p : M.underlyingGraph.Walk v w) : M.backwardArcCount (.cons e h p) =
      @ite ℕ (M.isArc e v u) (Classical.propDecidable _) 1 0 + M.backwardArcCount p := (rfl)
@[simp, grind =] theorem backwardArcCount_append {u v w : α} (p : M.underlyingGraph.Walk u v)
    (q : M.underlyingGraph.Walk v w) :
    M.backwardArcCount (p.append q) = M.backwardArcCount p + M.backwardArcCount q := by
  induction p with
  | nil => rw [Graph.Walk.nil_append, backwardArcCount_nil, zero_add]
  | cons _ _ _ ih => rw [Graph.Walk.cons_append, backwardArcCount_cons, backwardArcCount_cons, ih,
      add_assoc]
@[simp] theorem backwardArcCount_toWalk {u v : α} {e : β} (h : M.underlyingGraph.IsLink e u v) :
    M.backwardArcCount h.toWalk = @ite ℕ (M.isArc e v u) (Classical.propDecidable _) 1 0 := by
  rw [h.toWalk_eq_cons, backwardArcCount_cons, backwardArcCount_nil, add_zero]
@[simp, grind =] theorem forwardArcCount_reverse {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.forwardArcCount p.reverse = M.backwardArcCount p := by
  induction p with
  | nil => rw [Graph.Walk.reverse_nil]; rfl
  | cons _ _ _ ih => rw [Graph.Walk.reverse_cons, forwardArcCount_append, forwardArcCount_toWalk,
      ih, backwardArcCount_cons, add_comm]
@[simp, grind =] theorem backwardArcCount_reverse {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.backwardArcCount p.reverse = M.forwardArcCount p := by
  simpa using (M.forwardArcCount_reverse p.reverse).symm
theorem walkWeight_eq_sixthRootOmega_pow_mul_star_pow {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p = sixthRootOmega ^ M.forwardArcCount p *
      (star sixthRootOmega) ^ M.backwardArcCount p := by
  classical
  induction p with
  | nil => simp
  | @cons x y z e h p ih =>
    rw [walkWeight_cons, forwardArcCount_cons, backwardArcCount_cons, ih]
    rcases M.isLink_trichotomy h with hu | hf | hb
    · rw [M.edgeWeight_of_isUndir hu,
        ite_eq_right_iff.mpr fun ha ↦ absurd ha (M.isUndir_not_isArc hu x y),
        ite_eq_right_iff.mpr fun ha ↦ absurd ha (M.isUndir_not_isArc hu y x)]; simp
    · rw [M.edgeWeight_of_isArc hf, ite_eq_left_iff.mpr fun hn ↦ absurd hf hn,
        ite_eq_right_iff.mpr fun hb ↦ absurd hb (M.no_digon hf), zero_add, pow_add, pow_one]; ring
    · rw [M.edgeWeight_of_isArc_rev hb, ite_eq_right_iff.mpr fun hf ↦ absurd hf (M.no_digon hb),
        ite_eq_left_iff.mpr fun hn ↦ absurd hb hn, zero_add, pow_add, pow_one]; ring
theorem walkWeight_eq_sixthRootOmega_zpow {u v : α} (p : M.underlyingGraph.Walk u v) :
    M.walkWeight p =
      sixthRootOmega ^ ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) := by
  rw [M.walkWeight_eq_sixthRootOmega_pow_mul_star_pow, ← inv_sixthRootOmega,
    zpow_sub₀ sixthRootOmega_ne_zero]; simp [div_eq_mul_inv, inv_pow]
theorem cycleValue_def {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = (M.walkWeight p + star (M.walkWeight p)).re := (rfl)
theorem coe_cycleValue {v : α} (p : M.underlyingGraph.Walk v v) :
    (M.cycleValue p : ℂ) = M.walkWeight p + star (M.walkWeight p) := by
  apply Complex.ext <;> simp [cycleValue]
theorem cycleValue_eq_two_mul_re {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = 2 * (M.walkWeight p).re := by simp [cycleValue]; ring
/-- Trigonometric formula $\nu(C) = 2\cos((f - b)\pi/3)$. -/
theorem cycleValue_eq_two_mul_cos {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p =
      2 * Real.cos (((M.forwardArcCount p : ℝ) - (M.backwardArcCount p : ℝ)) * (Real.pi / 3)) := by
  rw [M.cycleValue_eq_two_mul_re, M.walkWeight_eq_sixthRootOmega_zpow,
    re_sixthRootOmega_zpow]; push_cast; rfl
@[simp, grind =] theorem cycleValue_reverse {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p.reverse = M.cycleValue p := by simp [cycleValue, add_comm]
@[simp] theorem cycleValue_copy {v v' : α} (p : M.underlyingGraph.Walk v v) (hv : v = v') :
    M.cycleValue (p.copy hv hv) = M.cycleValue p := by subst hv; rw [Graph.Walk.copy_rfl_rfl]

/-- Cyclic rotation invariance of cycle value: $\nu(q \cdot p) = \nu(p \cdot q)$. -/
theorem cycleValue_rotate {u v : α} (p : M.underlyingGraph.Walk u v)
    (q : M.underlyingGraph.Walk v u) :
    M.cycleValue (q.append p) = M.cycleValue (p.append q) := by
  rw [cycleValue_def, cycleValue_def, M.walkWeight_rotate p q]

private theorem cycleValue_classify {v : α} (p : M.underlyingGraph.Walk v v) :
    let d := Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6
    (d = 0 ∧ M.cycleValue p = 2 ∧ M.walkWeight p = 1) ∨
    (d = 3 ∧ M.cycleValue p = -2 ∧ M.walkWeight p = -1) ∨
    ((d = 1 ∨ d = 5) ∧ M.cycleValue p = 1 ∧
      (M.walkWeight p = sixthRootOmega ∨ M.walkWeight p = sixthRootOmega ^ 5)) ∨
    ((d = 2 ∨ d = 4) ∧ M.cycleValue p = -1 ∧
      (M.walkWeight p = sixthRootOmega ^ 2 ∨ M.walkWeight p = sixthRootOmega ^ 4)) := by
  dsimp only; set z : ℤ := (M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)
  have h0 : 0 ≤ z % 6 := Int.emod_nonneg z (by decide)
  have h6 : z % 6 < 6 := Int.emod_lt_of_pos z (by decide)
  have hw : M.walkWeight p = sixthRootOmega ^ (z % 6).toNat := by
    rw [M.walkWeight_eq_sixthRootOmega_zpow, ← zpow_sixthRootOmega_emod_six z]
    conv_lhs => rw [← Int.toNat_of_nonneg h0]
    rw [zpow_natCast]
  have hcv : M.cycleValue p = 2 * (sixthRootOmega ^ (z % 6).toNat).re := by
    rw [M.cycleValue_eq_two_mul_re, hw]
  have hna : z.natAbs = z ∨ -(z.natAbs : ℤ) = z := by
    rcases Int.natAbs_eq z with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  interval_cases hz : z % 6
  · exact Or.inl ⟨by omega, by rw [hcv]; simp, by rw [hw]; simp⟩
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [hcv]; simp, Or.inl (by rw [hw]; simp)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,
      by rw [hcv]; simp [sixthRootOmega_sq]; norm_num, Or.inl (by rw [hw]; rfl)⟩))
  · exact Or.inr (Or.inl ⟨by omega, by rw [hcv]; simp, by rw [hw]; simp⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [hcv]; simp [sixthRootOmega_pow_four],
      Or.inr (by rw [hw]; rfl)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [hcv]; simp [sixthRootOmega_pow_five],
      Or.inr (by rw [hw]; rfl)⟩))

private theorem cycleValue_mod_helper {v : α} (p : M.underlyingGraph.Walk v v) (c : ℝ)
    (P : ℕ → Prop)
    (h0 : (c = 2 ↔ P 0) ∧ (c = -2 ↔ P 3) ∧ (∀ d, d = 1 ∨ d = 5 → (c = 1 ↔ P d)) ∧
      (∀ d, d = 2 ∨ d = 4 → (c = -1 ↔ P d))) :
    M.cycleValue p = c ↔
      P (Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6) := by
  have hcl := M.cycleValue_classify p; dsimp only at hcl
  generalize Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = d at hcl ⊢
  rcases hcl with ⟨rfl, hc, _⟩ | ⟨rfl, hc, _⟩ | ⟨hd, hc, _⟩ | ⟨hd, hc, _⟩
  · rw [hc, eq_comm]; exact h0.1
  · rw [hc, eq_comm]; exact h0.2.1
  · rw [hc, eq_comm]; exact h0.2.2.1 d hd
  · rw [hc, eq_comm]; exact h0.2.2.2 d hd

/-- $\nu(C) = 2$ if and only if $|f - b| \equiv 0 \pmod{6}$. -/
theorem cycleValue_eq_two_iff_mod_six {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = 2 ↔
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 0 :=
  M.cycleValue_mod_helper p 2 (· = 0)
    ⟨by norm_num, by norm_num, fun _ h ↦ by norm_num; omega, fun _ h ↦ by norm_num; omega⟩

/-- $\nu(C) = 2$ if and only if $wt(C) = 1$. -/
theorem cycleValue_eq_two_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = 2 ↔ M.walkWeight p = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [M.cycleValue_eq_two_mul_re, h]; norm_num⟩
  rcases M.cycleValue_classify p with ⟨_, _, hw⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;>
    first | exact hw | linarith
theorem natAbs_sub_mod_six_eq_zero_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 0 ↔
      M.walkWeight p = 1 :=
  (M.cycleValue_eq_two_iff_mod_six p).symm.trans (M.cycleValue_eq_two_iff_walkWeight p)

/-- $\nu(C) = -2$ if and only if $|f - b| \equiv 3 \pmod{6}$. -/
theorem cycleValue_eq_neg_two_iff_mod_six {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = -2 ↔
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 3 :=
  M.cycleValue_mod_helper p (-2) (· = 3)
    ⟨by norm_num, by norm_num, fun _ h ↦ by norm_num; omega, fun _ h ↦ by norm_num; omega⟩

/-- $\nu(C) = -2$ if and only if $wt(C) = -1$. -/
theorem cycleValue_eq_neg_two_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = -2 ↔ M.walkWeight p = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [M.cycleValue_eq_two_mul_re, h]; norm_num⟩
  rcases M.cycleValue_classify p with ⟨_, hc, _⟩ | ⟨_, _, hw⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;>
    first | exact hw | linarith
theorem natAbs_sub_mod_six_eq_three_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 3 ↔
      M.walkWeight p = -1 :=
  (M.cycleValue_eq_neg_two_iff_mod_six p).symm.trans (M.cycleValue_eq_neg_two_iff_walkWeight p)

/-- $\nu(C) = 1$ if and only if $|f - b| \equiv 1 \pmod{6}$ or $|f - b| \equiv 5 \pmod{6}$. -/
theorem cycleValue_eq_one_iff_mod_six {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = 1 ↔
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 1 ∨
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 5 :=
  M.cycleValue_mod_helper p 1 (fun d ↦ d = 1 ∨ d = 5)
    ⟨by norm_num, by norm_num, fun _ h ↦ by simp [h], fun _ h ↦ by norm_num; omega⟩

/-- $\nu(C) = 1$ if and only if $wt(C) = \omega$ or $wt(C) = \omega^5$. -/
theorem cycleValue_eq_one_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = 1 ↔
      M.walkWeight p = sixthRootOmega ∨ M.walkWeight p = sixthRootOmega ^ 5 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases M.cycleValue_classify p with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hw⟩ | ⟨_, hc, _⟩ <;>
      first | exact hw | linarith
  · rintro (h | h) <;> rw [M.cycleValue_eq_two_mul_re, h]
    · rw [sixthRootOmega_re]; norm_num
    · rw [sixthRootOmega_pow_five]; simp
theorem natAbs_sub_mod_six_eq_one_or_five_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    (Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 1 ∨
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 5) ↔
      (M.walkWeight p = sixthRootOmega ∨ M.walkWeight p = sixthRootOmega ^ 5) :=
  (M.cycleValue_eq_one_iff_mod_six p).symm.trans (M.cycleValue_eq_one_iff_walkWeight p)

/-- $\nu(C) = -1$ if and only if $|f - b| \equiv 2 \pmod{6}$ or $|f - b| \equiv 4 \pmod{6}$. -/
theorem cycleValue_eq_neg_one_iff_mod_six {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = -1 ↔
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 2 ∨
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 4 :=
  M.cycleValue_mod_helper p (-1) (fun d ↦ d = 2 ∨ d = 4)
    ⟨by norm_num, by norm_num, fun _ h ↦ by norm_num; omega, fun _ h ↦ by simp [h]⟩

/-- $\nu(C) = -1$ if and only if $wt(C) = \omega^2$ or $wt(C) = \omega^4$. -/
theorem cycleValue_eq_neg_one_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p = -1 ↔ M.walkWeight p = sixthRootOmega ^ 2 ∨
      M.walkWeight p = sixthRootOmega ^ 4 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases M.cycleValue_classify p with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hw⟩ <;>
      first | exact hw | linarith
  · rintro (h | h) <;> rw [M.cycleValue_eq_two_mul_re, h]
    · rw [sixthRootOmega_sq]; simp; norm_num
    · rw [sixthRootOmega_pow_four]; simp
theorem natAbs_sub_mod_six_eq_two_or_four_iff_walkWeight {v : α} (p : M.underlyingGraph.Walk v v) :
    (Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 2 ∨
      Int.natAbs ((M.forwardArcCount p : ℤ) - (M.backwardArcCount p : ℤ)) % 6 = 4) ↔
      (M.walkWeight p = sixthRootOmega ^ 2 ∨ M.walkWeight p = sixthRootOmega ^ 4) :=
  (M.cycleValue_eq_neg_one_iff_mod_six p).symm.trans (M.cycleValue_eq_neg_one_iff_walkWeight p)
theorem cycleValue_mem_set {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p ∈ ({2, -2, 1, -1} : Set ℝ) := by
  rcases M.cycleValue_classify p with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
@[simp] theorem cycleValue_ne_zero {v : α} (p : M.underlyingGraph.Walk v v) :
    M.cycleValue p ≠ 0 := by
  rcases M.cycleValue_mem_set p with h | h | h | h <;> rw [h] <;> norm_num
theorem cycleValue_bounds {v : α} (p : M.underlyingGraph.Walk v v) :
    -2 ≤ M.cycleValue p ∧ M.cycleValue p ≤ 2 := by
  rcases M.cycleValue_mem_set p with h | h | h | h <;> rw [h] <;> constructor <;> norm_num

end WithMixedGraph

@[simp] theorem ofGraph_walkWeight (G : Graph α β) [G.Loopless] {u v : α}
    (p : (ofGraph G).underlyingGraph.Walk u v) : (ofGraph G).walkWeight p = 1 := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    rw [walkWeight_cons, (ofGraph G).edgeWeight_of_isUndir
      ((ofGraph_isUndir G e _ _).mpr ((ofGraph_underlyingGraph G) ▸ h)), ih, one_mul]
@[simp] theorem ofGraph_forwardArcCount (G : Graph α β) [G.Loopless] {u v : α}
    (p : (ofGraph G).underlyingGraph.Walk u v) : (ofGraph G).forwardArcCount p = 0 := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    rw [forwardArcCount_cons, ih]
    classical rw [ite_eq_right_iff.mpr fun ha ↦ False.elim ((ofGraph_isArc G e _ _).mp ha),
      add_zero]
@[simp] theorem ofGraph_backwardArcCount (G : Graph α β) [G.Loopless] {u v : α}
    (p : (ofGraph G).underlyingGraph.Walk u v) : (ofGraph G).backwardArcCount p = 0 := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    rw [backwardArcCount_cons, ih]
    classical rw [ite_eq_right_iff.mpr fun ha ↦ False.elim ((ofGraph_isArc G e _ _).mp ha),
      add_zero]
@[simp] theorem ofGraph_cycleValue (G : Graph α β) [G.Loopless] {v : α}
    (p : (ofGraph G).underlyingGraph.Walk v v) : (ofGraph G).cycleValue p = 2 := by
  rw [cycleValue_def, ofGraph_walkWeight, star_one]; norm_num

end WalkAndCycle

end MixedMultigraph

end Papers.arxiv_2206_12777
