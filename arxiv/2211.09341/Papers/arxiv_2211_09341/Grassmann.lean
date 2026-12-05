module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.SubspaceCounting
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Grassmann and Affine Grassmann Graphs and Spectral Edge Expansion

Formalizes Section 2.2 of `arXiv:2211.09341` unconditionally under standard Lean axioms:

1. The Grassmann graph $\mathrm{Gras}(k, \ell)$ (`grassmannGraph`) and Affine Grassmann graph
   $\mathrm{AffGras}(k, \ell)$ (`affineGrassmannGraph`), matching Definitions 1–2
   (`main4.tex:330-335`).
2. Regularity of $\mathrm{Gras}(k, k - 1)$ with degree $q [k]_q [n - k]_q$.
3. Elementary up-down operator factorization $A_k + [k]_q I = U_{k-1, k}^{\top} U_{k-1, k}$ and
   $U_{k-1, k} U_{k-1, k}^{\top} = A_{k-1} + [n - k + 1]_q I$, yielding the exact Rayleigh-quotient
   spectral bounds of $\mathrm{Gras}(k, k - 1)$ and the one-step inclusion contraction factor
   $q [k - 1]_q [n - k]_q / ([k]_q [n - k + 1]_q)$ by induction on $k$ via Cauchy–Schwarz.
4. Repaired Lemma `lm: expansion` (`main4.tex:347-353`):
   $\mu(A) - \frac{1}{q [n - k]_q} \le 1 - \Phi(A) \le \mu(A) + \frac{1}{q}$ for $1 \le k < n$,
   together with an explicit $2$-spread counterexample in $\mathbb{F}_3^4$ showing that the literal
   lower bound $\mu(A) - \frac{1}{q^{n - k + 1} - 2}$ fails for $q \ge 3$.

## Main definitions

- `Papers.arxiv_2211_09341.grassmannGraph`: the Grassmann graph $\mathrm{Gras}(k, \ell)$.
- `Papers.arxiv_2211_09341.affineGrassmannGraph`: the Affine Grassmann graph
  $\mathrm{AffGras}(k, \ell)$.
- `Papers.arxiv_2211_09341.edgeExpansion`: edge expansion $\Phi(A)$ in a finite $D$-regular graph.
- `Papers.arxiv_2211_09341.downOp`, `Papers.arxiv_2211_09341.upOp`: incidence operators between
  `LinSubspace F V k` and `LinSubspace F V (k - 1)`.

## Main results

- `Papers.arxiv_2211_09341.grassmann_rayleigh_bounds`: exact upper and lower Rayleigh-quotient
  bounds for $\mathrm{Gras}(k, k - 1)$ on zero-sum functions.
- `Papers.arxiv_2211_09341.grassmann_downOp_sq_le`: exact second-singular-value contraction of
  the single-step inclusion operator $U_{k-1, k}$.
- `Papers.arxiv_2211_09341.grassmann_expansion`: sharp two-sided edge expansion bound for
  $\mathrm{Gras}(k, k - 1)$ (repaired Lemma `lm: expansion`).
- `Papers.arxiv_2211_09341.grassmann_expansion_literal_counterexample`: explicit $2$-spread in
  $\mathbb{F}_3^4$ refuting the literal lower bound $\mu(A) - 1 / (q^{n-k+1} - 2)$.
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-! ### 1. Grassmann and Affine Grassmann Graphs -/

/-- The Grassmann graph $\mathrm{Gras}(k, \ell)$ on `k`-dimensional linear subspaces of `V`:
distinct `k`-subspaces `W₁, W₂` are adjacent iff `finrank F (W₁ ⊓ W₂) = l`. -/
def grassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (k l : ℕ) : SimpleGraph (LinSubspace F V k) where
  Adj W₁ W₂ := W₁ ≠ W₂ ∧ Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) = l
  symm := ⟨fun _ _ ⟨hne, hdim⟩ ↦ ⟨hne.symm, by rwa [inf_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem grassmannGraph_adj {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {k l : ℕ} (W₁ W₂ : LinSubspace F V k) :
    (grassmannGraph F V k l).Adj W₁ W₂ ↔
      W₁ ≠ W₂ ∧ Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) = l :=
  Iff.rfl

/-- For `l = k - 1` (`1 ≤ k`), adjacency in `grassmannGraph F V k (k - 1)` holds iff
`finrank (W₁ ⊓ W₂) = k - 1` (distinctness is automatic). -/
theorem grassmannGraph_pred_adj_iff {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {k : ℕ} (hk : 1 ≤ k) (W₁ W₂ : LinSubspace F V k) :
    (grassmannGraph F V k (k - 1)).Adj W₁ W₂ ↔
      Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) = k - 1 := by
  simp only [grassmannGraph_adj, and_iff_right_iff_imp]
  intro hdim heq
  subst heq
  rw [inf_idem, W₁.finrank_eq] at hdim
  omega

/-- The Affine Grassmann graph $\mathrm{AffGras}(k, \ell)$ on nonempty `k`-dimensional affine
subspaces of `V`: distinct `k`-subspaces `W₁, W₂` are adjacent iff `W₁ ⊓ W₂` is nonempty of
dimension `l`. -/
def affineGrassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (k l : ℕ) : SimpleGraph (AffSubspace F V k) where
  Adj W₁ W₂ :=
    W₁ ≠ W₂ ∧
      ((W₁.carrier ⊓ W₂.carrier : AffineSubspace F V) : Set V).Nonempty ∧
      Module.finrank F (W₁.carrier ⊓ W₂.carrier).direction = l
  symm := ⟨fun _ _ ⟨hne, hneSet, hdim⟩ ↦ ⟨hne.symm, by rwa [inf_comm], by rwa [inf_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem affineGrassmannGraph_adj {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {k l : ℕ} (W₁ W₂ : AffSubspace F V k) :
    (affineGrassmannGraph F V k l).Adj W₁ W₂ ↔
      W₁ ≠ W₂ ∧
        ((W₁.carrier ⊓ W₂.carrier : AffineSubspace F V) : Set V).Nonempty ∧
        Module.finrank F (W₁.carrier ⊓ W₂.carrier).direction = l :=
  Iff.rfl

/-- The induced subgraph of `affineGrassmannGraph F V k l` on subspaces containing a fixed point
`x` is isomorphic to `grassmannGraph F V k l`. -/
theorem affineGrassmannGraph_through_adj_iff {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {x : V} {k l : ℕ}
    (W₁ W₂ : {W : AffSubspace F V k // x ∈ W.carrier}) :
    (affineGrassmannGraph F V k l).Adj W₁.1 W₂.1 ↔
      (grassmannGraph F V k l).Adj (affThroughEquivLin x k W₁) (affThroughEquivLin x k W₂) := by
  simp only [affineGrassmannGraph_adj, grassmannGraph_adj]
  have hne : ((W₁.1.carrier ⊓ W₂.1.carrier : AffineSubspace F V) : Set V).Nonempty :=
    ⟨x, W₁.2, W₂.2⟩
  have hdir := affThroughEquivLin_direction_inf W₁ W₂
  have hneq : W₁.1 ≠ W₂.1 ↔ affThroughEquivLin x k W₁ ≠ affThroughEquivLin x k W₂ := by
    constructor
    · intro h heq
      exact h (congrArg Subtype.val ((affThroughEquivLin x k).injective heq))
    · intro h heq
      exact h (congrArg (affThroughEquivLin x k) (Subtype.ext heq))
  rw [hdir, hneq]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hne, h3⟩⟩

/-- The induced subgraph of `grassmannGraph F V k l` on subspaces containing a fixed `r`-subspace
`U` (`r ≤ l`) is isomorphic to `grassmannGraph F (V ⧸ U) (k - r) (l - r)`. -/
theorem grassmannGraph_above_adj_iff {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {r k l : ℕ} (hrk : r ≤ k) (hrl : r ≤ l) (U : LinSubspace F V r)
    (W₁ W₂ : {W : LinSubspace F V k // U.carrier ≤ W.carrier}) :
    (grassmannGraph F V k l).Adj W₁.1 W₂.1 ↔
      (grassmannGraph F (V ⧸ U.carrier) (k - r) (l - r)).Adj
        (linAboveEquivQuot hrk U W₁) (linAboveEquivQuot hrk U W₂) := by
  simp only [grassmannGraph_adj]
  have hdim := finrank_inf_linAboveEquivQuot hrk U W₁ W₂
  have hneq : W₁.1 ≠ W₂.1 ↔ linAboveEquivQuot hrk U W₁ ≠ linAboveEquivQuot hrk U W₂ := by
    constructor
    · intro h heq
      exact h (congrArg Subtype.val ((linAboveEquivQuot hrk U).injective heq))
    · intro h heq
      exact h (congrArg (linAboveEquivQuot hrk U) (Subtype.ext heq))
  rw [hneq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-! ### 2. Edge Expansion in Regular Graphs -/

section EdgeExpansion

variable {V : Type*} [Fintype V]

/-- Edge expansion $\Phi_G(A)$ of a subset `A` in a `D`-regular graph `G`:
the fraction of ordered edges leaving `A` that land outside `A`. Returns `0` when `A = ∅` or
`D = 0`. -/
noncomputable def edgeExpansion (G : SimpleGraph V) (D : ℕ) (A : Finset V) : ℝ := by
  classical
  exact if A.card = 0 ∨ D = 0 then 0
    else (#((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ))

/-- Non-expansion $1 - \Phi_G(A)$: the fraction of ordered edges leaving `A` that stay inside `A`.
Equals `(#{(u, v) ∈ A ×ˢ A | G.Adj u v}) / (D * #A)` for nonempty `A` in a `D`-regular graph. -/
theorem one_sub_edgeExpansion_eq {G : SimpleGraph V} {D : ℕ} [DecidableRel G.Adj]
    (hreg : ∀ u : V, (Finset.univ.filter fun v ↦ G.Adj u v).card = D)
    (hD : 0 < D) {A : Finset V} (hA : A.Nonempty) :
    1 - edgeExpansion G D A =
      (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ)) := by
  classical
  have hA0 : A.card ≠ 0 := Finset.card_ne_zero.mpr hA
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  have hnot : ¬ (A.card = 0 ∨ D = 0) := by push Not; exact ⟨hA0, hD0⟩
  unfold edgeExpansion
  simp only [hnot, ↓reduceIte]
  have hpart : #((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) +
      #((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) = D * A.card := by
    have hdisj : Disjoint ((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2)
        ((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp1 hp2
      exact hp2.1.2 hp1.1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) ∪
        ((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) =
        (A ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_univ, and_true]
      tauto
    rw [hunion]
    have hcard : #((A ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2) =
        ∑ u ∈ A, #(Finset.univ.filter fun v ↦ G.Adj u v) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_filter]
    rw [hcard]
    have hreg' : ∀ u : V, (Finset.univ.filter fun v ↦ G.Adj u v).card = D := fun u ↦ by
      convert hreg u using 2
    simp_rw [hreg', Finset.sum_const, smul_eq_mul, mul_comm]
  have hpartR : (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) +
      (#((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) : ℝ) = (D : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hpart
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdenom : (D : ℝ) * (A.card : ℝ) ≠ 0 := ne_of_gt (mul_pos hDposR hAposR)
  have hmain : 1 - (#((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ)) =
      (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ)) := by
    field_simp
    linarith
  convert hmain using 2
  congr 3
  ext p
  simp only [Finset.mem_filter]

end EdgeExpansion

/-! ### 3. Up-Down Incidence Factorization and Exact Grassmann Spectral Bounds -/

section GrassmannSpectrum

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Down incidence operator `U_{k-1, k}` mapping functions on `k`-subspaces to functions on
`(k - 1)`-subspaces by summing over all `k`-subspaces containing `H`. -/
noncomputable def downOp [Finite F] {k : ℕ} (f : LinSubspace F V k → ℝ)
    (H : LinSubspace F V (k - 1)) : ℝ := by
  classical
  exact ∑ W : LinSubspace F V k with H.carrier ≤ W.carrier, f W

/-- Up incidence operator `U_{k-1, k}ᵀ` mapping functions on `(k - 1)`-subspaces to functions on
`k`-subspaces by summing over all `(k - 1)`-subspaces contained in `W`. -/
noncomputable def upOp [Finite F] {k : ℕ} (g : LinSubspace F V (k - 1) → ℝ)
    (W : LinSubspace F V k) : ℝ := by
  classical
  exact ∑ H : LinSubspace F V (k - 1) with H.carrier ≤ W.carrier, g H

/-- Explicit sum formula for `downOp` under any `DecidablePred`. -/
theorem downOp_eq_sum [Finite F] {k : ℕ} (f : LinSubspace F V k → ℝ)
    (H : LinSubspace F V (k - 1))
    [DecidablePred (fun W : LinSubspace F V k ↦ H.carrier ≤ W.carrier)] :
    downOp f H = ∑ W : LinSubspace F V k with H.carrier ≤ W.carrier, f W := by
  classical
  unfold downOp
  refine Finset.sum_congr (by ext W; simp) (fun _ _ ↦ rfl)

/-- Adjointness of `downOp` and `upOp`. -/
theorem sum_downOp_mul_eq [Finite F] {k : ℕ} (f : LinSubspace F V k → ℝ)
    (g : LinSubspace F V (k - 1) → ℝ) :
    ∑ H : LinSubspace F V (k - 1), downOp f H * g H =
      ∑ W : LinSubspace F V k, f W * upOp g W := by
  classical
  simp only [downOp, upOp, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  split_ifs <;> ring

/-- `downOp` preserves zero-sum functions (`f ⊥ 1 ⇒ downOp f ⊥ 1`). -/
theorem sum_downOp_eq_zero [Finite F] {k : ℕ} (hk : 1 ≤ k) {f : LinSubspace F V k → ℝ}
    (hf : ∑ W : LinSubspace F V k, f W = 0) :
    ∑ H : LinSubspace F V (k - 1), downOp f H = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h1 : ∑ H : LinSubspace F V (k - 1), downOp f H =
      ∑ W : LinSubspace F V k, f W * upOp (fun _ ↦ 1) W := by
    simpa using sum_downOp_mul_eq f (fun _ ↦ 1)
  rw [h1]
  have hup : ∀ W : LinSubspace F V k, upOp (fun _ ↦ (1 : ℝ)) W =
      (qNum (Fintype.card F) k : ℝ) := by
    intro W
    simp only [upOp, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_linSubspace_below_pred hk W
  simp_rw [hup, ← Finset.sum_mul, hf, zero_mul]

/-- Exact regularity of `grassmannGraph F V k (k - 1)`: every `k`-subspace has exactly
`q * [k]_q * [finrank F V - k]_q` neighbors (`1 ≤ k ≤ finrank F V`). -/
theorem grassmannGraph_pred_degree [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Module.finrank F V) (W : LinSubspace F V k)
    [DecidableRel (grassmannGraph F V k (k - 1)).Adj] :
    #(Finset.univ.filter fun W' : LinSubspace F V k ↦
        (grassmannGraph F V k (k - 1)).Adj W W') =
      Fintype.card F * qNum (Fintype.card F) k *
        qNum (Fintype.card F) (Module.finrank F V - k) := by
  classical
  let e : {W' : LinSubspace F V k // (grassmannGraph F V k (k - 1)).Adj W W'} ≃
      Σ (H : {H : LinSubspace F V (k - 1) // H.carrier ≤ W.carrier}),
        {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier ∧ W' ≠ W} :=
    { toFun := fun W' ↦
        ⟨⟨⟨W.carrier ⊓ W'.1.carrier, (grassmannGraph_pred_adj_iff hk W W'.1).mp W'.2⟩,
          inf_le_left⟩,
          ⟨W'.1, inf_le_right, W'.2.1.symm⟩⟩
      invFun := fun ⟨H, W'⟩ ↦
        ⟨W'.1, (grassmannGraph_pred_adj_iff hk W W'.1).mpr <| by
          have hle : H.1.carrier ≤ W.carrier ⊓ W'.1.carrier := le_inf H.2 W'.2.1
          have hge : k - 1 ≤ Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) :=
            H.1.finrank_eq.symm.trans_le (Submodule.finrank_mono hle)
          have hle_k : Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) ≤ k :=
            (Submodule.finrank_mono inf_le_left).trans_eq W.finrank_eq
          have hlt : Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) < k := by
            by_contra! hge'
            have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
              W.carrier ⊓ W'.1.carrier ≤ W.carrier) (by rw [W.finrank_eq]; omega)
            have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
              W.carrier ⊓ W'.1.carrier ≤ W'.1.carrier) (by rw [W'.1.finrank_eq]; omega)
            exact W'.2.2 (LinSubspace.ext (h2.symm.trans h1))
          omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨H, W'⟩ ↦ by
        have hinf : W.carrier ⊓ W'.1.carrier = H.1.carrier := by
          have hle : H.1.carrier ≤ W.carrier ⊓ W'.1.carrier := le_inf H.2 W'.2.1
          have hle_k : Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) ≤ k :=
            (Submodule.finrank_mono inf_le_left).trans_eq W.finrank_eq
          have hlt : Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) < k := by
            by_contra! hge'
            have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
              W.carrier ⊓ W'.1.carrier ≤ W.carrier) (by rw [W.finrank_eq]; omega)
            have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
              W.carrier ⊓ W'.1.carrier ≤ W'.1.carrier) (by rw [W'.1.finrank_eq]; omega)
            exact W'.2.2 (LinSubspace.ext (h2.symm.trans h1))
          have hge : k - 1 ≤ Module.finrank F ↥(W.carrier ⊓ W'.1.carrier) :=
            H.1.finrank_eq.symm.trans_le (Submodule.finrank_mono hle)
          exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [H.1.finrank_eq]; omega)).symm
        have hHeq : (⟨⟨W.carrier ⊓ W'.1.carrier, by rw [hinf]; exact H.1.finrank_eq⟩,
            inf_le_left⟩ : {H : LinSubspace F V (k - 1) // H.carrier ≤ W.carrier}) = H :=
          Subtype.ext (LinSubspace.ext hinf)
        refine Sigma.ext hHeq ?_
        have haux : ∀ (H' : {H : LinSubspace F V (k - 1) // H.carrier ≤ W.carrier}) (hH : H' = H)
            (hmem : H'.1.carrier ≤ W'.1.carrier),
            HEq (⟨W'.1, hmem, W'.2.2⟩ :
              {W'' : LinSubspace F V k // H'.1.carrier ≤ W''.carrier ∧ W'' ≠ W}) W' := by
          rintro H' rfl hmem
          exact heq_of_eq rfl
        exact haux _ hHeq inf_le_right }
  rw [show #(Finset.univ.filter fun W' : LinSubspace F V k ↦
      (grassmannGraph F V k (k - 1)).Adj W W') =
      Fintype.card {W' : LinSubspace F V k // (grassmannGraph F V k (k - 1)).Adj W W'} from
      (Fintype.card_subtype _).symm,
    Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ H : {H : LinSubspace F V (k - 1) // H.carrier ≤ W.carrier},
      Fintype.card {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier ∧ W' ≠ W} =
        Fintype.card F * qNum (Fintype.card F) (Module.finrank F V - k) := by
    intro H
    have htot : Fintype.card {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier} =
        qNum (Fintype.card F) (Module.finrank F V - (k - 1)) := by
      rw [Fintype.card_subtype]
      exact card_linSubspace_above_pred hk H.1
    have hsplit : Fintype.card {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier ∧ W' ≠ W} + 1 =
        Fintype.card {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier} := by
      let e' : {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier} ≃
          Option {W' : LinSubspace F V k // H.1.carrier ≤ W'.carrier ∧ W' ≠ W} :=
        { toFun := fun W' ↦ if h : W'.1 = W then none else some ⟨W'.1, W'.2, h⟩
          invFun := fun o ↦ match o with
            | none => ⟨W, H.2⟩
            | some W' => ⟨W'.1, W'.2.1⟩
          left_inv := fun W' ↦ by
            by_cases h : W'.1 = W
            · simp only [h, ↓reduceDIte]; exact Subtype.ext h.symm
            · simp [h]
          right_inv := fun o ↦ by
            cases o with
            | none => simp
            | some W' => simp [W'.2.2] }
      rw [Fintype.card_congr e', Fintype.card_option]
    rw [htot] at hsplit
    have hsub : Module.finrank F V - (k - 1) = (Module.finrank F V - k) + 1 := by omega
    rw [hsub, qNum_succ'] at hsplit
    omega
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype,
    card_linSubspace_below_pred hk W]
  ring

/-- **Up-down identity (down-then-up)**:
`∑ H, (downOp f H)^2 = [k]_q * ∑ W, (f W)^2 + ∑_{W₁ ~ W₂} f W₁ * f W₂`. -/
theorem sum_downOp_sq [Fintype F] {k : ℕ} (hk : 1 ≤ k) (f : LinSubspace F V k → ℝ)
    [DecidableRel (grassmannGraph F V k (k - 1)).Adj] :
    ∑ H : LinSubspace F V (k - 1), (downOp f H) ^ 2 =
      (qNum (Fintype.card F) k : ℝ) * (∑ W : LinSubspace F V k, (f W) ^ 2) +
        ∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
          if (grassmannGraph F V k (k - 1)).Adj W₁ W₂ then f W₁ * f W₂ else 0 := by
  classical
  have hexpand : ∑ H : LinSubspace F V (k - 1), (downOp f H) ^ 2 =
      ∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        (#(Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦
            H.carrier ≤ W₁.carrier ∧ H.carrier ≤ W₂.carrier) : ℝ) * (f W₁ * f W₂) := by
    simp only [sq, downOp, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W₂ _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    by_cases h1 : H.carrier ≤ W₁.carrier <;> by_cases h2 : H.carrier ≤ W₂.carrier <;>
      simp [h1, h2, mul_comm]
  rw [hexpand]
  have hcount : ∀ W₁ W₂ : LinSubspace F V k,
      (#(Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦
          H.carrier ≤ W₁.carrier ∧ H.carrier ≤ W₂.carrier) : ℝ) * (f W₁ * f W₂) =
        (if W₁ = W₂ then (qNum (Fintype.card F) k : ℝ) * (f W₁) ^ 2 else 0) +
          if (grassmannGraph F V k (k - 1)).Adj W₁ W₂ then f W₁ * f W₂ else 0 := by
    intro W₁ W₂
    by_cases heq : W₁ = W₂
    · subst heq
      have hnotadj : ¬ (grassmannGraph F V k (k - 1)).Adj W₁ W₁ :=
        (grassmannGraph F V k (k - 1)).loopless.irrefl W₁
      simp only [↓reduceIte, hnotadj, add_zero, sq]
      have hcard : #(Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦
          H.carrier ≤ W₁.carrier ∧ H.carrier ≤ W₁.carrier) = qNum (Fintype.card F) k := by
        simpa [and_self] using card_linSubspace_below_pred hk W₁
      rw [hcard]
    · simp only [heq, ↓reduceIte, zero_add]
      by_cases hadj : (grassmannGraph F V k (k - 1)).Adj W₁ W₂
      · simp only [hadj, ↓reduceIte]
        have hdim : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) = k - 1 :=
          (grassmannGraph_pred_adj_iff hk W₁ W₂).mp hadj
        have hsing : (Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦
            H.carrier ≤ W₁.carrier ∧ H.carrier ≤ W₂.carrier) =
            {⟨W₁.carrier ⊓ W₂.carrier, hdim⟩} := by
          ext H
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            exact LinSubspace.ext (Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2)
              (by rw [H.finrank_eq, hdim]))
          · rintro rfl; exact ⟨inf_le_left, inf_le_right⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one, one_mul]
      · simp only [hadj, ↓reduceIte]
        have hdim_lt : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) < k - 1 := by
          have hle : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) ≤ k :=
            (Submodule.finrank_mono inf_le_left).trans_eq W₁.finrank_eq
          have hne_k : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) ≠ k := fun h ↦ by
            have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
              W₁.carrier ⊓ W₂.carrier ≤ W₁.carrier) (h.trans W₁.finrank_eq.symm)
            have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
              W₁.carrier ⊓ W₂.carrier ≤ W₂.carrier) (h.trans W₂.finrank_eq.symm)
            exact heq (LinSubspace.ext (h1.symm.trans h2))
          have hne_pred : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) ≠ k - 1 := fun h ↦
            hadj ((grassmannGraph_pred_adj_iff hk W₁ W₂).mpr h)
          omega
        have hempty : (Finset.univ.filter fun H : LinSubspace F V (k - 1) ↦
            H.carrier ≤ W₁.carrier ∧ H.carrier ≤ W₂.carrier) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro H _ ⟨h1, h2⟩
          have hge : k - 1 ≤ Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) :=
            H.finrank_eq.symm.trans_le (Submodule.finrank_mono (le_inf h1 h2))
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  simp_rw [hcount, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- **Up-down identity (up-then-down)** for `2 ≤ k`:
`∑ W, (upOp g W)^2 = [n - k + 1]_q * ∑ H, (g H)^2 + ∑_{H₁ ~ H₂} g H₁ * g H₂`. -/
theorem sum_upOp_sq [Fintype F] {k : ℕ} (hk : 2 ≤ k) (g : LinSubspace F V (k - 1) → ℝ)
    [DecidableRel (grassmannGraph F V (k - 1) (k - 2)).Adj] :
    ∑ W : LinSubspace F V k, (upOp g W) ^ 2 =
      (qNum (Fintype.card F) (Module.finrank F V - (k - 1)) : ℝ) *
          (∑ H : LinSubspace F V (k - 1), (g H) ^ 2) +
        ∑ H₁ : LinSubspace F V (k - 1), ∑ H₂ : LinSubspace F V (k - 1),
          if (grassmannGraph F V (k - 1) (k - 2)).Adj H₁ H₂ then g H₁ * g H₂ else 0 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hexpand : ∑ W : LinSubspace F V k, (upOp g W) ^ 2 =
      ∑ H₁ : LinSubspace F V (k - 1), ∑ H₂ : LinSubspace F V (k - 1),
        (#(Finset.univ.filter fun W : LinSubspace F V k ↦
            H₁.carrier ≤ W.carrier ∧ H₂.carrier ≤ W.carrier) : ℝ) * (g H₁ * g H₂) := by
    simp only [sq, upOp, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases h1 : H₁.carrier ≤ W.carrier <;> by_cases h2 : H₂.carrier ≤ W.carrier <;>
      simp [h1, h2, mul_comm]
  rw [hexpand]
  have hcount : ∀ H₁ H₂ : LinSubspace F V (k - 1),
      (#(Finset.univ.filter fun W : LinSubspace F V k ↦
          H₁.carrier ≤ W.carrier ∧ H₂.carrier ≤ W.carrier) : ℝ) * (g H₁ * g H₂) =
        (if H₁ = H₂ then (qNum (Fintype.card F) (Module.finrank F V - (k - 1)) : ℝ) * (g H₁) ^ 2
          else 0) +
          if (grassmannGraph F V (k - 1) (k - 2)).Adj H₁ H₂ then g H₁ * g H₂ else 0 := by
    intro H₁ H₂
    by_cases heq : H₁ = H₂
    · subst heq
      have hnotadj : ¬ (grassmannGraph F V (k - 1) (k - 2)).Adj H₁ H₁ :=
        (grassmannGraph F V (k - 1) (k - 2)).loopless.irrefl H₁
      simp only [↓reduceIte, hnotadj, add_zero, sq]
      have hcard : #(Finset.univ.filter fun W : LinSubspace F V k ↦
          H₁.carrier ≤ W.carrier ∧ H₁.carrier ≤ W.carrier) =
          qNum (Fintype.card F) (Module.finrank F V - (k - 1)) := by
        simpa [and_self] using card_linSubspace_above_pred hk1 H₁
      rw [hcard]
    · simp only [heq, ↓reduceIte, zero_add]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq H₁.carrier H₂.carrier
      rw [H₁.finrank_eq, H₂.finrank_eq] at hmod
      by_cases hadj : (grassmannGraph F V (k - 1) (k - 2)).Adj H₁ H₂
      · simp only [hadj, ↓reduceIte]
        have hdim_inf : Module.finrank F ↥(H₁.carrier ⊓ H₂.carrier) = k - 2 := hadj.2
        have hdim_sup : Module.finrank F ↥(H₁.carrier ⊔ H₂.carrier) = k := by omega
        have hsing : (Finset.univ.filter fun W : LinSubspace F V k ↦
            H₁.carrier ≤ W.carrier ∧ H₂.carrier ≤ W.carrier) =
            {⟨H₁.carrier ⊔ H₂.carrier, hdim_sup⟩} := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro ⟨h1, h2⟩
            exact LinSubspace.ext (Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2)
              (by rw [hdim_sup, W.finrank_eq])).symm
          · rintro rfl; exact ⟨le_sup_left, le_sup_right⟩
        rw [hsing, Finset.card_singleton, Nat.cast_one, one_mul]
      · simp only [hadj, ↓reduceIte]
        have hdim_inf_lt : Module.finrank F ↥(H₁.carrier ⊓ H₂.carrier) < k - 2 := by
          have hle : Module.finrank F ↥(H₁.carrier ⊓ H₂.carrier) ≤ k - 1 :=
            (Submodule.finrank_mono inf_le_left).trans_eq H₁.finrank_eq
          have hne_top : Module.finrank F ↥(H₁.carrier ⊓ H₂.carrier) ≠ k - 1 := fun h ↦ by
            have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
              H₁.carrier ⊓ H₂.carrier ≤ H₁.carrier) (h.trans H₁.finrank_eq.symm)
            have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
              H₁.carrier ⊓ H₂.carrier ≤ H₂.carrier) (h.trans H₂.finrank_eq.symm)
            exact heq (LinSubspace.ext (h1.symm.trans h2))
          have hne_adj : Module.finrank F ↥(H₁.carrier ⊓ H₂.carrier) ≠ k - 2 := fun h ↦
            hadj ⟨heq, h⟩
          omega
        have hdim_sup_gt : k < Module.finrank F ↥(H₁.carrier ⊔ H₂.carrier) := by omega
        have hempty : (Finset.univ.filter fun W : LinSubspace F V k ↦
            H₁.carrier ≤ W.carrier ∧ H₂.carrier ≤ W.carrier) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro W _ ⟨h1, h2⟩
          have hle := (Submodule.finrank_mono (sup_le h1 h2)).trans_eq W.finrank_eq
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  simp_rw [hcount, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

/-- Second largest unnormalized eigenvalue $\theta_1(q, n, k) = q^2 [k-1]_q [n-k-1]_q - 1$ of
$\mathrm{Gras}(k, k - 1)$ in $\mathbb{F}_q^n$. -/
def grassmannTheta1 (q n k : ℕ) : ℝ :=
  (q : ℝ) ^ 2 * (qNum q (k - 1) : ℝ) * (qNum q (n - k - 1) : ℝ) - 1

/-- Key telescoping identity:
`grassmannTheta1 q n k + [k]_q = q * [k - 1]_q * [n - k]_q` (for `1 ≤ k < n`). -/
theorem grassmannTheta1_add_qNum {q n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    grassmannTheta1 q n k + (qNum q k : ℝ) =
      (q : ℝ) * (qNum q (k - 1) : ℝ) * (qNum q (n - k) : ℝ) := by
  unfold grassmannTheta1
  have hk_eq : qNum q k = 1 + q * qNum q (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, qNum_succ']
  have hnk_eq : qNum q (n - k) = 1 + q * qNum q (n - k - 1) := by
    have h2 : n - k = (n - k - 1) + 1 := by omega
    conv_lhs => rw [h2, qNum_succ']
  rw [hk_eq, hnk_eq]
  push_cast
  ring

/-- Key induction step identity:
`grassmannTheta1 q n (k - 1) + [n - (k - 1)]_q = grassmannTheta1 q n k + [k]_q`
(for `2 ≤ k < n`). -/
theorem grassmannTheta1_step {q n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    grassmannTheta1 q n (k - 1) + (qNum q (n - (k - 1)) : ℝ) =
      grassmannTheta1 q n k + (qNum q k : ℝ) := by
  rw [grassmannTheta1_add_qNum (by omega) hkn]
  unfold grassmannTheta1
  have h1 : k - 1 = (k - 2) + 1 := by omega
  have h2 : n - (k - 1) = (n - k) + 1 := by omega
  have h3 : n - (k - 1) - 1 = n - k := by omega
  have h4 : k - 1 - 1 = k - 2 := by omega
  rw [h3, h4]
  conv_lhs => rw [h2, qNum_succ']
  conv_rhs => rw [h1, qNum_succ']
  push_cast
  ring

/-- **Exact Rayleigh-quotient spectral bounds for the Grassmann graph $\mathrm{Gras}(k, k - 1)$**:
for every `1 ≤ k < finrank F V` and every zero-sum function `f : LinSubspace F V k → ℝ`,
`-[k]_q * ∑ f^2 ≤ ∑_{W₁ ~ W₂} f W₁ * f W₂ ≤ θ₁(q, n, k) * ∑ f^2`. -/
theorem grassmann_rayleigh_bounds [Fintype F] {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank F V)
    (f : LinSubspace F V k → ℝ) (hf : ∑ W : LinSubspace F V k, f W = 0)
    [DecidableRel (grassmannGraph F V k (k - 1)).Adj] :
    (-(qNum (Fintype.card F) k : ℝ)) * (∑ W : LinSubspace F V k, (f W) ^ 2) ≤
      (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if (grassmannGraph F V k (k - 1)).Adj W₁ W₂ then f W₁ * f W₂ else 0) ∧
    (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if (grassmannGraph F V k (k - 1)).Adj W₁ W₂ then f W₁ * f W₂ else 0) ≤
      grassmannTheta1 (Fintype.card F) (Module.finrank F V) k *
        (∑ W : LinSubspace F V k, (f W) ^ 2) := by
  classical
  have hlower : ∀ {m : ℕ} (hm : 1 ≤ m) (h : LinSubspace F V m → ℝ),
      (-(qNum (Fintype.card F) m : ℝ)) * (∑ W : LinSubspace F V m, (h W) ^ 2) ≤
        ∑ W₁ : LinSubspace F V m, ∑ W₂ : LinSubspace F V m,
          if (grassmannGraph F V m (m - 1)).Adj W₁ W₂ then h W₁ * h W₂ else 0 := by
    intro m hm h
    have hsq := sum_downOp_sq (F := F) (V := V) hm h
    have hnn : 0 ≤ ∑ H : LinSubspace F V (m - 1), (downOp h H) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hupper : ∀ m, 1 ≤ m → m < Module.finrank F V →
      ∀ h : LinSubspace F V m → ℝ, ∑ W : LinSubspace F V m, h W = 0 →
        (∑ W₁ : LinSubspace F V m, ∑ W₂ : LinSubspace F V m,
          if (grassmannGraph F V m (m - 1)).Adj W₁ W₂ then h W₁ * h W₂ else 0) ≤
        grassmannTheta1 (Fintype.card F) (Module.finrank F V) m *
          (∑ W : LinSubspace F V m, (h W) ^ 2) := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro hm1 hmn h hh
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have htheta : grassmannTheta1 (Fintype.card F) (Module.finrank F V) 1 = -1 := by
          simp [grassmannTheta1]
        rw [htheta]
        have hadj_ne : ∀ W₁ W₂ : LinSubspace F V 1,
            (grassmannGraph F V 1 0).Adj W₁ W₂ ↔ W₁ ≠ W₂ := fun W₁ W₂ ↦ by
          rw [grassmannGraph_adj]
          refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
          have hle : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) ≤ 1 :=
            (Submodule.finrank_mono inf_le_left).trans_eq W₁.finrank_eq
          have hne1 : Module.finrank F ↥(W₁.carrier ⊓ W₂.carrier) ≠ 1 := fun hdim ↦ by
            have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left :
              W₁.carrier ⊓ W₂.carrier ≤ W₁.carrier) (hdim.trans W₁.finrank_eq.symm)
            have h2 := Submodule.eq_of_le_of_finrank_eq (inf_le_right :
              W₁.carrier ⊓ W₂.carrier ≤ W₂.carrier) (hdim.trans W₂.finrank_eq.symm)
            exact hne (LinSubspace.ext (h1.symm.trans h2))
          omega
        have hsum_all : (∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1, h W₁ * h W₂) =
            (∑ W : LinSubspace F V 1, (h W) ^ 2) +
              ∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1,
                if (grassmannGraph F V 1 0).Adj W₁ W₂ then h W₁ * h W₂ else 0 := by
          have hsplit : ∀ W₁ W₂ : LinSubspace F V 1, h W₁ * h W₂ =
              (if W₁ = W₂ then (h W₁) ^ 2 else 0) +
                if (grassmannGraph F V 1 0).Adj W₁ W₂ then h W₁ * h W₂ else 0 := fun W₁ W₂ ↦ by
            rw [hadj_ne]
            by_cases heq : W₁ = W₂ <;> simp [heq, sq]
          calc
            ∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1, h W₁ * h W₂
                = ∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1,
                    ((if W₁ = W₂ then (h W₁) ^ 2 else 0) +
                      if (grassmannGraph F V 1 0).Adj W₁ W₂ then h W₁ * h W₂ else 0) :=
                  Finset.sum_congr rfl fun W₁ _ ↦ Finset.sum_congr rfl fun W₂ _ ↦ hsplit W₁ W₂
            _ = (∑ W : LinSubspace F V 1, (h W) ^ 2) +
                  ∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1,
                    if (grassmannGraph F V 1 0).Adj W₁ W₂ then h W₁ * h W₂ else 0 := by
                  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hzero : (∑ W₁ : LinSubspace F V 1, ∑ W₂ : LinSubspace F V 1, h W₁ * h W₂) = 0 := by
          rw [← Finset.sum_mul_sum, hh, mul_zero]
        linarith
      · have hk2 : 2 ≤ m + 1 := by omega
        set g : LinSubspace F V m → ℝ := downOp h
        have hg0 : ∑ H : LinSubspace F V m, g H = 0 := sum_downOp_eq_zero hm1 hh
        have hih := ih hmpos (by omega) g hg0
        have hup_sq := sum_upOp_sq (F := F) (V := V) hk2 g
        simp only [Nat.add_sub_cancel] at hup_sq
        have hsub2 : m + 1 - 2 = m - 1 := by omega
        rw [hsub2] at hup_sq
        change ∑ W : LinSubspace F V (m + 1), (upOp g W) ^ 2 =
            (qNum (Fintype.card F) (Module.finrank F V - m) : ℝ) *
              ∑ H : LinSubspace F V m, (g H) ^ 2 +
            ∑ H₁ : LinSubspace F V m, ∑ H₂ : LinSubspace F V m,
              if (grassmannGraph F V m (m - 1)).Adj H₁ H₂ then g H₁ * g H₂ else 0 at hup_sq
        set C : ℝ := grassmannTheta1 (Fintype.card F) (Module.finrank F V) m +
            (qNum (Fintype.card F) (Module.finrank F V - m) : ℝ)
        have hup_le : ∑ W : LinSubspace F V (m + 1), (upOp g W) ^ 2 ≤
            C * ∑ H : LinSubspace F V m, (g H) ^ 2 := by
          linarith
        have hadj_ip : ∑ H : LinSubspace F V m, (g H) ^ 2 =
            ∑ W : LinSubspace F V (m + 1), h W * upOp g W := by
          simpa [g, sq] using sum_downOp_mul_eq h g
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (upOp g)
        rw [← hadj_ip] at hcs
        have hg_nn : 0 ≤ ∑ H : LinSubspace F V m, (g H) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hh_nn : 0 ≤ ∑ W : LinSubspace F V (m + 1), (h W) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hg_le : ∑ H : LinSubspace F V m, (g H) ^ 2 ≤
            C * ∑ W : LinSubspace F V (m + 1), (h W) ^ 2 := by
          by_cases hgzero : ∑ H : LinSubspace F V m, (g H) ^ 2 = 0
          · rw [hgzero]
            have hC_nn : 0 ≤ C := by
              have hstep := grassmannTheta1_step (q := Fintype.card F) (n := Module.finrank F V)
                (k := m + 1) hk2 hmn
              simp only [Nat.add_sub_cancel] at hstep
              dsimp only [C]
              rw [hstep, grassmannTheta1_add_qNum hm1 hmn]
              positivity
            exact mul_nonneg hC_nn hh_nn
          · have hg_pos : 0 < ∑ H : LinSubspace F V m, (g H) ^ 2 :=
              lt_of_le_of_ne hg_nn (Ne.symm hgzero)
            have hprod : (∑ H : LinSubspace F V m, (g H) ^ 2) ^ 2 ≤
                (∑ W : LinSubspace F V (m + 1), (h W) ^ 2) *
                  (C * ∑ H : LinSubspace F V m, (g H) ^ 2) :=
              hcs.trans (mul_le_mul_of_nonneg_left hup_le hh_nn)
            nlinarith
        have hdown := sum_downOp_sq (F := F) (V := V) hm1 h
        simp only [Nat.add_sub_cancel] at hdown
        change ∑ H : LinSubspace F V m, (g H) ^ 2 =
            (qNum (Fintype.card F) (m + 1) : ℝ) * ∑ W : LinSubspace F V (m + 1), (h W) ^ 2 +
            ∑ W₁ : LinSubspace F V (m + 1), ∑ W₂ : LinSubspace F V (m + 1),
              if (grassmannGraph F V (m + 1) m).Adj W₁ W₂ then h W₁ * h W₂ else 0 at hdown
        have hstep := grassmannTheta1_step (q := Fintype.card F) (n := Module.finrank F V)
          (k := m + 1) hk2 hmn
        simp only [Nat.add_sub_cancel] at hstep
        have hC_eq : C = grassmannTheta1 (Fintype.card F) (Module.finrank F V) (m + 1) +
            (qNum (Fintype.card F) (m + 1) : ℝ) := hstep
        rw [hC_eq] at hg_le
        simp only [Nat.add_sub_cancel]
        linarith
  exact ⟨by convert hlower hk f, by convert hupper k hk hkn f hf⟩

/-- **Single-step inclusion operator contraction**:
for `1 ≤ k < finrank F V` and any zero-sum function `f : LinSubspace F V k → ℝ`,
`∑ H, (downOp f H)^2 ≤ (q * [k - 1]_q * [n - k]_q) * ∑ W, (f W)^2`. -/
theorem grassmann_downOp_sq_le [Fintype F] {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank F V)
    (f : LinSubspace F V k → ℝ) (hf : ∑ W : LinSubspace F V k, f W = 0) :
    ∑ H : LinSubspace F V (k - 1), (downOp f H) ^ 2 ≤
      ((Fintype.card F : ℝ) * (qNum (Fintype.card F) (k - 1) : ℝ) *
        (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ)) *
        ∑ W : LinSubspace F V k, (f W) ^ 2 := by
  classical
  have h1 := sum_downOp_sq (F := F) (V := V) hk f
  have h2 := (grassmann_rayleigh_bounds hk hkn f hf).2
  have h3 := grassmannTheta1_add_qNum (q := Fintype.card F) (n := Module.finrank F V) hk hkn
  have h3' := congrArg (· * ∑ W : LinSubspace F V k, (f W) ^ 2) h3
  rw [add_mul] at h3'
  linarith

/-- Normalized upper eigenvalue bound: `θ₁(q, n, k) / (q * [k]_q * [n - k]_q) ≤ 1 / q`. -/
theorem grassmannTheta1_div_degree_le {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    grassmannTheta1 q n k / ((q : ℝ) * (qNum q k : ℝ) * (qNum q (n - k) : ℝ)) ≤ 1 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hkpos : (0 : ℝ) < (qNum q k : ℝ) := by exact_mod_cast qNum_pos hk
  have hnkpos : (0 : ℝ) < (qNum q (n - k) : ℝ) := by exact_mod_cast qNum_pos (by omega : 1 ≤ n - k)
  rw [div_le_div_iff₀ (by positivity) hqpos]
  unfold grassmannTheta1
  have hk_eq : qNum q k = 1 + q * qNum q (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, qNum_succ']
  have hnk_eq : qNum q (n - k) = 1 + q * qNum q (n - k - 1) := by
    have h2 : n - k = (n - k - 1) + 1 := by omega
    conv_lhs => rw [h2, qNum_succ']
  rw [hk_eq, hnk_eq]
  push_cast
  have hnn1 : (0 : ℝ) ≤ (qNum q (k - 1) : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ (qNum q (n - k - 1) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Grassmann Graph Expansion Lemma** (repaired Lemma `lm: expansion`, `main4.tex:347-353`):
for `1 ≤ k < finrank F V` and any nonempty set `A` of `k`-dimensional linear subspaces of `V`
with density `μ(A) = #A / #LinSubspace F V k`, the edge expansion `Φ(A)` in
`grassmannGraph F V k (k - 1)` satisfies
`μ(A) - 1 / (q * [n - k]_q) ≤ 1 - Φ(A) ≤ μ(A) + 1 / q`. -/
theorem grassmann_expansion [Fintype F] {k : ℕ} (hk : 1 ≤ k) (hkn : k < Module.finrank F V)
    (A : Finset (LinSubspace F V k)) (hA : A.Nonempty) :
    let D := Fintype.card F * qNum (Fintype.card F) k *
      qNum (Fintype.card F) (Module.finrank F V - k)
    let μ : ℝ := (A.card : ℝ) / (Fintype.card (LinSubspace F V k) : ℝ)
    μ - 1 / ((Fintype.card F : ℝ) * (qNum (Fintype.card F) (Module.finrank F V - k) : ℝ)) ≤
      1 - edgeExpansion (grassmannGraph F V k (k - 1)) D A ∧
    1 - edgeExpansion (grassmannGraph F V k (k - 1)) D A ≤
      μ + 1 / (Fintype.card F : ℝ) := by
  classical
  set G := grassmannGraph F V k (k - 1)
  set q := Fintype.card F
  set n := Module.finrank F V
  set N := Fintype.card (LinSubspace F V k)
  set D := q * qNum q k * qNum q (n - k)
  set μ : ℝ := (A.card : ℝ) / (N : ℝ)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hNpos : 0 < N := card_linSubspace_pos (by omega)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos hk)) (qNum_pos (by omega))
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hreg : ∀ W : LinSubspace F V k, (Finset.univ.filter fun W' ↦ G.Adj W W').card = D :=
    fun W ↦ grassmannGraph_pred_degree hk (by omega) W
  dsimp only
  rw [one_sub_edgeExpansion_eq hreg hDpos hA]
  let f : LinSubspace F V k → ℝ := fun W ↦ (if W ∈ A then (1 : ℝ) else 0) - μ
  have hf0 : ∑ W : LinSubspace F V k, f W = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, μ]
    have hfilt : (Finset.univ.filter fun W : LinSubspace F V k ↦ W ∈ A) = A := by
      ext W; simp
    rw [hfilt]
    field_simp
    ring
  have hf_sq : ∑ W : LinSubspace F V k, (f W) ^ 2 = (A.card : ℝ) * (1 - μ) := by
    have hsq : ∀ W : LinSubspace F V k, (f W) ^ 2 =
        (if W ∈ A then (1 : ℝ) else 0) * (1 - 2 * μ) + μ ^ 2 := fun W ↦ by
      by_cases hW : W ∈ A
      · simp [f, hW]; ring
      · simp [f, hW]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun W : LinSubspace F V k ↦ W ∈ A) = A := by
      ext W; simp
    rw [hfilt]
    have hμN : (N : ℝ) * μ = (A.card : ℝ) := by dsimp only [μ]; field_simp
    calc
      (A.card : ℝ) * (1 - 2 * μ) + (N : ℝ) * μ ^ 2
          = (A.card : ℝ) * (1 - 2 * μ) + ((N : ℝ) * μ) * μ := by ring
      _ = (A.card : ℝ) * (1 - 2 * μ) + (A.card : ℝ) * μ := by rw [hμN]
      _ = (A.card : ℝ) * (1 - μ) := by ring
  have hquad : ∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        (if G.Adj W₁ W₂ then f W₁ * f W₂ else 0) =
      (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - (D : ℝ) * (A.card : ℝ) * μ := by
    have hexp : ∀ W₁ W₂, (if G.Adj W₁ W₂ then f W₁ * f W₂ else 0) =
        (if G.Adj W₁ W₂ then (if W₁ ∈ A then (1 : ℝ) else 0) * (if W₂ ∈ A then (1 : ℝ) else 0)
          else 0) -
        μ * (if G.Adj W₁ W₂ then (if W₁ ∈ A then (1 : ℝ) else 0) else 0) -
        μ * (if G.Adj W₁ W₂ then (if W₂ ∈ A then (1 : ℝ) else 0) else 0) +
        μ ^ 2 * (if G.Adj W₁ W₂ then (1 : ℝ) else 0) := fun W₁ W₂ ↦ by
      by_cases h : G.Adj W₁ W₂
      · simp only [h, ↓reduceIte, f]
        by_cases h1 : W₁ ∈ A <;> by_cases h2 : W₂ ∈ A <;> simp only [h1, h2, ↓reduceIte] <;> ring
      · simp [h]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hT1 : (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if G.Adj W₁ W₂ then (if W₁ ∈ A then (1 : ℝ) else 0) * (if W₂ ∈ A then (1 : ℝ) else 0)
          else 0) = (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun W₁ hW₁ ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun W₂ hW₂ ↦ by
            by_cases h : G.Adj W₁ W₂ <;> simp [h, hW₁, hW₂]
        · intro W₂ _ hW₂; simp [hW₂]
      · intro W₁ _ hW₁; simp [hW₁]
    have hT2 : (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if G.Adj W₁ W₂ then (if W₁ ∈ A then (1 : ℝ) else 0) else 0) =
        (D : ℝ) * (A.card : ℝ) := by
      have hinner : ∀ W₁ : LinSubspace F V k,
          (∑ W₂ : LinSubspace F V k, if G.Adj W₁ W₂ then (if W₁ ∈ A then (1 : ℝ) else 0) else 0) =
            if W₁ ∈ A then (D : ℝ) else 0 := fun W₁ ↦ by
        by_cases hW₁ : W₁ ∈ A
        · simp only [hW₁, ↓reduceIte, Finset.sum_boole]
          exact_mod_cast hreg W₁
        · simp [hW₁]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    have hT3 : (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if G.Adj W₁ W₂ then (if W₂ ∈ A then (1 : ℝ) else 0) else 0) =
        (D : ℝ) * (A.card : ℝ) := by
      rw [Finset.sum_comm]
      have hsymm : ∀ W₂ W₁ : LinSubspace F V k, G.Adj W₁ W₂ ↔ G.Adj W₂ W₁ :=
        fun W₂ W₁ ↦ G.adj_comm W₁ W₂
      simp_rw [hsymm]
      exact hT2
    have hT4 : (∑ W₁ : LinSubspace F V k, ∑ W₂ : LinSubspace F V k,
        if G.Adj W₁ W₂ then (1 : ℝ) else 0) = (D : ℝ) * (N : ℝ) := by
      have hinner : ∀ W₁ : LinSubspace F V k,
          (∑ W₂ : LinSubspace F V k, if G.Adj W₁ W₂ then (1 : ℝ) else 0) = (D : ℝ) := fun W₁ ↦ by
        simp only [Finset.sum_boole]
        exact_mod_cast hreg W₁
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      rfl
    rw [hT1, hT2, hT3, hT4]
    have hμN : (N : ℝ) * μ = (A.card : ℝ) := by dsimp only [μ]; field_simp
    calc
      (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - μ * ((D : ℝ) * (A.card : ℝ)) -
          μ * ((D : ℝ) * (A.card : ℝ)) + μ ^ 2 * ((D : ℝ) * (N : ℝ))
          = (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - 2 * (D : ℝ) * (A.card : ℝ) * μ +
              (D : ℝ) * ((N : ℝ) * μ) * μ := by ring
      _ = (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - 2 * (D : ℝ) * (A.card : ℝ) * μ +
              (D : ℝ) * (A.card : ℝ) * μ := by rw [hμN]
      _ = (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - (D : ℝ) * (A.card : ℝ) * μ := by ring
  obtain ⟨hlo, hhi⟩ := grassmann_rayleigh_bounds hk hkn f hf0
  rw [hquad, hf_sq] at hlo hhi
  have h1subμ_nn : 0 ≤ 1 - μ := by
    have hle : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.card_le_univ A
    dsimp only [μ]; rw [sub_nonneg, div_le_one hNposR]; exact hle
  have h1subμ_le : 1 - μ ≤ 1 := by
    have hμnn : 0 ≤ μ := by positivity
    linarith
  have hD_cast : (D : ℝ) = (q : ℝ) * (qNum q k : ℝ) * (qNum q (n - k) : ℝ) := by
    dsimp only [D]; push_cast; ring
  constructor
  · rw [sub_le_iff_le_add]
    have hstep1 : μ - (qNum q k : ℝ) / (D : ℝ) * (1 - μ) ≤
        (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hlo' : -((qNum q k : ℝ) * ((A.card : ℝ) * (1 - μ))) ≤
          (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) - (D : ℝ) * (A.card : ℝ) * μ := by
        linarith
      have hmul : (μ - (qNum q k : ℝ) / (D : ℝ) * (1 - μ)) * ((D : ℝ) * (A.card : ℝ)) =
          (D : ℝ) * (A.card : ℝ) * μ - (qNum q k : ℝ) * ((A.card : ℝ) * (1 - μ)) := by
        field_simp
      linarith
    have hfrac : (qNum q k : ℝ) / (D : ℝ) = 1 / ((q : ℝ) * (qNum q (n - k) : ℝ)) := by
      rw [hD_cast]
      have hkpos : (qNum q k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (qNum_pos hk)
      field_simp
    have hstep2 : (qNum q k : ℝ) / (D : ℝ) * (1 - μ) ≤ 1 / ((q : ℝ) * (qNum q (n - k) : ℝ)) := by
      rw [hfrac]
      exact mul_le_of_le_one_right (by positivity) h1subμ_le
    linarith
  · have hstep1 : (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) / ((D : ℝ) * (A.card : ℝ)) ≤
        μ + (grassmannTheta1 q n k / (D : ℝ)) * (1 - μ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (μ + grassmannTheta1 q n k / (D : ℝ) * (1 - μ)) * ((D : ℝ) * (A.card : ℝ)) =
          (D : ℝ) * (A.card : ℝ) * μ + grassmannTheta1 q n k * ((A.card : ℝ) * (1 - μ)) := by
        field_simp
      linarith
    have hth : grassmannTheta1 q n k / (D : ℝ) ≤ 1 / (q : ℝ) := by
      rw [hD_cast]
      exact grassmannTheta1_div_degree_le hq hk hkn
    have hstep2 : grassmannTheta1 q n k / (D : ℝ) * (1 - μ) ≤ 1 / (q : ℝ) := by
      calc
        grassmannTheta1 q n k / (D : ℝ) * (1 - μ)
            ≤ (1 / (q : ℝ)) * (1 - μ) := mul_le_mul_of_nonneg_right hth h1subμ_nn
        _ ≤ (1 / (q : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1subμ_le (by positivity)
        _ = 1 / (q : ℝ) := mul_one _
    linarith

/-! ### 4. Counterexample to the Literal Lower Bound of Lemma `lm: expansion` -/

/-- A concrete $2$-spread of size $10$ in $\mathbb{F}_3^4$:
$W_\infty = \mathrm{span}\{e_0, e_1\}$ and $W_{u, v} = \mathrm{span}\{(u, v, 1, 0), (-v, u, 0, 1)\}$
for $(u, v) \in \mathbb{F}_3^2$. -/
private def spreadSubspaceZMod3 (idx : Option (ZMod 3 × ZMod 3)) :
    Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  match idx with
  | none => Submodule.span (ZMod 3) {![1, 0, 0, 0], ![0, 1, 0, 0]}
  | some (u, v) => Submodule.span (ZMod 3) {![u, v, 1, 0], ![-v, u, 0, 1]}

private lemma mem_spreadSubspaceZMod3_iff (idx : Option (ZMod 3 × ZMod 3)) (x : Fin 4 → ZMod 3) :
    x ∈ spreadSubspaceZMod3 idx ↔
      match idx with
      | none => x 2 = 0 ∧ x 3 = 0
      | some (u, v) => x 0 = u * x 2 - v * x 3 ∧ x 1 = v * x 2 + u * x 3 := by
  cases idx with
  | none =>
    simp only [spreadSubspaceZMod3, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp
    · rintro ⟨h2, h3⟩
      refine ⟨x 0, x 1, ?_⟩
      ext i; fin_cases i <;> simp [h2, h3]
  | some uv =>
    rcases uv with ⟨u, v⟩
    simp only [spreadSubspaceZMod3, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp; constructor <;> ring
    · rintro ⟨h0, h1⟩
      refine ⟨x 2, x 3, ?_⟩
      ext i
      fin_cases i
      · simp [h0]; ring
      · simp [h1]; ring
      · simp
      · simp

private lemma finrank_spreadSubspaceZMod3 (idx : Option (ZMod 3 × ZMod 3)) :
    Module.finrank (ZMod 3) (spreadSubspaceZMod3 idx) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (spreadSubspaceZMod3 idx) = 9 := by
    let e : (ZMod 3 × ZMod 3) ≃ spreadSubspaceZMod3 idx :=
      match idx with
      | none =>
        { toFun := fun ⟨a, b⟩ ↦
            ⟨![a, b, 0, 0], (mem_spreadSubspaceZMod3_iff none _).mpr ⟨rfl, rfl⟩⟩
          invFun := fun x ↦ (x.1 0, x.1 1)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun x ↦ Subtype.ext <| by
            have hx := (mem_spreadSubspaceZMod3_iff none x.1).mp x.2
            ext i; fin_cases i <;> simp [hx.1, hx.2] }
      | some (u, v) =>
        { toFun := fun ⟨c, d⟩ ↦
            ⟨![u * c - v * d, v * c + u * d, c, d],
              (mem_spreadSubspaceZMod3_iff (some (u, v)) _).mpr ⟨rfl, rfl⟩⟩
          invFun := fun x ↦ (x.1 2, x.1 3)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun x ↦ Subtype.ext <| by
            have hx := (mem_spreadSubspaceZMod3_iff (some (u, v)) x.1).mp x.2
            ext i; fin_cases i <;> simp [hx.1, hx.2] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := spreadSubspaceZMod3 idx)
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card] at hpow
  have hlt : Module.finrank (ZMod 3) (spreadSubspaceZMod3 idx) < 3 := by
    by_contra! hge
    have h27 : 27 ≤ 3 ^ Module.finrank (ZMod 3) (spreadSubspaceZMod3 idx) :=
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hge
    omega
  interval_cases h : Module.finrank (ZMod 3) (spreadSubspaceZMod3 idx) <;> simp_all

private lemma zmod3_sum_sq_ne_zero (a b : ZMod 3) (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 := by
  decide +revert

private lemma spreadSubspaceZMod3_inf_eq_bot {i j : Option (ZMod 3 × ZMod 3)} (hij : i ≠ j) :
    spreadSubspaceZMod3 i ⊓ spreadSubspaceZMod3 j = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, mem_spreadSubspaceZMod3_iff]
  constructor
  · intro ⟨hi, hj⟩
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some uv =>
        rcases uv with ⟨u, v⟩
        ext k; fin_cases k <;> simp [hi.1, hi.2, hj.1, hj.2]
    | some uv₁ =>
      cases j with
      | none =>
        rcases uv₁ with ⟨u, v⟩
        ext k; fin_cases k <;> simp [hi.1, hi.2, hj.1, hj.2]
      | some uv₂ =>
        rcases uv₁ with ⟨u₁, v₁⟩
        rcases uv₂ with ⟨u₂, v₂⟩
        dsimp only at hi hj
        have hne : u₁ - u₂ ≠ 0 ∨ v₁ - v₂ ≠ 0 := by
          by_contra! h
          exact hij (by simp [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2])
        have hdu : (u₁ - u₂) * x 2 - (v₁ - v₂) * x 3 = 0 := by linear_combination hj.1 - hi.1
        have hdv : (v₁ - v₂) * x 2 + (u₁ - u₂) * x 3 = 0 := by linear_combination hj.2 - hi.2
        have hdet : (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 ≠ 0 :=
          zmod3_sum_sq_ne_zero (u₁ - u₂) (v₁ - v₂) hne
        have hx2 : ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * x 2 = 0 := by
          linear_combination (u₁ - u₂) * hdu + (v₁ - v₂) * hdv
        have hx3 : ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) * x 3 = 0 := by
          linear_combination -(v₁ - v₂) * hdu + (u₁ - u₂) * hdv
        have hx2_zero : x 2 = 0 := (mul_eq_zero.mp hx2).resolve_left hdet
        have hx3_zero : x 3 = 0 := (mul_eq_zero.mp hx3).resolve_left hdet
        ext k; fin_cases k <;> simp [hx2_zero, hx3_zero, hi.1, hi.2]
  · rintro rfl
    cases i <;> cases j <;> simp

private noncomputable def zmod3Spread :
    Finset (LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2) := by
  classical
  exact Finset.univ.image fun idx : Option (ZMod 3 × ZMod 3) ↦
    ⟨spreadSubspaceZMod3 idx, finrank_spreadSubspaceZMod3 idx⟩

private lemma card_zmod3Spread : zmod3Spread.card = 10 := by
  classical
  have hf_inj : Function.Injective (fun idx : Option (ZMod 3 × ZMod 3) ↦
      (⟨spreadSubspaceZMod3 idx, finrank_spreadSubspaceZMod3 idx⟩ :
        LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2)) := by
    intro i j hij
    by_contra hne
    have hbot := spreadSubspaceZMod3_inf_eq_bot hne
    have heq : spreadSubspaceZMod3 i = spreadSubspaceZMod3 j := congrArg LinSubspace.carrier hij
    rw [heq, inf_idem] at hbot
    have hdim := finrank_spreadSubspaceZMod3 j
    rw [hbot, finrank_bot] at hdim
    omega
  rw [zmod3Spread, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option,
    Fintype.card_prod, ZMod.card]

private lemma zmod3Spread_no_edge
    [DecidableRel (grassmannGraph (ZMod 3) (Fin 4 → ZMod 3) 2 1).Adj] :
    ((zmod3Spread ×ˢ zmod3Spread).filter fun p ↦
      (grassmannGraph (ZMod 3) (Fin 4 → ZMod 3) 2 1).Adj p.1 p.2) = ∅ := by
  classical
  rw [Finset.filter_eq_empty_iff]
  intro ⟨W₁, W₂⟩ hp hadj
  simp only [Finset.mem_product, zmod3Spread, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hp
  have hne : i ≠ j := fun h ↦ hadj.1 (by rw [h])
  have hbot := spreadSubspaceZMod3_inf_eq_bot hne
  have hdim : Module.finrank (ZMod 3) ↥(spreadSubspaceZMod3 i ⊓ spreadSubspaceZMod3 j) = 1 :=
    hadj.2
  rw [hbot, finrank_bot] at hdim
  omega

private lemma card_linSubspace_zmod3_4_2 :
    Fintype.card (LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2) = 130 := by
  have hstep := card_linSubspace_mul_pow_sub_one (F := ZMod 3) (n := 4) (k := 2)
    (by omega) (by omega)
  have h1 : Fintype.card (LinSubspace (ZMod 3) (Fin 3 → ZMod 3) 1) = 13 := by
    rw [card_linSubspace_one, Module.finrank_fin_fun, ZMod.card, qNum_three]
    norm_num
  rw [show (4 - 1 : ℕ) = 3 by rfl, show (2 - 1 : ℕ) = 1 by rfl, h1, ZMod.card] at hstep
  omega

/-- **Counterexample to the literal lower bound of Lemma `lm: expansion` (`main4.tex:350`)**:
over `ZMod 3` (`q = 3, n = 4, k = 2`), the $2$-spread `A` of size `10` is a nonempty coclique in
`grassmannGraph (ZMod 3) (Fin 4 → ZMod 3) 2 1`, so `1 - Φ(A) = 0`, while
`μ(A) = 1 / 13 > 1 / 25 = 1 / (q ^ (n - k + 1) - 2)`. -/
theorem grassmann_expansion_literal_counterexample :
    ∃ (A : Finset (LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2)),
      A.Nonempty ∧
      let D := Fintype.card (ZMod 3) * qNum (Fintype.card (ZMod 3)) 2 *
        qNum (Fintype.card (ZMod 3)) (4 - 2)
      let μ : ℝ := (A.card : ℝ) /
        (Fintype.card (LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2) : ℝ)
      1 - edgeExpansion (grassmannGraph (ZMod 3) (Fin 4 → ZMod 3) 2 1) D A <
        μ - 1 / ((Fintype.card (ZMod 3) : ℝ) ^ (4 - 2 + 1) - 2) := by
  classical
  have hAcard : zmod3Spread.card = 10 := card_zmod3Spread
  have hAne : zmod3Spread.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨zmod3Spread, hAne, ?_⟩
  set G := grassmannGraph (ZMod 3) (Fin 4 → ZMod 3) 2 1
  set D := Fintype.card (ZMod 3) * qNum (Fintype.card (ZMod 3)) 2 *
    qNum (Fintype.card (ZMod 3)) (4 - 2)
  have hD : D = 48 := by
    dsimp only [D]
    rw [ZMod.card, show (4 - 2 : ℕ) = 2 by rfl, qNum_two]
  have hreg : ∀ W : LinSubspace (ZMod 3) (Fin 4 → ZMod 3) 2,
      (Finset.univ.filter fun W' ↦ G.Adj W W').card = D := fun W ↦ by
    simpa [G, D, Module.finrank_fin_fun] using
      grassmannGraph_pred_degree (F := ZMod 3) (V := Fin 4 → ZMod 3) (k := 2) (by omega)
        (by rw [Module.finrank_fin_fun]; omega) W
  dsimp only
  rw [one_sub_edgeExpansion_eq hreg (by omega : 0 < D) hAne, zmod3Spread_no_edge,
    Finset.card_empty, Nat.cast_zero, zero_div, hAcard, card_linSubspace_zmod3_4_2, ZMod.card]
  norm_num

end GrassmannSpectrum

end Papers.arxiv_2211_09341
