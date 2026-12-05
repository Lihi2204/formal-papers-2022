module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SubshiftTower
public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Topology.Instances.ZMod

/-!
# Skew-Shift Homeomorphism `S` and Compatible Metric `ρ`

This module splits the skew-shift dynamical infrastructure from `SubshiftTower.lean` for
Jianjie Zhao, *Minimal subsystems of given mean dimension in Bernstein spaces* (`arXiv:2204.03902`,
`main.tex`, lines 647–655 and 681–685):

1. Restricted two-sided shift `subshiftHomeomorph` on shift-invariant subsets
   $W \subseteq K^{\mathbb{Z}}$.
2. Skew-shift homeomorphism `skewShiftHomeomorph`
   $S : W \times \mathbb{Z}_p \simeq_t W \times \mathbb{Z}_p$
   and its Euclidean-division and $p$-multiple iterate formulas.
3. Compatible metric `skewShiftDist` / `skewShiftMetricSpace` $\rho$ inducing the product topology
   on $W \times \mathbb{Z}_p$.
4. Quantitative cylinder-approximation cutoffs `exists_cutoff_shiftWeightedDist_lt_of_dist_le`
   and `exists_cutoff_shiftWeightedDist_lt_of_eq_on_Icc`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology

/-- Restricted two-sided shift homeomorphism $\sigma_W : W \simeq_t W$ on a two-sided
shift-invariant subset $W \subseteq K^{\mathbb{Z}}$. -/
def subshiftHomeomorph {q : ℕ} (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W) :
    W ≃ₜ W where
  toFun y := ⟨Dynamics.twoSidedShift (CubeAlphabet q) y.1, hW_fwd y.2⟩
  invFun y := ⟨(Dynamics.twoSidedShift (CubeAlphabet q)).symm y.1, hW_inv y.2⟩
  left_inv y := Subtype.ext ((Dynamics.twoSidedShift (CubeAlphabet q)).symm_apply_apply y.1)
  right_inv y := Subtype.ext ((Dynamics.twoSidedShift (CubeAlphabet q)).apply_symm_apply y.1)
  continuous_toFun :=
    ((Dynamics.twoSidedShift (CubeAlphabet q)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Dynamics.twoSidedShift (CubeAlphabet q)).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

/-- Coercion of `subshiftHomeomorph` agrees with `Dynamics.twoSidedShift`. -/
@[simp]
theorem subshiftHomeomorph_coe_apply {q : ℕ} (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W) (y : W) :
    ((subshiftHomeomorph W hW_fwd hW_inv y : W) : ℤ → CubeAlphabet q) =
      Dynamics.twoSidedShift (CubeAlphabet q) y.1 := by
  rfl

/-- Natural iterates of `subshiftHomeomorph` agree with iterates of `Dynamics.twoSidedShift`. -/
@[simp]
theorem subshiftHomeomorph_iterate_coe {q : ℕ} (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W) (n : ℕ) (y : W) :
    (((subshiftHomeomorph W hW_fwd hW_inv)^[n] y : W) : ℤ → CubeAlphabet q) =
      (Dynamics.twoSidedShift (CubeAlphabet q))^[n] y.1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      subshiftHomeomorph_coe_apply, ih]

/-- Integer iterates (`zpow`) of `subshiftHomeomorph` agree with `zpow` of
`Dynamics.twoSidedShift`. -/
@[simp]
theorem subshiftHomeomorph_zpow_coe {q : ℕ} (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W) (m : ℤ) (y : W) :
    (((subshiftHomeomorph W hW_fwd hW_inv ^ m) y : W) : ℤ → CubeAlphabet q) =
      (Dynamics.twoSidedShift (CubeAlphabet q) ^ m) y.1 := by
  cases m with
  | ofNat n =>
    change (((subshiftHomeomorph W hW_fwd hW_inv ^ (n : ℤ)) y : W) : ℤ → CubeAlphabet q) =
      (Dynamics.twoSidedShift (CubeAlphabet q) ^ (n : ℤ)) y.1
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      subshiftHomeomorph_iterate_coe]
  | negSucc n =>
    have hsymm_iter : ∀ k : ℕ, ∀ z : W,
        (((subshiftHomeomorph W hW_fwd hW_inv).symm^[k] z : W) : ℤ → CubeAlphabet q) =
          (Dynamics.twoSidedShift (CubeAlphabet q)).symm^[k] z.1 := fun k ↦ by
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    rw [Int.negSucc_eq, ← Dynamics.homeomorph_symm_zpow_apply,
      ← Dynamics.homeomorph_symm_zpow_apply]
    change ((((subshiftHomeomorph W hW_fwd hW_inv).symm ^ ((n + 1 : ℕ) : ℤ)) y : W) :
        ℤ → CubeAlphabet q) =
      ((Dynamics.twoSidedShift (CubeAlphabet q)).symm ^ ((n + 1 : ℕ) : ℤ)) y.1
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      hsymm_iter]

/-- Skew-shift homeomorphism $S : W \times \mathbb{Z}_p \simeq_t W \times \mathbb{Z}_p$ sending
$(y, i)$ to $(y, i + 1)$ for $i.1 < p - 1$ and to $(\sigma_W y, 0)$ for $i.1 = p - 1$. -/
def skewShiftHomeomorph {q : ℕ} (p : ℕ) [NeZero p] (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W) :
    (W × ZMod p) ≃ₜ (W × ZMod p) where
  toFun u :=
    if u.2.val < p - 1 then (u.1, u.2 + 1)
    else (subshiftHomeomorph W hW_fwd hW_inv u.1, 0)
  invFun u :=
    if u.2.val = 0 then ((subshiftHomeomorph W hW_fwd hW_inv).symm u.1, ((p - 1 : ℕ) : ZMod p))
    else (u.1, u.2 - 1)
  left_inv := by
    rintro ⟨y, i⟩
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hi_lt : i.val < p := ZMod.val_lt i
    dsimp only
    split_ifs with h1 h2 h3
    · have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)] at h2; omega
    · exact Prod.ext rfl (add_sub_cancel_right i 1)
    · refine Prod.ext ((subshiftHomeomorph W hW_fwd hW_inv).symm_apply_apply y) ?_
      have hiv : p - 1 = i.val := by omega
      rw [hiv, ZMod.natCast_zmod_val]
    · simp at h3
  right_inv := by
    rintro ⟨y, j⟩
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hj_lt : j.val < p := ZMod.val_lt j
    dsimp only
    split_ifs with h1 h2 h3
    · rw [ZMod.val_natCast_of_lt (by omega : p - 1 < p)] at h2; omega
    · refine Prod.ext ((subshiftHomeomorph W hW_fwd hW_inv).apply_symm_apply y) ?_
      rw [← ZMod.natCast_zmod_val j, h1, Nat.cast_zero]
    · exact Prod.ext rfl (sub_add_cancel j 1)
    · have hj_eq : j - 1 = ((j.val - 1 : ℕ) : ZMod p) := by
        have hcast : j = ((j.val - 1 + 1 : ℕ) : ZMod p) := by
          have hsub : j.val - 1 + 1 = j.val := by omega
          rw [hsub, ZMod.natCast_zmod_val]
        conv_lhs => rw [hcast]
        push_cast; ring
      rw [hj_eq, ZMod.val_natCast_of_lt (by omega : j.val - 1 < p)] at h3; omega
  continuous_toFun := by
    refine Continuous.if ?_ (continuous_fst.prodMk (continuous_snd.add continuous_const))
      (((subshiftHomeomorph W hW_fwd hW_inv).continuous.comp continuous_fst).prodMk
        continuous_const)
    intro u hu
    have hclopen : IsClopen {x : W × ZMod p | x.2.val < p - 1} :=
      (isClopen_discrete {i : ZMod p | i.val < p - 1}).preimage continuous_snd
    rw [hclopen.frontier_eq] at hu
    exact hu.elim
  continuous_invFun := by
    refine Continuous.if ?_
      (((subshiftHomeomorph W hW_fwd hW_inv).symm.continuous.comp continuous_fst).prodMk
        continuous_const)
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    intro u hu
    have hclopen : IsClopen {x : W × ZMod p | x.2.val = 0} :=
      (isClopen_discrete {i : ZMod p | i.val = 0}).preimage continuous_snd
    rw [hclopen.frontier_eq] at hu
    exact hu.elim

/-- Pointwise evaluation of `skewShiftHomeomorph`. -/
@[simp]
theorem skewShiftHomeomorph_apply {q : ℕ} (p : ℕ) [NeZero p] (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W)
    (y : W) (i : ZMod p) :
    skewShiftHomeomorph p W hW_fwd hW_inv (y, i) =
      if i.val < p - 1 then (y, i + 1)
      else (subshiftHomeomorph W hW_fwd hW_inv y, 0) := by
  rfl

/-- Exact Euclidean-division formula for natural iterates of `skewShiftHomeomorph`:
$S^l(y, i) = (\sigma_W^{\lfloor (l + i) / p \rfloor} y, (l + i) \bmod p)$. -/
theorem skewShiftHomeomorph_iterate_div_mod {q : ℕ} (p : ℕ) [NeZero p]
    (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W)
    (l : ℕ) (y : W) (i : ZMod p) :
    (skewShiftHomeomorph p W hW_fwd hW_inv)^[l] (y, i) =
      ((subshiftHomeomorph W hW_fwd hW_inv)^[(l + i.val) / p] y,
        ((l + i.val : ℕ) : ZMod p)) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  induction l with
  | zero =>
    rw [zero_add, Nat.div_eq_of_lt (ZMod.val_lt i), ZMod.natCast_zmod_val]; rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, skewShiftHomeomorph_apply, ZMod.val_natCast]
    have hmod_lt : (l + i.val) % p < p := Nat.mod_lt _ hp
    have hdiv_mod : p * ((l + i.val) / p) + (l + i.val) % p = l + i.val :=
      Nat.div_add_mod (l + i.val) p
    split_ifs with hlt
    · have hdiv_eq : (l + 1 + i.val) / p = (l + i.val) / p := by
        have hsum : l + 1 + i.val = ((l + i.val) % p + 1) + ((l + i.val) / p) * p := by
          linarith [Nat.mul_comm p ((l + i.val) / p)]
        rw [hsum, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_eq]
      refine Prod.ext rfl ?_
      have h1 : l + 1 + i.val = l + i.val + 1 := by omega
      rw [h1]; push_cast; ring
    · have hmeq : (l + i.val) % p = p - 1 := by omega
      have hsum : l + 1 + i.val = ((l + i.val) / p + 1) * p := by
        calc
          l + 1 + i.val = (l + i.val) + 1 := by omega
          _ = p * ((l + i.val) / p) + (l + i.val) % p + 1 := by rw [hdiv_mod]
          _ = p * ((l + i.val) / p) + (p - 1 + 1) := by rw [hmeq]; omega
          _ = p * ((l + i.val) / p) + p := by rw [Nat.sub_add_cancel hp]
          _ = ((l + i.val) / p + 1) * p := by ring
      have hdiv_eq : (l + 1 + i.val) / p = (l + i.val) / p + 1 := by
        rw [hsum, Nat.mul_div_cancel _ hp]
      rw [hdiv_eq, Function.iterate_succ_apply']
      refine Prod.ext rfl ?_
      rw [hsum, Nat.cast_mul, ZMod.natCast_self, mul_zero]

/-- Natural $p$-multiple iterates of `skewShiftHomeomorph`: $S^{m p}(y, i) = (\sigma_W^m y, i)$. -/
@[simp]
theorem skewShiftHomeomorph_iterate_mul_p {q : ℕ} (p : ℕ) [NeZero p]
    (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W)
    (m : ℕ) (y : W) (i : ZMod p) :
    (skewShiftHomeomorph p W hW_fwd hW_inv)^[m * p] (y, i) =
      ((subshiftHomeomorph W hW_fwd hW_inv)^[m] y, i) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [skewShiftHomeomorph_iterate_div_mod]
  have hdiv : (m * p + i.val) / p = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt i), zero_add]
  rw [hdiv]
  refine Prod.ext rfl ?_
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]

/-- Integer $p$-multiple iterates of `skewShiftHomeomorph`: for every $m \in \mathbb{Z}$,
$S^{m p}(y, i) = (\sigma_W^m y, i)$. -/
@[simp]
theorem skewShiftHomeomorph_zpow_mul_p {q : ℕ} (p : ℕ) [NeZero p]
    (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W)
    (m : ℤ) (y : W) (i : ZMod p) :
    (skewShiftHomeomorph p W hW_fwd hW_inv ^ (m * (p : ℤ))) (y, i) =
      ((subshiftHomeomorph W hW_fwd hW_inv ^ m) y, i) := by
  let S := skewShiftHomeomorph p W hW_fwd hW_inv
  let σW := subshiftHomeomorph W hW_fwd hW_inv
  cases m with
  | ofNat n =>
    change (S ^ ((n * p : ℕ) : ℤ)) (y, i) = ((σW ^ (n : ℤ)) y, i)
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact skewShiftHomeomorph_iterate_mul_p p W hW_fwd hW_inv n y i
  | negSucc n =>
    let k : ℕ := n + 1
    change (S ^ (-(k : ℤ) * (p : ℤ))) (y, i) = ((σW ^ (-(k : ℤ))) y, i)
    have hpos : (S ^ ((k : ℤ) * (p : ℤ))) ((σW ^ (-(k : ℤ))) y, i) = (y, i) := by
      change (S ^ ((k * p : ℕ) : ℤ)) ((σW ^ (-(k : ℤ))) y, i) = (y, i)
      rw [Dynamics.homeomorph_zpow_natCast_eq_iterate,
        skewShiftHomeomorph_iterate_mul_p p W hW_fwd hW_inv k,
        ← Dynamics.homeomorph_zpow_natCast_eq_iterate,
        ← Dynamics.homeomorph_zpow_add_apply, add_neg_cancel, zpow_zero]; rfl
    have hinv := congrArg (⇑(S ^ (-(k : ℤ) * (p : ℤ)))) hpos
    rw [← Dynamics.homeomorph_zpow_add_apply] at hinv
    have hzero : -(k : ℤ) * (p : ℤ) + (k : ℤ) * (p : ℤ) = 0 := by ring
    rw [hzero, zpow_zero] at hinv
    exact hinv.symm

/-- Transitivity of `skewShiftHomeomorph` on the cyclic coordinate $\mathbb{Z}_p$. -/
theorem exists_skewShiftHomeomorph_zpow_snd_eq {q : ℕ} (p : ℕ) [NeZero p]
    (W : Set (ℤ → CubeAlphabet q))
    (hW_fwd : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) W W)
    (hW_inv : Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm W W)
    (u : W × ZMod p) (i₂ : ZMod p) :
    ∃ M₁ : ℤ, ((skewShiftHomeomorph p W hW_fwd hW_inv ^ M₁) u).2 = i₂ := by
  refine ⟨((i₂ - u.2).val : ℤ), ?_⟩
  rcases u with ⟨y, i₁⟩
  rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, skewShiftHomeomorph_iterate_div_mod]
  dsimp only
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]

/-- Distance function $\rho((x, i), (y, j)) = D_1(x, y)$ if $i = j$ and $2$ if $i \ne j$ on
$W \times \mathbb{Z}_p$. -/
def skewShiftDist {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (u v : W × ZMod p) : ℝ :=
  if u.2 = v.2 then Dynamics.shiftWeightedDist u.1.1 v.1.1 else 2

/-- Definitional equation for `skewShiftDist`. -/
theorem skewShiftDist_def {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (u v : W × ZMod p) :
    skewShiftDist u v = if u.2 = v.2 then Dynamics.shiftWeightedDist u.1.1 v.1.1 else 2 := by
  rfl

/-- `skewShiftDist` on a common fiber $i$ equals `Dynamics.shiftWeightedDist`. -/
@[simp]
theorem skewShiftDist_same {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (x y : W) (i : ZMod p) :
    skewShiftDist (x, i) (y, i) = Dynamics.shiftWeightedDist x.1 y.1 := by
  simp [skewShiftDist_def]

/-- `skewShiftDist` across distinct fibers equals $2$. -/
theorem skewShiftDist_of_ne {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} {u v : W × ZMod p}
    (hne : u.2 ≠ v.2) : skewShiftDist u v = 2 := by
  rw [skewShiftDist_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Nonnegativity of `skewShiftDist`. -/
theorem skewShiftDist_nonneg {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (u v : W × ZMod p) :
    0 ≤ skewShiftDist u v := by
  rw [skewShiftDist_def]; split_ifs
  · exact Dynamics.shiftWeightedDist_nonneg _ _
  · norm_num

/-- Self-distance under `skewShiftDist` is zero. -/
@[simp]
theorem skewShiftDist_self {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (u : W × ZMod p) :
    skewShiftDist u u = 0 := by
  simp [skewShiftDist_def]

/-- Symmetry of `skewShiftDist`. -/
theorem skewShiftDist_comm {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)} (u v : W × ZMod p) :
    skewShiftDist u v = skewShiftDist v u := by
  by_cases h : u.2 = v.2
  · rw [skewShiftDist_def, skewShiftDist_def,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h.symm hn]
    exact Dynamics.shiftWeightedDist_comm _ _
  · rw [skewShiftDist_of_ne h, skewShiftDist_of_ne (Ne.symm h)]

/-- Global bound `Dynamics.shiftWeightedDist x y ≤ 3` on `ℤ → CubeAlphabet q`. -/
theorem shiftWeightedDist_cubeAlphabet_le_three {q : ℕ} (x y : ℤ → CubeAlphabet q) :
    Dynamics.shiftWeightedDist x y ≤ 3 :=
  (Dynamics.shiftWeightedDist_le_diam x y).trans (by nlinarith [diam_cubeAlphabet_le_one q])

/-- Triangle inequality for `skewShiftDist`. -/
theorem skewShiftDist_triangle {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)}
    (u v w : W × ZMod p) :
    skewShiftDist u w ≤ skewShiftDist u v + skewShiftDist v w := by
  by_cases huv : u.2 = v.2 <;> by_cases hvw : v.2 = w.2
  · have huw : u.2 = w.2 := huv.trans hvw
    rw [skewShiftDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd huw hn,
      skewShiftDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd huv hn,
      skewShiftDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd hvw hn]
    exact Dynamics.shiftWeightedDist_triangle u.1.1 v.1.1 w.1.1
  · have huw : u.2 ≠ w.2 := fun h ↦ hvw (huv.symm.trans h)
    rw [skewShiftDist_of_ne huw, skewShiftDist_def, skewShiftDist_of_ne hvw]
    split_ifs
    linarith [Dynamics.shiftWeightedDist_nonneg u.1.1 v.1.1]
  · have huw : u.2 ≠ w.2 := fun h ↦ huv (h.trans hvw.symm)
    rw [skewShiftDist_of_ne huw, skewShiftDist_of_ne huv, skewShiftDist_def]
    split_ifs
    linarith [Dynamics.shiftWeightedDist_nonneg v.1.1 w.1.1]
  · by_cases huw : u.2 = w.2
    · rw [skewShiftDist_def, skewShiftDist_of_ne huv, skewShiftDist_of_ne hvw]
      split_ifs
      linarith [shiftWeightedDist_cubeAlphabet_le_three u.1.1 w.1.1]
    · rw [skewShiftDist_of_ne huw, skewShiftDist_of_ne huv, skewShiftDist_of_ne hvw]
      norm_num

private theorem isOpen_prod_iff_skewShiftDist {q p : ℕ} {W : Set (ℤ → CubeAlphabet q)}
    (s : Set (W × ZMod p)) :
    IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, skewShiftDist u v < ε → v ∈ s := by
  constructor
  · intro hs u hu
    have hslice_open : IsOpen {y : W | (y, u.2) ∈ s} :=
      hs.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hslice_open
    have huU : u.1.1 ∈ U := by
      have hu_slice : u.1 ∈ {y : W | (y, u.2) ∈ s} := hu
      rwa [← hU_eq] at hu_slice
    obtain ⟨ε₁, hε₁_pos, hU_ball⟩ :=
      (Dynamics.isOpen_pi_iff_shiftWeightedDist U).mp hU_open u.1.1 huU
    refine ⟨min ε₁ 1, lt_min hε₁_pos one_pos, fun v hv ↦ ?_⟩
    by_cases hij : u.2 = v.2
    · rw [skewShiftDist_def, ite_eq_left_iff.mpr fun h ↦ absurd hij h] at hv
      have hvU : v.1.1 ∈ U := hU_ball v.1.1 (hv.trans_le (min_le_left _ _))
      have hv_slice : v.1 ∈ {y : W | (y, u.2) ∈ s} := by rwa [← hU_eq]
      change (v.1, u.2) ∈ s at hv_slice
      rwa [hij] at hv_slice
    · rw [skewShiftDist_of_ne hij] at hv
      linarith [min_le_right ε₁ 1]
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨ε, hε_pos, hball⟩ := h u hu
    have hB_open : IsOpen {z : ℤ → CubeAlphabet q | Dynamics.shiftWeightedDist u.1.1 z < ε} := by
      rw [Dynamics.isOpen_pi_iff_shiftWeightedDist]
      intro z hz
      change Dynamics.shiftWeightedDist u.1.1 z < ε at hz
      refine ⟨ε - Dynamics.shiftWeightedDist u.1.1 z, sub_pos.mpr hz, fun z' hz' ↦ ?_⟩
      change Dynamics.shiftWeightedDist u.1.1 z' < ε
      linarith [Dynamics.shiftWeightedDist_triangle u.1.1 z z']
    let B₀ : Set W := (Subtype.val : W → ℤ → CubeAlphabet q) ⁻¹'
      {z : ℤ → CubeAlphabet q | Dynamics.shiftWeightedDist u.1.1 z < ε}
    have hopen : IsOpen (B₀ ×ˢ ({u.2} : Set (ZMod p))) :=
      (hB_open.preimage continuous_subtype_val).prod (isOpen_discrete _)
    have hu_mem : u ∈ B₀ ×ˢ ({u.2} : Set (ZMod p)) := ⟨by simp [B₀, hε_pos], rfl⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hu_mem) fun v hv ↦ hball v ?_
    rcases hv with ⟨hv1, hv2⟩
    have hij : u.2 = v.2 := hv2.symm
    rw [skewShiftDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd hij hn]
    exact hv1

/-- Compatible pseudometric space structure on `W × ZMod p` with distance `skewShiftDist` and
induced topology definitionally equal to the product topology `instTopologicalSpaceProd`. -/
@[instance_reducible]
def skewShiftPseudoMetricSpace {q : ℕ} (W : Set (ℤ → CubeAlphabet q)) (p : ℕ) :
    PseudoMetricSpace (W × ZMod p) :=
  PseudoMetricSpace.ofDistTopology skewShiftDist
    skewShiftDist_self skewShiftDist_comm skewShiftDist_triangle
    isOpen_prod_iff_skewShiftDist

/-- Compatible metric space structure $(\rho)$ on `W × ZMod p` whose induced topology is
definitionally equal to the product topology `instTopologicalSpaceProd`. -/
@[instance_reducible]
def skewShiftMetricSpace {q : ℕ} (W : Set (ℤ → CubeAlphabet q)) (p : ℕ) :
    MetricSpace (W × ZMod p) :=
  { skewShiftPseudoMetricSpace W p with
    eq_of_dist_eq_zero := fun {u v} h ↦ by
      change skewShiftDist u v = 0 at h
      by_cases hij : u.2 = v.2
      · rw [skewShiftDist_def, ite_eq_left_iff.mpr fun hn ↦ absurd hij hn] at h
        have heq_val : u.1.1 = v.1.1 :=
          @eq_of_dist_eq_zero (ℤ → CubeAlphabet q)
            (Dynamics.shiftWeightedMetricSpace (CubeAlphabet q)) u.1.1 v.1.1 h
        exact Prod.ext (Subtype.ext heq_val) hij
      · rw [skewShiftDist_of_ne hij] at h; norm_num at h }

/-- Distance in `skewShiftMetricSpace` is `skewShiftDist`. -/
@[simp]
theorem skewShiftMetricSpace_dist {q : ℕ} (W : Set (ℤ → CubeAlphabet q)) (p : ℕ)
    (u v : W × ZMod p) :
    @dist (W × ZMod p) (skewShiftMetricSpace W p).toDist u v = skewShiftDist u v := by
  rfl

/-- The topology induced by `skewShiftMetricSpace W p` coincides with the product topology on
`W × ZMod p`. -/
theorem skewShiftMetricSpace_toTopologicalSpace {q : ℕ} (W : Set (ℤ → CubeAlphabet q)) (p : ℕ) :
    (skewShiftMetricSpace W p).toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd := by
  rfl

private theorem dist_unitInterval_le_one (x y : Set.Icc (0 : ℝ) 1) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [x.2.2, y.2.1], by linarith [y.2.2, x.2.1]⟩

/-- Quantitative cylinder-approximation bound for `Dynamics.shiftWeightedDist`: for any
$\varepsilon > 0$, there exists $L \in \mathbb{N}$ such that coordinatewise closeness
$\le \varepsilon / 6$ on $[-L, L]$ implies `shiftWeightedDist x y < ε`. -/
theorem exists_cutoff_shiftWeightedDist_lt_of_dist_le (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ x y : ℤ → CubeAlphabet q,
      (∀ n : ℤ, n.natAbs ≤ L → dist (x n) (y n) ≤ ε / 6) →
        Dynamics.shiftWeightedDist x y < ε := by
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 6 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨L, fun x y hxy ↦ ?_⟩
  let u0 : ℤ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let u1 : ℤ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have h1 : ∀ n : ℤ, dist (u0 n) (u1 n) = 1 := fun _ ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]; norm_num
  have hsum3 : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (2 : ℝ) ^ n.natAbs) ≤ 3 := by
    have hs := Dynamics.shiftWeightedDist_summable u0 u1
    simp only [h1] at hs
    calc (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (2 : ℝ) ^ n.natAbs)
        ≤ ∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs :=
          hs.sum_le_tsum _ fun _ _ ↦ by positivity
      _ = Dynamics.shiftWeightedDist u0 u1 := by
          rw [Dynamics.shiftWeightedDist_def]; simp_rw [h1]
      _ ≤ 3 * Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
          Dynamics.shiftWeightedDist_le_diam u0 u1
      _ ≤ 3 * 1 := by
          gcongr
          exact Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦
            dist_unitInterval_le_one a b
      _ = 3 := mul_one 3
  have hmain : (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      dist (x n) (y n) / (2 : ℝ) ^ n.natAbs) ≤ (ε / 6) * 3 := by
    calc (∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), dist (x n) (y n) / (2 : ℝ) ^ n.natAbs)
        ≤ ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (ε / 6) * ((1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hd := hxy n (by omega : n.natAbs ≤ L)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hd (by positivity)
      _ = (ε / 6) * ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) / (2 : ℝ) ^ n.natAbs := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / 6) * 3 := mul_le_mul_of_nonneg_left hsum3 (by positivity)
  have htail : Metric.diam (Set.univ : Set (CubeAlphabet q)) * (2 / (2 : ℝ) ^ L) < ε / 3 := by
    have hd_nn : 0 ≤ Metric.diam (Set.univ : Set (CubeAlphabet q)) := Metric.diam_nonneg
    have hpow : 2 / (2 : ℝ) ^ L < ε / 3 := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hL_inv : ((2 : ℝ) ^ L)⁻¹ < ε / 6 := by
        simpa [one_div, inv_pow] using hL
      have h2div : 2 / (2 : ℝ) ^ L = 2 * ((2 : ℝ) ^ L)⁻¹ := div_eq_mul_inv 2 ((2 : ℝ) ^ L)
      linarith
    have hdiam1 : Metric.diam (Set.univ : Set (CubeAlphabet q)) ≤ 1 := diam_cubeAlphabet_le_one q
    have : Metric.diam (Set.univ : Set (CubeAlphabet q)) * (2 / (2 : ℝ) ^ L) ≤
        1 * (2 / (2 : ℝ) ^ L) := by gcongr
    linarith
  linarith [Dynamics.shiftWeightedDist_le_sum_Icc_add_tail x y L]

/-- Cylinder-agreement bound for `Dynamics.shiftWeightedDist`: for any $\varepsilon > 0$, there
exists $L \in \mathbb{N}$ such that agreement on $[-L, L]$ implies `shiftWeightedDist x y < ε`. -/
theorem exists_cutoff_shiftWeightedDist_lt_of_eq_on_Icc (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ x y : ℤ → CubeAlphabet q,
      (∀ n : ℤ, n.natAbs ≤ L → x n = y n) →
        Dynamics.shiftWeightedDist x y < ε := by
  obtain ⟨L, hL⟩ := exists_cutoff_shiftWeightedDist_lt_of_dist_le q hε
  refine ⟨L, fun x y hxy ↦ hL x y fun n hn ↦ ?_⟩
  rw [hxy n hn, dist_self]; positivity

end Papers.arxiv_2204_03902
