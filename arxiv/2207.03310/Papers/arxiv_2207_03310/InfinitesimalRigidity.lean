module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.Defs
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.AsimowRoth
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Infinitesimal Rigidity, Rank Bounds, and Generic Configurations

Maximal rank functions $S_e(n, d)$ and $S(n, d)$, the rank bound $\mathrm{rank}\,M(\Gamma, p) \le
S(n, d)$, equivalence of the matrix-rank and trivial-velocity definitions of conic infinitesimal
rigidity, equivalence with Euclidean infinitesimal rigidity, and generic conic configurations,
formalizing Section 2.3 of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal
Rigidity* (`arXiv:2207.03310v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».euclideanMaxRank`, `Papers.«arxiv-2207.03310».conicMaxRank`,
  `Papers.«arxiv-2207.03310».euclideanRigidityMatrix`:
  maximal Euclidean rank $S_e(n, d)$, maximal conic rank $S(n, d) = S_e(n, d) + n - 1$, and the
  Euclidean rigidity matrix $M_e(G, x)$.
* `Papers.«arxiv-2207.03310».rank_conicRigidityMatrix_le_conicMaxRank`,
  `Papers.«arxiv-2207.03310».IsConicInfinitesimallyRigid`,
  `Papers.«arxiv-2207.03310».isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial`,
  `Papers.«arxiv-2207.03310».isInfinitesimallyRigid_iff_rank_euclideanRigidityMatrix`,
  `Papers.«arxiv-2207.03310».IsGenericConicConfig`:
  Definitions 2.6, 2.7, 2.8, and 2.9 of Section 2.3 and their equivalences.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - `\label{eq: Bound rank}` (L239–248): `euclideanMaxRank`, `conicMaxRank`,
    `rank_conicRigidityMatrix_le_conicMaxRank`.
  - `\label{def: Infinitesimal rigidity}` (L251–253) &
    `\label{def: Infinitesimal rigidity alternative}` (L255–257):
    `IsConicInfinitesimallyRigid`, `isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial`,
    `isConicInfinitesimallyRigid_iff_ker_eq`.
  - `\label{def: Euclidean Infinitesimal rigidity}` (L260–262):
    `euclideanRigidityMatrix`, `isInfinitesimallyRigid_iff_rank_euclideanRigidityMatrix`.
  - Generic configuration definition (L265–269): `IsGenericConicConfig`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

/-! ### Maximal Rank Functions $S_e(n, d)$ and $S(n, d)$ -/

section MaxRankFormulas

/-- Maximal rank $S_e(n, d)$ of the $d$-dimensional Euclidean rigidity matrix on $n$ vertices:
$\binom{n}{2}$ when $n \le d$, and $d n - \binom{d + 1}{2}$ when $n \ge d + 1$. -/
def euclideanMaxRank (n d : ℕ) : ℕ :=
  if n ≤ d then n.choose 2 else d * n - (d + 1).choose 2

/-- Definitional equation for `euclideanMaxRank`. -/
theorem euclideanMaxRank_def (n d : ℕ) :
    euclideanMaxRank n d = if n ≤ d then n.choose 2 else d * n - (d + 1).choose 2 := by rfl

/-- Small-vertex regime $n \le d$: $S_e(n, d) = \binom{n}{2}$. -/
theorem euclideanMaxRank_of_le {n d : ℕ} (h : n ≤ d) :
    euclideanMaxRank n d = n.choose 2 := by
  simp [euclideanMaxRank_def, h]

/-- Strict large-vertex regime $n \ge d + 1$: $S_e(n, d) = d n - \binom{d + 1}{2}$. -/
theorem euclideanMaxRank_of_add_one_le {n d : ℕ} (h : d + 1 ≤ n) :
    euclideanMaxRank n d = d * n - (d + 1).choose 2 := by
  have hnot : ¬ n ≤ d := by omega
  simp [euclideanMaxRank_def, hnot]

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

/-- For all $n \ge d$ (including $n = d$), $S_e(n, d) + \binom{d + 1}{2} = d n$. -/
theorem euclideanMaxRank_add_choose_of_ge {n d : ℕ} (h : d ≤ n) :
    euclideanMaxRank n d + (d + 1).choose 2 = d * n := by
  by_cases hle : n ≤ d
  · have hnd : n = d := by omega
    subst hnd
    rw [euclideanMaxRank_of_le le_rfl]
    have h1 := two_mul_choose_two n
    have h2 := two_mul_choose_two (n + 1)
    simp only [Nat.add_sub_cancel] at h2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · have hid : n * (n - 1) + (n + 1) * n = 2 * (n * n) := by
        zify [hn]
        ring
      omega
  · rw [euclideanMaxRank_of_add_one_le (by omega)]
    have h2 := two_mul_choose_two (d + 1)
    simp only [Nat.add_sub_cancel] at h2
    have hle_mul : (d + 1) * d ≤ 2 * (d * n) := by
      have : d + 1 ≤ 2 * n := by omega
      nlinarith
    omega

/-- Large-vertex formula $S_e(n, d) = d n - \binom{d + 1}{2}$ holds for all $n \ge d$. -/
theorem euclideanMaxRank_of_ge {n d : ℕ} (h : d ≤ n) :
    euclideanMaxRank n d = d * n - (d + 1).choose 2 := by
  have hadd := euclideanMaxRank_add_choose_of_ge h
  omega

@[simp]
theorem euclideanMaxRank_zero_left (d : ℕ) : euclideanMaxRank 0 d = 0 := by
  simp [euclideanMaxRank_def]

@[simp]
theorem euclideanMaxRank_one_left (d : ℕ) : euclideanMaxRank 1 d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [euclideanMaxRank_def]
  · simp [euclideanMaxRank_of_le hd]

/-- Maximal rank $S(n, d) = S_e(n, d) + n - 1$ of the $d$-dimensional conic rigidity matrix on $n$
vertices (with $S(0, d) = 0$). -/
def conicMaxRank (n d : ℕ) : ℕ :=
  euclideanMaxRank n d + (n - 1)

/-- Definitional equation for `conicMaxRank`. -/
theorem conicMaxRank_def (n d : ℕ) :
    conicMaxRank n d = euclideanMaxRank n d + (n - 1) := by rfl

/-- For $n \ge 1$, $S(n, d) = S_e(n, d) + n - 1$. -/
theorem conicMaxRank_of_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    conicMaxRank n d = euclideanMaxRank n d + n - 1 := by
  rw [conicMaxRank_def]
  omega

@[simp]
theorem conicMaxRank_zero_left (d : ℕ) : conicMaxRank 0 d = 0 := by
  simp [conicMaxRank_def]

@[simp]
theorem conicMaxRank_one_left (d : ℕ) : conicMaxRank 1 d = 0 := by
  simp [conicMaxRank_def]

private lemma choose_split_identity {d k : ℕ} (hkd : k ≤ d) :
    (d - k).choose 2 + (k + 1).choose 2 + (d - k) * (k + 1) = (d + 1).choose 2 := by
  have h1 := two_mul_choose_two (d - k)
  have h2 := two_mul_choose_two (k + 1)
  have h3 := two_mul_choose_two (d + 1)
  simp only [Nat.add_sub_cancel] at h2 h3
  by_cases hEq : k = d
  · subst hEq
    simp only [Nat.sub_self, show (0 : ℕ).choose 2 = 0 by decide, zero_add, zero_mul, add_zero]
  · have hpos : 1 ≤ d - k := by omega
    have hid : (d - k) * (d - k - 1) + (k + 1) * k + 2 * ((d - k) * (k + 1)) = (d + 1) * d := by
      zify [hkd, hpos]
      ring
    omega

private lemma dim_defect_identity {n d k : ℕ} (hkd : k ≤ d) (hkn : k + 1 ≤ n) :
    (k * n - (k + 1).choose 2) + ((d + 1).choose 2 - (d - k).choose 2) +
        (d - k) * (n - (k + 1)) = d * n := by
  have hsplit := choose_split_identity hkd
  have h2 := two_mul_choose_two (k + 1)
  simp only [Nat.add_sub_cancel] at h2
  have hk_le : (k + 1).choose 2 ≤ k * n := by
    have : (k + 1) * k ≤ 2 * (k * n) := by nlinarith
    omega
  have hdk_le : (d - k).choose 2 ≤ (d + 1).choose 2 := by omega
  have hmul : (d - k) * (k + 1) + (d - k) * (n - (k + 1)) = (d - k) * n := by
    rw [← mul_add, Nat.add_sub_of_le hkn]
  have hkn_dn : k * n + (d - k) * n = d * n := by
    rw [← add_mul, Nat.add_sub_of_le hkd]
  omega

private lemma subspace_rank_step {n j : ℕ} (hjn : j + 2 ≤ n) :
    j * n - (j + 1).choose 2 < (j + 1) * n - (j + 2).choose 2 := by
  have h1 := two_mul_choose_two (j + 1)
  simp only [Nat.add_sub_cancel] at h1
  have hj1_le : (j + 1).choose 2 ≤ j * n := by
    have : (j + 1) * j ≤ 2 * (j * n) := by nlinarith
    omega
  have hch : (j + 2).choose 2 = (j + 1).choose 2 + (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [add_one_mul, hch]
  omega

private lemma subspace_rank_mono_lt {n a b : ℕ} (hab : a < b) (hbn : b + 1 ≤ n) :
    a * n - (a + 1).choose 2 < b * n - (b + 1).choose 2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact subspace_rank_step hbn
    · exact (ih hlt (by omega)).trans (subspace_rank_step hbn)

private lemma subspace_rank_le_euclideanMaxRank {n d k : ℕ} (hkd : k ≤ d) (hkn : k + 1 ≤ n) :
    k * n - (k + 1).choose 2 ≤ euclideanMaxRank n d ∧
      (k * n - (k + 1).choose 2 = euclideanMaxRank n d ↔ (d - k) * (n - (k + 1)) = 0) := by
  let m := min d (n - 1)
  have hkm : k ≤ m := le_min hkd (by omega)
  have hmn : m + 1 ≤ n := by omega
  have hmax_eq : m * n - (m + 1).choose 2 = euclideanMaxRank n d := by
    by_cases hnd : n ≤ d
    · have hm : m = n - 1 := min_eq_right (by omega)
      rw [hm, euclideanMaxRank_of_le hnd, show n - 1 + 1 = n by omega]
      have hn2 := two_mul_choose_two n
      have hmul : (n - 1) * n = n * (n - 1) := mul_comm _ _
      omega
    · have hm : m = d := min_eq_left (by omega)
      rw [hm, euclideanMaxRank_of_ge (by omega)]
  rw [← hmax_eq]
  have hzero_iff : k = m ↔ (d - k) * (n - (k + 1)) = 0 := by
    simp only [m, Nat.mul_eq_zero]
    omega
  rw [← hzero_iff]
  rcases eq_or_lt_of_le hkm with hEq | hlt
  · exact ⟨by rw [hEq], ⟨fun _ ↦ hEq, fun h ↦ by rw [h]⟩⟩
  · have hstrict := subspace_rank_mono_lt hlt hmn
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun hEq ↦ absurd hEq hlt.ne⟩⟩

end MaxRankFormulas

/-! ### Euclidean Rigidity Matrix and Equivalence of Definitions 2.6, 2.7, and 2.8 -/

section RigidityEquivalences

variable {V : Type*} {d : ℕ}

/-- Classical undirected Euclidean rigidity matrix $M_e(G, x)$ of a simple graph $G$ and spatial
configuration $x \colon V \to \mathbb{R}^d$, with rows indexed by `G.edgeSet` and columns indexed by
$V \times \mathrm{Fin}\,d$. -/
noncomputable def euclideanRigidityMatrix (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) : Matrix G.edgeSet (V × Fin d) ℝ := by
  classical
  exact Matrix.of fun e zi ↦
    Sym2.lift
      ⟨fun u w ↦
        (if zi.1 = u then x u zi.2 - x w zi.2 else 0) +
          (if zi.1 = w then x w zi.2 - x u zi.2 else 0),
        fun _ _ ↦ add_comm _ _⟩ e.1

@[simp]
theorem euclideanRigidityMatrix_apply_mk [DecidableEq V] (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) {u w : V} (huw : G.Adj u w) (zi : V × Fin d) :
    euclideanRigidityMatrix G x ⟨s(u, w), G.mem_edgeSet.mpr huw⟩ zi =
      (if zi.1 = u then x u zi.2 - x w zi.2 else 0) +
        (if zi.1 = w then x w zi.2 - x u zi.2 else 0) := by
  dsimp [euclideanRigidityMatrix]
  congr 1 <;> split_ifs <;> rfl

/-- Linear equivalence stacking a spatial velocity $v \colon V \to \mathbb{R}^d$ into a coordinate
vector on $V \times \mathrm{Fin}\,d$. -/
def stackSpatialVelocityEquiv : (V → EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (V × Fin d → ℝ) where
  toFun v zi := v zi.1 zi.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f u := WithLp.toLp 2 fun i ↦ f (u, i)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp]
theorem stackSpatialVelocityEquiv_apply (v : V → EuclideanSpace ℝ (Fin d)) (zi : V × Fin d) :
    stackSpatialVelocityEquiv v zi = v zi.1 zi.2 := by rfl

/-- Multiplying `euclideanRigidityMatrix G x` by a stacked spatial velocity evaluates
`EuclideanGeometry.undirectedRigidityRow` on every edge of $G$. -/
theorem euclideanRigidityMatrix_mulVec_stack [Fintype V] (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) (v : V → EuclideanSpace ℝ (Fin d)) (e : G.edgeSet) :
    ((euclideanRigidityMatrix G x) *ᵥ stackSpatialVelocityEquiv v) e =
      EuclideanGeometry.undirectedRigidityRow x e.1 v := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ u w =>
  have huw : G.Adj u w := G.mem_edgeSet.mp he
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, euclideanRigidityMatrix_apply_mk,
    huw, stackSpatialVelocityEquiv_apply, EuclideanGeometry.undirectedRigidityRow_mk]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun z i ↦ (if z = w then x w i - x u i else 0) * v z i),
    ← Finset.sum_add_distrib]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : (∑ z : V, (if z = u then x u i - x w i else 0) * v z i) = (x u i - x w i) * v u i := by
    rw [Finset.sum_eq_single u (fun z _ hzu ↦ by simp [hzu])
      (fun hu ↦ (hu (Finset.mem_univ u)).elim)]
    simp
  have h₂ : (∑ z : V, (if z = w then x w i - x u i else 0) * v z i) = (x w i - x u i) * v w i := by
    rw [Finset.sum_eq_single w (fun z _ hzw ↦ by simp [hzw])
      (fun hw ↦ (hw (Finset.mem_univ w)).elim)]
    simp
  rw [h₁, h₂]
  ring

/-- Matrix rank of `euclideanRigidityMatrix G x` equals the `finrank` of the range of
`EuclideanGeometry.asimowRothRigidityMap G x`. -/
theorem rank_euclideanRigidityMatrix_eq_finrank_range [Fintype V] (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    (euclideanRigidityMatrix G x).rank =
      Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G x)) := by
  let L₁ := (euclideanRigidityMatrix G x).mulVecLin.comp stackSpatialVelocityEquiv.toLinearMap
  have hker : LinearMap.ker L₁ = LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap G x) := by
    ext v
    simp only [L₁, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe, funext_iff, Pi.zero_apply, euclideanRigidityMatrix_mulVec_stack,
      EuclideanGeometry.asimowRothRigidityMap_apply, Subtype.forall, Prod.forall, Sym2.forall,
      SimpleGraph.mem_edgeSet, EuclideanGeometry.undirectedRigidityRow_mk]
  have hrange : LinearMap.range L₁ = LinearMap.range (euclideanRigidityMatrix G x).mulVecLin :=
    LinearMap.range_comp_of_range_eq_top _ stackSpatialVelocityEquiv.range
  rw [Matrix.rank, ← hrange]
  exact (L₁.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (EuclideanGeometry.asimowRothRigidityMap G x).quotKerEquivRange)).finrank_eq

/-- For any digraph $\Gamma$, the rank of the spatial block $M_e(\Gamma, p)$ equals the rank of the
undirected Euclidean rigidity matrix on `Γ.toSimpleGraphInclusive`. -/
theorem rank_conicEuclideanBlock_eq_rank_euclideanRigidityMatrix [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicEuclideanBlock Γ p).rank =
      (euclideanRigidityMatrix Γ.toSimpleGraphInclusive (spatialPos p)).rank := by
  classical
  let L₁ := (conicEuclideanBlock Γ p).mulVecLin.comp stackSpatialVelocityEquiv.toLinearMap
  have hmul : ∀ (v : V → EuclideanSpace ℝ (Fin d)) (e : {e : V × V // Γ.Adj e.1 e.2}),
      L₁ v e = ⟪(p e.1.1).1 - (p e.1.2).1, v e.1.1 - v e.1.2⟫_ℝ := by
    intro v ⟨⟨u, w⟩, huw⟩
    have h0 := congrFun (conicRigidityMatrix_mulVec_stack Γ p (v, 0)) ⟨(u, w), huw⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, conicRigidityMatrix_apply_inl,
      conicRigidityMatrix_apply_inr, stackConicVelocityEquiv_apply_inl,
      stackConicVelocityEquiv_apply_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      conicRigidityMap_apply, sub_self] at h0
    exact h0
  have hker : LinearMap.ker L₁ =
      LinearMap.ker (EuclideanGeometry.asimowRothRigidityMap Γ.toSimpleGraphInclusive
        (spatialPos p)) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]
    refine ⟨fun h ⟨⟨u, w⟩, huw⟩ ↦ ?_, fun h ⟨⟨u, w⟩, huw⟩ ↦ ?_⟩
    · rw [EuclideanGeometry.asimowRothRigidityMap_apply, Pi.zero_apply, spatialPos_apply,
        spatialPos_apply]
      rcases huw.2 with h1 | h2
      · simpa only [Pi.zero_apply, hmul] using h ⟨(u, w), h1⟩
      · have hrev : ⟪(p w).1 - (p u).1, v w - v u⟫_ℝ = 0 := by
          simpa only [Pi.zero_apply, hmul] using h ⟨(w, u), h2⟩
        rwa [← neg_sub (p u).1 (p w).1, ← neg_sub (v u) (v w), inner_neg_left, inner_neg_right,
          neg_neg] at hrev
    · rw [Pi.zero_apply, hmul]
      by_cases hne : u = w
      · subst hne; simp
      · have hadj : Γ.toSimpleGraphInclusive.Adj u w := ⟨hne, .inl huw⟩
        simpa only [EuclideanGeometry.asimowRothRigidityMap_apply, Pi.zero_apply,
          spatialPos_apply] using h ⟨(u, w), hadj⟩
  rw [rank_euclideanRigidityMatrix_eq_finrank_range, Matrix.rank,
    ← LinearMap.range_comp_of_range_eq_top (conicEuclideanBlock Γ p).mulVecLin
      stackSpatialVelocityEquiv.range]
  exact (L₁.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (EuclideanGeometry.asimowRothRigidityMap Γ.toSimpleGraphInclusive
        (spatialPos p)).quotKerEquivRange)).finrank_eq

/-- The rank of `euclideanRigidityMatrix G x` never exceeds $S_e(|V|, d)$. -/
theorem rank_euclideanRigidityMatrix_le_euclideanMaxRank [Fintype V] (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    (euclideanRigidityMatrix G x).rank ≤ euclideanMaxRank (Fintype.card V) d := by
  rw [rank_euclideanRigidityMatrix_eq_finrank_range]
  have hle_rig := G.finrank_range_asimowRothRigidityMap_le_rigidityRank x
  by_cases hV : d ≤ Fintype.card V
  · have hbound := G.rigidityRank_add_choose_le_of_le hV
    have hmax := euclideanMaxRank_add_choose_of_ge hV
    omega
  · rw [euclideanMaxRank_of_le (by omega)]
    have hcard : Nat.card G.edgeSet ≤ (Fintype.card V).choose 2 := by
      classical
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
        ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
    exact hle_rig.trans ((G.rigidityRank_le_card_edgeSet d).trans hcard)

private lemma rank_euclideanRigidityMatrix_le_subspace [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (x : V → EuclideanSpace ℝ (Fin d)) :
    let k := Module.finrank ℝ (affineSpan ℝ (Set.range x)).direction
    k ≤ d ∧ k + 1 ≤ Fintype.card V ∧
      (euclideanRigidityMatrix G x).rank ≤ k * Fintype.card V - (k + 1).choose 2 := by
  classical
  let u₀ : V := Classical.arbitrary V
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (affineSpan ℝ (Set.range x)).direction with hW
  set k := Module.finrank ℝ W
  have hkd : k ≤ d := (Submodule.finrank_le W).trans_eq finrank_euclideanSpace_fin
  have hW_span : W = Submodule.span ℝ (Set.range fun u : {v : V // v ≠ u₀} ↦ x u.1 - x u₀) := by
    rw [hW, direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right_ne ℝ x u₀]
    rfl
  have hk_le_sub : k ≤ Fintype.card V - 1 := by
    have h1 : Fintype.card {v : V // v = u₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨u₀, rfl⟩, fun v ↦ Subtype.ext v.2⟩
    have h2 := Fintype.card_subtype_compl (fun v : V ↦ v = u₀)
    rw [h1] at h2
    change Module.finrank ℝ W ≤ Fintype.card V - 1
    rw [hW_span]
    exact (finrank_range_le_card _).trans_eq h2
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hkn : k + 1 ≤ Fintype.card V := by omega
  let eW : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := (stdOrthonormalBasis ℝ W).repr
  have hmemW : ∀ u : V, x u - x u₀ ∈ W := by
    intro u
    by_cases hu : u = u₀
    · subst hu; simp
    · rw [hW_span]
      exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
  let xW : V → EuclideanSpace ℝ (Fin k) := fun u ↦ eW ⟨x u - x u₀, hmemW u⟩
  have hrange_le :
      LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G x) ≤
        LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G xW) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun u ↦ eW (W.orthogonalProjectionOnto (v u)), ?_⟩
    ext ⟨⟨a, b⟩, hab⟩
    simp only [EuclideanGeometry.asimowRothRigidityMap_apply]
    have hxab_mem : x a - x b ∈ W := by
      rw [show x a - x b = (x a - x u₀) - (x b - x u₀) by abel]
      exact W.sub_mem (hmemW a) (hmemW b)
    have hsubW : (⟨x a - x u₀, hmemW a⟩ : W) - ⟨x b - x u₀, hmemW b⟩ = ⟨x a - x b, hxab_mem⟩ := by
      ext; simp only [Submodule.coe_sub]; abel_nf
    rw [show xW a - xW b = eW (⟨x a - x u₀, hmemW a⟩ - ⟨x b - x u₀, hmemW b⟩) from
        (eW.map_sub _ _).symm,
      ← eW.map_sub, eW.inner_map_map, hsubW, ← map_sub, Submodule.coe_inner]
    have hdec : v a - v b = W.starProjection (v a - v b) + Wᗮ.starProjection (v a - v b) := by
      simp
    have horth : ⟪x a - x b, Wᗮ.starProjection (v a - v b)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal W _).mp (Wᗮ.starProjection_apply_mem (v a - v b)) _ hxab_mem
    have hcoe : (W.orthogonalProjectionOnto (v a - v b) : EuclideanSpace ℝ (Fin d)) =
        W.starProjection (v a - v b) := rfl
    rw [hcoe]
    conv_rhs => rw [hdec, inner_add_right, horth, add_zero]
  refine ⟨hkd, hkn, ?_⟩
  rw [rank_euclideanRigidityMatrix_eq_finrank_range]
  have hmono := Submodule.finrank_mono hrange_le
  have hmax_k := rank_euclideanRigidityMatrix_le_euclideanMaxRank G xW
  rw [rank_euclideanRigidityMatrix_eq_finrank_range,
    euclideanMaxRank_of_ge (by omega : k ≤ Fintype.card V)] at hmax_k
  exact hmono.trans hmax_k

/-- Equivalence of Euclidean infinitesimal rigidity with Definition 2.8
(`\label{def: Euclidean Infinitesimal rigidity}`): $(G, x)$ is infinitesimally rigid if and only if
$\mathrm{rank}\,M_e(G, x) = S_e(|V|, d)$. -/
theorem isInfinitesimallyRigid_iff_rank_euclideanRigidityMatrix [Fintype V] (G : SimpleGraph V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.IsInfinitesimallyRigid G x ↔
      (euclideanRigidityMatrix G x).rank = euclideanMaxRank (Fintype.card V) d := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · simp only [Fintype.card_eq_zero, euclideanMaxRank_zero_left]
    have hsub : Subsingleton (V → EuclideanSpace ℝ (Fin d)) := inferInstance
    refine ⟨fun _ ↦ ?_, fun _ ↦ EuclideanGeometry.isInfinitesimallyRigid_iff.mpr
      (Subsingleton.elim _ _)⟩
    rw [rank_euclideanRigidityMatrix_eq_finrank_range]
    exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
  · rw [EuclideanGeometry.isInfinitesimallyRigid_iff, rank_euclideanRigidityMatrix_eq_finrank_range]
    have hrn :=
      LinearMap.finrank_range_add_finrank_ker (EuclideanGeometry.asimowRothRigidityMap G x)
    simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hrn
    rw [mul_comm (Fintype.card V) d] at hrn
    have hsub_pack := rank_euclideanRigidityMatrix_le_subspace G x
    set k := Module.finrank ℝ (affineSpan ℝ (Set.range x)).direction
    rcases hsub_pack with ⟨hkd, hkn, hrk_sub⟩
    rw [rank_euclideanRigidityMatrix_eq_finrank_range] at hrk_sub
    have htriv : Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule x) +
        (d - k).choose 2 = (d + 1).choose 2 :=
      EuclideanGeometry.finrank_trivialFlexSubmodule_add_choose x
    have hdef := dim_defect_identity hkd hkn
    have ⟨hle_max, heq_iff⟩ := subspace_rank_le_euclideanMaxRank hkd hkn
    have hker_le := EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap G x
    have hker_mono := Submodule.finrank_mono hker_le
    have hdk_le : (d - k).choose 2 ≤ (d + 1).choose 2 := by
      have := choose_split_identity hkd
      omega
    have hsub_ch : (d + 1).choose 2 - (d - k).choose 2 + (d - k).choose 2 = (d + 1).choose 2 :=
      Nat.sub_add_cancel hdk_le
    set prod := (d - k) * (Fintype.card V - (k + 1))
    refine ⟨fun hker_eq ↦ ?_, fun hrk_eq ↦ ?_⟩
    · rw [hker_eq] at hrn
      have h0 : prod = 0 := by omega
      have hsub_eq := heq_iff.mpr h0
      omega
    · have hsub_eq : k * Fintype.card V - (k + 1).choose 2 =
          euclideanMaxRank (Fintype.card V) d := by omega
      have h0 : prod = 0 := heq_iff.mp hsub_eq
      exact (Submodule.eq_of_le_of_finrank_eq hker_le (by omega)).symm

private lemma finrank_range_conicRigidityMap_le_spatial_add_bias [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Module.finrank ℝ (LinearMap.range (conicRigidityMap Γ p)) ≤
      (euclideanRigidityMatrix Γ.toSimpleGraphInclusive (spatialPos p)).rank +
        (Fintype.card V - 1) := by
  let Lsp : (V → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ({e : V × V // Γ.Adj e.1 e.2} → ℝ) :=
    (conicRigidityMap Γ p).comp (LinearMap.inl ℝ (V → EuclideanSpace ℝ (Fin d)) (V → ℝ))
  let Lbi : (V → ℝ) →ₗ[ℝ] ({e : V × V // Γ.Adj e.1 e.2} → ℝ) :=
    (conicRigidityMap Γ p).comp (LinearMap.inr ℝ (V → EuclideanSpace ℝ (Fin d)) (V → ℝ))
  have hrange_le :
      LinearMap.range (conicRigidityMap Γ p) ≤ LinearMap.range Lsp ⊔ LinearMap.range Lbi := by
    rintro _ ⟨⟨v, α⟩, rfl⟩
    have hsplit : (v, α) = (v, 0) + (0, α) := by ext <;> simp
    rw [hsplit, map_add]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨α, rfl⟩
  have hsp_eq : Module.finrank ℝ (LinearMap.range Lsp) = (conicEuclideanBlock Γ p).rank := by
    have hLsp : Lsp = (conicEuclideanBlock Γ p).mulVecLin.comp
        stackSpatialVelocityEquiv.toLinearMap := by
      ext v ⟨⟨u, w⟩, huw⟩
      have h0 := congrFun (conicRigidityMatrix_mulVec_stack Γ p (v, 0)) ⟨(u, w), huw⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, conicRigidityMatrix_apply_inl,
        conicRigidityMatrix_apply_inr, stackConicVelocityEquiv_apply_inl,
        stackConicVelocityEquiv_apply_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        at h0
      exact h0.symm
    rw [hLsp, Matrix.rank, LinearMap.range_comp_of_range_eq_top _ stackSpatialVelocityEquiv.range]
  have hbi_le : Module.finrank ℝ (LinearMap.range Lbi) ≤ Fintype.card V - 1 := by
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · have hsub : Subsingleton (V → ℝ) := inferInstance
      simp [Submodule.finrank_eq_zero.mpr (Subsingleton.elim (LinearMap.range Lbi) ⊥)]
    · have hconst_le : constBiasSubmodule V ≤ LinearMap.ker Lbi := by
        intro α hα
        have htriv : ((0 : V → EuclideanSpace ℝ (Fin d)), α) ∈ trivialConicVelocitySubmodule p :=
          mem_trivialConicVelocitySubmodule_iff.mpr
            ((isTrivialConicVelocity_def p _).symm ▸ ⟨zero_mem _, hα⟩)
        exact trivialConicVelocitySubmodule_le_ker Γ p htriv
      have hrn := LinearMap.finrank_range_add_finrank_ker Lbi
      rw [Module.finrank_fintype_fun_eq_card] at hrn
      have h1 := finrank_constBiasSubmodule (V := V)
      have hmono := Submodule.finrank_mono hconst_le
      omega
  have hmono_sup := Submodule.finrank_mono hrange_le
  have hsup_add := Submodule.finrank_sup_add_finrank_inf_eq Lsp.range Lbi.range
  rw [hsp_eq, rank_conicEuclideanBlock_eq_rank_euclideanRigidityMatrix] at hsup_add
  omega

/-- Rank bound `\label{eq: Bound rank}`: for every finite vertex set $V$, spatial dimension $d$,
digraph $\Gamma$, and conic configuration $p$, $\mathrm{rank}\,M(\Gamma, p) \le S(|V|, d)$. -/
theorem rank_conicRigidityMatrix_le_conicMaxRank [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    (conicRigidityMatrix Γ p).rank ≤ conicMaxRank (Fintype.card V) d := by
  rw [rank_conicRigidityMatrix_eq_finrank_range, conicMaxRank_def]
  exact (finrank_range_conicRigidityMap_le_spatial_add_bias Γ p).trans
    (Nat.add_le_add_right
      (rank_euclideanRigidityMatrix_le_euclideanMaxRank Γ.toSimpleGraphInclusive (spatialPos p)) _)

/-- Definition 2.6 (`\label{def: Infinitesimal rigidity}`): a $d$-dimensional conic framework
$(\Gamma, p)$ on a finite vertex set $V$ is infinitesimally rigid if
$\mathrm{rank}\,M(\Gamma, p) = S(|V|, d)$. -/
def IsConicInfinitesimallyRigid [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  (conicRigidityMatrix Γ p).rank = conicMaxRank (Fintype.card V) d

/-- Definitional equation for `IsConicInfinitesimallyRigid`. -/
theorem isConicInfinitesimallyRigid_def [Fintype V] (Γ : Digraph V)
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsConicInfinitesimallyRigid Γ p =
      ((conicRigidityMatrix Γ p).rank = conicMaxRank (Fintype.card V) d) := by rfl

/-- Unfolding characterization of `IsConicInfinitesimallyRigid`. -/
theorem isConicInfinitesimallyRigid_iff [Fintype V] {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicInfinitesimallyRigid Γ p ↔
      (conicRigidityMatrix Γ p).rank = conicMaxRank (Fintype.card V) d := by rfl

private lemma finrank_trivialConicVelocitySubmodule [Finite V] [Nonempty V]
    (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    Module.finrank ℝ (trivialConicVelocitySubmodule p) =
      Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule (spatialPos p)) + 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : trivialConicVelocitySubmodule p ≃ₗ[ℝ]
      EuclideanGeometry.trivialFlexSubmodule (spatialPos p) × constBiasSubmodule V :=
    { toFun := fun q ↦
        have hq := (isTrivialConicVelocity_def p q.1).mp
          (mem_trivialConicVelocitySubmodule_iff.mp q.2)
        ⟨⟨q.1.1, hq.1⟩, ⟨q.1.2, hq.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun r ↦
        ⟨(r.1.1, r.2.1),
          mem_trivialConicVelocitySubmodule_iff.mpr
            ((isTrivialConicVelocity_def p _).mpr ⟨r.1.2, r.2.2⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod, finrank_constBiasSubmodule]

/-- Equivalence of Definition 2.6 (`\label{def: Infinitesimal rigidity}`) and kernel triviality:
$(\Gamma, p)$ is infinitesimally rigid if and only if
$\ker(\mathrm{conicRigidityMap}\,\Gamma\,p) = \mathrm{trivialConicVelocitySubmodule}\,p$. -/
theorem isConicInfinitesimallyRigid_iff_ker_eq [Fintype V] {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicInfinitesimallyRigid Γ p ↔
      LinearMap.ker (conicRigidityMap Γ p) = trivialConicVelocitySubmodule p := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [isConicInfinitesimallyRigid_iff, Fintype.card_eq_zero, conicMaxRank_zero_left,
      rank_conicRigidityMatrix_eq_finrank_range]
    have hsub : Subsingleton ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) := inferInstance
    exact ⟨fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)⟩
  · rw [isConicInfinitesimallyRigid_iff, rank_conicRigidityMatrix_eq_finrank_range]
    have hrn := LinearMap.finrank_range_add_finrank_ker (conicRigidityMap Γ p)
    have hdom : Module.finrank ℝ ((V → EuclideanSpace ℝ (Fin d)) × (V → ℝ)) =
        d * Fintype.card V + Fintype.card V := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
      simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
      rw [mul_comm]
    rw [hdom] at hrn
    have htriv_prod := finrank_trivialConicVelocitySubmodule p
    have hsub_pack :=
      rank_euclideanRigidityMatrix_le_subspace Γ.toSimpleGraphInclusive (spatialPos p)
    set k := Module.finrank ℝ (affineSpan ℝ (Set.range (spatialPos p))).direction
    rcases hsub_pack with ⟨hkd, hkn, hrk_sub⟩
    have htriv_sp :
        Module.finrank ℝ (EuclideanGeometry.trivialFlexSubmodule (spatialPos p)) +
          (d - k).choose 2 = (d + 1).choose 2 :=
      EuclideanGeometry.finrank_trivialFlexSubmodule_add_choose (spatialPos p)
    have hdef := dim_defect_identity hkd hkn
    have ⟨hle_max, heq_iff⟩ := subspace_rank_le_euclideanMaxRank hkd hkn
    have hker_le := trivialConicVelocitySubmodule_le_ker Γ p
    have hker_mono := Submodule.finrank_mono hker_le
    have hdk_le : (d - k).choose 2 ≤ (d + 1).choose 2 := by
      have := choose_split_identity hkd
      omega
    have hsub_ch : (d + 1).choose 2 - (d - k).choose 2 + (d - k).choose 2 = (d + 1).choose 2 :=
      Nat.sub_add_cancel hdk_le
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsp_bi := finrank_range_conicRigidityMap_le_spatial_add_bias Γ p
    set prod := (d - k) * (Fintype.card V - (k + 1))
    refine ⟨fun hrk_eq ↦ ?_, fun hker_eq ↦ ?_⟩
    · rw [conicMaxRank_def] at hrk_eq
      have hsub_eq : k * Fintype.card V - (k + 1).choose 2 =
          euclideanMaxRank (Fintype.card V) d := by omega
      have h0 : prod = 0 := heq_iff.mp hsub_eq
      exact (Submodule.eq_of_le_of_finrank_eq hker_le (by omega)).symm
    · have htop_rig : EuclideanGeometry.IsInfinitesimallyRigid (⊤ : SimpleGraph V)
          (spatialPos p) := by
        rw [EuclideanGeometry.isInfinitesimallyRigid_iff]
        refine le_antisymm ?_
          (EuclideanGeometry.trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ (spatialPos p))
        intro v hv
        have hv_conic : (v, (0 : V → ℝ)) ∈ LinearMap.ker (conicRigidityMap Γ p) := by
          rw [LinearMap.mem_ker, ← isAdmissibleConicVelocity_def, isAdmissibleConicVelocity_iff]
          intro u w _
          by_cases hne : u = w
          · subst hne; simp
          · have htop : (⊤ : SimpleGraph V).Adj u w := hne
            have h0 := congrFun hv ⟨(u, w), htop⟩
            simp only [EuclideanGeometry.asimowRothRigidityMap_apply, spatialPos_apply,
              Pi.zero_apply] at h0
            simp [h0]
        rw [hker_eq, mem_trivialConicVelocitySubmodule_iff, isTrivialConicVelocity_def] at hv_conic
        exact hv_conic.1
      have htop_rk := (isInfinitesimallyRigid_iff_rank_euclideanRigidityMatrix ⊤
        (spatialPos p)).mp htop_rig
      have htop_pack := rank_euclideanRigidityMatrix_le_subspace ⊤ (spatialPos p)
      have htop_sub : (euclideanRigidityMatrix ⊤ (spatialPos p)).rank ≤
          k * Fintype.card V - (k + 1).choose 2 := htop_pack.2.2
      have hsub_eq : k * Fintype.card V - (k + 1).choose 2 =
          euclideanMaxRank (Fintype.card V) d := by omega
      have h0 : prod = 0 := heq_iff.mp hsub_eq
      rw [hker_eq] at hrn
      rw [conicMaxRank_def]
      omega

/-- Equivalence of Definition 2.6 (`\label{def: Infinitesimal rigidity}`) and Definition 2.7
(`\label{def: Infinitesimal rigidity alternative}`): $(\Gamma, p)$ is infinitesimally rigid if and
only if every admissible instantaneous velocity vector is trivial. -/
theorem isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial [Fintype V] {Γ : Digraph V}
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsConicInfinitesimallyRigid Γ p ↔
      ∀ q : (V → EuclideanSpace ℝ (Fin d)) × (V → ℝ),
        IsAdmissibleConicVelocity Γ p q → IsTrivialConicVelocity p q := by
  rw [isConicInfinitesimallyRigid_iff_ker_eq]
  refine ⟨fun h q hq ↦ ?_,
    fun h ↦ le_antisymm (fun q hq ↦ ?_) (trivialConicVelocitySubmodule_le_ker Γ p)⟩
  · have hmem : q ∈ LinearMap.ker (conicRigidityMap Γ p) := by
      rwa [LinearMap.mem_ker, ← isAdmissibleConicVelocity_def]
    rwa [h, mem_trivialConicVelocitySubmodule_iff] at hmem
  · rw [LinearMap.mem_ker, ← isAdmissibleConicVelocity_def] at hq
    exact mem_trivialConicVelocitySubmodule_iff.mpr (h q hq)

/-- Adding arcs to $\Gamma$ preserves conic infinitesimal rigidity. -/
theorem IsConicInfinitesimallyRigid.mono [Fintype V] {Γ₁ Γ₂ : Digraph V} (hle : Γ₁ ≤ Γ₂)
    {p : V → EuclideanSpace ℝ (Fin d) × ℝ} (h : IsConicInfinitesimallyRigid Γ₁ p) :
    IsConicInfinitesimallyRigid Γ₂ p := by
  rw [isConicInfinitesimallyRigid_iff_forall_admissible_isTrivial] at h ⊢
  intro q hq
  refine h q (isAdmissibleConicVelocity_iff.mpr fun u w huw ↦ ?_)
  exact isAdmissibleConicVelocity_iff.mp hq u w (hle huw)

/-- Generic conic configuration (Definition 2.9, L265–269): the $d|V|$ spatial coordinates are
algebraically independent over $\mathbb{Q}$ (independent of the clock biases). -/
def IsGenericConicConfig (p : V → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  EuclideanGeometry.IsGenericConfig (spatialPos p)

/-- Definitional equation for `IsGenericConicConfig`. -/
theorem isGenericConicConfig_def (p : V → EuclideanSpace ℝ (Fin d) × ℝ) :
    IsGenericConicConfig p = EuclideanGeometry.IsGenericConfig (spatialPos p) := by rfl

/-- Unfolding characterization of `IsGenericConicConfig`. -/
theorem isGenericConicConfig_iff {p : V → EuclideanSpace ℝ (Fin d) × ℝ} :
    IsGenericConicConfig p ↔ EuclideanGeometry.IsGenericConfig (spatialPos p) := by rfl

/-- Existence of generic conic configurations on any countable vertex set and spatial dimension. -/
theorem exists_isGenericConicConfig (V : Type*) [Countable V] (d : ℕ) :
    ∃ p : V → EuclideanSpace ℝ (Fin d) × ℝ, IsGenericConicConfig p := by
  obtain ⟨x, hx⟩ := EuclideanGeometry.exists_isGenericConfig V d
  refine ⟨fun u ↦ (x u, 0), ?_⟩
  rw [isGenericConicConfig_iff]
  have hsp : spatialPos (fun u : V ↦ (x u, (0 : ℝ))) = x := funext fun u ↦ spatialPos_apply _ u
  rwa [hsp]

end RigidityEquivalences

end Papers.arxiv_2207_03310
