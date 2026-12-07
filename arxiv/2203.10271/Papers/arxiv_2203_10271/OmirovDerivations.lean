module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_10271.FavreN7
public import Papers.arxiv_2203_10271.SnoblCounterexample
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_10271.Defs
import Papers.arxiv_2203_10271.ProductExtensions
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation

/-!
# Omirov's Derivation-Algebra Dimension Invariant for $R_1$ and $R_2$

This module formalizes B. Omirov's computational proof reported in Section 3 of
V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie algebras* (`arXiv:2203.10271`),
proving that for Favre's 7-dimensional characteristically nilpotent Lie algebra $\mathfrak{n}_7$,
the two 9-dimensional maximal solvable extensions $R_1$ and $R_2$ of $K \times \mathfrak{n}_7$
have derivation algebras of dimensions `13` and `12` respectively (while the extension
$R_{2,\mathrm{central}}$ formed with the outer central derivation $e_2 \mapsto e_7$ still has
derivation dimension `13`).

## Main results

* `Papers.arxiv_2203_10271.finrank_derivation_snoblR1`: $\dim \mathrm{Der}(R_1) = 13$.
* `Papers.arxiv_2203_10271.finrank_derivation_snoblR2`: $\dim \mathrm{Der}(R_2) = 12$ (using the
  non-central outer derivation $d_3 : e_2 \mapsto e_6,\, e_3 \mapsto e_7$).
* `Papers.arxiv_2203_10271.finrank_derivation_snoblR2Central`:
  $\dim \mathrm{Der}(R_{2,\mathrm{central}}) = 13$ (verifying the Section 3 clarification that an
  outer central derivation $d_2 : e_2 \mapsto e_7$ has inner commutators with
  $\mathrm{Der}(\mathfrak{n}_7)$ and does not drop the derivation dimension to `12`).
* `Papers.arxiv_2203_10271.isEmpty_lieEquiv_snoblR1_snoblR2_via_derivation`: second proof that
  `snoblR1 K` and `snoblR2 K` are non-isomorphic over any field `K` of characteristic zero.

## Source correspondence

* Section 3 of Gorbatsevich (`arXiv:2203.10271`): B. Omirov's derivation-algebra dimension
  comparison $\dim \mathrm{Der}(R_1) = 13 \ne 12 = \dim \mathrm{Der}(R_2)$.

## Formalization Notes

* In Section 3 of `arXiv:2203.10271`, the text proposes using the central derivation
  $X_1 \mapsto X_7$ on $\mathfrak{n}_7$ to form the non-split extension $R_2$ with
  $\dim \mathrm{Der}(R_2) = 12$. On Favre's algebra `FavreN7 K`, $e_1 \mapsto e_7$ is inner
  (`favreCentralDeriv1_eq_ad`), and the outer central derivation $d_2 : e_2 \mapsto e_7$ still
  satisfies $[D, d_2] \in \mathrm{IDer}(\mathfrak{n}_7)$ for all
  $D \in \mathrm{Der}(\mathfrak{n}_7)$, giving $\dim \mathrm{Der}(R_{2,\mathrm{central}}) = 13$
  (`finrank_derivation_snoblR2Central`). Using the non-central outer derivation
  $d_3 : e_2 \mapsto e_6,\, e_3 \mapsto e_7$ yields the non-split extension `snoblR2 K` with
  $\dim \mathrm{Der}(R_2) = 12$ (`finrank_derivation_snoblR2`).
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (priority := 100) instIsLieAbelianCommRingOmirov {R : Type*} [CommRing R] :
    IsLieAbelian R :=
  ⟨fun x y ↦ by rw [Ring.lie_def, mul_comm, sub_self]⟩

private abbrev SnoblExt (K : Type*) [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :=
  ExtProd K K (idDeriv K K) D₇

private theorem snoblExt_bracket_left_fst {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (z₁ z₂ : SnoblExt K D₇) :
    ⁅z₁, z₂⁆.left.1 = z₁.right * z₂.left.1 - z₂.right * z₁.left.1 := by
  simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieDerivation.lineHom_apply,
    LieDerivation.smul_apply, prodDeriv_apply, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
    idDeriv_apply, smul_eq_mul]
  change ⁅z₁.left.1, z₂.left.1⁆ + z₁.right * z₂.left.1 - z₂.right * z₁.left.1 = _
  rw [trivial_lie_zero K K, zero_add]

private theorem snoblExt_bracket_left_snd {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (z₁ z₂ : SnoblExt K D₇) :
    ⁅z₁, z₂⁆.left.2 =
      ⁅z₁.left.2, z₂.left.2⁆ + z₁.right • D₇ z₂.left.2 - z₂.right • D₇ z₁.left.2 := by
  simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieDerivation.lineHom_apply,
    LieDerivation.smul_apply, prodDeriv_apply, Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
  rfl

private theorem snoblExt_bracket_right {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (z₁ z₂ : SnoblExt K D₇) :
    ⁅z₁, z₂⁆.right = 0 := by
  simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, trivial_lie_zero K K]

private def snoblExtDerivOfData {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (αX αT : K) (vT : FavreN7 K) (D : LieDerivation K (FavreN7 K) (FavreN7 K))
    (hbr : ⁅D, D₇⁆ = LieDerivation.ad K (FavreN7 K) vT) :
    LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇) where
  toLinearMap :=
    { toFun := fun z ↦ ⟨(z.left.1 * αX + z.right * αT, D z.left.2 + z.right • vT), 0⟩,
      map_add' := fun z₁ z₂ ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext
          (by change (z₁.left + z₂.left).1 * αX + (z₁.right + z₂.right) * αT =
                (z₁.left.1 * αX + z₁.right * αT) + (z₂.left.1 * αX + z₂.right * αT);
              rw [Prod.fst_add]; ring)
          (by change D (z₁.left + z₂.left).2 + (z₁.right + z₂.right) • vT =
                (D z₁.left.2 + z₁.right • vT) + (D z₂.left.2 + z₂.right • vT);
              rw [Prod.snd_add, map_add, add_smul]; abel))
        (add_zero 0).symm,
      map_smul' := fun c z ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext
          (by change (c • z.left).1 * αX + (c • z.right) * αT =
                (RingHom.id K c • (z.left.1 * αX + z.right * αT, D z.left.2 + z.right • vT)).1;
              rw [Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring)
          (by change D (c • z.left).2 + (c • z.right) • vT =
                (RingHom.id K c • (z.left.1 * αX + z.right * αT, D z.left.2 + z.right • vT)).2;
              rw [Prod.smul_snd, Prod.smul_snd, map_smul, smul_add, smul_smul, smul_eq_mul,
                RingHom.id_apply]))
        (smul_zero c).symm }
  leibniz' z₁ z₂ := by
    have hbr_apply : ∀ y : FavreN7 K, D (D₇ y) - D₇ (D y) = ⁅vT, y⁆ := fun y ↦ by
      have h := DFunLike.congr_fun hbr y
      rw [LieDerivation.lie_apply, LieDerivation.ad_apply_apply] at h
      exact h
    refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LieAlgebra.SemiDirectSum.sub_eq_mk, Prod.fst_sub, snoblExt_bracket_left_fst,
        snoblExt_bracket_right, snoblExt_bracket_left_fst, snoblExt_bracket_left_fst]
      ring
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LieAlgebra.SemiDirectSum.sub_eq_mk, Prod.snd_sub, snoblExt_bracket_left_snd,
        snoblExt_bracket_right, snoblExt_bracket_left_snd, snoblExt_bracket_left_snd]
      simp only [zero_smul, add_zero, sub_zero]
      rw [map_sub, map_add, D.apply_lie_eq_sub, map_smul, map_smul,
        lie_add, lie_add, lie_smul, lie_smul, map_add, map_add, map_smul, map_smul,
        smul_add, smul_add, smul_smul, smul_smul,
        ← lie_skew z₁.left.2 vT, ← lie_skew z₂.left.2 vT, smul_neg, smul_neg]
      have h1' : z₂.right • D (D₇ z₁.left.2) =
          z₂.right • D₇ (D z₁.left.2) + z₂.right • ⁅vT, z₁.left.2⁆ := by
        rw [← hbr_apply z₁.left.2, ← smul_add, add_sub_cancel]
      have h2' : z₁.right • D (D₇ z₂.left.2) =
          z₁.right • D₇ (D z₂.left.2) + z₁.right • ⁅vT, z₂.left.2⁆ := by
        rw [← hbr_apply z₂.left.2, ← smul_add, add_sub_cancel]
      rw [h1', h2', mul_comm z₂.right z₁.right]; abel
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.sub_eq_mk, snoblExt_bracket_right, sub_self]

private theorem snoblExtDerivOfData_apply {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (αX αT : K) (vT : FavreN7 K) (D : LieDerivation K (FavreN7 K) (FavreN7 K))
    (hbr : ⁅D, D₇⁆ = LieDerivation.ad K (FavreN7 K) vT) (z : SnoblExt K D₇) :
    snoblExtDerivOfData D₇ αX αT vT D hbr z =
      ⟨(z.left.1 * αX + z.right * αT, D z.left.2 + z.right • vT), 0⟩ := rfl

private theorem snoblExt_bracket_x_y {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (y : FavreN7 K) :
    ⁅(⟨((1 : K), (0 : FavreN7 K)), (0 : K)⟩ : SnoblExt K D₇),
      (⟨((0 : K), y), (0 : K)⟩ : SnoblExt K D₇)⁆ = 0 :=
  LieAlgebra.SemiDirectSum.ext
    (Prod.ext (by rw [snoblExt_bracket_left_fst]; simp)
      (by rw [snoblExt_bracket_left_snd]; simp))
    (snoblExt_bracket_right D₇ _ _)

private theorem snoblExt_bracket_t_x {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    ⁅(⟨((0 : K), (0 : FavreN7 K)), (1 : K)⟩ : SnoblExt K D₇),
      (⟨((1 : K), (0 : FavreN7 K)), (0 : K)⟩ : SnoblExt K D₇)⁆ =
      (⟨((1 : K), (0 : FavreN7 K)), (0 : K)⟩ : SnoblExt K D₇) :=
  LieAlgebra.SemiDirectSum.ext
    (Prod.ext (by rw [snoblExt_bracket_left_fst]; simp)
      (by rw [snoblExt_bracket_left_snd]; simp))
    (snoblExt_bracket_right D₇ _ _)

private theorem snoblExt_bracket_t_y {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (y : FavreN7 K) :
    ⁅(⟨((0 : K), (0 : FavreN7 K)), (1 : K)⟩ : SnoblExt K D₇),
      (⟨((0 : K), y), (0 : K)⟩ : SnoblExt K D₇)⁆ =
      (⟨((0 : K), D₇ y), (0 : K)⟩ : SnoblExt K D₇) :=
  LieAlgebra.SemiDirectSum.ext
    (Prod.ext (by rw [snoblExt_bracket_left_fst]; simp)
      (by rw [snoblExt_bracket_left_snd]; simp))
    (snoblExt_bracket_right D₇ _ _)

private theorem snoblExtDeriv_y_right {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) (y : FavreN7 K) :
    (Δ ⟨(0, y), 0⟩).right = 0 := by
  have h0 := congrArg Δ (snoblExt_bracket_x_y D₇ y)
  rw [Δ.apply_lie_eq_add, map_zero] at h0
  have h := congrArg (fun z : SnoblExt K D₇ ↦ z.left.1) h0
  simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.fst_add] at h
  rw [snoblExt_bracket_left_fst, snoblExt_bracket_left_fst] at h
  simpa using h

private theorem snoblExtDeriv_t_right {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) :
    (Δ ⟨(0, 0), 1⟩).right = 0 := by
  have h0 := congrArg Δ (snoblExt_bracket_t_x D₇)
  rw [Δ.apply_lie_eq_add] at h0
  have h := congrArg (fun z : SnoblExt K D₇ ↦ z.left.1) h0
  simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.fst_add] at h
  rw [snoblExt_bracket_left_fst, snoblExt_bracket_left_fst] at h
  simpa using h

private theorem snoblExtDeriv_eq_zero_of_coords_zero {K : Type*} [Field K] [CharZero K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇))
    (hαX : (Δ ⟨(1, 0), 0⟩).left.1 = 0) (hαT : (Δ ⟨(0, 0), 1⟩).left.1 = 0)
    (hvT7 : (Δ ⟨(0, 0), 1⟩).left.2.x7 = 0)
    (hD : ∀ y : FavreN7 K, (Δ ⟨(0, y), 0⟩).left.2 = 0) : Δ = 0 := by
  have htx := congrArg Δ (snoblExt_bracket_t_x D₇)
  rw [Δ.apply_lie_eq_add] at htx
  have h10_right : (Δ ⟨(1, 0), 0⟩).right = 0 := by
    have h := congrArg (fun z : SnoblExt K D₇ ↦ z.right) htx
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk] at h
    rw [snoblExt_bracket_right, snoblExt_bracket_right, add_zero] at h
    exact h.symm
  have h10_snd : (Δ ⟨(1, 0), 0⟩).left.2 = 0 := by
    have hcent : (Δ ⟨(1, 0), 0⟩).left.2 ∈ LieAlgebra.center K (FavreN7 K) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro y
      have hxy := congrArg Δ (snoblExt_bracket_x_y D₇ y)
      rw [Δ.apply_lie_eq_add, map_zero] at hxy
      have h := congrArg (fun z : SnoblExt K D₇ ↦ z.left.2) hxy
      simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.snd_add] at h
      rw [snoblExt_bracket_left_snd, snoblExt_bracket_left_snd] at h
      rw [← lie_skew]; exact neg_eq_zero.mpr (by simpa [h10_right] using h)
    obtain ⟨c, hc⟩ := (mem_center_favreN7_iff _).mp hcent
    have hfixed := congrArg (fun z : SnoblExt K D₇ ↦ z.left.2) htx
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.snd_add] at hfixed
    rw [snoblExt_bracket_left_snd, snoblExt_bracket_left_snd] at hfixed
    have he7 : D₇ (e7 K) = 0 := by
      rw [← (favreDerivEquiv K).symm_apply_apply D₇, favreDerivEquiv_symm_apply,
        favreDerivOfVec_e7]
    rw [← hfixed, hc]; simp [map_smul, he7]
  have h10_zero : Δ ⟨(1, 0), 0⟩ = 0 :=
    LieAlgebra.SemiDirectSum.ext (Prod.ext hαX h10_snd) h10_right
  have hrel_0y : ∀ y : FavreN7 K,
      (Δ ⟨(0, D₇ y), 0⟩).left.1 = (Δ ⟨(0, y), 0⟩).left.1 ∧
        ⁅(Δ ⟨(0, 0), 1⟩).left.2, y⁆ = 0 := fun y ↦ by
    have h := congrArg Δ (snoblExt_bracket_t_y D₇ y)
    rw [Δ.apply_lie_eq_add] at h
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (fun z : SnoblExt K D₇ ↦ z.left.1) h
      simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.fst_add] at h1
      rw [snoblExt_bracket_left_fst, snoblExt_bracket_left_fst] at h1
      simpa using h1.symm
    · have h2 := congrArg (fun z : SnoblExt K D₇ ↦ z.left.2) h
      simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.snd_add] at h2
      rw [snoblExt_bracket_left_snd, snoblExt_bracket_left_snd] at h2
      simpa [snoblExtDeriv_t_right D₇ Δ, hD y, hD (D₇ y)] using h2
  have h0y_fst : ∀ y : FavreN7 K, (Δ ⟨(0, y), 0⟩).left.1 = 0 := by
    obtain ⟨k, hk⟩ := forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
      (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
      (by rw [finrank_favreN7]; omega) D₇
    have hpow : ∀ (m : ℕ) (y : FavreN7 K),
        (Δ ⟨(0, (((D₇ : Module.End K (FavreN7 K)) ^ m) y)), 0⟩).left.1 =
          (Δ ⟨(0, y), 0⟩).left.1 := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro y; rw [pow_succ', mul_apply_eq_comp]; exact (hrel_0y _).1.trans (ihm y)
    intro y; have h0 := hpow k y; rw [hk, LinearMap.zero_apply] at h0
    have hz : (⟨((0 : K), (0 : FavreN7 K)), (0 : K)⟩ : SnoblExt K D₇) = 0 := rfl
    rw [hz, map_zero] at h0; exact h0.symm
  have h0y_zero : ∀ y : FavreN7 K, Δ ⟨(0, y), 0⟩ = 0 := fun y ↦
    LieAlgebra.SemiDirectSum.ext (Prod.ext (h0y_fst y) (hD y)) (snoblExtDeriv_y_right D₇ Δ y)
  have hT_snd : (Δ ⟨(0, 0), 1⟩).left.2 = 0 := by
    have hcent : (Δ ⟨(0, 0), 1⟩).left.2 ∈ LieAlgebra.center K (FavreN7 K) :=
      (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun y ↦ by
        rw [← lie_skew]; exact neg_eq_zero.mpr (hrel_0y y).2
    obtain ⟨c, hc⟩ := (mem_center_favreN7_iff _).mp hcent
    have hc0 : c = 0 := by
      have h7 := congrArg FavreN7.x7 hc; rw [hvT7] at h7; simpa [e7_def] using h7.symm
    rw [hc, hc0, zero_smul]
  have hT_zero : Δ ⟨(0, 0), 1⟩ = 0 :=
    LieAlgebra.SemiDirectSum.ext (Prod.ext hαT hT_snd) (snoblExtDeriv_t_right D₇ Δ)
  refine LieDerivation.ext fun ⟨⟨a, y⟩, t⟩ ↦ ?_
  have hdecomp : (⟨⟨a, y⟩, t⟩ : SnoblExt K D₇) =
      a • ⟨⟨(1 : K), (0 : FavreN7 K)⟩, (0 : K)⟩ + ⟨⟨(0 : K), y⟩, (0 : K)⟩ +
        t • ⟨⟨(0 : K), (0 : FavreN7 K)⟩, (1 : K)⟩ :=
    LieAlgebra.SemiDirectSum.ext
      (Prod.ext (by simp only [LieAlgebra.SemiDirectSum.add_eq_mk,
        LieAlgebra.SemiDirectSum.smul_eq_mk, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring)
        (by simp only [LieAlgebra.SemiDirectSum.add_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
          Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, zero_add]))
      (by simp only [LieAlgebra.SemiDirectSum.add_eq_mk, LieAlgebra.SemiDirectSum.smul_eq_mk,
        smul_eq_mul]; ring)
  rw [hdecomp, map_add, map_add, map_smul, map_smul, h10_zero, h0y_zero y, hT_zero]; simp

private def snoblExtRestrictDeriv {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) :
    LieDerivation K (FavreN7 K) (FavreN7 K) where
  toLinearMap :=
    { toFun := fun y ↦ (Δ ⟨((0 : K), y), (0 : K)⟩).left.2
      map_add' := fun y₁ y₂ ↦ by
        have h : (⟨((0 : K), y₁ + y₂), (0 : K)⟩ : SnoblExt K D₇) =
            (⟨((0 : K), y₁), (0 : K)⟩ : SnoblExt K D₇) +
              (⟨((0 : K), y₂), (0 : K)⟩ : SnoblExt K D₇) :=
          LieAlgebra.SemiDirectSum.ext
            (Prod.ext (by simp [LieAlgebra.SemiDirectSum.add_eq_mk]) rfl)
            (by simp [LieAlgebra.SemiDirectSum.add_eq_mk])
        change (Δ ⟨((0 : K), y₁ + y₂), (0 : K)⟩).left.2 = _
        rw [h, map_add]; rfl
      map_smul' := fun c y ↦ by
        have h : (⟨((0 : K), c • y), (0 : K)⟩ : SnoblExt K D₇) =
            c • (⟨((0 : K), y), (0 : K)⟩ : SnoblExt K D₇) :=
          LieAlgebra.SemiDirectSum.ext
            (Prod.ext (by simp [LieAlgebra.SemiDirectSum.smul_eq_mk]) rfl)
            (by simp [LieAlgebra.SemiDirectSum.smul_eq_mk])
        change (Δ ⟨((0 : K), c • y), (0 : K)⟩).left.2 = _
        rw [h, map_smul]; rfl }
  leibniz' y₁ y₂ := by
    have hbr : (⟨((0 : K), ⁅y₁, y₂⁆), (0 : K)⟩ : SnoblExt K D₇) =
        ⁅(⟨((0 : K), y₁), (0 : K)⟩ : SnoblExt K D₇),
          (⟨((0 : K), y₂), (0 : K)⟩ : SnoblExt K D₇)⁆ :=
      LieAlgebra.SemiDirectSum.ext
        (Prod.ext (by rw [snoblExt_bracket_left_fst]; simp)
          (by rw [snoblExt_bracket_left_snd]; simp))
        (snoblExt_bracket_right D₇ _ _).symm
    change (Δ ⟨((0 : K), ⁅y₁, y₂⁆), (0 : K)⟩).left.2 =
      ⁅y₁, (Δ ⟨((0 : K), y₂), (0 : K)⟩).left.2⁆ - ⁅y₂, (Δ ⟨((0 : K), y₁), (0 : K)⟩).left.2⁆
    rw [hbr, Δ.apply_lie_eq_sub]
    change (⁅(⟨((0 : K), y₁), (0 : K)⟩ : SnoblExt K D₇), Δ ⟨((0 : K), y₂), (0 : K)⟩⁆ -
      ⁅(⟨((0 : K), y₂), (0 : K)⟩ : SnoblExt K D₇), Δ ⟨((0 : K), y₁), (0 : K)⟩⁆).left.2 = _
    rw [LieAlgebra.SemiDirectSum.sub_eq_mk, Prod.snd_sub, snoblExt_bracket_left_snd,
      snoblExt_bracket_left_snd]
    have hr₁ : (Δ ⟨(0, y₁), 0⟩).right = 0 := snoblExtDeriv_y_right D₇ Δ y₁
    have hr₂ : (Δ ⟨(0, y₂), 0⟩).right = 0 := snoblExtDeriv_y_right D₇ Δ y₂
    rw [hr₁, hr₂]
    simp only [zero_smul, add_zero, sub_zero]

private theorem snoblExtRestrictDeriv_add {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ₁ Δ₂ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) :
    snoblExtRestrictDeriv D₇ (Δ₁ + Δ₂) =
      snoblExtRestrictDeriv D₇ Δ₁ + snoblExtRestrictDeriv D₇ Δ₂ :=
  LieDerivation.ext fun _ ↦ rfl

private theorem snoblExtRestrictDeriv_smul {K : Type*} [CommRing K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (c : K)
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) :
    snoblExtRestrictDeriv D₇ (c • Δ) = c • snoblExtRestrictDeriv D₇ Δ :=
  LieDerivation.ext fun _ ↦ rfl

private theorem snoblExtRestrictDeriv_bracket {K : Type*} [Field K]
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K))
    (Δ : LieDerivation K (SnoblExt K D₇) (SnoblExt K D₇)) :
    ⁅snoblExtRestrictDeriv D₇ Δ, D₇⁆ =
      LieDerivation.ad K (FavreN7 K) (Δ ⟨(0, 0), 1⟩).left.2 := by
  refine LieDerivation.ext fun y ↦ ?_
  have h0 := congrArg Δ (snoblExt_bracket_t_y D₇ y)
  rw [Δ.apply_lie_eq_add] at h0
  have h := congrArg (fun z : SnoblExt K D₇ ↦ z.left.2) h0
  simp only [LieAlgebra.SemiDirectSum.add_eq_mk, Prod.snd_add] at h
  rw [snoblExt_bracket_left_snd, snoblExt_bracket_left_snd] at h
  simp only [snoblExtDeriv_t_right D₇ Δ, snoblExtDeriv_y_right D₇ Δ y, zero_smul, map_zero,
    add_zero, sub_zero, zero_lie, zero_add, one_smul] at h
  rw [LieDerivation.lie_apply, LieDerivation.ad_apply_apply]
  change (Δ ⟨(0, D₇ y), 0⟩).left.2 - D₇ (Δ ⟨(0, y), 0⟩).left.2 = ⁅(Δ ⟨(0, 0), 1⟩).left.2, y⁆
  rw [← h]; abel

private theorem lie_favreOuterNonCentralDeriv_of_b4_zero {K : Type*} [CommRing K]
    (v : Fin 10 → K) (hv6 : v 6 = 0) :
    ⁅favreDerivOfVec K v, favreOuterNonCentralDeriv K⁆ =
      LieDerivation.ad K (FavreN7 K) (v 0 • e6 K) := by
  apply (favreDerivEquiv K).injective; ext i
  fin_cases i <;>
    simp [favreOuterNonCentralDeriv_def, favreDerivEquiv_apply, hv6] <;>
    simp [e1_def, e2_def, e6_def, e7_def]

private noncomputable def snoblExtR1EquivFun (K : Type*) [Field K] [CharZero K] :
    LieDerivation K (SnoblExt K 0) (SnoblExt K 0) ≃ₗ[K] (K × K × K × (Fin 10 → K)) :=
  let toF : LieDerivation K (SnoblExt K 0) (SnoblExt K 0) →ₗ[K] (K × K × K × (Fin 10 → K)) :=
    { toFun := fun Δ ↦
        ((Δ ⟨(1, 0), 0⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.2.x7,
          favreDerivEquiv K (snoblExtRestrictDeriv 0 Δ))
      map_add' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_add, map_add, Prod.mk_add_mk]; rfl
      map_smul' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_smul, map_smul, Prod.smul_mk]; rfl }
  let hbr_inv : ∀ (c7 : K) (v : Fin 10 → K),
      ⁅favreDerivOfVec K v, (0 : LieDerivation K (FavreN7 K) (FavreN7 K))⁆ =
        LieDerivation.ad K (FavreN7 K) (c7 • e7 K) := fun c7 v ↦ by
    rw [lie_zero]; ext y <;> simp [e7_def]
  let invF : (K × K × K × (Fin 10 → K)) → LieDerivation K (SnoblExt K 0) (SnoblExt K 0) :=
    fun ⟨αX, αT, c7, v⟩ ↦
      snoblExtDerivOfData 0 αX αT (c7 • e7 K) (favreDerivOfVec K v) (hbr_inv c7 v)
  have hright : ∀ w : K × K × K × (Fin 10 → K), toF (invF w) = w := by
    rintro ⟨αX, αT, c7, v⟩
    have hrest : snoblExtRestrictDeriv 0 (invF (αX, αT, c7, v)) = favreDerivOfVec K v := by
      refine LieDerivation.ext fun y ↦ ?_
      change (snoblExtDerivOfData 0 αX αT (c7 • e7 K) (favreDerivOfVec K v) (hbr_inv c7 v)
        ⟨(0, y), 0⟩).left.2 = favreDerivOfVec K v y
      rw [snoblExtDerivOfData_apply, zero_smul, add_zero]
    have hv_eq : favreDerivEquiv K (snoblExtRestrictDeriv 0 (invF (αX, αT, c7, v))) = v := by
      rw [hrest, ← favreDerivEquiv_symm_apply]; exact (favreDerivEquiv K).apply_symm_apply v
    refine Prod.ext
      (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
          ring)
      (Prod.ext
        (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
            ring)
        (Prod.ext
          (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply,
                map_zero, zero_add, one_smul, FavreN7.smul_x7, e7_def, smul_eq_mul, mul_one])
          hv_eq))
  have hinj : Function.Injective toF := by
    intro Δ₁ Δ₂ hEq; rw [← sub_eq_zero]
    have hΔ : toF (Δ₁ - Δ₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hΔ1 : (Δ₁ - Δ₂) ⟨(1, 0), 0⟩ |>.left.1 = 0 := congrArg Prod.fst hΔ
    have hΔ2 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.1 = 0 := congrArg (fun p ↦ p.2.1) hΔ
    have hΔ3 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.2.x7 = 0 := congrArg (fun p ↦ p.2.2.1) hΔ
    have hΔ4 : favreDerivEquiv K (snoblExtRestrictDeriv 0 (Δ₁ - Δ₂)) = 0 :=
      congrArg (fun p ↦ p.2.2.2) hΔ
    refine snoblExtDeriv_eq_zero_of_coords_zero 0 (Δ₁ - Δ₂) hΔ1 hΔ2 hΔ3 (fun y ↦ ?_)
    have hD0 : snoblExtRestrictDeriv 0 (Δ₁ - Δ₂) = 0 :=
      (favreDerivEquiv K).injective (hΔ4.trans (map_zero _).symm)
    exact congrArg (fun E : LieDerivation K (FavreN7 K) (FavreN7 K) ↦ E y) hD0
  LinearEquiv.ofBijective toF ⟨hinj, fun w ↦ ⟨invF w, hright w⟩⟩

private noncomputable def snoblExtR2EquivFun (K : Type*) [Field K] [CharZero K] :
    LieDerivation K (SnoblExt K (favreOuterNonCentralDeriv K))
      (SnoblExt K (favreOuterNonCentralDeriv K)) ≃ₗ[K] (K × K × K × (Fin 9 → K)) :=
  let d₃ := favreOuterNonCentralDeriv K
  let proj9 : (Fin 10 → K) →ₗ[K] (Fin 9 → K) :=
    { toFun := fun v ↦ ![v 0, v 1, v 2, v 3, v 4, v 5, v 7, v 8, v 9]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let lift10 : (Fin 9 → K) → (Fin 10 → K) := fun u ↦
    ![u 0, u 1, u 2, u 3, u 4, u 5, 0, u 6, u 7, u 8]
  let toF : LieDerivation K (SnoblExt K d₃) (SnoblExt K d₃) →ₗ[K]
      (K × K × K × (Fin 9 → K)) :=
    { toFun := fun Δ ↦
        ((Δ ⟨(1, 0), 0⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.2.x7,
          proj9 (favreDerivEquiv K (snoblExtRestrictDeriv d₃ Δ)))
      map_add' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_add, map_add, Prod.mk_add_mk]; rfl
      map_smul' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_smul, map_smul, Prod.smul_mk]; rfl }
  let hbr_inv : ∀ (c7 : K) (u : Fin 9 → K),
      ⁅favreDerivOfVec K (lift10 u), d₃⁆ =
        LieDerivation.ad K (FavreN7 K) (u 0 • e6 K + c7 • e7 K) := fun c7 u ↦ by
    rw [lie_favreOuterNonCentralDeriv_of_b4_zero (lift10 u) rfl]
    have had7 : LieDerivation.ad K (FavreN7 K) (e7 K) = 0 := by ext y <;> simp [e7_def]
    simp [lift10, had7]
  let invF : (K × K × K × (Fin 9 → K)) → LieDerivation K (SnoblExt K d₃) (SnoblExt K d₃) :=
    fun ⟨αX, αT, c7, u⟩ ↦
      snoblExtDerivOfData d₃ αX αT (u 0 • e6 K + c7 • e7 K)
        (favreDerivOfVec K (lift10 u)) (hbr_inv c7 u)
  have hright : ∀ w : K × K × K × (Fin 9 → K), toF (invF w) = w := by
    rintro ⟨αX, αT, c7, u⟩
    have hrest : snoblExtRestrictDeriv d₃ (invF (αX, αT, c7, u)) =
        favreDerivOfVec K (lift10 u) := by
      refine LieDerivation.ext fun y ↦ ?_
      change (snoblExtDerivOfData d₃ αX αT (u 0 • e6 K + c7 • e7 K)
        (favreDerivOfVec K (lift10 u)) (hbr_inv c7 u) ⟨(0, y), 0⟩).left.2 =
        favreDerivOfVec K (lift10 u) y
      rw [snoblExtDerivOfData_apply, zero_smul, add_zero]
    have hv_eq : favreDerivEquiv K (snoblExtRestrictDeriv d₃ (invF (αX, αT, c7, u))) =
        lift10 u := by
      rw [hrest, ← favreDerivEquiv_symm_apply]
      exact (favreDerivEquiv K).apply_symm_apply (lift10 u)
    have hu_eq : proj9 (favreDerivEquiv K (snoblExtRestrictDeriv d₃ (invF (αX, αT, c7, u)))) =
        u := by
      rw [hv_eq]; ext i; fin_cases i <;> rfl
    refine Prod.ext
      (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
          ring)
      (Prod.ext
        (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
            ring)
        (Prod.ext
          (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply,
                map_zero, zero_add, one_smul, FavreN7.add_x7, FavreN7.smul_x7, e6_def, e7_def,
                smul_eq_mul, mul_zero, mul_one, zero_add])
          hu_eq))
  have hinj : Function.Injective toF := by
    intro Δ₁ Δ₂ hEq; rw [← sub_eq_zero]
    have hΔ : toF (Δ₁ - Δ₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hΔ1 : (Δ₁ - Δ₂) ⟨(1, 0), 0⟩ |>.left.1 = 0 := congrArg Prod.fst hΔ
    have hΔ2 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.1 = 0 := congrArg (fun p ↦ p.2.1) hΔ
    have hΔ3 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.2.x7 = 0 := congrArg (fun p ↦ p.2.2.1) hΔ
    have hproj : proj9 (favreDerivEquiv K (snoblExtRestrictDeriv d₃ (Δ₁ - Δ₂))) = 0 :=
      congrArg (fun p ↦ p.2.2.2) hΔ
    refine snoblExtDeriv_eq_zero_of_coords_zero d₃ (Δ₁ - Δ₂) hΔ1 hΔ2 hΔ3 (fun y ↦ ?_)
    let v := favreDerivEquiv K (snoblExtRestrictDeriv d₃ (Δ₁ - Δ₂))
    have hv6 : v 6 = 0 := by
      rw [← mem_ker_outerBracketNonCentralMap_iff K, LinearMap.mem_ker,
        outerBracketNonCentralMap_apply, snoblExtRestrictDeriv_bracket]
      exact LieDerivation.outerMk_ad _
    have hv0 : v = 0 := by
      ext i; fin_cases i <;>
        first
        | exact hv6 | exact congrFun hproj 0 | exact congrFun hproj 1
        | exact congrFun hproj 2 | exact congrFun hproj 3 | exact congrFun hproj 4
        | exact congrFun hproj 5 | exact congrFun hproj 6 | exact congrFun hproj 7
        | exact congrFun hproj 8
    have hD0 : snoblExtRestrictDeriv d₃ (Δ₁ - Δ₂) = 0 :=
      (favreDerivEquiv K).injective (hv0.trans (map_zero _).symm)
    exact congrArg (fun E : LieDerivation K (FavreN7 K) (FavreN7 K) ↦ E y) hD0
  LinearEquiv.ofBijective toF ⟨hinj, fun w ↦ ⟨invF w, hright w⟩⟩

private noncomputable def snoblExtR2CentralEquivFun (K : Type*) [Field K] [CharZero K] :
    LieDerivation K (SnoblExt K (favreCentralDeriv2 K))
      (SnoblExt K (favreCentralDeriv2 K)) ≃ₗ[K] (K × K × K × (Fin 10 → K)) :=
  let d₂ := favreCentralDeriv2 K
  let toF : LieDerivation K (SnoblExt K d₂) (SnoblExt K d₂) →ₗ[K]
      (K × K × K × (Fin 10 → K)) :=
    { toFun := fun Δ ↦
        ((Δ ⟨(1, 0), 0⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.1, (Δ ⟨(0, 0), 1⟩).left.2.x7,
          favreDerivEquiv K (snoblExtRestrictDeriv d₂ Δ))
      map_add' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_add, map_add, Prod.mk_add_mk]; rfl
      map_smul' := fun _ _ ↦ by
        simp only [snoblExtRestrictDeriv_smul, map_smul, Prod.smul_mk]; rfl }
  let hbr_inv : ∀ (c7 : K) (v : Fin 10 → K),
      ⁅favreDerivOfVec K v, d₂⁆ =
        LieDerivation.ad K (FavreN7 K) ((2 * v 6) • e6 K + c7 • e7 K) := fun c7 v ↦ by
    rw [lie_favreCentralDeriv2_eq_ad]
    have hv6 : (favreDerivEquiv K (favreDerivOfVec K v)) 6 = v 6 := by
      simpa using congrFun ((favreDerivEquiv K).apply_symm_apply v) 6
    have had7 : LieDerivation.ad K (FavreN7 K) (e7 K) = 0 := by ext y <;> simp [e7_def]
    simp [hv6, had7]
  let invF : (K × K × K × (Fin 10 → K)) → LieDerivation K (SnoblExt K d₂) (SnoblExt K d₂) :=
    fun ⟨αX, αT, c7, v⟩ ↦
      snoblExtDerivOfData d₂ αX αT ((2 * v 6) • e6 K + c7 • e7 K)
        (favreDerivOfVec K v) (hbr_inv c7 v)
  have hright : ∀ w : K × K × K × (Fin 10 → K), toF (invF w) = w := by
    rintro ⟨αX, αT, c7, v⟩
    have hrest : snoblExtRestrictDeriv d₂ (invF (αX, αT, c7, v)) = favreDerivOfVec K v := by
      refine LieDerivation.ext fun y ↦ ?_
      change (snoblExtDerivOfData d₂ αX αT ((2 * v 6) • e6 K + c7 • e7 K)
        (favreDerivOfVec K v) (hbr_inv c7 v) ⟨(0, y), 0⟩).left.2 = favreDerivOfVec K v y
      rw [snoblExtDerivOfData_apply, zero_smul, add_zero]
    have hv_eq : favreDerivEquiv K (snoblExtRestrictDeriv d₂ (invF (αX, αT, c7, v))) = v := by
      rw [hrest, ← favreDerivEquiv_symm_apply]; exact (favreDerivEquiv K).apply_symm_apply v
    refine Prod.ext
      (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
          ring)
      (Prod.ext
        (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply]
            ring)
        (Prod.ext
          (by simp only [toF, invF, LinearMap.coe_mk, AddHom.coe_mk, snoblExtDerivOfData_apply,
                map_zero, zero_add, one_smul, FavreN7.add_x7, FavreN7.smul_x7, e6_def, e7_def,
                smul_eq_mul, mul_zero, mul_one, zero_add])
          hv_eq))
  have hinj : Function.Injective toF := by
    intro Δ₁ Δ₂ hEq; rw [← sub_eq_zero]
    have hΔ : toF (Δ₁ - Δ₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hΔ1 : (Δ₁ - Δ₂) ⟨(1, 0), 0⟩ |>.left.1 = 0 := congrArg Prod.fst hΔ
    have hΔ2 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.1 = 0 := congrArg (fun p ↦ p.2.1) hΔ
    have hΔ3 : (Δ₁ - Δ₂) ⟨(0, 0), 1⟩ |>.left.2.x7 = 0 := congrArg (fun p ↦ p.2.2.1) hΔ
    have hΔ4 : favreDerivEquiv K (snoblExtRestrictDeriv d₂ (Δ₁ - Δ₂)) = 0 :=
      congrArg (fun p ↦ p.2.2.2) hΔ
    refine snoblExtDeriv_eq_zero_of_coords_zero d₂ (Δ₁ - Δ₂) hΔ1 hΔ2 hΔ3 (fun y ↦ ?_)
    have hD0 : snoblExtRestrictDeriv d₂ (Δ₁ - Δ₂) = 0 :=
      (favreDerivEquiv K).injective (hΔ4.trans (map_zero _).symm)
    exact congrArg (fun E : LieDerivation K (FavreN7 K) (FavreN7 K) ↦ E y) hD0
  LinearEquiv.ofBijective toF ⟨hinj, fun w ↦ ⟨invF w, hright w⟩⟩

/-- Omirov's derivation-algebra dimension for $R_1$:
$\dim \mathrm{Der}(R_1) = 13$ over any field `K` of characteristic zero. -/
theorem finrank_derivation_snoblR1 (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LieDerivation K (snoblR1 K) (snoblR1 K)) = 13 := by
  have hψ : (derivX K).lineHom = (prodDeriv (idDeriv K K) 0).lineHom := by
    congr 1; refine LieDerivation.ext fun p ↦ ?_; simp [derivX_apply]
  refine (congrArg (fun ψ : K →ₗ⁅K⁆ LieDerivation K (N8 K) (N8 K) ↦
    Module.finrank K (LieDerivation K ((N8 K) ⋊⁅ψ⁆ K) ((N8 K) ⋊⁅ψ⁆ K))) hψ).trans ?_
  rw [(snoblExtR1EquivFun K).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

/-- Omirov's derivation-algebra dimension for $R_2$ (formed with the non-central outer derivation
$d_3 : e_2 \mapsto e_6,\, e_3 \mapsto e_7$):
$\dim \mathrm{Der}(R_2) = 12$ over any field `K` of characteristic zero. -/
theorem finrank_derivation_snoblR2 (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LieDerivation K (snoblR2 K) (snoblR2 K)) = 12 := by
  have hψ : (derivX K + derivD3 K).lineHom =
      (prodDeriv (idDeriv K K) (favreOuterNonCentralDeriv K)).lineHom := by
    congr 1; refine LieDerivation.ext fun p ↦ ?_; simp [derivX_apply, derivD3_apply]
  refine (congrArg (fun ψ : K →ₗ⁅K⁆ LieDerivation K (N8 K) (N8 K) ↦
    Module.finrank K (LieDerivation K ((N8 K) ⋊⁅ψ⁆ K) ((N8 K) ⋊⁅ψ⁆ K))) hψ).trans ?_
  rw [(snoblExtR2EquivFun K).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

/-- Section 3 clarification verification: forming the extension $R_{2,\mathrm{central}}$ with the
outer central derivation $d_2 : e_2 \mapsto e_7$ yields
$\dim \mathrm{Der}(R_{2,\mathrm{central}}) = 13$ rather than $12$, because
$[D, d_2] \in \mathrm{IDer}(\mathfrak{n}_7)$ for every derivation $D$ of `FavreN7 K`. -/
theorem finrank_derivation_snoblR2Central (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (LieDerivation K (snoblR2Central K) (snoblR2Central K)) = 13 := by
  have hψ : (derivX K + derivD2 K).lineHom =
      (prodDeriv (idDeriv K K) (favreCentralDeriv2 K)).lineHom := by
    congr 1; refine LieDerivation.ext fun p ↦ ?_; simp [derivX_apply, derivD2_apply]
  refine (congrArg (fun ψ : K →ₗ⁅K⁆ LieDerivation K (N8 K) (N8 K) ↦
    Module.finrank K (LieDerivation K ((N8 K) ⋊⁅ψ⁆ K) ((N8 K) ⋊⁅ψ⁆ K))) hψ).trans ?_
  rw [(snoblExtR2CentralEquivFun K).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

/-- Second proof that `snoblR1 K` and `snoblR2 K` are non-isomorphic over any field `K` of
characteristic zero, via Omirov's derivation-algebra dimension invariant (`13 ≠ 12`). -/
theorem isEmpty_lieEquiv_snoblR1_snoblR2_via_derivation (K : Type*) [Field K] [CharZero K] :
    IsEmpty (snoblR1 K ≃ₗ⁅K⁆ snoblR2 K) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := (lieDerivationCongr e).toLinearEquiv.finrank_eq
  rw [finrank_derivation_snoblR1 K, finrank_derivation_snoblR2 K] at hdim; omega

end Papers.arxiv_2203_10271

end
