module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Regime3Sets

import Papers.arxiv_2204_11364.PolyUtil
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regime 3 Interference Alignment and Simultaneous Non-Vanishing (`K - U + 1 < U < K - 1`)

Explicit zero-forcing interference-alignment key vectors `regime3A`, second-round left-null vectors
`regime3S`, full-rank security verification, null-space alignment verification, and simultaneous
Schwartz–Zippel existence theorem `exists_regime3_coding` for Regime 3 (`K - U + 1 < U < K - 1`)
of `arXiv:2204.11364`, Section IV.C.

## Main declarations

- Bottom-diagonal matrix predicate: `IsRegime3GMat`, `isRegime3GMat_iff`, `isRegime3GMat_eval`.
- Key and decoding vectors: `regime3A`, `regime3A_def`, `regime3A_g1Set`, `regime3A_g2Set`,
  `regime3A_g3Set`, `regime3A_of_notMem`, `regime3A_zeroForce`, `regime3S`, `regime3S_def`,
  `regime3S_of_lt`, `regime3S_of_ge`.
- Verification and existence theorem: `regime3A_fullRank`, `regime3S_dotProduct_regime3A`,
  `regime3A_nullRank`, `exists_regime3_coding`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.C (`\label{sub:U>S U<K-1}`, lines 1346–1665): unit vectors `\Gc_1`
    (`\eqref{eq:first class unit vector}`, `regime3A_g1Set`), i.i.d. columns `\Gc_2`
    (`\eqref{eq:class 1,1}`–`\eqref{eq:class 1,2}`, `regime3A_g2Set`), zero-forcing combinations
    `\Gc_3` (`\eqref{eq:value of aij first case}`, `\eqref{eq:value of aij second case}`,
    `regime3A_g3Set`, `regime3A_zeroForce`), full-rank security (`\eqref{eq:full rank constraint}`,
    `regime3A_fullRank`), null-space alignment (`\eqref{eq:constraint of a for null space}`,
    `regime3S_dotProduct_regime3A`, `regime3A_nullRank`), and simultaneous Schwartz–Zippel
    existence combining Lemma 3 (`det_regime3DecPoly_ne_zero`) (`exists_regime3_coding`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_11364

universe u

/-! ### 1. Bottom-diagonal structure, zero-forcing key vectors, and null vectors -/

section AlignmentConstruction

/-- Structural property of `G : Matrix (Fin U) (Fin U) E`: below row `K - U`, every off-diagonal
entry vanishes (`G r c = 0` for `K - U ≤ r.1` and `r ≠ c`). -/
def IsRegime3GMat (K U : ℕ) {E : Type*} [Zero E] (G : Matrix (Fin U) (Fin U) E) : Prop :=
  ∀ r c : Fin U, K - U ≤ r.1 → r ≠ c → G r c = 0

/-- Unfolding equivalence for `IsRegime3GMat`. -/
theorem isRegime3GMat_iff (K U : ℕ) {E : Type*} [Zero E] (G : Matrix (Fin U) (Fin U) E) :
    IsRegime3GMat K U G ↔ ∀ r c : Fin U, K - U ≤ r.1 → r ≠ c → G r c = 0 :=
  Iff.rfl

/-- Every specialization `(regime3GPolyMat E K U).map (MvPolynomial.eval v)` satisfies
`IsRegime3GMat K U`. -/
theorem isRegime3GMat_eval {E : Type*} [CommRing E] (K U : ℕ) (v : Regime3Var K U → E) :
    IsRegime3GMat K U ((regime3GPolyMat E K U).map (MvPolynomial.eval v)) := by
  intro r c hr hrc
  have hnot : ¬ r.1 < K - U := Nat.not_lt.mpr hr
  simp [Matrix.map_apply, regime3GPolyMat_apply, hnot, hrc]

/-- Zero-forcing Regime 3 key-coding vectors `a_V ∈ E^U` built from `G : Matrix (Fin U) (Fin U) E`:
`e_c` on `regime3G1Set c`, `G.col c` on `regime3G2Set c`, zero-forced difference
`G piv p.1.2 • G.col p.1.1 - G piv p.1.1 • G.col p.1.2` on `regime3G3Set p`, and `0` outside
`regime3ActiveV`. -/
def regime3A {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E)
    (V : GroupSubset K (K - U + 1)) : Fin U → E :=
  if h1 : ∃ c : Fin U, regime3G1Set hUK_lt c = V then
    Pi.single h1.choose 1
  else if h2 : ∃ c : Fin U, regime3G2Set hU_gt hUK_lt c = V then
    G.col h2.choose
  else if h3 : ∃ p : Regime3G3Pair K U, regime3G3Set hU_gt hUK_lt p = V then
    let p := h3.choose
    let piv : Fin U := ⟨K - U - 1, by omega⟩
    G piv p.1.2 • G.col p.1.1 - G piv p.1.1 • G.col p.1.2
  else 0

/-- Unfolding formula for `regime3A`. -/
theorem regime3A_def {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E)
    (V : GroupSubset K (K - U + 1)) :
    regime3A hU_gt hUK_lt G V =
      if h1 : ∃ c : Fin U, regime3G1Set hUK_lt c = V then
        Pi.single h1.choose 1
      else if h2 : ∃ c : Fin U, regime3G2Set hU_gt hUK_lt c = V then
        G.col h2.choose
      else if h3 : ∃ p : Regime3G3Pair K U, regime3G3Set hU_gt hUK_lt p = V then
        let p := h3.choose
        let piv : Fin U := ⟨K - U - 1, by omega⟩
        G piv p.1.2 • G.col p.1.1 - G piv p.1.1 • G.col p.1.2
      else 0 := by
  rfl

/-- Evaluation of `regime3A` on `\mathcal{G}_1`: `Pi.single c 1`. -/
@[simp] theorem regime3A_g1Set {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (c : Fin U) :
    regime3A hU_gt hUK_lt G (regime3G1Set hUK_lt c) = Pi.single c 1 := by
  rw [regime3A_def]
  have h1 : ∃ c' : Fin U, regime3G1Set hUK_lt c' = regime3G1Set hUK_lt c := ⟨c, rfl⟩
  rw [dite_eq_left h1, regime3G1Set_injective hUK_lt h1.choose_spec]

/-- Evaluation of `regime3A` on `\mathcal{G}_2`: `G.col c`. -/
@[simp] theorem regime3A_g2Set {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (c : Fin U) :
    regime3A hU_gt hUK_lt G (regime3G2Set hU_gt hUK_lt c) = G.col c := by
  rw [regime3A_def]
  have hnot1 : ¬ ∃ c' : Fin U, regime3G1Set hUK_lt c' = regime3G2Set hU_gt hUK_lt c := by
    rintro ⟨c', hc'⟩
    have hm1 : regime3G2Set hU_gt hUK_lt c ∈ regime3G1 hUK_lt := by
      rw [regime3G1_def, ← hc']; exact Finset.mem_image_of_mem _ (Finset.mem_univ c')
    have hm2 : regime3G2Set hU_gt hUK_lt c ∈ regime3G2 hU_gt hUK_lt := by
      rw [regime3G2_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
    exact Finset.disjoint_left.mp (disjoint_regime3G1_regime3G2 hU_gt hUK_lt) hm1 hm2
  have h2 : ∃ c' : Fin U, regime3G2Set hU_gt hUK_lt c' = regime3G2Set hU_gt hUK_lt c := ⟨c, rfl⟩
  rw [dite_eq_right hnot1, dite_eq_left h2, regime3G2Set_injective hU_gt hUK_lt h2.choose_spec]

/-- Evaluation of `regime3A` on `\mathcal{G}_3`: zero-forced combination
`G piv p.1.2 • G.col p.1.1 - G piv p.1.1 • G.col p.1.2`. -/
@[simp] theorem regime3A_g3Set {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (p : Regime3G3Pair K U) :
    regime3A hU_gt hUK_lt G (regime3G3Set hU_gt hUK_lt p) =
      G ⟨K - U - 1, by omega⟩ p.1.2 • G.col p.1.1 -
        G ⟨K - U - 1, by omega⟩ p.1.1 • G.col p.1.2 := by
  rw [regime3A_def]
  have hm3 : regime3G3Set hU_gt hUK_lt p ∈ regime3G3 hU_gt hUK_lt := by
    rw [regime3G3_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hnot1 : ¬ ∃ c' : Fin U, regime3G1Set hUK_lt c' = regime3G3Set hU_gt hUK_lt p := by
    rintro ⟨c', hc'⟩
    have hm1 : regime3G3Set hU_gt hUK_lt p ∈ regime3G1 hUK_lt := by
      rw [regime3G1_def, ← hc']; exact Finset.mem_image_of_mem _ (Finset.mem_univ c')
    exact Finset.disjoint_left.mp (disjoint_regime3G1_regime3G3 hU_gt hUK_lt) hm1 hm3
  have hnot2 : ¬ ∃ c' : Fin U, regime3G2Set hU_gt hUK_lt c' = regime3G3Set hU_gt hUK_lt p := by
    rintro ⟨c', hc'⟩
    have hm2 : regime3G3Set hU_gt hUK_lt p ∈ regime3G2 hU_gt hUK_lt := by
      rw [regime3G2_def, ← hc']; exact Finset.mem_image_of_mem _ (Finset.mem_univ c')
    exact Finset.disjoint_left.mp (disjoint_regime3G2_regime3G3 hU_gt hUK_lt) hm2 hm3
  have h3 : ∃ p' : Regime3G3Pair K U, regime3G3Set hU_gt hUK_lt p' = regime3G3Set hU_gt hUK_lt p :=
    ⟨p, rfl⟩
  rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left h3,
    regime3G3Set_injective hU_gt hUK_lt h3.choose_spec]

/-- Evaluation of `regime3A` outside `regime3ActiveV` vanishes identically. -/
theorem regime3A_of_notMem {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E)
    {V : GroupSubset K (K - U + 1)} (hV : V ∉ regime3ActiveV hU_gt hUK_lt) :
    regime3A hU_gt hUK_lt G V = 0 := by
  rw [regime3ActiveV_def, Finset.mem_union, Finset.mem_union] at hV
  have hnot1 : ¬ ∃ c : Fin U, regime3G1Set hUK_lt c = V := by
    rintro ⟨c, rfl⟩; apply hV; left; left; rw [regime3G1_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hnot2 : ¬ ∃ c : Fin U, regime3G2Set hU_gt hUK_lt c = V := by
    rintro ⟨c, rfl⟩; apply hV; left; right; rw [regime3G2_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hnot3 : ¬ ∃ p : Regime3G3Pair K U, regime3G3Set hU_gt hUK_lt p = V := by
    rintro ⟨p, rfl⟩; apply hV; right; rw [regime3G3_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
  rw [regime3A_def, dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3]

/-- Zero-forcing identity: every `\mathcal{G}_3` vector has zero entry at pivot coordinate
`⟨K - U - 1, _⟩`. -/
@[simp] theorem regime3A_zeroForce {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (p : Regime3G3Pair K U) :
    regime3A hU_gt hUK_lt G (regime3G3Set hU_gt hUK_lt p) ⟨K - U - 1, by omega⟩ = 0 := by
  rw [regime3A_g3Set]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  ring

/-- Second-round left null vectors `s_k ∈ E^U` determined by `G : Matrix (Fin U) (Fin U) E`:
cofactor null vector of `G \ col k` for `k ∈ Block1`, and `e_{k - (K - U)}` for `K - U ≤ k`. -/
def regime3S {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (k : Fin K) : Fin U → E :=
  if hk : k.1 < K - U then
    cofactorNullVecFin (by omega) (G.submatrix id (colDelete (by omega) ⟨k.1, by omega⟩))
  else Pi.single ⟨k.1 - (K - U), by omega⟩ 1

/-- Unfolding formula for `regime3S`. -/
theorem regime3S_def {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (k : Fin K) :
    regime3S hU_gt hUK_lt G k =
      if hk : k.1 < K - U then
        cofactorNullVecFin (by omega) (G.submatrix id (colDelete (by omega) ⟨k.1, by omega⟩))
      else Pi.single ⟨k.1 - (K - U), by omega⟩ 1 := by
  rfl

/-- Evaluation of `regime3S` on `regime3Block1` (`k.1 < K - U`). -/
theorem regime3S_of_lt {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) {k : Fin K} (hk : k.1 < K - U) :
    regime3S hU_gt hUK_lt G k =
      cofactorNullVecFin (by omega) (G.submatrix id (colDelete (by omega) ⟨k.1, by omega⟩)) := by
  rw [regime3S_def, dite_eq_left hk]

/-- Evaluation of `regime3S` outside `regime3Block1` (`K - U ≤ k.1`). -/
theorem regime3S_of_ge {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) {k : Fin K} (hk : K - U ≤ k.1) :
    regime3S hU_gt hUK_lt G k = Pi.single ⟨k.1 - (K - U), by omega⟩ 1 := by
  rw [regime3S_def, dite_eq_right (Nat.not_lt.mpr hk)]

end AlignmentConstruction

/-! ### 2. Full-rank security, null-space orthogonality, and rank `U - 1` -/

section AlignmentRanks

/-- **Round-1 full-rank security (`\eqref{eq:full rank constraint}`):** for every user `k : Fin K`,
the key vectors `a_V` known by `k` span `E^U` whenever `G.det ≠ 0` and all pivot-row entries
`G ⟨K - U - 1, _⟩ c` are nonzero. -/
theorem regime3A_fullRank {E : Type*} [Field E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) (G : Matrix (Fin U) (Fin U) E) (hG_det : G.det ≠ 0)
    (hG_piv : ∀ c : Fin U, G ⟨K - U - 1, by omega⟩ c ≠ 0) (k : Fin K) :
    (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦
      regime3A hU_gt hUK_lt G V.1 j).rank = U := by
  classical
  let M : Matrix (Fin U) (UserKeySubset K (K - U + 1) k) E :=
    Matrix.of fun j V ↦ regime3A hU_gt hUK_lt G V.1 j
  refine ((Matrix.rank_eq_card_iff_vecMul_injective M).mpr ?_).trans (Fintype.card_fin U)
  change Function.Injective M.vecMulLinear; rw [injective_iff_map_eq_zero]; intro v hv
  have hdot (V : GroupSubset K (K - U + 1)) (hkV : k ∈ V.1) :
      v ⬝ᵥ regime3A hU_gt hUK_lt G V = 0 := by
    simpa [M, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congr_fun hv ⟨V, hkV⟩
  have hinjG : Function.Injective G.vecMulLinear :=
    (Matrix.rank_eq_card_iff_vecMul_injective G).mp
      (by simpa using Matrix.rank_of_det_ne_zero hG_det)
  by_cases hk1 : k.1 < K - U
  · ext c
    have hk_mem : k ∈ (regime3G1Set hUK_lt c).1 :=
      (mem_regime3G1Set_iff hUK_lt c k).mpr (Or.inl hk1)
    have h0 := hdot (regime3G1Set hUK_lt c) hk_mem
    rwa [regime3A_g1Set, dotProduct_single, mul_one] at h0
  · by_cases hk2 : k.1 < 2 * (K - U)
    · have hG_vecMul : G.vecMulLinear v = 0 := funext fun c ↦ by
        have hk_mem : k ∈ (regime3G2Set hU_gt hUK_lt c).1 :=
          (mem_regime3G2Set_iff hU_gt hUK_lt c k).mpr (Or.inr ⟨Nat.not_lt.mp hk1, hk2⟩)
        have h0 := hdot (regime3G2Set hU_gt hUK_lt c) hk_mem
        rw [regime3A_g2Set] at h0; exact h0
      exact (injective_iff_map_eq_zero G.vecMulLinear).mp hinjG v hG_vecMul
    · let ck : Fin U := ⟨k.1 - (K - U), by omega⟩
      have hck_ge : K - U ≤ ck.1 := by dsimp [ck]; omega
      have huser : regime3G2User hU_gt hUK_lt ck = k := by
        have hnot : ¬ ck.1 < K - U := Nat.not_lt.mpr hck_ge
        exact Fin.ext (by simp [regime3G2User_def, hnot, ck]; omega)
      have hv_ck : v ⬝ᵥ G.col ck = 0 := by
        have hk_mem : k ∈ (regime3G2Set hU_gt hUK_lt ck).1 :=
          (mem_regime3G2Set_iff hU_gt hUK_lt ck k).mpr (Or.inl huser.symm)
        have h0 := hdot (regime3G2Set hU_gt hUK_lt ck) hk_mem
        rwa [regime3A_g2Set] at h0
      have hpiv_ne : G ⟨K - U - 1, by omega⟩ ck ≠ 0 := hG_piv ck
      have hG_vecMul : G.vecMulLinear v = 0 := funext fun c ↦ by
        rcases lt_trichotomy c ck with hlt | rfl | hgt
        · let p : Regime3G3Pair K U := ⟨(c, ck), hlt, hck_ge⟩
          have hk_mem : k ∈ (regime3G3Set hU_gt hUK_lt p).1 :=
            (mem_regime3G3Set_iff hU_gt hUK_lt p k).mpr (Or.inr (Or.inl huser.symm))
          have h0 := hdot (regime3G3Set hU_gt hUK_lt p) hk_mem
          rw [regime3A_g3Set, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, hv_ck, mul_zero, sub_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hpiv_ne
        · exact hv_ck
        · let p : Regime3G3Pair K U :=
            ⟨(ck, c), hgt, Nat.le_trans hck_ge (Fin.lt_def.mp hgt).le⟩
          have hk_mem : k ∈ (regime3G3Set hU_gt hUK_lt p).1 :=
            (mem_regime3G3Set_iff hU_gt hUK_lt p k).mpr (Or.inl huser.symm)
          have h0 := hdot (regime3G3Set hU_gt hUK_lt p) hk_mem
          rw [regime3A_g3Set, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, hv_ck, mul_zero, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hpiv_ne
      exact (injective_iff_map_eq_zero G.vecMulLinear).mp hinjG v hG_vecMul

/-- **Null-space orthogonality:** whenever `IsRegime3GMat K U G`, every vector `regime3S G k`
is orthogonal to every `regime3A G V` with `k ∉ V.1`. -/
theorem regime3S_dotProduct_regime3A {E : Type*} [CommRing E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) {G : Matrix (Fin U) (Fin U) E} (hG : IsRegime3GMat K U G)
    (k : Fin K) (V : GroupSubset K (K - U + 1)) (hk : k ∉ V.1) :
    regime3S hU_gt hUK_lt G k ⬝ᵥ regime3A hU_gt hUK_lt G V = 0 := by
  by_cases h1 : ∃ c : Fin U, regime3G1Set hUK_lt c = V
  · obtain ⟨c, rfl⟩ := h1
    rw [mem_regime3G1Set_iff, not_or] at hk
    have hk_ge : K - U ≤ k.1 := Nat.not_lt.mp hk.1
    let rowK : Fin U := ⟨k.1 - (K - U), by omega⟩
    have hne : rowK ≠ c := fun h ↦ hk.2 (by have := congrArg Fin.val h; dsimp [rowK] at this; omega)
    rw [regime3S_of_ge hU_gt hUK_lt G hk_ge, regime3A_g1Set,
      show (⟨k.1 - (K - U), by omega⟩ : Fin U) = rowK from rfl,
      single_dotProduct, one_mul, Pi.single_eq_of_ne hne]
  · by_cases h2 : ∃ c : Fin U, regime3G2Set hU_gt hUK_lt c = V
    · obtain ⟨c, rfl⟩ := h2
      rw [mem_regime3G2Set_iff, not_or] at hk
      by_cases hk1 : k.1 < K - U
      · let ck : Fin U := ⟨k.1, by omega⟩
        have huser : regime3G2User hU_gt hUK_lt ck = k := by
          simp [regime3G2User_def, hk1, ck]
        have hc_ne : c ≠ ck := fun h ↦ hk.1 (h ▸ huser.symm)
        obtain ⟨j, hj⟩ := exists_colDelete_eq (by omega : 1 ≤ U) hc_ne
        rw [regime3S_of_lt hU_gt hUK_lt G hk1, regime3A_g2Set]
        have hcol : G.col c = (G.submatrix id (colDelete (by omega) ck)).col j := by
          ext i; simp [Matrix.col_apply, hj]
        rw [show (⟨k.1, by omega⟩ : Fin U) = ck from rfl, hcol]
        exact cofactorNullVecFin_dotProduct_col (by omega) _ j
      · have hk_ge : K - U ≤ k.1 := Nat.not_lt.mp hk1
        have hk3 : 2 * (K - U) ≤ k.1 := by have := hk.2; omega
        let rowK : Fin U := ⟨k.1 - (K - U), by omega⟩
        have hrow_ge : K - U ≤ rowK.1 := by dsimp [rowK]; omega
        have huser : regime3G2User hU_gt hUK_lt rowK = k := by
          have hnot : ¬ rowK.1 < K - U := Nat.not_lt.mpr hrow_ge
          exact Fin.ext (by simp [regime3G2User_def, hnot, rowK]; omega)
        have hne : rowK ≠ c := fun h ↦ hk.1 (h ▸ huser.symm)
        rw [regime3S_of_ge hU_gt hUK_lt G hk_ge, regime3A_g2Set,
          show (⟨k.1 - (K - U), by omega⟩ : Fin U) = rowK from rfl,
          single_dotProduct, one_mul]
        exact hG rowK c hrow_ge hne
    · by_cases h3 : ∃ p : Regime3G3Pair K U, regime3G3Set hU_gt hUK_lt p = V
      · obtain ⟨p, rfl⟩ := h3
        rw [mem_regime3G3Set_iff, not_or, not_or] at hk
        by_cases hk1 : k.1 < K - U
        · let ck : Fin U := ⟨k.1, by omega⟩
          have huser : regime3G2User hU_gt hUK_lt ck = k := by
            simp [regime3G2User_def, hk1, ck]
          have hp1_ne : p.1.1 ≠ ck := fun h ↦ hk.1 (h ▸ huser.symm)
          have hp2_ne : p.1.2 ≠ ck := fun h ↦ hk.2.1 (h ▸ huser.symm)
          obtain ⟨j₁, hj₁⟩ := exists_colDelete_eq (by omega : 1 ≤ U) hp1_ne
          obtain ⟨j₂, hj₂⟩ := exists_colDelete_eq (by omega : 1 ≤ U) hp2_ne
          rw [regime3S_of_lt hU_gt hUK_lt G hk1, regime3A_g3Set, dotProduct_sub, dotProduct_smul,
            dotProduct_smul]
          have hcol1 : G.col p.1.1 = (G.submatrix id (colDelete (by omega) ck)).col j₁ := by
            ext i; simp [Matrix.col_apply, hj₁]
          have hcol2 : G.col p.1.2 = (G.submatrix id (colDelete (by omega) ck)).col j₂ := by
            ext i; simp [Matrix.col_apply, hj₂]
          rw [show (⟨k.1, by omega⟩ : Fin U) = ck from rfl, hcol1, hcol2,
            cofactorNullVecFin_dotProduct_col, cofactorNullVecFin_dotProduct_col, smul_zero,
            smul_zero, sub_self]
        · have hk_ge : K - U ≤ k.1 := Nat.not_lt.mp hk1
          by_cases hkpiv : k.1 = 2 * (K - U) - 1
          · rw [regime3S_of_ge hU_gt hUK_lt G hk_ge]
            have hrow_eq : (⟨k.1 - (K - U), by omega⟩ : Fin U) = ⟨K - U - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hrow_eq, single_dotProduct, one_mul, regime3A_zeroForce]
          · have hk3 : 2 * (K - U) ≤ k.1 := by have := hk.2.2; omega
            let rowK : Fin U := ⟨k.1 - (K - U), by omega⟩
            have hrow_ge : K - U ≤ rowK.1 := by dsimp [rowK]; omega
            have huser : regime3G2User hU_gt hUK_lt rowK = k := by
              have hnot : ¬ rowK.1 < K - U := Nat.not_lt.mpr hrow_ge
              exact Fin.ext (by simp [regime3G2User_def, hnot, rowK]; omega)
            have hne1 : rowK ≠ p.1.1 := fun h ↦ hk.1 (h ▸ huser.symm)
            have hne2 : rowK ≠ p.1.2 := fun h ↦ hk.2.1 (h ▸ huser.symm)
            rw [regime3S_of_ge hU_gt hUK_lt G hk_ge, regime3A_g3Set,
              show (⟨k.1 - (K - U), by omega⟩ : Fin U) = rowK from rfl,
              single_dotProduct, one_mul]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
            rw [hG rowK p.1.1 hrow_ge hne1, hG rowK p.1.2 hrow_ge hne2, mul_zero, mul_zero,
              sub_self]
      · have hnot : V ∉ regime3ActiveV hU_gt hUK_lt := by
          rw [regime3ActiveV_def, Finset.mem_union, Finset.mem_union]
          rintro ((h | h) | h)
          · rw [regime3G1_def] at h
            rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩; exact h1 ⟨c, rfl⟩
          · rw [regime3G2_def] at h
            rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩; exact h2 ⟨c, rfl⟩
          · rw [regime3G3_def] at h
            rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact h3 ⟨p, rfl⟩
        rw [regime3A_of_notMem hU_gt hUK_lt G hnot, dotProduct_zero]

/-- **Null-space alignment rank (`\eqref{eq:constraint of a for null space}`):** for every user
`k : Fin K`, the matrix of vectors `regime3A G V` with `k ∉ V.1` has rank `U - 1` whenever
`IsRegime3GMat K U G` and `G.det ≠ 0`. -/
theorem regime3A_nullRank {E : Type*} [Field E] {K U : ℕ} (hU_gt : K - U + 1 < U)
    (hUK_lt : U < K - 1) {G : Matrix (Fin U) (Fin U) E} (hG : IsRegime3GMat K U G)
    (hG_det : G.det ≠ 0) (k : Fin K) :
    (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
      regime3A hU_gt hUK_lt G V.1 j).rank = U - 1 := by
  let M : Matrix (Fin U) { V : GroupSubset K (K - U + 1) // k ∉ V.1 } E :=
    Matrix.of fun j V ↦ regime3A hU_gt hUK_lt G V.1 j
  have hs_vecMul : Matrix.vecMul (regime3S hU_gt hUK_lt G k) M = 0 :=
    funext fun V ↦ regime3S_dotProduct_regime3A hU_gt hUK_lt hG k V.1 V.2
  have hU1 : 1 ≤ U := by omega
  by_cases hk1 : k.1 < K - U
  · let ck : Fin U := ⟨k.1, by omega⟩
    have huser : regime3G2User hU_gt hUK_lt ck = k := by simp [regime3G2User_def, hk1, ck]
    have hsub_rk : (G.submatrix id (colDelete hU1 ck)).rank = U - 1 :=
      rank_submatrix_colDelete_of_det_ne_zero hU1 G hG_det ck
    have hs_ne : regime3S hU_gt hUK_lt G k ≠ 0 := by
      rw [regime3S_of_lt hU_gt hUK_lt G hk1]
      exact (cofactorNullVecFin_ne_zero_iff hU1 _).mp hsub_rk
    let emb : Fin (U - 1) ↪ { V : GroupSubset K (K - U + 1) // k ∉ V.1 } :=
      ⟨fun j ↦ ⟨regime3G2Set hU_gt hUK_lt (colDelete hU1 ck j), by
          rw [mem_regime3G2Set_iff, not_or]
          refine ⟨fun h ↦ colDelete_ne hU1 ck j ?_, fun ⟨hge, _⟩ ↦ by omega⟩
          exact regime3G2User_injective hU_gt hUK_lt (h.symm.trans huser.symm)⟩,
        fun j₁ j₂ hj ↦ (colDelete hU1 ck).injective
          (regime3G2Set_injective hU_gt hUK_lt (Subtype.ext_iff.mp hj))⟩
    have hMsub : M.submatrix id emb = G.submatrix id (colDelete hU1 ck) := by
      ext i j
      change regime3A hU_gt hUK_lt G (regime3G2Set hU_gt hUK_lt (colDelete hU1 ck j)) i =
        G i (colDelete hU1 ck j)
      rw [regime3A_g2Set]; rfl
    exact rank_eq_sub_one_of_vecMul_eq_zero hU1 M hs_ne hs_vecMul emb (by rw [hMsub, hsub_rk])
  · have hk_ge : K - U ≤ k.1 := Nat.not_lt.mp hk1
    let rowK : Fin U := ⟨k.1 - (K - U), by omega⟩
    have hs_ne : regime3S hU_gt hUK_lt G k ≠ 0 := fun h0 ↦ by
      have h1 := congr_fun h0 rowK
      rw [regime3S_of_ge hU_gt hUK_lt G hk_ge] at h1
      simp [rowK] at h1
    let emb : Fin (U - 1) ↪ { V : GroupSubset K (K - U + 1) // k ∉ V.1 } :=
      ⟨fun j ↦ ⟨regime3G1Set hUK_lt (colDelete hU1 rowK j), by
          rw [mem_regime3G1Set_iff, not_or]
          refine ⟨hk1, fun h ↦ colDelete_ne hU1 rowK j (Fin.ext ?_)⟩
          have hrow_eq : rowK.1 = k.1 - (K - U) := rfl
          omega⟩,
        fun j₁ j₂ hj ↦ (colDelete hU1 rowK).injective
          (regime3G1Set_injective hUK_lt (Subtype.ext_iff.mp hj))⟩
    have hM_id : ((M.submatrix id emb).submatrix (colDelete hU1 rowK) id) = 1 := by
      ext i j
      change regime3A hU_gt hUK_lt G (regime3G1Set hUK_lt (colDelete hU1 rowK j))
          (colDelete hU1 rowK i) = (1 : Matrix (Fin (U - 1)) (Fin (U - 1)) E) i j
      rw [regime3A_g1Set, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hrk_sub : ((M.submatrix id emb).submatrix (colDelete hU1 rowK) id).rank = U - 1 := by
      rw [hM_id, Matrix.rank_one, Fintype.card_fin]
    have hsub_rk : (M.submatrix id emb).rank = U - 1 := by
      refine le_antisymm ?_ (hrk_sub.symm.trans_le (Matrix.rank_submatrix_le _ _ id))
      exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)
    exact rank_eq_sub_one_of_vecMul_eq_zero hU1 M hs_ne hs_vecMul emb hsub_rk

end AlignmentRanks

/-! ### 3. Main Regime 3 existence theorem (`exists_regime3_coding`) -/

section Regime3Existence

/-- Existence of a finite extension `E / F` (`E : Type`), `e : E ≃ₗ[F] (Fin d → F)`, and
Regime 3 zero-forcing interference-alignment coding coefficients `(activeV, a, s)` for all
`K - U + 1 < U` and `U < K - 1`, matching `exists_regime1_coding`. -/
theorem exists_regime3_coding (F : Type u) [Field F] [Finite F] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK_lt : U < K - 1) :
    ∃ (d : ℕ) (_ : 0 < d) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (_ : E ≃ₗ[F] (Fin d → F)) (activeV : Finset (GroupSubset K (K - U + 1)))
      (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E),
      activeV.card = neededKeyCount K U ∧
      (∀ V ∉ activeV, a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U) ∧
      (∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
          a V.1 j).rank = U - 1) ∧
      (∀ A : Finset (Fin K), A.card = U →
        (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) := by
  let _ : Fintype F := Fintype.ofFinite F
  let PFin : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard U
  let N : ℕ := U + (U + Nat.choose K U * (U * (U - 1)))
  obtain ⟨d₀, hd₀, hex⟩ := exists_fieldExt_linearEquiv F N
  obtain ⟨E, instField, instFin, instAlg, hN_lt, _, ⟨e⟩⟩ := hex d₀ le_rfl
  let eA (A : ↥PFin) : Fin U ≃ ↥A.1 :=
    (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp A.2).2).symm
  let ι := Unit ⊕ Fin U ⊕ ↥PFin
  let polys : ι → MvPolynomial (Regime3Var K U) E :=
    Sum.elim (fun _ ↦ (regime3GPolyMat E K U).det)
      (Sum.elim (fun c ↦ regime3GPolyMat E K U ⟨K - U - 1, by omega⟩ c)
        fun A ↦ regime3DecPoly E hU_gt hUK_lt A.1 (eA A))
  have hne : ∀ x : ι, polys x ≠ 0 :=
    Sum.rec (fun _ ↦ det_regime3GPolyMat_ne_zero E K U)
      (Sum.rec (regime3GPolyMat_topLast_ne_zero E hU_gt hUK_lt)
        fun A ↦ det_regime3DecPoly_ne_zero E hU_gt hUK_lt A.1
          (Finset.mem_powersetCard.mp A.2).2 (eA A))
  have hcardP : Fintype.card ↥PFin = Nat.choose K U := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdeg_le : (∑ x : ι, (polys x).totalDegree) ≤ N := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    refine add_le_add (det_regime3GPolyMat_totalDegree_le E K U) (add_le_add ?_ ?_)
    · exact (Finset.sum_le_sum fun c _ ↦ regime3GPolyMat_totalDegree_le E K U _ c).trans_eq
        (by simp)
    · exact (Finset.sum_le_sum fun A _ ↦ regime3DecPoly_totalDegree_le E hU_gt hUK_lt A.1
        (eA A)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul])
  obtain ⟨v, hv⟩ :=
    exists_eval_ne_zero_of_sum_totalDegree_lt' polys hne (lt_of_le_of_lt hdeg_le hN_lt)
  let G : Matrix (Fin U) (Fin U) E := (regime3GPolyMat E K U).map (MvPolynomial.eval v)
  have hG_struct : IsRegime3GMat K U G := isRegime3GMat_eval K U v
  have hG_det : G.det ≠ 0 := by
    change ((regime3GPolyMat E K U).map (MvPolynomial.eval v)).det ≠ 0
    rw [mvPoly_matrix_eval_det]; exact hv (Sum.inl ())
  have hG_piv : ∀ c : Fin U, G ⟨K - U - 1, by omega⟩ c ≠ 0 := fun c ↦ by
    change MvPolynomial.eval v (regime3GPolyMat E K U ⟨K - U - 1, by omega⟩ c) ≠ 0
    exact hv (Sum.inr (Sum.inl c))
  let a := regime3A hU_gt hUK_lt G
  let s := regime3S hU_gt hUK_lt G
  have hs_eval : ∀ k j, s k j = MvPolynomial.eval v (regime3SPoly E hU_gt hUK_lt k j) := by
    intro k j
    by_cases hk : k.1 < K - U
    · dsimp [s]
      rw [regime3S_of_lt hU_gt hUK_lt G hk, regime3SPoly_of_lt E hU_gt hUK_lt hk,
        ← map_cofactorNullVecFin]
      rfl
    · have hk_ge : K - U ≤ k.1 := Nat.not_lt.mp hk
      dsimp [s]
      rw [regime3S_of_ge hU_gt hUK_lt G hk_ge, regime3SPoly_of_ge E hU_gt hUK_lt hk_ge]
      by_cases hj : j = ⟨k.1 - (K - U), by omega⟩
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
  refine ⟨d₀, hd₀, E, instField, instFin, instAlg, e, regime3ActiveV hU_gt hUK_lt, a, s,
    card_regime3ActiveV hU_gt hUK_lt, fun _ hV ↦ regime3A_of_notMem hU_gt hUK_lt G hV,
    regime3A_fullRank hU_gt hUK_lt G hG_det hG_piv,
    regime3S_dotProduct_regime3A hU_gt hUK_lt hG_struct,
    regime3A_nullRank hU_gt hUK_lt hG_struct hG_det, fun A hA ↦ ?_⟩
  let A' : ↥PFin := ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
  let M : Matrix ↥A (Fin U) E := Matrix.of fun k j ↦ s k.1 j
  have hsub : M.submatrix (eA A') id =
      (regime3DecPolyMat E hU_gt hUK_lt A'.1 (eA A')).map (MvPolynomial.eval v) := by
    ext i j; simp [M, regime3DecPolyMat_apply, hs_eval]
  have hdet : (M.submatrix (eA A') id).det ≠ 0 := by
    rw [hsub, mvPoly_matrix_eval_det, ← regime3DecPoly_def]
    exact hv (Sum.inr (Sum.inr A'))
  have hrk : (M.submatrix (eA A') id).rank = U := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  exact le_antisymm (by simpa using M.rank_le_card_width)
    (hrk.symm.trans_le (Matrix.rank_submatrix_le M (eA A') id))

end Regime3Existence

end Papers.arxiv_2204_11364
