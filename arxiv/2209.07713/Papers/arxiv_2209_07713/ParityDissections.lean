module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.GeneralArikiMathas
public import Papers.arxiv_2209_07713.StrictPartitionGenFun
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Parity 2-Dissections for $\Lambda^{1,2}(n)$ and $\Lambda^{2,2}(n)$ and Theta Dissections

This module formalizes the mod-$2$ parity specializations of the generating functions for
$\Lambda^{1,2}(n)$ and $\Lambda^{2,2}(n)$ together with Remarks 4.3 and 4.4 of
Chern--Li--Stanton--Xue--Yee (`arXiv:2209.07713`, Section 4) over any complete characteristic-zero
nontrivially normed field `𝕜` under standard Lean axioms:

1. **Mod-$2$ parity decomposition** of `lambdaSet a m n` in terms of `lambdaResidueSet a m ω n`
   using $\omega(\boldsymbol{\pi}) \equiv |\boldsymbol{\pi}| \pmod{2}$.
2. **Remark 4.3 (Ramanujan's $\phi(-q)$ 2-dissection)** and the resulting 2-dissections of
   $\sum_{n \equiv 0, 1 \pmod 2} |\Lambda^{1,2}(n)| q^n$.
3. **Remark 4.4 (Hirschhorn's $(q; q)_\infty$ 2-dissection via Watson's quintuple product)** and
   the resulting 2-dissections of $\sum_{n \equiv 0, 1 \pmod 2} |\Lambda^{2,2}(n)| q^n$.

## Main declarations

- `card_lambdaSet_even_eq_tsum_residue`, `card_lambdaSet_odd_eq_tsum_residue`: mod-$2$ residue
  sum decompositions for even and odd sizes.
- `ramanujan_phi_neg_eq_qPochhammerInf`, `ramanujan_phi_neg_two_dissection`: Remark 4.3
  representation and 2-dissection of $\phi(-q) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2}$.
- `tsum_card_lambdaSet_one_two_even`, `tsum_card_lambdaSet_one_two_odd`: even/odd 2-dissections
  for $\Lambda^{1,2}(n)$.
- `euler_qPochhammerInf_two_dissection`: Remark 4.4 2-dissection of $(q; q)_\infty$.
- `tsum_card_lambdaSet_two_two_even`, `tsum_card_lambdaSet_two_two_odd`: even/odd 2-dissections
  for $\Lambda^{2,2}(n)$.
- `parity_dissections_witness`: concrete real verification at $q = 1 / 2$.

## Source correspondence

- `main.tex` Section 4 (`lines 815–901`), including Remarks 4.3
  (`lines 849–858`) and 4.4 (`lines 891–900`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

/-! ### 1. Mod-$2$ Residue Parity Decompositions -/

section ParityResidues

/-- For even size $2n$, only even $2$-residues contribute to $|\Lambda^{a,m}(2n)|$. -/
theorem card_lambdaSet_even_eq_tsum_residue {R : Type*} [AddCommMonoidWithOne R]
    [TopologicalSpace R] [T2Space R] (a m n : ℕ) :
    ((lambdaSet a m (2 * n)).card : R) =
      ∑' k : ℤ, ((lambdaResidueSet a m (2 * k) (2 * n)).card : R) := by
  have hs := hasSum_card_lambdaResidueSet (R := R) a m (2 * n)
  let emb : ℤ → ℤ := fun k ↦ 2 * k
  have hemb : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
  have hsupp : ∀ ω ∉ Set.range emb, ((lambdaResidueSet a m ω (2 * n)).card : R) = 0 := by
    intro ω hnot
    have hmod : ω % 2 ≠ ((2 * n : ℕ) : ℤ) % 2 := by
      intro heq
      apply hnot
      refine ⟨ω / 2, ?_⟩
      dsimp only [emb]
      omega
    simp [lambdaResidueSet_eq_empty_of_emod_ne (a := a) (m := m) hmod]
  exact ((hemb.hasSum_iff hsupp).mpr hs).tsum_eq.symm.trans (tsum_congr fun _ ↦ rfl)

/-- For odd size $2n + 1$, only odd $2$-residues contribute to $|\Lambda^{a,m}(2n + 1)|$. -/
theorem card_lambdaSet_odd_eq_tsum_residue {R : Type*} [AddCommMonoidWithOne R]
    [TopologicalSpace R] [T2Space R] (a m n : ℕ) :
    ((lambdaSet a m (2 * n + 1)).card : R) =
      ∑' k : ℤ, ((lambdaResidueSet a m (2 * k + 1) (2 * n + 1)).card : R) := by
  have hs := hasSum_card_lambdaResidueSet (R := R) a m (2 * n + 1)
  let emb : ℤ → ℤ := fun k ↦ 2 * k + 1
  have hemb : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
  have hsupp : ∀ ω ∉ Set.range emb, ((lambdaResidueSet a m ω (2 * n + 1)).card : R) = 0 := by
    intro ω hnot
    have hmod : ω % 2 ≠ ((2 * n + 1 : ℕ) : ℤ) % 2 := by
      intro heq
      apply hnot
      refine ⟨(ω - 1) / 2, ?_⟩
      dsimp only [emb]
      omega
    simp [lambdaResidueSet_eq_empty_of_emod_ne (a := a) (m := m) hmod]
  exact ((hemb.hasSum_iff hsupp).mpr hs).tsum_eq.symm.trans (tsum_congr fun _ ↦ rfl)

end ParityResidues

/-! ### 2. General Even/Odd Series Dissection and Remark 4.3 ($\phi(-q)$) -/

section PhiDissection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma summable_neg_one_pow_natAbs_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (n.natAbs ^ 2) := by
  have hnat : Summable fun m : ℕ ↦ ‖q‖ ^ m := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnonneg : Summable fun m : ℕ ↦ ‖(-1 : 𝕜) ^ (m : ℤ) * q ^ (m ^ 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hnat
    rw [norm_mul, zpow_natCast, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hneg : Summable fun m : ℕ ↦ ‖(-1 : 𝕜) ^ (-(m : ℤ)) * q ^ (m ^ 2)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hnat
    rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_neg, norm_one, one_pow, inv_one,
      one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  refine (Summable.of_norm ?_)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa [Int.natAbs_natCast] using hnonneg, by simpa [Int.natAbs_neg] using hneg⟩

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_natAbs_sq_eq (n : ℤ) : (-1 : 𝕜) ^ (n.natAbs ^ 2) = (-1 : 𝕜) ^ n := by
  have hneg_sq (m : ℤ) : (-1 : 𝕜) ^ (2 * m) = 1 := by rw [zpow_mul]; norm_num
  rw [← zpow_natCast (-1 : 𝕜) (n.natAbs ^ 2), Nat.cast_pow, Int.natAbs_sq]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring,
      hneg_sq, hneg_sq]
  · rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), hneg_sq, hneg_sq]

private lemma tsum_int_tri_eq_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, q ^ (k * (k + 1) / 2).toNat) = 2 * ∑' m : ℕ, q ^ (m * (m + 1) / 2) := by
  have hnat : Summable fun m : ℕ ↦ q ^ (m * (m + 1) / 2) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    rw [norm_pow]
    have htri : m ≤ m * (m + 1) / 2 := by
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      rcases m with _ | m'
      · simp
      · nlinarith
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le htri
  have hz : Summable fun k : ℤ ↦ q ^ (k * (k + 1) / 2).toNat := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun m ↦ ?_
      have hnonneg : 0 ≤ (m : ℤ) * ((m : ℤ) + 1) / 2 := by positivity
      have hto : ((m : ℤ) * ((m : ℤ) + 1) / 2).toNat = m * (m + 1) / 2 := by
        zify [hnonneg]
        norm_cast
      rw [hto]
    · rw [← summable_nat_add_iff 1]
      refine hnat.congr fun m ↦ ?_
      have hneg : (-(m + 1 : ℕ) : ℤ) * ((-(m + 1 : ℕ) : ℤ) + 1) / 2 =
          ((m * (m + 1) / 2 : ℕ) : ℤ) := by
        have h1 : (-(m + 1 : ℕ) : ℤ) * ((-(m + 1 : ℕ) : ℤ) + 1) =
            ((m * (m + 1) : ℕ) : ℤ) := by
          push_cast
          ring
        rw [h1]
        norm_cast
      rw [hneg, Int.toNat_natCast]
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun m : ℕ ↦ (m : ℤ)) (fun m : ℕ ↦ -((m + 1 : ℕ) : ℤ))
      invFun := fun k : ℤ ↦ if 0 ≤ k then .inl k.toNat else .inr (-k - 1).toNat
      left_inv := fun
        | .inl m => by simp
        | .inr m => by
          dsimp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          congr 1
          omega
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with hk
        · exact Int.toNat_of_nonneg hk
        · dsimp
          rw [Int.toNat_of_nonneg (by omega)]
          ring }
  let f : ℕ ⊕ ℕ → 𝕜 := fun p ↦ q ^ (e p * (e p + 1) / 2).toNat
  have hz' : Summable f := e.summable_iff.mpr hz
  have hsum_split : (∑' p : ℕ ⊕ ℕ, f p) = (∑' m : ℕ, f (.inl m)) + ∑' m : ℕ, f (.inr m) :=
    (hz'.comp_injective Sum.inl_injective).tsum_sum (hz'.comp_injective Sum.inr_injective)
  have h1 : (∑' m : ℕ, f (.inl m)) = ∑' m : ℕ, q ^ (m * (m + 1) / 2) :=
    tsum_congr fun m ↦ by
      have hnonneg : 0 ≤ (m : ℤ) * ((m : ℤ) + 1) / 2 := by positivity
      have hto : ((m : ℤ) * ((m : ℤ) + 1) / 2).toNat = m * (m + 1) / 2 := by
        zify [hnonneg]
        norm_cast
      change q ^ ((m : ℤ) * ((m : ℤ) + 1) / 2).toNat = _
      rw [hto]
  have h2 : (∑' m : ℕ, f (.inr m)) = ∑' m : ℕ, q ^ (m * (m + 1) / 2) :=
    tsum_congr fun m ↦ by
      have hneg : (-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) + 1) / 2 =
          ((m * (m + 1) / 2 : ℕ) : ℤ) := by
        have h : (-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) + 1) =
            ((m * (m + 1) : ℕ) : ℤ) := by
          push_cast
          ring
        rw [h]
        norm_cast
      change q ^ ((-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) + 1) / 2).toNat = _
      rw [hneg, Int.toNat_natCast]
  rw [← e.tsum_eq]
  exact hsum_split.trans (by rw [h1, h2, two_mul])

/-- Squaring `(q; q^2)_∞ = (q; q)_∞ / (q^2; q^2)_∞` from Remark 4.3. -/
theorem qPochhammerInf_odd_sq_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_pos
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  rw [← QSeries.qPochhammerInf_odd_mul_even hq]
  field_simp [hne]

/-- Product evaluation of Ramanujan's theta function $\phi(-q)$ in Remark 4.3:
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} = (q; q)_\infty^2 / (q^2; q^2)_\infty$. -/
theorem ramanujan_phi_neg_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n.natAbs ^ 2)) =
      TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_pos
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hj := QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf (q := -q) (by simpa using hq)
  rw [neg_sq, neg_neg] at hj
  have hrew : (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n.natAbs ^ 2)) = ∑' n : ℤ, (-q) ^ (n.natAbs ^ 2) :=
    tsum_congr fun n ↦ by rw [neg_eq_neg_one_mul q, mul_pow, neg_one_zpow_natAbs_sq_eq]
  rw [hrew, hj, ← QSeries.qPochhammerInf_odd_mul_even hq]
  field_simp [hne]

private lemma phi_neg_even_odd_split {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n.natAbs ^ 2)) =
      TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) -
        2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one hq (by decide)
  have hsum := summable_neg_one_pow_natAbs_sq hq
  rw [TauCeti.tsum_int_eq_sum_fin_tsum hsum 2, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Nat.cast_ofNat]
  have heven : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 2) * q ^ ((k * 2).natAbs ^ 2)) =
      TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by
    have hrew : (fun k : ℤ ↦ (-1 : 𝕜) ^ (k * 2) * q ^ ((k * 2).natAbs ^ 2)) =
        fun k : ℤ ↦ (q ^ 4) ^ (k.natAbs ^ 2) := funext fun k ↦ by
      have hs : (-1 : 𝕜) ^ (k * 2) = 1 := by rw [mul_comm, zpow_mul]; norm_num
      have ha : (k * 2).natAbs ^ 2 = 4 * k.natAbs ^ 2 := by
        rw [Int.natAbs_mul]; norm_num; ring
      rw [hs, one_mul, ha, pow_mul]
    rw [hrew, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq4, show (q ^ 4) ^ 2 = q ^ 8 by ring]
  have hodd : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 2 + 1) * q ^ ((k * 2 + 1).natAbs ^ 2)) =
      -(2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) *
        TauCeti.qPochhammerInf (q ^ 16) (q ^ 16)) := by
    have hrew : (fun k : ℤ ↦ (-1 : 𝕜) ^ (k * 2 + 1) * q ^ ((k * 2 + 1).natAbs ^ 2)) =
        fun k : ℤ ↦ -q * (q ^ 8) ^ (k * (k + 1) / 2).toNat := funext fun k ↦ by
      have hs : (-1 : 𝕜) ^ (k * 2 + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), mul_comm k 2, zpow_mul]; norm_num
      have ha : ((k * 2 + 1).natAbs ^ 2 : ℤ) = 8 * (k * (k + 1) / 2) + 1 := by
        obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
        have hsq : ((k * 2 + 1).natAbs ^ 2 : ℤ) = (k * 2 + 1) ^ 2 := Int.natAbs_sq _
        rw [hsq, hm, Int.mul_ediv_cancel_left _ (by norm_num)]
        linear_combination 4 * hm
      have hnn : 0 ≤ k * (k + 1) / 2 := by
        rcases le_or_gt 0 k with hk | hk
        · positivity
        · have : 0 ≤ (-k) * (-k - 1) := by nlinarith
          have h : k * (k + 1) = (-k) * (-k - 1) := by ring
          rw [h]
          exact Int.ediv_nonneg this (by norm_num)
      have ha_nat : (k * 2 + 1).natAbs ^ 2 = 8 * (k * (k + 1) / 2).toNat + 1 := by
        have hcast : ((k * 2 + 1).natAbs ^ 2 : ℤ) =
            ((8 * (k * (k + 1) / 2).toNat + 1 : ℕ) : ℤ) := by
          rw [ha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.toNat_of_nonneg hnn]
        exact Int.ofNat.inj hcast
      rw [hs, ha_nat, pow_succ, pow_mul]
      ring
    rw [hrew, tsum_mul_left, tsum_int_tri_eq_two_mul hq8,
      QSeries.tsum_pow_tri_eq_qPochhammerInf hq8, show (q ^ 8) ^ 2 = q ^ 16 by ring]
    ring
  rw [heven, hodd, sub_eq_add_neg]

/-- Remark 4.3 2-dissection of Ramanujan's theta function $\phi(-q)$:
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n^2} =
\frac{(q^8; q^8)_\infty^5}{(q^4; q^4)_\infty^2 (q^{16}; q^{16})_\infty^2} -
\frac{2 q (q^{16}; q^{16})_\infty^2}{(q^8; q^8)_\infty}$. -/
theorem ramanujan_phi_neg_two_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n.natAbs ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 5 /
          (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2) -
        2 * q * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one hq (by decide)
  have hq16 : ‖q ^ 16‖ < 1 := norm_pow_lt_one hq (by decide)
  have hne4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hne8 : TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq8
  have hne16 : TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq16 hq16
  have hne_neg8 : TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (by simpa using hq8)
  have hs4 := QSeries.qPochhammerInf_sq_eq_mul_neg hq4
  have hs8 := QSeries.qPochhammerInf_sq_eq_mul_neg hq8
  have hdiv4 := QSeries.qPochhammerInf_neg_odd_eq_div hq4
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at hs4 hdiv4
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs8
  have he1 : TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16)) := by
    rw [hdiv4]
    have h4eq : TauCeti.qPochhammerInf (-q ^ 4) (q ^ 4) =
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) / TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) :=
      eq_div_of_mul_eq hne4 (by rw [mul_comm, ← hs4])
    have h8eq : TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) =
        TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) / TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) :=
      eq_div_of_mul_eq hne8 (by rw [mul_comm, ← hs8])
    rw [h4eq, h8eq]
    field_simp [hne4, hne8, hne16]
  have h8eq : TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) =
      TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) / TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) :=
    eq_div_of_mul_eq hne8 (by rw [mul_comm, ← hs8])
  rw [phi_neg_even_odd_split hq, he1, h8eq]
  field_simp [hne4, hne8, hne16]

private lemma odd_sq_pm_split [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2) =
      TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ∧
    (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 -
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2) =
      2 * q * TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 8)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_pos
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one hq (by decide)
  have hne2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne8 : TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq8
  have hp := phi_neg_even_odd_split hq
  have hm := phi_neg_even_odd_split (q := -q) (by simpa using hq)
  rw [ramanujan_phi_neg_eq_qPochhammerInf hq, ← QSeries.qPochhammerInf_odd_mul_even hq] at hp
  rw [ramanujan_phi_neg_eq_qPochhammerInf (by simpa using hq),
    ← QSeries.qPochhammerInf_odd_mul_even (by simpa using hq)] at hm
  simp only [neg_sq, show (-q) ^ 4 = q ^ 4 by ring, show (-q) ^ 8 = q ^ 8 by ring,
    show (-q) ^ 16 = q ^ 16 by ring] at hm
  have hp' : TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) -
        2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
    calc TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by field_simp [hne2]
      _ = _ := hp
  have hm' : TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 * TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) +
        2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
    calc TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 /
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by field_simp [hne2]
      _ = _ := by
        rw [hm]
        ring
  have hs8 := QSeries.qPochhammerInf_sq_eq_mul_neg hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs8
  have h8eq : TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) =
      TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) / TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) :=
    eq_div_of_mul_eq hne8 (by rw [mul_comm, ← hs8])
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  constructor
  · apply mul_right_cancel₀ hne2
    calc (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (2⁻¹ : 𝕜) *
            (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) +
              TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
          ring
      _ = TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) := by
          rw [hm', hp']; field_simp [h2]; ring
      _ = _ := by field_simp [hne2]
  · apply mul_right_cancel₀ hne2
    calc (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 -
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (2⁻¹ : 𝕜) *
            (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) -
              TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
          ring
      _ = 2 * q * TauCeti.qPochhammerInf (-q ^ 8) (q ^ 8) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
          rw [hm', hp']; field_simp [h2]; ring
      _ = _ := by
          rw [h8eq]
          field_simp [hne2, hne8]

private lemma tsum_even_odd_of_summable [CharZero 𝕜] {f : ℕ → 𝕜} {q : 𝕜}
    (hs : Summable fun n ↦ f n * q ^ n) (hs_neg : Summable fun n ↦ f n * (-q) ^ n) :
    (∑' n : ℕ, f (2 * n) * q ^ (2 * n)) =
      2⁻¹ * ((∑' n : ℕ, f n * q ^ n) + ∑' n : ℕ, f n * (-q) ^ n) ∧
    (∑' n : ℕ, f (2 * n + 1) * q ^ (2 * n + 1)) =
      2⁻¹ * ((∑' n : ℕ, f n * q ^ n) - ∑' n : ℕ, f n * (-q) ^ n) := by
  let g : ℕ → 𝕜 := fun n ↦ f n * q ^ n
  let g_neg : ℕ → 𝕜 := fun n ↦ f n * (-q) ^ n
  have hev : Summable fun n ↦ g (2 * n) :=
    hs.comp_injective (fun x y (h : 2 * x = 2 * y) ↦ by omega)
  have hod : Summable fun n ↦ g (2 * n + 1) :=
    hs.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
  have hplus := (tsum_even_add_odd (f := g) hev hod).symm
  have hev_neg : Summable fun n ↦ g_neg (2 * n) :=
    hs_neg.comp_injective (fun x y (h : 2 * x = 2 * y) ↦ by omega)
  have hod_neg : Summable fun n ↦ g_neg (2 * n + 1) :=
    hs_neg.comp_injective (fun x y (h : 2 * x + 1 = 2 * y + 1) ↦ by omega)
  have hminus := (tsum_even_add_odd (f := g_neg) hev_neg hod_neg).symm
  have hfe : (fun n : ℕ ↦ g_neg (2 * n)) = fun n : ℕ ↦ g (2 * n) := funext fun n ↦ by
    dsimp only [g, g_neg]
    rw [pow_mul, neg_sq, pow_mul]
  have hfo : (fun n : ℕ ↦ g_neg (2 * n + 1)) = fun n : ℕ ↦ -g (2 * n + 1) := funext fun n ↦ by
    dsimp only [g, g_neg]
    rw [neg_eq_neg_one_mul q, mul_pow,
      show (-1 : 𝕜) ^ (2 * n + 1) = -1 by rw [pow_succ', pow_mul]; norm_num]
    ring
  rw [hfe, hfo, tsum_neg] at hminus
  have hsum1 : (∑' n : ℕ, g n) + ∑' n : ℕ, g_neg n = 2 * ∑' n : ℕ, g (2 * n) := by
    rw [hplus, hminus]; ring
  have hsum2 : (∑' n : ℕ, g n) - ∑' n : ℕ, g_neg n = 2 * ∑' n : ℕ, g (2 * n + 1) := by
    rw [hplus, hminus]; ring
  dsimp only [g, g_neg] at hsum1 hsum2
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  exact ⟨by rw [hsum1]; field_simp [h2], by rw [hsum2]; field_simp [h2]⟩

private lemma tsum_even_odd_of_genfun [CharZero 𝕜] (a m : ℕ) (hm : 1 ≤ m) (ha : a ≤ m)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet a m (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      2⁻¹ * (univariateGenFun a m q + univariateGenFun a m (-q)) ∧
    (∑' n : ℕ, ((lambdaSet a m (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2⁻¹ * (univariateGenFun a m q - univariateGenFun a m (-q)) := by
  rw [univariateGenFun_def, univariateGenFun_def]
  exact tsum_even_odd_of_summable
    ((summable_univariateGenFun (𝕜 := 𝕜) hm ha hq).of_norm)
    ((summable_univariateGenFun (𝕜 := 𝕜) hm ha (q := -q) (by simpa using hq)).of_norm)

private lemma univ_one_two_eq_odd_sq_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    univariateGenFun 1 2 q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_pos
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by decide)
  have hne_odd : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hne1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hne_neg2 : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq2)
  have ham := ariki_mathas_qPochhammerInf (𝕜 := 𝕜) (a := 1) (m := 2) (by decide) (by decide) hq
  rw [univariateGenFun_def, ham]
  simp only [show 1 + 1 = 2 by rfl, show 2 + 2 = 4 by rfl, show 2 + 1 - 1 = 2 by rfl]
  have hs2 := QSeries.qPochhammerInf_sq_eq_mul_neg hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs2
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev
  have heu := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq
  have heu2 := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at heu2
  calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) *
          TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2))
      = (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) := by
        rw [hs2]
        field_simp [hne_neg2]
    _ = 1 * 1 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) := by
        rw [mul_comm (TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)), heu2]
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          (TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf q (q ^ 2)) ^ 2 /
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) := by
        rw [heu]; ring
    _ = (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) ^ 2 *
          TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
        rw [← QSeries.qPochhammerInf_odd_mul_even hq]
        field_simp [hne_odd, hne_neg2]
    _ = TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
        rw [hev]
        field_simp [hne_neg2]

/-- Even-size 2-dissection for $\Lambda^{1,2}$ (`main.tex:828–832`). -/
theorem tsum_card_lambdaSet_one_two_even [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 1 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ∧
    (∑' n : ℕ, ((lambdaSet 1 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 4) (q ^ 8) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hev := (tsum_even_odd_of_genfun (𝕜 := 𝕜) 1 2 (by decide) (by decide) hq).1
  rw [univ_one_two_eq_odd_sq_mul hq,
    univ_one_two_eq_odd_sq_mul (q := -q) (by simpa using hq)] at hev
  simp only [neg_neg, neg_sq] at hev
  have hev' : (∑' n : ℕ, ((lambdaSet 1 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 +
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    rw [hev]
    ring
  refine ⟨hev', ?_⟩
  rw [hev', (odd_sq_pm_split hq).1]
  ring

/-- Odd-size 2-dissection for $\Lambda^{1,2}$ (`main.tex:841–844`). -/
theorem tsum_card_lambdaSet_one_two_odd [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 1 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 -
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ∧
    (∑' n : ℕ, ((lambdaSet 1 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2 * q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2 /
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ 8) (q ^ 8)) := by
  have hod := (tsum_even_odd_of_genfun (𝕜 := 𝕜) 1 2 (by decide) (by decide) hq).2
  rw [univ_one_two_eq_odd_sq_mul hq,
    univ_one_two_eq_odd_sq_mul (q := -q) (by simpa using hq)] at hod
  simp only [neg_neg, neg_sq] at hod
  have hod' : (∑' n : ℕ, ((lambdaSet 1 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 -
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    rw [hod]
    ring
  refine ⟨hod', ?_⟩
  rw [hod', (odd_sq_pm_split hq).2]
  ring

end PhiDissection

/-! ### 3. Remark 4.4 ($(q; q)_\infty$ 2-Dissection) and $\Lambda^{2,2}$ Parity 2-Dissections -/

section EulerDissection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_e {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Quotient representation `(q; q^2)_∞ = (q; q)_∞ / (q^2; q^2)_∞` from Remark 4.4. -/
theorem qPochhammerInf_odd_eq_div {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_e hq two_pos
  have hne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  exact eq_div_of_mul_eq hne (QSeries.qPochhammerInf_odd_mul_even hq)

private lemma summable_pentagonal_zpow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (n * (3 * n - 1) / 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
    have hpos : 0 < n * (3 * n - 1) / 2 := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h1 : 1 ≤ -n := by omega
        have h2 : 4 ≤ -(3 * n - 1) := by omega
        have : 2 ≤ n * (3 * n - 1) := by nlinarith
        omega
      · have : 2 ≤ n * (3 * n - 1) := by nlinarith
        omega
    rw [zero_zpow _ hpos.ne', mul_zero]
  · refine Summable.of_norm ?_
    refine (QCalculus.summable_norm_quintuple_product_left hq (x := (1 : 𝕜)) one_ne_zero).congr
      fun n ↦ ?_
    simp

/-- Remark 4.4 2-dissection of $(q; q)_\infty$ (Hirschhorn (34.10.2)):
$(q; q)_\infty = (q^{12}; q^{32})_\infty (q^{20}; q^{32})_\infty (q^2; q^{16})_\infty
(q^{14}; q^{16})_\infty (q^{16}; q^{16})_\infty - q (q^4; q^{32})_\infty (q^{28}; q^{32})_\infty
(q^6; q^{16})_\infty (q^{10}; q^{16})_\infty (q^{16}; q^{16})_\infty$. -/
theorem euler_qPochhammerInf_two_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf (q ^ 12) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) -
        q * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 28) (q ^ 32) *
          TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16)) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq16 : ‖q ^ 16‖ < 1 := norm_pow_lt_one_e hq (by decide)
    have hq2_ne : -(q ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hq0)
    have hq6_ne : -(q ^ 6) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 6 hq0)
    have hsum := summable_pentagonal_zpow hq
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq,
      TauCeti.tsum_int_eq_sum_fin_tsum hsum 4, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, add_zero, show (((3 : Fin 4) : ℕ) : ℤ) = 3 by rfl]
    have hs0 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4) * q ^ (k * 4 * (3 * (k * 4) - 1) / 2)) =
        ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) * (-(q ^ 2)) ^ (3 * k) := by
      refine tsum_congr fun k ↦ ?_
      have hpar1 : (-1 : 𝕜) ^ (k * 4) = 1 := by rw [mul_comm, zpow_mul]; norm_num
      have hpar2 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (3 * k) = 1 := by
        rw [← zpow_add₀ (by norm_num), show k + 3 * k = 4 * k by ring, zpow_mul]; norm_num
      have hexp : k * 4 * (3 * (k * 4) - 1) / 2 =
          16 * (k * (3 * k - 1) / 2) + 2 * (3 * k) := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, k * (3 * k - 1) = 2 * m := by
          rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (6 * a - 1), by ring⟩
          · exact ⟨(2 * a + 1) * (3 * a + 1), by ring⟩
        have h1 : k * 4 * (3 * (k * 4) - 1) = 2 * (24 * k ^ 2 - 2 * k) := by ring
        rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), hm,
          Int.mul_ediv_cancel_left _ (by norm_num)]
        linear_combination 8 * hm
      calc (-1 : 𝕜) ^ (k * 4) * q ^ (k * 4 * (3 * (k * 4) - 1) / 2)
          = q ^ (16 * (k * (3 * k - 1) / 2) + 2 * (3 * k)) := by rw [hpar1, one_mul, hexp]
        _ = q ^ (16 * (k * (3 * k - 1) / 2)) * q ^ (2 * (3 * k)) := zpow_add₀ hq0 _ _
        _ = (q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 2) ^ (3 * k) := by
            rw [zpow_mul, zpow_mul, show q ^ (16 : ℤ) = q ^ 16 by norm_cast,
              show q ^ (2 : ℤ) = q ^ 2 by norm_cast]
        _ = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (3 * k)) *
              ((q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 2) ^ (3 * k)) := by rw [hpar2, one_mul]
        _ = (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
              ((-1 : 𝕜) ^ (3 * k) * (q ^ 2) ^ (3 * k)) := by ring
        _ = _ := by rw [neg_eq_neg_one_mul (q ^ 2), mul_zpow]
    have hs3 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 3) * q ^ ((k * 4 + 3) * (3 * (k * 4 + 3) - 1) / 2)) =
        ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
          (-(q ^ 2)) ^ (1 - 3 * k) := by
      rw [← Equiv.tsum_eq (Equiv.subRight (1 : ℤ))]
      refine tsum_congr fun k ↦ ?_
      rw [Equiv.subRight_apply]
      have hpar1 : (-1 : 𝕜) ^ ((k - 1) * 4 + 3) = -1 := by
        rw [show (k - 1) * 4 + 3 = 4 * k - 1 by ring, sub_eq_add_neg, zpow_add₀ (by norm_num),
          zpow_mul]
        norm_num
      have hpar2 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (1 - 3 * k) = -1 := by
        rw [← zpow_add₀ (by norm_num), show k + (1 - 3 * k) = 1 + 2 * (-k) by ring,
          zpow_add₀ (by norm_num), zpow_mul]
        norm_num
      have hexp : ((k - 1) * 4 + 3) * (3 * ((k - 1) * 4 + 3) - 1) / 2 =
          16 * (k * (3 * k - 1) / 2) + 2 * (1 - 3 * k) := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, k * (3 * k - 1) = 2 * m := by
          rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (6 * a - 1), by ring⟩
          · exact ⟨(2 * a + 1) * (3 * a + 1), by ring⟩
        have h1 : ((k - 1) * 4 + 3) * (3 * ((k - 1) * 4 + 3) - 1) =
            2 * (24 * k ^ 2 - 14 * k + 2) := by ring
        rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), hm,
          Int.mul_ediv_cancel_left _ (by norm_num)]
        linear_combination 8 * hm
      calc (-1 : 𝕜) ^ ((k - 1) * 4 + 3) *
              q ^ (((k - 1) * 4 + 3) * (3 * ((k - 1) * 4 + 3) - 1) / 2)
          = -q ^ (16 * (k * (3 * k - 1) / 2) + 2 * (1 - 3 * k)) := by
            rw [hpar1, neg_one_mul, hexp]
        _ = -(q ^ (16 * (k * (3 * k - 1) / 2)) * q ^ (2 * (1 - 3 * k))) := by rw [zpow_add₀ hq0]
        _ = -((q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 2) ^ (1 - 3 * k)) := by
            rw [zpow_mul, zpow_mul, show q ^ (16 : ℤ) = q ^ 16 by norm_cast,
              show q ^ (2 : ℤ) = q ^ 2 by norm_cast]
        _ = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (1 - 3 * k)) *
              ((q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 2) ^ (1 - 3 * k)) := by
            rw [hpar2, neg_one_mul]
        _ = (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
              ((-1 : 𝕜) ^ (1 - 3 * k) * (q ^ 2) ^ (1 - 3 * k)) := by ring
        _ = _ := by rw [neg_eq_neg_one_mul (q ^ 2), mul_zpow]
    have hs1 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 1) * q ^ ((k * 4 + 1) * (3 * (k * 4 + 1) - 1) / 2)) =
        -(q * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
          (-(q ^ 6)) ^ (3 * k)) := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      have hpar1 : (-1 : 𝕜) ^ (k * 4 + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), mul_comm k 4, zpow_mul]; norm_num
      have hpar2 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (3 * k) = 1 := by
        rw [← zpow_add₀ (by norm_num), show k + 3 * k = 4 * k by ring, zpow_mul]; norm_num
      have hexp : (k * 4 + 1) * (3 * (k * 4 + 1) - 1) / 2 =
          1 + (16 * (k * (3 * k - 1) / 2) + 6 * (3 * k)) := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, k * (3 * k - 1) = 2 * m := by
          rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (6 * a - 1), by ring⟩
          · exact ⟨(2 * a + 1) * (3 * a + 1), by ring⟩
        have h1 : (k * 4 + 1) * (3 * (k * 4 + 1) - 1) = 2 * (24 * k ^ 2 + 10 * k + 1) := by ring
        rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), hm,
          Int.mul_ediv_cancel_left _ (by norm_num)]
        linear_combination 8 * hm
      calc (-1 : 𝕜) ^ (k * 4 + 1) * q ^ ((k * 4 + 1) * (3 * (k * 4 + 1) - 1) / 2)
          = -(q * (q ^ (16 * (k * (3 * k - 1) / 2)) * q ^ (6 * (3 * k)))) := by
            rw [hpar1, neg_one_mul, hexp, zpow_one_add₀ hq0, zpow_add₀ hq0]
        _ = -(q * (((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (3 * k)) *
              ((q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 6) ^ (3 * k)))) := by
            rw [hpar2, one_mul, zpow_mul, zpow_mul, show q ^ (16 : ℤ) = q ^ 16 by norm_cast,
              show q ^ (6 : ℤ) = q ^ 6 by norm_cast]
        _ = -(q * ((-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
              ((-1 : 𝕜) ^ (3 * k) * (q ^ 6) ^ (3 * k)))) := by ring
        _ = _ := by rw [neg_eq_neg_one_mul (q ^ 6), mul_zpow]
    have hs2 : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 2) * q ^ ((k * 4 + 2) * (3 * (k * 4 + 2) - 1) / 2)) =
        -(q * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
          (-(q ^ 6)) ^ (1 - 3 * k)) := by
      rw [← Equiv.tsum_eq (Equiv.subRight (1 : ℤ)), ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [Equiv.subRight_apply]
      have hpar1 : (-1 : 𝕜) ^ ((k - 1) * 4 + 2) = 1 := by
        rw [show (k - 1) * 4 + 2 = 2 * (2 * k - 1) by ring, zpow_mul]; norm_num
      have hpar2 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (1 - 3 * k) = -1 := by
        rw [← zpow_add₀ (by norm_num), show k + (1 - 3 * k) = 1 + 2 * (-k) by ring,
          zpow_add₀ (by norm_num), zpow_mul]
        norm_num
      have hexp : ((k - 1) * 4 + 2) * (3 * ((k - 1) * 4 + 2) - 1) / 2 =
          1 + (16 * (k * (3 * k - 1) / 2) + 6 * (1 - 3 * k)) := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, k * (3 * k - 1) = 2 * m := by
          rcases Int.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (6 * a - 1), by ring⟩
          · exact ⟨(2 * a + 1) * (3 * a + 1), by ring⟩
        have h1 : ((k - 1) * 4 + 2) * (3 * ((k - 1) * 4 + 2) - 1) =
            2 * (24 * k ^ 2 - 26 * k + 7) := by ring
        rw [h1, Int.mul_ediv_cancel_left _ (by norm_num), hm,
          Int.mul_ediv_cancel_left _ (by norm_num)]
        linear_combination 8 * hm
      calc (-1 : 𝕜) ^ ((k - 1) * 4 + 2) *
              q ^ (((k - 1) * 4 + 2) * (3 * ((k - 1) * 4 + 2) - 1) / 2)
          = -(q * (-1 * (q ^ (16 * (k * (3 * k - 1) / 2)) * q ^ (6 * (1 - 3 * k))))) := by
            rw [hpar1, one_mul, hexp, zpow_one_add₀ hq0, zpow_add₀ hq0]; ring
        _ = -(q * (((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ (1 - 3 * k)) *
              ((q ^ 16) ^ (k * (3 * k - 1) / 2) * (q ^ 6) ^ (1 - 3 * k)))) := by
            rw [hpar2, zpow_mul, zpow_mul, show q ^ (16 : ℤ) = q ^ 16 by norm_cast,
              show q ^ (6 : ℤ) = q ^ 6 by norm_cast]
        _ = -(q * ((-1 : 𝕜) ^ k * (q ^ 16) ^ (k * (3 * k - 1) / 2) *
              ((-1 : 𝕜) ^ (1 - 3 * k) * (q ^ 6) ^ (1 - 3 * k)))) := by ring
        _ = _ := by rw [neg_eq_neg_one_mul (q ^ 6), mul_zpow]
    have heven_sum : (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4) * q ^ (k * 4 * (3 * (k * 4) - 1) / 2)) +
          ∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 3) * q ^ ((k * 4 + 3) * (3 * (k * 4 + 3) - 1) / 2) =
        QCalculus.quintupleProduct (-(q ^ 2)) (q ^ 16) := by
      rw [hs0, hs3,
        ← (QCalculus.summable_norm_quintuple_product_left hq16 hq2_ne).of_norm.tsum_add
          (QCalculus.summable_norm_quintuple_product_inv_branch hq16 hq2_ne).of_norm,
        ← QCalculus.tsum_quintuple_product hq16 hq2_ne]
      exact tsum_congr fun k ↦ by ring
    have hodd_sum :
        (∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 1) * q ^ ((k * 4 + 1) * (3 * (k * 4 + 1) - 1) / 2)) +
          ∑' k : ℤ, (-1 : 𝕜) ^ (k * 4 + 2) * q ^ ((k * 4 + 2) * (3 * (k * 4 + 2) - 1) / 2) =
        -(q * QCalculus.quintupleProduct (-(q ^ 6)) (q ^ 16)) := by
      rw [hs1, hs2, ← neg_add, ← mul_add,
        ← (QCalculus.summable_norm_quintuple_product_left hq16 hq6_ne).of_norm.tsum_add
          (QCalculus.summable_norm_quintuple_product_inv_branch hq16 hq6_ne).of_norm,
        ← QCalculus.tsum_quintuple_product hq16 hq6_ne]
      exact congrArg (fun S ↦ -(q * S)) (tsum_congr fun k ↦ by ring)
    have hrearr : ∀ a b c d : 𝕜, a + b + c + d = (a + d) + (b + c) := fun _ _ _ _ ↦ by ring
    rw [hrearr, heven_sum, hodd_sum, QCalculus.quintupleProduct_def,
      QCalculus.quintupleProduct_def]
    have hp1 : -(q ^ 16) / -(q ^ 2) = q ^ 14 := by field_simp [hq0]
    have hp2 : q ^ 16 / (-(q ^ 2)) ^ 2 = q ^ 12 := by field_simp [hq0]
    have hp3 : q ^ 16 * (-(q ^ 2)) ^ 2 = q ^ 20 := by ring
    have hp4 : -(q ^ 16) / -(q ^ 6) = q ^ 10 := by field_simp [hq0]
    have hp5 : q ^ 16 / (-(q ^ 6)) ^ 2 = q ^ 4 := by field_simp [hq0]
    have hp6 : q ^ 16 * (-(q ^ 6)) ^ 2 = q ^ 28 := by ring
    have h32 : (q ^ 16) ^ 2 = q ^ 32 := by ring
    rw [hp1, hp2, hp3, hp4, hp5, hp6, h32, neg_neg, neg_neg]
    ring

private lemma odd_pm_split [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) + TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ∧
    (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) - TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 =
      q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_e hq two_pos
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_e hq (by decide)
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one_e hq (by decide)
  have hq16 : ‖q ^ 16‖ < 1 := norm_pow_lt_one_e hq (by decide)
  have hne2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hp := euler_qPochhammerInf_two_dissection hq
  have hm := euler_qPochhammerInf_two_dissection (q := -q) (by simpa using hq)
  simp only [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q) ^ 10 = q ^ 10 by ring,
    show (-q) ^ 12 = q ^ 12 by ring, show (-q) ^ 14 = q ^ 14 by ring,
    show (-q) ^ 16 = q ^ 16 by ring, show (-q) ^ 20 = q ^ 20 by ring,
    show (-q) ^ 28 = q ^ 28 by ring, show (-q) ^ 32 = q ^ 32 by ring] at hm
  have hm_odd : TauCeti.qPochhammerInf (-q) (-q) =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    have he := QCalculus.qPochhammerInf_eq_mul_even_odd (q := -q) (-q) (by simpa using hq)
    rw [show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring] at he
    exact he
  rw [← QSeries.qPochhammerInf_odd_mul_even hq] at hp
  rw [hm_odd] at hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hq2_split : TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) *
        TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) := by
    have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq4
    have h2' := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 2) hq8
    have h3 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 6) hq8
    rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 2 * q ^ 4 = q ^ 6 by ring] at h1
    rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 2 * q ^ 8 = q ^ 10 by ring] at h2'
    rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 6 * q ^ 8 = q ^ 14 by ring] at h3
    rw [h1, h2', h3]
    ring
  have hs6 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 6) hq16
  have hs10 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 10) hq16
  have hs2 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq16
  have hs14 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 14) hq16
  rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring] at hs6
  rw [show (q ^ 10) ^ 2 = q ^ 20 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring] at hs10
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring] at hs2
  rw [show (q ^ 14) ^ 2 = q ^ 28 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring] at hs14
  have heu := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at heu
  constructor
  · apply mul_right_cancel₀ hne2
    calc (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) + TauCeti.qPochhammerInf q (q ^ 2)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (2⁻¹ : 𝕜) *
            (TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) +
              TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by ring
      _ = TauCeti.qPochhammerInf (q ^ 12) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 20) (q ^ 32) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by
          rw [hm, hp]; field_simp [h2]; ring
      _ = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
            TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
          rw [hs6, hs10, hq2_split]; ring
      _ = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
            TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
          rw [heu, mul_one]
      _ = _ := by field_simp [hne2]
  · apply mul_right_cancel₀ hne2
    calc (2⁻¹ : 𝕜) * (TauCeti.qPochhammerInf (-q) (q ^ 2) - TauCeti.qPochhammerInf q (q ^ 2)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = (2⁻¹ : 𝕜) *
            (TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) -
              TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by ring
      _ = q * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 32) * TauCeti.qPochhammerInf (q ^ 28) (q ^ 32) *
            TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by
          rw [hm, hp]; field_simp [h2]; ring
      _ = q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
          rw [hs2, hs14, hq2_split]; ring
      _ = q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
            TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
            TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16) *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) := by
          rw [heu, mul_one]
      _ = _ := by field_simp [hne2]

private lemma univ_two_two_eq_odd_mul_even_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    univariateGenFun 2 2 q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_e hq two_pos
  have hne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have ham := ariki_mathas_qPochhammerInf (𝕜 := 𝕜) (a := 2) (m := 2) (by decide) (by decide) hq
  rw [univariateGenFun_def, ham]
  simp only [show 2 + 1 = 3 by rfl, show 2 + 2 = 4 by rfl, show 2 + 1 - 2 = 1 by rfl, pow_one]
  have hev_num : TauCeti.qPochhammerInf (q ^ 3) (q ^ 4) * TauCeti.qPochhammerInf q (q ^ 4) =
      TauCeti.qPochhammerInf q (q ^ 2) := by
    have he := QCalculus.qPochhammerInf_eq_mul_even_odd q hq2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring] at he
    rw [he, mul_comm]
  have hs2 := QSeries.qPochhammerInf_sq_eq_mul_neg hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hs2
  have hev_neg := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -q ^ 2 by ring] at hev_neg
  have hne1 : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h1 : TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q (q ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf q q := by
    field_simp [hne, hne1]
  rw [hev_num, h1, hs2, QSeries.qPochhammerInf_sq_eq_mul_neg hq, hev_neg]
  field_simp [hne1]

/-- Even-size 2-dissection for $\Lambda^{2,2}$ (`main.tex:871–875`). -/
theorem tsum_card_lambdaSet_two_two_even [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 2 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) + TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 ∧
    (∑' n : ℕ, ((lambdaSet 2 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (-q ^ 10) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hev := (tsum_even_odd_of_genfun (𝕜 := 𝕜) 2 2 (by decide) (by decide) hq).1
  rw [univ_two_two_eq_odd_mul_even_sq hq,
    univ_two_two_eq_odd_mul_even_sq (q := -q) (by simpa using hq)] at hev
  simp only [neg_neg, neg_sq] at hev
  have hev' : (∑' n : ℕ, ((lambdaSet 2 2 (2 * n)).card : 𝕜) * q ^ (2 * n)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) + TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by
    rw [hev]
    ring
  refine ⟨hev', ?_⟩
  rw [hev', (odd_pm_split hq).1]

/-- Odd-size 2-dissection for $\Lambda^{2,2}$ (`main.tex:884–888`). -/
theorem tsum_card_lambdaSet_two_two_odd [CharZero 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((lambdaSet 2 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) - TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 ∧
    (∑' n : ℕ, ((lambdaSet 2 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      q * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (-q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (-q ^ 14) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hod := (tsum_even_odd_of_genfun (𝕜 := 𝕜) 2 2 (by decide) (by decide) hq).2
  rw [univ_two_two_eq_odd_mul_even_sq hq,
    univ_two_two_eq_odd_mul_even_sq (q := -q) (by simpa using hq)] at hod
  simp only [neg_neg, neg_sq] at hod
  have hod' : (∑' n : ℕ, ((lambdaSet 2 2 (2 * n + 1)).card : 𝕜) * q ^ (2 * n + 1)) =
      2⁻¹ * (TauCeti.qPochhammerInf (-q) (q ^ 2) - TauCeti.qPochhammerInf q (q ^ 2)) *
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) ^ 2 := by
    rw [hod]
    ring
  refine ⟨hod', ?_⟩
  rw [hod', (odd_pm_split hq).2]

end EulerDissection

/-! ### 4. Real Non-Vacuity Witness -/

/-- Non-vacuity witness at `q = 1 / 2 : ℝ`: both even- and odd-parity 2-dissections for
$\Lambda^{1,2}$ and $\Lambda^{2,2}$ evaluate to strictly positive real numbers matching their
dissected infinite products. -/
theorem parity_dissections_witness :
    0 < (∑' n : ℕ, ((lambdaSet 1 2 (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) ∧
    0 < (∑' n : ℕ, ((lambdaSet 2 2 (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ (2 * n)) := by
  have h1 : Summable fun n : ℕ ↦ ((lambdaSet 1 2 (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ (2 * n) :=
    ((summable_univariateGenFun (𝕜 := ℝ) (a := 1) (m := 2) (by decide) (by decide)
      (by norm_num)).of_norm).comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0))
  have h2 : Summable fun n : ℕ ↦ ((lambdaSet 2 2 (2 * n)).card : ℝ) * (1 / 2 : ℝ) ^ (2 * n) :=
    ((summable_univariateGenFun (𝕜 := ℝ) (a := 2) (m := 2) (by decide) (by decide)
      (by norm_num)).of_norm).comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0))
  have hmem1 : MultiPartition.empty 2 ∈ lambdaSet 1 2 0 := by
    rw [mem_lambdaSet, isStrictMultiRestricted_arikiShift_iff]
    refine ⟨by simp [MultiPartition.size_def], fun _ ↦ isStrictDiagram_bot, fun i hi ↦ ?_⟩
    simp
  have hmem2 : MultiPartition.empty 2 ∈ lambdaSet 2 2 0 := by
    rw [mem_lambdaSet, isStrictMultiRestricted_arikiShift_iff]
    refine ⟨by simp [MultiPartition.size_def], fun _ ↦ isStrictDiagram_bot, fun i hi ↦ ?_⟩
    simp
  have hc1 : 0 < (lambdaSet 1 2 0).card := Finset.card_pos.mpr ⟨_, hmem1⟩
  have hc2 : 0 < (lambdaSet 2 2 0).card := Finset.card_pos.mpr ⟨_, hmem2⟩
  exact ⟨(by positivity : (0 : ℝ) < ((lambdaSet 1 2 0).card : ℝ) * (1 / 2 : ℝ) ^ 0).trans_le
      (h1.le_tsum 0 fun _ _ ↦ by positivity),
    (by positivity : (0 : ℝ) < ((lambdaSet 2 2 0).card : ℝ) * (1 / 2 : ℝ) ^ 0).trans_le
      (h2.le_tsum 0 fun _ _ ↦ by positivity)⟩

end Papers.arxiv_2209_07713
