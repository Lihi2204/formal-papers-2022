module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.DualNetFormula

import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dual-Net Cardinality Bounds (Steps I and II)

This module proves the two foundational counting bounds for coupled dual-net pairs in higher-order
binary digital sequences:

1. **Step I (`card_dualNetLevel_le`)**: for any order-$\alpha$ digital $(t, d)$-sequence over
   $\mathbb{Z}_2$, the number of nonzero dual-net vectors $\mathbf{k} \in \mathcal{D}_m^*$ with
   $\mu(\mathbf{k}) = z_1$ is at most $(z_1 + 1)^{d - 1} 2^{z_1 + t - m}$, proved via
   rank-nullity over $\mathbb{Z}_2$ and the order-1 digital net property.
2. **Step II (`card_dualPartnerLevel_le`)**: for $\alpha \ge 3$ and any fixed $\mathbf{k}$, the
   number of partners $\mathbf{l} \in \mathcal{D}_{m_2}^*$ with $\rho(\mathbf{k}, \mathbf{l})
   \neq 0$ and $\mu(\mathbf{l}) = z_2$ is at most $18^d (z_2 + t - m_2)^{2d}$, proved using the
   order-2 and order-3 digital net properties and the three support regimes of $\rho(k_j, l_j)$.

## Main declarations

- `Papers.arxiv_2212_05747.card_dualNetLevel_le`: Step I rank-nullity bound on
  `(dualNetLevel C α m z₁).card`.
- `nthBitPos_four_le_two_of_rho1D_ne_zero`: structural bit-position inequality $a_5 \le b_3$
  whenever $\rho(k, l) \neq 0$.
- `card_dualPartnerLevel_le`: Step II partner cardinality bound on
  `(dualPartnerLevel C α m₂ k z₂).card`.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 3, proof of Theorem 9 / paper Theorem 2 at
  line 497, and the cited dual-net cardinality bounds of Dick--Pillichshammer (2014)):
  `card_dualNetLevel_le`, `nthBitPos_four_le_two_of_rho1D_ne_zero`, `card_dualPartnerLevel_le`.

-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_05747

/-! ### 1. Step I: Rank-Nullity Bound on a Single Dual-Net Level -/

private lemma exists_le_sum_eq_min {d : ℕ} (a : Fin d → ℕ) (q : ℕ) :
    ∃ s : Fin d → ℕ, (∀ j, s j ≤ a j) ∧ ∑ j : Fin d, s j = min (∑ j : Fin d, a j) q := by
  induction d generalizing q with
  | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩
  | succ d ih =>
    let s₀ := min (a 0) q
    obtain ⟨s', hs'le, hs'sum⟩ := ih (fun j : Fin d ↦ a j.succ) (q - s₀)
    refine ⟨Fin.cons s₀ s', fun j ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact min_le_left _ _
      · exact hs'le i
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hs'sum, s₀]
      omega

private lemma card_tuple_sum_eq_le {d z : ℕ} (hd : 1 ≤ d) :
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (z + 1)).filter
        fun v : Fin d → ℕ ↦ ∑ j : Fin d, v j = z).card ≤ (z + 1) ^ (d - 1) := by
  let S := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (z + 1)).filter
    fun v : Fin d → ℕ ↦ ∑ j : Fin d, v j = z
  let T : Finset (Fin (d - 1) → Fin (z + 1)) := Finset.univ
  have hT : T.card = (z + 1) ^ (d - 1) := by
    simp [T, Fintype.card_fin]
  rw [← hT]
  let last : Fin d := ⟨d - 1, by omega⟩
  let emb : Fin (d - 1) → Fin d := Fin.castLE (Nat.sub_le d 1)
  let φ : (Fin d → ℕ) → (Fin (d - 1) → Fin (z + 1)) := fun v i ↦
    ⟨min (v (emb i)) z, Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) fun v₁ hv₁ v₂ hv₂ heq ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range] at hv₁ hv₂
  have hlt (i : Fin (d - 1)) : v₁ (emb i) = v₂ (emb i) := by
    have h1 : (φ v₁ i).1 = (φ v₂ i).1 := by rw [heq]
    simp only [φ] at h1
    have hv1i : v₁ (emb i) ≤ z := Nat.lt_succ_iff.mp (hv₁.1 (emb i))
    have hv2i : v₂ (emb i) ≤ z := Nat.lt_succ_iff.mp (hv₂.1 (emb i))
    omega
  have hsum_erase (v : Fin d → ℕ) :
      ∑ j : Fin d, v j = v last + ∑ j ∈ Finset.univ.erase last, v j :=
    (Finset.add_sum_erase Finset.univ v (Finset.mem_univ last)).symm
  have herase_eq : ∑ j ∈ Finset.univ.erase last, v₁ j = ∑ j ∈ Finset.univ.erase last, v₂ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j.1 ≠ d - 1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
    have hjlt : j.1 < d - 1 := by omega
    have heqj : emb ⟨j.1, hjlt⟩ = j := Fin.ext rfl
    rw [← heqj]; exact hlt ⟨j.1, hjlt⟩
  have hlast : v₁ last = v₂ last := by
    have h1 := hv₁.2; have h2 := hv₂.2
    rw [hsum_erase v₁] at h1; rw [hsum_erase v₂] at h2; omega
  ext j
  by_cases hj : j.1 = d - 1
  · have : j = last := Fin.ext hj; subst this; exact hlast
  · have hjlt : j.1 < d - 1 := by omega
    have heqj : emb ⟨j.1, hjlt⟩ = j := Fin.ext rfl
    rw [← heqj]; exact hlt ⟨j.1, hjlt⟩

private lemma card_dualNet_fixed_profile {d α t m : ℕ} {C : DigitalSeqMatrix d}
    (hC : IsOrderAlphaDigitalSeq α t C) (v : Fin d → ℕ) :
    ((dualNetLevel C α m (∑ j : Fin d, v j)).filter
        fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j).card ≤
      2 ^ ((∑ j : Fin d, v j) + t - m) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := (dualNetLevel C α m (∑ j : Fin d, v j)).filter
    fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j
  let I := Σ j : Fin d, Fin (v j - 1)
  let F := ∑ j : Fin d, (v j - 1)
  have hIcard : Fintype.card I = F := by
    simp [I, F, Fintype.card_sigma, Fintype.card_fin]
  have hF_le : F ≤ ∑ j : Fin d, v j :=
    Finset.sum_le_sum fun j _ ↦ Nat.sub_le (v j) 1
  let w : I → (Fin m → ZMod 2) := fun u ↦
    if h : u.2.1 < α * m then C.truncNet (α * m) m u.1 ⟨u.2.1, h⟩ else 0
  let L : (I → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x ↦ ∑ u : I, x u • w u
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let f : Fin m → ZMod 2 := - ∑ j : Fin d,
    if h : 1 ≤ v j ∧ v j - 1 < α * m then C.truncNet (α * m) m j ⟨v j - 1, h.2⟩ else 0
  let φ : (Fin d → ℕ) → (I → ZMod 2) := fun k u ↦ (QMC.digit 2 (k u.1) u.2.1 : ZMod 2)
  have hφ_sol : ∀ k ∈ S, L (φ k) = f := fun k hk ↦ by
    simp only [S, Finset.mem_filter, mem_dualNetLevel, mem_dualNetNz] at hk
    rcases hk with ⟨⟨⟨_, hkD⟩, _⟩, hv⟩
    have hdual : ∑ j : Fin d, ∑ r : Fin (α * m),
        (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r = 0 := by
      ext c
      have h := congr_fun ((inDualNet_def _ _).mp hkD) c
      rw [Finset.sum_apply, Pi.zero_apply] at h
      rw [Finset.sum_apply, Pi.zero_apply, ← h]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [Matrix.transpose_apply, mul_comm]
    have hL_eq : L (φ k) - f = ∑ j : Fin d, ∑ r : Fin (α * m),
        (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, f, sub_neg_eq_add]
      rw [Fintype.sum_sigma, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdig_top (hj : 1 ≤ v j) : QMC.digit 2 (k j) (v j - 1) = 1 := by
        have hkj : k j ≠ 0 := by
          intro h0; have h := hv j; rw [h0] at h; simp [topBit1_def] at h; omega
        have hlog : Nat.log 2 (k j) = v j - 1 := by
          have := hv j
          rw [topBit1_def, QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hkj] at this
          omega
        have hne := QMC.digit_log_ne_zero (by norm_num : 1 < 2) hkj
        have hlt := QMC.digit_lt (by norm_num : 0 < 2) (k j) (Nat.log 2 (k j))
        rw [hlog] at hne hlt; omega
      have hdig_hi (r : ℕ) (hr : v j ≤ r) : QMC.digit 2 (k j) r = 0 :=
        QMC.digit_eq_zero_of_ge_digitLen (by norm_num) (by rw [← topBit1_def, hv j]; exact hr)
      have hsub1 : ∑ r : Fin (v j - 1), φ k ⟨j, r⟩ • w ⟨j, r⟩ =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (α * m) ↦ r.1 < v j - 1),
            (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r := by
        let A := Finset.univ.filter (fun r : Fin (v j - 1) ↦ r.1 < α * m)
        have hA : ∑ r : Fin (v j - 1), φ k ⟨j, r⟩ • w ⟨j, r⟩ =
            ∑ r ∈ A, φ k ⟨j, r⟩ • w ⟨j, r⟩ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [w, hr]
        rw [hA]
        refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
          (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (α * m) → ℕ) h))
          (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩)
          (fun r hr ↦ by
            have hlt : r.1 < α * m := (Finset.mem_filter.mp hr).2
            simp [φ, w, hlt])
      rw [hsub1]
      have hsplit : ∑ r : Fin (α * m),
          (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (α * m) ↦ r.1 < v j - 1),
            (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (α * m) ↦ ¬ r.1 < v j - 1),
            (QMC.digit 2 (k j) r.1 : ZMod 2) • C.truncNet (α * m) m j r) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      congr 1
      by_cases htop : 1 ≤ v j ∧ v j - 1 < α * m
      · simp only [htop]
        symm
        rw [Finset.sum_eq_single (⟨v j - 1, htop.2⟩ : Fin (α * m))]
        · simp [hdig_top htop.1]
        · intro r hr hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
          have hrv : v j ≤ r.1 := by
            have : r.1 ≠ v j - 1 := fun h ↦ hne (Fin.ext h)
            omega
          simp [hdig_hi r.1 hrv]
        · intro habs
          exfalso
          exact habs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr le_rfl⟩)
      · simp only [htop, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
        have hrv : v j ≤ r.1 := by omega
        simp [hdig_hi r.1 hrv]
    exact sub_eq_zero.mp (hL_eq.trans hdual)
  have hφ_inj : Set.InjOn φ S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    ext j
    refine QMC.nat_eq_of_digit_eq (by norm_num : 1 < 2) fun r ↦ ?_
    by_cases hr : r < v j - 1
    · have h := congr_fun heq ⟨j, ⟨r, hr⟩⟩
      simp only [φ] at h
      have h1 := QMC.digit_lt (by norm_num : 0 < 2) (k₁ j) r
      have h2 := QMC.digit_lt (by norm_num : 0 < 2) (k₂ j) r
      have hv1 := congr_arg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv1
    · by_cases htop : 1 ≤ v j ∧ r = v j - 1
      · have hne1 : k₁ j ≠ 0 := by
          intro h0; have := hk₁.2 j; rw [h0] at this; simp [topBit1_def] at this; omega
        have hne2 : k₂ j ≠ 0 := by
          intro h0; have := hk₂.2 j; rw [h0] at this; simp [topBit1_def] at this; omega
        have hlog1 : Nat.log 2 (k₁ j) = r := by
          have := hk₁.2 j
          rw [topBit1_def, QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at this
          omega
        have hlog2 : Nat.log 2 (k₂ j) = r := by
          have := hk₂.2 j
          rw [topBit1_def, QMC.digitLen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at this
          omega
        have h1 := QMC.digit_log_ne_zero (by norm_num : 1 < 2) hne1
        have h2 := QMC.digit_log_ne_zero (by norm_num : 1 < 2) hne2
        have hl1 := QMC.digit_lt (by norm_num : 0 < 2) (k₁ j) r
        have hl2 := QMC.digit_lt (by norm_num : 0 < 2) (k₂ j) r
        rw [hlog1] at h1; rw [hlog2] at h2; omega
      · have hge : v j ≤ r := by omega
        have hge1 : QMC.digitLen 2 (k₁ j) ≤ r := by rw [← topBit1_def, hk₁.2 j]; exact hge
        have hge2 : QMC.digitLen 2 (k₂ j) ≤ r := by rw [← topBit1_def, hk₂.2 j]; exact hge
        rw [QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hge1,
          QMC.digit_eq_zero_of_ge_digitLen (by norm_num) hge2]
  by_cases hS : S.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hS
    have hcard_ker : S.card ≤ Fintype.card (LinearMap.ker L) := by
      let ψ : (Fin d → ℕ) → LinearMap.ker L := fun k ↦
        if hk : k ∈ S then ⟨φ k - φ k₀, by
          rw [LinearMap.mem_ker, map_sub, hφ_sol k hk, hφ_sol k₀ hk₀, sub_self]⟩
        else 0
      refine Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
      have hk₁' : k₁ ∈ S := Finset.mem_coe.mp hk₁
      have hk₂' : k₂ ∈ S := Finset.mem_coe.mp hk₂
      have hsub : φ k₁ - φ k₀ = φ k₂ - φ k₀ := by
        have := congr_arg Subtype.val heq
        simpa [ψ, hk₁', hk₂'] using this
      exact hφ_inj hk₁ hk₂ (sub_left_inj.mp hsub)
    have hker_pow : Fintype.card (LinearMap.ker L) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    have hrank_null := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (I → ZMod 2) = F := by
      rw [Module.finrank_pi, hIcard]
    have hrange_lb : min F (m - t) ≤ Module.finrank (ZMod 2) (LinearMap.range L) := by
      by_cases hmt : m ≤ t
      · simp [Nat.sub_eq_zero_of_le hmt]
      · push Not at hmt
        have hm_gt : t / α < m := by
          have : t / α ≤ t := Nat.div_le_self t α
          omega
        have hC' := (isOrderAlphaDigitalSeq_def _ _ _).mp hC
        have hnet1 : IsOrderAlphaDigitalNet 1 t (C.truncNet (α * m) m) := by
          have h1 := (hC'.2 m hm_gt).of_le_self le_rfl hC'.1
          exact isOrderAlphaDigitalNet_mono h1 (nat_ceil_mul_div_le hC'.1 hC'.1) (by omega)
        obtain ⟨s, hs_le, hs_sum⟩ := exists_le_sum_eq_min (fun j : Fin d ↦ v j - 1) (m - t)
        have hs_lt_αm (j : Fin d) : s j ≤ α * m := by
          have h1 : s j ≤ ∑ i : Fin d, s i :=
            Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have h2 : ∑ i : Fin d, s i ≤ m - t := hs_sum ▸ min_le_right _ _
          have h3 : m ≤ α * m := Nat.le_mul_of_pos_left m (Nat.lt_of_lt_of_le Nat.zero_lt_one hC'.1)
          omega
        let R : Fin d → Finset (Fin (α * m)) := fun j ↦
          Finset.univ.filter fun r : Fin (α * m) ↦ r.1 < s j
        have hR_card (j : Fin d) : (R j).card = s j := by
          have hbij : (R j).card = (Finset.range (s j)).card :=
            Finset.card_bij (fun r _ ↦ r.1)
              (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le (hs_lt_αm j)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
          simpa using hbij
        have hR_rw (j : Fin d) : rowWeight 1 (R j) ≤ s j := by
          rw [rowWeight_def]
          by_cases hsj : s j = 0
          · have hem : R j = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro r hr; simp only [R, Finset.mem_filter] at hr; omega
            simp [hem, hsj]
          · cases hL : ((R j).image Fin.val).sort (· ≥ ·) with
            | nil =>
              have hlen := Finset.length_sort (s := (R j).image Fin.val) (r := (· ≥ ·))
              rw [hL, List.length_nil] at hlen
              have hcard0 : (R j).card = 0 := by
                have := Finset.card_image_of_injective (R j) Fin.val_injective
                omega
              rw [hcard0]; simp
            | cons a tl =>
              have ha_mem : a ∈ (R j).image Fin.val :=
                (Finset.mem_sort (· ≥ ·)).mp (by rw [hL]; simp)
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha_mem
              have hrlt : r.1 < s j := (Finset.mem_filter.mp hr).2
              simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
                add_zero]
              have hmin : min 1 (R j).card ≤ 1 := min_le_left 1 _
              omega
        have hR_sum : ∑ j : Fin d, rowWeight 1 (R j) ≤ 1 * m - t := by
          calc ∑ j : Fin d, rowWeight 1 (R j) ≤ ∑ j : Fin d, s j :=
                Finset.sum_le_sum fun j _ ↦ hR_rw j
            _ ≤ m - t := hs_sum ▸ min_le_right _ _
            _ = 1 * m - t := by rw [one_mul]
        have hli := ((isOrderAlphaDigitalNet_def _ _ _).mp hnet1).2.2.2.2 R hR_sum
        let embed : (Σ j : Fin d, R j) → LinearMap.range L := fun x ↦
          ⟨C.truncNet (α * m) m x.1 x.2.1, by
            have hrlt : x.2.1.1 < v x.1 - 1 :=
              ((Finset.mem_filter.mp x.2.2).2).trans_le (hs_le x.1)
            refine ⟨Pi.single ⟨x.1, ⟨x.2.1.1, hrlt⟩⟩ (1 : ZMod 2), ?_⟩
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single ⟨x.1, ⟨x.2.1.1, hrlt⟩⟩
              (fun u _ hu ↦ by simp [Pi.single_eq_of_ne hu])
              (fun habs ↦ absurd (Finset.mem_univ _) habs)]
            simp [w, x.2.1.2]⟩
        have hli_range : LinearIndependent (ZMod 2) embed := by
          have hcomp : ((LinearMap.range L).subtype ∘ embed) =
              fun x : Σ j : Fin d, R j ↦ C.truncNet (α * m) m x.1 x.2.1 := rfl
          exact LinearIndependent.of_comp (LinearMap.range L).subtype (hcomp ▸ hli)
        have hcard_eq : Fintype.card (Σ j : Fin d, R j) = min F (m - t) := by
          rw [Fintype.card_sigma]
          simp_rw [Fintype.card_coe, hR_card]
          exact hs_sum
        rw [← hcard_eq]
        exact hli_range.fintype_card_le_finrank
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker L) ≤ (∑ j : Fin d, v j) + t - m := by
      omega
    exact hcard_ker.trans (by rw [hker_pow]; exact Nat.pow_le_pow_right (by norm_num) hker_le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [show (dualNetLevel C α m (∑ j : Fin d, v j)).filter
        (fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j) = ∅ from hS]
    simp

/-- Cardinality upper bound on a single dual-net $\mu$-weight level set. -/
theorem card_dualNetLevel_le {d α t m z₁ : ℕ} {C : DigitalSeqMatrix d}
    (hd : 1 ≤ d) (hC : IsOrderAlphaDigitalSeq α t C) :
    (dualNetLevel C α m z₁).card ≤ (z₁ + 1) ^ (d - 1) * 2 ^ (z₁ + t - m) := by
  classical
  let V := (Fintype.piFinset fun _ : Fin d ↦ Finset.range (z₁ + 1)).filter
    fun v : Fin d → ℕ ↦ ∑ j : Fin d, v j = z₁
  have hsub : dualNetLevel C α m z₁ ⊆
      V.biUnion fun v ↦
        (dualNetLevel C α m z₁).filter fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j := by
    intro k hk
    rw [Finset.mem_biUnion]
    refine ⟨fun j ↦ topBit1 (k j), ?_, Finset.mem_filter.mpr ⟨hk, fun _ ↦ rfl⟩⟩
    have hmu := (mem_dualNetLevel.mp hk).2
    rw [muWeight_def] at hmu
    simp only [V, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun j ↦ ?_, hmu⟩
    have hle : topBit1 (k j) ≤ z₁ := by
      rw [← hmu]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ topBit1 (k i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  calc (dualNetLevel C α m z₁).card
      ≤ (V.biUnion fun v ↦ (dualNetLevel C α m z₁).filter
          fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, ((dualNetLevel C α m z₁).filter
          fun k ↦ ∀ j : Fin d, topBit1 (k j) = v j).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ V, 2 ^ (z₁ + t - m) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hvsum : ∑ j : Fin d, v j = z₁ := (Finset.mem_filter.mp hv).2
        have h := card_dualNet_fixed_profile (m := m) hC v
        rw [hvsum] at h
        exact h
    _ = V.card * 2 ^ (z₁ + t - m) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (z₁ + 1) ^ (d - 1) * 2 ^ (z₁ + t - m) :=
        Nat.mul_le_mul_right _ (card_tuple_sum_eq_le hd)

/-! ### 2. Step II: Partner Cardinality Bound via Order-2 and Order-3 Properties -/

private lemma rho1D_ne_zero_cases {k l : ℕ} (h : rho1D k l ≠ 0) :
    (topRem l = topRem k ∧ (k = 0 ↔ l = 0)) ∨
      (0 < topRem k ∧ secondRem k = l) ∨
      (0 < topRem l ∧ k = secondRem l) := by
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hl0 : l = 0
    · subst hl0; exact Or.inl ⟨rfl, Iff.rfl⟩
    · exact absurd (rho1D_of_zero_left (Nat.one_le_iff_ne_zero.mpr hl0)) h
  by_cases hl0 : l = 0
  · subst hl0; exact absurd (rho1D_of_zero_right (Nat.one_le_iff_ne_zero.mpr hk0)) h
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  rw [rho1D_eq hk1 hl1] at h
  by_cases h1 : k = l
  · subst h1; exact Or.inl ⟨rfl, Iff.rfl⟩
  by_cases h2 : topRem k = topRem l ∧ 0 < topRem k
  · exact Or.inl ⟨h2.1.symm, ⟨fun h0 ↦ absurd h0 hk0, fun h0 ↦ absurd h0 hl0⟩⟩
  by_cases h3 : 0 < topRem k ∧ secondRem k = l
  · exact Or.inr (Or.inl h3)
  by_cases h4 : 0 < topRem l ∧ k = secondRem l
  · exact Or.inr (Or.inr h4)
  simp only [h1, h2, h3, h4, ↓reduceIte] at h
  exact absurd rfl h

/-- Structural bit-position inequality: whenever $\rho(k, l) \neq 0$, the 5th leading bit
position of $k$ is at most the 3rd leading bit position of $l$ ($a_5 \le b_3$). -/
theorem nthBitPos_four_le_two_of_rho1D_ne_zero {k l : ℕ} (h : rho1D k l ≠ 0) :
    nthBitPos k 4 ≤ nthBitPos l 2 := by
  rcases rho1D_ne_zero_cases h with ⟨hrem, _⟩ | ⟨_, hsec⟩ | ⟨_, hsec⟩
  · conv_lhs => rw [nthBitPos_succ_right]
    conv_rhs => rw [nthBitPos_succ_right]
    rw [hrem]
    exact nthBitPos_antitone (topRem k) (by norm_num)
  · rw [← hsec, nthBitPos_succ_right, nthBitPos_succ_right,
      show topRem (topRem k) = secondRem k from rfl]
  · rw [hsec, nthBitPos_two_right, ← nthBitPos_zero_right (secondRem l)]
    exact nthBitPos_antitone (secondRem l) (Nat.zero_le 4)

private def b3Fixed (k : ℕ) (τ : Fin 3) : ℕ :=
  match τ.1 with
  | 0 => nthBitPos k 2
  | 1 => nthBitPos (secondRem k) 2
  | _ => nthBitPos k 0

private lemma partner_regime_props {k l : ℕ} (h : rho1D k l ≠ 0) :
    ∃ τ : Fin 3,
      nthBitPos l 2 = b3Fixed k τ ∧
        ((τ = 0 ∧ topRem l = topRem k ∧ (k = 0 ↔ l = 0)) ∨
          (τ = 1 ∧ l = secondRem k) ∨
          (τ = 2 ∧ secondRem l = k)) := by
  rcases rho1D_ne_zero_cases h with ⟨hrem, h0⟩ | ⟨_, hsec⟩ | ⟨_, hsec⟩
  · refine ⟨0, ?_, Or.inl ⟨rfl, hrem, h0⟩⟩
    dsimp [b3Fixed]
    conv_lhs => rw [nthBitPos_succ_right]
    conv_rhs => rw [nthBitPos_succ_right]
    rw [hrem]
    rfl
  · refine ⟨1, ?_, Or.inr (Or.inl ⟨rfl, hsec.symm⟩)⟩
    dsimp [b3Fixed]
    rw [← hsec]
    rfl
  · refine ⟨2, ?_, Or.inr (Or.inr ⟨rfl, hsec.symm⟩)⟩
    dsimp [b3Fixed]
    rw [nthBitPos_two_right, ← hsec, nthBitPos_zero_right]
    rfl

private lemma nat_eq_of_topBit1_topRem {a b : ℕ} (h1 : topBit1 a = topBit1 b)
    (h2 : topRem a = topRem b) : a = b := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by
      by_contra hne
      have := topBit1_pos (Nat.one_le_iff_ne_zero.mpr hne)
      rw [← h1, topBit1_def] at this; simp at this
    exact hb.symm
  · have hb : b ≠ 0 := by
      intro h0; subst h0
      have := topBit1_pos (Nat.one_le_iff_ne_zero.mpr ha)
      rw [h1, topBit1_def] at this; simp at this
    have ha1 := topRem_add_pow (Nat.one_le_iff_ne_zero.mpr ha)
    have hb1 := topRem_add_pow (Nat.one_le_iff_ne_zero.mpr hb)
    rw [h1, h2] at ha1
    omega

/-- For any fixed $\mathbf{k}$, the number of partners $\mathbf{l} \in \mathcal{D}_{m_2}^*$ with
$\rho(\mathbf{k}, \mathbf{l}) \neq 0$ and $\mu(\mathbf{l}) = z_2$ is at most
$18^d (z_2 + t - m_2)^{2d}$. -/
theorem card_dualPartnerLevel_le {d α t m₂ z₂ : ℕ} {C : DigitalSeqMatrix d}
    (hα : 3 ≤ α) (hC : IsOrderAlphaDigitalSeq α t C) (k : Fin d → ℕ) :
    (dualPartnerLevel C α m₂ k z₂).card ≤ 18 ^ d * (z₂ + t - m₂) ^ (2 * d) := by
  classical
  let R := dualPartnerLevel C α m₂ k z₂
  by_cases hR : R.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hR
    have hm₂_lt : m₂ < z₂ + t := by
      have h := mem_dualPartnerLevel.mp hl₀
      have hnz := mem_dualNetNz.mp h.1
      rw [← h.2.2]
      exact muWeight_gt_of_inDualNet hC hnz.1 hnz.2
    set z₂' := z₂ + t - m₂
    have hz₂'_pos : 1 ≤ z₂' := by omega
    let B := (Fin d → Fin 3) × (Fin d → Fin (2 * z₂')) × (Fin d → Fin (3 * z₂'))
    have hB_card : Fintype.card B = 18 ^ d * z₂' ^ (2 * d) := by
      simp only [B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      calc 3 ^ d * ((2 * z₂') ^ d * (3 * z₂') ^ d)
          = 3 ^ d * (2 ^ d * z₂' ^ d * (3 ^ d * z₂' ^ d)) := by rw [mul_pow, mul_pow]
        _ = (3 * 2 * 3) ^ d * (z₂' ^ d * z₂' ^ d) := by rw [mul_pow, mul_pow]; ring
        _ = 18 ^ d * z₂' ^ (2 * d) := by rw [← pow_add, ← two_mul]
    rw [← hB_card]
    have hchoose : ∀ l ∈ R, ∃ p : B,
        (∀ j, nthBitPos (l j) 2 = b3Fixed (k j) (p.1 j)) ∧
        (∀ j, ((p.1 j = 0 ∧ topRem (l j) = topRem (k j) ∧ (k j = 0 ↔ l j = 0)) ∨
          (p.1 j = 1 ∧ l j = secondRem (k j)) ∨
          (p.1 j = 2 ∧ secondRem (l j) = k j))) ∧
        (∀ j, (p.2.1 j).1 = nthBitPos (l j) 0 - nthBitPos (l j) 1) ∧
        (∀ j, (p.2.2 j).1 = nthBitPos (l j) 1 - nthBitPos (l j) 2) := by
      intro l hl
      have hmem := mem_dualPartnerLevel.mp hl
      have hnz := mem_dualNetNz.mp hmem.1
      have hrho : ∀ j : Fin d, rho1D (k j) (l j) ≠ 0 := fun j h0 ↦
        hmem.2.1 (by rw [rhoMulti_def]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
      choose τ hτb3 hτcase using fun j ↦ partner_regime_props (hrho j)
      have hdw2 := dickWeightMulti_gt_of_inDualNet hC (by norm_num : 1 ≤ 2) (by omega : 2 ≤ α)
        hnz.1 hnz.2
      have hdw3 := dickWeightMulti_gt_of_inDualNet hC (by norm_num : 1 ≤ 3) (by omega : 3 ≤ α)
        hnz.1 hnz.2
      have hdw2_eq : QMC.dickWeightMulti 2 2 l =
          z₂ + ∑ j : Fin d, nthBitPos (l j) 1 := by
        rw [QMC.dickWeightMulti_def, ← hmem.2.2, muWeight_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dickWeight_two_eq_sum_nthBitPos, Finset.sum_range_succ, Finset.sum_range_one,
          nthBitPos_zero_right]
      have hdw3_eq : QMC.dickWeightMulti 2 3 l =
          z₂ + (∑ j : Fin d, nthBitPos (l j) 1) + ∑ j : Fin d, nthBitPos (l j) 2 := by
        rw [QMC.dickWeightMulti_def, ← hmem.2.2, muWeight_def, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dickWeight_two_eq_sum_nthBitPos, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, nthBitPos_zero_right]
      have hδ1_sum : ∑ j : Fin d, (nthBitPos (l j) 0 - nthBitPos (l j) 1) +
          ∑ j : Fin d, nthBitPos (l j) 1 = z₂ := by
        rw [← Finset.sum_add_distrib, ← hmem.2.2, muWeight_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← nthBitPos_zero_right (l j)]
        exact Nat.sub_add_cancel (nthBitPos_succ_le (l j) 0)
      have hδ2_sum : ∑ j : Fin d, (nthBitPos (l j) 1 - nthBitPos (l j) 2) +
          ∑ j : Fin d, nthBitPos (l j) 2 = ∑ j : Fin d, nthBitPos (l j) 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (nthBitPos_succ_le (l j) 1)
      have hb2_le : ∑ j : Fin d, nthBitPos (l j) 1 ≤ z₂ := by omega
      have hδ1_lt (j : Fin d) : nthBitPos (l j) 0 - nthBitPos (l j) 1 < 2 * z₂' := by
        have h1 : nthBitPos (l j) 0 - nthBitPos (l j) 1 ≤
            ∑ i : Fin d, (nthBitPos (l i) 0 - nthBitPos (l i) 1) :=
          Finset.single_le_sum (f := fun i : Fin d ↦ nthBitPos (l i) 0 - nthBitPos (l i) 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hδ2_lt (j : Fin d) : nthBitPos (l j) 1 - nthBitPos (l j) 2 < 3 * z₂' := by
        have h1 : nthBitPos (l j) 1 - nthBitPos (l j) 2 ≤
            ∑ i : Fin d, (nthBitPos (l i) 1 - nthBitPos (l i) 2) :=
          Finset.single_le_sum (f := fun i : Fin d ↦ nthBitPos (l i) 1 - nthBitPos (l i) 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      refine ⟨(τ, (fun j ↦ ⟨nthBitPos (l j) 0 - nthBitPos (l j) 1, hδ1_lt j⟩),
          (fun j ↦ ⟨nthBitPos (l j) 1 - nthBitPos (l j) 2, hδ2_lt j⟩)),
        hτb3, hτcase, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let φ : (Fin d → ℕ) → B := fun l ↦
      if hl : l ∈ R then (hchoose l hl).choose
      else (fun _ ↦ 0, fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩)
    refine Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) fun l₁ hl₁ l₂ hl₂ heq ↦ ?_
    have hl₁' : l₁ ∈ R := Finset.mem_coe.mp hl₁
    have hl₂' : l₂ ∈ R := Finset.mem_coe.mp hl₂
    have heq' : (hchoose l₁ hl₁').choose = (hchoose l₂ hl₂').choose := by
      simpa [φ, hl₁', hl₂'] using heq
    have hp1 := (hchoose l₁ hl₁').choose_spec
    have hp2 := (hchoose l₂ hl₂').choose_spec
    ext j
    have hb3 : nthBitPos (l₁ j) 2 = nthBitPos (l₂ j) 2 := by
      rw [hp1.1 j, hp2.1 j, heq']
    have hδ2 : nthBitPos (l₁ j) 1 - nthBitPos (l₁ j) 2 =
        nthBitPos (l₂ j) 1 - nthBitPos (l₂ j) 2 := by
      rw [← hp1.2.2.2 j, ← hp2.2.2.2 j, heq']
    have hδ1 : nthBitPos (l₁ j) 0 - nthBitPos (l₁ j) 1 =
        nthBitPos (l₂ j) 0 - nthBitPos (l₂ j) 1 := by
      rw [← hp1.2.2.1 j, ← hp2.2.2.1 j, heq']
    have hb2 : nthBitPos (l₁ j) 1 = nthBitPos (l₂ j) 1 := by
      have h1 : nthBitPos (l₁ j) 2 ≤ nthBitPos (l₁ j) 1 := nthBitPos_succ_le (l₁ j) 1
      have h2 : nthBitPos (l₂ j) 2 ≤ nthBitPos (l₂ j) 1 := nthBitPos_succ_le (l₂ j) 1
      omega
    have hb1 : nthBitPos (l₁ j) 0 = nthBitPos (l₂ j) 0 := by
      have h1 : nthBitPos (l₁ j) 1 ≤ nthBitPos (l₁ j) 0 := nthBitPos_succ_le (l₁ j) 0
      have h2 : nthBitPos (l₂ j) 1 ≤ nthBitPos (l₂ j) 0 := nthBitPos_succ_le (l₂ j) 0
      omega
    have htb1 : topBit1 (l₁ j) = topBit1 (l₂ j) := by
      simpa [nthBitPos_zero_right] using hb1
    have htb2 : topBit1 (topRem (l₁ j)) = topBit1 (topRem (l₂ j)) := by
      simpa [nthBitPos_one_right, secondBit1_def, topBit1_def] using hb2
    have hcase1 := hp1.2.1 j
    have hcase2 := hp2.2.1 j
    rw [heq'] at hcase1
    rcases hcase1 with ⟨hτ, hrem1, _⟩ | ⟨hτ, heq1⟩ | ⟨hτ, hsec1⟩ <;>
      rcases hcase2 with ⟨hτ', hrem2, _⟩ | ⟨hτ', heq2⟩ | ⟨hτ', hsec2⟩
    · exact nat_eq_of_topBit1_topRem htb1 (hrem1.trans hrem2.symm)
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · exact heq1.trans heq2.symm
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · rw [hτ] at hτ'; exact absurd hτ' (by decide)
    · have htr : topRem (l₁ j) = topRem (l₂ j) :=
        nat_eq_of_topBit1_topRem htb2 (hsec1.trans hsec2.symm)
      exact nat_eq_of_topBit1_topRem htb1 htr
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    rw [show dualPartnerLevel C α m₂ k z₂ = ∅ from hR]
    simp

end Papers.arxiv_2212_05747
