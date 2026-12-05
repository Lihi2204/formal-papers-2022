module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_07580.Defs
public import Papers.arxiv_2212_07580.PartiteFixedTLowerCount
public import Papers.arxiv_2212_07580.PartiteFixedTLowerSetup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2212_07580.BehrendLemma

/-!
# Lower Bound for Fixed Matching Size in `r`-Partite Hypergraphs

Formalization of the fixed-matching-size lower bound (`2 ≤ t`, `2 ≤ r`) for rainbow matchings in
`r`-partite `r`-uniform hypergraphs from Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov,
*Sharp bounds for rainbow matchings in hypergraphs* (`main.tex`).

## Main declarations

- `Papers.arxiv_2212_07580.eq_of_pairwise_disjoint_isolated`: rainbow-avoidance rigidity for
  matchings indexed by isolated candidate `t`-tuples.
- `Papers.arxiv_2212_07580.exists_partite_matchings_fixed_t_stronger`: stronger lower bound
  constructing `N ≥ t ^ (r - D * √r)` matchings of size `t` in an `r`-partite `r`-uniform
  hypergraph on `t * r` vertices with no rainbow matching of size `t`.
- `Papers.arxiv_2212_07580.exists_partiteAvoidsRainbowMatching_fixed_t`: lower bound
  `PartiteAvoidsRainbowMatching r t N` for `N ≥ t ^ (r - D * √r)`.

## Source correspondence (`main.tex`)

- `\label{claim-isolated-candidate-matchings}`:
  `Papers.arxiv_2212_07580.eq_of_pairwise_disjoint_isolated`.
- `\label{thm-fixed-t-f-stronger}`:
  `Papers.arxiv_2212_07580.exists_partite_matchings_fixed_t_stronger`.
- `\label{thm-fixed-t-f}` (lower bound):
  `Papers.arxiv_2212_07580.exists_partiteAvoidsRainbowMatching_fixed_t`.
-/

public section

namespace Papers.arxiv_2212_07580

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph Finset
open scoped BigOperators Nat Papers.arxiv_2212_07580

/-! ### Disjointness rigidity and main lower bound `thm-fixed-t-f-stronger` -/

section MainTheorem

/-- **Isolated candidate matchings rigidity**:
if `M_0, ..., M_{N-1}` are the matchings corresponding to distinct isolated candidate `t`-tuples,
then any `t` pairwise disjoint edges `e_i ∈ M_{j_i}` must satisfy `j_a = j_b` for all `a, b`. -/
theorem eq_of_pairwise_disjoint_isolated {r t P R : ℕ} (hr : 1 ≤ r)
    (y : Fin t → Fin R → ZMod P)
    (f : zeroOnOnesSubspace (ZMod P) (t * r))
    {N : ℕ} (iso : Fin N ↪
      { π : Fin (r - 1) → Equiv.Perm (Fin t) // IsIsolatedCandidate y f π })
    (j : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r)))
    (he : ∀ a, e a ∈ permTupleMatching r t (iso (j a)).1)
    (hdisj : Pairwise (fun a b ↦ Disjoint (e a) (e b))) :
    ∀ a b : Fin t, j a = j b := by
  have hv_ex : ∀ a : Fin t, ∃ v : Fin t, e a = partiteEdge r t (iso (j a)).1 v := fun a ↦ by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (permTupleMatching_def r t (iso (j a)).1 ▸ he a)
    exact ⟨v, hv.symm⟩
  choose v hv_eq using hv_ex
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    by_contra hne
    have ha_mem : partVertexEquiv r t (⟨0, hr⟩, v a) ∈ e a := by
      rw [hv_eq a, mem_partiteEdge_iff, permAt_zero]; rfl
    have hb_mem : partVertexEquiv r t (⟨0, hr⟩, v a) ∈ e b := by
      rw [hv_eq b, hab, mem_partiteEdge_iff, permAt_zero]; rfl
    exact Finset.disjoint_left.mp (hdisj hne) ha_mem hb_mem
  let σ : Equiv.Perm (Fin t) :=
    Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv_inj, rfl⟩)
  let σ' : Equiv.Perm (Fin t) := σ.symm
  have he_relabel : ∀ i : Fin t, e (σ' i) = partiteEdge r t (iso (j (σ' i))).1 i := fun i ↦ by
    rw [hv_eq (σ' i)]; congr 1; exact σ.apply_symm_apply i
  let π' : Fin (r - 1) → Equiv.Perm (Fin t) := fun k ↦ by
    let g : Fin t → Fin t := fun i ↦ (iso (j (σ' i))).1 k i
    have hg_inj : Function.Injective g := fun i₁ i₂ hgi ↦ by
      by_contra hne
      have h1 : partVertexEquiv r t (⟨k.val + 1, by omega⟩, g i₁) ∈ e (σ' i₁) := by
        rw [he_relabel i₁, mem_partiteEdge_iff, permAt_succ_val]
      have h2 : partVertexEquiv r t (⟨k.val + 1, by omega⟩, g i₁) ∈ e (σ' i₂) := by
        rw [he_relabel i₂, mem_partiteEdge_iff, permAt_succ_val]; exact hgi
      exact Finset.disjoint_left.mp (hdisj fun h ↦ hne (σ'.injective h)) h1 h2
    exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hvec_eq : ∀ i : Fin t, permTupleVec P π' i = permTupleVec P (iso (j (σ' i))).1 i := by
    intro i; ext s; obtain ⟨⟨k, w⟩, rfl⟩ := (partVertexEquiv r t).surjective s
    simp only [permTupleVec_apply_partVertexEquiv]
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hk' : k = ⟨0, hr⟩ := Fin.ext hk0; subst hk'; simp
    · let k' : Fin (r - 1) := ⟨k.val - 1, by omega⟩
      have hk' : k = ⟨k'.val + 1, by omega⟩ := Fin.ext (by dsimp [k']; omega)
      rw [hk', permAt_succ_val, permAt_succ_val]; rfl
  have hcand' : IsCandidate y f π' := isCandidate_iff.mpr fun i ↦ by
    rw [hvec_eq i]
    exact isCandidate_iff.mp (isIsolatedCandidate_iff.mp (iso (j (σ' i))).2).1 i
  have hπ_eq : ∀ i : Fin t, π' = (iso (j (σ' i))).1 := fun i ↦
    (isIsolatedCandidate_iff.mp (iso (j (σ' i))).2).2 π' hcand' ⟨i, hvec_eq i⟩
  have hj_relabel : ∀ a b : Fin t, j (σ' a) = j (σ' b) := fun a b ↦
    iso.injective (Subtype.ext ((hπ_eq a).symm.trans (hπ_eq b)))
  intro a b; simpa [σ'] using hj_relabel (σ a) (σ b)

private lemma fixed_t_two_case {r : ℕ} (hr : 2 ≤ r) :
    ∃ N : ℕ, (2 : ℝ) ^ ((r : ℝ) - 1 * Real.sqrt (r : ℝ)) ≤ (N : ℝ) ∧
      ∃ (H : UniformHypergraph r (Fin (2 * r))) (M : Fin N → Finset (Finset (Fin (2 * r)))),
        IsPartiteUniform H ∧ (∀ i, IsSizedMatching H 2 (M i)) ∧
        ∀ (j : Fin 2 → Fin N) (e : Fin 2 → Finset (Fin (2 * r))),
          (∀ i, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
            ∀ a b, j a = j b := by
  let N := Fintype.card (Fin (r - 1) → Equiv.Perm (Fin 2))
  have hN_eq : N = 2 ^ (r - 1) := by simp [N, Fintype.card_perm]
  let eN : Fin N ≃ (Fin (r - 1) → Equiv.Perm (Fin 2)) := (Fintype.equivFin _).symm
  refine ⟨N, ?_, completePartiteHypergraph r 2, fun i ↦ permTupleMatching r 2 (eN i),
    completePartiteHypergraph_isPartiteUniform (by omega),
    fun i ↦ isSizedMatching_permTupleMatching (by omega) (eN i), ?_⟩
  · have hsqrt_ge : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ r))
    have hexp : (r : ℝ) - 1 * Real.sqrt (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    calc (2 : ℝ) ^ ((r : ℝ) - 1 * Real.sqrt (r : ℝ))
        ≤ (2 : ℝ) ^ ((r - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (N : ℝ) := by rw [Real.rpow_natCast, hN_eq]; norm_cast
  · intro j e he hdisj a b
    have h01 : Disjoint (e 0) (e 1) := hdisj (by decide)
    have hmem0 : ∀ p, ∃ v : Fin 2, e p = partiteEdge r 2 (eN (j p)) v := fun p ↦ by
      have hep : e p ∈ permTupleMatching r 2 (eN (j p)) := he p
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (permTupleMatching_def r 2 (eN (j p)) ▸ hep)
      exact ⟨v, hv.symm⟩
    obtain ⟨v₀, hv₀⟩ := hmem0 0
    obtain ⟨v₁, hv₁⟩ := hmem0 1
    have hv_ne : v₀ ≠ v₁ := fun hveq ↦ by
      have hm0 : partVertexEquiv r 2 (⟨0, by omega⟩, v₀) ∈ e 0 := by
        rw [hv₀, mem_partiteEdge_iff, permAt_zero]; rfl
      have hm1 : partVertexEquiv r 2 (⟨0, by omega⟩, v₀) ∈ e 1 := by
        rw [hv₁, ← hveq, mem_partiteEdge_iff, permAt_zero]; rfl
      exact Finset.disjoint_left.mp h01 hm0 hm1
    have hperm_eq : eN (j 0) = eN (j 1) := by
      ext k : 1; apply Equiv.Perm.ext; intro i
      have hdiff_k : permAt (eN (j 0)) ⟨k.val + 1, by omega⟩ v₀ ≠
          permAt (eN (j 1)) ⟨k.val + 1, by omega⟩ v₁ := fun hceq ↦ by
        have hm0 : partVertexEquiv r 2 (⟨k.val + 1, by omega⟩,
            permAt (eN (j 0)) ⟨k.val + 1, by omega⟩ v₀) ∈ e 0 := by
          rw [hv₀, mem_partiteEdge_iff]
        have hm1 : partVertexEquiv r 2 (⟨k.val + 1, by omega⟩,
            permAt (eN (j 0)) ⟨k.val + 1, by omega⟩ v₀) ∈ e 1 := by
          rw [hv₁, hceq, mem_partiteEdge_iff]
        exact Finset.disjoint_left.mp h01 hm0 hm1
      rw [permAt_succ_val, permAt_succ_val] at hdiff_k
      have hfin2 : ∀ x y z : Fin 2, x ≠ y → x ≠ z → y = z := by decide
      have h0eq := hfin2 (eN (j 1) k v₁) (eN (j 0) k v₀) (eN (j 1) k v₀) hdiff_k.symm
        ((eN (j 1) k).injective.ne hv_ne.symm)
      by_cases hi : i = v₀
      · subst hi; exact h0eq
      · have hne2 : eN (j 0) k v₀ ≠ eN (j 1) k i := by
          rw [h0eq]; exact ((eN (j 1) k).injective.ne hi).symm
        exact hfin2 (eN (j 0) k v₀) (eN (j 0) k i) (eN (j 1) k i)
          ((eN (j 0) k).injective.ne hi).symm hne2
    have hj01 := eN.injective hperm_eq
    fin_cases a <;> fin_cases b <;> first | rfl | exact hj01 | exact hj01.symm

private lemma fixed_t_ge_three_case {t r : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ r) :
    ∃ N : ℕ, (t : ℝ) ^ ((r : ℝ) -
        ((t : ℝ) ^ 2 + 25 * (t : ℝ) + 14) * Real.sqrt (r : ℝ)) ≤ (N : ℝ) ∧
      ∃ (H : UniformHypergraph r (Fin (t * r))) (M : Fin N → Finset (Finset (Fin (t * r)))),
        IsPartiteUniform H ∧ (∀ i, IsSizedMatching H t (M i)) ∧
        ∀ (j : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r))),
          (∀ i, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
            ∀ a b, j a = j b := by
  classical
  let D : ℝ := (t : ℝ) ^ 2 + 25 * (t : ℝ) + 14
  let A : ℕ := ((t - 1)!) ^ (r - 1)
  have hA_pos : 1 ≤ A := Nat.pow_pos (Nat.factorial_pos _)
  have hK_ub : A ≤ (t ^ (r - 1)) ^ (t - 2) := by
    have hfac : (t - 1)! ≤ t ^ (t - 2) :=
      (factorial_le_pow_pred (by omega)).trans (Nat.pow_le_pow_left (Nat.sub_le t 1) _)
    calc A ≤ (t ^ (t - 2)) ^ (r - 1) := Nat.pow_le_pow_left hfac _
      _ = (t ^ (r - 1)) ^ (t - 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hex_K : ∃ k : ℕ, A ≤ k ^ (t - 2) := ⟨t ^ (r - 1), hK_ub⟩
  let K : ℕ := Nat.find hex_K
  have hA_le_K : A ≤ K ^ (t - 2) := Nat.find_spec hex_K
  have hK_le : K ≤ t ^ (r - 1) := Nat.find_min' hex_K hK_ub
  have hK_pos : 1 ≤ K := by
    by_contra hK0; have : K ^ (t - 2) = 0 := by rw [show K = 0 by omega, zero_pow (by omega)]
    omega
  have hK_pow_le : K ^ (t - 2) ≤ 2 ^ (t - 2) * A := by
    rcases eq_or_lt_of_le hK_pos with hK1 | hK2
    · rw [← hK1, one_pow]; exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hA_pos
    · have hmin : (K - 1) ^ (t - 2) < A :=
        Nat.not_le.mp (Nat.find_min hex_K (Nat.sub_lt hK_pos zero_lt_one))
      exact (Nat.pow_le_pow_left (by omega : K ≤ 2 * (K - 1)) (t - 2)).trans
        (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hmin.le)
  let M₀ : ℕ := 2 * t ^ (t + 1) * K
  have hM₀_ne : M₀ ≠ 0 := by
    have : 1 ≤ t ^ (t + 1) := Nat.one_le_pow _ _ (by omega); positivity
  obtain ⟨P, hp, hM₀_lt_P, hP_le_2M₀⟩ := Nat.exists_prime_lt_and_le_two_mul M₀ hM₀_ne
  have htP : t ≤ P := by
    have ht1 : t ≤ t ^ (t + 1) := le_self_pow₀ (by omega) (by omega)
    have h2 : 2 * t ^ (t + 1) ≤ M₀ := Nat.le_mul_of_pos_right _ hK_pos
    omega
  have hP_lo : (2 * t ^ (t + 1)) ^ (t - 2) * A ≤ P ^ (t - 2) :=
    (Nat.mul_le_mul_left _ hA_le_K).trans
      ((mul_pow (2 * t ^ (t + 1)) K (t - 2)).symm ▸ Nat.pow_le_pow_left hM₀_lt_P.le _)
  have hP_ub_pow : P ≤ t ^ (2 * t + r) := by
    have h4_le : 4 ≤ t ^ 2 := by nlinarith
    calc P ≤ 2 * M₀ := hP_le_2M₀
      _ = 4 * t ^ (t + 1) * K := by dsimp only [M₀]; ring
      _ ≤ t ^ 2 * t ^ (t + 1) * t ^ (r - 1) := by gcongr
      _ = t ^ (t + r + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ t ^ (2 * t + r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hP_pow_ub : P ^ (t - 2) ≤ t ^ (t ^ 2 + t) * A := by
    have h8_le : 8 ≤ t ^ 2 := by nlinarith
    have h8t : 8 * t ^ (t + 1) ≤ t ^ (t + 3) := (Nat.mul_le_mul_right _ h8_le).trans
      (by rw [← pow_add, show 2 + (t + 1) = t + 3 by omega])
    have hmul_le : (t + 3) * (t - 2) ≤ t ^ 2 + t := by
      have hsub : t - 2 + 2 = t := Nat.sub_add_cancel (by omega); nlinarith
    calc P ^ (t - 2) ≤ (2 * M₀) ^ (t - 2) := Nat.pow_le_pow_left hP_le_2M₀ _
      _ = (4 * t ^ (t + 1)) ^ (t - 2) * K ^ (t - 2) := by
          dsimp only [M₀]
          rw [show 2 * (2 * t ^ (t + 1) * K) = 4 * t ^ (t + 1) * K by ring, mul_pow]
      _ ≤ (4 * t ^ (t + 1)) ^ (t - 2) * (2 ^ (t - 2) * A) := Nat.mul_le_mul_left _ hK_pow_le
      _ = (8 * t ^ (t + 1)) ^ (t - 2) * A := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ (t ^ (t + 3)) ^ (t - 2) * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8t _)
      _ ≤ t ^ (t ^ 2 + t) * A := by rw [← pow_mul]; gcongr
  obtain ⟨R, y, _, hR_bound, hy, _⟩ :=
    exists_behrend_sumFree_tuples_injective t P ht hp htP
  have : Fact (Nat.Prime P) := ⟨hp⟩
  let isoCount : zeroOnOnesSubspace (ZMod P) (t * r) → ℕ := fun f ↦
    (Finset.univ.filter fun π : Fin (r - 1) → Equiv.Perm (Fin t) ↦
      IsIsolatedCandidate y f π).card
  have hsum_ge : (t)! ^ (r - 1) * R * P ^ (t * r - t) ≤
      ∑ f : zeroOnOnesSubspace (ZMod P) (t * r), 2 * isoCount f := by
    have hcard_perm : Fintype.card (Fin (r - 1) → Equiv.Perm (Fin t)) = (t)! ^ (r - 1) := by
      simp [Fintype.card_perm]
    have hswap : ∑ f : zeroOnOnesSubspace (ZMod P) (t * r), isoCount f =
        ∑ π : Fin (r - 1) → Equiv.Perm (Fin t),
          (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
            IsIsolatedCandidate y f π).card := by
      simp only [isoCount, Finset.card_filter]; exact Finset.sum_comm
    rw [← Finset.mul_sum, hswap]
    calc (t)! ^ (r - 1) * R * P ^ (t * r - t)
        = ∑ _π : Fin (r - 1) → Equiv.Perm (Fin t), (R * P ^ (t * r - t)) := by
            simp [hcard_perm, mul_assoc]
      _ ≤ ∑ π : Fin (r - 1) → Equiv.Perm (Fin t),
            2 * (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
              IsIsolatedCandidate y f π).card := Finset.sum_le_sum fun π _ ↦ by
            have hiso := card_filter_isolated_ge ht hr hp hP_lo y hy π
            rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hiso
      _ = 2 * ∑ π : Fin (r - 1) → Equiv.Perm (Fin t), (Finset.univ.filter fun
            f : zeroOnOnesSubspace (ZMod P) (t * r) ↦
            IsIsolatedCandidate y f π).card := (Finset.mul_sum _ _ _).symm
  have htot_card : Fintype.card (zeroOnOnesSubspace (ZMod P) (t * r)) =
      P ^ (t * r - 1) := by
    rw [card_zeroOnOnesSubspace (Nat.mul_pos (by omega) (by omega)), ZMod.card]
  have hex_f : ∃ f : zeroOnOnesSubspace (ZMod P) (t * r),
      (t)! ^ (r - 1) * R * P ^ (t * r - t) ≤ P ^ (t * r - 1) * (2 * isoCount f) := by
    by_contra hno; push Not at hno
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (⟨0, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (zeroOnOnesSubspace (ZMod P) (t * r))).Nonempty)
      (fun f _ ↦ hno f)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, htot_card, smul_eq_mul] at hsum_lt
    have := Nat.mul_le_mul_left (P ^ (t * r - 1)) hsum_ge; omega
  obtain ⟨f, hf⟩ := hex_f
  let N := isoCount f
  let S_iso := Finset.univ.filter fun π : Fin (r - 1) → Equiv.Perm (Fin t) ↦
    IsIsolatedCandidate y f π
  have hN_nat : (t)! ^ (r - 1) * R ≤ 2 * P ^ (t - 1) * N := by
    have hP_split : P ^ (t * r - 1) = P ^ (t - 1) * P ^ (t * r - t) := by
      rw [← pow_add]; congr 1; have : t ≤ t * r := Nat.le_mul_of_pos_right t (by omega); omega
    exact Nat.le_of_mul_le_mul_right
      (hf.trans (by rw [hP_split]; ring_nf; rfl)) (Nat.pow_pos hp.pos)
  have hP_posR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hp.pos
  have ht_gt1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have ht_posR : (0 : ℝ) < (t : ℝ) := by positivity
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht_gt1
  have hlogP_le : Real.log (P : ℝ) ≤ ((2 * t + r : ℕ) : ℝ) * Real.log (t : ℝ) :=
    (Real.log_le_log hP_posR (by exact_mod_cast hP_ub_pow)).trans
      (Real.log_pow (t : ℝ) (2 * t + r)).le
  have hsqrt_prod_le : Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ)) ≤
      Real.sqrt ((2 * t + r : ℕ) : ℝ) * Real.log (t : ℝ) := by
    calc Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))
        ≤ Real.sqrt (((2 * t + r : ℕ) : ℝ) * (Real.log (t : ℝ)) ^ 2) := Real.sqrt_le_sqrt
            (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hlogP_le hlogt_pos.le)
      _ = Real.sqrt ((2 * t + r : ℕ) : ℝ) * Real.log (t : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hlogt_pos.le]
  have hsqrt_sum_le :
      Real.sqrt ((2 * t + r : ℕ) : ℝ) ≤ 2 * (t : ℝ) + Real.sqrt (r : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq_r : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
    have ht_ge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    push_cast; nlinarith [Real.sqrt_nonneg (r : ℝ)]
  have hR_t_bound :
      (P : ℝ) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ))) ≤ (R : ℝ) := by
    have hexp_le : -12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ)) * Real.log (t : ℝ) ≤
        -12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ)) := by
      have := hsqrt_prod_le.trans (mul_le_mul_of_nonneg_right hsqrt_sum_le hlogt_pos.le); linarith
    calc (P : ℝ) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ)))
        = (P : ℝ) * Real.exp
            ((-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ))) * Real.log (t : ℝ)) := by
            rw [Real.rpow_def_of_pos ht_posR, mul_comm (Real.log (t : ℝ)) _]
      _ ≤ (P : ℝ) * Real.exp (-12 * Real.sqrt (Real.log (P : ℝ) * Real.log (t : ℝ))) := by
            gcongr
      _ ≤ (R : ℝ) := hR_bound
  have hfac_eq : (t)! ^ (r - 1) = t ^ (r - 1) * A := by
    rw [← mul_pow, Nat.mul_factorial_pred (by omega)]
  have hden_le :
      (2 * P ^ (t - 1) : ℝ) ≤ (t : ℝ) ^ (t ^ 2 + t + 1) * (A : ℝ) * (P : ℝ) := by
    have hnat : 2 * P ^ (t - 1) ≤ t ^ (t ^ 2 + t + 1) * A * P := by
      calc 2 * P ^ (t - 1) = 2 * P ^ (t - 2) * P := by
            rw [show t - 1 = (t - 2) + 1 by omega, pow_succ]; ring
        _ ≤ t * (t ^ (t ^ 2 + t) * A) * P := by gcongr; omega
        _ = t ^ (t ^ 2 + t + 1) * A * P := by rw [pow_succ']; ring
    exact_mod_cast hnat
  have hN_lower : (t : ℝ) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ)) ≤ (N : ℝ) := by
    have hAP_pos : 0 < (A : ℝ) * (P : ℝ) := mul_pos (by exact_mod_cast hA_pos) hP_posR
    have hN_chain :
        ((t : ℝ) ^ (r - 1) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ)))) *
            ((A : ℝ) * (P : ℝ)) ≤
          ((t : ℝ) ^ (t ^ 2 + t + 1) * (N : ℝ)) * ((A : ℝ) * (P : ℝ)) := by
      calc ((t : ℝ) ^ (r - 1) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ)))) *
              ((A : ℝ) * (P : ℝ))
          = ((t : ℝ) ^ (r - 1) * (A : ℝ)) *
              ((P : ℝ) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ)))) := by ring
        _ ≤ (((t)! : ℝ) ^ (r - 1)) * (R : ℝ) := by
            have hfacR : ((t : ℝ) ^ (r - 1) * (A : ℝ)) = (((t)! : ℝ) ^ (r - 1)) := by
              exact_mod_cast hfac_eq.symm
            rw [hfacR]
            exact mul_le_mul_of_nonneg_left hR_t_bound (pow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (2 * (P : ℝ) ^ (t - 1)) * (N : ℝ) := by exact_mod_cast hN_nat
        _ ≤ ((t : ℝ) ^ (t ^ 2 + t + 1) * (A : ℝ) * (P : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hden_le (Nat.cast_nonneg _)
        _ = ((t : ℝ) ^ (t ^ 2 + t + 1) * (N : ℝ)) * ((A : ℝ) * (P : ℝ)) := by ring
    have hN_step := le_of_mul_le_mul_right hN_chain hAP_pos
    have hsqrt_ge : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ r))
    have hmul_le : ((t : ℝ) ^ 2 + 25 * (t : ℝ) + 2) * 1 ≤
        ((t : ℝ) ^ 2 + 25 * (t : ℝ) + 2) * Real.sqrt (r : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    have hexp_le : (r : ℝ) - D * Real.sqrt (r : ℝ) ≤ ((r - 1 : ℕ) : ℝ) +
        (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ))) - ((t ^ 2 + t + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; dsimp only [D]; linarith
    calc (t : ℝ) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ))
        ≤ (t : ℝ) ^ (((r - 1 : ℕ) : ℝ) + (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ))) -
            ((t ^ 2 + t + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le ht_gt1.le hexp_le
      _ = (t : ℝ) ^ (r - 1) * (t : ℝ) ^ (-12 * (2 * (t : ℝ) + Real.sqrt (r : ℝ))) /
            (t : ℝ) ^ (t ^ 2 + t + 1) := by
          rw [Real.rpow_sub ht_posR, Real.rpow_add ht_posR, Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ (N : ℝ) := by
          rw [div_le_iff₀ (pow_pos ht_posR _), mul_comm (N : ℝ) _]; exact hN_step
  let eIso : Fin N ↪
      { π : Fin (r - 1) → Equiv.Perm (Fin t) // IsIsolatedCandidate y f π } :=
    ⟨fun i ↦
        ⟨(S_iso.equivFin.symm i).1, (Finset.mem_filter.mp (S_iso.equivFin.symm i).2).2⟩,
      fun _ _ h ↦ S_iso.equivFin.symm.injective (Subtype.ext (congrArg
        (Subtype.val : { π : Fin (r - 1) → Equiv.Perm (Fin t) //
          IsIsolatedCandidate y f π } → _) h))⟩
  refine ⟨N, hN_lower, completePartiteHypergraph r t,
    fun i ↦ permTupleMatching r t (eIso i).1,
    completePartiteHypergraph_isPartiteUniform (by omega),
    fun i ↦ isSizedMatching_permTupleMatching (by omega) (eIso i).1, ?_⟩
  exact fun j e he hdisj a b ↦
    eq_of_pairwise_disjoint_isolated (by omega) y f eIso j e he hdisj a b

/-- **Main fixed-`t` lower bound**: for every `t ≥ 2`, there
exists a constant `D ≥ 0` such that for every `r ≥ 2`, there exist `N ≥ t ^ (r - D * √r)`
matchings of size `t` in an `r`-partite `r`-uniform hypergraph on `t * r` vertices such that
any `t` pairwise disjoint edges `e_i ∈ M (j i)` satisfy `j a = j b` for all `a, b`. -/
theorem exists_partite_matchings_fixed_t_stronger {t : ℕ} (ht : 2 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ N : ℕ, (t : ℝ) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ)) ≤ (N : ℝ) ∧
        ∃ (H : UniformHypergraph r (Fin (t * r))) (M : Fin N → Finset (Finset (Fin (t * r)))),
          IsPartiteUniform H ∧ (∀ i, IsSizedMatching H t (M i)) ∧
          ∀ (j : Fin t → Fin N) (e : Fin t → Finset (Fin (t * r))),
            (∀ i, e i ∈ M (j i)) → Pairwise (fun a b ↦ Disjoint (e a) (e b)) →
              ∀ a b, j a = j b := by
  rcases eq_or_lt_of_le ht with rfl | ht3
  · exact ⟨1, zero_le_one, fun r hr ↦ fixed_t_two_case hr⟩
  · exact ⟨(t : ℝ) ^ 2 + 25 * (t : ℝ) + 14, by positivity,
      fun r hr ↦ fixed_t_ge_three_case ht3 hr⟩

/-- Corollary for the extremal avoidance predicate `PartiteAvoidsRainbowMatching`
(`\label{thm-fixed-t-f}` lower bound): for every `t ≥ 2`, there exists `D ≥ 0` such that for all
`r ≥ 2`, there exists `N ≥ t ^ (r - D * √r)` with `PartiteAvoidsRainbowMatching r t N`. -/
theorem exists_partiteAvoidsRainbowMatching_fixed_t {t : ℕ} (ht : 2 ≤ t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ N : ℕ, (t : ℝ) ^ ((r : ℝ) - D * Real.sqrt (r : ℝ)) ≤ (N : ℝ) ∧
        PartiteAvoidsRainbowMatching r t N := by
  obtain ⟨D, hD, hmain⟩ := exists_partite_matchings_fixed_t_stronger ht
  refine ⟨D, hD, fun r hr ↦ ?_⟩
  obtain ⟨N, hN, H, M, hpart, hmatch, hstrong⟩ := hmain r hr
  refine ⟨N, hN, partiteAvoidsRainbowMatching_of_exists hpart hmatch ?_⟩
  intro hrb
  obtain ⟨idx, e, hidx, he, hdisj⟩ := hasRainbowMatching_iff.mp hrb
  have h01 := congrArg Fin.val (hidx (hstrong idx e he hdisj ⟨0, by omega⟩ ⟨1, by omega⟩))
  dsimp only at h01
  omega

end MainTheorem

end Papers.arxiv_2212_07580

end
