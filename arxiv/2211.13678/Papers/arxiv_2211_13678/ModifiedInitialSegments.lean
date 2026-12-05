module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13678.InitialSegments
import Mathlib.Algebra.BigOperators.Fin

/-!
# Modified Initial Segments $\mathcal{I}^*(G, m)$ and Proposition 2.3

This module establishes the $h$-fold sumset identity
$$h \mathcal{I}^*(G, m) = \mathcal{I}(G, h m - 1) \cup \{(h q_1, \dots, h q_r)\}$$
and proves Proposition 2.3 from Section 2 of Béla Bajnok and
Péter Pál Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`).

## Main declarations

- `Papers.arxiv_2211_13678.nsmul_piModifiedInitialSegment`: $h$-fold sumset identity for
  $\mathcal{I}^*(P, m)$.
- `Papers.arxiv_2211_13678.prop_initial_segments`: Proposition 2.3.

## Source correspondence

- Section 2 (`arXiv:2211.13678`, lines 242–256): $\mathcal{I}^*(G, m)$ sumset identity and
  Proposition 2.3.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

section ModifiedInitialSegmentSumsets

private lemma exists_nat_sum_le_mul {k q v : ℕ} (hv : v ≤ k * q) :
    ∃ f : Fin k → ℕ, (∀ i, f i ≤ q) ∧ ∑ i, f i = v := by
  induction k generalizing v with
  | zero =>
    simp only [zero_mul, Nat.le_zero] at hv
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [hv]⟩
  | succ k ih =>
    set step := min v q
    have hstep_le : step ≤ q := Nat.min_le_right v q
    have hrem : v - step ≤ k * q := by
      have : (k + 1) * q = k * q + q := by ring
      omega
    obtain ⟨f, hf, hsum⟩ := ih hrem
    refine ⟨Fin.cons step f, Fin.cases hstep_le hf, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hsum]
    omega

/-- `h`-fold sumset formula for `piModifiedInitialSegment hn m`. -/
theorem nsmul_piModifiedInitialSegment {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    [DecidableEq (∀ k : Fin (r + 1), ZMod (n k))]
    {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k) {h : ℕ} (hh : 1 ≤ h)
    (hq3 : 3 ≤ mixedRadixDigits n m (Fin.last r))
    (hq : ∀ k : Fin (r + 1), h * mixedRadixDigits n m k < n k) :
    h • piModifiedInitialSegment hn m =
      piInitialSegment hn (h * m - 1) ∪
        {fun k ↦ ((h * mixedRadixDigits n m k : ℕ) : ZMod (n k))} := by
  classical
  induction r generalizing m with
  | zero =>
    have hm_lt : m < n 0 := by simpa using hm
    have hne0 : ∀ j : Fin 1, NeZero (n j) := fun j ↦ by fin_cases j; exact ⟨(hn 0).ne'⟩
    have hlast_eq : (Fin.last 0 : Fin 1) = 0 := rfl
    have hq0 : mixedRadixDigits n m 0 = m := mixedRadixDigits_fin_one_of_lt hm_lt
    rw [hlast_eq, hq0] at hq3
    have hhm_lt : h * m < n 0 := by have := hq 0; rwa [hq0] at this
    let mk1 : ZMod (n 0) → (∀ k : Fin 1, ZMod (n k)) :=
      fun a j ↦ Fin.cases a (fun i ↦ Fin.elim0 i) j
    have hmk1_apply0 : ∀ a : ZMod (n 0), mk1 a 0 = a := fun _ ↦ rfl
    have hmk1_add : ∀ a b : ZMod (n 0), mk1 (a + b) = mk1 a + mk1 b := by
      intro a b; ext j; fin_cases j; rfl
    have hmod_eq : piModifiedInitialSegment hn m =
        Finset.univ.filter (fun z : ∀ k : Fin 1, ZMod (n k) ↦ (z 0).val < m - 1) ∪
          {mk1 (m : ZMod (n 0))} := by
      ext z
      simp only [mem_piModifiedInitialSegment_iff hn, mixedRadixValue_fin_one, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine or_congr_right ?_
      constructor <;> (intro h; subst h; ext i; fin_cases i; simp [mk1, hq0])
    have hinit_eq : piInitialSegment hn (h * m - 1) =
        Finset.univ.filter (fun z : ∀ k : Fin 1, ZMod (n k) ↦ (z 0).val < h * m - 1) := by
      ext z; simp
    have htop_eq : (fun k : Fin 1 ↦ ((h * mixedRadixDigits n m k : ℕ) : ZMod (n k))) =
        mk1 ((h * m : ℕ) : ZMod (n 0)) := by
      ext i; fin_cases i; simp [mk1, hq0]
    rw [hmod_eq, hinit_eq, htop_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hx
      have h_cases : ∀ k : ℕ, 1 ≤ k → k ≤ h →
          ∀ y ∈ k • (Finset.univ.filter (fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < m - 1) ∪
            {mk1 (m : ZMod (n 0))}),
          (y 0).val ≤ k * m - 2 ∨ y = mk1 ((k * m : ℕ) : ZMod (n 0)) := by
        intro k
        induction k with
        | zero => intro hk0; omega
        | succ k ihk =>
          intro _ hkh y hy
          rcases k with _ | k
          · rw [one_nsmul] at hy
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton] at hy
            rcases hy with hlt | rfl
            · exact Or.inl (by omega)
            · exact Or.inr (by simp)
          · rw [succ_nsmul] at hy
            obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
            have hu' := ihk (by omega) (by omega) u hu
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton] at hv
            have hkm_lt : (k + 1) * m < n 0 :=
              lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega : k + 1 ≤ h)) hhm_lt
            have hkm_ge3 : 3 ≤ (k + 1) * m := by
              simpa using Nat.mul_le_mul (by omega : 1 ≤ k + 1) hq3
            rcases hu' with hu_le | rfl
            · rcases hv with hv_lt | rfl
              · left; simp only [Pi.add_apply]
                have hval := ZMod.val_add_le (u 0) (v 0)
                have : (k + 1 + 1) * m = (k + 1) * m + m := by ring
                omega
              · left; simp only [Pi.add_apply, hmk1_apply0]
                have hval := ZMod.val_add_le (u 0) (m : ZMod (n 0))
                rw [ZMod.val_cast_of_lt hm_lt] at hval
                have : (k + 1 + 1) * m = (k + 1) * m + m := by ring
                omega
            · rcases hv with hv_lt | rfl
              · left; simp only [Pi.add_apply, hmk1_apply0]
                have hval := ZMod.val_add_le (((k + 1) * m : ℕ) : ZMod (n 0)) (v 0)
                rw [ZMod.val_cast_of_lt hkm_lt] at hval
                have : (k + 1 + 1) * m = (k + 1) * m + m := by ring
                omega
              · right; ext i; fin_cases i; simp [mk1, add_mul, one_mul, Nat.cast_add]
      have hhm_ge3 : 3 ≤ h * m := by simpa using Nat.mul_le_mul hh hq3
      rcases h_cases h hh (le_refl h) x hx with hle | rfl
      · exact Or.inl (by omega)
      · exact Or.inr rfl
    · rintro (hlt | rfl)
      · rcases eq_or_lt_of_le hh with rfl | hh2
        · simp only [one_mul] at hlt; rw [one_nsmul]
          refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · let v := (x 0).val
          have hv_le : v ≤ h * m - 2 := by omega
          let j := min (v / m) (h - 1)
          have hj_le : j ≤ h - 1 := Nat.min_le_right _ _
          have hj_mul : j * m ≤ v :=
            (Nat.mul_le_mul_right m (Nat.min_le_left _ _)).trans (Nat.div_mul_le_self v m)
          let rem := v - j * m
          have hrem_le : rem ≤ (h - j) * (m - 2) := by
            by_cases hcase : v / m ≤ h - 2
            · have hj_eq : j = v / m := Nat.min_eq_left (by omega)
              have hm_pos : 0 < m := by omega
              have hrem_lt : rem < m := by
                have hdm : (v / m) * m + v % m = v := by
                  rw [mul_comm]; exact Nat.div_add_mod v m
                have hmlt := Nat.mod_lt v hm_pos
                change v - j * m < m
                rw [hj_eq]
                omega
              have hhj : 2 ≤ h - j := by omega
              have h2m : 2 * (m - 2) ≤ (h - j) * (m - 2) :=
                Nat.mul_le_mul_right (m - 2) hhj
              exact le_trans (by omega : rem ≤ 2 * (m - 2)) h2m
            · have hv_lt_mh : v < m * h := by rw [mul_comm]; omega
              have hvm_lt_h : v / m < h := Nat.div_lt_of_lt_mul hv_lt_mh
              have hj_eq : j = h - 1 := Nat.min_eq_right (by omega)
              have hhj : h - j = 1 := by omega
              have hhm_eq : h * m = (h - 1) * m + m := by
                have : h = h - 1 + 1 := (Nat.sub_add_cancel hh).symm
                conv_lhs => rw [this, add_mul, one_mul]
              have hrem_bound : rem ≤ m - 2 := by
                change v - j * m ≤ m - 2
                rw [hj_eq]
                omega
              calc rem ≤ m - 2 := hrem_bound
                _ = 1 * (m - 2) := (one_mul _).symm
                _ = (h - j) * (m - 2) := by rw [hhj]
          obtain ⟨f, hf_le, hf_sum⟩ := exists_nat_sum_le_mul hrem_le
          let S0 : Finset (∀ k : Fin 1, ZMod (n k)) :=
            Finset.univ.filter (fun z : ∀ k : Fin 1, ZMod (n k) ↦ (z 0).val < m - 1) ∪
              {mk1 (m : ZMod (n 0))}
          have hsum_small : ∀ (c : ℕ) (g : Fin c → ℕ), (∀ i, g i ≤ m - 2) → 1 ≤ c →
              mk1 ((∑ i, g i : ℕ) : ZMod (n 0)) ∈ c • S0 := by
            intro c
            induction c with
            | zero => intro _ _ hc0; omega
            | succ c ihc =>
              intro g hg _
              rcases c with _ | c
              · rw [one_nsmul]
                refine Finset.mem_union_left _ ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmk1_apply0]
                have hg0 := hg 0
                rw [Fin.sum_univ_one, ZMod.val_cast_of_lt (by omega : g 0 < n 0)]
                omega
              · rw [succ_nsmul, Fin.sum_univ_succ]
                have htail := ihc (fun i ↦ g i.succ) (fun i ↦ hg i.succ) (by omega)
                have hhead : mk1 (g 0 : ZMod (n 0)) ∈ S0 := by
                  refine Finset.mem_union_left _ ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmk1_apply0]
                  have hg0 := hg 0
                  rw [ZMod.val_cast_of_lt (by omega : g 0 < n 0)]
                  omega
                have hfun : mk1 ((g 0 + ∑ i : Fin (c + 1), g i.succ : ℕ) : ZMod (n 0)) =
                    mk1 ((∑ i : Fin (c + 1), g i.succ : ℕ) : ZMod (n 0)) +
                      mk1 (g 0 : ZMod (n 0)) := by
                  rw [← hmk1_add, Nat.cast_add, add_comm]
                rw [hfun]
                exact Finset.add_mem_add htail hhead
          have hadd_m : ∀ (a b : ℕ) (u : ∀ k : Fin 1, ZMod (n k)),
              u ∈ a • S0 → u + mk1 ((b * m : ℕ) : ZMod (n 0)) ∈ (a + b) • S0 := by
            intro a b u hu
            induction b with
            | zero =>
              have h0 : mk1 (((0 * m : ℕ) : ZMod (n 0))) = 0 := by
                ext i; fin_cases i; simp [mk1]
              rw [h0, add_zero]
              simpa using hu
            | succ b ihb =>
              rw [← add_assoc, succ_nsmul]
              have hfun : u + mk1 (((b + 1) * m : ℕ) : ZMod (n 0)) =
                  (u + mk1 ((b * m : ℕ) : ZMod (n 0))) + mk1 (m : ZMod (n 0)) := by
                rw [add_assoc, ← hmk1_add]; congr 2; simp [add_mul, one_mul]
              rw [hfun]
              exact Finset.add_mem_add ihb (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          have hmem := hadd_m (h - j) j _ (hsum_small (h - j) f hf_le (by omega))
          rw [Nat.sub_add_cancel (by omega : j ≤ h)] at hmem
          have hxeq : mk1 ((∑ i, f i : ℕ) : ZMod (n 0)) +
              mk1 ((j * m : ℕ) : ZMod (n 0)) = x := by
            ext i; fin_cases i
            change mk1 ↑(∑ i, f i) 0 + mk1 ↑(j * m) 0 = x 0
            rw [hmk1_apply0, hmk1_apply0, hf_sum, ← Nat.cast_add]
            change ((v - j * m + j * m : ℕ) : ZMod (n 0)) = x 0
            rw [Nat.sub_add_cancel hj_mul]
            exact ZMod.natCast_zmod_val (x 0)
          rwa [← hxeq]
      · have hpow_m : ∀ k : ℕ, 1 ≤ k →
            mk1 ((k * m : ℕ) : ZMod (n 0)) ∈
              k • (Finset.univ.filter (fun z : ∀ j : Fin 1, ZMod (n j) ↦ (z 0).val < m - 1) ∪
                {mk1 (m : ZMod (n 0))}) := by
          intro k
          induction k with
          | zero => intro hk0; omega
          | succ k ihk =>
            intro _
            rcases k with _ | k
            · rw [one_nsmul]
              exact Finset.mem_union_right _
                (Finset.mem_singleton.mpr (by ext i; fin_cases i; simp [mk1]))
            · rw [succ_nsmul]
              have hfun : mk1 (((k + 1 + 1) * m : ℕ) : ZMod (n 0)) =
                  mk1 (((k + 1) * m : ℕ) : ZMod (n 0)) + mk1 (m : ZMod (n 0)) := by
                rw [← hmk1_add]; congr 1; simp [add_mul, one_mul]
              rw [hfun]
              exact Finset.add_mem_add (ihk (by omega))
                (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        exact hpow_m h hh
  | succ r ih =>
    let n' : Fin (r + 1) → ℕ := fun i ↦ n i.succ
    have hn' : ∀ i, 0 < n' i := fun i ↦ hn i.succ
    set N' := ∏ i : Fin (r + 1), n' i
    have hN'_pos : 0 < N' := Finset.prod_pos fun i _ ↦ hn' i
    have : NeZero (n 0) := ⟨(hn 0).ne'⟩
    have hm_prod : m < n 0 * N' := by simpa [N', n', Fin.prod_univ_succ] using hm
    let q₀ := m / N'
    let m' := m % N'
    have hm_decomp : m = q₀ * N' + m' := (Nat.div_add_mod' m N').symm
    have hm'_lt : m' < N' := Nat.mod_lt m hN'_pos
    have hq₀_lt : q₀ < n 0 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm_prod)
    have hdigit0 : mixedRadixDigits n m 0 = q₀ := mixedRadixDigits_zero_of_lt hm_prod
    have hq₀_bound : h * q₀ < n 0 := by rw [← hdigit0]; exact hq 0
    have hlast_eq : (Fin.last (r + 1) : Fin (r + 2)) = (Fin.last r).succ := rfl
    have hq3' : 3 ≤ mixedRadixDigits n' m' (Fin.last r) := by
      rw [← mixedRadixDigits_succ hn m (Fin.last r), ← hlast_eq]; exact hq3
    have hq' : ∀ i : Fin (r + 1), h * mixedRadixDigits n' m' i < n' i := by
      intro i; rw [← mixedRadixDigits_succ hn m i]; exact hq i.succ
    have hm'_ge3 : 3 ≤ m' :=
      hq3'.trans (mixedRadixDigits_last_le n' m')
    have hm'_upper : h * m' < N' := mul_lt_prod_of_digits_lt hn' hm'_lt hq'
    have hmem_mod : ∀ y : ∀ j : Fin (r + 2), ZMod (n j),
        y ∈ piModifiedInitialSegment hn m ↔
          (y 0).val < q₀ ∨
            ((y 0).val = q₀ ∧
              (fun i : Fin (r + 1) ↦ y i.succ) ∈ piModifiedInitialSegment hn' m') := by
      intro y
      rw [piModifiedInitialSegment_eq_union hn m, piModifiedInitialSegment_eq_union hn' m']
      simp only [Finset.mem_union, Finset.mem_singleton]
      have hm1_div : (m - 1) / N' = q₀ := by
        have : m - 1 = q₀ * N' + (m' - 1) := by omega
        rw [this, add_comm, Nat.add_mul_div_right _ _ hN'_pos,
          Nat.div_eq_of_lt (by omega : m' - 1 < N'), zero_add]
      have hm1_mod : (m - 1) % N' = m' - 1 := by
        have : m - 1 = q₀ * N' + (m' - 1) := by omega
        rw [this, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : m' - 1 < N')]
      rw [mem_piInitialSegment_succ_iff hn (m - 1) y]
      change ((y 0).val < (m - 1) / N' ∨
        ((y 0).val = (m - 1) / N' ∧
          (fun i : Fin (r + 1) ↦ y i.succ) ∈ piInitialSegment hn' ((m - 1) % N'))) ∨ _ ↔ _
      rw [hm1_div, hm1_mod]
      constructor
      · rintro ((hlt | ⟨heq, hrem⟩) | rfl)
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, Or.inl hrem⟩
        · refine Or.inr ⟨?_, Or.inr ?_⟩
          · simp only [hdigit0]; exact ZMod.val_cast_of_lt hq₀_lt
          · ext i; exact congrArg (fun d : ℕ ↦ (d : ZMod (n' i))) (mixedRadixDigits_succ hn m i)
      · rintro (hlt | ⟨heq, hrem | hlast⟩)
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr ⟨heq, hrem⟩)
        · right; ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
          · rw [hdigit0]; exact ZMod.val_injective (n 0) (by rw [heq, ZMod.val_cast_of_lt hq₀_lt])
          · rw [mixedRadixDigits_succ hn m i]; exact congrFun hlast i
    have ih_eq := ih hn' hm'_lt hq3' hq'
    have htarget_eq : h * m - 1 = (h * q₀) * N' + (h * m' - 1) := by
      have : h * m = h * q₀ * N' + h * m' := by rw [hm_decomp]; ring
      have hhm'_ge3 : 3 ≤ h * m' := by simpa using Nat.mul_le_mul hh hm'_ge3
      omega
    have hdiv_target : (h * m - 1) / N' = h * q₀ := by
      rw [htarget_eq, add_comm, Nat.add_mul_div_right _ _ hN'_pos,
        Nat.div_eq_of_lt (by omega : h * m' - 1 < N'), zero_add]
    have hmod_target : (h * m - 1) % N' = h * m' - 1 := by
      rw [htarget_eq, add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : h * m' - 1 < N')]
    have hS0 : ∀ v ∈ piModifiedInitialSegment hn m, (v 0).val ≤ q₀ := fun v hv ↦ by
      rcases (hmem_mod v).mp hv with h1 | ⟨h2, _⟩ <;> omega
    have hlift_step : ∀ v' ∈ piModifiedInitialSegment hn' m',
        Fin.cons (q₀ : ZMod (n 0)) v' ∈ piModifiedInitialSegment hn m := by
      intro v' hv'
      rw [hmem_mod]
      refine Or.inr ⟨?_, hv'⟩
      simp only [Fin.cons_zero]
      exact ZMod.val_cast_of_lt hq₀_lt
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton]
    rw [mem_piInitialSegment_succ_iff hn (h * m - 1) x]
    change _ ↔ ((x 0).val < (h * m - 1) / N' ∨
      ((x 0).val = (h * m - 1) / N' ∧
        (fun i : Fin (r + 1) ↦ x i.succ) ∈ piInitialSegment hn' ((h * m - 1) % N'))) ∨ _
    rw [hdiv_target, hmod_target]
    constructor
    · intro hx
      rcases lt_or_eq_of_le (head_val_le_of_mem_nsmul q₀ hS0 hx) with hlt | heq
      · exact Or.inl (Or.inl hlt)
      · have hx' := tail_mem_nsmul_of_head_eq q₀ (fun v hv ↦ (hmem_mod v).mp hv) hh hx heq
        have hx'_mem : (fun i : Fin (r + 1) ↦ x i.succ) ∈
            piInitialSegment hn' (h * m' - 1) ∪
              {fun k ↦ ((h * mixedRadixDigits n' m' k : ℕ) : ZMod (n' k))} := by
          convert hx' using 1
          exact ih_eq.symm
        rw [Finset.mem_union, Finset.mem_singleton] at hx'_mem
        rcases hx'_mem with hrem | hlast
        · exact Or.inl (Or.inr ⟨heq, hrem⟩)
        · right; ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp only [hdigit0]
            exact ZMod.val_injective (n 0) (by rw [heq, ZMod.val_cast_of_lt hq₀_bound])
          · rw [mixedRadixDigits_succ hn m i]; exact congrFun hlast i
    · rintro ((hlt | ⟨heq, hrem⟩) | rfl)
      · have hq₀_pos : 1 ≤ q₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
        have hzero_mem :
            (0 : ∀ i : Fin (r + 1), ZMod (n' i)) ∈ piModifiedInitialSegment hn' m' := by
          rw [mem_piModifiedInitialSegment_iff hn', mixedRadixValue_zero hn']
          exact Or.inl (by omega)
        refine exists_lt_head_sum_mem_nsmul hn q₀ hq₀_pos (fun a f ha ↦ ?_) ?_ hh hlt
        · rw [hmem_mod]
          refine Or.inl ?_
          simp only [Fin.cons_zero]
          rw [ZMod.val_cast_of_lt (by omega : a < n 0)]
          exact ha
        · exact hlift_step 0 hzero_mem
      · have hy_mem : (fun i : Fin (r + 1) ↦ x i.succ) ∈ h • piModifiedInitialSegment hn' m' := by
          have h1 : (fun i : Fin (r + 1) ↦ x i.succ) ∈
              piInitialSegment hn' (h * m' - 1) ∪
                {fun k ↦ ((h * mixedRadixDigits n' m' k : ℕ) : ZMod (n' k))} :=
            Finset.mem_union_left _ hrem
          rwa [← ih_eq] at h1
        have hx_cons : x = Fin.cons ((h * q₀ : ℕ) : ZMod (n 0)) (fun i ↦ x i.succ) := by
          ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
          simp only [Fin.cons_zero, ← heq, ZMod.natCast_zmod_val]
        rw [hx_cons]
        exact lift_tail_mem_nsmul q₀ hlift_step hy_mem
      · have hy_mem : (fun i : Fin (r + 1) ↦ ((h * mixedRadixDigits n' m' i : ℕ) : ZMod (n' i))) ∈
            h • piModifiedInitialSegment hn' m' := by
          have h1 : (fun i : Fin (r + 1) ↦ ((h * mixedRadixDigits n' m' i : ℕ) : ZMod (n' i))) ∈
              piInitialSegment hn' (h * m' - 1) ∪
                {fun k ↦ ((h * mixedRadixDigits n' m' k : ℕ) : ZMod (n' k))} :=
            Finset.mem_union_right _ (Finset.mem_singleton_self _)
          rwa [← ih_eq] at h1
        have hcons_eq : Fin.cons ((h * q₀ : ℕ) : ZMod (n 0))
            (fun i : Fin (r + 1) ↦ ((h * mixedRadixDigits n' m' i : ℕ) : ZMod (n' i))) =
            fun k : Fin (r + 2) ↦ ((h * mixedRadixDigits n m k : ℕ) : ZMod (n k)) := by
          ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp [hdigit0]
          · simp [mixedRadixDigits_succ hn m i, n', m', N']
        rw [← hcons_eq]
        exact lift_tail_mem_nsmul q₀ hlift_step hy_mem

/-- **Proposition 2.3**: Let `e : G ≃+ ∀ k : Fin (r + 1), ZMod (n k)`
with `0 < n k` for all `k`, `0 ≤ m < ∏ k, n k`, `q = mixedRadixDigits n m`, and `1 ≤ h` with
`h * q k < n k` for all `k`.
1. If `1 ≤ q (Fin.last r)`, then `#(initialSegment hn e m) = m` and
   `#(h • initialSegment hn e m) = h * m - h + 1`.
2. If `3 ≤ q (Fin.last r)`, then `#(modifiedInitialSegment hn e m) = m` and
   `#(h • modifiedInitialSegment hn e m) = h * m`. -/
theorem prop_initial_segments {G : Type*} [AddCommGroup G] [DecidableEq G]
    {r : ℕ} {n : Fin (r + 1) → ℕ} (hn : ∀ k, 0 < n k)
    (e : G ≃+ ∀ k : Fin (r + 1), ZMod (n k)) {m : ℕ} (hm : m < ∏ k : Fin (r + 1), n k)
    {h : ℕ} (hh : 1 ≤ h) (hq : ∀ k, h * mixedRadixDigits n m k < n k) :
    (1 ≤ mixedRadixDigits n m (Fin.last r) →
      #(initialSegment hn e m) = m ∧ #(h • initialSegment hn e m) = h * m - h + 1) ∧
    (3 ≤ mixedRadixDigits n m (Fin.last r) →
      #(modifiedInitialSegment hn e m) = m ∧ #(h • modifiedInitialSegment hn e m) = h * m) := by
  classical
  refine ⟨fun hq1 ↦ ?_, fun hq3 ↦ ?_⟩
  · have hbound : h * mixedRadixDigits n m (Fin.last r) ≤ n (Fin.last r) + h - 2 := by
      have hlt := hq (Fin.last r); omega
    exact ⟨card_initialSegment hn e hm.le,
      card_nsmul_initialSegment_relaxed hn e hm hh hq1 (fun k _ ↦ hq k) hbound⟩
  · have hm_pos : 1 ≤ m := by
      have hle := mixedRadixDigits_last_le n m
      omega
    let hu_m : ∀ k : Fin (r + 1), ZMod (n k) :=
      fun k ↦ ((h * mixedRadixDigits n m k : ℕ) : ZMod (n k))
    have hhu_val : mixedRadixValue n hu_m = h * m := by
      rw [mixedRadixValue_natCast_eq_sum hn hq]
      calc ∑ i : Fin (r + 1), (h * mixedRadixDigits n m i) * radixWeight n i
          = h * ∑ i : Fin (r + 1), mixedRadixDigits n m i * radixWeight n i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = h * m := by rw [sum_mixedRadixDigits_mul_radixWeight hn hm]
    have hhu_not_mem : hu_m ∉ piInitialSegment hn (h * m - 1) := by
      rw [mem_piInitialSegment_iff hn, not_lt, hhu_val]; omega
    have hhm_lt : h * m < ∏ k : Fin (r + 1), n k := mul_lt_prod_of_digits_lt hn hm hq
    have hcard_sum : #(h • modifiedInitialSegment hn e m) = h * m := by
      rw [modifiedInitialSegment_def, map_nsmul_addEquiv e.symm h (piModifiedInitialSegment hn m),
        Finset.card_map, nsmul_piModifiedInitialSegment hn hm hh hq3 hq,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hhu_not_mem),
        Finset.card_singleton, card_piInitialSegment hn (by omega : h * m - 1 ≤ ∏ k, n k)]
      have hhm_pos : 1 ≤ h * m := Nat.mul_pos hh hm_pos
      omega
    exact ⟨card_modifiedInitialSegment hn e hm_pos hm, hcard_sum⟩

end ModifiedInitialSegmentSumsets

end Papers.arxiv_2211_13678
