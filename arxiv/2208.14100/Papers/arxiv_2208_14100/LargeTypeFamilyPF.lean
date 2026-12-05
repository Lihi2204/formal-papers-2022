module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Moscariello, "On the boundedness of
   the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$", arXiv:2208.14100,
   https://arxiv.org/abs/2208.14100, DOI: https://doi.org/10.1080/00927872.2022.2131803.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14100.LargeTypeFamilyDefs

/-!
# Fröberg–Gottlieb–Häggkvist Family: Pseudo-Frobenius Inclusion and `b = 0` Classification

This module establishes the forward inclusion `fghPFSet n r ⊆ PF(fghSemigroup n r)`, representation
bounds on elements of `PF(fghSemigroup n r) + s`, and the `b = 0` classification showing that every
pseudo-Frobenius number whose shifted representation has zero `(s + 3)`-coefficient belongs to the
`fghCandidateC` family (`Remark `, item 2, `main.tex:105–107`).

## Source correspondence

- `main.tex` lines 103–108 ( item 2):
  `mem_fghSemigroup_of_add_four_gens`, `mem_fgh_pf_of_nat`, `fghCandidateA_mem_pf`,
  `fghCandidateB_mem_pf`, `fghCandidateC_mem_pf`, `fgh_no_s_in_rep`, `fgh_zero_b_rep_bound`,
  `fgh_pf_subset_b_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14100

section ForwardInclusion

/-- If `x` plus each of the four generators lies in `fghSemigroup n r`, then `x + t` lies in
`fghSemigroup n r` for every nonzero `t ∈ fghSemigroup n r`. -/
theorem mem_fghSemigroup_of_add_four_gens {n r : ℕ} (x : ℕ)
    (hx0 : x + fghBase n r ∈ fghSemigroup n r)
    (hx1 : x + (fghBase n r + 3) ∈ fghSemigroup n r)
    (hx2 : x + (fghBase n r + 3 * n + 1) ∈ fghSemigroup n r)
    (hx3 : x + (fghBase n r + 3 * n + 2) ∈ fghSemigroup n r) :
    ∀ t ∈ fghSemigroup n r, t ≠ 0 → x + t ∈ fghSemigroup n r := by
  intro t ht ht0
  obtain ⟨a, b, c, d, rfl⟩ := (mem_fghSemigroup_iff n r t).mp ht
  have hmem_rem : ∀ (a' b' c' d' : ℕ),
      a' * fghBase n r + b' * (fghBase n r + 3) +
        c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2) ∈
          fghSemigroup n r := fun a' b' c' d' ↦
    (mem_fghSemigroup_iff n r _).mpr ⟨a', b', c', d', rfl⟩
  by_cases ha : 0 < a
  · rw [show x + (a * fghBase n r + b * (fghBase n r + 3) +
        c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) =
      (x + fghBase n r) + ((a - 1) * fghBase n r + b * (fghBase n r + 3) +
        c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) by
      have : a * fghBase n r = fghBase n r + (a - 1) * fghBase n r := by
        calc a * fghBase n r = (1 + (a - 1)) * fghBase n r := by congr 1; omega
          _ = fghBase n r + (a - 1) * fghBase n r := by ring
      omega]
    exact (fghSemigroup n r).add_mem hx0 (hmem_rem _ _ _ _)
  · by_cases hb : 0 < b
    · rw [show x + (a * fghBase n r + b * (fghBase n r + 3) +
          c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) =
        (x + (fghBase n r + 3)) + (a * fghBase n r + (b - 1) * (fghBase n r + 3) +
          c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) by
        have : b * (fghBase n r + 3) = (fghBase n r + 3) + (b - 1) * (fghBase n r + 3) := by
          calc b * (fghBase n r + 3) = (1 + (b - 1)) * (fghBase n r + 3) := by congr 1; omega
            _ = (fghBase n r + 3) + (b - 1) * (fghBase n r + 3) := by ring
        omega]
      exact (fghSemigroup n r).add_mem hx1 (hmem_rem _ _ _ _)
    · by_cases hc : 0 < c
      · rw [show x + (a * fghBase n r + b * (fghBase n r + 3) +
            c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) =
          (x + (fghBase n r + 3 * n + 1)) + (a * fghBase n r + b * (fghBase n r + 3) +
            (c - 1) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) by
          have : c * (fghBase n r + 3 * n + 1) =
              (fghBase n r + 3 * n + 1) + (c - 1) * (fghBase n r + 3 * n + 1) := by
            calc c * (fghBase n r + 3 * n + 1)
                = (1 + (c - 1)) * (fghBase n r + 3 * n + 1) := by congr 1; omega
              _ = (fghBase n r + 3 * n + 1) + (c - 1) * (fghBase n r + 3 * n + 1) := by ring
          omega]
        exact (fghSemigroup n r).add_mem hx2 (hmem_rem _ _ _ _)
      · have hd : 0 < d := by
          by_contra hd0
          have : a = 0 := by omega
          have : b = 0 := by omega
          have : c = 0 := by omega
          have : d = 0 := by omega
          subst a b c d
          simp at ht0
        rw [show x + (a * fghBase n r + b * (fghBase n r + 3) +
            c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)) =
          (x + (fghBase n r + 3 * n + 2)) + (a * fghBase n r + b * (fghBase n r + 3) +
            c * (fghBase n r + 3 * n + 1) + (d - 1) * (fghBase n r + 3 * n + 2)) by
          have : d * (fghBase n r + 3 * n + 2) =
              (fghBase n r + 3 * n + 2) + (d - 1) * (fghBase n r + 3 * n + 2) := by
            calc d * (fghBase n r + 3 * n + 2)
                = (1 + (d - 1)) * (fghBase n r + 3 * n + 2) := by congr 1; omega
              _ = (fghBase n r + 3 * n + 2) + (d - 1) * (fghBase n r + 3 * n + 2) := by ring
          omega]
        exact (fghSemigroup n r).add_mem hx3 (hmem_rem _ _ _ _)

/-- Criterion showing `(x : ℤ) ∈ PF(fghSemigroup n r)` from non-membership and generator
closure. -/
theorem mem_fgh_pf_of_nat {n r : ℕ} (x : ℕ) (hx_not : x ∉ fghSemigroup n r)
    (hx0 : x + fghBase n r ∈ fghSemigroup n r)
    (hx1 : x + (fghBase n r + 3) ∈ fghSemigroup n r)
    (hx2 : x + (fghBase n r + 3 * n + 1) ∈ fghSemigroup n r)
    (hx3 : x + (fghBase n r + 3 * n + 2) ∈ fghSemigroup n r) :
    (x : ℤ) ∈ (fghSemigroup n r).pseudoFrobeniusSet := by
  rw [AddSubmonoid.mem_pseudoFrobeniusSet_iff]
  refine ⟨fun s hs heq ↦ hx_not (Int.ofNat.inj heq ▸ hs), fun t ht ht0 ↦ ?_⟩
  exact ⟨x + t, mem_fghSemigroup_of_add_four_gens x hx0 hx1 hx2 hx3 t ht ht0, by push_cast; rfl⟩

/-- Every `fghCandidateA n r` is a pseudo-Frobenius number of `fghSemigroup n r`. -/
theorem fghCandidateA_mem_pf {n r : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) :
    (fghCandidateA n r : ℤ) ∈ (fghSemigroup n r).pseudoFrobeniusSet := by
  refine mem_fgh_pf_of_nat (fghCandidateA n r) (fghCandidateA_notMem hn hr) ?_ ?_ ?_ ?_
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨0, 2 * n, 0, 0, ?_⟩
    rw [fghCandidateA_def]
    have h1 : 1 ≤ 2 * n := by omega
    zify [h1]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨2 * n - 2, 0, 1, 1, ?_⟩
    rw [fghCandidateA_def]
    have h1 : 1 ≤ 2 * n := by omega
    have h2 : 2 ≤ 2 * n := by omega
    zify [h1, h2]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨n - 1, n - 1, 0, 2, ?_⟩
    rw [fghCandidateA_def]
    have h1 : 1 ≤ 2 * n := by omega
    have h2 : 1 ≤ n := by omega
    zify [h1, h2]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨n - 2, n, 2, 0, ?_⟩
    rw [fghCandidateA_def]
    have h1 : 1 ≤ 2 * n := by omega
    zify [h1, hn]
    ring

/-- Every `fghCandidateB n r j` (`j < n - 1`) is a pseudo-Frobenius number of `fghSemigroup n r`. -/
theorem fghCandidateB_mem_pf {n r j : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r) (hj : j < n - 1) :
    (fghCandidateB n r j : ℤ) ∈ (fghSemigroup n r).pseudoFrobeniusSet := by
  refine mem_fgh_pf_of_nat (fghCandidateB n r j) (fghCandidateB_notMem hn hr hj) ?_ ?_ ?_ ?_
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨0, n - j, 2, 3 * j, ?_⟩
    rw [fghCandidateB_def]
    have hj_le : j ≤ n := by omega
    zify [hj_le]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨n - j - 1, 0, 1 + 3 * j, 2, ?_⟩
    rw [fghCandidateB_def]
    have hj0 : j ≤ n := by omega
    have hj1 : 1 ≤ n - j := by omega
    zify [hj0, hj1]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨0, n - j - 1, 0, 3 * j + 3, ?_⟩
    rw [fghCandidateB_def]
    have hj0 : j ≤ n := by omega
    have hj1 : 1 ≤ n - j := by omega
    zify [hj0, hj1]
    ring
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨n - j - 2, 0, 4 + 3 * j, 0, ?_⟩
    rw [fghCandidateB_def]
    have hj0 : j ≤ n := by omega
    have hj2 : 2 ≤ n - j := by omega
    zify [hj0, hj2]
    ring

/-- Every `fghCandidateC n r c` (`c ≤ 3 * n + 1`, `c % 3 ∈ {0, 1}`) is a pseudo-Frobenius number
of `fghSemigroup n r`. -/
theorem fghCandidateC_mem_pf {n r c : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hc_le : c ≤ 3 * n + 1) (hc_mod : c % 3 = 0 ∨ c % 3 = 1) :
    (fghCandidateC n r c : ℤ) ∈ (fghSemigroup n r).pseudoFrobeniusSet := by
  have hs_lb := fghBase_gt n r hr
  have hs_eq : fghBase n r = r * (3 * n + 2) + 3 := fghBase_def n r
  have hs_z : (fghBase n r : ℤ) = r * (3 * n + 2) + 3 := by exact_mod_cast hs_eq
  have hprod : 3 * n + 2 ≤ (r + 1) * fghBase n r := by
    calc 3 * n + 2 ≤ r + 1 := by omega
      _ = (r + 1) * 1 := (mul_one _).symm
      _ ≤ (r + 1) * fghBase n r := Nat.mul_le_mul_left _ (by omega)
  have hfC_int : (fghCandidateC n r c : ℤ) =
      ((r + 1 : ℤ) * (fghBase n r : ℤ)) + (3 * (n : ℤ) - 1 - c) := by
    have hsub : c + 1 ≤ (r + 1) * fghBase n r + 3 * n := by omega
    rw [fghCandidateC_def]
    zify [hsub]
    ring
  refine mem_fgh_pf_of_nat (fghCandidateC n r c)
    (fghCandidateC_notMem hn hr hc_le hc_mod) ?_ ?_ ?_ ?_
  · refine (mem_fghSemigroup_iff n r _).mpr ⟨0, 0, c, r + 1 - c, ?_⟩
    have hcr : c ≤ r + 1 := by omega
    refine Nat.cast_injective (R := ℤ) ?_
    zify [hcr]
    rw [hfC_int, hs_z]
    ring
  · by_cases hc0 : c = 0
    · subst hc0
      refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 1, 0, 0, 1, ?_⟩
      refine Nat.cast_injective (R := ℤ) ?_
      push_cast
      rw [hfC_int]
      ring
    · by_cases hc1 : c = 1
      · subst hc1
        refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 1, 0, 1, 0, ?_⟩
        refine Nat.cast_injective (R := ℤ) ?_
        push_cast
        rw [hfC_int]
        ring
      · have hc3 : 3 ≤ c := by rcases hc_mod with hm | hm <;> omega
        refine (mem_fghSemigroup_iff n r _).mpr ⟨0, 0, c - 3, r + 4 - c, ?_⟩
        have hcr4 : c ≤ r + 4 := by omega
        refine Nat.cast_injective (R := ℤ) ?_
        zify [hc3, hcr4]
        rw [hfC_int, hs_z]
        ring
  · rcases hc_mod with hm | hm
    · let k := c / 3
      have hck : c = 3 * k := by omega
      have hck_z : (c : ℤ) = 3 * k := by exact_mod_cast hck
      have hk_le : k ≤ n := by omega
      refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 2 - (2 * n - k), 2 * n - k, 0, 0, ?_⟩
      have hkn2 : k ≤ 2 * n := by omega
      have h2nk_le : 2 * n - k ≤ r + 2 := by omega
      refine Nat.cast_injective (R := ℤ) ?_
      zify [hkn2, h2nk_le]
      rw [hfC_int, hck_z]
      ring
    · by_cases hctop : c = 3 * n + 1
      · refine (mem_fghSemigroup_iff n r _).mpr ⟨0, 0, 0, r + 1, ?_⟩
        have htop_z : (c : ℤ) = 3 * n + 1 := by exact_mod_cast hctop
        refine Nat.cast_injective (R := ℤ) ?_
        push_cast
        rw [hfC_int, htop_z, hs_z]
        ring
      · let k := c / 3
        have hck : c = 3 * k + 1 := by omega
        have hck_z : (c : ℤ) = 3 * k + 1 := by exact_mod_cast hck
        have hk_le : k ≤ n - 1 := by omega
        refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 2 - (n - k), n - 1 - k, 0, 1, ?_⟩
        have hn1 : 1 ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hnk_le : n - k ≤ r + 2 := by omega
        refine Nat.cast_injective (R := ℤ) ?_
        zify [hn1, hk_le, hkn, hnk_le]
        rw [hfC_int, hck_z]
        ring
  · rcases hc_mod with hm | hm
    · let k := c / 3
      have hck : c = 3 * k := by omega
      have hck_z : (c : ℤ) = 3 * k := by exact_mod_cast hck
      have hk_le : k ≤ n := by omega
      refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 2 - (n - k + 1), n - k, 1, 0, ?_⟩
      have hnk1 : n - k + 1 ≤ r + 2 := by omega
      refine Nat.cast_injective (R := ℤ) ?_
      zify [hk_le, hnk1]
      rw [hfC_int, hck_z]
      ring
    · let k := c / 3
      have hck : c = 3 * k + 1 := by omega
      have hck_z : (c : ℤ) = 3 * k + 1 := by exact_mod_cast hck
      have hk_le : k ≤ n := by omega
      refine (mem_fghSemigroup_iff n r _).mpr ⟨r + 2 - (2 * n - k), 2 * n - k, 0, 0, ?_⟩
      have hk2n : k ≤ 2 * n := by omega
      have h2nk_le : 2 * n - k ≤ r + 2 := by omega
      refine Nat.cast_injective (R := ℤ) ?_
      zify [hk2n, h2nk_le]
      rw [hfC_int, hck_z]
      ring

end ForwardInclusion

section RepresentationBoundsAndZeroB

/-- Upper bounds on `(b, c, d)` when `b * (s + 3) + c * (s + 3n + 1) + d * (s + 3n + 2)` avoids
every representation with a positive `s`-coefficient. -/
theorem fgh_no_s_in_rep {n r b c d : ℕ} (hn : 2 ≤ n)
    (hw_not : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
      b * (fghBase n r + 3) + c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
        a' * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2)) :
    b ≤ 2 * n ∧ (1 ≤ b → c ≤ 2) ∧ (1 ≤ c → b ≤ n) ∧ c ≤ 3 * n + 1 ∧
      (1 ≤ d → b ≤ n - 1) := by
  have hb_le : b ≤ 2 * n := by
    by_contra hgt
    have hb1 : 2 * n + 1 ≤ b := by omega
    refine hw_not (2 * n - 1) (b - (2 * n + 1)) (c + 1) (d + 1) (by omega) ?_
    zify [hb1, show 1 ≤ 2 * n by omega]
    ring
  have hbc : 1 ≤ b → c ≤ 2 := by
    intro hb1
    by_contra hgt
    have hc3 : 3 ≤ c := by omega
    refine hw_not 1 (b - 1) (c - 3) (d + 3) le_rfl ?_
    zify [hb1, hc3]
    ring
  have hcb : 1 ≤ c → b ≤ n := by
    intro hc1
    by_contra hgt
    have hbn1 : n + 1 ≤ b := by omega
    refine hw_not n (b - (n + 1)) (c - 1) (d + 2) (by omega) ?_
    zify [hbn1, hc1]
    ring
  have hc_le : c ≤ 3 * n + 1 := by
    by_contra hgt
    have hc2 : 3 * n + 2 ≤ c := by omega
    refine hw_not 1 b (c - (3 * n + 2)) (d + (3 * n + 1)) le_rfl ?_
    zify [hc2]
    ring
  have hdb : 1 ≤ d → b ≤ n - 1 := by
    intro hd1
    by_contra hgt
    have hbn : n ≤ b := by omega
    refine hw_not (n - 1) (b - n) (c + 2) (d - 1) (by omega) ?_
    zify [hbn, hd1, show 1 ≤ n by omega]
    ring
  exact ⟨hb_le, hbc, hcb, hc_le, hdb⟩

/-- Degree bound `c + d ≤ r + 1` in the `b = 0` branch. -/
theorem fgh_zero_b_rep_bound {n r c d : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hc_le : c ≤ 3 * n + 1)
    (hw_not : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
      c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
        a' * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2)) :
    c + d ≤ r + 1 := by
  have hs_eq : fghBase n r = r * (3 * n + 2) + 3 := fghBase_def n r
  have hs_z : (fghBase n r : ℤ) = r * (3 * n + 2) + 3 := by exact_mod_cast hs_eq
  by_contra hgt
  have hcd_ge : r + 2 ≤ c + d := by omega
  let d₀ := r + 2 - c
  have hd₀_le : d₀ ≤ d := by omega
  have hmain : (c : ℤ) * (fghBase n r + 3 * n + 1) + d₀ * (fghBase n r + 3 * n + 2) =
      (r + 3 : ℤ) * fghBase n r + (6 * n + 1 - c) := by
    have hcr2 : (d₀ : ℤ) = r + 2 - c := by
      dsimp [d₀]
      zify [show c ≤ r + 2 by omega]
    rw [hcr2, hs_z]
    ring
  rcases Nat.lt_trichotomy (c % 3) 1 with hc0 | hc1 | hc2
  · have hm0 : c % 3 = 0 := by omega
    let k := c / 3
    have hck : (c : ℤ) = 3 * k := by exact_mod_cast (by omega : c = 3 * k)
    have hk_le : k ≤ n := by omega
    refine hw_not (r + 2 - (n - k)) (n - k) 1 (d - d₀) (by omega) ?_
    have hnk_le : n - k ≤ r + 2 := by omega
    refine Nat.cast_injective (R := ℤ) ?_
    zify [hnk_le, hk_le, hd₀_le]
    calc (c : ℤ) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)
        = (c : ℤ) * (fghBase n r + 3 * n + 1) + d₀ * (fghBase n r + 3 * n + 2) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by ring
      _ = (r + 3 : ℤ) * fghBase n r + (6 * n + 1 - c) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by rw [hmain]
      _ = _ := by rw [hck]; ring
  · have hm1 : c % 3 = 1 := hc1
    let k := c / 3
    have hck : (c : ℤ) = 3 * k + 1 := by exact_mod_cast (by omega : c = 3 * k + 1)
    have hk_le : k ≤ n := by omega
    refine hw_not (r + 3 - (2 * n - k)) (2 * n - k) 0 (d - d₀) (by omega) ?_
    have h2nk_le : 2 * n - k ≤ r + 3 := by omega
    have hk2n : k ≤ 2 * n := by omega
    refine Nat.cast_injective (R := ℤ) ?_
    zify [h2nk_le, hk2n, hd₀_le]
    calc (c : ℤ) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)
        = (c : ℤ) * (fghBase n r + 3 * n + 1) + d₀ * (fghBase n r + 3 * n + 2) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by ring
      _ = (r + 3 : ℤ) * fghBase n r + (6 * n + 1 - c) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by rw [hmain]
      _ = _ := by rw [hck]; ring
  · have hm2 : c % 3 = 2 := by omega
    let k := c / 3
    have hck : (c : ℤ) = 3 * k + 2 := by exact_mod_cast (by omega : c = 3 * k + 2)
    have hk_le : k ≤ n - 1 := by omega
    refine hw_not (r + 3 - (n - k)) (n - 1 - k) 0 (1 + (d - d₀)) (by omega) ?_
    have hn1 : 1 ≤ n := by omega
    have hkn : k ≤ n := by omega
    have hnk_le : n - k ≤ r + 3 := by omega
    refine Nat.cast_injective (R := ℤ) ?_
    zify [hn1, hk_le, hkn, hnk_le, hd₀_le]
    calc (c : ℤ) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2)
        = (c : ℤ) * (fghBase n r + 3 * n + 1) + d₀ * (fghBase n r + 3 * n + 2) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by ring
      _ = (r + 3 : ℤ) * fghBase n r + (6 * n + 1 - c) +
            ((d : ℤ) - d₀) * (fghBase n r + 3 * n + 2) := by rw [hmain]
      _ = _ := by rw [hck]; ring

/-- Classification of the `b = 0` branch of `PF(fghSemigroup n r)` into `fghCandidateC`. -/
theorem fgh_pf_subset_b_zero {n r c d : ℕ} (hn : 2 ≤ n) (hr : 3 * n + 2 ≤ r)
    (hc_le : c ≤ 3 * n + 1)
    (hw_not : ∀ a' b' c' d' : ℕ, 1 ≤ a' →
      c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) ≠
        a' * fghBase n r + b' * (fghBase n r + 3) +
          c' * (fghBase n r + 3 * n + 1) + d' * (fghBase n r + 3 * n + 2))
    (hw2 : ∃ a₂ b₂ d₂ : ℕ,
      c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) + (3 * n + 1) =
        a₂ * fghBase n r + b₂ * (fghBase n r + 3) + d₂ * (fghBase n r + 3 * n + 2))
    (hw3 : ∃ a₃ b₃ c₃ : ℕ,
      c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) + (3 * n + 2) =
        a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1)) :
    ∃ c' : ℕ, c' ≤ 3 * n + 1 ∧ (c' % 3 = 0 ∨ c' % 3 = 1) ∧
      c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) =
        fghCandidateC n r c' + fghBase n r := by
  have hs_lb := fghBase_gt n r hr
  have hs_eq : fghBase n r = r * (3 * n + 2) + 3 := fghBase_def n r
  have hs_z : (fghBase n r : ℤ) = r * (3 * n + 2) + 3 := by exact_mod_cast hs_eq
  have hcd_le : c + d ≤ r + 1 := fgh_zero_b_rep_bound hn hr hc_le hw_not
  by_cases hcd_eq : c + d = r + 1
  · have hc_mod : c % 3 = 0 ∨ c % 3 = 1 := by
      by_contra hnot
      have hm2 : c % 3 = 2 := by omega
      let k := c / 3
      have hck : (c : ℤ) = 3 * k + 2 := by exact_mod_cast (by omega : c = 3 * k + 2)
      have hk_le : k ≤ n - 1 := by omega
      refine hw_not (r + 2 - (n - k - 1)) (n - k - 1) 0 0 (by omega) ?_
      have hkn : k ≤ n := by omega
      have h1nk : 1 ≤ n - k := by omega
      have hnk_le : n - k - 1 ≤ r + 2 := by omega
      have hd_eq : (d : ℤ) = r + 1 - c := by
        rw [show d = r + 1 - c by omega]
        zify [show c ≤ r + 1 by omega]
      refine Nat.cast_injective (R := ℤ) ?_
      zify [hkn, h1nk, hnk_le]
      rw [hd_eq, hck, hs_z]
      ring
    refine ⟨c, hc_le, hc_mod, ?_⟩
    have hprod : 3 * n + 2 ≤ (r + 1) * fghBase n r := by
      calc 3 * n + 2 ≤ r + 1 := by omega
        _ = (r + 1) * 1 := (mul_one _).symm
        _ ≤ (r + 1) * fghBase n r := Nat.mul_le_mul_left _ (by omega)
    have hfC_int : (fghCandidateC n r c : ℤ) = (r + 1 : ℤ) * fghBase n r + (3 * n - 1 - c) := by
      have hsub : c + 1 ≤ (r + 1) * fghBase n r + 3 * n := by omega
      rw [fghCandidateC_def]
      zify [hsub]
      ring
    have hd_eq : (d : ℤ) = r + 1 - c := by
      rw [show d = r + 1 - c by omega]
      zify [show c ≤ r + 1 by omega]
    refine Nat.cast_injective (R := ℤ) ?_
    push_cast
    rw [hfC_int, hd_eq, hs_z]
    ring
  · exfalso
    let K := c + d
    let u := (3 * n + 1) * c + (3 * n + 2) * d
    obtain ⟨a₃, b₃, c₃, h3⟩ := hw3
    let K₃ := a₃ + b₃ + c₃
    let u₃ := 3 * b₃ + (3 * n + 1) * c₃
    have h3_rew : K * fghBase n r + u + (3 * n + 2) = K₃ * fghBase n r + u₃ := by
      have hL : c * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) =
          K * fghBase n r + u := by dsimp [K, u]; ring
      have hR : a₃ * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1) =
          K₃ * fghBase n r + u₃ := by dsimp [K₃, u₃]; ring
      rw [← hL, ← hR]; exact h3
    have hu_le : u ≤ (3 * n + 2) * K := by
      have h1 : (3 * n + 1) * c ≤ (3 * n + 2) * c := Nat.mul_le_mul_right c (by omega)
      have hK_mul : (3 * n + 2) * K = (3 * n + 2) * c + (3 * n + 2) * d := by dsimp [K]; ring
      dsimp [u]; omega
    have hu₃_le : u₃ ≤ (3 * n + 1) * K₃ := by
      have h1 : 3 * b₃ ≤ (3 * n + 1) * b₃ := Nat.mul_le_mul_right b₃ (by omega)
      have hK_mul : (3 * n + 1) * K₃ =
          (3 * n + 1) * a₃ + (3 * n + 1) * b₃ + (3 * n + 1) * c₃ := by dsimp [K₃]; ring
      dsimp [u₃]; omega
    by_cases hcd_lt : K ≤ r - 1
    · have hK_mul : (3 * n + 2) * (K + 1) ≤ (3 * n + 2) * r := Nat.mul_le_mul_left _ (by omega)
      have hK_exp : (3 * n + 2) * K + (3 * n + 2) = (3 * n + 2) * (K + 1) := by ring
      have hcomm : (3 * n + 2) * r = r * (3 * n + 2) := Nat.mul_comm _ _
      have hu_lt : u + (3 * n + 2) < fghBase n r := by omega
      have hK₃_eq : K₃ = K := by
        rcases lt_trichotomy K₃ K with hlt | heq | hgt
        · have h1 : fghBase n r ≤ (K - K₃) * fghBase n r := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : (3 * n + 1) * K₃ ≤ (3 * n + 1) * r := Nat.mul_le_mul_left _ (by omega)
          have h3' : (3 * n + 1) * r + r = r * (3 * n + 2) := by ring
          have hmul_sub : (K - K₃) * fghBase n r + K₃ * fghBase n r = K * fghBase n r := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
          omega
        · exact heq
        · have h1 : (K + 1) * fghBase n r ≤ K₃ * fghBase n r := Nat.mul_le_mul_right _ hgt
          have h2 : K * fghBase n r + fghBase n r = (K + 1) * fghBase n r := by ring
          omega
      have hu₃_eq : u₃ = u + (3 * n + 2) := by rw [hK₃_eq] at h3_rew; omega
      have hu₃_K : u₃ ≤ (3 * n + 1) * K := hK₃_eq ▸ hu₃_le
      have hu_lb : (3 * n + 1) * K ≤ u := by
        have h1 : (3 * n + 1) * d ≤ (3 * n + 2) * d := Nat.mul_le_mul_right d (by omega)
        have hK_mul' : (3 * n + 1) * K = (3 * n + 1) * c + (3 * n + 1) * d := by dsimp [K]; ring
        dsimp [u]; omega
      omega
    · have hKr : K = r := by omega
      have h3n_lt_nat : 3 * n < fghBase n r := by
        have : 3 * n < (3 * n + 2) ^ 2 + 3 := by nlinarith
        omega
      have h3n_lt_z : (3 * (n : ℤ)) < fghBase n r := by exact_mod_cast h3n_lt_nat
      have hcomm_z : (3 * (n : ℤ) + 2) * r = (r : ℤ) * (3 * n + 2) := mul_comm _ _
      have hd_eq : (d : ℤ) = r - c := by
        rw [show d = r - c by omega]
        zify [show c ≤ r by omega]
      have hw_int : (c : ℤ) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) +
          (3 * n + 2) = (r + 1 : ℤ) * fghBase n r + (3 * n - 1 - c) := by
        rw [hd_eq, hs_z]; ring
      have h3_int : (K₃ : ℤ) * fghBase n r + u₃ =
          (r + 1 : ℤ) * fghBase n r + (3 * n - 1 - c) := by
        have h := congrArg (Nat.cast (R := ℤ)) h3
        push_cast at h
        have hR : (a₃ : ℤ) * fghBase n r + b₃ * (fghBase n r + 3) + c₃ * (fghBase n r + 3 * n + 1) =
            (K₃ : ℤ) * fghBase n r + u₃ := by dsimp [K₃, u₃]; ring
        linarith
      have hK₃_eq : K₃ = r + 1 := by
        rcases lt_trichotomy K₃ (r + 1) with hlt | heq | hgt
        · have hK₃_le : K₃ ≤ r := by omega
          have hu₃_r : (u₃ : ℤ) ≤ (3 * n + 1) * r := by
            exact_mod_cast hu₃_le.trans (Nat.mul_le_mul_left _ hK₃_le)
          have h1 : (K₃ : ℤ) * fghBase n r ≤ (r : ℤ) * fghBase n r := by
            exact_mod_cast Nat.mul_le_mul_right _ hK₃_le
          have h_r_le : (3 * (n : ℤ) + 1) * r + r = (r : ℤ) * (3 * n + 2) := by ring
          linarith
        · exact heq
        · have h1 : (r + 2 : ℤ) * fghBase n r ≤ (K₃ : ℤ) * fghBase n r := by
            exact_mod_cast Nat.mul_le_mul_right _ hgt
          have h2 : ((r + 1 : ℤ) + 1) * fghBase n r = (r + 1 : ℤ) * fghBase n r + fghBase n r := by
            ring
          linarith
      have hK₃_z : (K₃ : ℤ) = r + 1 := by exact_mod_cast hK₃_eq
      have hu₃_eq : 3 * (b₃ : ℤ) + (3 * n + 1) * c₃ = 3 * n - 1 - c := by
        have hu₃_z : (u₃ : ℤ) = 3 * (b₃ : ℤ) + (3 * (n : ℤ) + 1) * c₃ := by
          dsimp [u₃]
        rw [hK₃_z] at h3_int
        linarith
      have hc₃_zero : c₃ = 0 := by
        by_contra hne
        have h1 : 1 ≤ c₃ := Nat.pos_of_ne_zero hne
        have hmul : (3 * n + 1 : ℤ) * 1 ≤ (3 * n + 1) * c₃ := by
          exact_mod_cast Nat.mul_le_mul_left (3 * n + 1) h1
        omega
      subst hc₃_zero
      have hc_mod2 : c % 3 = 2 := by omega
      have hc_le2 : c ≤ 3 * n - 1 := by omega
      obtain ⟨a₂, b₂, d₂, h2⟩ := hw2
      let K₂ := a₂ + b₂ + d₂
      let u₂ := 3 * b₂ + (3 * n + 2) * d₂
      have hu₂_le : u₂ ≤ (3 * n + 2) * K₂ := by
        have hb : 3 * b₂ ≤ (3 * n + 2) * b₂ := Nat.mul_le_mul_right b₂ (by omega)
        have hK_mul : (3 * n + 2) * K₂ =
            (3 * n + 2) * a₂ + (3 * n + 2) * b₂ + (3 * n + 2) * d₂ := by dsimp [K₂]; ring
        dsimp [u₂]; omega
      have h2_int : (K₂ : ℤ) * fghBase n r + u₂ =
          (r + 1 : ℤ) * fghBase n r + (3 * n - 2 - c) := by
        have h := congrArg (Nat.cast (R := ℤ)) h2
        push_cast at h
        have hL : (c : ℤ) * (fghBase n r + 3 * n + 1) + d * (fghBase n r + 3 * n + 2) +
            (3 * n + 1) = (r + 1 : ℤ) * fghBase n r + (3 * n - 2 - c) := by
          rw [hd_eq, hs_z]; ring
        have hR : (a₂ : ℤ) * fghBase n r + b₂ * (fghBase n r + 3) +
            d₂ * (fghBase n r + 3 * n + 2) = (K₂ : ℤ) * fghBase n r + u₂ := by
          dsimp [K₂, u₂]; ring
        linarith
      have hK₂_eq : K₂ = r + 1 := by
        rcases lt_trichotomy K₂ (r + 1) with hlt | heq | hgt
        · have hK₂_le : K₂ ≤ r := by omega
          have hu₂_r : (u₂ : ℤ) ≤ (3 * n + 2) * r := by
            exact_mod_cast hu₂_le.trans (Nat.mul_le_mul_left _ hK₂_le)
          have h1 : (K₂ : ℤ) * fghBase n r ≤ (r : ℤ) * fghBase n r := by
            exact_mod_cast Nat.mul_le_mul_right _ hK₂_le
          have h_c_lb : (-1 : ℤ) ≤ 3 * (n : ℤ) - 2 - c := by omega
          linarith
        · exact heq
        · have h1 : (r + 2 : ℤ) * fghBase n r ≤ (K₂ : ℤ) * fghBase n r := by
            exact_mod_cast Nat.mul_le_mul_right _ hgt
          have h2' : ((r + 1 : ℤ) + 1) * fghBase n r = (r + 1 : ℤ) * fghBase n r + fghBase n r := by
            ring
          linarith
      have hK₂_z : (K₂ : ℤ) = r + 1 := by exact_mod_cast hK₂_eq
      have hu₂_eq : 3 * (b₂ : ℤ) + (3 * n + 2) * d₂ = 3 * n - 2 - c := by
        have hu₂_z : (u₂ : ℤ) = 3 * (b₂ : ℤ) + (3 * (n : ℤ) + 2) * d₂ := by
          dsimp [u₂]
        rw [hK₂_z] at h2_int
        linarith
      have hd₂_zero : d₂ = 0 := by
        by_contra hne
        have h1 : 1 ≤ d₂ := Nat.pos_of_ne_zero hne
        have hmul : (3 * n + 2 : ℤ) * 1 ≤ (3 * n + 2) * d₂ := by
          exact_mod_cast Nat.mul_le_mul_left (3 * n + 2) h1
        omega
      subst hd₂_zero
      omega

end RepresentationBoundsAndZeroB

end Papers.arxiv_2208_14100
