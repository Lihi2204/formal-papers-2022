module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Walker, "Integer Sets of Large
   Harmonic Sum Which Avoid Long Arithmetic Progressions", arXiv:2203.06045v2,
   https://arxiv.org/abs/2203.06045v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06045.Defs

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Modular Arithmetic Progressions and `k`-Free Kempner Sets

Formalizes Section 1 of Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long
Arithmetic Progressions* (`arXiv:2203.06045v2`):

* **Proposition 1.1 (`prop:kfree_extension`)**: Any `k`-free subset $S \subseteq [0, M]$ is
  `k`-free modulo `b` for every integer $b > 2M$.
* **Theorem 1.2 (`prop:kfree_mod_p_to_kempner`)**: For $b \ge 3$, if $S \subsetneq [0, b - 1]$
  is `k`-free modulo `b` and $0 \in S$, then the Kempner set $\mathcal{K}(S, b)$ is `k`-free.
* **Remark 1.3 (converse failure)**: The converse of Theorem 1.2 fails: for instance, `{0, 3}`
  is not `3`-free modulo `6`, yet $\mathcal{K}(\{0, 3\}, 6)$ is `3`-free. (The illustrative
  example $\mathcal{K}(\{0, 2, 5\}, 7)$ mentioned in Remark 1.3 contains the `3`-term arithmetic
  progression `{19, 133, 247}` with common difference `114`; see
  `Papers/arxiv_2203_06045/README.md`.)
* **Section 3 extension soundness**: Every candidate extension
  $t \in \mathrm{branchExtensions}\ k\ b\ S$ yields a `k`-free set $S \cup \{t\}$ modulo `b`.

## Main declarations

* `isAPModFree_of_isAPFree_of_two_mul_lt`: Proposition 1.1 (`prop:kfree_extension`).
* `isAPFree_kempnerSet`, `isAPFree_kempnerSet_of_subset`: Theorem 1.2
  (`prop:kfree_mod_p_to_kempner`).
* `not_isAPModFree_zero_two_five_seven`, `not_isAPFree_kempnerSet_zero_two_five_seven`,
  `not_isAPModFree_zero_three_six`, `isAPFree_kempnerSet_zero_three_six`,
  `exists_isAPFree_kempnerSet_not_isAPModFree`: Remark 1.3 counterexample and witness.
* `isAPModFree_insert_of_mem_branchExtensions`: soundness of Section 3 branch-and-bound
  extensions.

## Source correspondence

Compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex`:
* Section 1, Proposition 1.1 (`\label{prop:kfree_extension}`):
  `isAPModFree_of_isAPFree_of_two_mul_lt`.
* Section 1, Theorem 1.2 (`\label{prop:kfree_mod_p_to_kempner}`):
  `isAPFree_kempnerSet`, `isAPFree_kempnerSet_of_subset`.
* Section 1, Remark 1.3: `not_isAPModFree_zero_two_five_seven`,
  `not_isAPFree_kempnerSet_zero_two_five_seven`, `not_isAPModFree_zero_three_six`,
  `isAPFree_kempnerSet_zero_three_six`, `exists_isAPFree_kempnerSet_not_isAPModFree`.
* Section 3: `isAPModFree_insert_of_mem_branchExtensions`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06045

open Finset Set

section Proposition1_1

/-- **Proposition 1.1 (`prop:kfree_extension`)**: Let $S \subseteq [0, M]$ be a `k`-free set.
Then `S` is `k`-free modulo `b` for all $b > 2M$. -/
theorem isAPModFree_of_isAPFree_of_two_mul_lt {k M b : ℕ} {S : Set ℕ}
    (hS_sub : S ⊆ Set.Icc 0 M) (hS_free : IsAPFree k S) (hb : 2 * M < b) :
    IsAPModFree k b S := by
  intro c Δ hndvd hap
  have hb_pos : 0 < b := by omega
  have hk_ge_two : 2 ≤ k := by
    by_contra hk_lt
    interval_cases k
    · exact hS_free 0 1 (by decide) fun j hj ↦ by omega
    · have h0 : c % b ∈ S := by simpa using hap 0 (by decide)
      refine hS_free (c % b) 1 (by decide) fun j hj ↦ ?_
      interval_cases j
      simpa using h0
  let δ : ℕ := Δ % b
  have hδ_pos : 0 < δ := by
    have : Δ % b ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hδ_lt : δ < b := Nat.mod_lt Δ hb_pos
  have hap_δ : ∀ j < k, (c + j * δ) % b ∈ S := by
    intro j hj
    have hmod_eq : (c + j * δ) % b = (c + j * Δ) % b := by
      simp [δ, Nat.add_mod, Nat.mul_mod]
    rw [hmod_eq]
    exact hap j hj
  let q : ℕ → ℕ := fun j ↦ (c + j * δ) / b
  let r : ℕ → ℕ := fun j ↦ (c + j * δ) % b
  have hr_le : ∀ j < k, r j ≤ M := fun j hj ↦ (Set.mem_Icc.mp (hS_sub (hap_δ j hj))).2
  have hstep : ∀ j, j + 1 < k →
      (q (j + 1) = q j ∧ r (j + 1) = r j + δ ∧ δ ≤ M) ∨
      (q (j + 1) = q j + 1 ∧ r (j + 1) + b = r j + δ ∧ b ≤ M + δ) := by
    intro j hj
    have hdiv0 := Nat.div_add_mod (c + j * δ) b
    have hdiv1 := Nat.div_add_mod (c + (j + 1) * δ) b
    have hrel : b * q (j + 1) + r (j + 1) = b * q j + r j + δ := by
      dsimp only [q, r]
      have : c + (j + 1) * δ = c + j * δ + δ := by ring
      omega
    have hr0_lt : r j < b := Nat.mod_lt _ hb_pos
    have hr1_lt : r (j + 1) < b := Nat.mod_lt _ hb_pos
    have hr0_M : r j ≤ M := hr_le j (by omega)
    have hr1_M : r (j + 1) ≤ M := hr_le (j + 1) hj
    have hq_bounds : q (j + 1) = q j ∨ q (j + 1) = q j + 1 := by
      have hlo : b * q j < b * (q (j + 1) + 1) := by
        have : b * (q (j + 1) + 1) = b * q (j + 1) + b := by ring
        omega
      have hhi : b * q (j + 1) < b * (q j + 2) := by
        have : b * (q j + 2) = b * q j + 2 * b := by ring
        omega
      have h1 : q j < q (j + 1) + 1 := (Nat.mul_lt_mul_left hb_pos).mp hlo
      have h2 : q (j + 1) < q j + 2 := (Nat.mul_lt_mul_left hb_pos).mp hhi
      omega
    rcases hq_bounds with hq_eq | hq_succ
    · left
      have hr1_eq : r (j + 1) = r j + δ := by
        rw [hq_eq] at hrel
        omega
      exact ⟨hq_eq, hr1_eq, by omega⟩
    · right
      have hr1_eq : r (j + 1) + b = r j + δ := by
        have : b * (q j + 1) = b * q j + b := by ring
        rw [hq_succ, this] at hrel
        omega
      exact ⟨hq_succ, hr1_eq, by omega⟩
  by_cases h_all_eq : ∀ j, j + 1 < k → q (j + 1) = q j
  · have hr_prog : ∀ j < k, r j = r 0 + j * δ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        rcases hstep j hj with ⟨_, hr1, _⟩ | ⟨hq1, _, _⟩
        · have : (j + 1) * δ = j * δ + δ := by ring
          omega
        · exact absurd hq1 (by have := h_all_eq j hj; omega)
    refine hS_free (r 0) δ hδ_pos fun j hj ↦ ?_
    rw [← hr_prog j hj]
    exact hap_δ j hj
  · by_cases h_all_succ : ∀ j, j + 1 < k → q (j + 1) = q j + 1
    · have hr_desc : ∀ j < k, r j + j * (b - δ) = r 0 := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have h1 := ih (by omega)
          rcases hstep j hj with ⟨hq1, _, _⟩ | ⟨_, hr1, _⟩
          · exact absurd hq1 (by have := h_all_succ j hj; omega)
          · have hmul : (j + 1) * (b - δ) = j * (b - δ) + (b - δ) := by ring
            omega
      refine hS_free (r (k - 1)) (b - δ) (by omega) fun j hj ↦ ?_
      have hidx : k - 1 - j < k := by omega
      have h_end := hr_desc (k - 1) (by omega)
      have h_cur := hr_desc (k - 1 - j) hidx
      have h_eq : r (k - 1) + j * (b - δ) = r (k - 1 - j) := by
        have hsum : (k - 1 - j) + j = k - 1 := by omega
        have hmul : (k - 1) * (b - δ) = (k - 1 - j) * (b - δ) + j * (b - δ) := by
          rw [← Nat.add_mul, hsum]
        omega
      rw [h_eq]
      exact hap_δ (k - 1 - j) hidx
    · push Not at h_all_eq h_all_succ
      obtain ⟨j₁, hj₁_lt, hj₁_ne⟩ := h_all_eq
      obtain ⟨j₂, hj₂_lt, hj₂_ne⟩ := h_all_succ
      have hb_le : b ≤ M + δ := by
        rcases hstep j₁ hj₁_lt with ⟨hq1, _, _⟩ | ⟨_, _, h⟩
        · exact absurd hq1 hj₁_ne
        · exact h
      have hδ_le : δ ≤ M := by
        rcases hstep j₂ hj₂_lt with ⟨_, _, h⟩ | ⟨hq1, _, _⟩
        · exact h
        · exact absurd hq1 hj₂_ne
      omega

end Proposition1_1

section Theorem1_2

private theorem mod_mem_of_mem_kempnerSet {b x : ℕ} {S : Set ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hx : x ∈ kempnerSet S b) :
    x % b ∈ S := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using h0
  · have hdig : Nat.digits b x = (x % b) :: Nat.digits b (x / b) :=
      Nat.digits_eq_cons_digits_div hb hx0
    exact hx (x % b) (by rw [hdig]; exact List.mem_cons_self)

/-- **Theorem 1.2 (`prop:kfree_mod_p_to_kempner`)**: Fix $b \ge 3$. If $S \subsetneq [0, b - 1]$
is `k`-free modulo `b` and $0 \in S$, then $\mathcal{K}(S, b)$ is `k`-free. -/
theorem isAPFree_kempnerSet {k b : ℕ} {S : Set ℕ} (hb : 3 ≤ b)
    (_hS_sub : S ⊂ Set.Iio b) (h0 : 0 ∈ S) (hS_mod : IsAPModFree k b S) :
    IsAPFree k (kempnerSet S b) := by
  intro a Δ hΔ
  induction Δ using Nat.strong_induction_on generalizing a with
  | ind Δ ih =>
    intro hap
    by_cases hdvd : b ∣ Δ
    · obtain ⟨Δ', rfl⟩ := hdvd
      have hΔ'_pos : 0 < Δ' := by
        by_contra h0'
        simp only [not_lt, Nat.le_zero] at h0'
        subst h0'
        simp at hΔ
      have hΔ'_lt : Δ' < b * Δ' := by
        have : 1 * Δ' < b * Δ' := Nat.mul_lt_mul_of_pos_right (by omega) hΔ'_pos
        simpa using this
      let a' : ℕ := a / b
      let c₀ : ℕ := a % b
      have hc₀_lt : c₀ < b := Nat.mod_lt a (by omega)
      have ha_decomp : b * a' + c₀ = a := Nat.div_add_mod a b
      refine ih Δ' hΔ'_lt a' hΔ'_pos fun j hj ↦ ?_
      have hterm : a + j * (b * Δ') = b * (a' + j * Δ') + c₀ := by
        calc
          a + j * (b * Δ') = (b * a' + c₀) + j * (b * Δ') := by rw [ha_decomp]
          _ = b * (a' + j * Δ') + c₀ := by ring
      have hmem := hap j hj
      rw [hterm] at hmem
      exact ((mul_add_mem_kempnerSet_iff (by omega) hc₀_lt h0).mp hmem).1
    · refine hS_mod a Δ hdvd fun j hj ↦ ?_
      exact mod_mem_of_mem_kempnerSet (by omega) h0 (hap j hj)

/-- Variant of Theorem 1.2 requiring only `S ⊆ Set.Iio b`. -/
theorem isAPFree_kempnerSet_of_subset {k b : ℕ} {S : Set ℕ} (hb : 3 ≤ b)
    (_hS_sub : S ⊆ Set.Iio b) (h0 : 0 ∈ S) (hS_mod : IsAPModFree k b S) :
    IsAPFree k (kempnerSet S b) := by
  intro a Δ hΔ
  induction Δ using Nat.strong_induction_on generalizing a with
  | ind Δ ih =>
    intro hap
    by_cases hdvd : b ∣ Δ
    · obtain ⟨Δ', rfl⟩ := hdvd
      have hΔ'_pos : 0 < Δ' := by
        by_contra h0'
        simp only [not_lt, Nat.le_zero] at h0'
        subst h0'
        simp at hΔ
      have hΔ'_lt : Δ' < b * Δ' := by
        have : 1 * Δ' < b * Δ' := Nat.mul_lt_mul_of_pos_right (by omega) hΔ'_pos
        simpa using this
      let a' : ℕ := a / b
      let c₀ : ℕ := a % b
      have hc₀_lt : c₀ < b := Nat.mod_lt a (by omega)
      have ha_decomp : b * a' + c₀ = a := Nat.div_add_mod a b
      refine ih Δ' hΔ'_lt a' hΔ'_pos fun j hj ↦ ?_
      have hterm : a + j * (b * Δ') = b * (a' + j * Δ') + c₀ := by
        calc
          a + j * (b * Δ') = (b * a' + c₀) + j * (b * Δ') := by rw [ha_decomp]
          _ = b * (a' + j * Δ') + c₀ := by ring
      have hmem := hap j hj
      rw [hterm] at hmem
      exact ((mul_add_mem_kempnerSet_iff (by omega) hc₀_lt h0).mp hmem).1
    · exact hS_mod a Δ hdvd fun j hj ↦ mod_mem_of_mem_kempnerSet (by omega) h0 (hap j hj)

end Theorem1_2

section Remark1_3

/-- `{0, 2, 5}` is not `3`-free modulo `7` (witnessed by `c = 5`, `Δ = 2`:
`5, 7, 9 ≡ 5, 0, 2 (mod 7)`). -/
theorem not_isAPModFree_zero_two_five_seven :
    ¬ IsAPModFree 3 7 ({0, 2, 5} : Set ℕ) := by
  intro h
  refine h 5 2 (by decide) fun j hj ↦ ?_
  interval_cases j <;> decide

/-- **Counterexample to the Remark 1.3 example**: $\mathcal{K}(\{0, 2, 5\}, 7)$ is **not**
`3`-free; it contains the `3`-term arithmetic progression `{19, 133, 247}` with common
difference `114` (`19 = 2 * 7 + 5`, `133 = 2 * 49 + 5 * 7`, `247 = 5 * 49 + 2`). -/
theorem not_isAPFree_kempnerSet_zero_two_five_seven :
    ¬ IsAPFree 3 (kempnerSet ({0, 2, 5} : Set ℕ) 7) := by
  intro hfree
  refine hfree 19 114 (by decide) fun j hj ↦ ?_
  interval_cases j
  · have hdig : Nat.digits 7 (19 + 0 * 114) = [5, 2] := by decide
    intro d hd
    rw [hdig] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp
  · have hdig : Nat.digits 7 (19 + 1 * 114) = [0, 5, 2] := by decide
    intro d hd
    rw [hdig] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp
  · have hdig : Nat.digits 7 (19 + 2 * 114) = [2, 0, 5] := by decide
    intro d hd
    rw [hdig] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp

/-- `{0, 3}` is not `3`-free modulo `6` (witnessed by `c = 0`, `Δ = 3`:
`0, 3, 6 ≡ 0, 3, 0 (mod 6)` with `6 ∤ 3`). -/
theorem not_isAPModFree_zero_three_six :
    ¬ IsAPModFree 3 6 ({0, 3} : Set ℕ) := by
  intro h
  refine h 0 3 (by decide) fun j hj ↦ ?_
  interval_cases j <;> decide

private def digitSet03 : Set ℕ := {0, 3}

private lemma mem_digitSet03_iff {d : ℕ} : d ∈ digitSet03 ↔ d ∈ ({0, 3} : Finset ℕ) := by
  simp [digitSet03]

private lemma digit03_step_zero :
    ∀ dx ∈ ({0, 3} : Finset ℕ), ∀ dy ∈ ({0, 3} : Finset ℕ), ∀ dz ∈ ({0, 3} : Finset ℕ),
      (dx + dz) % 6 = (2 * dy) % 6 →
        (dx = dy ∧ dy = dz ∧ dx + dz = 2 * dy) ∨
        (dx + dz = 2 * dy + 6) ∨ (dx + dz + 6 = 2 * dy) := by
  decide

private lemma digit03_no_plus_one :
    ∀ dx ∈ ({0, 3} : Finset ℕ), ∀ dy ∈ ({0, 3} : Finset ℕ), ∀ dz ∈ ({0, 3} : Finset ℕ),
      (dx + dz + 1) % 6 ≠ (2 * dy) % 6 := by
  decide

private lemma digit03_no_minus_one :
    ∀ dx ∈ ({0, 3} : Finset ℕ), ∀ dy ∈ ({0, 3} : Finset ℕ), ∀ dz ∈ ({0, 3} : Finset ℕ),
      (dx + dz) % 6 ≠ (2 * dy + 1) % 6 := by
  decide

private lemma digit03_no_unit_carry (x y z : ℕ)
    (hx : x ∈ kempnerSet digitSet03 6) (hy : y ∈ kempnerSet digitSet03 6)
    (hz : z ∈ kempnerSet digitSet03 6) :
    x + z + 1 ≠ 2 * y ∧ 2 * y + 1 ≠ x + z := by
  have h0 : 0 ∈ digitSet03 := by simp [digitSet03]
  have hxp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt x (by decide)) h0).mp
    ((Nat.div_add_mod x 6).symm ▸ hx)
  have hyp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt y (by decide)) h0).mp
    ((Nat.div_add_mod y 6).symm ▸ hy)
  have hzp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt z (by decide)) h0).mp
    ((Nat.div_add_mod z 6).symm ▸ hz)
  have hdxF : x % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hxp.2
  have hdyF : y % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hyp.2
  have hdzF : z % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hzp.2
  have hx_eq : 6 * (x / 6) + x % 6 = x := Nat.div_add_mod x 6
  have hy_eq : 6 * (y / 6) + y % 6 = y := Nat.div_add_mod y 6
  have hz_eq : 6 * (z / 6) + z % 6 = z := Nat.div_add_mod z 6
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hmod : (x % 6 + z % 6 + 1) % 6 = (2 * (y % 6)) % 6 := by omega
    exact digit03_no_plus_one _ hdxF _ hdyF _ hdzF hmod
  · have hlin : 6 * (x / 6 + z / 6) + (x % 6 + z % 6) = 6 * (2 * (y / 6)) + (2 * (y % 6) + 1) := by
      linarith
    have hmod : (x % 6 + z % 6) % 6 = (2 * (y % 6) + 1) % 6 := by
      have h := congrArg (· % 6) hlin
      simpa [Nat.add_mod, Nat.mul_mod] using h
    exact digit03_no_minus_one _ hdxF _ hdyF _ hdzF hmod

/-- **Repaired witness for Remark 1.3**: $\mathcal{K}(\{0, 3\}, 6)$ is `3`-free even though
`{0, 3}` is not `3`-free modulo `6`. -/
theorem isAPFree_kempnerSet_zero_three_six :
    IsAPFree 3 (kempnerSet ({0, 3} : Set ℕ) 6) := by
  rw [isAPFree_three_iff_threeAPFree]
  intro x hx y hy z hz heq
  have hxz : x + z = 2 * y := by omega
  change x ∈ kempnerSet digitSet03 6 at hx
  change y ∈ kempnerSet digitSet03 6 at hy
  change z ∈ kempnerSet digitSet03 6 at hz
  have h0 : 0 ∈ digitSet03 := by simp [digitSet03]
  induction hN : x + y + z using Nat.strong_induction_on generalizing x y z with
  | ind N ih =>
    have hxp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt x (by decide)) h0).mp
      ((Nat.div_add_mod x 6).symm ▸ hx)
    have hyp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt y (by decide)) h0).mp
      ((Nat.div_add_mod y 6).symm ▸ hy)
    have hzp := (mul_add_mem_kempnerSet_iff (by decide) (Nat.mod_lt z (by decide)) h0).mp
      ((Nat.div_add_mod z 6).symm ▸ hz)
    have hdxF : x % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hxp.2
    have hdyF : y % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hyp.2
    have hdzF : z % 6 ∈ ({0, 3} : Finset ℕ) := mem_digitSet03_iff.mp hzp.2
    have hx_eq : 6 * (x / 6) + x % 6 = x := Nat.div_add_mod x 6
    have hy_eq : 6 * (y / 6) + y % 6 = y := Nat.div_add_mod y 6
    have hz_eq : 6 * (z / 6) + z % 6 = z := Nat.div_add_mod z 6
    have hmod : (x % 6 + z % 6) % 6 = (2 * (y % 6)) % 6 := by omega
    obtain ⟨hn1, hn2⟩ := digit03_no_unit_carry (x / 6) (y / 6) (z / 6) hxp.1 hyp.1 hzp.1
    rcases digit03_step_zero _ hdxF _ hdyF _ hdzF hmod with ⟨hd1, hd2, hsumd⟩ | hplus | hminus
    · by_cases hzero : x / 6 + y / 6 + z / 6 = 0
      · omega
      · have hlt : x / 6 + y / 6 + z / 6 < N := by omega
        have hxy' : x / 6 = y / 6 :=
          ih (x / 6 + y / 6 + z / 6) hlt (x := x / 6) (y := y / 6) (z := z / 6)
            (by omega : x / 6 + z / 6 = y / 6 + y / 6)
            (by omega : x / 6 + z / 6 = 2 * (y / 6)) hxp.1 hyp.1 hzp.1 rfl
        omega
    · exact absurd (by omega : x / 6 + z / 6 + 1 = 2 * (y / 6)) hn1
    · exact absurd (by omega : 2 * (y / 6) + 1 = x / 6 + z / 6) hn2

/-- **Remark 1.3 (existential statement)**: There exist `k`, `b ≥ 3`, and `S ⊂ [0, b - 1]`
with `0 ∈ S` such that $\mathcal{K}(S, b)$ is `k`-free even though `S` is not `k`-free modulo
`b`. -/
theorem exists_isAPFree_kempnerSet_not_isAPModFree :
    ∃ (k b : ℕ) (S : Set ℕ),
      3 ≤ b ∧ S ⊂ Set.Iio b ∧ 0 ∈ S ∧
        IsAPFree k (kempnerSet S b) ∧ ¬ IsAPModFree k b S := by
  refine ⟨3, 6, {0, 3}, by decide, ?_, by simp,
    isAPFree_kempnerSet_zero_three_six, not_isAPModFree_zero_three_six⟩
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  · have h1 : (1 : ℕ) ∈ ({0, 3} : Set ℕ) := hsub (by simp)
    simp at h1

end Remark1_3

section BranchExtensions

/-- Every element `t ∈ branchExtensions k b S` produces an extended set `insert t S` that is
`k`-free modulo `b` (Section 3). -/
theorem isAPModFree_insert_of_mem_branchExtensions {k b t : ℕ} {S : Finset ℕ}
    (ht : t ∈ branchExtensions k b S) :
    IsAPModFree k b ((insert t S : Finset ℕ) : Set ℕ) :=
  (mem_branchExtensions_iff.mp ht).2.2

end BranchExtensions

end Papers.arxiv_2203_06045
