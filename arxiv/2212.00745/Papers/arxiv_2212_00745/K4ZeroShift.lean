module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00745.K4Assign

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Shift Cross-Block Separation for `(A, B, ε)` Assignments

Basis distinctness and zero-shift (`ε = 0`) cross-block rank-sum avoidance across all ten pairs of
block types I–IV from Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with small
parts* (`arXiv:2212.00745`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_00745.mem_range_ab_ne_half_N`, `Papers.arxiv_2212_00745.a_inj`,
  `Papers.arxiv_2212_00745.b_inj`, `Papers.arxiv_2212_00745.a_ne_b`
* `Papers.arxiv_2212_00745.abEpsRanks_cross_notMem_zero`
* `Papers.arxiv_2212_00745.abEpsRanks_cross_ne_half_N_zero_III_IV`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Zero-shift Claim (`ε = 0`, Cases 1–10, L1048–1348) and Type III/IV `N / 2` avoidance
    (L1395–1418) — `Papers.arxiv_2212_00745.abEpsRanks_cross_notMem_zero`,
    `Papers.arxiv_2212_00745.abEpsRanks_cross_ne_half_N_zero_III_IV`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section BasisSeparation

private lemma unique_idx_coeff_zero_contradiction {M K : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i)
    (idx : Fin K → Fin M) (x : Fin K → ℝ)
    (hx : ∀ m, x m = a (idx m) ∨ x m = b (idx m))
    (c : Fin K → ℚ) (β : ℚ)
    (heq : (∑ m : Fin K, (c m : ℝ) * x m) + (β : ℝ) * N = 0)
    {k₀ : Fin K} (hc₀ : c k₀ ≠ 0) (huniq : ∀ m : Fin K, idx m = idx k₀ → m = k₀) :
    False := by
  classical
  let δ : Fin K → ℚ := fun m ↦ if x m = a (idx m) then 1 else -1
  let γ : Fin K → ℚ := fun m ↦ if x m = a (idx m) then 0 else 1
  have hδ_ne : ∀ m, δ m ≠ 0 := fun m ↦ by dsimp [δ]; split_ifs <;> norm_num
  have hx_eq : ∀ m, x m = (δ m : ℝ) * a (idx m) + (γ m : ℝ) * N := fun m ↦ by
    dsimp [δ, γ]
    split_ifs with h
    · simp [h]
    · have hbm := (hx m).resolve_left h
      rw [hbm, hb (idx m)]
      push_cast; ring
  let g : Fin (M + 1) → ℚ :=
    Fin.cons (β + ∑ m : Fin K, c m * γ m)
      fun k : Fin M ↦ ∑ m : Fin K, if idx m = k then c m * δ m else 0
  have hg_sum : ∑ t : Fin (M + 1), g t • (Fin.cons N a : Fin (M + 1) → ℝ) t = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [g, Fin.cons_zero, Fin.cons_succ, Rat.smul_def]
    have h1 : ((β + ∑ m : Fin K, c m * γ m : ℚ) : ℝ) * N =
        (β : ℝ) * N + ∑ m : Fin K, (c m : ℝ) * ((γ m : ℝ) * N) := by
      push_cast; rw [add_mul, Finset.sum_mul]
      exact congrArg ((β : ℝ) * N + ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
    have h2 : ∑ k : Fin M,
        ((∑ m : Fin K, if idx m = k then c m * δ m else 0 : ℚ) : ℝ) * a k =
        ∑ m : Fin K, (c m : ℝ) * ((δ m : ℝ) * a (idx m)) := by
      have hcast : ∀ k : Fin M,
          ((∑ m : Fin K, if idx m = k then c m * δ m else 0 : ℚ) : ℝ) * a k =
            ∑ m : Fin K, if idx m = k then (c m : ℝ) * ((δ m : ℝ) * a k) else 0 := by
        intro k; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs
        · push_cast; ring
        · simp
      simp_rw [hcast]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by simp
    rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
    calc
      (β : ℝ) * N + ∑ m : Fin K,
          ((c m : ℝ) * ((γ m : ℝ) * N) + (c m : ℝ) * ((δ m : ℝ) * a (idx m)))
        = (∑ m : Fin K, (c m : ℝ) * x m) + (β : ℝ) * N := by
          rw [add_comm ((β : ℝ) * N)]
          exact congrArg (· + (β : ℝ) * N)
            (Finset.sum_congr rfl fun m _ ↦ by rw [hx_eq m]; ring)
      _ = 0 := heq
  have hg0 := Fintype.linearIndependent_iff.mp hli g hg_sum (Fin.succ (idx k₀))
  simp only [g, Fin.cons_succ] at hg0
  have hsingle : (∑ m : Fin K, if idx m = idx k₀ then c m * δ m else 0) = c k₀ * δ k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro m _ hm
      simp [mt (huniq m) hm]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk
  rw [hsingle] at hg0
  exact mul_ne_zero hc₀ (hδ_ne k₀) hg0

private lemma exists_mem_symmDiff_ne {α : Type*} {S₁ S₂ : Finset α}
    (hcard : S₁.card = S₂.card) (hne : S₁ ≠ S₂) :
    ∃ x ∈ S₁, ∃ y ∈ S₂, x ∉ S₂ ∧ y ∉ S₁ ∧ x ≠ y := by
  have h1 : ¬ S₁ ⊆ S₂ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have h2 : ¬ S₂ ⊆ S₁ := fun h ↦ hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp h1
  obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp h2
  exact ⟨x, hx1, y, hy2, hx2, hy1, fun hxy ↦ hx2 (hxy ▸ hy2)⟩

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, no element of
`Set.range a ∪ Set.range b` equals `N / 2`. -/
theorem mem_range_ab_ne_half_N {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    c ≠ N / 2 := by
  intro heq
  have hev : Even (∑ _ : Fin 1, (1 : ℤ)) :=
    sum_int_coeff_even_of_linearIndependent_pairSum hli hb ![1] ![c]
      (fun m ↦ by fin_cases m; exact hc) (-1 / 2)
      (by simp only [Fin.sum_univ_one]; norm_num; linarith)
  simp at hev

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}`, the sequence `a` is injective. -/
theorem a_inj {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) : Function.Injective a := by
  intro i j hij
  by_contra hne
  exact unique_idx_coeff_zero_contradiction hli hb ![i, j] ![a i, a j]
    (fun m ↦ by fin_cases m <;> exact Or.inl rfl) ![1, -1] 0
    (by simp only [Fin.sum_univ_two]; norm_num; linarith)
    (k₀ := 0) (by decide) fun m hm ↦ by fin_cases m <;> simp_all

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, the sequence `b`
is injective. -/
theorem b_inj {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) : Function.Injective b := by
  intro i j hij
  have haij : a i = a j := by linarith [hb i, hb j]
  exact a_inj hli hb haij

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, `a i ≠ b j` for
all `i, j : Fin M`. -/
theorem a_ne_b {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) (i j : Fin M) : a i ≠ b j := by
  intro heq
  by_cases hij : i = j
  · subst hij
    exact mem_range_ab_ne_half_N hli hb (Or.inl ⟨i, rfl⟩) (by linarith [hb i])
  · exact unique_idx_coeff_zero_contradiction hli hb ![i, j] ![a i, b j]
      (fun m ↦ by fin_cases m <;> simp) ![1, -1] 0
      (by simp only [Fin.sum_univ_two]; norm_num; linarith)
      (k₀ := 0) (by decide) fun m hm ↦ by fin_cases m <;> simp_all

end BasisSeparation

section ZeroShiftClaim

private lemma mem_range_union_pair {M : ℕ} {a b : Fin M → ℝ} {k : Fin M} {c : ℝ}
    (hc : c = a k ∨ c = b k) : c ∈ Set.range a ∪ Set.range b := by
  rcases hc with rfl | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

private lemma exists_idx_pair_of_mem_range_union {M : ℕ} {a b : Fin M → ℝ} {c : ℝ}
    (hc : c ∈ Set.range a ∪ Set.range b) :
    ∃ t : Fin M, c = a t ∨ c = b t := by
  rcases hc with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, Or.inl rfl⟩
  · exact ⟨t, Or.inr rfl⟩

private lemma typeI_II_rep_odd {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) {p : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p ∨ IsAbEpsTypeII p) (u : Fin 4) :
    ∃ (S : ℕ) (α : Fin S → ℤ) (x : Fin S → ℝ),
      (∀ m, x m ∈ Set.range a ∪ Set.range b) ∧
      Odd (∑ m, α m) ∧
      2 * abEpsRanks N a b 0 (p, u) = ∑ m, (α m : ℝ) * x m := by
  rcases hp with hp1 | hp2
  · obtain ⟨i, side, hform⟩ := abEpsRanks_of_typeI hp1 N a b 0
    refine ⟨1, ![1], ![if side then a i else b i], fun m ↦ ?_, ?_, ?_⟩
    · fin_cases m; refine mem_range_union_pair (k := i) ?_; cases side <;> simp
    · simp
    · simp [hform u]; ring
  · obtain ⟨i, j, k, -, -, -, -, hform⟩ := abEpsRanks_of_typeII hp2 hb 0
    obtain ⟨ci, hci, cj, hcj, ck, hck, hu⟩ := hform u
    refine ⟨3, ![1, 1, -1], ![ci, cj, ck], fun m ↦ ?_, ?_, ?_⟩
    · fin_cases m
      · exact mem_range_union_pair hci
      · exact mem_range_union_pair hcj
      · exact mem_range_union_pair hck
    · simp only [Fin.sum_univ_three]; decide
    · simp only [Fin.sum_univ_three, hu]; norm_num; ring

private lemma typeIII_IV_rep_even {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hb : ∀ i, b i = N - a i) {q : Fin (abEpsSize M)}
    (hq : IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q) (v : Fin 4) :
    ∃ (S : ℕ) (α : Fin S → ℤ) (x : Fin S → ℝ) (β : ℚ),
      (∀ m, x m ∈ Set.range a ∪ Set.range b) ∧
      Even (∑ m, α m) ∧
      2 * abEpsRanks N a b 0 (q, v) = (∑ m, (α m : ℝ) * x m) + (β : ℝ) * N := by
  rcases hq with hq3 | hq4
  · refine ⟨0, Fin.elim0, Fin.elim0, 1 / 2, fun m ↦ Fin.elim0 m, by simp, ?_⟩
    rw [abEpsRanks_of_typeIII hq3 N a b 0 v]
    push_cast; simp; ring
  · obtain ⟨i, j, -, -, hform⟩ := abEpsRanks_of_typeIV hq4 hb 0
    obtain ⟨ci, hci, cj, hcj, hv⟩ := hform v
    refine ⟨2, ![1, 1], ![ci, cj], -1 / 2, fun m ↦ ?_, ?_, ?_⟩
    · fin_cases m
      · exact mem_range_union_pair hci
      · exact mem_range_union_pair hcj
    · simp only [Fin.sum_univ_two]; exact ⟨1, by decide⟩
    · simp only [Fin.sum_univ_two, hv]; push_cast; simp; ring

private lemma cross_notMem_zero_typeI_II_vs_III_IV {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p ∨ IsAbEpsTypeII p) (hq : IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨S₁, α₁, x₁, hx₁, hodd, hp_eq⟩ := typeI_II_rep_odd hb hp u
  obtain ⟨S₂, α₂, x₂, β, hx₂, heven, hq_eq⟩ := typeIII_IV_rep_even hb hq v
  let α : Fin (S₁ + S₂ + 1) → ℤ := Fin.addCases (Fin.addCases α₁ α₂) fun _ ↦ -2
  let x : Fin (S₁ + S₂ + 1) → ℝ := Fin.addCases (Fin.addCases x₁ x₂) fun _ ↦ c
  have hx : ∀ m, x m ∈ Set.range a ∪ Set.range b := fun m ↦ by
    dsimp only [x]
    refine Fin.addCases (motive := fun k ↦
      Fin.addCases (Fin.addCases x₁ x₂) (fun _ ↦ c) k ∈ Set.range a ∪ Set.range b)
      (fun j ↦ by
        simp only [Fin.addCases_left]
        exact Fin.addCases (motive := fun t ↦
          Fin.addCases x₁ x₂ t ∈ Set.range a ∪ Set.range b)
          (fun i ↦ by simp only [Fin.addCases_left]; exact hx₁ i)
          (fun i ↦ by simp only [Fin.addCases_right]; exact hx₂ i) j)
      (fun _ ↦ by simp only [Fin.addCases_right]; exact hc) m
  have hsum_eq : (∑ m, (α m : ℝ) * x m) + (β : ℝ) * N = 0 := by
    simp only [α, x, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one]
    push_cast
    linarith
  have hev_all : Even (∑ m, α m) :=
    sum_int_coeff_even_of_linearIndependent_pairSum hli hb α x hx β hsum_eq
  have hsum_α : ∑ m, α m = (∑ i, α₁ i) + (∑ j, α₂ j) + (-2) := by
    simp only [α, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one]
  rcases hodd with ⟨k₁, hk₁⟩
  rcases heven with ⟨k₂, hk₂⟩
  rcases hev_all with ⟨k, hk⟩
  omega

private lemma cross_notMem_zero_I_I {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p) (hq : IsAbEpsTypeI q) (hpq : p ≠ q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨t, ht⟩ := exists_idx_pair_of_mem_range_union hc
  obtain ⟨i, j, sp, sq, hij, hpu, hqv⟩ := abEpsTypeI_ne_block_imp hp hq hpq N a b 0
  let ci : ℝ := if sp then a i else b i
  let dj : ℝ := if sq then a j else b j
  have hci : ci = a i ∨ ci = b i := by cases sp <;> simp [ci]
  have hdj : dj = a j ∨ dj = b j := by cases sq <;> simp [dj]
  have h2 : ci + dj = 2 * c := by
    have h1 := hpu u
    have h2' := hqv v
    dsimp only [ci, dj] at *
    linarith
  by_cases hije : i = j
  · have hspq : sp ≠ sq := hij hije
    have hN : ci + dj = N := by
      subst hije
      cases sp <;> cases sq <;> simp_all [ci, dj]
    exact mem_range_ab_ne_half_N hli hb hc (by linarith)
  · have hk_neq : i ≠ t ∨ j ≠ t := by
      by_cases hit : i = t
      · exact Or.inr fun hjt ↦ hije (hit.trans hjt.symm)
      · exact Or.inl hit
    rcases hk_neq with hit | hjt
    · exact unique_idx_coeff_zero_contradiction hli hb ![i, j, t] ![ci, dj, c]
        (fun m ↦ by fin_cases m <;> [exact hci; exact hdj; exact ht])
        ![1, 1, -2] 0 (by simp only [Fin.sum_univ_three]; norm_num; linarith)
        (k₀ := 0) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp at hm
          · rfl
          · exact absurd hm.symm hije
          · exact absurd hm.symm hit
    · exact unique_idx_coeff_zero_contradiction hli hb ![i, j, t] ![ci, dj, c]
        (fun m ↦ by fin_cases m <;> [exact hci; exact hdj; exact ht])
        ![1, 1, -2] 0 (by simp only [Fin.sum_univ_three]; norm_num; linarith)
        (k₀ := 1) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp at hm
          · exact absurd hm hije
          · rfl
          · exact absurd hm.symm hjt

private lemma cross_notMem_zero_I_II {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeI p) (hq : IsAbEpsTypeII q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨t, ht⟩ := exists_idx_pair_of_mem_range_union hc
  obtain ⟨i, side, hpu⟩ := abEpsRanks_of_typeI hp N a b 0
  obtain ⟨q₀, q₁, q₂, h01, h02, h12, hqset, hqv⟩ := abEpsRanks_of_typeII hq hb 0
  obtain ⟨d₀, hd₀, d₁, hd₁, d₂, hd₂, hv_eq⟩ := hqv v
  let ci : ℝ := if side then a i else b i
  have hci : ci = a i ∨ ci = b i := by cases side <;> simp [ci]
  have hcard : ({q₀, q₁, q₂} : Finset (Fin M)).card = 3 := by
    rw [← hqset]; exact card_abEpsTypeIISet hq
  have hsub : ¬ ({q₀, q₁, q₂} : Finset (Fin M)) ⊆ ({i, t} : Finset (Fin M)) := by
    intro hs
    have hle := Finset.card_le_card hs
    have hle2 : ({i, t} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ℓ, hℓq, hℓit⟩ := Finset.not_subset.mp hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓq hℓit
  have hsum : ci + d₀ + d₁ - d₂ - 2 * c = 0 := by
    have h1 := hpu u
    dsimp only [ci] at *
    linarith
  let idx : Fin 5 → Fin M := ![i, q₀, q₁, q₂, t]
  let x : Fin 5 → ℝ := ![ci, d₀, d₁, d₂, c]
  have hx : ∀ m, x m = a (idx m) ∨ x m = b (idx m) := fun m ↦ by
    fin_cases m <;> assumption
  rcases hℓq with rfl | rfl | rfl
  · exact unique_idx_coeff_zero_contradiction hli hb idx x hx ![1, 1, 1, -1, -2] 0
      (by simp only [x, Fin.sum_univ_five]; norm_num; linarith)
      (k₀ := 1) (by decide) fun m hm ↦ by
        fin_cases m <;> dsimp [idx] at hm
        · exact absurd hm.symm hℓit.1
        · rfl
        · exact absurd hm.symm h01
        · exact absurd hm.symm h02
        · exact absurd hm.symm hℓit.2
  · exact unique_idx_coeff_zero_contradiction hli hb idx x hx ![1, 1, 1, -1, -2] 0
      (by simp only [x, Fin.sum_univ_five]; norm_num; linarith)
      (k₀ := 2) (by decide) fun m hm ↦ by
        fin_cases m <;> dsimp [idx] at hm
        · exact absurd hm.symm hℓit.1
        · exact absurd hm h01
        · rfl
        · exact absurd hm.symm h12
        · exact absurd hm.symm hℓit.2
  · exact unique_idx_coeff_zero_contradiction hli hb idx x hx ![1, 1, 1, -1, -2] 0
      (by simp only [x, Fin.sum_univ_five]; norm_num; linarith)
      (k₀ := 3) (by decide) fun m hm ↦ by
        fin_cases m <;> dsimp [idx] at hm
        · exact absurd hm.symm hℓit.1
        · exact absurd hm h02
        · exact absurd hm h12
        · rfl
        · exact absurd hm.symm hℓit.2

private lemma cross_notMem_zero_II_II {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeII p) (hq : IsAbEpsTypeII q) (hpq : p ≠ q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨t, ht⟩ := exists_idx_pair_of_mem_range_union hc
  by_cases hS : abEpsTypeIISet p = abEpsTypeIISet q
  · rcases abEpsTypeII_cross_sum hp hq hpq hS hb u v with hN | ⟨i₁, i₂, s₁, s₂, k, hne, _, _,
        hs₁, hs₂, hsum⟩
    · exact mem_range_ab_ne_half_N hli hb hc (by linarith)
    · have hs₁_ne : (s₁ : ℚ) ≠ 0 := by rcases hs₁ with rfl | rfl <;> decide
      have hs₂_ne : (s₂ : ℚ) ≠ 0 := by rcases hs₂ with rfl | rfl <;> decide
      have h0 : (s₁ : ℝ) * a i₁ + (s₂ : ℝ) * a i₂ - 2 * c + (k : ℝ) * N = 0 := by linarith
      rcases ne_or_eq i₁ t with h1t | rfl
      · exact unique_idx_coeff_zero_contradiction hli hb ![i₁, i₂, t] ![a i₁, a i₂, c]
          (fun m ↦ by fin_cases m <;> [exact Or.inl rfl; exact Or.inl rfl; exact ht])
          ![(s₁ : ℚ), (s₂ : ℚ), -2] k
          (by simp only [Fin.sum_univ_three]; push_cast; norm_num; linarith)
          (k₀ := 0) hs₁_ne fun m hm ↦ by
            fin_cases m <;> simp_all [hne.symm]
      · have h2t : i₂ ≠ i₁ := hne.symm
        exact unique_idx_coeff_zero_contradiction hli hb ![i₁, i₂, i₁] ![a i₁, a i₂, c]
          (fun m ↦ by fin_cases m <;> [exact Or.inl rfl; exact Or.inl rfl; exact ht])
          ![(s₁ : ℚ), (s₂ : ℚ), -2] k
          (by simp only [Fin.sum_univ_three]; push_cast; norm_num; linarith)
          (k₀ := 1) hs₂_ne fun m hm ↦ by
            fin_cases m <;> simp_all
  · obtain ⟨p₀, p₁, p₂, hp01, hp02, hp12, hpset, hpu⟩ := abEpsRanks_of_typeII hp hb 0
    obtain ⟨q₀, q₁, q₂, hq01, hq02, hq12, hqset, hqv⟩ := abEpsRanks_of_typeII hq hb 0
    obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, hu_eq⟩ := hpu u
    obtain ⟨d₀, hd₀, d₁, hd₁, d₂, hd₂, hv_eq⟩ := hqv v
    have hcard : (abEpsTypeIISet p).card = (abEpsTypeIISet q).card := by
      rw [card_abEpsTypeIISet hp, card_abEpsTypeIISet hq]
    obtain ⟨x, hx1, y, hy2, hx2, hy1, hxy⟩ := exists_mem_symmDiff_ne hcard hS
    let idx : Fin 7 → Fin M := ![p₀, p₁, p₂, q₀, q₁, q₂, t]
    let xv : Fin 7 → ℝ := ![c₀, c₁, c₂, d₀, d₁, d₂, c]
    have hxv : ∀ m, xv m = a (idx m) ∨ xv m = b (idx m) := fun m ↦ by
      fin_cases m <;> assumption
    have h0 : c₀ + c₁ - c₂ + d₀ + d₁ - d₂ - 2 * c = 0 := by linarith
    have hsum_eq : (∑ m : Fin 7, ((![1, 1, -1, 1, 1, -1, -2] : Fin 7 → ℚ) m : ℝ) * xv m) +
        ((0 : ℚ) : ℝ) * N = 0 := by
      simp only [xv, Fin.sum_univ_seven]
      norm_num
      linarith
    rw [hpset] at hx1 hy1
    rw [hqset] at hx2 hy2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1 hx2 hy1 hy2
    by_cases hxt : x = t
    · have hyt : y ≠ t := fun h ↦ hxy (hxt.trans h.symm)
      rcases hy2 with rfl | rfl | rfl
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 3) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · exact absurd hm.symm hy1.1
            · exact absurd hm.symm hy1.2.1
            · exact absurd hm.symm hy1.2.2
            · rfl
            · exact absurd hm.symm hq01
            · exact absurd hm.symm hq02
            · exact absurd hm.symm hyt
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 4) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · exact absurd hm.symm hy1.1
            · exact absurd hm.symm hy1.2.1
            · exact absurd hm.symm hy1.2.2
            · exact absurd hm hq01
            · rfl
            · exact absurd hm.symm hq12
            · exact absurd hm.symm hyt
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 5) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · exact absurd hm.symm hy1.1
            · exact absurd hm.symm hy1.2.1
            · exact absurd hm.symm hy1.2.2
            · exact absurd hm hq02
            · exact absurd hm hq12
            · rfl
            · exact absurd hm.symm hyt
    · rcases hx1 with rfl | rfl | rfl
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 0) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · rfl
            · exact absurd hm.symm hp01
            · exact absurd hm.symm hp02
            · exact absurd hm.symm hx2.1
            · exact absurd hm.symm hx2.2.1
            · exact absurd hm.symm hx2.2.2
            · exact absurd hm.symm hxt
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 1) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · exact absurd hm hp01
            · rfl
            · exact absurd hm.symm hp12
            · exact absurd hm.symm hx2.1
            · exact absurd hm.symm hx2.2.1
            · exact absurd hm.symm hx2.2.2
            · exact absurd hm.symm hxt
      · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, -1, 1, 1, -1, -2] 0
          hsum_eq (k₀ := 2) (by decide) fun m hm ↦ by
            fin_cases m <;> dsimp [idx] at hm
            · exact absurd hm hp02
            · exact absurd hm hp12
            · rfl
            · exact absurd hm.symm hx2.1
            · exact absurd hm.symm hx2.2.1
            · exact absurd hm.symm hx2.2.2
            · exact absurd hm.symm hxt

private lemma cross_notMem_zero_III_IV {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeIII p) (hq : IsAbEpsTypeIV q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨t, ht⟩ := exists_idx_pair_of_mem_range_union hc
  have hpu := abEpsRanks_of_typeIII hp N a b 0 u
  obtain ⟨i, j, hij, -, hqv⟩ := abEpsRanks_of_typeIV hq hb 0
  obtain ⟨ci, hci, cj, hcj, hv_eq⟩ := hqv v
  have hsum : ci + cj - 2 * c = 0 := by linarith
  have hk_neq : i ≠ t ∨ j ≠ t := by
    by_cases hit : i = t
    · exact Or.inr fun hjt ↦ hij (hit.trans hjt.symm)
    · exact Or.inl hit
  rcases hk_neq with hit | hjt
  · exact unique_idx_coeff_zero_contradiction hli hb ![i, j, t] ![ci, cj, c]
      (fun m ↦ by fin_cases m <;> [exact hci; exact hcj; exact ht])
      ![1, 1, -2] 0 (by simp only [Fin.sum_univ_three]; norm_num; linarith)
      (k₀ := 0) (by decide) fun m hm ↦ by
        fin_cases m <;> dsimp at hm
        · rfl
        · exact absurd hm.symm hij
        · exact absurd hm.symm hit
  · exact unique_idx_coeff_zero_contradiction hli hb ![i, j, t] ![ci, cj, c]
      (fun m ↦ by fin_cases m <;> [exact hci; exact hcj; exact ht])
      ![1, 1, -2] 0 (by simp only [Fin.sum_univ_three]; norm_num; linarith)
      (k₀ := 1) (by decide) fun m hm ↦ by
        fin_cases m <;> dsimp at hm
        · exact absurd hm hij
        · rfl
        · exact absurd hm.symm hjt

private lemma cross_notMem_zero_IV_IV {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)}
    (hp : IsAbEpsTypeIV p) (hq : IsAbEpsTypeIV q) (hpq : p ≠ q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  intro heq
  obtain ⟨t, ht⟩ := exists_idx_pair_of_mem_range_union hc
  obtain ⟨p₀, p₁, hp01, hpset, hpu⟩ := abEpsRanks_of_typeIV hp hb 0
  obtain ⟨q₀, q₁, hq01, hqset, hqv⟩ := abEpsRanks_of_typeIV hq hb 0
  obtain ⟨c₀, hc₀, c₁, hc₁, hu_eq⟩ := hpu u
  obtain ⟨d₀, hd₀, d₁, hd₁, hv_eq⟩ := hqv v
  have hS : abEpsTypeIVSet p ≠ abEpsTypeIVSet q := abEpsTypeIV_ne_imp hp hq hpq
  have hcard : (abEpsTypeIVSet p).card = (abEpsTypeIVSet q).card := by
    rw [card_abEpsTypeIVSet hp, card_abEpsTypeIVSet hq]
  obtain ⟨x, hx1, y, hy2, hx2, hy1, hxy⟩ := exists_mem_symmDiff_ne hcard hS
  let idx : Fin 5 → Fin M := ![p₀, p₁, q₀, q₁, t]
  let xv : Fin 5 → ℝ := ![c₀, c₁, d₀, d₁, c]
  have hxv : ∀ m, xv m = a (idx m) ∨ xv m = b (idx m) := fun m ↦ by
    fin_cases m <;> assumption
  have hsum_eq : (∑ m : Fin 5, ((![1, 1, 1, 1, -2] : Fin 5 → ℚ) m : ℝ) * xv m) +
      ((-1 : ℚ) : ℝ) * N = 0 := by
    simp only [xv, Fin.sum_univ_five]
    norm_num
    linarith
  rw [hpset] at hx1 hy1
  rw [hqset] at hx2 hy2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1 hx2 hy1 hy2
  by_cases hxt : x = t
  · have hyt : y ≠ t := fun h ↦ hxy (hxt.trans h.symm)
    rcases hy2 with rfl | rfl
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1, -2] (-1)
        hsum_eq (k₀ := 2) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · exact absurd hm.symm hy1.1
          · exact absurd hm.symm hy1.2
          · rfl
          · exact absurd hm.symm hq01
          · exact absurd hm.symm hyt
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1, -2] (-1)
        hsum_eq (k₀ := 3) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · exact absurd hm.symm hy1.1
          · exact absurd hm.symm hy1.2
          · exact absurd hm hq01
          · rfl
          · exact absurd hm.symm hyt
  · rcases hx1 with rfl | rfl
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1, -2] (-1)
        hsum_eq (k₀ := 0) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · rfl
          · exact absurd hm.symm hp01
          · exact absurd hm.symm hx2.1
          · exact absurd hm.symm hx2.2
          · exact absurd hm.symm hxt
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1, -2] (-1)
        hsum_eq (k₀ := 1) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · exact absurd hm hp01
          · rfl
          · exact absurd hm.symm hx2.1
          · exact absurd hm.symm hx2.2
          · exact absurd hm.symm hxt

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, no cross-block
pair sum of `abEpsRanks` at `ε = 0` lies in `Set.range a ∪ Set.range b`. -/
theorem abEpsRanks_cross_notMem_zero {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)} (hpq : p ≠ q)
    (u v : Fin 4) {c : ℝ} (hc : c ∈ Set.range a ∪ Set.range b) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ c := by
  rcases abEpsBlock_cases p with hp | hp | hp | hp <;>
    rcases abEpsBlock_cases q with hq | hq | hq | hq
  · exact cross_notMem_zero_I_I hli hb hp hq hpq u v hc
  · exact cross_notMem_zero_I_II hli hb hp hq u v hc
  · exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inl hp) (Or.inl hq) u v hc
  · exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inl hp) (Or.inr hq) u v hc
  · rw [add_comm]; exact cross_notMem_zero_I_II hli hb hq hp v u hc
  · exact cross_notMem_zero_II_II hli hb hp hq hpq u v hc
  · exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inr hp) (Or.inl hq) u v hc
  · exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inr hp) (Or.inr hq) u v hc
  · rw [add_comm]
    exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inl hq) (Or.inl hp) v u hc
  · rw [add_comm]
    exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inr hq) (Or.inl hp) v u hc
  · exact absurd (abEpsTypeIII_unique hp hq) hpq
  · exact cross_notMem_zero_III_IV hli hb hp hq u v hc
  · rw [add_comm]
    exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inl hq) (Or.inr hp) v u hc
  · rw [add_comm]
    exact cross_notMem_zero_typeI_II_vs_III_IV hli hb (Or.inr hq) (Or.inr hp) v u hc
  · rw [add_comm]; exact cross_notMem_zero_III_IV hli hb hq hp v u hc
  · exact cross_notMem_zero_IV_IV hli hb hp hq hpq u v hc

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, no cross-block
pair sum between distinct Type III or Type IV blocks at `ε = 0` equals `N / 2`. -/
theorem abEpsRanks_cross_ne_half_N_zero_III_IV {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {p q : Fin (abEpsSize M)} (hpq : p ≠ q)
    (hp : IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p) (hq : IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q)
    (u v : Fin 4) :
    abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ≠ N / 2 := by
  have aux_III_IV : ∀ {r s : Fin (abEpsSize M)}, IsAbEpsTypeIII r → IsAbEpsTypeIV s →
      ∀ x y : Fin 4, abEpsRanks N a b 0 (r, x) + abEpsRanks N a b 0 (s, y) ≠ N / 2 := by
    intro r s hr hs x y heq
    have hrx := abEpsRanks_of_typeIII hr N a b 0 x
    obtain ⟨i, j, hij, -, hsy⟩ := abEpsRanks_of_typeIV hs hb 0
    obtain ⟨ci, hci, cj, hcj, hy_eq⟩ := hsy y
    exact unique_idx_coeff_zero_contradiction hli hb ![i, j] ![ci, cj]
      (fun m ↦ by fin_cases m <;> [exact hci; exact hcj]) ![1, 1] (-1)
      (by simp only [Fin.sum_univ_two]; norm_num; linarith)
      (k₀ := 0) (by decide) fun m hm ↦ by fin_cases m <;> simp_all [hij.symm]
  rcases hp with hp3 | hp4 <;> rcases hq with hq3 | hq4
  · exact absurd (abEpsTypeIII_unique hp3 hq3) hpq
  · exact aux_III_IV hp3 hq4 u v
  · rw [add_comm]; exact aux_III_IV hq3 hp4 v u
  · intro heq
    obtain ⟨p₀, p₁, hp01, hpset, hpu⟩ := abEpsRanks_of_typeIV hp4 hb 0
    obtain ⟨q₀, q₁, -, hqset, hqv⟩ := abEpsRanks_of_typeIV hq4 hb 0
    obtain ⟨c₀, hc₀, c₁, hc₁, hu_eq⟩ := hpu u
    obtain ⟨d₀, hd₀, d₁, hd₁, hv_eq⟩ := hqv v
    have hS : abEpsTypeIVSet p ≠ abEpsTypeIVSet q := abEpsTypeIV_ne_imp hp4 hq4 hpq
    have hcard : (abEpsTypeIVSet p).card = (abEpsTypeIVSet q).card := by
      rw [card_abEpsTypeIVSet hp4, card_abEpsTypeIVSet hq4]
    obtain ⟨x, hx1, _, _, hx2, _, _⟩ := exists_mem_symmDiff_ne hcard hS
    rw [hpset] at hx1
    rw [hqset] at hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx1 hx2
    let idx : Fin 4 → Fin M := ![p₀, p₁, q₀, q₁]
    let xv : Fin 4 → ℝ := ![c₀, c₁, d₀, d₁]
    have hxv : ∀ m, xv m = a (idx m) ∨ xv m = b (idx m) := fun m ↦ by
      fin_cases m <;> assumption
    have hsum_eq : (∑ m : Fin 4, ((![1, 1, 1, 1] : Fin 4 → ℚ) m : ℝ) * xv m) +
        ((-2 : ℚ) : ℝ) * N = 0 := by
      simp only [xv, Fin.sum_univ_four]
      norm_num
      linarith
    rcases hx1 with rfl | rfl
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1] (-2)
        hsum_eq (k₀ := 0) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · rfl
          · exact absurd hm.symm hp01
          · exact absurd hm.symm hx2.1
          · exact absurd hm.symm hx2.2
    · exact unique_idx_coeff_zero_contradiction hli hb idx xv hxv ![1, 1, 1, 1] (-2)
        hsum_eq (k₀ := 1) (by decide) fun m hm ↦ by
          fin_cases m <;> dsimp [idx] at hm
          · exact absurd hm hp01
          · rfl
          · exact absurd hm.symm hx2.1
          · exact absurd hm.symm hx2.2

end ZeroShiftClaim

end Papers.arxiv_2212_00745
