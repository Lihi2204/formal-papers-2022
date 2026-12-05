module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sneh Lata, Sushant Pokhriyal, Dinesh Singh,
   "Invariant subspaces of powers of some unicellular operators", arXiv:2205.00252 (v1),
   https://arxiv.org/abs/2205.00252. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00252.InfiniteDimPowers

/-!
# Infinite-Dimensional Invariant Subspaces of $(T^\dagger)^3$ and Joint Powers

This module completes Section 3 (Theorems 3.11–3.12) of `arXiv:2205.00252v1` under standard Lean
axioms for forward weighted shifts $T$ with Yadav–Chatterjee weights
(`IsYadavChatterjeeWeight`) or Nikolskii weights (`IsNikolskiiWeight`).

## Main declarations

- `Papers.arxiv_2205_00252.infDim_invt_adjoint_cube_iff`: sharp repaired `iff` classification
  corresponding to Theorem 3.11 for proper infinite-dimensional closed subspaces invariant under
  $(T^\dagger)^3$ and the three modulo-$3$ residue projections `residueProj e 3 r` ($r < 3$), with
  heights $n, m \in \mathbb{N} \cup \{\infty\}$ (`WithTop ℕ`).
- `Papers.arxiv_2205_00252.donoghue_adjoint_cube_counterexample`: explicit counterexample on
  Donoghue's shift showing that unguarded Theorem 3.11 fails without residue-projection
  invariance.
- `Papers.arxiv_2205_00252.eq_top_of_infDim_joint_invt_adjoint_sq_cube`: unconditional proof
  (with no residue-projection hypothesis) that every infinite-dimensional closed subspace jointly
  invariant under both $(T^\dagger)^2$ and $(T^\dagger)^3$ equals $\top$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2205.00252v1, Section 3, lines 1012–1031):
- Theorem 3.11 (`\label{thm 3.11}`, lines 1012–1022): `infDim_invt_adjoint_cube_iff`,
  `donoghue_adjoint_cube_counterexample`.
- Theorem 3.12 (`\label{thm 3.12}`, lines 1026–1031):
  `eq_top_of_infDim_joint_invt_adjoint_sq_cube`.

## Formalization Notes

In `main.tex` (arXiv:2205.00252v1), Theorem 3.11 omits invariance of
$M$ under the three modulo-$3$ coordinate projections `residueProj e 3 r` ($r < 3$). On Donoghue's
shift $w_n = 2^{-n}$ (which satisfies both (3.1) and (3.4)), the closed span of
$\{w_{3i} e_{3i} + e_{3i+1} : i \in \mathbb{N}\}$ is nonzero, proper, infinite-dimensional, and
$(T^\dagger)^3$-invariant, yet contains no basis vector $e_k$
(`donoghue_adjoint_cube_counterexample`). Adding `residueProj` invariance repairs Theorem 3.11 to a
sharp `iff`. Theorem 3.12 holds unconditionally (`eq_top_of_infDim_joint_invt_adjoint_sq_cube`).
-/

public section

namespace Papers.arxiv_2205_00252

open scoped InnerProductSpace InnerProduct BigOperators

/-! ### 1. Repaired Classification of $(T^\dagger)^3$-Invariant Subspaces (Theorem 3.11) -/

section AdjointCubeClassification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma finiteDimensional_closedBasisSpan_mod3_le (e : HilbertBasis ℕ ℂ H) (r n : ℕ) :
    FiniteDimensional ℂ
      (closedBasisSpan e {3 * i + r | (i : ℕ) (_ : i ≤ n)}) := by
  have hle : closedBasisSpan e {3 * i + r | (i : ℕ) (_ : i ≤ n)} ≤
      initialClosedSubspace e (3 * n + r) := by
    rw [← closedBasisSpan_eq_initialClosedSubspace e (3 * n + r)]
    apply closedBasisSpan_mono
    rintro _ ⟨i, hi, rfl⟩
    change 3 * i + r ≤ 3 * n + r; omega
  exact Submodule.finiteDimensional_of_le (show (closedBasisSpan e _).toSubmodule ≤
    initialSubspace e (3 * n + r) from fun x hx ↦
      (mem_initialClosedSubspace_iff e _ x).mp (hle hx))

private lemma infinite_mod3_set {r : ℕ} (hr : r < 3) :
    {i : ℕ | i % 3 = r}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
  refine ⟨3 * (n + 1) + r, ?_, by omega⟩
  change (3 * (n + 1) + r) % 3 = r
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma range_mul3_add_eq_mod {r : ℕ} (hr : r < 3) :
    (Set.range fun i : ℕ ↦ 3 * i + r) = {i : ℕ | i % 3 = r} := by
  ext k; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hk ↦ ⟨k / 3, by have := Nat.div_add_mod k 3; omega⟩⟩
  rintro ⟨i, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

omit [CompleteSpace H] in
private lemma mod3Span_of_withTop (e : HilbertBasis ℕ ℂ H) {r : ℕ} (hr : r < 3) :
    closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ ⊤)} =
      closedBasisSpan e {i : ℕ | i % 3 = r} := by
  congr 1; ext k; simp only [Set.mem_ofPred_eq, le_top]
  refine ⟨?_, fun hk ↦ ⟨k / 3, trivial, by have := Nat.div_add_mod k 3; omega⟩⟩
  rintro ⟨i, _, rfl⟩; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma invt_closedBasisSpan_three_forms {w : ℕ → ℝ} (hw : IsPosBoundedWeight w)
    (e : HilbertBasis ℕ ℂ H) {M : ClosedSubmodule ℂ H}
    (hform : (∃ t : ℕ, t < 3 ∧ M = closedBasisSpan e (Set.range fun i : ℕ ↦ 3 * i + t)) ∨
      (∃ (r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧ (n = ⊤ ∨ m = ⊤) ∧
        M = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)}) ∨
      (∃ (l r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧
          (l : WithTop ℕ) ≤ n ∧ (l : WithTop ℕ) ≤ m ∧ (n = ⊤ ∨ m = ⊤) ∧
        M = initialClosedSubspace e (3 * l + 2) ⊔
          closedBasisSpan e {3 * i + r | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ n)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ m)})) :
    M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
      (∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) x ∈ M) ∧
      ∀ r < 3, ∀ x ∈ M, residueProj e 3 r x ∈ M := by
  rcases hform with ⟨t, ht, rfl⟩ | ⟨r, s, n, m, hr, hs, hrs, hnm, rfl⟩ |
      ⟨l, r, s, n, m, hr, hs, hrs, hln, hlm, hnm, rfl⟩
  · rw [range_mul3_add_eq_mod ht]
    refine ⟨?_, not_finiteDimensional_closedBasisSpan_of_infinite e (infinite_mod3_set ht), ?_,
      fun r' hr' x hx ↦ residueProj_closedBasisSpan_mem e 3 r' _ hx⟩
    · refine closedBasisSpan_ne_top_of_exists_notMem e ⟨(t + 1) % 3, ?_⟩
      simp only [Set.mem_ofPred_eq]; omega
    · refine fun x hx ↦ adjoint_pow_mem_closedBasisSpan_of_invariant e hw ?_ hx
      intro k hk hk3; change k % 3 = t at hk; change (k - 3) % 3 = t; omega
  · let Sr : Set ℕ := {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)}
    let Ss : Set ℕ := {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)}
    rw [← closedBasisSpan_union]
    refine ⟨?_, ?_, ?_, fun r' hr' x hx ↦ residueProj_closedBasisSpan_mem e 3 r' _ hx⟩
    · let u : ℕ := 3 - (r + s)
      refine closedBasisSpan_ne_top_of_exists_notMem e ⟨u, ?_⟩
      rintro (⟨i, _, hi⟩ | ⟨i, _, hi⟩)
      · rw [show u = 3 - (r + s) from rfl] at hi; omega
      · rw [show u = 3 - (r + s) from rfl] at hi; omega
    · rcases hnm with rfl | rfl
      · refine not_finiteDimensional_closedBasisSpan_of_infinite e
          (Set.infinite_of_forall_exists_gt fun a ↦
            ⟨3 * (a + 1) + r, Or.inl ⟨a + 1, le_top, rfl⟩, by omega⟩)
      · refine not_finiteDimensional_closedBasisSpan_of_infinite e
          (Set.infinite_of_forall_exists_gt fun a ↦
            ⟨3 * (a + 1) + s, Or.inr ⟨a + 1, le_top, rfl⟩, by omega⟩)
    · have hstep : ∀ (q : ℕ) (hq : q < 3) (nq : WithTop ℕ) (k : ℕ),
          k ∈ {3 * i + q | (i : ℕ) (_ : (i : WithTop ℕ) ≤ nq)} → 3 ≤ k →
          k - 3 ∈ {3 * i + q | (i : ℕ) (_ : (i : WithTop ℕ) ≤ nq)} := by
        rintro q hq nq k ⟨i, hi, rfl⟩ hk3
        have hi1 : 1 ≤ i := by omega
        refine ⟨i - 1, le_trans (Nat.cast_le.mpr (by omega)) hi, ?_⟩
        rw [Nat.mul_sub]; omega
      refine fun x hx ↦ adjoint_pow_mem_closedBasisSpan_of_invariant e hw ?_ hx
      rintro k (hk | hk) hk3
      · exact Or.inl (hstep r hr n k hk hk3)
      · exact Or.inr (hstep s hs m k hk hk3)
  · let S0 : Set ℕ := {i : ℕ | i ≤ 3 * l + 2}
    let Sr : Set ℕ := {3 * i + r | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ n)}
    let Ss : Set ℕ := {3 * i + s | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ m)}
    have hM_eq : initialClosedSubspace e (3 * l + 2) ⊔ closedBasisSpan e Sr ⊔
        closedBasisSpan e Ss = closedBasisSpan e ((S0 ∪ Sr) ∪ Ss) := by
      rw [← closedBasisSpan_eq_initialClosedSubspace e (3 * l + 2),
        ← closedBasisSpan_union, ← closedBasisSpan_union]
    rw [hM_eq]
    refine ⟨?_, ?_, ?_, fun r' hr' x hx ↦ residueProj_closedBasisSpan_mem e 3 r' _ hx⟩
    · let u : ℕ := 3 - (r + s)
      refine closedBasisSpan_ne_top_of_exists_notMem e ⟨3 * (l + 1) + u, ?_⟩
      rintro ((hle | ⟨i, _, hi⟩) | ⟨i, _, hi⟩)
      · change 3 * (l + 1) + u ≤ 3 * l + 2 at hle
        rw [show u = 3 - (r + s) from rfl] at hle; omega
      · rw [show u = 3 - (r + s) from rfl] at hi; omega
      · rw [show u = 3 - (r + s) from rfl] at hi; omega
    · rcases hnm with rfl | rfl
      · refine not_finiteDimensional_closedBasisSpan_of_infinite e
          (Set.infinite_of_forall_exists_gt fun a ↦
            ⟨3 * (a + l + 1) + r,
              Or.inl (Or.inr ⟨a + l + 1, ⟨by omega, le_top⟩, rfl⟩), by omega⟩)
      · refine not_finiteDimensional_closedBasisSpan_of_infinite e
          (Set.infinite_of_forall_exists_gt fun a ↦
            ⟨3 * (a + l + 1) + s,
              Or.inr ⟨a + l + 1, ⟨by omega, le_top⟩, rfl⟩, by omega⟩)
    · have hstep : ∀ (q : ℕ) (hq : q < 3) (nq : WithTop ℕ) (k : ℕ),
          k ∈ {3 * i + q | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ nq)} → 3 ≤ k →
          k - 3 ∈ S0 ∨
            ∃ j, ∃ (_ : l + 1 ≤ j ∧ (j : WithTop ℕ) ≤ nq), 3 * j + q = k - 3 := by
        rintro q hq nq k ⟨i, ⟨hil, hin⟩, rfl⟩ hk3
        by_cases hi1 : i = l + 1
        · rw [hi1]; left; change 3 * (l + 1) + q - 3 ≤ 3 * l + 2; omega
        · right; refine ⟨i - 1, ⟨by omega, le_trans (Nat.cast_le.mpr (by omega)) hin⟩, ?_⟩
          rw [Nat.mul_sub]; omega
      refine fun x hx ↦ adjoint_pow_mem_closedBasisSpan_of_invariant e hw ?_ hx
      rintro k ((hk0 | hkr) | hks) hk3
      · change k ≤ 3 * l + 2 at hk0
        exact Or.inl (Or.inl (by change k - 3 ≤ 3 * l + 2; omega))
      · rcases hstep r hr n k hkr hk3 with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h1)
      · rcases hstep s hs m k hks hk3 with h0 | h1
        · exact Or.inl (Or.inl h0)
        · exact Or.inr h1

private lemma exists_residue_data_of_le (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    (hw : IsPosBoundedWeight w) {M : ClosedSubmodule ℂ H}
    (hM_inv : ∀ x ∈ M, (((forwardWeightedShift e w hw)†) ^ 3) x ∈ M)
    {r : ℕ} (hr : r < 3) :
    let Mr := M ⊓ closedBasisSpan e {i : ℕ | i % 3 = r}
    Mr = ⊥ ∨ ∃ k : WithTop ℕ,
      Mr = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ k)} := by
  intro Mr
  have hMr_inv : ∀ x ∈ Mr, (((forwardWeightedShift e w hw)†) ^ 3) x ∈ Mr := fun x hx ↦
    ⟨hM_inv x hx.1, adjoint_pow_mem_closedBasisSpan_of_invariant e hw
      (fun j hj hj3 ↦ by change j % 3 = r at hj; change (j - 3) % 3 = r; omega) hx.2⟩
  rcases eq_bot_or_eq_span_or_eq_closedBasisSpan_of_le_residue e hw_class hw
      (by decide : 1 ≤ 3) hr (inf_le_right : Mr ≤ _) hMr_inv with
    hbot | ⟨n, hn⟩ | hfull
  · exact Or.inl hbot
  · right; refine ⟨(n : WithTop ℕ), ?_⟩
    change Mr = _ at hn
    rw [hn]; congr 1; ext j; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, Nat.cast_le.mpr hi, h⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, Nat.cast_le.mp hi, h⟩⟩
  · right; exact ⟨⊤, hfull.trans (mod3Span_of_withTop e hr).symm⟩

private lemma min_of_three_withTop (a b c : WithTop ℕ)
    (hnot_all : ¬ (a = ⊤ ∧ b = ⊤ ∧ c = ⊤))
    (hex_top : a = ⊤ ∨ b = ⊤ ∨ c = ⊤) :
    (∃ l : ℕ, a = l ∧ (l : WithTop ℕ) ≤ b ∧ (l : WithTop ℕ) ≤ c ∧ (b = ⊤ ∨ c = ⊤)) ∨
    (∃ l : ℕ, b = l ∧ (l : WithTop ℕ) ≤ a ∧ (l : WithTop ℕ) ≤ c ∧ (a = ⊤ ∨ c = ⊤)) ∨
    (∃ l : ℕ, c = l ∧ (l : WithTop ℕ) ≤ a ∧ (l : WithTop ℕ) ≤ b ∧ (a = ⊤ ∨ b = ⊤)) := by
  cases a using WithTop.recTopCoe with
  | top =>
    cases b using WithTop.recTopCoe with
    | top =>
      cases c using WithTop.recTopCoe with
      | top => exact absurd ⟨rfl, rfl, rfl⟩ hnot_all
      | coe lc => right; right; exact ⟨lc, rfl, le_top, le_top, Or.inl rfl⟩
    | coe lb =>
      cases c using WithTop.recTopCoe with
      | top => right; left; exact ⟨lb, rfl, le_top, le_top, Or.inl rfl⟩
      | coe lc =>
        by_cases hbc : lb ≤ lc
        · right; left; exact ⟨lb, rfl, le_top, Nat.cast_le.mpr hbc, Or.inl rfl⟩
        · right; right; exact ⟨lc, rfl, le_top, Nat.cast_le.mpr (by omega), Or.inl rfl⟩
  | coe la =>
    cases b using WithTop.recTopCoe with
    | top =>
      cases c using WithTop.recTopCoe with
      | top => left; exact ⟨la, rfl, le_top, le_top, Or.inl rfl⟩
      | coe lc =>
        by_cases hac : la ≤ lc
        · left; exact ⟨la, rfl, le_top, Nat.cast_le.mpr hac, Or.inl rfl⟩
        · right; right; exact ⟨lc, rfl, Nat.cast_le.mpr (by omega), le_top, Or.inr rfl⟩
    | coe lb =>
      cases c using WithTop.recTopCoe with
      | top =>
        by_cases hab : la ≤ lb
        · left; exact ⟨la, rfl, Nat.cast_le.mpr hab, le_top, Or.inr rfl⟩
        · right; left; exact ⟨lb, rfl, Nat.cast_le.mpr (by omega), le_top, Or.inr rfl⟩
      | coe lc =>
        rcases hex_top with h | h | h <;> cases h

/-- Classification of proper infinite-dimensional closed subspaces invariant under $(T^\dagger)^3$
and `residueProj e 3 r` ($r < 3$) for Yadav–Chatterjee or Nikolskii weights, with heights
$n, m \in \mathbb{N} \cup \{\infty\}$ (`WithTop ℕ`). -/
theorem infDim_invt_adjoint_cube_iff (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w) (M : ClosedSubmodule ℂ H) :
    (M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
        (∀ x ∈ M,
          (((forwardWeightedShift e w
            (hw_class.elim IsYadavChatterjeeWeight.isPosBoundedWeight
              IsNikolskiiWeight.isPosBoundedWeight))†) ^ 3) x ∈ M) ∧
        ∀ r < 3, ∀ x ∈ M, residueProj e 3 r x ∈ M) ↔
      (∃ t : ℕ, t < 3 ∧ M = closedBasisSpan e (Set.range fun i : ℕ ↦ 3 * i + t)) ∨
      (∃ (r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧ (n = ⊤ ∨ m = ⊤) ∧
        M = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)}) ∨
      (∃ (l r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧
          (l : WithTop ℕ) ≤ n ∧ (l : WithTop ℕ) ≤ m ∧ (n = ⊤ ∨ m = ⊤) ∧
        M = initialClosedSubspace e (3 * l + 2) ⊔
          closedBasisSpan e {3 * i + r | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ n)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ m)}) := by
  let hw : IsPosBoundedWeight w :=
    hw_class.elim IsYadavChatterjeeWeight.isPosBoundedWeight IsNikolskiiWeight.isPosBoundedWeight
  refine ⟨fun ⟨hM_top, hM_inf, hM_inv, hres⟩ ↦ ?_, invt_closedBasisSpan_three_forms hw e⟩
  let Mr : ℕ → ClosedSubmodule ℂ H := fun r ↦ M ⊓ closedBasisSpan e {i : ℕ | i % 3 = r}
  have hfd_bot : FiniteDimensional ℂ (⊥ : ClosedSubmodule ℂ H) := by
    change FiniteDimensional ℂ (⊥ : Submodule ℂ H); infer_instance
  have hM_split : M = Mr 0 ⊔ Mr 1 ⊔ Mr 2 := by
    refine le_antisymm ?_ (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
    intro x hx
    have hsum := sum_residueProj e (l := 3) (by decide) x
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum; rw [← hsum]
    exact (Mr 0 ⊔ Mr 1 ⊔ Mr 2).add_mem
      ((Mr 0 ⊔ Mr 1 ⊔ Mr 2).add_mem
        (le_sup_left (a := Mr 0 ⊔ Mr 1) (b := Mr 2)
          (le_sup_left (a := Mr 0) (b := Mr 1)
            ⟨hres 0 (by decide) x hx, residueProj_mem e 3 0 x⟩))
        (le_sup_left (a := Mr 0 ⊔ Mr 1) (b := Mr 2)
          (le_sup_right (a := Mr 0) (b := Mr 1)
            ⟨hres 1 (by decide) x hx, residueProj_mem e 3 1 x⟩)))
      (le_sup_right (a := Mr 0 ⊔ Mr 1) (b := Mr 2)
        ⟨hres 2 (by decide) x hx, residueProj_mem e 3 2 x⟩)
  have hM_perm : ∀ u r s : ℕ, u < 3 → r < 3 → s < 3 → u ≠ r → u ≠ s → r ≠ s →
      M = Mr u ⊔ Mr r ⊔ Mr s := by
    intro u r s hu hr hs hur hus hrs; rw [hM_split]
    rcases (by omega : u = 0 ∧ (r = 1 ∧ s = 2 ∨ r = 2 ∧ s = 1) ∨
        u = 1 ∧ (r = 0 ∧ s = 2 ∨ r = 2 ∧ s = 0) ∨
        u = 2 ∧ (r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0)) with
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> ac_rfl
  have hcoe_span : ∀ r k : ℕ,
      closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ WithTop.some k)} =
        closedBasisSpan e {3 * i + r | (i : ℕ) (_ : i ≤ k)} := fun r k ↦ by
    congr 1; ext i; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, WithTop.coe_le_coe.mp hj, h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, WithTop.coe_le_coe.mpr hj, h⟩⟩
  have hk_top_of_full : ∀ r : ℕ, ∀ hr : r < 3, ∀ kr : WithTop ℕ,
      Mr r = closedBasisSpan e {i : ℕ | i % 3 = r} →
      Mr r = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ kr)} →
      kr = ⊤ := fun r hr kr hfull hkr ↦ by
    cases kr using WithTop.recTopCoe with
    | top => rfl
    | coe l =>
      exfalso; have hfd := finiteDimensional_closedBasisSpan_mod3_le e r l
      rw [← hcoe_span r l, ← hkr, hfull] at hfd
      exact not_finiteDimensional_closedBasisSpan_of_infinite e (infinite_mod3_set hr) hfd
  have hinf_res : ∃ t < 3, Mr t = closedBasisSpan e {i : ℕ | i % 3 = t} := by
    obtain ⟨t, ht, hnot⟩ := exists_infDim_residue_of_invt_residueProj e (l := 3) (by decide)
      hM_inf hres
    rcases exists_residue_data_of_le e hw_class hw hM_inv ht with hbot | ⟨h, hh⟩
    · exfalso; apply hnot; rw [hbot]; exact hfd_bot
    · cases h using WithTop.recTopCoe with
      | top => refine ⟨t, ht, ?_⟩; simpa only [mod3Span_of_withTop e ht] using hh
      | coe k =>
        exfalso; apply hnot
        have := finiteDimensional_closedBasisSpan_mod3_le e t k
        rwa [← hcoe_span t k, ← hh] at this
  have h_one_res : ∀ u v w' : ℕ, u < 3 → v < 3 → w' < 3 → u ≠ v → u ≠ w' → v ≠ w' →
      Mr u = ⊥ → Mr v = ⊥ → M = closedBasisSpan e (Set.range fun i : ℕ ↦ 3 * i + w') := by
    intro u v w' hu hv hw' huv huw hvw hbu hbv
    rcases hinf_res with ⟨t, ht, ht_full⟩
    have hinf_t := not_finiteDimensional_closedBasisSpan_of_infinite e (infinite_mod3_set ht)
    have htu : t ≠ u := fun h ↦ by subst h; rw [← ht_full, hbu] at hinf_t; exact hinf_t hfd_bot
    have htv : t ≠ v := fun h ↦ by subst h; rw [← ht_full, hbv] at hinf_t; exact hinf_t hfd_bot
    have htw : t = w' := by omega
    subst htw
    rw [hM_perm u v t hu hv ht huv htu.symm htv.symm, hbu, hbv, bot_sup_eq, bot_sup_eq, ht_full,
      range_mul3_add_eq_mod ht]
  have h_two_res : ∀ (u r s : ℕ) (hu : u < 3) (hr : r < 3) (hs : s < 3)
      (hur : u ≠ r) (hus : u ≠ s) (hrs : r ≠ s),
      Mr u = ⊥ → Mr r ≠ ⊥ → Mr s ≠ ⊥ →
      ∃ (n m : WithTop ℕ), (n = ⊤ ∨ m = ⊤) ∧
        M = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)} := by
    intro u r s hu hr hs hur hus hrs hu_bot hr_ne hs_ne
    obtain ⟨n, hn⟩ := (exists_residue_data_of_le e hw_class hw hM_inv hr).resolve_left hr_ne
    obtain ⟨m, hm⟩ := (exists_residue_data_of_le e hw_class hw hM_inv hs).resolve_left hs_ne
    change Mr r = _ at hn; change Mr s = _ at hm
    have hnm : n = ⊤ ∨ m = ⊤ := by
      rcases hinf_res with ⟨t, ht, ht_full⟩
      have hinf_t := not_finiteDimensional_closedBasisSpan_of_infinite e (infinite_mod3_set ht)
      have htu : t ≠ u := fun h ↦ by
        subst h; rw [← ht_full, hu_bot] at hinf_t; exact hinf_t hfd_bot
      rcases (by omega : t = r ∨ t = s) with rfl | rfl
      · exact Or.inl (hk_top_of_full t ht n ht_full hn)
      · exact Or.inr (hk_top_of_full t ht m ht_full hm)
    exact ⟨n, m, hnm, by rw [hM_perm u r s hu hr hs hur hus hrs, hu_bot, bot_sup_eq, hn, hm]⟩
  by_cases h0 : Mr 0 = ⊥ <;> by_cases h1 : Mr 1 = ⊥ <;> by_cases h2 : Mr 2 = ⊥
  · exfalso; apply hM_inf; rw [hM_split, h0, h1, h2, bot_sup_eq, bot_sup_eq]; exact hfd_bot
  · exact Or.inl ⟨2, by decide, h_one_res 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h0 h1⟩
  · exact Or.inl ⟨1, by decide, h_one_res 0 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h0 h2⟩
  · obtain ⟨n, m, hnm, heq⟩ := h_two_res 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h0 h1 h2
    exact Or.inr (Or.inl ⟨1, 2, n, m, by decide, by decide, by decide, hnm, heq⟩)
  · exact Or.inl ⟨0, by decide, h_one_res 1 2 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h1 h2⟩
  · obtain ⟨n, m, hnm, heq⟩ := h_two_res 1 0 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h1 h0 h2
    exact Or.inr (Or.inl ⟨0, 2, n, m, by decide, by decide, by decide, hnm, heq⟩)
  · obtain ⟨n, m, hnm, heq⟩ := h_two_res 2 0 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h2 h0 h1
    exact Or.inr (Or.inl ⟨0, 1, n, m, by decide, by decide, by decide, hnm, heq⟩)
  · right; right
    obtain ⟨k₀, hk₀⟩ :=
      (exists_residue_data_of_le e hw_class hw hM_inv (by decide : 0 < 3)).resolve_left h0
    obtain ⟨k₁, hk₁⟩ :=
      (exists_residue_data_of_le e hw_class hw hM_inv (by decide : 1 < 3)).resolve_left h1
    obtain ⟨k₂, hk₂⟩ :=
      (exists_residue_data_of_le e hw_class hw hM_inv (by decide : 2 < 3)).resolve_left h2
    change Mr 0 = _ at hk₀; change Mr 1 = _ at hk₁; change Mr 2 = _ at hk₂
    have h_not_all_infty : ¬ (k₀ = ⊤ ∧ k₁ = ⊤ ∧ k₂ = ⊤) := by
      rintro ⟨rfl, rfl, rfl⟩; apply hM_top
      rw [hM_split, hk₀, hk₁, hk₂, mod3Span_of_withTop e (by decide),
        mod3Span_of_withTop e (by decide), mod3Span_of_withTop e (by decide),
        ← closedBasisSpan_union, ← closedBasisSpan_union]
      have huniv :
          ({i : ℕ | i % 3 = 0} ∪ {i : ℕ | i % 3 = 1}) ∪ {i : ℕ | i % 3 = 2} = Set.univ := by
        ext i; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
      rw [huniv, closedBasisSpan_univ]
    have h_exists_top : k₀ = ⊤ ∨ k₁ = ⊤ ∨ k₂ = ⊤ := by
      rcases hinf_res with ⟨t, ht, ht_full⟩
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
      · exact Or.inl (hk_top_of_full 0 (by decide) k₀ ht_full hk₀)
      · exact Or.inr (Or.inl (hk_top_of_full 1 (by decide) k₁ ht_full hk₁))
      · exact Or.inr (Or.inr (hk_top_of_full 2 (by decide) k₂ ht_full hk₂))
    have h_min_triple : ∀ (u r s : ℕ) (hu : u < 3) (hr : r < 3) (hs : s < 3)
        (hrs : r ≠ s) (hur : u ≠ r) (hus : u ≠ s) (ku kr ks : WithTop ℕ)
        (l : ℕ) (hku : ku = (l : WithTop ℕ)) (hkr : ku ≤ kr) (hks : ku ≤ ks)
        (hMu : Mr u = closedBasisSpan e {3 * i + u | (i : ℕ) (_ : (i : WithTop ℕ) ≤ ku)})
        (hMr : Mr r = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ kr)})
        (hMs : Mr s = closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ ks)}),
        M = initialClosedSubspace e (3 * l + 2) ⊔
          closedBasisSpan e {3 * i + r | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ kr)} ⊔
          closedBasisSpan e {3 * i + s | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ ks)} := by
      intro u r s hu hr hs hrs hur hus ku kr ks l hku hkr hks hMu hMr hMs
      rw [hM_perm u r s hu hr hs hur hus hrs, hMu, hMr, hMs,
        ← closedBasisSpan_union, ← closedBasisSpan_union,
        ← closedBasisSpan_eq_initialClosedSubspace e (3 * l + 2),
        ← closedBasisSpan_union, ← closedBasisSpan_union]
      congr 1; ext k; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
        · rw [hku, Nat.cast_le] at hi; exact Or.inl (Or.inl (by omega))
        · by_cases hil : i ≤ l
          · exact Or.inl (Or.inl (by omega))
          · exact Or.inl (Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩)
        · by_cases hil : i ≤ l
          · exact Or.inl (Or.inl (by omega))
          · exact Or.inr ⟨i, ⟨by omega, hi⟩, rfl⟩
      · rintro ((hk | ⟨i, ⟨_, hi_le⟩, rfl⟩) | ⟨i, ⟨_, hi_le⟩, rfl⟩)
        · change k ≤ 3 * l + 2 at hk
          have hk_div : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
          have hk_q_cast : ((k / 3 : ℕ) : WithTop ℕ) ≤ ku := by
            rw [hku]; exact Nat.cast_le.mpr (by omega)
          rcases (by omega : k % 3 = u ∨ k % 3 = r ∨ k % 3 = s) with hmod | hmod | hmod
          · exact Or.inl (Or.inl ⟨k / 3, hk_q_cast, by rw [← hmod, ← hk_div]⟩)
          · exact Or.inl (Or.inr ⟨k / 3, le_trans hk_q_cast hkr, by rw [← hmod, ← hk_div]⟩)
          · exact Or.inr ⟨k / 3, le_trans hk_q_cast hks, by rw [← hmod, ← hk_div]⟩
        · exact Or.inl (Or.inr ⟨i, hi_le, rfl⟩)
        · exact Or.inr ⟨i, hi_le, rfl⟩
    rcases min_of_three_withTop k₀ k₁ k₂ h_not_all_infty h_exists_top with
      ⟨l, h0l, hl1, hl2, h12⟩ | ⟨l, h1l, hl0, hl2, h02⟩ | ⟨l, h2l, hl0, hl1, h01⟩
    · exact ⟨l, 1, 2, k₁, k₂, by decide, by decide, by decide, h0l ▸ hl1, h0l ▸ hl2, h12,
        h_min_triple 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) k₀ k₁ k₂ l h0l (h0l ▸ hl1) (h0l ▸ hl2) hk₀ hk₁ hk₂⟩
    · exact ⟨l, 0, 2, k₀, k₂, by decide, by decide, by decide, h1l ▸ hl0, h1l ▸ hl2, h02,
        h_min_triple 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) k₁ k₀ k₂ l h1l (h1l ▸ hl0) (h1l ▸ hl2) hk₁ hk₀ hk₂⟩
    · exact ⟨l, 0, 1, k₀, k₁, by decide, by decide, by decide, h2l ▸ hl0, h2l ▸ hl1, h01,
        h_min_triple 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) k₂ k₀ k₁ l h2l (h2l ▸ hl0) (h2l ▸ hl1) hk₂ hk₀ hk₁⟩

end AdjointCubeClassification

/-! ### 2. Explicit Donoghue-Shift Counterexample to Theorem 3.11 -/

section DonoghueCubeCounterexample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Explicit counterexample on Donoghue's shift (`donoghueWeight`, which satisfies both
`IsYadavChatterjeeWeight` and `IsNikolskiiWeight`): `donoghuePairSubspace e 3` is proper,
infinite-dimensional, and `(T†) ^ 3`-invariant, yet contains no basis vector `e k` and hence does
not have any of the coordinate-aligned spanning forms. -/
theorem donoghue_adjoint_cube_counterexample (e : HilbertBasis ℕ ℂ H) :
    let T := forwardWeightedShift e donoghueWeight isPosBoundedWeight_donoghueWeight
    ∃ M : ClosedSubmodule ℂ H, M ≠ ⊤ ∧ ¬ FiniteDimensional ℂ M ∧
      (∀ x ∈ M, ((T†) ^ 3) x ∈ M) ∧
      (∀ k : ℕ, e k ∉ M) ∧
      (∃ x ∈ M, residueProj e 3 0 x ∉ M) ∧
      ¬ ((∃ t : ℕ, t < 3 ∧ M = closedBasisSpan e (Set.range fun i : ℕ ↦ 3 * i + t)) ∨
        (∃ (r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧ (n = ⊤ ∨ m = ⊤) ∧
          M = closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)} ⊔
            closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)}) ∨
        (∃ (l r s : ℕ) (n m : WithTop ℕ), r < 3 ∧ s < 3 ∧ r ≠ s ∧
            (l : WithTop ℕ) ≤ n ∧ (l : WithTop ℕ) ≤ m ∧ (n = ⊤ ∨ m = ⊤) ∧
          M = initialClosedSubspace e (3 * l + 2) ⊔
            closedBasisSpan e {3 * i + r | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ n)} ⊔
            closedBasisSpan e {3 * i + s | (i : ℕ) (_ : l + 1 ≤ i ∧ (i : WithTop ℕ) ≤ m)})) := by
  intro T
  obtain ⟨hM_top, hM_inf, hM_inv, hno_e, hnot_res⟩ :=
    donoghuePairSubspace_properties e (l := 3) (by decide)
  refine ⟨donoghuePairSubspace e 3, hM_top, hM_inf, hM_inv, hno_e, hnot_res, ?_⟩
  rintro (⟨t, _, hM⟩ | ⟨r, s, n, m, _, _, _, hnm, hM⟩ |
      ⟨l, r, s, n, m, _, _, _, _, _, _, hM⟩)
  · exact hno_e t (hM ▸ basis_mem_closedBasisSpan e ⟨0, by simp⟩)
  · rcases hnm with rfl | rfl
    · exact hno_e r (hM ▸ le_sup_left
        (a := closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ ⊤)})
        (b := closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ m)})
        (basis_mem_closedBasisSpan e ⟨0, le_top, by simp⟩))
    · exact hno_e s (hM ▸ le_sup_right
        (a := closedBasisSpan e {3 * i + r | (i : ℕ) (_ : (i : WithTop ℕ) ≤ n)})
        (b := closedBasisSpan e {3 * i + s | (i : ℕ) (_ : (i : WithTop ℕ) ≤ ⊤)})
        (basis_mem_closedBasisSpan e ⟨0, le_top, by simp⟩))
  · exact hno_e 0 (hM ▸ le_sup_left (a := initialClosedSubspace e (3 * l + 2) ⊔ _)
      (le_sup_left (a := initialClosedSubspace e (3 * l + 2))
        ((mem_initialClosedSubspace_iff e _ (e 0)).mpr
          (basis_mem_initialSubspace e (Nat.zero_le _)))))

end DonoghueCubeCounterexample

/-! ### 3. Unconditional Joint $(T^\dagger)^2$- and $(T^\dagger)^3$-Invariance (Theorem 3.12) -/

section JointSquareCube

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_two_mul_add_three_mul {j : ℕ} (hj : 2 ≤ j) :
    ∃ a b : ℕ, 2 * a + 3 * b = j := by
  by_cases hev : Even j
  · obtain ⟨a, ha⟩ := hev; exact ⟨a, 0, by omega⟩
  · have hj3 : 3 ≤ j := by
      by_contra hlt
      have hj2 : j = 2 := by omega
      exact hev (hj2 ▸ (by decide : Even 2))
    have hev3 : Even (j - 3) := by rw [Nat.even_iff] at hev ⊢; omega
    obtain ⟨a, ha⟩ := hev3
    exact ⟨a, 1, by omega⟩

/-- If `w` satisfies either `IsYadavChatterjeeWeight` or `IsNikolskiiWeight`, then every
infinite-dimensional closed subspace `M` jointly invariant under both `(T†) ^ 2` and `(T†) ^ 3`
equals `⊤` (with no residue-projection hypothesis). -/
theorem eq_top_of_infDim_joint_invt_adjoint_sq_cube (e : HilbertBasis ℕ ℂ H) {w : ℕ → ℝ}
    (hw_class : IsYadavChatterjeeWeight w ∨ IsNikolskiiWeight w)
    {M : ClosedSubmodule ℂ H}
    (hinf : ¬ FiniteDimensional ℂ M)
    (h2 : ∀ x ∈ M,
      (((forwardWeightedShift e w
        (hw_class.elim IsYadavChatterjeeWeight.isPosBoundedWeight
          IsNikolskiiWeight.isPosBoundedWeight))†) ^ 2) x ∈ M)
    (h3 : ∀ x ∈ M,
      (((forwardWeightedShift e w
        (hw_class.elim IsYadavChatterjeeWeight.isPosBoundedWeight
          IsNikolskiiWeight.isPosBoundedWeight))†) ^ 3) x ∈ M) :
    M = ⊤ := by
  let hw : IsPosBoundedWeight w :=
    hw_class.elim IsYadavChatterjeeWeight.isPosBoundedWeight IsNikolskiiWeight.isPosBoundedWeight
  let T := forwardWeightedShift e w hw
  have hpow_ge2 : ∀ m : ℕ, 2 ≤ m → ∀ y ∈ M, ((((T†) ^ 1) ^ m)) y ∈ M := by
    intro m hm y hy
    obtain ⟨a, b, hab⟩ := exists_two_mul_add_three_mul hm
    have hpow_split : (((T†) ^ 1) ^ m) y = (((T†) ^ 2) ^ a) ((((T†) ^ 3) ^ b) y) := by
      rw [pow_one, ← pow_mul, ← pow_mul, ← mul_apply_eq_comp, ← pow_add, hab]
    rw [hpow_split]; clear hab hpow_split
    have hb_mem : (((T†) ^ 3) ^ b) y ∈ M := by
      induction b with
      | zero => simpa using hy
      | succ b ih => rw [pow_succ', mul_apply_eq_comp]; exact h3 _ ih
    induction a with
    | zero => simpa using hb_mem
    | succ a ih => rw [pow_succ', mul_apply_eq_comp]; exact h2 _ ih
  obtain ⟨x, hxM, hx_inf⟩ := exists_infinite_support_of_not_finiteDimensional e hinf
  have huniv : {i : ℕ | i % 1 = 0} = Set.univ := by ext i; simp [Nat.mod_one]
  have hx_res : x ∈ closedBasisSpan e {i : ℕ | i % 1 = 0} := by
    rw [huniv, closedBasisSpan_univ]; trivial
  have hle := closedBasisSpan_residue_le_of_eventually_invt e hw_class hw (l := 1) (r := 0)
    (by decide) (by decide) hpow_ge2 hxM hx_res hx_inf
  rw [huniv, closedBasisSpan_univ] at hle
  exact eq_top_iff.mpr hle

end JointSquareCube

end Papers.arxiv_2205_00252
