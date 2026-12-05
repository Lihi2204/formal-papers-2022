module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová, "A Fibonacci
   analogue of the two's complement numeration system", arXiv:2205.02574 (v5),
   https://arxiv.org/abs/2205.02574, DOI: https://doi.org/10.1051/ita/2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02574.FibonacciComplement
public import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.FinCases

/-!
# Increasing Bijection and Mathlib Bridge for the Zeckendorf Numeration System $\mathcal{F}$

This module formalizes the interval characterization, bijectivity, radix-order monotonicity, and
order isomorphism for the classical Fibonacci (Zeckendorf) numeration system $\mathcal{F}$ on
$\mathbb{N}$ from Labbé and Lepšová's paper (`arXiv:2205.02574v5`), together with the canonical
bridge to `Mathlib`'s `Nat.zeckendorf` representation (`List.IsZeckendorfRep` and
`Nat.zeckendorfEquiv`) and `Nat.zeckendorfOrderIso`, plus verification of all $30$ representations
for $0 \le n \le 29$.

## Main declarations

* `Papers.arxiv_2205_02574.not_one_one_infix_of_cons`,
  `Papers.arxiv_2205_02574.not_one_one_infix_zero_cons`,
  `Papers.arxiv_2205_02574.not_one_one_infix_one_zero_cons`,
  `Papers.arxiv_2205_02574.not_one_one_infix_replicate_zero_append`: structural closure
  properties of binary words avoiding consecutive ones (`11`).
* `Papers.arxiv_2205_02574.valF_lt_fibSeq_of_not_one_one_infix`,
  `Papers.arxiv_2205_02574.fibSeq_pred_le_valF_of_mem_zeckendorfLang`,
  `Papers.arxiv_2205_02574.lem_Fibo_intervals`,
  `Papers.arxiv_2205_02574.lem_Fibo_intervals_zero`: Fibonacci interval bounds characterizing
  word length in the Zeckendorf language
  $S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$.
* `Papers.arxiv_2205_02574.valF_injective_on_zeckendorfLang`,
  `Papers.arxiv_2205_02574.valF_surjective_on_zeckendorfLang`,
  `Papers.arxiv_2205_02574.lem_Fibo_bijection`,
  `Papers.arxiv_2205_02574.valFEquiv`,
  `Papers.arxiv_2205_02574.repF`,
  `Papers.arxiv_2205_02574.existsUnique_zeckendorfLang`: bijectivity of
  $\mathrm{val}_{\mathcal{F}} : S \to \mathbb{N}$ and the Zeckendorf representation map
  $\mathrm{rep}_{\mathcal{F}} : \mathbb{N} \to S$.
* `Papers.arxiv_2205_02574.valF_lt_valF_iff_lt_of_length_eq`,
  `Papers.arxiv_2205_02574.eq_of_valF_eq_of_length_eq`,
  `Papers.arxiv_2205_02574.lem_valF_is_increasing`,
  `Papers.arxiv_2205_02574.repF_radixLt_iff`,
  `Papers.arxiv_2205_02574.repF_shortlex_iff`,
  `Papers.arxiv_2205_02574.instIsStrictTotalOrderRadixLt`,
  `Papers.arxiv_2205_02574.valFRelIso`: strict monotonicity of $\mathrm{val}_{\mathcal{F}}$
  and $\mathrm{rep}_{\mathcal{F}}$ with respect to $<_{\mathrm{rad}}$ (`List.Shortlex`), strict
  total order class instance on `radixLt`, and bundled relation isomorphism
  `(S, <_{\mathrm{rad}}) ≃r (ℕ, <)`.
* `Papers.arxiv_2205_02574.zeckendorfIndices`,
  `Papers.arxiv_2205_02574.sum_map_fib_zeckendorfIndices`,
  `Papers.arxiv_2205_02574.isZeckendorfRep_zeckendorfIndices`,
  `Papers.arxiv_2205_02574.zeckendorfIndices_repF`,
  `Papers.arxiv_2205_02574.coe_zeckendorfOrderIso_eq_zeckendorfIndices_repF`,
  `Papers.arxiv_2205_02574.zeckendorfOrderIso_symm_zeckendorfIndices`,
  `Papers.arxiv_2205_02574.zeckendorfIndices_lt_iff_radixLt`,
  `Papers.arxiv_2205_02574.table_repF_check`: canonical index-list bridge to `Nat.zeckendorf`
  and `Nat.zeckendorfOrderIso`, and verification of the $30$ representations for
  $0 \le n \le 29$.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 1, Table 1 — `table_repF_check`
  * Section 5, Subsection 5.1, Lemma 5.1 —
    `valF_lt_fibSeq_of_not_one_one_infix`, `fibSeq_pred_le_valF_of_mem_zeckendorfLang`,
    `lem_Fibo_intervals`, `lem_Fibo_intervals_zero`
  * Section 5, Subsection 5.1, Lemma 5.2 &
    $\mathrm{rep}_{\mathcal{F}}$ — `valF_injective_on_zeckendorfLang`,
    `valF_surjective_on_zeckendorfLang`, `lem_Fibo_bijection`, `valFEquiv`, `repF`,
    `existsUnique_zeckendorfLang`, `zeckendorfIndices`, `zeckendorfIndices_repF`,
    `coe_zeckendorfOrderIso_eq_zeckendorfIndices_repF`,
    `zeckendorfOrderIso_symm_zeckendorfIndices`
  * Section 5, Subsection 5.1, Lemma 5.3 —
    `valF_lt_valF_iff_lt_of_length_eq`, `eq_of_valF_eq_of_length_eq`, `lem_valF_is_increasing`,
    `repF_radixLt_iff`, `repF_shortlex_iff`, `instIsStrictTotalOrderRadixLt`, `valFRelIso`,
    `zeckendorfIndices_lt_iff_radixLt`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Structural lemmas on `11`-free binary words -/

/-- Exhaustive case split on a binary digit `a : Fin 2`. -/
private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- If a binary word `a :: w` avoids the factor `11`, then its tail `w` also avoids `11`. -/
theorem not_one_one_infix_of_cons {a : Fin 2} {w : List (Fin 2)}
    (hw : ¬ [(1 : Fin 2), 1] <:+: a :: w) : ¬ [(1 : Fin 2), 1] <:+: w := by
  rintro ⟨s, t, hst⟩
  exact hw ⟨a :: s, t, by simp [hst]⟩

/-- Prepending `0` to a `11`-free binary word preserves `11`-freeness. -/
theorem not_one_one_infix_zero_cons {w : List (Fin 2)}
    (hw : ¬ [(1 : Fin 2), 1] <:+: w) : ¬ [(1 : Fin 2), 1] <:+: (0 : Fin 2) :: w := by
  rintro ⟨s, t, hst⟩
  cases s with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
    exact Fin.zero_ne_one hst.1.symm
  | cons a s' =>
    simp only [List.cons_append, List.cons.injEq] at hst
    exact hw ⟨s', t, hst.2⟩

/-- Prepending `10` to a `11`-free binary word preserves `11`-freeness. -/
theorem not_one_one_infix_one_zero_cons {w : List (Fin 2)}
    (hw : ¬ [(1 : Fin 2), 1] <:+: w) : ¬ [(1 : Fin 2), 1] <:+: (1 : Fin 2) :: 0 :: w := by
  have h0 : ¬ [(1 : Fin 2), 1] <:+: (0 : Fin 2) :: w := not_one_one_infix_zero_cons hw
  rintro ⟨s, t, hst⟩
  cases s with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
    exact Fin.zero_ne_one hst.2.1.symm
  | cons a s' =>
    simp only [List.cons_append, List.cons.injEq] at hst
    exact h0 ⟨s', t, hst.2⟩

/-- Prepending any number of leading `0`s to a `11`-free binary word preserves `11`-freeness. -/
theorem not_one_one_infix_replicate_zero_append (m : ℕ) {w : List (Fin 2)}
    (hw : ¬ [(1 : Fin 2), 1] <:+: w) :
    ¬ [(1 : Fin 2), 1] <:+: List.replicate m (0 : Fin 2) ++ w := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact not_one_one_infix_zero_cons ih

/-! ### 2. Fibonacci intervals, bijectivity, and radix-order isomorphism on `zeckendorfLang` -/

/-- Every binary word $w \in \Sigma^* \setminus \Sigma^* 11 \Sigma^*$ without consecutive ones has
unsigned Fibonacci valuation strictly bounded by $F_{|w|}$:
$\mathrm{val}_{\mathcal{F}}(w) < F_{|w|}$. -/
theorem valF_lt_fibSeq_of_not_one_one_infix {w : List (Fin 2)}
    (hw : ¬ [(1 : Fin 2), 1] <:+: w) : valF w < fibSeq w.length := by
  match w with
  | [] => simp
  | [a] => fin_cases a <;> decide
  | a :: b :: u =>
    have hbu : ¬ [(1 : Fin 2), 1] <:+: b :: u := not_one_one_infix_of_cons hw
    have hu : ¬ [(1 : Fin 2), 1] <:+: u := not_one_one_infix_of_cons hbu
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · have ih := valF_lt_fibSeq_of_not_one_one_infix hbu
      have hlt := fibSeq_lt_succ (b :: u).length
      simpa [valF_zero_cons] using lt_trans ih hlt
    · rcases fin2_eq_zero_or_one b with rfl | rfl
      · have ih := valF_lt_fibSeq_of_not_one_one_infix hu
        simp only [valF_cons, Fin.val_one, Fin.val_zero, one_mul, zero_mul, zero_add,
          List.length_cons, fibSeq_add_two]
        omega
      · exfalso
        exact hw ⟨[], u, rfl⟩

/-- Every nonempty word $w$ in the Zeckendorf language
$S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$ satisfies the lower bound
$F_{|w|-1} \le \mathrm{val}_{\mathcal{F}}(w)$. -/
theorem fibSeq_pred_le_valF_of_mem_zeckendorfLang {w : List (Fin 2)}
    (hw : w ∈ zeckendorfLang) (hne : w ≠ []) : fibSeq (w.length - 1) ≤ valF w := by
  cases w with
  | nil => contradiction
  | cons a v =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exfalso
      exact (mem_zeckendorfLang_iff.mp hw).2 ⟨v, rfl⟩
    · simp [valF_cons]

/-- For a nonempty word $w \in S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$ and
an integer $k \ge 1$, the length of $w$ equals $k$ if and only if
$F_{k-1} \le \mathrm{val}_{\mathcal{F}}(w) < F_k$. -/
theorem lem_Fibo_intervals {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) (hne : w ≠ [])
    {k : ℕ} (hk : 1 ≤ k) :
    w.length = k ↔ fibSeq (k - 1) ≤ valF w ∧ valF w < fibSeq k := by
  have hw1 : ¬ [(1 : Fin 2), 1] <:+: w := (mem_zeckendorfLang_iff.mp hw).1
  constructor
  · rintro rfl
    exact ⟨fibSeq_pred_le_valF_of_mem_zeckendorfLang hw hne,
      valF_lt_fibSeq_of_not_one_one_infix hw1⟩
  · rintro ⟨hge, hlt⟩
    have hlow := fibSeq_pred_le_valF_of_mem_zeckendorfLang hw hne
    have hhigh := valF_lt_fibSeq_of_not_one_one_infix hw1
    have h1 : w.length - 1 < k := fibSeq_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hlow hlt)
    have h2 : k - 1 < w.length := fibSeq_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hge hhigh)
    omega

/-- For any word $w \in S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$,
$|w| = 0$ if and only if $\mathrm{val}_{\mathcal{F}}(w) = 0$. -/
theorem lem_Fibo_intervals_zero {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) :
    w.length = 0 ↔ valF w = 0 := by
  constructor
  · intro hlen
    rw [List.length_eq_zero_iff.mp hlen, valF_nil]
  · intro hval
    by_contra hne
    have hne' : w ≠ [] := List.length_pos_iff.mp (Nat.pos_of_ne_zero hne)
    have h1 := fibSeq_pred_le_valF_of_mem_zeckendorfLang hw hne'
    have h2 := one_le_fibSeq (w.length - 1)
    omega

/-- For equal-length binary words $u, v \in \Sigma^* \setminus \Sigma^* 11 \Sigma^*$,
$u < v$ lexicographically implies
$\mathrm{val}_{\mathcal{F}}(u) < \mathrm{val}_{\mathcal{F}}(v)$. -/
private theorem valF_lt_of_lt_of_length_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hu : ¬ [(1 : Fin 2), 1] <:+: u) (hv : ¬ [(1 : Fin 2), 1] <:+: v) (huv : u < v) :
    valF u < valF v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (lt_irrefl [] huv).elim
    | cons _ _ => simp at hlen
  | cons a u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hu' : ¬ [(1 : Fin 2), 1] <:+: u' := not_one_one_infix_of_cons hu
      have hv' : ¬ [(1 : Fin 2), 1] <:+: v' := not_one_one_infix_of_cons hv
      cases huv with
      | rel hab =>
        rcases fin2_eq_zero_or_one a with rfl | rfl <;>
          rcases fin2_eq_zero_or_one b with rfl | rfl
        · exact (lt_irrefl _ hab).elim
        · have hlt := valF_lt_fibSeq_of_not_one_one_infix hu'
          simp only [valF_cons, Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add,
            hlen] at hlt ⊢
          omega
        · exact (not_lt_of_gt hab (by decide)).elim
        · exact (lt_irrefl _ hab).elim
      | cons hlt =>
        have ih' := ih hlen hu' hv' hlt
        simp only [valF_cons, hlen]
        omega

/-- For equal-length binary words $u, v \in \Sigma^* \setminus \Sigma^* 11 \Sigma^*$,
$u < v$ lexicographically if and only if
$\mathrm{val}_{\mathcal{F}}(u) < \mathrm{val}_{\mathcal{F}}(v)$. -/
theorem valF_lt_valF_iff_lt_of_length_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hu : ¬ [(1 : Fin 2), 1] <:+: u) (hv : ¬ [(1 : Fin 2), 1] <:+: v) :
    u < v ↔ valF u < valF v := by
  constructor
  · exact valF_lt_of_lt_of_length_eq hlen hu hv
  · intro hval
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hlt
    · exact (lt_irrefl _ hval).elim
    · exact (lt_asymm hval (valF_lt_of_lt_of_length_eq hlen.symm hv hu hgt)).elim

/-- Equal-length binary words avoiding consecutive ones with the same unsigned Fibonacci valuation
are equal. -/
theorem eq_of_valF_eq_of_length_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hu : ¬ [(1 : Fin 2), 1] <:+: u) (hv : ¬ [(1 : Fin 2), 1] <:+: v) (hval : valF u = valF v) :
    u = v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact (ne_of_lt (valF_lt_of_lt_of_length_eq hlen hu hv hlt) hval).elim
  · rfl
  · exact (ne_of_gt (valF_lt_of_lt_of_length_eq hlen.symm hv hu hgt) hval).elim

/-- The unsigned Fibonacci valuation $\mathrm{val}_{\mathcal{F}}$ is injective on the Zeckendorf
language $S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$. -/
theorem valF_injective_on_zeckendorfLang : Set.InjOn (valF (n := 2)) zeckendorfLang := by
  intro u hu v hv hval
  by_cases hu0 : u = []
  · subst hu0
    rw [valF_nil] at hval
    have hv0 : v.length = 0 := (lem_Fibo_intervals_zero hv).mpr hval.symm
    exact (List.length_eq_zero_iff.mp hv0).symm
  · have hv0 : v ≠ [] := by
      rintro rfl
      have hlen0 : u.length = 0 := (lem_Fibo_intervals_zero hu).mpr hval
      exact hu0 (List.length_eq_zero_iff.mp hlen0)
    have hveq : fibSeq (v.length - 1) ≤ valF u ∧ valF u < fibSeq v.length := by
      rw [hval]
      exact ⟨fibSeq_pred_le_valF_of_mem_zeckendorfLang hv hv0,
        valF_lt_fibSeq_of_not_one_one_infix (mem_zeckendorfLang_iff.mp hv).1⟩
    have hlen : u.length = v.length :=
      (lem_Fibo_intervals hu hu0 (List.length_pos_iff.mpr hv0)).mpr hveq
    exact eq_of_valF_eq_of_length_eq hlen (mem_zeckendorfLang_iff.mp hu).1
      (mem_zeckendorfLang_iff.mp hv).1 hval

/-- Every positive natural number $n \ge 1$ lies in a unique shifted Fibonacci interval
$[F_{k-1}, F_k)$ for some $k \ge 1$. -/
private theorem exists_fibSeq_interval {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ fibSeq (k - 1) ≤ n ∧ n < fibSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    exact ⟨1, le_rfl, by decide, by decide⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨k, hk1, hle, hlt⟩
    by_cases hlt' : m + 1 + 1 < fibSeq k
    · exact ⟨k, hk1, by omega, hlt'⟩
    · have heq : m + 1 + 1 = fibSeq k := by omega
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · simp [heq]
      · rw [heq]
        exact fibSeq_lt_succ k

/-- The unsigned Fibonacci valuation $\mathrm{val}_{\mathcal{F}}$ is surjective from the Zeckendorf
language $S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$ onto $\mathbb{N}$. -/
theorem valF_surjective_on_zeckendorfLang (n : ℕ) :
    ∃ w ∈ zeckendorfLang, valF w = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · refine ⟨[], ?_, rfl⟩
      simp [mem_zeckendorfLang_iff]
    · rcases exists_fibSeq_interval hn with ⟨k, hk1, hle, hlt⟩
      have hpos : 0 < fibSeq (k - 1) := fibSeq_pos (k - 1)
      have hmlt : n - fibSeq (k - 1) < n := Nat.sub_lt hn hpos
      rcases ih (n - fibSeq (k - 1)) hmlt with ⟨w, hw, hw_val⟩
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · have hn1 : n = 1 := by
          simp only [Nat.sub_self, fibSeq_zero, fibSeq_one] at hle hlt
          omega
        subst hn1
        refine ⟨[1], ?_, by decide⟩
        rw [mem_zeckendorfLang_iff]
        decide
      · have hrec : fibSeq k = fibSeq (k - 1) + fibSeq (k - 2) := by
          have h := fibSeq_add_two (k - 2)
          rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
        have hw_lt : valF w < fibSeq (k - 2) := by omega
        have hw_len : w.length ≤ k - 2 := by
          by_cases hw_ne : w = []
          · simp [hw_ne]
          · have hlow := fibSeq_pred_le_valF_of_mem_zeckendorfLang hw hw_ne
            have hlt_len : w.length - 1 < k - 2 :=
              fibSeq_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hlow hw_lt)
            omega
        set l := k - 1 - w.length
        have hl1 : 1 ≤ l := by omega
        refine ⟨(1 : Fin 2) :: List.replicate l (0 : Fin 2) ++ w, ?_, ?_⟩
        · rw [mem_zeckendorfLang_iff]
          refine ⟨?_, ?_⟩
          · obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' hl1
            rw [hl', List.replicate_succ, List.cons_append]
            exact not_one_one_infix_one_zero_cons
              (not_one_one_infix_replicate_zero_append l' (mem_zeckendorfLang_iff.mp hw).1)
          · rintro ⟨t, ht⟩
            injection ht with h01
            exact Fin.zero_ne_one h01
        · simp only [List.cons_append, valF_cons, Fin.val_one, one_mul, List.length_append,
            List.length_replicate, valF_replicate_zero_append, hw_val]
          rw [show l + w.length = k - 1 by omega]
          omega

/-- The unsigned Fibonacci valuation $\mathrm{val}_{\mathcal{F}} : S \to \mathbb{N}$ is a bijection
from the Zeckendorf language $S = \Sigma^* \setminus (\Sigma^* 11 \Sigma^* \cup 0 \Sigma^*)$ onto
$\mathbb{N}$. -/
theorem lem_Fibo_bijection :
    Function.Bijective (fun w : zeckendorfLang ↦ valF w.1) := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    ext1
    exact valF_injective_on_zeckendorfLang u.2 v.2 huv
  · intro n
    rcases valF_surjective_on_zeckendorfLang n with ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

/-- Equivalence between the Zeckendorf language $S$ and $\mathbb{N}$ induced by
$\mathrm{val}_{\mathcal{F}}$. -/
noncomputable def valFEquiv : zeckendorfLang ≃ ℕ :=
  Equiv.ofBijective (fun w : zeckendorfLang ↦ valF w.1) lem_Fibo_bijection

/-- Evaluating `valFEquiv` on `w : zeckendorfLang` agrees with `valF w.1`. -/
@[simp, grind =]
theorem valFEquiv_apply (w : zeckendorfLang) : valFEquiv w = valF w.1 := by
  rfl

/-- The Fibonacci (Zeckendorf) representation map $\mathrm{rep}_{\mathcal{F}} : \mathbb{N} \to S$
defined as the inverse of $\mathrm{val}_{\mathcal{F}}$. -/
noncomputable def repF (n : ℕ) : List (Fin 2) :=
  (valFEquiv.symm n).1

/-- Definitional unfolding of `repF`. -/
theorem repF_def (n : ℕ) : repF n = (valFEquiv.symm n).1 := by
  rfl

/-- Every Fibonacci representation $\mathrm{rep}_{\mathcal{F}}(n)$ belongs to the Zeckendorf
language $S$. -/
theorem repF_mem (n : ℕ) : repF n ∈ zeckendorfLang := by
  exact (valFEquiv.symm n).2

/-- Left-right inverse identity $\mathrm{val}_{\mathcal{F}}(\mathrm{rep}_{\mathcal{F}}(n)) = n$. -/
@[simp, grind =]
theorem valF_repF (n : ℕ) : valF (repF n) = n := by
  exact valFEquiv.apply_symm_apply n

/-- Right-left inverse identity $\mathrm{rep}_{\mathcal{F}}(\mathrm{val}_{\mathcal{F}}(w)) = w$ for
every $w \in S$. -/
theorem repF_valF {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) :
    repF (valF w) = w := by
  exact congrArg Subtype.val (valFEquiv.symm_apply_apply ⟨w, hw⟩)

/-- Every natural number $n \in \mathbb{N}$ admits a unique representation $w \in S$ with
$\mathrm{val}_{\mathcal{F}}(w) = n$. -/
theorem existsUnique_zeckendorfLang (n : ℕ) :
    ∃! w : List (Fin 2), w ∈ zeckendorfLang ∧ valF w = n := by
  refine ⟨repF n, ⟨repF_mem n, valF_repF n⟩, ?_⟩
  rintro w ⟨hw, rfl⟩
  exact (repF_valF hw).symm

/-- The Fibonacci representation of $0$ is the empty word $\varepsilon$. -/
@[simp, grind =]
theorem repF_zero : repF 0 = [] := by
  have hmem : ([] : List (Fin 2)) ∈ zeckendorfLang := by simp [mem_zeckendorfLang_iff]
  simpa using repF_valF hmem

/-- The unsigned Fibonacci valuation $\mathrm{val}_{\mathcal{F}}$ is an increasing bijection from
$(S, <_{\mathrm{rad}})$ to $(\mathbb{N}, <)$. -/
theorem lem_valF_is_increasing :
    Function.Bijective (fun w : zeckendorfLang ↦ valF w.1) ∧
      ∀ ⦃u v : List (Fin 2)⦄, u ∈ zeckendorfLang → v ∈ zeckendorfLang →
        (radixLt u v ↔ valF u < valF v) := by
  refine ⟨lem_Fibo_bijection, ?_⟩
  intro u v hu hv
  have hmono : ∀ ⦃a b : List (Fin 2)⦄,
      a ∈ zeckendorfLang → b ∈ zeckendorfLang → radixLt a b → valF a < valF b := by
    intro a b ha hb hr
    rcases (radixLt_iff a b).mp hr with hlen | ⟨hlen, hlex⟩
    · have hb_ne : b ≠ [] := List.length_pos_iff.mp (by omega)
      have ha_lt := valF_lt_fibSeq_of_not_one_one_infix (mem_zeckendorfLang_iff.mp ha).1
      have hb_ge := fibSeq_pred_le_valF_of_mem_zeckendorfLang hb hb_ne
      have hfib : fibSeq a.length ≤ fibSeq (b.length - 1) := fibSeq_mono (by omega)
      omega
    · exact valF_lt_of_lt_of_length_eq hlen (mem_zeckendorfLang_iff.mp ha).1
        (mem_zeckendorfLang_iff.mp hb).1 hlex
  constructor
  · exact hmono hu hv
  · intro hlt
    rcases radixLt_trichotomous u v with hr | rfl | hr
    · exact hr
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono hv hu hr)).elim

/-- The Zeckendorf representation map $\mathrm{rep}_{\mathcal{F}}$ is strictly increasing from
$(\mathbb{N}, <)$ to $(S, <_{\mathrm{rad}})$. -/
theorem repF_radixLt_iff {m n : ℕ} :
    radixLt (repF m) (repF n) ↔ m < n := by
  rw [lem_valF_is_increasing.2 (repF_mem m) (repF_mem n), valF_repF, valF_repF]

/-- The Zeckendorf representation map $\mathrm{rep}_{\mathcal{F}}$ is strictly increasing with
respect to Mathlib's `List.Shortlex (· < ·)`. -/
theorem repF_shortlex_iff {m n : ℕ} :
    List.Shortlex (· < ·) (repF m) (repF n) ↔ m < n :=
  repF_radixLt_iff

/-- `radixLt` is a strict total order on `List (Fin n)` (parameterized explicitly by `radixLt` so
it never conflicts with `List`'s lexicographic `LinearOrder`). -/
instance instIsStrictTotalOrderRadixLt {n : ℕ} : IsStrictTotalOrder (List (Fin n)) radixLt where
  irrefl := radixLt_irrefl
  trans _ _ _ := radixLt_trans
  trichotomous u v h1 h2 := ((radixLt_trichotomous u v).resolve_left h1).resolve_right h2

/-- Bundled strict-order isomorphism `(S, <_{\mathrm{rad}}) ≃r (ℕ, <)` induced by
$\mathrm{val}_{\mathcal{F}}$. -/
noncomputable def valFRelIso :
    (fun u v : zeckendorfLang ↦ radixLt u.1 v.1) ≃r (· < · : ℕ → ℕ → Prop) where
  toEquiv := valFEquiv
  map_rel_iff' := by
    intro u v
    exact (lem_valF_is_increasing.2 u.2 v.2).symm

/-- Underlying equivalence of `valFRelIso` is `valFEquiv`. -/
@[simp]
theorem valFRelIso_toEquiv : valFRelIso.toEquiv = valFEquiv := by rfl

/-- Applying `valFRelIso` evaluates `valF` on the underlying word. -/
@[simp, grind =]
theorem valFRelIso_apply (w : zeckendorfLang) : valFRelIso w = valF w.1 := by rfl

/-- Underlying word of `valFRelIso.symm n` is `repF n`. -/
@[simp, grind =]
theorem coe_valFRelIso_symm_apply (n : ℕ) :
    (valFRelIso.symm n : List (Fin 2)) = repF n := by rfl

/-! ### 3. Canonical bridge to `Mathlib`'s `Nat.zeckendorf` -/

/-- Decreasing list of shifted `Mathlib` Fibonacci indices (`Nat.fib (i + 2) = fibSeq i`) extracted
from the `1`-digits of a binary word $w = w_{k-1} \cdots w_0$. -/
def zeckendorfIndices : List (Fin 2) → List ℕ
  | [] => []
  | a :: u => if a = 1 then (u.length + 2) :: zeckendorfIndices u else zeckendorfIndices u

/-- Definitional unfolding of `zeckendorfIndices`. -/
theorem zeckendorfIndices_def (w : List (Fin 2)) :
    zeckendorfIndices w = match w with
      | [] => []
      | a :: u =>
        if a = 1 then (u.length + 2) :: zeckendorfIndices u else zeckendorfIndices u := by
  cases w <;> rfl

/-- `zeckendorfIndices` of the empty word is empty. -/
@[simp, grind =]
theorem zeckendorfIndices_nil : zeckendorfIndices [] = [] := by rfl

/-- `zeckendorfIndices` on `a :: u`. -/
@[simp, grind =]
theorem zeckendorfIndices_cons (a : Fin 2) (u : List (Fin 2)) :
    zeckendorfIndices (a :: u) =
      if a = 1 then (u.length + 2) :: zeckendorfIndices u else zeckendorfIndices u := by rfl

/-- Summing `Nat.fib` over `zeckendorfIndices w` recovers `valF w` for every binary word `w`. -/
@[simp, grind =]
theorem sum_map_fib_zeckendorfIndices (w : List (Fin 2)) :
    ((zeckendorfIndices w).map Nat.fib).sum = valF w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp [ih]
    · simp [ih, fibSeq_def]

/-- Every index in `zeckendorfIndices u` is bounded above by `u.length + 1`. -/
private theorem le_length_add_one_of_mem_zeckendorfIndices :
    ∀ {u : List (Fin 2)} {k : ℕ}, k ∈ zeckendorfIndices u → k ≤ u.length + 1
  | [], _, hk => by simp at hk
  | a :: u, k, hk => by
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp only [zeckendorfIndices_cons, Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte] at hk
      have h := le_length_add_one_of_mem_zeckendorfIndices hk
      simp only [List.length_cons]
      omega
    · simp only [zeckendorfIndices_cons, ↓reduceIte, List.mem_cons] at hk
      rcases hk with rfl | hk
      · simp
      · have h := le_length_add_one_of_mem_zeckendorfIndices hk
        simp only [List.length_cons]
        omega

/-- For every `11`-free binary word `w`, `zeckendorfIndices w` is a valid `Mathlib` Zeckendorf
representation (`List.IsZeckendorfRep`). -/
theorem isZeckendorfRep_zeckendorfIndices_of_not_one_one_infix :
    ∀ {w : List (Fin 2)}, ¬ [(1 : Fin 2), 1] <:+: w → (zeckendorfIndices w).IsZeckendorfRep
  | [], _ => List.IsZeckendorfRep_nil
  | [a], _ => by
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp
  | a :: b :: t, hw => by
    have hbt : ¬ [(1 : Fin 2), 1] <:+: b :: t := not_one_one_infix_of_cons hw
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simpa using isZeckendorfRep_zeckendorfIndices_of_not_one_one_infix hbt
    · rcases fin2_eq_zero_or_one b with rfl | rfl
      · have ht : ¬ [(1 : Fin 2), 1] <:+: t := not_one_one_infix_of_cons hbt
        have iht := isZeckendorfRep_zeckendorfIndices_of_not_one_one_infix ht
        simp only [zeckendorfIndices_cons, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_ne_self,
          List.length_cons, List.isZeckendorfRep_cons_iff]
        refine ⟨by omega, ?_, iht⟩
        intro m hm
        have hle := le_length_add_one_of_mem_zeckendorfIndices (List.mem_of_mem_head? hm)
        omega
      · exact (hw ⟨[], t, rfl⟩).elim

/-- For every word $w \in S$ in the Zeckendorf language, `zeckendorfIndices w` satisfies
`List.IsZeckendorfRep`. -/
theorem isZeckendorfRep_zeckendorfIndices {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) :
    (zeckendorfIndices w).IsZeckendorfRep :=
  isZeckendorfRep_zeckendorfIndices_of_not_one_one_infix (mem_zeckendorfLang_iff.mp hw).1

/-- For every word $w \in S$, `zeckendorfIndices w` agrees with `(valF w).zeckendorf`. -/
theorem zeckendorfIndices_eq_zeckendorf_valF {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) :
    zeckendorfIndices w = (valF w).zeckendorf := by
  have h := Nat.zeckendorf_sum_fib (isZeckendorfRep_zeckendorfIndices hw)
  rw [sum_map_fib_zeckendorfIndices] at h
  exact h.symm

/-- Canonical bridge between `repF` and `Nat.zeckendorf`: for every $n \in \mathbb{N}$,
`zeckendorfIndices (repF n) = n.zeckendorf`. -/
@[simp, grind =]
theorem zeckendorfIndices_repF (n : ℕ) :
    zeckendorfIndices (repF n) = n.zeckendorf := by
  have h := zeckendorfIndices_eq_zeckendorf_valF (repF_mem n)
  rwa [valF_repF] at h

/-- Compatibility with `Nat.zeckendorfEquiv`: `Nat.zeckendorfEquiv.symm` sends
`⟨zeckendorfIndices w, ...⟩` back to `valF w`. -/
@[simp]
theorem zeckendorfEquiv_symm_zeckendorfIndices {w : List (Fin 2)} (hw : w ∈ zeckendorfLang) :
    Nat.zeckendorfEquiv.symm ⟨zeckendorfIndices w, isZeckendorfRep_zeckendorfIndices hw⟩ =
      valF w := by
  exact sum_map_fib_zeckendorfIndices w

/-- Canonical bridge with `Nat.zeckendorfOrderIso`: for every $n \in \mathbb{N}$, the underlying
index list of `Nat.zeckendorfOrderIso n` equals `zeckendorfIndices (repF n)`. -/
theorem coe_zeckendorfOrderIso_eq_zeckendorfIndices_repF (n : ℕ) :
    (Nat.zeckendorfOrderIso n : List ℕ) = zeckendorfIndices (repF n) := by
  rw [Nat.coe_zeckendorfOrderIso_apply, zeckendorfIndices_repF]

/-- Compatibility with `Nat.zeckendorfOrderIso.symm`: evaluating `Nat.zeckendorfOrderIso.symm`
on `⟨zeckendorfIndices w, ...⟩` recovers `valF w`. -/
theorem zeckendorfOrderIso_symm_zeckendorfIndices {w : List (Fin 2)}
    (hw : w ∈ zeckendorfLang) :
    Nat.zeckendorfOrderIso.symm
        ⟨zeckendorfIndices w, isZeckendorfRep_zeckendorfIndices hw⟩ =
      valF w := by
  rw [Nat.zeckendorfOrderIso_symm_apply, zeckendorfEquiv_symm_zeckendorfIndices hw]

/-- Order bridge between `zeckendorfIndices` (under lexicographic `<`, matching
`Nat.zeckendorfOrderIso`) and `radixLt` on `zeckendorfLang`. -/
theorem zeckendorfIndices_lt_iff_radixLt {u v : List (Fin 2)} (hu : u ∈ zeckendorfLang)
    (hv : v ∈ zeckendorfLang) :
    zeckendorfIndices u < zeckendorfIndices v ↔ radixLt u v := by
  rw [zeckendorfIndices_eq_zeckendorf_valF hu, zeckendorfIndices_eq_zeckendorf_valF hv,
    Nat.zeckendorf_lt_iff, lem_valF_is_increasing.2 hu hv]

/-! ### 4. Verification of Fibonacci representations for $0 \le n \le 29$ -/

/-- Auxiliary deduction of `repF p.1 = p.2` across a finite table of `(n, w)` pairs. -/
private theorem forall_repF_eq_of_forall_mem {l : List (ℕ × List (Fin 2))}
    (hl : ∀ p ∈ l, p.2 ∈ zeckendorfLang ∧ valF p.2 = p.1) :
    ∀ p ∈ l, repF p.1 = p.2 := by
  intro p hp
  rcases hl p hp with ⟨hw, hval⟩
  rw [← hval]
  exact repF_valF hw

/-- Verification of all $30$ Fibonacci representations $\mathrm{rep}_{\mathcal{F}}(n)$ for
$0 \le n \le 29$. -/
theorem table_repF_check :
    ∀ p ∈ ([
      (0, []), (1, [1]), (2, [1, 0]), (3, [1, 0, 0]), (4, [1, 0, 1]),
      (5, [1, 0, 0, 0]), (6, [1, 0, 0, 1]), (7, [1, 0, 1, 0]),
      (8, [1, 0, 0, 0, 0]), (9, [1, 0, 0, 0, 1]), (10, [1, 0, 0, 1, 0]),
      (11, [1, 0, 1, 0, 0]), (12, [1, 0, 1, 0, 1]), (13, [1, 0, 0, 0, 0, 0]),
      (14, [1, 0, 0, 0, 0, 1]), (15, [1, 0, 0, 0, 1, 0]), (16, [1, 0, 0, 1, 0, 0]),
      (17, [1, 0, 0, 1, 0, 1]), (18, [1, 0, 1, 0, 0, 0]), (19, [1, 0, 1, 0, 0, 1]),
      (20, [1, 0, 1, 0, 1, 0]), (21, [1, 0, 0, 0, 0, 0, 0]), (22, [1, 0, 0, 0, 0, 0, 1]),
      (23, [1, 0, 0, 0, 0, 1, 0]), (24, [1, 0, 0, 0, 1, 0, 0]), (25, [1, 0, 0, 0, 1, 0, 1]),
      (26, [1, 0, 0, 1, 0, 0, 0]), (27, [1, 0, 0, 1, 0, 0, 1]), (28, [1, 0, 0, 1, 0, 1, 0]),
      (29, [1, 0, 1, 0, 0, 0, 0])] : List (ℕ × List (Fin 2))),
      repF p.1 = p.2 :=
  forall_repF_eq_of_forall_mem (by decide)

end Papers.arxiv_2205_02574
