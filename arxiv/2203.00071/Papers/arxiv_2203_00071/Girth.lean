/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec,
   "A graph related to the sum of element orders of a finite group", arXiv:2203.00071 (v1),
   https://arxiv.org/abs/2203.00071. Original paper copyright (c) 2021-2022 Mihai-Silviu Lazorec,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2203_00071.Bipartite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Girth and Acyclicity of $\psi_G$ for Finite Cyclic Groups

This module formalizes Corollary 2.6 and all sub-case girth characterizations from its proof in
Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*
(`arXiv:2203.00071v1`, Section 2, lines 556–576).

For any finite cyclic group $G$, the extended girth of $\psi_G$ takes values solely in
$\{3, 4, 8, \infty\}$ (`Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_mem`), equivalently
the `ℕ`-valued girth (`0` when acyclic) lies in $\{0, 3, 4, 8\}$
(`Papers.arxiv_2203_00071.girth_psiDivisibilityGraph_mem`). Rather than relying on external
computer-algebra case enumeration for $C_{p^3 q^2}$ and $C_{p^3 q^3}$, the proof analyzes the
spanning coprime-product subgraph $E_0$ (the $1$-subdivision of $K_{\alpha, \beta}$) uniformly
across all $1 \le \alpha, \beta \le 3$:
- Any mixed-to-mixed cross-divisibility edge yields a triangle (`egirth = 3`).
- In the absence of mixed-to-mixed edges, $\psi_G$ is bipartite (`4 ≤ egirth`); any strict
  pure-to-mixed cross-divisibility $\psi(p^a) \mid \psi(q^d)$ ($1 \le a < c \le \alpha$) or
  $\psi(q^b) \mid \psi(p^c)$ ($1 \le b < d \le \beta$) yields an explicit $4$-cycle (`egirth = 4`).
- When no cross-divisibility holds at all, $\psi_G \cong E_0$, which is acyclic (`egirth = ⊤`) if
  $\min(\alpha, \beta) = 1$ and has `egirth = 8` if $2 \le \alpha, \beta \le 3$.

For $G \cong C_{p^2 q^2}$ ($p \ne q$ primes), both unconditional sub-theorems (for `¬ HoldsP1 p q`
and for `HoldsP1 p q` without simultaneous $\psi(p) \mid \psi(q^2) \land \psi(q) \mid \psi(p^2)$)
and the conditional dichotomy under `Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture` are
provided, while the main set-membership theorem `egirth_psiDivisibilityGraph_mem` and the full
forest characterization `isAcyclic_psiDivisibilityGraph_iff` hold unconditionally in Lean under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_prime_pow`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_prime_pow_le_twelve`: acyclicity and
  `egirth = ⊤` for $C_{p^\alpha}$ ($\alpha \le 12$).
- `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_pq`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_pq`: acyclicity and `egirth = ⊤` for
  $C_{pq}$.
- `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q_of_dvd`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q_of_not_dvd`: exact extended girth
  (`4` vs `⊤`) for $C_{p^2 q}$.
- `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p3q_of_dvd`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p3q_of_not_dvd`: exact extended girth
  (`4` vs `⊤`) for $C_{p^3 q}$.
- `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_not_holdsP1`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual`,
  `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_noMutualDvd`: unconditional and
  conditional extended girth characterizations (`4` vs `8`) for $C_{p^2 q^2}$.
- `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_two_primes_two_le_mem`: for
  $C_{p^\alpha q^\beta}$ with $2 \le \alpha, \beta \le 3$,
  $\mathrm{egirth}(\psi_G) \in \{3, 4, 8\}$.
- `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_mem`,
  `Papers.arxiv_2203_00071.girth_psiDivisibilityGraph_mem`: Corollary 2.6
  ($\mathrm{egirth}(\psi_G) \in \{3, 4, 8, \top\}$ and
  $\mathrm{girth}(\psi_G) \in \{0, 3, 4, 8\}$ for every finite cyclic group $G$).
- `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_iff`: unconditional exact
  characterization of acyclicity of $\psi_G$ across all finite cyclic groups $G$.
- `Papers.arxiv_2203_00071.egirth_and_girth_psiDivisibilityGraph_zmod_thirty`,
  `Papers.arxiv_2203_00071.egirth_and_girth_psiDivisibilityGraph_zmod_twenty`,
  `Papers.arxiv_2203_00071.egirth_and_girth_psiDivisibilityGraph_zmod_441`,
  `Papers.arxiv_2203_00071.egirth_and_girth_psiDivisibilityGraph_zmod_six`: concrete finite
  cyclic groups attaining all four girth values $3$, $4$, $8$, and $\infty$.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`):
  - Section 2, Corollary 2.6 and its proof, lines 556–576:
    `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_prime_pow`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_prime_pow_le_twelve`,
    `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_pq`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_pq`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q_of_dvd`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q_of_not_dvd`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p3q_of_dvd`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p3q_of_not_dvd`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_not_holdsP1`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_p2q2_of_noMutualDvd`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_two_primes_two_le_mem`,
    `Papers.arxiv_2203_00071.egirth_psiDivisibilityGraph_mem`,
    `Papers.arxiv_2203_00071.girth_psiDivisibilityGraph_mem`,
    `Papers.arxiv_2203_00071.isAcyclic_psiDivisibilityGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. General Cycle, Bipartite-Parity, and Girth Helpers -/

section GraphGirthHelpers

private lemma exists_two_neighbors_mem_support_of_isCycle {V : Type*} {Γ : SimpleGraph V}
    {v₀ x : V} {c : Γ.Walk v₀ v₀} (hc : c.IsCycle) (hx : x ∈ c.support) :
    ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ Γ.Adj x y₁ ∧ Γ.Adj x y₂ := by
  classical
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  exact ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate,
    (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support 1),
    (c.mem_support_rotate_iff x hx).mp (c'.getVert_mem_support (c'.length - 1)),
    c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩

private lemma coloring_two_walk_parity {V : Type*} {Γ : SimpleGraph V}
    (col : Γ.Coloring (Fin 2)) {u v : V} (w : Γ.Walk u v) :
    (col v).val % 2 = ((col u).val + w.length) % 2 := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    have hne : col a ≠ col b := col.valid hadj
    have ha : (col a).val < 2 := (col a).isLt
    have hb : (col b).val < 2 := (col b).isLt
    have hab : (col a).val ≠ (col b).val := fun heq ↦ hne (Fin.ext heq)
    rw [SimpleGraph.Walk.length_cons, ih]
    omega

private lemma even_length_closed_walk_of_isBipartite {V : Type*} {Γ : SimpleGraph V}
    (hbip : Γ.IsBipartite) {u : V} (w : Γ.Walk u u) : w.length % 2 = 0 := by
  obtain ⟨col⟩ := hbip
  have hpar := coloring_two_walk_parity col w
  have hu : (col u).val < 2 := (col u).isLt
  omega

private lemma four_le_egirth_of_isBipartite {V : Type*} {Γ : SimpleGraph V}
    (hbip : Γ.IsBipartite) : (4 : ℕ∞) ≤ Γ.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hev : w.length % 2 = 0 := even_length_closed_walk_of_isBipartite hbip w
  have h4 : 4 ≤ w.length := by omega
  exact_mod_cast h4

private lemma egirth_cycleGraph_le (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).egirth ≤ (n + 3 : ℕ) := by
  simpa using (SimpleGraph.cycleGraph.isCycle_cycle (n := n)).egirth_le_length

private lemma egirth_le_four_of_quad {V : Type*} {Γ : SimpleGraph V} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha01 : Γ.Adj v₀ v₁) (ha12 : Γ.Adj v₁ v₂) (ha23 : Γ.Adj v₂ v₃) (ha30 : Γ.Adj v₃ v₀) :
    Γ.egirth ≤ 4 := by
  let f : Fin 4 → V
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, h01.symm, h02.symm, h03.symm,
      h12.symm, h13.symm, h23.symm]
  have hcontain : SimpleGraph.IsContained (SimpleGraph.cycleGraph 4) Γ := by
    refine ⟨⟨⟨f, fun {i j} hadj ↦ ?_⟩, hinj⟩⟩
    rw [SimpleGraph.cycleGraph_adj] at hadj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hadj (by decide)
      | exact ha01
      | exact ha01.symm
      | exact ha12
      | exact ha12.symm
      | exact ha23
      | exact ha23.symm
      | exact ha30
      | exact ha30.symm
  exact le_trans hcontain.egirth_le (by simpa using egirth_cycleGraph_le 1)

private lemma girth_eq_of_egirth_eq_natCast {V : Type*} {Γ : SimpleGraph V} {k : ℕ}
    (h : Γ.egirth = (k : ℕ∞)) : Γ.girth = k := by
  have hna : ¬ Γ.IsAcyclic :=
    SimpleGraph.egirth_eq_top.not.mp (by rw [h]; exact ENat.natCast_ne_top k)
  obtain ⟨a, w, hw, hg⟩ := SimpleGraph.exists_girth_eq_length.mpr hna
  have h1 : (k : ℕ∞) ≤ (Γ.girth : ℕ∞) := by
    rw [← h, hg]
    exact hw.egirth_le_length
  have h2 : (Γ.girth : ℕ∞) ≤ (k : ℕ∞) := h ▸ SimpleGraph.natCast_girth_le_egirth
  exact Nat.cast_inj.mp (le_antisymm h2 h1)

end GraphGirthHelpers

/-! ### 2. Acyclicity in the Prime-Power Case ($\alpha \le 12$) -/

section PrimePowerGirth

private lemma prime_pow_exp_adj_le_twelve {a b : ℕ} (ha1 : 1 ≤ a) (ha12 : a ≤ 12)
    (hb1 : 1 ≤ b) (hb12 : b ≤ 12)
    (hadj : (a < b ∧ 2 * a + 1 ∣ 2 * b + 1) ∨ (b < a ∧ 2 * b + 1 ∣ 2 * a + 1)) :
    (a = 1 ∧ (b = 4 ∨ b = 7 ∨ b = 10)) ∨
      (a = 2 ∧ (b = 7 ∨ b = 12)) ∨
      (a = 3 ∧ b = 10) ∨
      (a = 4 ∧ b = 1) ∨
      (a = 7 ∧ (b = 1 ∨ b = 2)) ∨
      (a = 10 ∧ (b = 1 ∨ b = 3)) ∨
      (a = 12 ∧ b = 2) := by
  interval_cases a <;> interval_cases b <;> revert hadj <;> decide

private lemma isAcyclic_cyclicDivisorPsiGraph_prime_pow {p α : ℕ} (hp : p.Prime)
    (hα12 : α ≤ 12) : (cyclicDivisorPsiGraph (p ^ α)).IsAcyclic := by
  intro v₀ c hc
  let P : ℕ → Prop := fun a ↦ ∃ u ∈ c.support, u.1.factorization p = a
  have hstep : ∀ a, P a → 1 ≤ a ∧ a ≤ 12 ∧ ∃ b₁ b₂, b₁ ≠ b₂ ∧ P b₁ ∧ P b₂ ∧
      ((a = 1 ∧ (b₁ = 4 ∨ b₁ = 7 ∨ b₁ = 10)) ∨ (a = 2 ∧ (b₁ = 7 ∨ b₁ = 12)) ∨
        (a = 3 ∧ b₁ = 10) ∨ (a = 4 ∧ b₁ = 1) ∨ (a = 7 ∧ (b₁ = 1 ∨ b₁ = 2)) ∨
        (a = 10 ∧ (b₁ = 1 ∨ b₁ = 3)) ∨ (a = 12 ∧ b₁ = 2)) ∧
      ((a = 1 ∧ (b₂ = 4 ∨ b₂ = 7 ∨ b₂ = 10)) ∨ (a = 2 ∧ (b₂ = 7 ∨ b₂ = 12)) ∨
        (a = 3 ∧ b₂ = 10) ∨ (a = 4 ∧ b₂ = 1) ∨ (a = 7 ∧ (b₂ = 1 ∨ b₂ = 2)) ∨
        (a = 10 ∧ (b₂ = 1 ∨ b₂ = 3)) ∨ (a = 12 ∧ b₂ = 2)) := by
    rintro a ⟨u, hu_mem, rfl⟩
    obtain ⟨au, ha1, haα, hua, hfu⟩ := nontrivialDivisor_prime_pow_eq hp u
    rw [hfu]
    have ha12 : au ≤ 12 := le_trans haα hα12
    obtain ⟨y₁, y₂, hy_ne, hy₁_mem, hy₂_mem, hadj₁, hadj₂⟩ :=
      exists_two_neighbors_mem_support_of_isCycle hc hu_mem
    obtain ⟨b₁, hb₁1, hb₁α, hy₁b, hfy₁⟩ := nontrivialDivisor_prime_pow_eq hp y₁
    obtain ⟨b₂, hb₂1, hb₂α, hy₂b, hfy₂⟩ := nontrivialDivisor_prime_pow_eq hp y₂
    have hb_ne : b₁ ≠ b₂ := fun hbe ↦ hy_ne (Subtype.ext (by rw [hy₁b, hy₂b, hbe]))
    have h_odd : ∀ {w : NontrivialDivisor (p ^ α)} {bw : ℕ},
        1 ≤ bw → bw ≤ α → w.1 = p ^ bw → (cyclicDivisorPsiGraph (p ^ α)).Adj u w →
        (au < bw ∧ 2 * au + 1 ∣ 2 * bw + 1) ∨ (bw < au ∧ 2 * bw + 1 ∣ 2 * au + 1) := by
      intro w bw _ _ hwb hadj
      rw [cyclicDivisorPsiGraph_adj] at hadj
      rcases hadj with ⟨_, hlt, hpsi⟩ | ⟨_, hlt, hpsi⟩
      · refine Or.inl ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hwb ▸ hlt), ?_⟩
        rwa [hua, hwb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      · refine Or.inr ⟨(Nat.pow_lt_pow_iff_right hp.one_lt).mp (hua ▸ hwb ▸ hlt), ?_⟩
        rwa [hua, hwb, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
    exact ⟨ha1, ha12, b₁, b₂, hb_ne, ⟨y₁, hy₁_mem, hfy₁⟩, ⟨y₂, hy₂_mem, hfy₂⟩,
      prime_pow_exp_adj_le_twelve ha1 ha12 hb₁1 (le_trans hb₁α hα12)
        (h_odd hb₁1 hb₁α hy₁b hadj₁),
      prime_pow_exp_adj_le_twelve ha1 ha12 hb₂1 (le_trans hb₂α hα12)
        (h_odd hb₂1 hb₂α hy₂b hadj₂)⟩
  have hn4 : ¬ P 4 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, h2⟩ := hstep 4 h; omega
  have hn5 : ¬ P 5 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, _⟩ := hstep 5 h; omega
  have hn6 : ¬ P 6 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, _⟩ := hstep 6 h; omega
  have hn8 : ¬ P 8 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, _⟩ := hstep 8 h; omega
  have hn9 : ¬ P 9 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, _⟩ := hstep 9 h; omega
  have hn11 : ¬ P 11 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, _⟩ := hstep 11 h; omega
  have hn12 : ¬ P 12 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, h2⟩ := hstep 12 h; omega
  have hn3 : ¬ P 3 := fun h ↦ by obtain ⟨_, _, b₁, b₂, hne, _, _, h1, h2⟩ := hstep 3 h; omega
  have hn2 : ¬ P 2 := fun h ↦ by
    obtain ⟨_, _, b₁, b₂, hne, hp1, hp2, h1, h2⟩ := hstep 2 h
    have hb₁7 : b₁ = 7 := (by omega : b₁ = 7 ∨ b₁ = 12).resolve_right fun hr ↦ hn12 (hr ▸ hp1)
    have hb₂7 : b₂ = 7 := (by omega : b₂ = 7 ∨ b₂ = 12).resolve_right fun hr ↦ hn12 (hr ▸ hp2)
    exact hne (hb₁7.trans hb₂7.symm)
  have hn7 : ¬ P 7 := fun h ↦ by
    obtain ⟨_, _, b₁, b₂, hne, hp1, hp2, h1, h2⟩ := hstep 7 h
    have hb₁1 : b₁ = 1 := (by omega : b₁ = 1 ∨ b₁ = 2).resolve_right fun hr ↦ hn2 (hr ▸ hp1)
    have hb₂1 : b₂ = 1 := (by omega : b₂ = 1 ∨ b₂ = 2).resolve_right fun hr ↦ hn2 (hr ▸ hp2)
    exact hne (hb₁1.trans hb₂1.symm)
  have hn10 : ¬ P 10 := fun h ↦ by
    obtain ⟨_, _, b₁, b₂, hne, hp1, hp2, h1, h2⟩ := hstep 10 h
    have hb₁1 : b₁ = 1 := (by omega : b₁ = 1 ∨ b₁ = 3).resolve_right fun hr ↦ hn3 (hr ▸ hp1)
    have hb₂1 : b₂ = 1 := (by omega : b₂ = 1 ∨ b₂ = 3).resolve_right fun hr ↦ hn3 (hr ▸ hp2)
    exact hne (hb₁1.trans hb₂1.symm)
  have hn1 : ¬ P 1 := fun h ↦ by
    obtain ⟨_, _, b₁, _, _, hp1, _, h1, _⟩ := hstep 1 h
    rcases (by omega : b₁ = 4 ∨ b₁ = 7 ∨ b₁ = 10) with rfl | rfl | rfl
    · exact hn4 hp1
    · exact hn7 hp1
    · exact hn10 hp1
  have hv₀_P : P (v₀.1.factorization p) := ⟨v₀, c.start_mem_support, rfl⟩
  obtain ⟨hge1, hle12, _⟩ := hstep _ hv₀_P
  interval_cases (v₀.1.factorization p) <;> contradiction

/-- For any prime $p$, exponent $\alpha \le 12$, and finite cyclic group $G$ of order $p^\alpha$,
the $\psi$-divisibility graph $\psi_G$ is acyclic. -/
theorem isAcyclic_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p α : ℕ} (hp : p.Prime) (hα12 : α ≤ 12) (hG : Nat.card G = p ^ α) :
    (psiDivisibilityGraph G).IsAcyclic :=
  (cyclicPsiDivisibilityGraphIso hG).isAcyclic_iff.mpr
    (isAcyclic_cyclicDivisorPsiGraph_prime_pow hp hα12)

/-- For any prime $p$, exponent $\alpha \le 12$, and finite cyclic group $G$ of order $p^\alpha$,
the extended girth of $\psi_G$ is $\top$. -/
theorem egirth_psiDivisibilityGraph_prime_pow_le_twelve {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p α : ℕ} (hp : p.Prime) (hα12 : α ≤ 12) (hG : Nat.card G = p ^ α) :
    (psiDivisibilityGraph G).egirth = ⊤ :=
  (isAcyclic_psiDivisibilityGraph_prime_pow hp hα12 hG).egirth_eq_top

end PrimePowerGirth

/-! ### 3. Coprime-Product Subgraph $E_0$ and Two-Prime Subcases ($1 \le \alpha, \beta \le 3$) -/

section TwoPrimeGirth

private def coprimeProdEdgeProp (p q u v : ℕ) : Prop :=
  (u.factorization p = v.factorization p ∧ 1 ≤ u.factorization p ∧
      u.factorization q = 0 ∧ 1 ≤ v.factorization q) ∨
    (u.factorization q = v.factorization q ∧ 1 ≤ u.factorization q ∧
      u.factorization p = 0 ∧ 1 ≤ v.factorization p)

private def coprimeProdDivisorGraph (p q α β : ℕ) :
    SimpleGraph (NontrivialDivisor (p ^ α * q ^ β)) where
  Adj u v := coprimeProdEdgeProp p q u.1 v.1 ∨ coprimeProdEdgeProp p q v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩) | (⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩) <;>
      omega⟩

private lemma nontrivialDivisor_ext_factorization {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {u v : NontrivialDivisor (p ^ α * q ^ β)}
    (hfp : u.1.factorization p = v.1.factorization p)
    (hfq : u.1.factorization q = v.1.factorization q) : u = v := by
  obtain ⟨a₁, b₁, _, _, _, hu, hpu, hqu⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq u
  obtain ⟨a₂, b₂, _, _, _, hv, hpv, hqv⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq v
  apply Subtype.ext
  rw [hu, hv, ← hpu, ← hqu, ← hpv, ← hqv, hfp, hfq]

private lemma coprimeProdDivisorGraph_le {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    coprimeProdDivisorGraph p q α β ≤ cyclicDivisorPsiGraph (p ^ α * q ^ β) := by
  have hone : ∀ {x y : NontrivialDivisor (p ^ α * q ^ β)},
      coprimeProdEdgeProp p q x.1 y.1 →
      x.1 ∣ y.1 ∧ x.1 < y.1 ∧
        Nat.cyclicElementOrderSum x.1 ∣ Nat.cyclicElementOrderSum y.1 := by
    intro x y hprop
    obtain ⟨a₁, b₁, _, _, _, hx, hpx, hqx⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq x
    obtain ⟨a₂, b₂, _, _, _, hy, hpy, hqy⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq y
    dsimp [coprimeProdEdgeProp] at hprop
    rw [hpx, hqx, hpy, hqy] at hprop
    rcases hprop with ⟨rfl, ha₁, rfl, hb₂⟩ | ⟨rfl, hb₁, rfl, ha₂⟩
    · rw [hx, hy]
      simp only [pow_zero, mul_one]
      refine ⟨dvd_mul_right _ _,
        lt_mul_of_one_lt_right (pow_pos hp.pos a₁) (one_lt_pow₀ hq.one_lt (by omega)), ?_⟩
      rw [cyclicOrderSum_prime_pow_mul hp hq hpq a₁ b₂]
      exact dvd_mul_right _ _
    · rw [hx, hy]
      simp only [pow_zero, one_mul]
      refine ⟨dvd_mul_left _ _,
        lt_mul_of_one_lt_left (pow_pos hq.pos b₁) (one_lt_pow₀ hp.one_lt (by omega)), ?_⟩
      rw [cyclicOrderSum_prime_pow_mul hp hq hpq a₂ b₁]
      exact dvd_mul_left _ _
  intro u v hadj
  rw [cyclicDivisorPsiGraph_adj]
  exact hadj.imp hone hone

private lemma isBipartite_coprimeProdDivisorGraph (p q α β : ℕ) :
    (coprimeProdDivisorGraph p q α β).IsBipartite := by
  classical
  refine ⟨⟨fun u ↦
    if 1 ≤ u.1.factorization p ∧ 1 ≤ u.1.factorization q then (1 : Fin 2) else 0,
    fun {u v} hadj ↦ ?_⟩⟩
  change (if 1 ≤ u.1.factorization p ∧ 1 ≤ u.1.factorization q then (1 : Fin 2) else 0) ≠
    if 1 ≤ v.1.factorization p ∧ 1 ≤ v.1.factorization q then 1 else 0
  rcases hadj with (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) |
      (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; decide
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; decide

private lemma coprimeProd_adj_of_pure_p {p q α β : ℕ}
    {u w : NontrivialDivisor (p ^ α * q ^ β)}
    (hq0 : u.1.factorization q = 0)
    (hadj : (coprimeProdDivisorGraph p q α β).Adj u w) :
    w.1.factorization p = u.1.factorization p ∧ 1 ≤ w.1.factorization q := by
  rcases hadj with (⟨h1, _, _, h4⟩ | ⟨_, h2, _, _⟩) | (⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩) <;> omega

private lemma coprimeProd_adj_of_pure_q {p q α β : ℕ}
    {u w : NontrivialDivisor (p ^ α * q ^ β)}
    (hp0 : u.1.factorization p = 0)
    (hadj : (coprimeProdDivisorGraph p q α β).Adj u w) :
    1 ≤ w.1.factorization p ∧ w.1.factorization q = u.1.factorization q := by
  rcases hadj with (⟨_, h2, _, _⟩ | ⟨h1, _, _, h4⟩) | (⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩) <;> omega

private lemma coprimeProd_adj_of_mixed {p q α β : ℕ}
    {u w : NontrivialDivisor (p ^ α * q ^ β)}
    (hp1 : 1 ≤ u.1.factorization p) (hq1 : 1 ≤ u.1.factorization q)
    (hadj : (coprimeProdDivisorGraph p q α β).Adj u w) :
    (w.1.factorization p = u.1.factorization p ∧ w.1.factorization q = 0) ∨
      (w.1.factorization p = 0 ∧ w.1.factorization q = u.1.factorization q) := by
  rcases hadj with (⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩) | (⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩) <;> omega

private lemma coprimeProd_two_step_pure {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x y z : NontrivialDivisor (p ^ α * q ^ β)} (hxz : x ≠ z)
    (hxy : (coprimeProdDivisorGraph p q α β).Adj x y)
    (hyz : (coprimeProdDivisorGraph p q α β).Adj y z) :
    (1 ≤ x.1.factorization p ∧ x.1.factorization q = 0 →
        z.1.factorization p = 0 ∧ 1 ≤ z.1.factorization q) ∧
      (x.1.factorization p = 0 ∧ 1 ≤ x.1.factorization q →
        1 ≤ z.1.factorization p ∧ z.1.factorization q = 0) := by
  refine ⟨fun ⟨hxp, hxq⟩ ↦ ?_, fun ⟨hxp, hxq⟩ ↦ ?_⟩
  · obtain ⟨hyp, hyq⟩ := coprimeProd_adj_of_pure_p hxq hxy
    rcases coprimeProd_adj_of_mixed (hyp ▸ hxp) hyq hyz with ⟨hzp, hzq⟩ | ⟨hzp, hzq⟩
    · exact absurd (nontrivialDivisor_ext_factorization hp hq hpq
        (hyp.symm.trans hzp.symm) (hxq.trans hzq.symm)) hxz
    · exact ⟨hzp, hzq ▸ hyq⟩
  · obtain ⟨hyp, hyq⟩ := coprimeProd_adj_of_pure_q hxp hxy
    rcases coprimeProd_adj_of_mixed hyp (hyq ▸ hxq) hyz with ⟨hzp, hzq⟩ | ⟨hzp, hzq⟩
    · exact ⟨hzp ▸ hyp, hzq⟩
    · exact absurd (nontrivialDivisor_ext_factorization hp hq hpq
        (hxp.trans hzp.symm) (hyq.symm.trans hzq.symm)) hxz

private lemma coprimeProd_exists_pure_cycle {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {w₀ : NontrivialDivisor (p ^ α * q ^ β)}
    {c : (coprimeProdDivisorGraph p q α β).Walk w₀ w₀} (hc : c.IsCycle) :
    ∃ (v₀ : NontrivialDivisor (p ^ α * q ^ β))
      (c' : (coprimeProdDivisorGraph p q α β).Walk v₀ v₀),
      c'.IsCycle ∧ c'.length = c.length ∧
      ((1 ≤ v₀.1.factorization p ∧ v₀.1.factorization q = 0) ∨
        (v₀.1.factorization p = 0 ∧ 1 ≤ v₀.1.factorization q)) := by
  classical
  obtain ⟨a₀, b₀, _, _, hab₀, _, hp₀, hq₀⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq w₀
  by_cases hmix : 1 ≤ a₀ ∧ 1 ≤ b₀
  · let v₀ := c.snd
    have hv₀_mem : v₀ ∈ c.support := c.getVert_mem_support 1
    have hadj : (coprimeProdDivisorGraph p q α β).Adj w₀ v₀ := c.adj_snd hc.not_nil
    refine ⟨v₀, c.rotate v₀ hv₀_mem, hc.rotate hv₀_mem, c.length_rotate v₀ hv₀_mem, ?_⟩
    rcases coprimeProd_adj_of_mixed (hp₀ ▸ hmix.1) (hq₀ ▸ hmix.2) hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨h1, by omega⟩
  · refine ⟨w₀, c, hc, rfl, ?_⟩
    rw [hp₀, hq₀]
    omega

private lemma eight_le_egirth_coprimeProdDivisorGraph {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (8 : ℕ∞) ≤ (coprimeProdDivisorGraph p q α β).egirth := by
  rw [SimpleGraph.le_egirth]
  intro w₀ c hc
  obtain ⟨v₀, c', hc', hlen, hpure⟩ := coprimeProd_exists_pure_cycle hp hq hpq hc
  have h3 : 3 ≤ c'.length := hc'.three_le_length
  have hev : c'.length % 2 = 0 :=
    even_length_closed_walk_of_isBipartite (isBipartite_coprimeProdDivisorGraph p q α β) c'
  have hstep2 : ∀ i, i + 2 ≤ c'.length →
      (1 ≤ (c'.getVert i).1.factorization p ∧ (c'.getVert i).1.factorization q = 0 →
          (c'.getVert (i + 2)).1.factorization p = 0 ∧
            1 ≤ (c'.getVert (i + 2)).1.factorization q) ∧
        ((c'.getVert i).1.factorization p = 0 ∧ 1 ≤ (c'.getVert i).1.factorization q →
          1 ≤ (c'.getVert (i + 2)).1.factorization p ∧
            (c'.getVert (i + 2)).1.factorization q = 0) := fun i hi ↦ by
    have hne : c'.getVert i ≠ c'.getVert (i + 2) := by
      simpa using hc'.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega)
    exact coprimeProd_two_step_pure hp hq hpq hne
      (c'.adj_getVert_succ (by omega))
      (by simpa [Nat.add_assoc] using c'.adj_getVert_succ (i := i + 1) (by omega))
  have hge8 : 8 ≤ c'.length := by
    by_contra hlt8
    have h46 : c'.length = 4 ∨ c'.length = 6 := by omega
    rcases h46 with h4 | h6
    · have hg0 : c'.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero c'
      have hg02_ne : c'.getVert 0 ≠ c'.getVert 2 := by
        intro heq
        rcases hpure with hpP | hpQ
        · have hq2 := (hstep2 0 (by omega)).1 (hg0.symm ▸ hpP)
          rw [← heq, hg0] at hq2
          omega
        · have hp2 := (hstep2 0 (by omega)).2 (hg0.symm ▸ hpQ)
          rw [← heq, hg0] at hp2
          omega
      have hadj01 : (coprimeProdDivisorGraph p q α β).Adj (c'.getVert 0) (c'.getVert 1) :=
        c'.adj_getVert_succ (by omega)
      have hadj12 : (coprimeProdDivisorGraph p q α β).Adj (c'.getVert 1) (c'.getVert 2) :=
        c'.adj_getVert_succ (by omega)
      have hadj23 : (coprimeProdDivisorGraph p q α β).Adj (c'.getVert 2) (c'.getVert 3) :=
        c'.adj_getVert_succ (by omega)
      have hadj30 : (coprimeProdDivisorGraph p q α β).Adj (c'.getVert 3) (c'.getVert 0) := by
        have hpen := c'.adj_penultimate hc'.not_nil
        simpa [SimpleGraph.Walk.penultimate, h4, hg0] using hpen
      have hmix_sum : ∀ y : NontrivialDivisor (p ^ α * q ^ β),
          (coprimeProdDivisorGraph p q α β).Adj (c'.getVert 0) y →
          (coprimeProdDivisorGraph p q α β).Adj y (c'.getVert 2) →
          y.1.factorization p =
              (c'.getVert 0).1.factorization p + (c'.getVert 2).1.factorization p ∧
            y.1.factorization q =
              (c'.getVert 0).1.factorization q + (c'.getVert 2).1.factorization q := by
        intro y ha0 hay
        have hymix : 1 ≤ y.1.factorization p ∧ 1 ≤ y.1.factorization q := by
          rcases hpure with hpP | hpQ
          · obtain ⟨h1, h2⟩ := coprimeProd_adj_of_pure_p (hg0.symm ▸ hpP.2) ha0
            have hp0' : 1 ≤ (c'.getVert 0).1.factorization p := hg0.symm ▸ hpP.1
            exact ⟨by omega, h2⟩
          · obtain ⟨h1, h2⟩ := coprimeProd_adj_of_pure_q (hg0.symm ▸ hpQ.1) ha0
            have hq0' : 1 ≤ (c'.getVert 0).1.factorization q := hg0.symm ▸ hpQ.2
            exact ⟨h1, by omega⟩
        have hc0 := coprimeProd_adj_of_mixed hymix.1 hymix.2 ha0.symm
        have hc2 := coprimeProd_adj_of_mixed hymix.1 hymix.2 hay
        rcases hc0 with ⟨hp0', hq0'⟩ | ⟨hp0', hq0'⟩ <;>
          rcases hc2 with ⟨hp2', hq2'⟩ | ⟨hp2', hq2'⟩
        · exact absurd (nontrivialDivisor_ext_factorization hp hq hpq
            (by omega) (by omega)) hg02_ne
        · omega
        · omega
        · exact absurd (nontrivialDivisor_ext_factorization hp hq hpq
            (by omega) (by omega)) hg02_ne
      obtain ⟨hp1, hq1⟩ := hmix_sum (c'.getVert 1) hadj01 hadj12
      obtain ⟨hp3, hq3⟩ := hmix_sum (c'.getVert 3) hadj30.symm hadj23.symm
      have hg13 : c'.getVert 1 = c'.getVert 3 :=
        nontrivialDivisor_ext_factorization hp hq hpq (hp1.trans hp3.symm) (hq1.trans hq3.symm)
      have hinj : (1 : ℕ) = 3 :=
        hc'.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) hg13
      omega
    · have hg0 : c'.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero c'
      have hg6 : c'.getVert 6 = v₀ := h6 ▸ SimpleGraph.Walk.getVert_length c'
      rcases hpure with hpP | hpQ
      · have h2 := (hstep2 0 (by omega)).1 (hg0.symm ▸ hpP)
        have h4 := (hstep2 2 (by omega)).2 h2
        have h6' := (hstep2 4 (by omega)).1 h4
        rw [hg6] at h6'
        omega
      · have h2 := (hstep2 0 (by omega)).2 (hg0.symm ▸ hpQ)
        have h4 := (hstep2 2 (by omega)).1 h2
        have h6' := (hstep2 4 (by omega)).2 h4
        rw [hg6] at h6'
        omega
  rw [← hlen]
  exact_mod_cast hge8

private lemma isAcyclic_coprimeProdDivisorGraph_of_le_one {p q α β : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hle : α ≤ 1 ∨ β ≤ 1) :
    (coprimeProdDivisorGraph p q α β).IsAcyclic := by
  intro w₀ c hc
  obtain ⟨v₀, c', hc', _, hpure⟩ := coprimeProd_exists_pure_cycle hp hq hpq hc
  have h3 : 3 ≤ c'.length := hc'.three_le_length
  have hg0 : c'.getVert 0 = v₀ := SimpleGraph.Walk.getVert_zero c'
  have hne02 : c'.getVert 0 ≠ c'.getVert 2 := by
    simpa using hc'.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega)
  have hs2 := coprimeProd_two_step_pure hp hq hpq hne02
    (c'.adj_getVert_succ (by omega)) (c'.adj_getVert_succ (i := 1) (by omega))
  rcases hle with hα1 | hβ1
  · have hexQ : ∃ x ∈ c'.support, x.1.factorization p = 0 ∧ 1 ≤ x.1.factorization q := by
      rcases hpure with hpP | hpQ
      · exact ⟨c'.getVert 2, c'.getVert_mem_support 2, hs2.1 (hg0.symm ▸ hpP)⟩
      · exact ⟨v₀, c'.start_mem_support, hpQ⟩
    obtain ⟨x, hx_mem, hxp, _⟩ := hexQ
    obtain ⟨y₁, y₂, hne, _, _, ha1, ha2⟩ := exists_two_neighbors_mem_support_of_isCycle hc' hx_mem
    obtain ⟨hp1, hq1⟩ := coprimeProd_adj_of_pure_q hxp ha1
    obtain ⟨hp2, hq2⟩ := coprimeProd_adj_of_pure_q hxp ha2
    obtain ⟨a₁, _, ha₁α, _, _, _, hfy₁, _⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq y₁
    obtain ⟨a₂, _, ha₂α, _, _, _, hfy₂, _⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq y₂
    exact hne (nontrivialDivisor_ext_factorization hp hq hpq (by omega) (by omega))
  · have hexP : ∃ x ∈ c'.support, 1 ≤ x.1.factorization p ∧ x.1.factorization q = 0 := by
      rcases hpure with hpP | hpQ
      · exact ⟨v₀, c'.start_mem_support, hpP⟩
      · exact ⟨c'.getVert 2, c'.getVert_mem_support 2, hs2.2 (hg0.symm ▸ hpQ)⟩
    obtain ⟨x, hx_mem, _, hxq⟩ := hexP
    obtain ⟨y₁, y₂, hne, _, _, ha1, ha2⟩ := exists_two_neighbors_mem_support_of_isCycle hc' hx_mem
    obtain ⟨hp1, hq1⟩ := coprimeProd_adj_of_pure_p hxq ha1
    obtain ⟨hp2, hq2⟩ := coprimeProd_adj_of_pure_p hxq ha2
    obtain ⟨_, b₁, _, hb₁β, _, _, _, hfy₁⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq y₁
    obtain ⟨_, b₂, _, hb₂β, _, _, _, hfy₂⟩ := nontrivialDivisor_prime_pow_mul_eq hp hq hpq y₂
    exact hne (nontrivialDivisor_ext_factorization hp hq hpq (by omega) (by omega))

private def octExpPair : Fin 8 → ℕ × ℕ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (2, 1)
  | 4 => (2, 0)
  | 5 => (2, 2)
  | 6 => (0, 2)
  | 7 => (1, 2)

private lemma octExpPair_adj_spec (i j : Fin 8) (hadj : (SimpleGraph.cycleGraph 8).Adj i j) :
    ((octExpPair i).1 = (octExpPair j).1 ∧ 1 ≤ (octExpPair i).1 ∧
        (octExpPair i).2 = 0 ∧ 1 ≤ (octExpPair j).2) ∨
      ((octExpPair i).2 = (octExpPair j).2 ∧ 1 ≤ (octExpPair i).2 ∧
        (octExpPair i).1 = 0 ∧ 1 ≤ (octExpPair j).1) ∨
      ((octExpPair j).1 = (octExpPair i).1 ∧ 1 ≤ (octExpPair j).1 ∧
        (octExpPair j).2 = 0 ∧ 1 ≤ (octExpPair i).2) ∨
      ((octExpPair j).2 = (octExpPair i).2 ∧ 1 ≤ (octExpPair j).2 ∧
        (octExpPair j).1 = 0 ∧ 1 ≤ (octExpPair i).1) := by
  fin_cases i <;> fin_cases j <;> revert hadj <;> decide

private lemma cycleGraph_eight_isContained_coprimeProdDivisorGraph {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα2 : 2 ≤ α) (hβ2 : 2 ≤ β) :
    SimpleGraph.IsContained (SimpleGraph.cycleGraph 8)
      (coprimeProdDivisorGraph p q α β) := by
  have hle : ∀ i : Fin 8, (octExpPair i).1 ≤ α ∧ (octExpPair i).2 ≤ β := fun i ↦ by
    have h2 : (octExpPair i).1 ≤ 2 ∧ (octExpPair i).2 ≤ 2 := by fin_cases i <;> decide
    exact ⟨le_trans h2.1 hα2, le_trans h2.2 hβ2⟩
  have hgt1 : ∀ i : Fin 8, 1 < p ^ (octExpPair i).1 * q ^ (octExpPair i).2 := fun i ↦ by
    have hne : (octExpPair i).1 ≠ 0 ∨ (octExpPair i).2 ≠ 0 := by fin_cases i <;> decide
    rcases hne with ha | hb
    · exact lt_of_lt_of_le (one_lt_pow₀ hp.one_lt ha)
        (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
    · exact lt_of_lt_of_le (one_lt_pow₀ hq.one_lt hb)
        (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  let f : Fin 8 → NontrivialDivisor (p ^ α * q ^ β) := fun i ↦
    ⟨p ^ (octExpPair i).1 * q ^ (octExpPair i).2,
      mul_dvd_mul (Nat.pow_dvd_pow p (hle i).1) (Nat.pow_dvd_pow q (hle i).2), hgt1 i⟩
  have hfac_p : ∀ i : Fin 8, (f i).1.factorization p = (octExpPair i).1 := fun i ↦ by
    dsimp [f]
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne',
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq.symm]
  have hfac_q : ∀ i : Fin 8, (f i).1.factorization q = (octExpPair i).2 := fun i ↦ by
    dsimp [f]
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne',
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq]
  have hinj : Function.Injective f := by
    intro i j hij
    have hp_eq : (octExpPair i).1 = (octExpPair j).1 := by
      rw [← hfac_p i, ← hfac_p j, hij]
    have hq_eq : (octExpPair i).2 = (octExpPair j).2 := by
      rw [← hfac_q i, ← hfac_q j, hij]
    fin_cases i <;> fin_cases j <;> simp_all [octExpPair]
  refine ⟨⟨⟨f, fun {i j} hadj ↦ ?_⟩, hinj⟩⟩
  change coprimeProdEdgeProp p q (f i).1 (f j).1 ∨ coprimeProdEdgeProp p q (f j).1 (f i).1
  dsimp [coprimeProdEdgeProp]
  rw [hfac_p i, hfac_q i, hfac_p j, hfac_q j]
  rcases octExpPair_adj_spec i j hadj with h1 | h2 | h3 | h4
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

private lemma egirth_coprimeProdDivisorGraph_eq_eight {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα2 : 2 ≤ α) (hβ2 : 2 ≤ β) :
    (coprimeProdDivisorGraph p q α β).egirth = 8 := by
  have hle : (coprimeProdDivisorGraph p q α β).egirth ≤ 8 :=
    le_trans (cycleGraph_eight_isContained_coprimeProdDivisorGraph hp hq hpq hα2 hβ2).egirth_le
      (by simpa using egirth_cycleGraph_le 5)
  exact le_antisymm hle (eight_le_egirth_coprimeProdDivisorGraph hp hq hpq)

private lemma cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross {p q α β : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα3 : α ≤ 3) (hβ3 : β ≤ 3)
    (hnoP : ∀ a c d, 1 ≤ a → a < c → c ≤ α → 1 ≤ d → d ≤ β →
      ¬ (Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d)))
    (hnoQ : ∀ c b d, 1 ≤ c → c ≤ α → 1 ≤ b → b < d → d ≤ β →
      ¬ (Nat.cyclicElementOrderSum (q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c))) :
    cyclicDivisorPsiGraph (p ^ α * q ^ β) = coprimeProdDivisorGraph p q α β := by
  have hcop_pow : ∀ {r x y : ℕ}, r.Prime → 1 ≤ x → x < y → y ≤ 3 →
      (Nat.cyclicElementOrderSum (r ^ x)).Coprime (Nat.cyclicElementOrderSum (r ^ y)) := by
    intro r x y hr hx1 hxy hy3
    have hc : (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using hr.coprime_cyclicElementOrderSum_one_two
    · simpa using hr.coprime_cyclicElementOrderSum_one_three
    · exact hr.coprime_cyclicElementOrderSum_two_three
  have hone : ∀ {x y : NontrivialDivisor (p ^ α * q ^ β)},
      x.1 ∣ y.1 → x.1 < y.1 →
      Nat.cyclicElementOrderSum x.1 ∣ Nat.cyclicElementOrderSum y.1 →
      coprimeProdEdgeProp p q x.1 y.1 := by
    intro x y hdvd hlt hpsi
    obtain ⟨a₁, b₁, ha₁α, hb₁β, hab₁, hx, hpx, hqx⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq x
    obtain ⟨a₂, b₂, ha₂α, hb₂β, _, hy, hpy, hqy⟩ :=
      nontrivialDivisor_prime_pow_mul_eq hp hq hpq y
    have hdvd' : p ^ a₁ * q ^ b₁ ∣ p ^ a₂ * q ^ b₂ := hx ▸ hy ▸ hdvd
    have ha_le : a₁ ≤ a₂ := by
      have hp_dvd : p ^ a₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_right _ _) hdvd'
      have hc : (p ^ a₁).Coprime (q ^ b₂) := ((Nat.coprime_primes hp hq).mpr hpq).pow a₁ b₂
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hc.dvd_of_dvd_mul_right hp_dvd)
    have hb_le : b₁ ≤ b₂ := by
      have hq_dvd : q ^ b₁ ∣ p ^ a₂ * q ^ b₂ := dvd_trans (dvd_mul_left _ _) hdvd'
      have hc : (q ^ b₁).Coprime (p ^ a₂) := ((Nat.coprime_primes hq hp).mpr hpq.symm).pow b₁ a₂
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hc.dvd_of_dvd_mul_left hq_dvd)
    have hstrict : a₁ < a₂ ∨ b₁ < b₂ := by
      by_contra hnot; push Not at hnot
      rw [hx, hy, le_antisymm ha_le hnot.1, le_antisymm hb_le hnot.2] at hlt
      exact hlt.false
    rw [hx, hy] at hpsi
    rcases eq_or_ne a₂ 0 with rfl | ha₂0
    · exfalso
      have ha₁0 : a₁ = 0 := by omega
      subst ha₁0
      have hb₁1 : 1 ≤ b₁ := by omega
      have hb_lt : b₁ < b₂ := hstrict.resolve_left (lt_irrefl _)
      simp only [pow_zero, one_mul, hq.cyclicElementOrderSum_pow_dvd_iff] at hpsi
      have hb₂3 : b₂ ≤ 3 := le_trans hb₂β hβ3
      have hc : (b₁ = 1 ∧ b₂ = 2) ∨ (b₁ = 1 ∧ b₂ = 3) ∨ (b₁ = 2 ∧ b₂ = 3) := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hpsi (by decide)
    · rcases eq_or_ne b₂ 0 with rfl | hb₂0
      · exfalso
        have hb₁0 : b₁ = 0 := by omega
        subst hb₁0
        have ha₁1 : 1 ≤ a₁ := by omega
        have ha_lt : a₁ < a₂ := hstrict.resolve_right (lt_irrefl _)
        simp only [pow_zero, mul_one, hp.cyclicElementOrderSum_pow_dvd_iff] at hpsi
        have ha₂3 : a₂ ≤ 3 := le_trans ha₂α hα3
        have hc : (a₁ = 1 ∧ a₂ = 2) ∨ (a₁ = 1 ∧ a₂ = 3) ∨ (a₁ = 2 ∧ a₂ = 3) := by omega
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hpsi (by decide)
      · rcases eq_or_ne a₁ 0 with rfl | ha₁0
        · have hb₁1 : 1 ≤ b₁ := by omega
          rcases eq_or_lt_of_le hb_le with rfl | hb_lt
          · dsimp [coprimeProdEdgeProp]
            rw [hpx, hqx, hpy, hqy]
            exact Or.inr ⟨rfl, hb₁1, rfl, by omega⟩
          · exfalso
            simp only [pow_zero, one_mul, cyclicOrderSum_prime_pow_mul hp hq hpq a₂ b₂] at hpsi
            have hc := hcop_pow hq hb₁1 hb_lt (le_trans hb₂β hβ3)
            exact hnoQ a₂ b₁ b₂ (by omega) ha₂α hb₁1 hb_lt hb₂β (hc.dvd_of_dvd_mul_right hpsi)
        · rcases eq_or_ne b₁ 0 with rfl | hb₁0
          · have ha₁1 : 1 ≤ a₁ := by omega
            rcases eq_or_lt_of_le ha_le with rfl | ha_lt
            · dsimp [coprimeProdEdgeProp]
              rw [hpx, hqx, hpy, hqy]
              exact Or.inl ⟨rfl, ha₁1, rfl, by omega⟩
            · exfalso
              simp only [pow_zero, mul_one, cyclicOrderSum_prime_pow_mul hp hq hpq a₂ b₂] at hpsi
              have hc := hcop_pow hp ha₁1 ha_lt (le_trans ha₂α hα3)
              exact hnoP a₁ a₂ b₂ ha₁1 ha_lt ha₂α (by omega) hb₂β (hc.dvd_of_dvd_mul_left hpsi)
          · exfalso
            rcases eq_or_lt_of_le ha_le with rfl | ha_lt
            · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq
                (le_trans ha₁α hα3) (le_trans hb₂β hβ3) (by omega) (by omega)
                le_rfl hb_le hstrict (Or.inl rfl) hpsi
            · rcases eq_or_lt_of_le hb_le with rfl | hb_lt
              · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq
                  (le_trans ha₂α hα3) (le_trans hb₁β hβ3) (by omega) (by omega)
                  ha_le le_rfl hstrict (Or.inr rfl) hpsi
              · rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq ha_lt (le_trans ha₂α hα3)
                  hb_lt (le_trans hb₂β hβ3)] at hpsi
                exact hnoP a₁ a₂ b₂ (by omega) ha_lt ha₂α (by omega) hb₂β hpsi.1
  refine le_antisymm (fun u v hadj ↦ ?_) (coprimeProdDivisorGraph_le hp hq hpq)
  rw [cyclicDivisorPsiGraph_adj] at hadj
  exact hadj.imp (fun ⟨h1, h2, h3⟩ ↦ hone h1 h2 h3) (fun ⟨h1, h2, h3⟩ ↦ hone h1 h2 h3)

private lemma egirth_psiDivisibilityGraph_le_four_of_pow_dvd {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q α β a c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha1 : 1 ≤ a) (hac : a < c) (hcα : c ≤ α) (hd1 : 1 ≤ d) (hdβ : d ≤ β)
    (hG : Nat.card G = p ^ α * q ^ β)
    (hdvd : Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d)) :
    (psiDivisibilityGraph G).egirth ≤ 4 := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  rw [iso.egirth_eq]
  have haα : a ≤ α := le_trans hac.le hcα
  have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
  have hpc_gt1 : 1 < p ^ c := one_lt_pow₀ hp.one_lt (by omega)
  have hqd_gt1 : 1 < q ^ d := one_lt_pow₀ hq.one_lt (by omega)
  let v₀ : NontrivialDivisor (p ^ α * q ^ β) :=
    ⟨p ^ a, dvd_trans (Nat.pow_dvd_pow p haα) (dvd_mul_right _ _), hpa_gt1⟩
  let v₁ : NontrivialDivisor (p ^ α * q ^ β) :=
    ⟨p ^ a * q ^ d, mul_dvd_mul (Nat.pow_dvd_pow p haα) (Nat.pow_dvd_pow q hdβ),
      lt_trans hpa_gt1 (lt_mul_of_one_lt_right (pow_pos hp.pos a) hqd_gt1)⟩
  let v₂ : NontrivialDivisor (p ^ α * q ^ β) :=
    ⟨q ^ d, dvd_trans (Nat.pow_dvd_pow q hdβ) (dvd_mul_left _ _), hqd_gt1⟩
  let v₃ : NontrivialDivisor (p ^ α * q ^ β) :=
    ⟨p ^ c * q ^ d, mul_dvd_mul (Nat.pow_dvd_pow p hcα) (Nat.pow_dvd_pow q hdβ),
      lt_trans hpc_gt1 (lt_mul_of_one_lt_right (pow_pos hp.pos c) hqd_gt1)⟩
  have hfp0 : v₀.1.factorization p = a := by
    dsimp [v₀]; rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hfq0 : v₀.1.factorization q = 0 := by
    dsimp [v₀]; rw [hp.factorization_pow, Finsupp.single_eq_of_ne hpq.symm]
  have hfp1 : v₁.1.factorization p = a := by
    dsimp [v₁]
    rw [Nat.factorization_mul (pow_pos hp.pos a).ne' (pow_pos hq.pos d).ne']
    simp [hp.factorization_pow, hq.factorization_pow, hpq.symm]
  have hfq1 : v₁.1.factorization q = d := by
    dsimp [v₁]
    rw [Nat.factorization_mul (pow_pos hp.pos a).ne' (pow_pos hq.pos d).ne']
    simp [hp.factorization_pow, hq.factorization_pow, hpq]
  have hfp2 : v₂.1.factorization p = 0 := by
    dsimp [v₂]; rw [hq.factorization_pow, Finsupp.single_eq_of_ne hpq]
  have hfq2 : v₂.1.factorization q = d := by
    dsimp [v₂]; rw [hq.factorization_pow, Finsupp.single_eq_same]
  have hfp3 : v₃.1.factorization p = c := by
    dsimp [v₃]
    rw [Nat.factorization_mul (pow_pos hp.pos c).ne' (pow_pos hq.pos d).ne']
    simp [hp.factorization_pow, hq.factorization_pow, hpq.symm]
  have hfq3 : v₃.1.factorization q = d := by
    dsimp [v₃]
    rw [Nat.factorization_mul (pow_pos hp.pos c).ne' (pow_pos hq.pos d).ne']
    simp [hp.factorization_pow, hq.factorization_pow, hpq]
  have h01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization q) h; omega
  have h02 : v₀ ≠ v₂ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization q) h; omega
  have h03 : v₀ ≠ v₃ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization q) h; omega
  have h12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization p) h; omega
  have h13 : v₁ ≠ v₃ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization p) h; omega
  have h23 : v₂ ≠ v₃ := fun h ↦ by have := congrArg (fun x ↦ x.1.factorization p) h; omega
  have ha01 : (cyclicDivisorPsiGraph (p ^ α * q ^ β)).Adj v₀ v₁ :=
    (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_right _ _)
      (lt_mul_of_one_lt_right (pow_pos hp.pos a) hqd_gt1)).mpr
      (by
        change (p ^ a).cyclicElementOrderSum ∣ (p ^ a * q ^ d).cyclicElementOrderSum
        rw [cyclicOrderSum_prime_pow_mul hp hq hpq a d]
        exact dvd_mul_right _ _)
  have ha21 : (cyclicDivisorPsiGraph (p ^ α * q ^ β)).Adj v₂ v₁ :=
    (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_left _ _)
      (lt_mul_of_one_lt_left (pow_pos hq.pos d) hpa_gt1)).mpr
      (by
        change (q ^ d).cyclicElementOrderSum ∣ (p ^ a * q ^ d).cyclicElementOrderSum
        rw [cyclicOrderSum_prime_pow_mul hp hq hpq a d]
        exact dvd_mul_left _ _)
  have ha23 : (cyclicDivisorPsiGraph (p ^ α * q ^ β)).Adj v₂ v₃ :=
    (cyclicDivisorPsiGraph_adj_of_dvd_lt (dvd_mul_left _ _)
      (lt_mul_of_one_lt_left (pow_pos hq.pos d) hpc_gt1)).mpr
      (by
        change (q ^ d).cyclicElementOrderSum ∣ (p ^ c * q ^ d).cyclicElementOrderSum
        rw [cyclicOrderSum_prime_pow_mul hp hq hpq c d]
        exact dvd_mul_left _ _)
  have ha03 : (cyclicDivisorPsiGraph (p ^ α * q ^ β)).Adj v₀ v₃ := by
    have hlt03 : p ^ a < p ^ c * q ^ d :=
      lt_trans (Nat.pow_lt_pow_right hp.one_lt hac)
        (lt_mul_of_one_lt_right (pow_pos hp.pos c) hqd_gt1)
    refine (cyclicDivisorPsiGraph_adj_of_dvd_lt
      (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hac.le) _) hlt03).mpr ?_
    change (p ^ a).cyclicElementOrderSum ∣ (p ^ c * q ^ d).cyclicElementOrderSum
    rw [cyclicOrderSum_prime_pow_mul hp hq hpq c d]
    exact dvd_mul_of_dvd_right hdvd _
  exact egirth_le_four_of_quad h01 h02 h03 h12 h13 h23 ha01 ha21.symm ha23 ha03.symm

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p q$, the
$\psi$-divisibility graph $\psi_G$ is acyclic. -/
theorem isAcyclic_psiDivisibilityGraph_pq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p * q) :
    (psiDivisibilityGraph G).IsAcyclic := by
  have hG' : Nat.card G = p ^ 1 * q ^ 1 := by simpa using hG
  rw [(cyclicPsiDivisibilityGraphIso hG').isAcyclic_iff,
    cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross hp hq hpq (by decide) (by decide)
      (fun a c _ ha1 hac hc1 _ _ ↦ by omega) (fun _ b d _ _ hb1 hbd hd1 ↦ by omega)]
  exact isAcyclic_coprimeProdDivisorGraph_of_le_one hp hq hpq (Or.inl le_rfl)

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p q$, the extended girth
of $\psi_G$ is $\top$. -/
theorem egirth_psiDivisibilityGraph_pq {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p * q) :
    (psiDivisibilityGraph G).egirth = ⊤ :=
  (isAcyclic_psiDivisibilityGraph_pq hp hq hpq hG).egirth_eq_top

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p^2 q$, if
$\psi(p) \mid \psi(q)$, then $\mathrm{egirth}(\psi_G) = 4$. -/
theorem egirth_psiDivisibilityGraph_p2q_of_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hdvd : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) :
    (psiDivisibilityGraph G).egirth = 4 := by
  have hbip := (figure3_isBipartiteWith_p_pow_q hp hq hpq (by decide) hG).isBipartite
  have hG' : Nat.card G = p ^ 2 * q ^ 1 := by simpa using hG
  have hle := egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
    (a := 1) (c := 2) (d := 1) (by decide) (by decide) le_rfl (by decide) le_rfl hG'
    (by simpa using hdvd)
  exact le_antisymm hle (four_le_egirth_of_isBipartite hbip)

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p^2 q$, if
$\psi(p) \nmid \psi(q)$, then $\psi_G$ is acyclic ($\mathrm{egirth}(\psi_G) = \top$). -/
theorem egirth_psiDivisibilityGraph_p2q_of_not_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 2 * q)
    (hndvd : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).egirth = ⊤ := by
  have hG' : Nat.card G = p ^ 2 * q ^ 1 := by simpa using hG
  apply SimpleGraph.IsAcyclic.egirth_eq_top
  rw [(cyclicPsiDivisibilityGraphIso hG').isAcyclic_iff,
    cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross hp hq hpq (by decide) (by decide)
      (fun a c d ha1 hac hc2 hd1 hd1' ↦ by
        have heq : a = 1 ∧ d = 1 := by omega
        rcases heq with ⟨rfl, rfl⟩
        simpa using hndvd)
      (fun _ b d _ _ hb1 hbd hd1 ↦ by omega)]
  exact isAcyclic_coprimeProdDivisorGraph_of_le_one hp hq hpq (Or.inr le_rfl)

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p^3 q$, if
$\psi(p) \mid \psi(q)$ or $\psi(p^2) \mid \psi(q)$, then $\mathrm{egirth}(\psi_G) = 4$. -/
theorem egirth_psiDivisibilityGraph_p3q_of_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hdvd : Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q ∨
      Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q) :
    (psiDivisibilityGraph G).egirth = 4 := by
  have hbip := (figure3_isBipartiteWith_p3q hp hq hpq hG).isBipartite
  have hG' : Nat.card G = p ^ 3 * q ^ 1 := by simpa using hG
  have hle : (psiDivisibilityGraph G).egirth ≤ 4 := by
    rcases hdvd with hd1 | hd2
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
        (a := 1) (c := 2) (d := 1) (by decide) (by decide) (by decide) (by decide) le_rfl hG'
        (by simpa using hd1)
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
        (a := 2) (c := 3) (d := 1) (by decide) (by decide) le_rfl (by decide) le_rfl hG'
        (by simpa using hd2)
  exact le_antisymm hle (four_le_egirth_of_isBipartite hbip)

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p^3 q$, if
$\psi(p) \nmid \psi(q)$ and $\psi(p^2) \nmid \psi(q)$, then $\psi_G$ is acyclic
($\mathrm{egirth}(\psi_G) = \top$). -/
theorem egirth_psiDivisibilityGraph_p3q_of_not_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hG : Nat.card G = p ^ 3 * q)
    (hndvd1 : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q))
    (hndvd2 : ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)) :
    (psiDivisibilityGraph G).egirth = ⊤ := by
  have hG' : Nat.card G = p ^ 3 * q ^ 1 := by simpa using hG
  apply SimpleGraph.IsAcyclic.egirth_eq_top
  rw [(cyclicPsiDivisibilityGraphIso hG').isAcyclic_iff,
    cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross hp hq hpq (by decide) (by decide)
      (fun a c d ha1 hac hc3 hd1 hd1' ↦ by
        have hd_eq : d = 1 := by omega
        subst hd_eq
        rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
        · simpa using hndvd1
        · simpa using hndvd2)
      (fun _ b d _ _ hb1 hbd hd1 ↦ by omega)]
  exact isAcyclic_coprimeProdDivisorGraph_of_le_one hp hq hpq (Or.inr le_rfl)

/-- For distinct primes $p \ne q$ satisfying `¬ HoldsP1 p q` and a finite cyclic group $G$ of order
$p^2 q^2$, the extended girth of $\psi_G$ is $8$. -/
theorem egirth_psiDivisibilityGraph_p2q2_of_not_holdsP1 {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q ^ 2) (hno : ¬ HoldsP1 p q) :
    (psiDivisibilityGraph G).egirth = 8 := by
  have hP1 := (holdsP1_iff p q).not.mp hno
  push Not at hP1
  obtain ⟨hnpq, hnpq2, hnqp, hnqp2⟩ := hP1
  rw [(cyclicPsiDivisibilityGraphIso hG).egirth_eq,
    cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross hp hq hpq (by decide) (by decide)
      (fun a c d ha1 hac hc2 hd1 hd2 ↦ by
        have ha_eq : a = 1 := by omega
        subst ha_eq
        rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
        · simpa using hnpq
        · simpa using hnpq2)
      (fun c b d hc1 hc2 hb1 hbd hd2 ↦ by
        have hb_eq : b = 1 := by omega
        subst hb_eq
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · simpa using hnqp
        · simpa using hnqp2)]
  exact egirth_coprimeProdDivisorGraph_eq_eight hp hq hpq le_rfl le_rfl

/-- For distinct primes $p \ne q$ and a finite cyclic group $G$ of order $p^2 q^2$, if
`HoldsP1 p q` holds without simultaneous mutual divisibility
$\psi(p) \mid \psi(q^2) \land \psi(q) \mid \psi(p^2)$, then $\mathrm{egirth}(\psi_G) = 4$. -/
theorem egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q ^ 2) (hP1 : HoldsP1 p q)
    (hnoMutual : ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum (q ^ 2) ∧
      Nat.cyclicElementOrderSum q ∣ Nat.cyclicElementOrderSum (p ^ 2))) :
    (psiDivisibilityGraph G).egirth = 4 := by
  have hbip := (figure3_isBipartiteWith_p2q2 hp hq hpq hG hnoMutual).isBipartite
  have hle : (psiDivisibilityGraph G).egirth ≤ 4 := by
    rw [holdsP1_iff] at hP1
    rcases hP1 with hpq1 | hpq2 | hqp1 | hqp2
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
        (a := 1) (c := 2) (d := 1) (by decide) (by decide) le_rfl (by decide) (by decide) hG
        (by simpa using hpq1)
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
        (a := 1) (c := 2) (d := 2) (by decide) (by decide) le_rfl (by decide) le_rfl hG
        (by simpa using hpq2)
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hq hp hpq.symm
        (a := 1) (c := 2) (d := 1) (by decide) (by decide) le_rfl (by decide) (by decide)
        (hG.trans (mul_comm _ _)) (by simpa using hqp1)
    · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hq hp hpq.symm
        (a := 1) (c := 2) (d := 2) (by decide) (by decide) le_rfl (by decide) le_rfl
        (hG.trans (mul_comm _ _)) (by simpa using hqp2)
  exact le_antisymm hle (four_le_egirth_of_isBipartite hbip)

/-- Conditional dichotomy for a finite cyclic group $G$ of order $p^2 q^2$ ($p \ne q$ primes) under
`Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture`: either `HoldsP1 p q` and
$\mathrm{egirth}(\psi_G) = 4$, or `¬ HoldsP1 p q` and $\mathrm{egirth}(\psi_G) = 8$. -/
theorem egirth_psiDivisibilityGraph_p2q2_of_noMutualDvd {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q ^ 2)
    (hnoMutual : Nat.NoMutualPrimeCyclicOrderSumOneTwoDvdConjecture) :
    (HoldsP1 p q ∧ (psiDivisibilityGraph G).egirth = 4) ∨
      (¬ HoldsP1 p q ∧ (psiDivisibilityGraph G).egirth = 8) := by
  by_cases hP1 : HoldsP1 p q
  · exact Or.inl ⟨hP1, egirth_psiDivisibilityGraph_p2q2_of_holdsP1_of_not_mutual hp hq hpq hG hP1
      (Nat.noMutualPrimeCyclicOrderSumOneTwoDvdConjecture_iff.mp hnoMutual hp hq)⟩
  · exact Or.inr ⟨hP1, egirth_psiDivisibilityGraph_p2q2_of_not_holdsP1 hp hq hpq hG hP1⟩

private lemma egirth_two_prime_pow_le_three_mem {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα1 : 1 ≤ α) (hα3 : α ≤ 3) (hβ1 : 1 ≤ β) (hβ3 : β ≤ 3)
    (hG : Nat.card G = p ^ α * q ^ β) :
    (psiDivisibilityGraph G).egirth ∈ ({3, 4, 8, ⊤} : Set ℕ∞) ∧
      (2 ≤ α → 2 ≤ β → (psiDivisibilityGraph G).egirth ∈ ({3, 4, 8} : Set ℕ∞)) := by
  by_cases hcross : ∃ a b c d : ℕ, 1 ≤ a ∧ a < c ∧ c ≤ α ∧ 1 ≤ b ∧ b < d ∧ d ≤ β ∧
      Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d) ∧
      Nat.cyclicElementOrderSum (q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c)
  · obtain ⟨a, b, c, d, ha1, hac, hcα, hb1, hbd, hdβ, hp_qd, hq_pc⟩ := hcross
    have he3 := (not_isBipartite_and_egirth_eq_three_of_cross_dvd hp hq hpq
      ha1 hac hcα hα3 hb1 hbd hdβ hβ3 hG hp_qd hq_pc).2
    simp [he3]
  · have hbip : (psiDivisibilityGraph G).IsBipartite := by
      refine (isBipartiteWith_two_prime_pow_le_three hp hq hpq hα3 hβ3 hG ?_).isBipartite
      intro a b c d ha1 _ hb1 _ hac hcα hbd hdβ hstrict hpsi
      rcases eq_or_lt_of_le hac with rfl | hac_lt
      · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq
          (le_trans hcα hα3) (le_trans hdβ hβ3) ha1 hb1 le_rfl hbd hstrict (Or.inl rfl) hpsi
      · rcases eq_or_lt_of_le hbd with rfl | hbd_lt
        · exact not_cyclicOrderSum_prime_pow_mul_dvd_of_same_exp hp hq hpq
            (le_trans hcα hα3) (le_trans hdβ hβ3) ha1 hb1 hac le_rfl hstrict (Or.inr rfl) hpsi
        · rw [cyclicOrderSum_prime_pow_mul_dvd_iff hp hq hpq hac_lt (le_trans hcα hα3)
            hbd_lt (le_trans hdβ hβ3)] at hpsi
          exact hcross ⟨a, b, c, d, ha1, hac_lt, hcα, hb1, hbd_lt, hdβ, hpsi.1, hpsi.2⟩
    have hge4 := four_le_egirth_of_isBipartite hbip
    by_cases hsingle :
        (∃ a c d : ℕ, 1 ≤ a ∧ a < c ∧ c ≤ α ∧ 1 ≤ d ∧ d ≤ β ∧
          Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (q ^ d)) ∨
        (∃ c b d : ℕ, 1 ≤ c ∧ c ≤ α ∧ 1 ≤ b ∧ b < d ∧ d ≤ β ∧
          Nat.cyclicElementOrderSum (q ^ b) ∣ Nat.cyclicElementOrderSum (p ^ c))
    · have hle4 : (psiDivisibilityGraph G).egirth ≤ 4 := by
        rcases hsingle with ⟨a, c, d, ha1, hac, hcα, hd1, hdβ, hdvd⟩ |
            ⟨c, b, d, hc1, hcα, hb1, hbd, hdβ, hdvd⟩
        · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hp hq hpq
            ha1 hac hcα hd1 hdβ hG hdvd
        · exact egirth_psiDivisibilityGraph_le_four_of_pow_dvd hq hp hpq.symm
            hb1 hbd hdβ hc1 hcα (hG.trans (mul_comm _ _)) hdvd
      have he4 : (psiDivisibilityGraph G).egirth = 4 := le_antisymm hle4 hge4
      simp [he4]
    · push Not at hsingle
      have heq_cop := cyclicDivisorPsiGraph_eq_coprimeProd_of_no_cross hp hq hpq hα3 hβ3
        hsingle.1 hsingle.2
      by_cases h22 : 2 ≤ α ∧ 2 ≤ β
      · have he8 : (psiDivisibilityGraph G).egirth = 8 := by
          rw [(cyclicPsiDivisibilityGraphIso hG).egirth_eq, heq_cop]
          exact egirth_coprimeProdDivisorGraph_eq_eight hp hq hpq h22.1 h22.2
        simp [he8]
      · have hle1 : α ≤ 1 ∨ β ≤ 1 := by omega
        have hetop : (psiDivisibilityGraph G).egirth = ⊤ := by
          apply SimpleGraph.IsAcyclic.egirth_eq_top
          rw [(cyclicPsiDivisibilityGraphIso hG).isAcyclic_iff, heq_cop]
          exact isAcyclic_coprimeProdDivisorGraph_of_le_one hp hq hpq hle1
        exact ⟨by simp [hetop], fun hα2 hβ2 ↦ absurd ⟨hα2, hβ2⟩ h22⟩

/-- For any finite cyclic group $G$ of order $p^\alpha q^\beta$ with distinct primes $p \ne q$ and
$2 \le \alpha, \beta \le 3$ (covering $C_{p^2 q^2}$, $C_{p^3 q^2}$, and $C_{p^3 q^3}$), the
extended girth of $\psi_G$ lies in $\{3, 4, 8\}$. -/
theorem egirth_psiDivisibilityGraph_two_primes_two_le_mem {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q α β : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hα2 : 2 ≤ α) (hα3 : α ≤ 3) (hβ2 : 2 ≤ β) (hβ3 : β ≤ 3)
    (hG : Nat.card G = p ^ α * q ^ β) :
    (psiDivisibilityGraph G).egirth ∈ ({3, 4, 8} : Set ℕ∞) :=
  (egirth_two_prime_pow_le_three_mem hp hq hpq (by omega) hα3 (by omega) hβ3 hG).2 hα2 hβ2

end TwoPrimeGirth

/-! ### 4. Main Girth Set Characterization and Global Acyclicity Criterion -/

section MainGirthClassification

private lemma isAcyclic_psiDivisibilityGraph_of_card_eq_one {G : Type*} [Group G] [Finite G]
    (h1 : Nat.card G = 1) : (psiDivisibilityGraph G).IsAcyclic := by
  have hsub : Subsingleton (PsiVertex G) := ⟨fun u _ ↦ by
    exfalso
    have hge2 := two_le_card_psiVertex u
    have hdvd := Subgroup.card_subgroup_dvd_card u.1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega⟩
  exact SimpleGraph.IsAcyclic.of_subsingleton

private lemma cyclic_order_trichotomy (n : ℕ) (hn : 1 < n) :
    (∃ p α, p.Prime ∧ 1 ≤ α ∧ n = p ^ α) ∨
      (∃ p q α β, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ α ∧ 1 ≤ β ∧ n = p ^ α * q ^ β) ∨
      3 ≤ n.primeFactors.card := by
  have hpos : 0 < n := by omega
  have hpf_pos : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨
      3 ≤ n.primeFactors.card) with hc1 | hc2 | hc3
  · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hpf_pos
    have hpf : n.primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp_mem, fun q hq ↦ Finset.card_le_one.mp (by omega) q hq p hp_mem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hα : 1 ≤ n.factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    refine Or.inl ⟨p, n.factorization p, hp, hα, ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]
  · obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hc2
    have hp_mem : p ∈ n.primeFactors := by rw [hpf]; exact Finset.mem_insert_self _ _
    have hq_mem : q ∈ n.primeFactors := by rw [hpf]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hα : 1 ≤ n.factorization p :=
      hp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
    have hβ : 1 ≤ n.factorization q :=
      hq.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hq_mem)
    refine Or.inr (Or.inl ⟨p, q, n.factorization p, n.factorization q, hp, hq, hpq, hα, hβ, ?_⟩)
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq]
  · exact Or.inr (Or.inr hc3)

/-- For every finite cyclic group $G$, the extended girth of its $\psi$-divisibility graph $\psi_G$
belongs to $\{3, 4, 8, \top\}$. -/
theorem egirth_psiDivisibilityGraph_mem (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).egirth ∈ ({3, 4, 8, ⊤} : Set ℕ∞) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := G))) with h1 | hgt1
  · simp [(isAcyclic_psiDivisibilityGraph_of_card_eq_one h1.symm).egirth_eq_top]
  · rcases cyclic_order_trichotomy (Nat.card G) hgt1 with
      ⟨p, α, hp, _, hcard⟩ | ⟨p, q, α, β, hp, hq, hpq, hα1, hβ1, hcard⟩ | hc3
    · by_cases hα12 : α ≤ 12
      · simp [egirth_psiDivisibilityGraph_prime_pow_le_twelve hp hα12 hcard]
      · simp [(not_isBipartite_and_egirth_eq_three_of_prime_pow_thirteen_le hp
          (by omega) hcard).2]
    · by_cases h4 : 4 ≤ α ∨ 4 ≤ β
      · simp [(not_isBipartite_and_egirth_eq_three_of_two_primes_four_le
          hp hq hpq hα1 hβ1 h4 hcard).2]
      · push Not at h4
        exact (egirth_two_prime_pow_le_three_mem hp hq hpq hα1 (by omega) hβ1 (by omega) hcard).1
    · simp [(not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors hc3).2]

/-- For every finite cyclic group $G$, the `ℕ`-valued girth of $\psi_G$ (`0` when $\psi_G$ is
acyclic) belongs to $\{0, 3, 4, 8\}$. -/
theorem girth_psiDivisibilityGraph_mem (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).girth ∈ ({0, 3, 4, 8} : Set ℕ) := by
  have hmem := egirth_psiDivisibilityGraph_mem G
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h3 | h4 | h8 | htop
  · exact Or.inr (Or.inl (girth_eq_of_egirth_eq_natCast (k := 3) h3))
  · exact Or.inr (Or.inr (Or.inl (girth_eq_of_egirth_eq_natCast (k := 4) h4)))
  · exact Or.inr (Or.inr (Or.inr (girth_eq_of_egirth_eq_natCast (k := 8) h8)))
  · exact Or.inl (SimpleGraph.girth_eq_zero.mpr (SimpleGraph.egirth_eq_top.mp htop))

/-- Exact unconditional characterization of finite cyclic groups $G$ whose $\psi$-divisibility
graph $\psi_G$ is acyclic ($\mathrm{egirth}(\psi_G) = \top$). -/
theorem isAcyclic_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).IsAcyclic ↔
      Nat.card G = 1 ∨
        (∃ p α, p.Prime ∧ 1 ≤ α ∧ α ≤ 12 ∧ Nat.card G = p ^ α) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          (Nat.card G = p * q ∨
            (Nat.card G = p ^ 2 * q ∧
              ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q)) ∨
            (Nat.card G = p ^ 3 * q ∧
              ¬ (Nat.cyclicElementOrderSum p ∣ Nat.cyclicElementOrderSum q) ∧
              ¬ (Nat.cyclicElementOrderSum (p ^ 2) ∣ Nat.cyclicElementOrderSum q)))) := by
  rw [← SimpleGraph.egirth_eq_top]
  refine ⟨fun htop ↦ ?_, fun hcond ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := G))) with h1 | hgt1
    · exact Or.inl h1.symm
    · rcases cyclic_order_trichotomy (Nat.card G) hgt1 with
        ⟨p, α, hp, hα1, hcard⟩ | ⟨p, q, α, β, hp, hq, hpq, hα1, hβ1, hcard⟩ | hc3
      · by_cases hα12 : α ≤ 12
        · exact Or.inr (Or.inl ⟨p, α, hp, hα1, hα12, hcard⟩)
        · have he3 := (not_isBipartite_and_egirth_eq_three_of_prime_pow_thirteen_le hp
            (by omega) hcard).2
          rw [he3] at htop
          exact absurd htop (by decide)
      · by_cases h4 : 4 ≤ α ∨ 4 ≤ β
        · have he3 := (not_isBipartite_and_egirth_eq_three_of_two_primes_four_le
            hp hq hpq hα1 hβ1 h4 hcard).2
          rw [he3] at htop
          exact absurd htop (by decide)
        · push Not at h4
          by_cases h22 : 2 ≤ α ∧ 2 ≤ β
          · exfalso
            have hmem := egirth_psiDivisibilityGraph_two_primes_two_le_mem hp hq hpq
              h22.1 (by omega) h22.2 (by omega) hcard
            rw [htop] at hmem
            simp at hmem
          · have h2q : ∀ {r s : ℕ}, r.Prime → s.Prime → r ≠ s → Nat.card G = r ^ 2 * s →
                ¬ (Nat.cyclicElementOrderSum r ∣ Nat.cyclicElementOrderSum s) :=
              fun hr hs hrs hc' hd ↦ by
                have he4 := egirth_psiDivisibilityGraph_p2q_of_dvd hr hs hrs hc' hd
                rw [he4] at htop; exact absurd htop (by decide)
            have h3q : ∀ {r s : ℕ}, r.Prime → s.Prime → r ≠ s → Nat.card G = r ^ 3 * s →
                ¬ (Nat.cyclicElementOrderSum r ∣ Nat.cyclicElementOrderSum s) ∧
                  ¬ (Nat.cyclicElementOrderSum (r ^ 2) ∣ Nat.cyclicElementOrderSum s) :=
              fun hr hs hrs hc' ↦
                ⟨fun hd ↦ by
                  have he4 := egirth_psiDivisibilityGraph_p3q_of_dvd hr hs hrs hc' (Or.inl hd)
                  rw [he4] at htop; exact absurd htop (by decide),
                fun hd ↦ by
                  have he4 := egirth_psiDivisibilityGraph_p3q_of_dvd hr hs hrs hc' (Or.inr hd)
                  rw [he4] at htop; exact absurd htop (by decide)⟩
            rcases (by omega : (α = 1 ∧ β = 1) ∨ (α = 2 ∧ β = 1) ∨ (α = 1 ∧ β = 2) ∨
                (α = 3 ∧ β = 1) ∨ (α = 1 ∧ β = 3)) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inr ⟨p, q, hp, hq, hpq, Or.inl (by simpa using hcard)⟩)
            · have hc' : Nat.card G = p ^ 2 * q := by simpa using hcard
              exact Or.inr (Or.inr ⟨p, q, hp, hq, hpq,
                Or.inr (Or.inl ⟨hc', h2q hp hq hpq hc'⟩)⟩)
            · have hc' : Nat.card G = q ^ 2 * p := by simpa [mul_comm] using hcard
              exact Or.inr (Or.inr ⟨q, p, hq, hp, hpq.symm,
                Or.inr (Or.inl ⟨hc', h2q hq hp hpq.symm hc'⟩)⟩)
            · have hc' : Nat.card G = p ^ 3 * q := by simpa using hcard
              exact Or.inr (Or.inr ⟨p, q, hp, hq, hpq,
                Or.inr (Or.inr ⟨hc', (h3q hp hq hpq hc').1, (h3q hp hq hpq hc').2⟩)⟩)
            · have hc' : Nat.card G = q ^ 3 * p := by simpa [mul_comm] using hcard
              exact Or.inr (Or.inr ⟨q, p, hq, hp, hpq.symm, Or.inr (Or.inr
                ⟨hc', (h3q hq hp hpq.symm hc').1, (h3q hq hp hpq.symm hc').2⟩)⟩)
      · have he3 := (not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors hc3).2
        rw [he3] at htop
        exact absurd htop (by decide)
  · rcases hcond with h1 | ⟨p, α, hp, _, hα12, hG⟩ | ⟨p, q, hp, hq, hpq, hsub⟩
    · exact (isAcyclic_psiDivisibilityGraph_of_card_eq_one h1).egirth_eq_top
    · exact egirth_psiDivisibilityGraph_prime_pow_le_twelve hp hα12 hG
    · rcases hsub with hG | ⟨hG, hndvd⟩ | ⟨hG, hndvd1, hndvd2⟩
      · exact egirth_psiDivisibilityGraph_pq hp hq hpq hG
      · exact egirth_psiDivisibilityGraph_p2q_of_not_dvd hp hq hpq hG hndvd
      · exact egirth_psiDivisibilityGraph_p3q_of_not_dvd hp hq hpq hG hndvd1 hndvd2

end MainGirthClassification

/-! ### 5. Concrete Non-Vacuity Witnesses Attaining All Four Girth Values -/

section ConcreteWitnesses

/-- Concrete witness attaining girth $3$: for $G = C_{30}$ (`Multiplicative (ZMod 30)`),
$\mathrm{egirth}(\psi_G) = 3$ and $\mathrm{girth}(\psi_G) = 3$. -/
theorem egirth_and_girth_psiDivisibilityGraph_zmod_thirty :
    (psiDivisibilityGraph (Multiplicative (ZMod 30))).egirth = 3 ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 30))).girth = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 30)) = 30 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hpf3 : 3 ≤ (Nat.card (Multiplicative (ZMod 30))).primeFactors.card := by
    rw [hcard]
    have hsub : ({2, 3, 5} : Finset ℕ) ⊆ (30 : ℕ).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> rw [Nat.mem_primeFactors] <;> decide
    calc 3 = ({2, 3, 5} : Finset ℕ).card := by decide
      _ ≤ (30 : ℕ).primeFactors.card := Finset.card_le_card hsub
  have he := (not_isBipartite_and_egirth_eq_three_of_three_le_primeFactors hpf3).2
  exact ⟨he, girth_eq_of_egirth_eq_natCast (k := 3) he⟩

/-- Concrete witness attaining girth $4$: for $G = C_{20}$ (`Multiplicative (ZMod 20)`,
$20 = 2^2 \cdot 5$ with $\psi(2) = 3 \mid 21 = \psi(5)$), $\mathrm{egirth}(\psi_G) = 4$ and
$\mathrm{girth}(\psi_G) = 4$. -/
theorem egirth_and_girth_psiDivisibilityGraph_zmod_twenty :
    (psiDivisibilityGraph (Multiplicative (ZMod 20))).egirth = 4 ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 20))).girth = 4 := by
  have hcard : Nat.card (Multiplicative (ZMod 20)) = 2 ^ 2 * 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide
  have h2 : Nat.cyclicElementOrderSum 2 = 3 := Nat.cyclicElementOrderSum_two
  have h5 : Nat.cyclicElementOrderSum 5 = 21 := by
    have hm := (by decide : Nat.Prime 5).add_one_mul_cyclicElementOrderSum_pow 1
    simp only [pow_one] at hm
    omega
  have hdvd : Nat.cyclicElementOrderSum 2 ∣ Nat.cyclicElementOrderSum 5 := by
    rw [h2, h5]; decide
  have he := egirth_psiDivisibilityGraph_p2q_of_dvd Nat.prime_two (by decide) (by decide)
    hcard hdvd
  exact ⟨he, girth_eq_of_egirth_eq_natCast (k := 4) he⟩

/-- Concrete witness attaining girth $8$: for $G = C_{441}$ (`Multiplicative (ZMod 441)`,
$441 = 3^2 \cdot 7^2$ with `¬ HoldsP1 3 7`), $\mathrm{egirth}(\psi_G) = 8$ and
$\mathrm{girth}(\psi_G) = 8$. -/
theorem egirth_and_girth_psiDivisibilityGraph_zmod_441 :
    (psiDivisibilityGraph (Multiplicative (ZMod 441))).egirth = 8 ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 441))).girth = 8 := by
  have hcard : Nat.card (Multiplicative (ZMod 441)) = 3 ^ 2 * 7 ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide
  have he := egirth_psiDivisibilityGraph_p2q2_of_not_holdsP1 Nat.prime_three (by decide)
    (by decide) hcard holdsP1_two_five_and_not_holdsP1_three_seven.2
  exact ⟨he, girth_eq_of_egirth_eq_natCast (k := 8) he⟩

/-- Concrete witness attaining extended girth $\top$ (acyclic): for $G = C_6$
(`Multiplicative (ZMod 6)`), $\mathrm{egirth}(\psi_G) = \top$ and $\mathrm{girth}(\psi_G) = 0$. -/
theorem egirth_and_girth_psiDivisibilityGraph_zmod_six :
    (psiDivisibilityGraph (Multiplicative (ZMod 6))).egirth = ⊤ ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 6))).girth = 0 := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hacyc := isAcyclic_psiDivisibilityGraph_pq Nat.prime_two Nat.prime_three (by decide) hcard
  exact ⟨hacyc.egirth_eq_top, hacyc.girth_eq_zero⟩

end ConcreteWitnesses

end Papers.arxiv_2203_00071
