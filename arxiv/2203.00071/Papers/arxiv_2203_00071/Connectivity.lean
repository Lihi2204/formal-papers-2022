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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2203_00071.Cycles

import Mathlib.NumberTheory.Bertrand

/-!
# Connectivity, Diameter Bounds, and Connected Components of $\psi_G$

This module formalizes the connectivity analysis, diameter bounds, isolated-vertex criteria, and
connected-component counts for the $\psi$-divisibility graph $\psi_G$ of a finite cyclic group $G$
in Mihai-Silviu Lazorec, *"A graph related to the sum of element orders of a finite group"*
(`arXiv:2203.00071v1`, Section 2, lines 578–612):

1. **Isolated vertices of $\psi_{C_{p^n}}$ and small prime-power orders**:
   - A vertex $v \in V(\psi_{C_{p^n}})$ of order $p^\alpha$ ($1 \le \alpha \le n$) is isolated if
     and only if $2\alpha + 1$ has no proper divisor $d > 1$ and no odd multiple $m$ satisfying
     $2\alpha + 1 < m \le 2n + 1$, equivalently $2\alpha + 1$ is prime and
     $2n + 1 < 3(2\alpha + 1)$.
   - For $n = 1$, $\psi_{C_p}$ is connected of diameter $0$; for $n = 2$ and $n = 3$,
     $\psi_{C_{p^n}}$ is edgeless (`⊥`), hence disconnected with $2$ and $3$ connected components,
     respectively.
2. **Multi-prime connectedness and diameter bounds**: when $|\pi(G)| \ge 2$, $\psi_G$ is connected
   with $2 \le \mathrm{ediam}(\psi_G) \le 4$ and $2 \le \mathrm{diam}(\psi_G) \le 4$.
3. **Prime-power disconnectedness and component count**: when $|G| = p^n$ with $p$ prime and
   $n \ge 4$, Bertrand's postulate yields an isolated vertex $C_{p^z}$
   ($n + 1 < 2z + 1 \le 2n + 1$), while all non-isolated vertices form a single connected
   component via smallest odd prime factors of composite odd indices, giving
   $k(\psi_G) = 1 + |I(V(\psi_G))|$.
4. **Full converses and concrete intended-domain witnesses**: exact bidirectional characterizations
   for connectedness, connectedness with diameter in $[2, 4]$, disconnectedness, and
   disconnectedness with $k(\psi_G) = 1 + |I(V(\psi_G))|$, instantiated on `Multiplicative (ZMod 6)`
   and `Multiplicative (ZMod 16)`.

## Main declarations

- `Papers.arxiv_2203_00071.isIsolated_psiDivisibilityGraph_prime_pow_iff`,
  `Papers.arxiv_2203_00071.isIsolated_psiDivisibilityGraph_prime_pow_iff_prime_and_lt`,
  `Papers.arxiv_2203_00071.card_isIsolated_psiDivisibilityGraph_prime_pow`: isolated-vertex
  characterizations and exact count in $\psi_{C_{p^n}}$.
- `Papers.arxiv_2203_00071.connected_and_diam_zero_psiDivisibilityGraph_prime`,
  `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_sq`,
  `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_cube`: small
  prime-power cases $n \in \{1, 2, 3\}$.
- `Papers.arxiv_2203_00071.connected_psiDivisibilityGraph_of_two_le_primeFactors`,
  `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_bounds_of_two_le_primeFactors`,
  `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_bounds_of_two_le_primeFactors`:
  connectedness and diameter bounds when $|\pi(G)| \ge 2$.
- `Papers.arxiv_2203_00071.exists_isIsolated_psiDivisibilityGraph_prime_pow`,
  `Papers.arxiv_2203_00071.not_connected_psiDivisibilityGraph_prime_pow`,
  `Papers.arxiv_2203_00071.card_connectedComponent_psiDivisibilityGraph_prime_pow`,
  `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_pow`: isolated
  Bertrand witness, disconnectedness, and component count $1 + |I(V(\psi_G))|$ for prime-power
  cyclic groups.
- `Papers.arxiv_2203_00071.connected_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.connected_and_ediam_bounds_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.connected_and_diam_bounds_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.not_connected_psiDivisibilityGraph_iff`,
  `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_eq_iff`,
  `Papers.arxiv_2203_00071.connected_and_diam_bounds_zmod_six`,
  `Papers.arxiv_2203_00071.not_connected_and_components_zmod_sixteen`: bidirectional converses
  and concrete witnesses.

## Source correspondence

- `main.tex` (`arXiv:2203.00071v1`, Section 2):
  - Isolated-vertex criterion and $n \in \{1, 2, 3\}$ prime-power cases, line 578:
    `Papers.arxiv_2203_00071.isIsolated_psiDivisibilityGraph_prime_pow_iff`,
    `Papers.arxiv_2203_00071.isIsolated_psiDivisibilityGraph_prime_pow_iff_prime_and_lt`,
    `Papers.arxiv_2203_00071.card_isIsolated_psiDivisibilityGraph_prime_pow`,
    `Papers.arxiv_2203_00071.connected_and_diam_zero_psiDivisibilityGraph_prime`,
    `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_sq`,
    `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_cube`.
  - Theorem 2.7(i) and its proof, lines 582, 586–596:
    `Papers.arxiv_2203_00071.connected_psiDivisibilityGraph_of_two_le_primeFactors`,
    `Papers.arxiv_2203_00071.ediam_psiDivisibilityGraph_bounds_of_two_le_primeFactors`,
    `Papers.arxiv_2203_00071.diam_psiDivisibilityGraph_bounds_of_two_le_primeFactors`.
  - Theorem 2.7(ii) and its proof, lines 583, 598–608:
    `Papers.arxiv_2203_00071.exists_isIsolated_psiDivisibilityGraph_prime_pow`,
    `Papers.arxiv_2203_00071.not_connected_psiDivisibilityGraph_prime_pow`,
    `Papers.arxiv_2203_00071.card_connectedComponent_psiDivisibilityGraph_prime_pow`,
    `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_prime_pow`.
  - Converses of Theorem 2.7(i)–(ii), line 612:
    `Papers.arxiv_2203_00071.connected_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.connected_and_ediam_bounds_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.connected_and_diam_bounds_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.not_connected_psiDivisibilityGraph_iff`,
    `Papers.arxiv_2203_00071.not_connected_and_card_connectedComponent_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_00071

/-! ### 1. Isolated Vertices of $\psi_{C_{p^n}}$ and Small Prime-Power Cases -/

section PrimePowerIsolatedAndSmallCases

private lemma iso_isIsolated_iff {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) (v : V) : Γ₁.IsIsolated v ↔ Γ₂.IsIsolated (e v) := by
  refine ⟨fun hv w hadj ↦ hv (e.symm w) (e.map_rel_iff.mp (by simpa using hadj)),
    fun hv u hadj ↦ hv (e u) (e.map_rel_iff.mpr hadj)⟩

private def isoIsolatedEquiv {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : {v : V // Γ₁.IsIsolated v} ≃ {w : W // Γ₂.IsIsolated w} where
  toFun v := ⟨e v.1, (iso_isIsolated_iff e v.1).mp v.2⟩
  invFun w := ⟨e.symm w.1, (iso_isIsolated_iff e.symm w.1).mp w.2⟩
  left_inv v := Subtype.ext (e.left_inv v.1)
  right_inv w := Subtype.ext (e.right_inv w.1)

private lemma iso_ediam_eq {V W : Type*} {Γ₁ : SimpleGraph V} {Γ₂ : SimpleGraph W}
    (e : Γ₁ ≃g Γ₂) : Γ₁.ediam = Γ₂.ediam := by
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← e.edist_eq u v]
    exact SimpleGraph.edist_le_ediam
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← e.symm.edist_eq u v]
    exact SimpleGraph.edist_le_ediam

private def primePowDivisor {p n : ℕ} (hp : p.Prime) (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
    NontrivialDivisor (p ^ n) :=
  ⟨p ^ a, Nat.pow_dvd_pow p han, one_lt_pow₀ hp.one_lt (by omega)⟩

private def primePowDivisorEquiv {p n : ℕ} (hp : p.Prime) :
    {a : ℕ // 1 ≤ a ∧ a ≤ n} ≃ NontrivialDivisor (p ^ n) where
  toFun a := primePowDivisor hp a.1 a.2.1 a.2.2
  invFun d :=
    ⟨d.1.factorization p,
      let ⟨a, ha1, han, _, hfac⟩ := nontrivialDivisor_prime_pow_eq hp d
      hfac ▸ ⟨ha1, han⟩⟩
  left_inv a := by
    ext1
    change (p ^ a.1).factorization p = a.1
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  right_inv d := by
    obtain ⟨a, _, _, hd_eq, hfac⟩ := nontrivialDivisor_prime_pow_eq hp d
    ext1
    change p ^ (d.1.factorization p) = d.1
    rw [hfac, hd_eq]

private lemma primePowDivisor_adj_iff {p n a b : ℕ} (hp : p.Prime)
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    (cyclicDivisorPsiGraph (p ^ n)).Adj (primePowDivisor hp a ha1 han)
        (primePowDivisor hp b hb1 hbn) ↔
      a ≠ b ∧ (2 * a + 1 ∣ 2 * b + 1 ∨ 2 * b + 1 ∣ 2 * a + 1) := by
  rw [cyclicDivisorPsiGraph_adj]
  change (p ^ a ∣ p ^ b ∧ p ^ a < p ^ b ∧
      Nat.cyclicElementOrderSum (p ^ a) ∣ Nat.cyclicElementOrderSum (p ^ b)) ∨
    (p ^ b ∣ p ^ a ∧ p ^ b < p ^ a ∧
      Nat.cyclicElementOrderSum (p ^ b) ∣ Nat.cyclicElementOrderSum (p ^ a)) ↔ _
  rw [hp.cyclicElementOrderSum_pow_dvd_iff a b, hp.cyclicElementOrderSum_pow_dvd_iff b a]
  refine ⟨fun h ↦ ?_, fun ⟨hne, hdvd⟩ ↦ ?_⟩
  · rcases h with ⟨_, hlt, hd⟩ | ⟨_, hlt, hd⟩
    · exact ⟨((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt).ne, Or.inl hd⟩
    · exact ⟨((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt).ne', Or.inr hd⟩
  · rcases hdvd with hd | hd
    · have hle := Nat.le_of_dvd (by omega) hd
      have hlt : a < b := by omega
      exact Or.inl ⟨Nat.pow_dvd_pow p hlt.le, Nat.pow_lt_pow_right hp.one_lt hlt, hd⟩
    · have hle := Nat.le_of_dvd (by omega) hd
      have hlt : b < a := by omega
      exact Or.inr ⟨Nat.pow_dvd_pow p hlt.le, Nat.pow_lt_pow_right hp.one_lt hlt, hd⟩

private lemma isIsolated_primePowDivisor_iff_prime_and_lt {p n α : ℕ} (hp : p.Prime)
    (hα1 : 1 ≤ α) (hαn : α ≤ n) :
    (cyclicDivisorPsiGraph (p ^ n)).IsIsolated (primePowDivisor hp α hα1 hαn) ↔
      (2 * α + 1).Prime ∧ 2 * n + 1 < 3 * (2 * α + 1) := by
  have hadj_iff : (cyclicDivisorPsiGraph (p ^ n)).IsIsolated (primePowDivisor hp α hα1 hαn) ↔
      ∀ β, 1 ≤ β → β ≤ n → β ≠ α → ¬ (2 * α + 1 ∣ 2 * β + 1 ∨ 2 * β + 1 ∣ 2 * α + 1) := by
    refine ⟨fun hiso β hβ1 hβn hne hor ↦ ?_, fun hall w hadj ↦ ?_⟩
    · exact hiso (primePowDivisor hp β hβ1 hβn)
        ((primePowDivisor_adj_iff hp hα1 hαn hβ1 hβn).mpr ⟨hne.symm, hor⟩)
    · obtain ⟨β, hβ1, hβn, hw_eq, _⟩ := nontrivialDivisor_prime_pow_eq hp w
      have hw : w = primePowDivisor hp β hβ1 hβn := Subtype.ext hw_eq
      rw [hw, primePowDivisor_adj_iff hp hα1 hαn hβ1 hβn] at hadj
      exact hall β hβ1 hβn hadj.1.symm hadj.2
  rw [hadj_iff]
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hpr, hlt3⟩ β hβ1 hβn hne hor ↦ ?_⟩
  · by_contra hnpr
    have hlt_mf : (2 * α + 1).minFac < 2 * α + 1 :=
      (Nat.not_prime_iff_minFac_lt (by omega)).mp hnpr
    have hmf_pr : (2 * α + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : (2 * α + 1).minFac ∣ 2 * α + 1 := Nat.minFac_dvd _
    have hmf_odd : Odd (2 * α + 1).minFac := by
      have hodd : Odd (2 * α + 1) := ⟨α, rfl⟩
      obtain ⟨k, hk⟩ := hmf_dvd
      rw [hk] at hodd
      exact (Nat.odd_mul.mp hodd).1
    obtain ⟨β, hβ_eq⟩ := hmf_odd
    have hβ1 : 1 ≤ β := by have := hmf_pr.two_le; omega
    have hβ_lt : β < α := by omega
    exact hall β hβ1 (le_trans hβ_lt.le hαn) hβ_lt.ne (Or.inr (hβ_eq ▸ hmf_dvd))
  · by_contra hge3
    have hle_n : 3 * α + 1 ≤ n := by omega
    exact hall (3 * α + 1) (by omega) hle_n (by omega) (Or.inl ⟨3, by ring⟩)
  · rcases hor with hd1 | hd2
    · obtain ⟨k, hk⟩ := hd1
      have hk_odd : Odd k := by
        have hodd : Odd (2 * β + 1) := ⟨β, rfl⟩
        rw [hk] at hodd
        exact (Nat.odd_mul.mp hodd).2
      obtain ⟨c, hkc⟩ := hk_odd
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [hkc] at hk
        omega
      · have hc1 : 1 ≤ c := by omega
        nlinarith
    · rcases (Nat.dvd_prime hpr).mp hd2 with h1 | heq <;> omega

private lemma prime_and_lt_iff_no_divisor_or_multiple {n α : ℕ} (hα1 : 1 ≤ α) :
    ((2 * α + 1).Prime ∧ 2 * n + 1 < 3 * (2 * α + 1)) ↔
      (∀ d, 1 < d → d < 2 * α + 1 → ¬ (d ∣ 2 * α + 1)) ∧
        (∀ m, Odd m → 2 * α + 1 < m → m ≤ 2 * n + 1 → ¬ (2 * α + 1 ∣ m)) := by
  refine ⟨fun ⟨hpr, hlt3⟩ ↦ ⟨?_, ?_⟩, fun ⟨hnodiv, hnomul⟩ ↦ ⟨?_, ?_⟩⟩
  · intro d hd1 hdlt hdvd
    rcases (Nat.dvd_prime hpr).mp hdvd with rfl | rfl <;> omega
  · intro m hm hgt hle ⟨k, hk⟩
    have hk_odd : Odd k := by
      rw [hk] at hm
      exact (Nat.odd_mul.mp hm).2
    obtain ⟨t, hkt⟩ := hk_odd
    have ht1 : 1 ≤ t := by nlinarith
    nlinarith
  · by_contra hnpr
    have hlt_mf := (Nat.not_prime_iff_minFac_lt (by omega)).mp hnpr
    have hmf_gt1 := (Nat.minFac_prime (by omega : 2 * α + 1 ≠ 1)).one_lt
    exact hnodiv _ hmf_gt1 hlt_mf (Nat.minFac_dvd _)
  · by_contra hge3
    exact hnomul (3 * (2 * α + 1)) (Odd.mul ⟨1, rfl⟩ ⟨α, rfl⟩) (by omega) (by omega) ⟨3, by ring⟩

/-- Let $G$ be a finite cyclic group of prime-power order $p^n$ ($p$ prime) and let
$v \in V(\psi_G)$ have order $p^\alpha$ with $1 \le \alpha \le n$. Then $v$ is isolated in
$\psi_G$ if and only if $2\alpha + 1$ has no proper divisor $d > 1$ and no odd multiple $m$
satisfying $2\alpha + 1 < m \le 2n + 1$. -/
theorem isIsolated_psiDivisibilityGraph_prime_pow_iff {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n α : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (hα1 : 1 ≤ α) (hαn : α ≤ n) (v : PsiVertex G) (hv : Nat.card v.1 = p ^ α) :
    (psiDivisibilityGraph G).IsIsolated v ↔
      (∀ d, 1 < d → d < 2 * α + 1 → ¬ (d ∣ 2 * α + 1)) ∧
        (∀ m, Odd m → 2 * α + 1 < m → m ≤ 2 * n + 1 → ¬ (2 * α + 1 ∣ m)) := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  have hiso_v : iso v = primePowDivisor hp α hα1 hαn := Subtype.ext hv
  rw [iso_isIsolated_iff iso v, hiso_v,
    isIsolated_primePowDivisor_iff_prime_and_lt hp hα1 hαn,
    prime_and_lt_iff_no_divisor_or_multiple hα1]

/-- Equivalent arithmetic form of isolated vertices in $\psi_{C_{p^n}}$: a subgroup $v$ of order
$p^\alpha$ ($1 \le \alpha \le n$) is isolated if and only if $2\alpha + 1$ is prime and
$2n + 1 < 3(2\alpha + 1)$. -/
theorem isIsolated_psiDivisibilityGraph_prime_pow_iff_prime_and_lt {G : Type*} [Group G]
    [Finite G] [IsCyclic G] {p n α : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (hα1 : 1 ≤ α) (hαn : α ≤ n) (v : PsiVertex G) (hv : Nat.card v.1 = p ^ α) :
    (psiDivisibilityGraph G).IsIsolated v ↔
      (2 * α + 1).Prime ∧ 2 * n + 1 < 3 * (2 * α + 1) := by
  rw [isIsolated_psiDivisibilityGraph_prime_pow_iff hp hG hα1 hαn v hv,
    ← prime_and_lt_iff_no_divisor_or_multiple hα1]

/-- For a finite cyclic group $G$ of prime-power order $p^n$ ($p$ prime), the number of isolated
vertices of $\psi_G$ equals the number of exponents $\alpha \in \{1, \dots, n\}$ such that
$2\alpha + 1$ is prime and $2n + 1 < 3(2\alpha + 1)$. -/
theorem card_isIsolated_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n) :
    Nat.card {v : PsiVertex G // (psiDivisibilityGraph G).IsIsolated v} =
      ((Finset.Icc 1 n).filter fun α ↦ (2 * α + 1).Prime ∧ 2 * n + 1 < 3 * (2 * α + 1)).card := by
  classical
  let iso := cyclicPsiDivisibilityGraphIso hG
  rw [Nat.card_congr (isoIsolatedEquiv iso)]
  let S := (Finset.Icc 1 n).filter fun α ↦ (2 * α + 1).Prime ∧ 2 * n + 1 < 3 * (2 * α + 1)
  have hequiv : {w : NontrivialDivisor (p ^ n) // (cyclicDivisorPsiGraph (p ^ n)).IsIsolated w} ≃
      {α : ℕ // α ∈ S} :=
    { toFun := fun w ↦ by
        let a := (primePowDivisorEquiv hp).symm w.1
        refine ⟨a.1, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨a.2, (isIsolated_primePowDivisor_iff_prime_and_lt hp a.2.1 a.2.2).mp ?_⟩
        have ha : primePowDivisor hp a.1 a.2.1 a.2.2 = w.1 :=
          (primePowDivisorEquiv hp).apply_symm_apply w.1
        exact ha ▸ w.2
      invFun := fun α ↦ by
        have hmem := α.2
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hmem
        exact ⟨primePowDivisor hp α.1 hmem.1.1 hmem.1.2,
          (isIsolated_primePowDivisor_iff_prime_and_lt hp hmem.1.1 hmem.1.2).mpr hmem.2⟩
      left_inv := fun w ↦ Subtype.ext ((primePowDivisorEquiv hp).apply_symm_apply w.1)
      right_inv := fun α ↦ by
        ext1
        dsimp only []
        have hmem := Finset.mem_Icc.mp (Finset.mem_filter.mp α.2).1
        exact congrArg Subtype.val ((primePowDivisorEquiv hp).symm_apply_apply ⟨α.1, hmem⟩) }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe]

private def connectedComponentBotEquiv (V : Type*) :
    (⊥ : SimpleGraph V).ConnectedComponent ≃ V where
  toFun := Quot.lift id fun _ _ h ↦ SimpleGraph.reachable_bot.mp h
  invFun := (⊥ : SimpleGraph V).connectedComponentMk
  left_inv c := c.ind fun _ ↦ rfl
  right_inv _ := rfl

private lemma cyclicDivisorPsiGraph_prime_pow_eq_bot_of_le_three {p n : ℕ} (hp : p.Prime)
    (hn : n ≤ 3) : cyclicDivisorPsiGraph (p ^ n) = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hadj
  obtain ⟨a, ha1, han, hua, _⟩ := nontrivialDivisor_prime_pow_eq hp u
  obtain ⟨b, hb1, hbn, hvb, _⟩ := nontrivialDivisor_prime_pow_eq hp v
  have hu : u = primePowDivisor hp a ha1 han := Subtype.ext hua
  have hv : v = primePowDivisor hp b hb1 hbn := Subtype.ext hvb
  rw [hu, hv, primePowDivisor_adj_iff hp ha1 han hb1 hbn] at hadj
  have ha_le3 : a ≤ 3 := le_trans han hn
  have hb_le3 : b ≤ 3 := le_trans hbn hn
  have hac : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hbc : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hac with rfl | rfl | rfl <;> rcases hbc with rfl | rfl | rfl <;>
    simp [Nat.dvd_iff_mod_eq_zero] at hadj

private lemma card_nontrivialDivisor_prime_pow {p n : ℕ} (hp : p.Prime) :
    Nat.card (NontrivialDivisor (p ^ n)) = n := by
  rw [← Nat.card_congr (primePowDivisorEquiv hp)]
  have hequiv : {a : ℕ // 1 ≤ a ∧ a ≤ n} ≃ {a : ℕ // a ∈ Finset.Icc 1 n} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  omega

/-- For a finite group $G$ of prime order $p$, $\psi_G$ is the one-vertex trivial graph: it is
connected with extended diameter $0$ and diameter $0$. -/
theorem connected_and_diam_zero_psiDivisibilityGraph_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) :
    (psiDivisibilityGraph G).Connected ∧
      (psiDivisibilityGraph G).ediam = 0 ∧
      (psiDivisibilityGraph G).diam = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsCyclic G := isCyclic_of_prime_card hG
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hG ▸ hp.one_lt)
  let iso := cyclicPsiDivisibilityGraphIso (hG.trans (pow_one p).symm)
  have hcard1 : Nat.card (PsiVertex G) = 1 := by
    rw [Nat.card_congr iso.toEquiv, card_nontrivialDivisor_prime_pow hp]
  have _ : Subsingleton (PsiVertex G) := Finite.card_le_one_iff_subsingleton.mp hcard1.le
  have hconn : (psiDivisibilityGraph G).Connected := SimpleGraph.Connected.of_subsingleton
  have hed : (psiDivisibilityGraph G).ediam = 0 := SimpleGraph.ediam_eq_zero_of_subsingleton
  exact ⟨hconn, hed, by simp [SimpleGraph.diam, hed]⟩

/-- For a finite cyclic group $G$ of order $p^2$ ($p$ prime), $\psi_G$ is disconnected and has
exactly $2$ connected components. -/
theorem not_connected_and_card_connectedComponent_prime_sq {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    ¬ (psiDivisibilityGraph G).Connected ∧
      Nat.card (psiDivisibilityGraph G).ConnectedComponent = 2 := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  have hbot := cyclicDivisorPsiGraph_prime_pow_eq_bot_of_le_three hp (by decide : 2 ≤ 3)
  have hcc : Nat.card (psiDivisibilityGraph G).ConnectedComponent = 2 := by
    rw [Nat.card_congr iso.connectedComponentEquiv, hbot,
      Nat.card_congr (connectedComponentBotEquiv _), card_nontrivialDivisor_prime_pow hp]
  refine ⟨fun hconn ↦ ?_, hcc⟩
  have h1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  omega

/-- For a finite cyclic group $G$ of order $p^3$ ($p$ prime), $\psi_G$ is disconnected and has
exactly $3$ connected components. -/
theorem not_connected_and_card_connectedComponent_prime_cube {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 3) :
    ¬ (psiDivisibilityGraph G).Connected ∧
      Nat.card (psiDivisibilityGraph G).ConnectedComponent = 3 := by
  let iso := cyclicPsiDivisibilityGraphIso hG
  have hbot := cyclicDivisorPsiGraph_prime_pow_eq_bot_of_le_three hp le_rfl
  have hcc : Nat.card (psiDivisibilityGraph G).ConnectedComponent = 3 := by
    rw [Nat.card_congr iso.connectedComponentEquiv, hbot,
      Nat.card_congr (connectedComponentBotEquiv _), card_nontrivialDivisor_prime_pow hp]
  refine ⟨fun hconn ↦ ?_, hcc⟩
  have h1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  omega

end PrimePowerIsolatedAndSmallCases

/-! ### 2. Connectedness and Diameter Bounds for $|\pi(G)| \ge 2$ -/

section ConnectedMultiPrime

private lemma adj_cyclicDivisorPsiGraph_of_mul_coprime {N : ℕ}
    {u w : NontrivialDivisor N} {t : ℕ} (ht1 : 1 < t) (hcop : u.1.Coprime t)
    (hw : w.1 = u.1 * t) :
    (cyclicDivisorPsiGraph N).Adj u w := by
  have hu_pos : 0 < u.1 := by have := u.2.2; omega
  have hdvd : u.1 ∣ w.1 := hw ▸ dvd_mul_right u.1 t
  have hlt : u.1 < w.1 := hw ▸ lt_mul_of_one_lt_right hu_pos ht1
  refine (cyclicDivisorPsiGraph_adj_of_dvd_lt hdvd hlt).mpr ?_
  rw [hw, hcop.cyclicElementOrderSum_mul]
  exact dvd_mul_right _ _

private lemma split_prime_pow_part {y p : ℕ} (hp : p.Prime) (hy : 0 < y) (hpy : p ∣ y) :
    ∃ q y' : ℕ, 1 < q ∧ (∃ γ, 1 ≤ γ ∧ q = p ^ γ) ∧ q * y' = y ∧
      p.Coprime y' ∧ q.Coprime y' := by
  let γ := y.factorization p
  have hγ1 : 1 ≤ γ := hp.factorization_pos_of_dvd hy.ne' hpy
  let q := p ^ γ
  let y' := y / q
  have hq_dvd : q ∣ y := Nat.ordProj_dvd y p
  have hmul : q * y' = y := Nat.mul_div_cancel' hq_dvd
  have hq_gt1 : 1 < q := one_lt_pow₀ hp.one_lt (by omega)
  have hp_cop : p.Coprime y' := by
    refine hp.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
    have hpow : p ^ (γ + 1) ∣ y := by
      rw [pow_succ, ← hmul]
      exact Nat.mul_dvd_mul_left _ hdiv
    have hle := (hp.pow_dvd_iff_le_factorization hy.ne').mp hpow
    omega
  exact ⟨q, y', hq_gt1, ⟨γ, hγ1, rfl⟩, hmul, hp_cop, hp_cop.pow_left γ⟩

private lemma edist_le_two_of_coprime {N : ℕ} {x y : NontrivialDivisor N}
    (hcop : x.1.Coprime y.1) :
    (cyclicDivisorPsiGraph N).edist x y ≤ 2 := by
  let xy : NontrivialDivisor N :=
    ⟨x.1 * y.1, hcop.mul_dvd_of_dvd_of_dvd x.2.1 y.2.1, by nlinarith [x.2.2, y.2.2]⟩
  have h1 : (cyclicDivisorPsiGraph N).Adj x xy :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime y.2.2 hcop rfl
  have h2 : (cyclicDivisorPsiGraph N).Adj xy y :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime x.2.2 hcop.symm (mul_comm x.1 y.1)).symm
  let w : (cyclicDivisorPsiGraph N).Walk x y := .cons h1 (.cons h2 .nil)
  exact w.edist_le

private lemma edist_le_four_of_prime_not_dvd_both {N : ℕ} {x y : NontrivialDivisor N}
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hnpx : ¬ (p ∣ x.1)) (hnpy : ¬ (p ∣ y.1)) :
    (cyclicDivisorPsiGraph N).edist x y ≤ 4 := by
  have hcx : x.1.Coprime p := (hp.coprime_iff_not_dvd.mpr hnpx).symm
  have hcy : y.1.Coprime p := (hp.coprime_iff_not_dvd.mpr hnpy).symm
  let vp : NontrivialDivisor N := ⟨p, hpN, hp.one_lt⟩
  let vxp : NontrivialDivisor N :=
    ⟨x.1 * p, hcx.mul_dvd_of_dvd_of_dvd x.2.1 hpN, by nlinarith [x.2.2, hp.one_lt]⟩
  let vyp : NontrivialDivisor N :=
    ⟨y.1 * p, hcy.mul_dvd_of_dvd_of_dvd y.2.1 hpN, by nlinarith [y.2.2, hp.one_lt]⟩
  have h1 : (cyclicDivisorPsiGraph N).Adj x vxp :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime hp.one_lt hcx rfl
  have h2 : (cyclicDivisorPsiGraph N).Adj vxp vp :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime x.2.2 hcx.symm (mul_comm x.1 p)).symm
  have h3 : (cyclicDivisorPsiGraph N).Adj vp vyp :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime y.2.2 hcy.symm (mul_comm y.1 p)
  have h4 : (cyclicDivisorPsiGraph N).Adj vyp y :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime hp.one_lt hcy rfl).symm
  let w : (cyclicDivisorPsiGraph N).Walk x y := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  exact w.edist_le

private lemma edist_le_three_of_not_coprime_of_prime_not_dvd_left {N : ℕ}
    {x y : NontrivialDivisor N} (hncop : ¬ x.1.Coprime y.1) {p : ℕ} (hp : p.Prime)
    (hnpx : ¬ (p ∣ x.1)) (hpy : p ∣ y.1) :
    (cyclicDivisorPsiGraph N).edist x y ≤ 3 := by
  have hy_pos : 0 < y.1 := by have := y.2.2; omega
  obtain ⟨q, y', hq_gt1, ⟨γ, _, hq_pow⟩, hmul, _, hq_cop⟩ := split_prime_pow_part hp hy_pos hpy
  have hxq_cop : x.1.Coprime q := by
    rw [hq_pow]
    exact (hp.coprime_iff_not_dvd.mpr hnpx).symm.pow_right γ
  have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hy'_gt1 : 1 < y' := by
    rcases eq_or_ne y' 1 with rfl | hne1
    · rw [mul_one] at hmul
      exact absurd (hmul ▸ hxq_cop) hncop
    · omega
  have hq_dvd_N : q ∣ N := dvd_trans ⟨y', hmul.symm⟩ y.2.1
  let vq : NontrivialDivisor N := ⟨q, hq_dvd_N, hq_gt1⟩
  let vxq : NontrivialDivisor N :=
    ⟨x.1 * q, hxq_cop.mul_dvd_of_dvd_of_dvd x.2.1 hq_dvd_N, by nlinarith [x.2.2, hq_gt1]⟩
  have h1 : (cyclicDivisorPsiGraph N).Adj x vxq :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime hq_gt1 hxq_cop rfl
  have h2 : (cyclicDivisorPsiGraph N).Adj vxq vq :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime x.2.2 hxq_cop.symm (mul_comm x.1 q)).symm
  have h3 : (cyclicDivisorPsiGraph N).Adj vq y :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime hy'_gt1 hq_cop hmul.symm
  let w : (cyclicDivisorPsiGraph N).Walk x y := .cons h1 (.cons h2 (.cons h3 .nil))
  exact w.edist_le

private lemma edist_le_four_of_forall_primeFactors_dvd {N : ℕ}
    (hπ : 2 ≤ N.primeFactors.card) {x y : NontrivialDivisor N}
    (hall : ∀ r ∈ N.primeFactors, r ∣ x.1 ∧ r ∣ y.1) :
    (cyclicDivisorPsiGraph N).edist x y ≤ 4 := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < N.primeFactors.card)
  have her_pos : 0 < (N.primeFactors.erase p).card := by
    rw [Finset.card_erase_of_mem hp_mem]; omega
  obtain ⟨r, hr_er⟩ := Finset.card_pos.mp her_pos
  have hrp : r ≠ p := (Finset.mem_erase.mp hr_er).1
  have hr_mem : r ∈ N.primeFactors := Finset.mem_of_mem_erase hr_er
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hx_pos : 0 < x.1 := by have := x.2.2; omega
  have hy_pos : 0 < y.1 := by have := y.2.2; omega
  obtain ⟨qx, x', hqx_gt1, ⟨β, _, hqx_pow⟩, hmul_x, _, hqx_cop_x'⟩ :=
    split_prime_pow_part hp hx_pos (hall p hp_mem).1
  obtain ⟨qy, y', hqy_gt1, ⟨γ, _, hqy_pow⟩, hmul_y, hp_cop_y', hqy_cop_y'⟩ :=
    split_prime_pow_part hp hy_pos (hall p hp_mem).2
  have hr_cop_qx : r.Coprime qx := by
    rw [hqx_pow]
    exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right β
  have hr_cop_qy : r.Coprime qy := by
    rw [hqy_pow]
    exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right γ
  have hr_dvd_x' : r ∣ x' := hr_cop_qx.dvd_of_dvd_mul_left (hmul_x ▸ (hall r hr_mem).1)
  have hr_dvd_y' : r ∣ y' := hr_cop_qy.dvd_of_dvd_mul_left (hmul_y ▸ (hall r hr_mem).2)
  have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul_x; omega
  have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul_y; omega
  have hx'_gt1 : 1 < x' := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hx'_pos hr_dvd_x')
  have hy'_gt1 : 1 < y' := lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hy'_pos hr_dvd_y')
  have hqx_cop_y' : qx.Coprime y' := by
    rw [hqx_pow]
    exact hp_cop_y'.pow_left β
  have hqx_dvd_N : qx ∣ N := dvd_trans ⟨x', hmul_x.symm⟩ x.2.1
  have hy'_dvd_N : y' ∣ N := dvd_trans ⟨qy, by rw [← hmul_y, mul_comm]⟩ y.2.1
  let vqx : NontrivialDivisor N := ⟨qx, hqx_dvd_N, hqx_gt1⟩
  let vy' : NontrivialDivisor N := ⟨y', hy'_dvd_N, hy'_gt1⟩
  let vqxy' : NontrivialDivisor N :=
    ⟨qx * y', hqx_cop_y'.mul_dvd_of_dvd_of_dvd hqx_dvd_N hy'_dvd_N,
      by nlinarith [hqx_gt1, hy'_gt1]⟩
  have h1 : (cyclicDivisorPsiGraph N).Adj x vqx :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime hx'_gt1 hqx_cop_x' hmul_x.symm).symm
  have h2 : (cyclicDivisorPsiGraph N).Adj vqx vqxy' :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime hy'_gt1 hqx_cop_y' rfl
  have h3 : (cyclicDivisorPsiGraph N).Adj vqxy' vy' :=
    (adj_cyclicDivisorPsiGraph_of_mul_coprime hqx_gt1 hqx_cop_y'.symm (mul_comm qx y')).symm
  have h4 : (cyclicDivisorPsiGraph N).Adj vy' y :=
    adj_cyclicDivisorPsiGraph_of_mul_coprime hqy_gt1 hqy_cop_y'.symm
      (hmul_y.symm.trans (mul_comm qy y'))
  let w : (cyclicDivisorPsiGraph N).Walk x y := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  exact w.edist_le

private lemma edist_cyclicDivisorPsiGraph_le_four {N : ℕ}
    (hπ : 2 ≤ N.primeFactors.card) (x y : NontrivialDivisor N) :
    (cyclicDivisorPsiGraph N).edist x y ≤ 4 := by
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hcop : x.1.Coprime y.1
  · exact le_trans (edist_le_two_of_coprime hcop) (by decide)
  by_cases hadj : (cyclicDivisorPsiGraph N).Adj x y
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    decide
  by_cases hex : ∃ p ∈ N.primeFactors, ¬ (p ∣ x.1 ∧ p ∣ y.1)
  · obtain ⟨p, hp_mem, hnot_both⟩ := hex
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
    by_cases hpx : p ∣ x.1
    · have hnpy : ¬ (p ∣ y.1) := fun hpy ↦ hnot_both ⟨hpx, hpy⟩
      rw [SimpleGraph.edist_comm]
      exact le_trans
        (edist_le_three_of_not_coprime_of_prime_not_dvd_left (mt Nat.Coprime.symm hcop)
          hp hnpy hpx)
        (by decide)
    · by_cases hpy : p ∣ y.1
      · exact le_trans
          (edist_le_three_of_not_coprime_of_prime_not_dvd_left hcop hp hpx hpy)
          (by decide)
      · exact edist_le_four_of_prime_not_dvd_both hp hpN hpx hpy
  · push Not at hex
    exact edist_le_four_of_forall_primeFactors_dvd hπ hex

private lemma two_le_ediam_cyclicDivisorPsiGraph {N : ℕ}
    (hπ : 2 ≤ N.primeFactors.card) :
    2 ≤ (cyclicDivisorPsiGraph N).ediam := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < N.primeFactors.card)
  have her_pos : 0 < (N.primeFactors.erase p).card := by
    rw [Finset.card_erase_of_mem hp_mem]; omega
  obtain ⟨q, hq_er⟩ := Finset.card_pos.mp her_pos
  have hqp : q ≠ p := (Finset.mem_erase.mp hq_er).1
  have hq_mem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hq_er
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq_mem
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.symm
  let vp : NontrivialDivisor N := ⟨p, hpN, hp.one_lt⟩
  let vq : NontrivialDivisor N := ⟨q, hqN, hq.one_lt⟩
  let vpq : NontrivialDivisor N :=
    ⟨p * q, hcop.mul_dvd_of_dvd_of_dvd hpN hqN, by nlinarith [hp.one_lt, hq.one_lt]⟩
  have hne : vp ≠ vq := fun h ↦ hqp.symm (congrArg Subtype.val h)
  have hnadj : ¬ (cyclicDivisorPsiGraph N).Adj vp vq := by
    rw [cyclicDivisorPsiGraph_adj]
    rintro (⟨hd, _, _⟩ | ⟨hd, _, _⟩)
    · exact hqp.symm ((hq.dvd_iff_eq hp.ne_one).mp hd).symm
    · exact hqp ((hp.dvd_iff_eq hq.ne_one).mp hd).symm
  have hcommon : ((cyclicDivisorPsiGraph N).commonNeighbors vp vq).Nonempty :=
    ⟨vpq, adj_cyclicDivisorPsiGraph_of_mul_coprime hq.one_lt hcop rfl,
      adj_cyclicDivisorPsiGraph_of_mul_coprime hp.one_lt hcop.symm (mul_comm p q)⟩
  have hedist : (cyclicDivisorPsiGraph N).edist vp vq = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hnadj, hcommon⟩
  exact hedist ▸ SimpleGraph.edist_le_ediam

/-- If $G$ is a finite cyclic group whose order has at least two distinct prime divisors
($|\pi(G)| \ge 2$), then $\psi_G$ is connected. -/
theorem connected_psiDivisibilityGraph_of_two_le_primeFactors {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hπ : 2 ≤ (Nat.card G).primeFactors.card) :
    (psiDivisibilityGraph G).Connected := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Nat.card G).primeFactors.card)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
  rw [iso.connected_iff]
  have _ : Nonempty (NontrivialDivisor (Nat.card G)) := ⟨⟨p, hp_dvd, hp.one_lt⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  apply SimpleGraph.reachable_of_edist_ne_top
  have hle := edist_cyclicDivisorPsiGraph_le_four hπ u v
  intro htop
  rw [htop] at hle
  exact absurd hle (by decide)

/-- If $G$ is a finite cyclic group with $|\pi(G)| \ge 2$, then the extended diameter of $\psi_G$
satisfies $2 \le \mathrm{ediam}(\psi_G) \le 4$. -/
theorem ediam_psiDivisibilityGraph_bounds_of_two_le_primeFactors {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hπ : 2 ≤ (Nat.card G).primeFactors.card) :
    2 ≤ (psiDivisibilityGraph G).ediam ∧ (psiDivisibilityGraph G).ediam ≤ 4 := by
  let iso := cyclicPsiDivisibilityGraphIso (rfl : Nat.card G = Nat.card G)
  rw [iso_ediam_eq iso]
  exact ⟨two_le_ediam_cyclicDivisorPsiGraph hπ,
    SimpleGraph.ediam_le_of_edist_le (edist_cyclicDivisorPsiGraph_le_four hπ)⟩

/-- If $G$ is a finite cyclic group with $|\pi(G)| \ge 2$, then the `ℕ`-valued diameter of
$\psi_G$ satisfies $2 \le \mathrm{diam}(\psi_G) \le 4$. -/
theorem diam_psiDivisibilityGraph_bounds_of_two_le_primeFactors {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hπ : 2 ≤ (Nat.card G).primeFactors.card) :
    2 ≤ (psiDivisibilityGraph G).diam ∧ (psiDivisibilityGraph G).diam ≤ 4 := by
  obtain ⟨hlo, hhi⟩ := ediam_psiDivisibilityGraph_bounds_of_two_le_primeFactors hπ
  have hne_top : (psiDivisibilityGraph G).ediam ≠ ⊤ := by
    intro htop
    rw [htop] at hhi
    exact absurd hhi (by decide)
  rw [SimpleGraph.diam]
  exact ⟨ENat.toNat_le_toNat hlo hne_top, ENat.toNat_le_toNat hhi (by decide)⟩

end ConnectedMultiPrime

/-! ### 3. Disconnectedness and Component Count for Prime-Power Cyclic Groups -/

section DisconnectedPrimePower

private lemma eq_of_isIsolated_of_reachable {V : Type*} {Γ : SimpleGraph V} {u v : V}
    (hu : Γ.IsIsolated u) (hr : Γ.Reachable u v) : u = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim (hu _ hadj)

private noncomputable def connectedComponentEquivSumIsolated {V : Type*} {Γ : SimpleGraph V}
    {v₀ : V} (hv₀ : ¬ Γ.IsIsolated v₀)
    (hreach : ∀ u v : V, ¬ Γ.IsIsolated u → ¬ Γ.IsIsolated v → Γ.Reachable u v) :
    Γ.ConnectedComponent ≃ Unit ⊕ {v : V // Γ.IsIsolated v} := by
  classical
  let fromSum : Unit ⊕ {v : V // Γ.IsIsolated v} → Γ.ConnectedComponent
    | Sum.inl () => Γ.connectedComponentMk v₀
    | Sum.inr v => Γ.connectedComponentMk v.1
  have hinj : Function.Injective fromSum := by
    rintro (⟨⟩ | ⟨v₁, hv₁⟩) (⟨⟩ | ⟨v₂, hv₂⟩) heq
    · rfl
    · exfalso
      have hr : Γ.Reachable v₂ v₀ := (SimpleGraph.ConnectedComponent.eq.mp heq).symm
      exact hv₀ (eq_of_isIsolated_of_reachable hv₂ hr ▸ hv₂)
    · exfalso
      have hr : Γ.Reachable v₁ v₀ := SimpleGraph.ConnectedComponent.eq.mp heq
      exact hv₀ (eq_of_isIsolated_of_reachable hv₁ hr ▸ hv₁)
    · have hr : Γ.Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.eq.mp heq
      exact congrArg Sum.inr (Subtype.ext (eq_of_isIsolated_of_reachable hv₁ hr))
  have hsurj : Function.Surjective fromSum := by
    intro c
    refine c.ind fun v ↦ ?_
    by_cases hv : Γ.IsIsolated v
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩
    · exact ⟨Sum.inl (), SimpleGraph.ConnectedComponent.sound (hreach v₀ v hv₀ hv)⟩
  exact (Equiv.ofBijective fromSum ⟨hinj, hsurj⟩).symm

private lemma card_connectedComponent_eq_one_add_isolated {V : Type*} [Finite V]
    {Γ : SimpleGraph V} {v₀ : V} (hv₀ : ¬ Γ.IsIsolated v₀)
    (hreach : ∀ u v : V, ¬ Γ.IsIsolated u → ¬ Γ.IsIsolated v → Γ.Reachable u v) :
    Nat.card Γ.ConnectedComponent = 1 + Nat.card {v : V // Γ.IsIsolated v} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype {v : V // Γ.IsIsolated v} := Fintype.ofFinite _
  rw [Nat.card_congr (connectedComponentEquivSumIsolated hv₀ hreach),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit,
    ← Nat.card_eq_fintype_card]

private lemma exists_minFac_reachable_of_not_isIsolated {p n : ℕ} (hp : p.Prime)
    {u : NontrivialDivisor (p ^ n)} (hu : ¬ (cyclicDivisorPsiGraph (p ^ n)).IsIsolated u) :
    ∃ (c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n),
      (2 * c + 1) * (2 * c + 1) ≤ 2 * n + 1 ∧
        (cyclicDivisorPsiGraph (p ^ n)).Reachable u (primePowDivisor hp c hc1 hcn) := by
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated] at hu
  obtain ⟨w, hadj⟩ := hu
  obtain ⟨α, hα1, hαn, hu_eq, _⟩ := nontrivialDivisor_prime_pow_eq hp u
  obtain ⟨s, hs1, hsn, hw_eq, _⟩ := nontrivialDivisor_prime_pow_eq hp w
  have hu_div : u = primePowDivisor hp α hα1 hαn := Subtype.ext hu_eq
  have hw_div : w = primePowDivisor hp s hs1 hsn := Subtype.ext hw_eq
  have hadj_uw : (cyclicDivisorPsiGraph (p ^ n)).Adj u w := hadj
  rw [hu_div, hw_div, primePowDivisor_adj_iff hp hα1 hαn hs1 hsn] at hadj
  obtain ⟨a₀, a₁, ha₁1, ha₁n, ha₀1, ha₀_lt_a₁, hdvd_max, hreach_max⟩ :
      ∃ (a₀ a₁ : ℕ) (ha₁1 : 1 ≤ a₁) (ha₁n : a₁ ≤ n),
        1 ≤ a₀ ∧ a₀ < a₁ ∧ (2 * a₀ + 1 ∣ 2 * a₁ + 1) ∧
          (cyclicDivisorPsiGraph (p ^ n)).Reachable u (primePowDivisor hp a₁ ha₁1 ha₁n) := by
    rcases lt_or_gt_of_ne hadj.1 with hlt | hgt
    · refine ⟨α, s, hs1, hsn, hα1, hlt, hadj.2.resolve_right fun hb ↦ ?_,
        hw_div ▸ hadj_uw.reachable⟩
      have := Nat.le_of_dvd (by omega) hb; omega
    · refine ⟨s, α, hα1, hαn, hs1, hgt, hadj.2.resolve_left fun hb ↦ ?_, hu_div ▸ .rfl⟩
      have := Nat.le_of_dvd (by omega) hb; omega
  let M := 2 * a₁ + 1
  have hnot_pr : ¬ M.Prime := fun hpr ↦ by
    rcases (Nat.dvd_prime hpr).mp hdvd_max with h1 | heq <;> omega
  let d := M.minFac
  have hd_pr : d.Prime := Nat.minFac_prime (by omega : M ≠ 1)
  have hd_dvd : d ∣ M := Nat.minFac_dvd M
  have hd_sq : d * d ≤ M := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < M) hnot_pr
  have hd_odd : Odd d := by
    have hM_odd : Odd M := ⟨a₁, rfl⟩
    obtain ⟨k, hk⟩ := hd_dvd
    rw [hk] at hM_odd
    exact (Nat.odd_mul.mp hM_odd).1
  obtain ⟨c, hc_eq⟩ := hd_odd
  have hc1 : 1 ≤ c := by have := hd_pr.two_le; omega
  have hc_lt_a₁ : c < a₁ := by
    have h3 : 3 ≤ d := by omega
    have hlt_M : d < M := by nlinarith
    omega
  have hcn : c ≤ n := le_trans hc_lt_a₁.le ha₁n
  have hadj_step : (cyclicDivisorPsiGraph (p ^ n)).Adj
      (primePowDivisor hp a₁ (by omega) ha₁n) (primePowDivisor hp c hc1 hcn) :=
    (primePowDivisor_adj_iff hp (by omega) ha₁n hc1 hcn).mpr
      ⟨hc_lt_a₁.ne', Or.inr (hc_eq ▸ hd_dvd)⟩
  refine ⟨c, hc1, hcn, ?_, hreach_max.trans hadj_step.reachable⟩
  have hM_le : M ≤ 2 * n + 1 := by omega
  nlinarith

private lemma reachable_primePowDivisor_of_not_isIsolated {p n : ℕ} (hp : p.Prime)
    {u v : NontrivialDivisor (p ^ n)}
    (hu : ¬ (cyclicDivisorPsiGraph (p ^ n)).IsIsolated u)
    (hv : ¬ (cyclicDivisorPsiGraph (p ^ n)).IsIsolated v) :
    (cyclicDivisorPsiGraph (p ^ n)).Reachable u v := by
  obtain ⟨c₁, hc₁1, hc₁n, hsq₁, hr₁⟩ := exists_minFac_reachable_of_not_isIsolated hp hu
  obtain ⟨c₂, hc₂1, hc₂n, hsq₂, hr₂⟩ := exists_minFac_reachable_of_not_isIsolated hp hv
  have hP_le : (2 * c₁ + 1) * (2 * c₂ + 1) ≤ 2 * n + 1 := by
    rcases le_total c₁ c₂ with hle | hle <;> nlinarith
  obtain ⟨m, hm_eq⟩ : Odd ((2 * c₁ + 1) * (2 * c₂ + 1)) := Odd.mul ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
  have hc₁_lt_m : c₁ < m := by nlinarith
  have hc₂_lt_m : c₂ < m := by nlinarith
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hadj₁ : (cyclicDivisorPsiGraph (p ^ n)).Adj
      (primePowDivisor hp c₁ hc₁1 hc₁n) (primePowDivisor hp m hm1 hmn) :=
    (primePowDivisor_adj_iff hp hc₁1 hc₁n hm1 hmn).mpr
      ⟨hc₁_lt_m.ne, Or.inl (hm_eq ▸ dvd_mul_right _ _)⟩
  have hadj₂ : (cyclicDivisorPsiGraph (p ^ n)).Adj
      (primePowDivisor hp m hm1 hmn) (primePowDivisor hp c₂ hc₂1 hc₂n) :=
    (primePowDivisor_adj_iff hp hm1 hmn hc₂1 hc₂n).mpr
      ⟨hc₂_lt_m.ne', Or.inr (hm_eq ▸ dvd_mul_left _ _)⟩
  exact hr₁.trans (hadj₁.reachable.trans (hadj₂.reachable.trans hr₂.symm))

/-- For any finite cyclic group $G$ of prime-power order $p^n$ with $p$ prime and $n \ge 2$,
Bertrand's postulate applied to $n + 1$ yields an odd prime $q = 2z + 1$ with
$n + 1 < q \le 2n + 1$, giving an isolated vertex $v \in V(\psi_G)$ of order $p^z$. -/
theorem exists_isIsolated_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hG : Nat.card G = p ^ n) :
    ∃ v : PsiVertex G, (psiDivisibilityGraph G).IsIsolated v := by
  obtain ⟨q, hq_pr, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n + 1) (by omega)
  have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
  obtain ⟨z, hz_eq⟩ := hq_odd
  have hz1 : 1 ≤ z := by omega
  have hzn : z ≤ n := by omega
  let iso := cyclicPsiDivisibilityGraphIso hG
  let dz : NontrivialDivisor (p ^ n) := primePowDivisor hp z hz1 hzn
  have hdz_iso : (cyclicDivisorPsiGraph (p ^ n)).IsIsolated dz :=
    (isIsolated_primePowDivisor_iff_prime_and_lt hp hz1 hzn).mpr ⟨hz_eq ▸ hq_pr, by omega⟩
  refine ⟨iso.symm dz, ?_⟩
  rw [iso_isIsolated_iff iso, iso.apply_symm_apply]
  exact hdz_iso

/-- For any finite cyclic group $G$ of prime-power order $p^n$ with $p$ prime and $n \ge 2$,
$\psi_G$ is disconnected. -/
theorem not_connected_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hG : Nat.card G = p ^ n) :
    ¬ (psiDivisibilityGraph G).Connected := by
  obtain ⟨v, hv_iso⟩ := exists_isIsolated_psiDivisibilityGraph_prime_pow hp hn hG
  let iso := cyclicPsiDivisibilityGraphIso hG
  have hcard : 2 ≤ Nat.card (PsiVertex G) := by
    rw [Nat.card_congr iso.toEquiv, card_nontrivialDivisor_prime_pow hp]
    exact hn
  have _ : Nontrivial (PsiVertex G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact fun hconn ↦ hconn.preconnected.not_isIsolated v hv_iso

/-- For any finite cyclic group $G$ of prime-power order $p^n$ with $p$ prime and $n \ge 4$,
all non-isolated vertices of $\psi_G$ form a single connected component, so
$$k(\psi_G) = 1 + |I(V(\psi_G))|.$$ -/
theorem card_connectedComponent_psiDivisibilityGraph_prime_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n) (hG : Nat.card G = p ^ n) :
    Nat.card (psiDivisibilityGraph G).ConnectedComponent =
      1 + Nat.card {v : PsiVertex G // (psiDivisibilityGraph G).IsIsolated v} := by
  let _ : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let iso := cyclicPsiDivisibilityGraphIso hG
  rw [Nat.card_congr iso.connectedComponentEquiv, Nat.card_congr (isoIsolatedEquiv iso)]
  let d₁ : NontrivialDivisor (p ^ n) := primePowDivisor hp 1 le_rfl (by omega)
  let d₄ : NontrivialDivisor (p ^ n) := primePowDivisor hp 4 (by decide) hn
  have hadj14 : (cyclicDivisorPsiGraph (p ^ n)).Adj d₁ d₄ :=
    (primePowDivisor_adj_iff hp le_rfl (by omega) (by decide) hn).mpr
      ⟨by decide, Or.inl (by decide)⟩
  exact card_connectedComponent_eq_one_add_isolated hadj14.not_isIsolated_left
    fun _ _ hu hv ↦ reachable_primePowDivisor_of_not_isIsolated hp hu hv

/-- Combined statement for a finite cyclic group $G$ of prime-power order $p^n$ ($p$ prime,
$n \ge 4$): $\psi_G$ is disconnected and has $1 + |I(V(\psi_G))|$ connected components. -/
theorem not_connected_and_card_connectedComponent_prime_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n) (hG : Nat.card G = p ^ n) :
    ¬ (psiDivisibilityGraph G).Connected ∧
      Nat.card (psiDivisibilityGraph G).ConnectedComponent =
        1 + Nat.card {v : PsiVertex G // (psiDivisibilityGraph G).IsIsolated v} :=
  ⟨not_connected_psiDivisibilityGraph_prime_pow hp (by omega) hG,
    card_connectedComponent_psiDivisibilityGraph_prime_pow hp hn hG⟩

end DisconnectedPrimePower

/-! ### 4. Bidirectional Converses and Concrete Witnesses -/

section ConversesAndWitnesses

private lemma card_eq_prime_pow_of_primeFactors_card_eq_one {N : ℕ} (hN : 0 < N)
    (hc : N.primeFactors.card = 1) :
    ∃ p n, p.Prime ∧ 1 ≤ n ∧ N = p ^ n := by
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < N.primeFactors.card)
  have hpf : N.primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp_mem, fun q hq ↦ Finset.card_le_one.mp (by omega : N.primeFactors.card ≤ 1) q hq p hp_mem⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hn : 1 ≤ N.factorization p :=
    hp.factorization_pos_of_dvd hN.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  refine ⟨p, N.factorization p, hp, hn, ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN.ne']
  rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton]

/-- For any finite cyclic group $G$, $\psi_G$ is connected if and only if $|G|$ is prime or
$|\pi(G)| \ge 2$. -/
theorem connected_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (psiDivisibilityGraph G).Connected ↔
      (∃ p, p.Prime ∧ Nat.card G = p) ∨ 2 ≤ (Nat.card G).primeFactors.card := by
  refine ⟨fun hconn ↦ ?_, fun h ↦ ?_⟩
  · have hne : Nonempty (PsiVertex G) := hconn.nonempty
    have _ : Nontrivial G := (nonempty_psiVertex_iff G).mp hne
    have hgt1 : 1 < Nat.card G := Finite.one_lt_card
    have hpf_pos : 0 < (Nat.card G).primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hgt1)
    rcases lt_or_ge (Nat.card G).primeFactors.card 2 with hlt2 | hge2
    · have hpf1 : (Nat.card G).primeFactors.card = 1 := by omega
      obtain ⟨p, n, hp, hn1, hcard⟩ :=
        card_eq_prime_pow_of_primeFactors_card_eq_one Nat.card_pos hpf1
      rcases eq_or_ne n 1 with rfl | hne1
      · exact Or.inl ⟨p, hp, by simpa using hcard⟩
      · exact False.elim
          (not_connected_psiDivisibilityGraph_prime_pow hp (by omega) hcard hconn)
    · exact Or.inr hge2
  · rcases h with ⟨p, hp, hcard⟩ | hge2
    · exact (connected_and_diam_zero_psiDivisibilityGraph_prime hp hcard).1
    · exact connected_psiDivisibilityGraph_of_two_le_primeFactors hge2

/-- For any finite cyclic group $G$, $\psi_G$ is connected with extended diameter satisfying
$2 \le \mathrm{ediam}(\psi_G) \le 4$ if and only if $|\pi(G)| \ge 2$. -/
theorem connected_and_ediam_bounds_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G]
    [IsCyclic G] :
    ((psiDivisibilityGraph G).Connected ∧
        2 ≤ (psiDivisibilityGraph G).ediam ∧ (psiDivisibilityGraph G).ediam ≤ 4) ↔
      2 ≤ (Nat.card G).primeFactors.card := by
  refine ⟨fun ⟨hconn, hlo, _⟩ ↦ ?_, fun hge2 ↦
    ⟨connected_psiDivisibilityGraph_of_two_le_primeFactors hge2,
      ediam_psiDivisibilityGraph_bounds_of_two_le_primeFactors hge2⟩⟩
  rcases (connected_psiDivisibilityGraph_iff G).mp hconn with ⟨p, hp, hcard⟩ | hge2
  · have hed0 := (connected_and_diam_zero_psiDivisibilityGraph_prime hp hcard).2.1
    rw [hed0] at hlo
    exact absurd hlo (by decide)
  · exact hge2

/-- For any finite cyclic group $G$, $\psi_G$ is connected with diameter satisfying
$2 \le \mathrm{diam}(\psi_G) \le 4$ if and only if $|\pi(G)| \ge 2$. -/
theorem connected_and_diam_bounds_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G]
    [IsCyclic G] :
    ((psiDivisibilityGraph G).Connected ∧
        2 ≤ (psiDivisibilityGraph G).diam ∧ (psiDivisibilityGraph G).diam ≤ 4) ↔
      2 ≤ (Nat.card G).primeFactors.card := by
  refine ⟨fun ⟨hconn, hlo, _⟩ ↦ ?_, fun hge2 ↦
    ⟨connected_psiDivisibilityGraph_of_two_le_primeFactors hge2,
      diam_psiDivisibilityGraph_bounds_of_two_le_primeFactors hge2⟩⟩
  rcases (connected_psiDivisibilityGraph_iff G).mp hconn with ⟨p, hp, hcard⟩ | hge2
  · have hd0 := (connected_and_diam_zero_psiDivisibilityGraph_prime hp hcard).2.2
    omega
  · exact hge2

/-- For a nontrivial finite cyclic group $G$, $\psi_G$ is disconnected if and only if
$|G| = p^n$ for some prime $p$ and $n \ge 2$. -/
theorem not_connected_psiDivisibilityGraph_iff (G : Type*) [Group G] [Finite G] [IsCyclic G]
    [Nontrivial G] :
    ¬ (psiDivisibilityGraph G).Connected ↔
      ∃ p n, p.Prime ∧ 2 ≤ n ∧ Nat.card G = p ^ n := by
  refine ⟨fun hnconn ↦ ?_, fun ⟨p, n, hp, hn2, hcard⟩ ↦
    not_connected_psiDivisibilityGraph_prime_pow hp hn2 hcard⟩
  have hgt1 : 1 < Nat.card G := Finite.one_lt_card
  have hpf_pos : 0 < (Nat.card G).primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hgt1)
  have hpf1 : (Nat.card G).primeFactors.card = 1 := by
    by_contra hne1
    exact hnconn (connected_psiDivisibilityGraph_of_two_le_primeFactors (by omega))
  obtain ⟨p, n, hp, hn1, hcard⟩ :=
    card_eq_prime_pow_of_primeFactors_card_eq_one Nat.card_pos hpf1
  rcases eq_or_ne n 1 with rfl | hne1
  · exact False.elim
      (hnconn (connected_and_diam_zero_psiDivisibilityGraph_prime hp (by simpa using hcard)).1)
  · exact ⟨p, n, hp, by omega, hcard⟩

/-- For any finite cyclic group $G$, $\psi_G$ is disconnected and satisfies
$k(\psi_G) = 1 + |I(V(\psi_G))|$ if and only if $|G| = p^n$ for some prime $p$ and $n \ge 4$. -/
theorem not_connected_and_card_connectedComponent_eq_iff (G : Type*) [Group G] [Finite G]
    [IsCyclic G] :
    (¬ (psiDivisibilityGraph G).Connected ∧
        Nat.card (psiDivisibilityGraph G).ConnectedComponent =
          1 + Nat.card {v : PsiVertex G // (psiDivisibilityGraph G).IsIsolated v}) ↔
      ∃ p n, p.Prime ∧ 4 ≤ n ∧ Nat.card G = p ^ n := by
  refine ⟨fun ⟨hnconn, hcomp⟩ ↦ ?_, fun ⟨p, n, hp, hn4, hcard⟩ ↦
    not_connected_and_card_connectedComponent_prime_pow hp hn4 hcard⟩
  by_cases hnt : Nontrivial G
  · obtain ⟨p, n, hp, hn2, hcard⟩ := (not_connected_psiDivisibilityGraph_iff G).mp hnconn
    rcases lt_or_ge n 4 with hlt4 | hge4
    · exfalso
      have hn_cases : n = 2 ∨ n = 3 := by omega
      rcases hn_cases with rfl | rfl
      · have hcc := (not_connected_and_card_connectedComponent_prime_sq hp hcard).2
        have hiso := card_isIsolated_psiDivisibilityGraph_prime_pow hp hcard
        have hiso_val :
            ((Finset.Icc 1 2).filter fun α ↦
              (2 * α + 1).Prime ∧ 2 * 2 + 1 < 3 * (2 * α + 1)).card = 2 := by decide
        omega
      · have hcc := (not_connected_and_card_connectedComponent_prime_cube hp hcard).2
        have hiso := card_isIsolated_psiDivisibilityGraph_prime_pow hp hcard
        have hiso_val :
            ((Finset.Icc 1 3).filter fun α ↦
              (2 * α + 1).Prime ∧ 2 * 3 + 1 < 3 * (2 * α + 1)).card = 3 := by decide
        omega
    · exact ⟨p, n, hp, hge4, hcard⟩
  · exfalso
    have _ : IsEmpty (PsiVertex G) := not_nonempty_iff.mp (mt (nonempty_psiVertex_iff G).mp hnt)
    have hcc0 : Nat.card (psiDivisibilityGraph G).ConnectedComponent = 0 := Nat.card_of_isEmpty
    omega

/-- Concrete multi-prime witness on $C_6$ (`Multiplicative (ZMod 6)`): $\psi_{C_6}$ is connected
and its diameter satisfies $2 \le \mathrm{diam}(\psi_{C_6}) \le 4$. -/
theorem connected_and_diam_bounds_zmod_six :
    (psiDivisibilityGraph (Multiplicative (ZMod 6))).Connected ∧
      2 ≤ (psiDivisibilityGraph (Multiplicative (ZMod 6))).diam ∧
      (psiDivisibilityGraph (Multiplicative (ZMod 6))).diam ≤ 4 := by
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hpf : 2 ≤ (Nat.card (Multiplicative (ZMod 6))).primeFactors.card := by
    rw [hcard]
    have hsub : ({2, 3} : Finset ℕ) ⊆ (6 : ℕ).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [Nat.mem_primeFactors] <;> decide
    calc 2 = ({2, 3} : Finset ℕ).card := by decide
      _ ≤ (6 : ℕ).primeFactors.card := Finset.card_le_card hsub
  exact (connected_and_diam_bounds_psiDivisibilityGraph_iff _).mpr hpf

/-- Concrete prime-power witness on $C_{16}$ (`Multiplicative (ZMod 16)`, $16 = 2^4$):
$\psi_{C_{16}}$ is disconnected, has $2$ isolated vertices ($C_4$ and $C_8$), and has
$1 + 2 = 3$ connected components ($C_2 \sim C_{16}$, $C_4$, and $C_8$). -/
theorem not_connected_and_components_zmod_sixteen :
    ¬ (psiDivisibilityGraph (Multiplicative (ZMod 16))).Connected ∧
      Nat.card {v : PsiVertex (Multiplicative (ZMod 16)) //
        (psiDivisibilityGraph (Multiplicative (ZMod 16))).IsIsolated v} = 2 ∧
      Nat.card (psiDivisibilityGraph (Multiplicative (ZMod 16))).ConnectedComponent = 3 := by
  have hcard : Nat.card (Multiplicative (ZMod 16)) = 2 ^ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    decide
  have hmain := not_connected_and_card_connectedComponent_prime_pow Nat.prime_two le_rfl hcard
  have hiso := card_isIsolated_psiDivisibilityGraph_prime_pow Nat.prime_two hcard
  have hiso_val :
      ((Finset.Icc 1 4).filter fun α ↦
        (2 * α + 1).Prime ∧ 2 * 4 + 1 < 3 * (2 * α + 1)).card = 2 := by decide
  exact ⟨hmain.1, hiso.trans hiso_val, by omega⟩

end ConversesAndWitnesses

end Papers.arxiv_2203_00071
