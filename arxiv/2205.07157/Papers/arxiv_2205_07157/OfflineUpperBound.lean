module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Separating the Online and
   Offline DP-Chromatic Numbers", arXiv:2205.07157, https://arxiv.org/abs/2205.07157, DOI:
   https://doi.org/10.37236/11548. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_07157.Gadget

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Offline DP-Coloring Upper Bounds for $H_t$ and $G_t$

Formalizes the offline DP-colorability upper bounds for $H_t$ and $G_t$ in Peter Bradshaw,
*Separating the Online and Offline DP-Chromatic Numbers*, under standard Lean axioms:

1. **Blocked clique sets & fiber incidence (`blockedCliques`, `interBlocked`)**: for each vertex
   `x : GadgetX t` and color `c` in `C : (hGraph t).DPCover (hSizes t)`, `blockedCliques C x c`
   records the clique indices `ℓ` whose `x.1`-vertex has a cover neighbor of `(x, c)`. Each `ℓ`
   belongs to `blockedCliques C x c` for at most `t + 1` colors `c`.
2. **DP-$h$-colorability of $H_t$ (`isDPColorable_hGraph`)**: `(hGraph t).IsDPColorable (hSizes t)`
   for `1 ≤ t`, proved by greedily coloring `GadgetX t` to maintain the intersection bound
   `((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t)`, and then
   completing each clique $K^\ell$ via maximum-blocked-count induction.
3. **DP-chromatic upper bound on $G_t$ (`isDPColorable_mainGraph`,
   `dpChromaticNumber_mainGraph_le`)**: `(mainGraph t).IsDPColorable (fun _ ↦ kVal t - t + 1)`
   and `(mainGraph t).dpChromaticNumber ≤ kVal t - t + 1` for `1 ≤ t`, proved by coloring
   $y_1, \dots, y_{k - 2t}$ arbitrarily and reducing each copy of $H_t$ to `isDPColorable_hGraph`.

## Main declarations

* `blockedCliques`, `mem_blockedCliques_iff`, `interBlocked`, `mem_interBlocked_iff`.
* `isDPColorable_hGraph`.
* `isDPColorable_mainGraph`, `dpChromaticNumber_mainGraph_le`.

## Source correspondence

Formalized from `arXiv:2205.07157` (`DP_DPP_9-19.tex`):
*  (`DP_DPP_9-19.tex:147-178`) — `blockedCliques`, `interBlocked`,
  `isDPColorable_hGraph`.
* Unlabelled Theorem (`DP_DPP_9-19.tex:185-192`) — `isDPColorable_mainGraph`,
  `dpChromaticNumber_mainGraph_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07157

open SimpleGraph

/-! ### 1. Blocked Clique Sets and Fiber Incidence Bound -/

section BlockedCliques

/-- The set $S_c \subseteq [(t+1)k^t]$ of clique indices `ℓ` for which the fiber over
`.inl (ℓ, x.1)` contains a cover neighbor of `⟨.inr x, c⟩` in `C`. -/
noncomputable def blockedCliques {t : ℕ} (C : (hGraph t).DPCover (hSizes t))
    (x : GadgetX t) (c : Fin (hSizes t (.inr x))) :
    Finset (GadgetCliqueIdx t (kVal t)) := by
  classical
  exact Finset.univ.filter fun ℓ ↦
    ∃ d : Fin (hSizes t (.inl (ℓ, x.1))), C.graph.Adj ⟨.inr x, c⟩ ⟨.inl (ℓ, x.1), d⟩

/-- Membership characterization for `blockedCliques`. -/
@[simp]
theorem mem_blockedCliques_iff {t : ℕ} {C : (hGraph t).DPCover (hSizes t)}
    {x : GadgetX t} {c : Fin (hSizes t (.inr x))} {ℓ : GadgetCliqueIdx t (kVal t)} :
    ℓ ∈ blockedCliques C x c ↔
      ∃ d : Fin (hSizes t (.inl (ℓ, x.1))), C.graph.Adj ⟨.inr x, c⟩ ⟨.inl (ℓ, x.1), d⟩ := by
  classical
  rw [blockedCliques, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ℓ)

/-- The common intersection $\bigcap_{y \in A} S_{colX(y)}$ of blocked clique indices over
`A : Finset (GadgetX t)`. When `A = ∅`, this equals `Finset.univ`. -/
noncomputable def interBlocked {t : ℕ} (C : (hGraph t).DPCover (hSizes t))
    (colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x)))
    (A : Finset (GadgetX t)) : Finset (GadgetCliqueIdx t (kVal t)) := by
  classical
  exact Finset.univ.filter fun ℓ ↦ ∀ y ∈ A, ℓ ∈ blockedCliques C y (colX y)

/-- Membership characterization for `interBlocked`. -/
@[simp]
theorem mem_interBlocked_iff {t : ℕ} {C : (hGraph t).DPCover (hSizes t)}
    {colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x))} {A : Finset (GadgetX t)}
    {ℓ : GadgetCliqueIdx t (kVal t)} :
    ℓ ∈ interBlocked C colX A ↔ ∀ y ∈ A, ℓ ∈ blockedCliques C y (colX y) := by
  classical
  rw [interBlocked, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ℓ)

private lemma interBlocked_empty {t : ℕ} (C : (hGraph t).DPCover (hSizes t))
    (colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x))) :
    interBlocked C colX ∅ = Finset.univ := by
  ext ℓ
  simp

private lemma interBlocked_congr {t : ℕ} (C : (hGraph t).DPCover (hSizes t))
    {col₁ col₂ : ∀ x : GadgetX t, Fin (hSizes t (.inr x))} {A : Finset (GadgetX t)}
    (h : ∀ y ∈ A, col₁ y = col₂ y) :
    interBlocked C col₁ A = interBlocked C col₂ A := by
  ext ℓ
  simp only [mem_interBlocked_iff]
  constructor <;> intro hℓ y hy
  · rw [← h y hy]; exact hℓ y hy
  · rw [h y hy]; exact hℓ y hy

private lemma interBlocked_insert {t : ℕ} (C : (hGraph t).DPCover (hSizes t))
    (colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x))) (x : GadgetX t)
    (A : Finset (GadgetX t)) :
    interBlocked C colX (insert x A) =
      blockedCliques C x (colX x) ∩ interBlocked C colX A := by
  ext ℓ
  simp only [mem_interBlocked_iff, Finset.mem_inter, Finset.mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hA⟩ y (rfl | hy)
    · exact hx
    · exact hA y hy

private lemma card_filter_mem_blockedCliques_le {t : ℕ}
    (C : (hGraph t).DPCover (hSizes t)) (x : GadgetX t) (ℓ : GadgetCliqueIdx t (kVal t)) :
    (Finset.univ.filter (fun c : Fin (hSizes t (.inr x)) ↦
      ℓ ∈ blockedCliques C x c)).card ≤ t + 1 := by
  classical
  let S : Finset (Fin (hSizes t (.inr x))) :=
    Finset.univ.filter fun c ↦ ℓ ∈ blockedCliques C x c
  have hex : ∀ c ∈ S, ∃ d : Fin (hSizes t (.inl (ℓ, x.1))),
      C.graph.Adj ⟨.inr x, c⟩ ⟨.inl (ℓ, x.1), d⟩ := fun c hc ↦
    mem_blockedCliques_iff.mp (Finset.mem_filter.mp hc).2
  let f : Fin (hSizes t (.inr x)) → Fin (hSizes t (.inl (ℓ, x.1))) := fun c ↦
    if hc : c ∈ S then (hex c hc).choose else ⟨0, by rw [hSizes_inl]; exact Nat.succ_pos t⟩
  have hf_spec : ∀ (c : Fin (hSizes t (.inr x))) (hc : c ∈ S),
      C.graph.Adj ⟨.inr x, c⟩ ⟨.inl (ℓ, x.1), f c⟩ := by
    intro c hc
    dsimp only [f]
    split_ifs
    exact (hex c hc).choose_spec
  have hinj : Set.InjOn f S := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h₁ : C.graph.Adj ⟨.inr x, c₁⟩ ⟨.inl (ℓ, x.1), f c₁⟩ := hf_spec c₁ hc₁
    have h₂ : C.graph.Adj ⟨.inr x, c₂⟩ ⟨.inl (ℓ, x.1), f c₁⟩ := heq ▸ hf_spec c₂ hc₂
    have hadj : (hGraph t).Adj (.inr x) (.inl (ℓ, x.1)) :=
      (gadgetGraph_adj_inr_inl t (kVal t) x (ℓ, x.1)).mpr rfl
    exact C.adj_unique_left hadj c₁ c₂ (f c₁) h₁ h₂
  have hle : S.card ≤ (Finset.univ : Finset (Fin (hSizes t (.inl (ℓ, x.1))))).card :=
    Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  simpa [S, Finset.card_univ, Fintype.card_fin, hSizes_inl] using hle

private lemma sum_card_inter_blockedCliques_le {t : ℕ}
    (C : (hGraph t).DPCover (hSizes t)) (x : GadgetX t)
    (T : Finset (GadgetCliqueIdx t (kVal t))) :
    ∑ c : Fin (hSizes t (.inr x)), (blockedCliques C x c ∩ T).card ≤ (t + 1) * T.card := by
  classical
  have hcard : ∀ c : Fin (hSizes t (.inr x)),
      (blockedCliques C x c ∩ T).card =
        ∑ ℓ ∈ T, (if ℓ ∈ blockedCliques C x c then 1 else 0) := by
    intro c
    have heq : blockedCliques C x c ∩ T = T.filter (fun ℓ ↦ ℓ ∈ blockedCliques C x c) := by
      ext ℓ
      simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [heq, Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  calc
    ∑ ℓ ∈ T, ∑ c : Fin (hSizes t (.inr x)), (if ℓ ∈ blockedCliques C x c then 1 else 0)
      = ∑ ℓ ∈ T, (Finset.univ.filter fun c : Fin (hSizes t (.inr x)) ↦
          ℓ ∈ blockedCliques C x c).card := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.card_filter]
    _ ≤ ∑ _ℓ ∈ T, (t + 1) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ card_filter_mem_blockedCliques_le C x ℓ
    _ = (t + 1) * T.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

end BlockedCliques

/-! ### 2. Greedy Coloring of $X$ Maintaining $(\star)$ -/

section GreedyX

private lemma nat_le_of_pow_le_left {a b n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  exact absurd (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) hn) (Nat.not_lt.mpr h)

private lemma nat_lt_of_pow_lt_left {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hle
  exact absurd (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) n) (Nat.not_le.mpr h)

private lemma add_one_le_two_pow {t : ℕ} (ht : 1 ≤ t) : t + 1 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ, mul_two]
    omega

private lemma mul_sub_exp_ge {t : ℕ} (ht : 1 ≤ t) :
    8 * t ^ 4 ≤ (t + 1) * (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) := by
  have h23 : t ^ 2 ≤ t ^ 3 := by
    calc
      t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
      _ ≤ t ^ 2 * t := Nat.mul_le_mul_left _ ht
      _ = t ^ 3 := by ring
  have hsub : (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) + 8 * t ^ 2 + 4 = 8 * t ^ 3 + 8 * t := by
    omega
  have hmul : (t + 1) * ((8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) + 8 * t ^ 2 + 4) =
      (t + 1) * (8 * t ^ 3 + 8 * t) := congrArg ((t + 1) * ·) hsub
  have hlhs : (t + 1) * ((8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) + 8 * t ^ 2 + 4) =
      (t + 1) * (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) + (8 * t ^ 3 + 8 * t ^ 2 + 4 * t + 4) := by
    ring
  have hrhs : (t + 1) * (8 * t ^ 3 + 8 * t) =
      8 * t ^ 4 + 8 * t ^ 3 + 8 * t ^ 2 + 8 * t := by
    ring
  omega

private lemma kVal_pow_le_two_pow_exp {t : ℕ} (ht : 1 ≤ t) :
    (kVal t) ^ t ≤ (2 ^ (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4)) ^ (t + 1) := by
  rw [kVal_def, ← Nat.pow_mul, ← Nat.pow_mul, mul_comm _ (t + 1)]
  have h4 : 8 * t ^ 3 * t = 8 * t ^ 4 := by ring
  rw [h4]
  exact Nat.pow_le_pow_right (by decide) (mul_sub_exp_ge ht)

private lemma two_pow_add_one_le_kVal_pow {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (t + 1) ≤ (kVal t) ^ t := by
  rw [kVal_def, ← Nat.pow_mul]
  have h4 : 8 * t ^ 3 * t = 8 * t ^ 4 := by ring
  rw [h4]
  have hpow : t ≤ t ^ 4 := Nat.le_self_pow (by decide) t
  have hle : t + 1 ≤ 8 * t ^ 4 := by omega
  exact Nat.pow_le_pow_right (by decide) hle

private lemma greedy_exp_bound {t : ℕ} (ht2 : 2 ≤ t) :
    1 + t + (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) + t * (t + 1) + 11 ≤ 8 * t ^ 3 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht2
  have h1 : (2 + u) ^ 2 ≤ (2 + u) ^ 3 := by
    calc
      (2 + u) ^ 2 = (2 + u) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (2 + u) ^ 2 * (2 + u) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 + u) ^ 3 := by ring
  have h2 : 8 * (2 + u) ^ 3 - 8 * (2 + u) ^ 2 + 8 * (2 + u) - 4 + 8 * (2 + u) ^ 2 + 4 =
      8 * (2 + u) ^ 3 + 8 * (2 + u) := by
    omega
  have h3 : 10 * (2 + u) + 8 ≤ 7 * (2 + u) ^ 2 := by
    have h4 : 7 * (2 + u) ^ 2 = 7 * u ^ 2 + 28 * u + 28 := by ring
    omega
  have h5 : 1 + (2 + u) + (8 * (2 + u) ^ 3 + 8 * (2 + u)) + (2 + u) * ((2 + u) + 1) + 11 =
      8 * (2 + u) ^ 3 + (2 + u) ^ 2 + 10 * (2 + u) + 12 := by
    ring
  omega

private lemma greedy_t_le_sub_exp {t : ℕ} (ht2 : 2 ≤ t) : t < 8 * t ^ 3 - 11 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht2
  have hpow : 8 * (2 + u) ^ 3 = 8 * u ^ 3 + 48 * u ^ 2 + 96 * u + 64 := by ring
  omega

private lemma greedy_final_bound_ge_two {t : ℕ} (ht2 : 2 ≤ t) :
    2 * (t + 1) * 2 ^ (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4) *
      (2 ^ (t * (t + 1) - 1) + t) < kVal t - t + 1 := by
  set E := 8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4
  have ht1 : 1 ≤ t := by omega
  have htp1 : t + 1 ≤ 2 ^ t := add_one_le_two_pow ht1
  have hsub1 : t ≤ t * (t + 1) - 1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht2
    have hmul : (2 + u) * ((2 + u) + 1) = u ^ 2 + 5 * u + 6 := by ring
    omega
  have ht_pow : t ≤ 2 ^ (t * (t + 1) - 1) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) hsub1)
  have hsum_le : 2 ^ (t * (t + 1) - 1) + t ≤ 2 ^ (t * (t + 1)) := by
    have hpos : 1 ≤ t * (t + 1) := Nat.mul_pos ht1 (Nat.succ_pos t)
    calc
      2 ^ (t * (t + 1) - 1) + t
        ≤ 2 ^ (t * (t + 1) - 1) + 2 ^ (t * (t + 1) - 1) := Nat.add_le_add_left ht_pow _
      _ = 2 ^ (t * (t + 1) - 1 + 1) := by rw [← two_mul, ← Nat.pow_succ']
      _ = 2 ^ (t * (t + 1)) := by rw [Nat.sub_add_cancel hpos]
  have hprod_le :
      2 * (t + 1) * 2 ^ E * (2 ^ (t * (t + 1) - 1) + t) ≤
        2 ^ (1 + t + E + t * (t + 1)) := by
    calc
      2 * (t + 1) * 2 ^ E * (2 ^ (t * (t + 1) - 1) + t)
        ≤ 2 * 2 ^ t * 2 ^ E * 2 ^ (t * (t + 1)) := by
          refine Nat.mul_le_mul ?_ hsum_le
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 htp1)
      _ = 2 ^ (1 + t + E + t * (t + 1)) := by
          rw [← Nat.pow_one 2]
          simp only [← Nat.pow_add]
  have hexp_le : 1 + t + E + t * (t + 1) ≤ 8 * t ^ 3 - 11 := by
    have h := greedy_exp_bound ht2
    omega
  have hpow_le : 2 ^ (1 + t + E + t * (t + 1)) ≤ 2 ^ (8 * t ^ 3 - 11) :=
    Nat.pow_le_pow_right (by decide) hexp_le
  have ht_lt_pow : t < 2 ^ (8 * t ^ 3 - 11) :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (greedy_t_le_sub_exp ht2)))
  have h11 : 11 ≤ 8 * t ^ 3 := by
    have h := greedy_t_le_sub_exp ht2
    omega
  have hpow_mul : 2 ^ (8 * t ^ 3 - 11) * 2 ^ 11 = kVal t := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h11, kVal_def]
  have h2pow : 2 * 2 ^ (8 * t ^ 3 - 11) ≤ kVal t := by
    calc
      2 * 2 ^ (8 * t ^ 3 - 11) = 2 ^ (8 * t ^ 3 - 11) * 2 := mul_comm _ _
      _ ≤ 2 ^ (8 * t ^ 3 - 11) * 2 ^ 11 := Nat.mul_le_mul_left _ (by decide)
      _ = kVal t := hpow_mul
  have hlt_k : 2 ^ (8 * t ^ 3 - 11) + t < kVal t := by omega
  have hle_k : t ≤ kVal t := le_kVal t
  omega

private lemma card_badColors_empty_t_one (C : (hGraph 1).DPCover (hSizes 1))
    (x : GadgetX 1) :
    (Finset.univ.filter fun c : Fin (hSizes 1 (.inr x)) ↦
      (kVal 1) ^ 1 < (blockedCliques C x c).card ^ 2 +
        2 * (blockedCliques C x c).card + 1).card ≤ 64 := by
  classical
  let bad := Finset.univ.filter fun c : Fin (hSizes 1 (.inr x)) ↦
    (kVal 1) ^ 1 < (blockedCliques C x c).card ^ 2 +
      2 * (blockedCliques C x c).card + 1
  change bad.card ≤ 64
  have hk : (kVal 1) ^ 1 = 256 := by rw [kVal_def]; decide
  have h16 : ∀ c ∈ bad, 16 ≤ (blockedCliques C x c).card := by
    intro c hc
    have hlt := lt_of_eq_of_lt hk.symm (Finset.mem_filter.mp hc).2
    by_contra hnot
    have hle : (blockedCliques C x c).card ≤ 15 := by omega
    have hmul : (blockedCliques C x c).card ^ 2 ≤ 15 ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hsum_bad :
      16 * bad.card ≤ ∑ c ∈ bad, (blockedCliques C x c ∩ Finset.univ).card := by
    calc
      16 * bad.card = ∑ _c ∈ bad, 16 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ bad, (blockedCliques C x c ∩ Finset.univ).card := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        rw [Finset.inter_univ]
        exact h16 c hc
  have hsum_all :
      ∑ c ∈ bad, (blockedCliques C x c ∩ Finset.univ).card ≤
        ∑ c : Fin (hSizes 1 (.inr x)), (blockedCliques C x c ∩ Finset.univ).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ bad)
  have hdouble := sum_card_inter_blockedCliques_le C x Finset.univ
  have huniv : (Finset.univ : Finset (GadgetCliqueIdx 1 (kVal 1))).card = 512 := by
    rw [Finset.card_univ, Fintype.card_fin, kVal_def]
    decide
  rw [huniv] at hdouble
  omega

private lemma card_badColors_ge_two (t : ℕ) (ht2 : 2 ≤ t)
    (C : (hGraph t).DPCover (hSizes t)) (x : GadgetX t)
    (colX : ∀ y : GadgetX t, Fin (hSizes t (.inr y)))
    (A : Finset (GadgetX t)) (hAq : A.card ≤ t)
    (hA_star : A ≠ ∅ →
      ((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t)) :
    (Finset.univ.filter fun c : Fin (hSizes t (.inr x)) ↦
      (kVal t) ^ ((t - A.card) * t) <
        ((blockedCliques C x c ∩ interBlocked C colX A).card + 1) ^ (t + 1)).card ≤
      (if A = ∅ then 2 * (t + 1) ^ 2 * 2 ^ (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4)
       else 2 * (t + 1) * 2 ^ (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4)) := by
  classical
  set E := 8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4
  set M := 2 ^ E
  set T := interBlocked C colX A
  let m : Fin (hSizes t (.inr x)) → ℕ := fun c ↦ (blockedCliques C x c ∩ T).card
  let bad := Finset.univ.filter fun c : Fin (hSizes t (.inr x)) ↦
    (kVal t) ^ ((t - A.card) * t) < (m c + 1) ^ (t + 1)
  change bad.card ≤ _
  by_cases hbad_empty : bad = ∅
  · simp [hbad_empty]
  have hbad_ne : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
  have ht1 : 1 ≤ t := by omega
  have hM_ge : (kVal t) ^ t ≤ M ^ (t + 1) := kVal_pow_le_two_pow_exp ht1
  by_cases hqt : A.card = t
  · have hA_ne : A ≠ ∅ := by
      intro hemp
      rw [hemp, Finset.card_empty] at hqt
      omega
    have hbad_ge1 : ∀ c ∈ bad, 1 ≤ m c := by
      intro c hc
      have hlt := (Finset.mem_filter.mp hc).2
      rw [hqt, Nat.sub_self, zero_mul, pow_zero] at hlt
      by_contra h0
      have hm0 : m c = 0 := by omega
      rw [hm0, zero_add, one_pow] at hlt
      omega
    have hsum1 : bad.card ≤ ∑ c ∈ bad, m c := by
      calc
        bad.card = ∑ _c ∈ bad, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ bad, m c := Finset.sum_le_sum hbad_ge1
    have hsum2 : ∑ c ∈ bad, m c ≤ (t + 1) * T.card :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ bad)).trans
        (sum_card_inter_blockedCliques_le C x T)
    have hT_pow : (T.card + 1) ^ (t + 1) ≤ M ^ (t + 1) := by
      have hst := hA_star hA_ne
      have hexp : (t + 1 - A.card) * t = t := by rw [hqt]; simp
      rw [hexp] at hst
      exact hst.trans hM_ge
    have hT_le : T.card ≤ M := by
      have h1 : T.card + 1 ≤ M := nat_le_of_pow_le_left (Nat.succ_ne_zero t) hT_pow
      omega
    have hcard_le : bad.card ≤ (t + 1) * M := by
      calc
        bad.card ≤ (t + 1) * T.card := hsum1.trans hsum2
        _ ≤ (t + 1) * M := Nat.mul_le_mul_left _ hT_le
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA_ne h))]
    calc
      bad.card ≤ (t + 1) * M := hcard_le
      _ ≤ 2 * ((t + 1) * M) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * (t + 1) * M := by ring
  · have hq_lt : A.card < t := Nat.lt_of_le_of_ne hAq hqt
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := Finset.exists_min_image bad m hbad_ne
    have hmin_lt : (kVal t) ^ ((t - A.card) * t) < (m c₀ + 1) ^ (t + 1) :=
      (Finset.mem_filter.mp hc₀_mem).2
    have hpow_le_k : (kVal t) ^ t ≤ (kVal t) ^ ((t - A.card) * t) := by
      have h1 : 1 ≤ t - A.card := by omega
      have h2 : t ≤ (t - A.card) * t := Nat.le_mul_of_pos_left t h1
      exact Nat.pow_le_pow_right (kVal_pos t) h2
    have h2_lt : 2 ^ (t + 1) < (m c₀ + 1) ^ (t + 1) :=
      lt_of_le_of_lt (two_pow_add_one_le_kVal_pow ht1) (lt_of_le_of_lt hpow_le_k hmin_lt)
    have h2_lt_m : 2 < m c₀ + 1 := nat_lt_of_pow_lt_left h2_lt
    have hm_le_2m : m c₀ + 1 ≤ 2 * m c₀ := by omega
    have h2m_lt : (kVal t) ^ ((t - A.card) * t) < (2 * m c₀) ^ (t + 1) :=
      lt_of_lt_of_le hmin_lt (Nat.pow_le_pow_left hm_le_2m (t + 1))
    have hdouble : bad.card * m c₀ ≤ (t + 1) * T.card := by
      calc
        bad.card * m c₀ = ∑ _c ∈ bad, m c₀ := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ bad, m c := Finset.sum_le_sum fun c hc ↦ hc₀_min c hc
        _ ≤ ∑ c : Fin (hSizes t (.inr x)), m c :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ bad)
        _ ≤ (t + 1) * T.card := sum_card_inter_blockedCliques_le C x T
    have hmul2 : bad.card * (2 * m c₀) ≤ 2 * (t + 1) * T.card := by
      have : bad.card * (2 * m c₀) = 2 * (bad.card * m c₀) := by ring
      rw [this]
      calc
        2 * (bad.card * m c₀) ≤ 2 * ((t + 1) * T.card) := Nat.mul_le_mul_left 2 hdouble
        _ = 2 * (t + 1) * T.card := by ring
    have hpow_mul :
        bad.card ^ (t + 1) * (2 * m c₀) ^ (t + 1) ≤
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1) := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hmul2 (t + 1)
    have hb_pos : 0 < bad.card ^ (t + 1) := Nat.pow_pos hbad_ne.card_pos
    have hlt_pow :
        bad.card ^ (t + 1) * (kVal t) ^ ((t - A.card) * t) <
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h2m_lt hb_pos) hpow_mul
    by_cases hA_empty : A = ∅
    · subst hA_empty
      have hT_card : T.card = (t + 1) * (kVal t) ^ t := by
        dsimp only [T]
        rw [interBlocked_empty, Finset.card_univ, Fintype.card_fin]
      have hT_pow :
          T.card ^ (t + 1) ≤ (t + 1) ^ (t + 1) * M ^ (t + 1) * (kVal t) ^ (t * t) := by
        rw [hT_card, mul_pow]
        have hkt : ((kVal t) ^ t) ^ (t + 1) = (kVal t) ^ t * (kVal t) ^ (t * t) := by
          rw [← pow_mul, mul_add, mul_one, pow_add, mul_comm ((kVal t) ^ (t * t)) _]
        rw [hkt]
        calc
          (t + 1) ^ (t + 1) * ((kVal t) ^ t * (kVal t) ^ (t * t))
            = (t + 1) ^ (t + 1) * (kVal t) ^ t * (kVal t) ^ (t * t) := by ring
          _ ≤ (t + 1) ^ (t + 1) * M ^ (t + 1) * (kVal t) ^ (t * t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_ge)
      have hrhs :
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1) ≤
            (2 * (t + 1) ^ 2 * M) ^ (t + 1) * (kVal t) ^ (t * t) := by
        have hsq : ((t + 1) ^ 2) ^ (t + 1) = (t + 1) ^ (t + 1) * (t + 1) ^ (t + 1) := by
          rw [pow_two, mul_pow]
        calc
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1)
            ≤ (2 * (t + 1)) ^ (t + 1) *
                ((t + 1) ^ (t + 1) * M ^ (t + 1) * (kVal t) ^ (t * t)) :=
              Nat.mul_le_mul_left _ hT_pow
          _ = 2 ^ (t + 1) * ((t + 1) ^ (t + 1) * (t + 1) ^ (t + 1)) * M ^ (t + 1) *
                (kVal t) ^ (t * t) := by
              rw [mul_pow]; ring
          _ = (2 * (t + 1) ^ 2 * M) ^ (t + 1) * (kVal t) ^ (t * t) := by
              rw [mul_pow, mul_pow, hsq]
      have hlt_cancel :
          bad.card ^ (t + 1) * (kVal t) ^ (t * t) <
            (2 * (t + 1) ^ 2 * M) ^ (t + 1) * (kVal t) ^ (t * t) := by
        have hlt' := hlt_pow
        simp only [Finset.card_empty, Nat.sub_zero] at hlt'
        exact lt_of_lt_of_le hlt' hrhs
      have hlt_b_pow : bad.card ^ (t + 1) < (2 * (t + 1) ^ 2 * M) ^ (t + 1) :=
        Nat.lt_of_mul_lt_mul_right hlt_cancel
      have hlt_b : bad.card < 2 * (t + 1) ^ 2 * M :=
        nat_lt_of_pow_lt_left hlt_b_pow
      simp [hlt_b.le]
    · have hst := hA_star hA_empty
      have hT_pow_lt : T.card ^ (t + 1) < (kVal t) ^ ((t + 1 - A.card) * t) := by
        have h1 : T.card < T.card + 1 := Nat.lt_succ_self _
        exact lt_of_lt_of_le (Nat.pow_lt_pow_left h1 (Nat.succ_ne_zero t)) hst
      have hexp : (t + 1 - A.card) * t = (t - A.card) * t + t := by
        have hle_eq : t + 1 - A.card = t - A.card + 1 := by omega
        rw [hle_eq, add_mul, one_mul]
      have hT_pow_le :
          T.card ^ (t + 1) ≤ (kVal t) ^ ((t - A.card) * t) * M ^ (t + 1) := by
        have hT_pow_lt' :
            T.card ^ (t + 1) < (kVal t) ^ ((t - A.card) * t) * (kVal t) ^ t := by
          rw [← pow_add, ← hexp]
          exact hT_pow_lt
        exact (Nat.le_of_lt hT_pow_lt').trans (Nat.mul_le_mul_left _ hM_ge)
      have hrhs :
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1) ≤
            (2 * (t + 1) * M) ^ (t + 1) * (kVal t) ^ ((t - A.card) * t) := by
        calc
          (2 * (t + 1)) ^ (t + 1) * T.card ^ (t + 1)
            ≤ (2 * (t + 1)) ^ (t + 1) * ((kVal t) ^ ((t - A.card) * t) * M ^ (t + 1)) :=
              Nat.mul_le_mul_left _ hT_pow_le
          _ = 2 ^ (t + 1) * (t + 1) ^ (t + 1) * M ^ (t + 1) *
                (kVal t) ^ ((t - A.card) * t) := by
              rw [mul_pow]; ring
          _ = (2 * (t + 1) * M) ^ (t + 1) * (kVal t) ^ ((t - A.card) * t) := by
              rw [mul_pow, mul_pow]
      have hlt_b_pow : bad.card ^ (t + 1) < (2 * (t + 1) * M) ^ (t + 1) :=
        Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt_pow hrhs)
      have hlt_b : bad.card < 2 * (t + 1) * M :=
        nat_lt_of_pow_lt_left hlt_b_pow
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA_empty h))]
      exact hlt_b.le

private lemma exists_good_color_step {t : ℕ} (ht : 1 ≤ t)
    (C : (hGraph t).DPCover (hSizes t)) (Y : Finset (GadgetX t))
    (x : GadgetX t) (hxY : x ∉ Y)
    (colX : ∀ y : GadgetX t, Fin (hSizes t (.inr y)))
    (hY : ∀ A ⊆ Y, 1 ≤ A.card → A.card ≤ t + 1 →
      ((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t)) :
    ∃ c : Fin (hSizes t (.inr x)), ∀ A ⊆ Y, A.card ≤ t →
      ((blockedCliques C x c ∩ interBlocked C colX A).card + 1) ^ (t + 1) ≤
        (kVal t) ^ ((t - A.card) * t) := by
  classical
  let subSets : Finset (Finset (GadgetX t)) := Y.powerset.filter (fun A ↦ A.card ≤ t)
  let badColors : Finset (GadgetX t) → Finset (Fin (hSizes t (.inr x))) := fun A ↦
    Finset.univ.filter fun c ↦
      (kVal t) ^ ((t - A.card) * t) <
        ((blockedCliques C x c ∩ interBlocked C colX A).card + 1) ^ (t + 1)
  let allBad : Finset (Fin (hSizes t (.inr x))) := subSets.biUnion badColors
  have hEmpty_mem : (∅ : Finset (GadgetX t)) ∈ subSets :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset Y, Nat.zero_le t⟩
  have hY_sub : Y ⊆ Finset.univ.erase x := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hxY (h ▸ hy), Finset.mem_univ y⟩
  have hY_card : Y.card ≤ t * (t + 1) - 1 := by
    have hcard_univ : (Finset.univ : Finset (GadgetX t)).card = (t + 1) * t := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcard_erase : (Finset.univ.erase x : Finset (GadgetX t)).card = t * (t + 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), hcard_univ, mul_comm]
    exact (Finset.card_le_card hY_sub).trans_eq hcard_erase
  have hall_le : allBad.card < kVal t - t + 1 := by
    have hsplit :
        allBad.card ≤ (badColors ∅).card + ∑ A ∈ subSets.erase ∅, (badColors A).card := by
      calc
        allBad.card ≤ ∑ A ∈ subSets, (badColors A).card := Finset.card_biUnion_le
        _ = (badColors ∅).card + ∑ A ∈ subSets.erase ∅, (badColors A).card :=
          (Finset.add_sum_erase subSets (fun A ↦ (badColors A).card) hEmpty_mem).symm
    have hsub_erase : (subSets.erase ∅).card ≤ 2 ^ Y.card - 1 := by
      have hsub1 : subSets.erase ∅ ⊆ Y.powerset.erase ∅ := by
        intro A hA
        rw [Finset.mem_erase] at hA ⊢
        exact ⟨hA.1, (Finset.mem_filter.mp hA.2).1⟩
      calc
        (subSets.erase ∅).card ≤ (Y.powerset.erase ∅).card := Finset.card_le_card hsub1
        _ = Y.powerset.card - 1 := Finset.card_erase_of_mem (Finset.empty_mem_powerset Y)
        _ = 2 ^ Y.card - 1 := by rw [Finset.card_powerset]
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have h0 : (badColors ∅).card ≤ 64 := by
        have h := card_badColors_empty_t_one C x
        refine le_trans (Finset.card_le_card fun c hc ↦ ?_) h
        have hlt := (Finset.mem_filter.mp hc).2
        simp only [Finset.card_empty, Nat.sub_zero, one_mul, interBlocked_empty,
          Finset.inter_univ] at hlt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
        calc
          (kVal 1) ^ 1 < ((blockedCliques C x c).card + 1) ^ 2 := hlt
          _ = (blockedCliques C x c).card ^ 2 + 2 * (blockedCliques C x c).card + 1 := by ring
      have hY1 : Y.card ≤ 1 := by simpa using hY_card
      have herase1 : (subSets.erase ∅).card ≤ 1 := by
        calc
          (subSets.erase ∅).card ≤ 2 ^ Y.card - 1 := hsub_erase
          _ ≤ 2 ^ 1 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hY1) 1
          _ = 1 := rfl
      have hA1 : ∀ A ∈ subSets.erase ∅, (badColors A).card ≤ 30 := by
        intro A hA
        have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
        have hmem := Finset.mem_filter.mp (Finset.mem_erase.mp hA).2
        have hAY : A ⊆ Y := Finset.mem_powerset.mp hmem.1
        have hA_card1 : A.card = 1 := by
          have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
          omega
        have hT_le : (interBlocked C colX A).card ≤ 15 := by
          have hst := hY A hAY (by omega) (by omega)
          have hk : (kVal 1) ^ ((1 + 1 - A.card) * 1) = 256 := by
            rw [hA_card1, kVal_def]; decide
          have hst' : ((interBlocked C colX A).card + 1) ^ 2 ≤ 256 := hst.trans_eq hk
          by_contra hnot
          have h16 : 16 ^ 2 < ((interBlocked C colX A).card + 1) ^ 2 :=
            Nat.pow_lt_pow_left (by omega) (by decide)
          omega
        have hsum_A : (badColors A).card ≤
            ∑ c ∈ badColors A, (blockedCliques C x c ∩ interBlocked C colX A).card := by
          calc
            (badColors A).card = ∑ _c ∈ badColors A, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ c ∈ badColors A, (blockedCliques C x c ∩ interBlocked C colX A).card := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              have hlt := (Finset.mem_filter.mp hc).2
              rw [hA_card1, Nat.sub_self, zero_mul, pow_zero] at hlt
              by_contra h0
              have hm0 : (blockedCliques C x c ∩ interBlocked C colX A).card = 0 := by omega
              rw [hm0] at hlt
              omega
        have hdouble := sum_card_inter_blockedCliques_le C x (interBlocked C colX A)
        calc
          (badColors A).card ≤
              ∑ c : Fin (hSizes 1 (.inr x)),
                (blockedCliques C x c ∩ interBlocked C colX A).card :=
            hsum_A.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          _ ≤ (1 + 1) * (interBlocked C colX A).card := hdouble
          _ ≤ 2 * 15 := by omega
      have hsum_er : ∑ A ∈ subSets.erase ∅, (badColors A).card ≤ (subSets.erase ∅).card * 30 :=
        (Finset.sum_le_card_nsmul _ _ 30 hA1).trans_eq (smul_eq_mul _ _)
      have hk1 : kVal 1 - 1 + 1 = 256 := by rw [kVal_def]; decide
      omega
    · set M := 2 ^ (8 * t ^ 3 - 8 * t ^ 2 + 8 * t - 4)
      have h0 : (badColors ∅).card ≤ 2 * (t + 1) ^ 2 * M := by
        have h := card_badColors_ge_two t ht2 C x colX ∅ (Nat.zero_le t)
          (fun hne ↦ False.elim (hne rfl))
        simpa [badColors] using h
      have hA_ne : ∀ A ∈ subSets.erase ∅, (badColors A).card ≤ 2 * (t + 1) * M := by
        intro A hA
        have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
        have hmem := Finset.mem_filter.mp (Finset.mem_erase.mp hA).2
        have hAY : A ⊆ Y := Finset.mem_powerset.mp hmem.1
        have hAq : A.card ≤ t := hmem.2
        have h := card_badColors_ge_two t ht2 C x colX A hAq fun _ ↦
          hY A hAY (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)) (by omega)
        simpa [badColors, hne] using h
      have hsum_er :
          ∑ A ∈ subSets.erase ∅, (badColors A).card ≤
            (subSets.erase ∅).card * (2 * (t + 1) * M) :=
        (Finset.sum_le_card_nsmul _ _ _ hA_ne).trans_eq (smul_eq_mul _ _)
      have her_le : (subSets.erase ∅).card ≤ 2 ^ (t * (t + 1) - 1) - 1 :=
        hsub_erase.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hY_card) 1)
      have h1pow : 1 ≤ 2 ^ (t * (t + 1) - 1) := Nat.one_le_two_pow
      have halg :
          2 * (t + 1) ^ 2 * M + (2 ^ (t * (t + 1) - 1) - 1) * (2 * (t + 1) * M) =
            2 * (t + 1) * M * (2 ^ (t * (t + 1) - 1) + t) := by
        calc
          2 * (t + 1) ^ 2 * M + (2 ^ (t * (t + 1) - 1) - 1) * (2 * (t + 1) * M)
            = 2 * (t + 1) * M * ((t + 1) + (2 ^ (t * (t + 1) - 1) - 1)) := by ring
          _ = 2 * (t + 1) * M * (2 ^ (t * (t + 1) - 1) + t) := by
              congr 1
              omega
      calc
        allBad.card ≤ (badColors ∅).card + ∑ A ∈ subSets.erase ∅, (badColors A).card := hsplit
        _ ≤ 2 * (t + 1) ^ 2 * M + (2 ^ (t * (t + 1) - 1) - 1) * (2 * (t + 1) * M) :=
          Nat.add_le_add h0 (hsum_er.trans (Nat.mul_le_mul_right _ her_le))
        _ = 2 * (t + 1) * M * (2 ^ (t * (t + 1) - 1) + t) := halg
        _ < kVal t - t + 1 := greedy_final_bound_ge_two ht2
  have hcard_eq : (Finset.univ : Finset (Fin (hSizes t (.inr x)))).card = kVal t - t + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hSizes_inr]
  have hcard_lt : allBad.card < (Finset.univ : Finset (Fin (hSizes t (.inr x)))).card :=
    lt_of_lt_of_eq hall_le hcard_eq.symm
  have hne : (Finset.univ \ allBad : Finset (Fin (hSizes t (.inr x)))).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  have hc_not : c ∉ allBad := (Finset.mem_sdiff.mp hc).2
  refine ⟨c, fun A hAY hAq ↦ ?_⟩
  have hA_mem : A ∈ subSets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAY, hAq⟩
  have hc_notA : c ∉ badColors A := fun hbad ↦ hc_not (Finset.mem_biUnion.mpr ⟨A, hA_mem, hbad⟩)
  have hnot_lt : ¬ (kVal t) ^ ((t - A.card) * t) <
      ((blockedCliques C x c ∩ interBlocked C colX A).card + 1) ^ (t + 1) := by
    intro hlt
    exact hc_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hlt⟩)
  exact Nat.le_of_not_lt hnot_lt

private lemma exists_star_coloring_X {t : ℕ} (ht : 1 ≤ t)
    (C : (hGraph t).DPCover (hSizes t)) :
    ∃ colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x)),
      ∀ A : Finset (GadgetX t), 1 ≤ A.card → A.card ≤ t + 1 →
        ((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t) := by
  classical
  have hstep : ∀ Y : Finset (GadgetX t),
      ∃ colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x)),
        ∀ A ⊆ Y, 1 ≤ A.card → A.card ≤ t + 1 →
          ((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t) := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      refine ⟨fun x ↦ ⟨0, by rw [hSizes_inr]; exact kVal_sub_add_one_pos t⟩,
        fun A hA hpos _ ↦ ?_⟩
      rw [Finset.subset_empty.mp hA, Finset.card_empty] at hpos
      omega
    | @insert x Y hxY ih =>
      obtain ⟨colX, hY⟩ := ih
      obtain ⟨c, hc⟩ := exists_good_color_step ht C Y x hxY colX hY
      let colX' : ∀ y : GadgetX t, Fin (hSizes t (.inr y)) := Function.update colX x c
      refine ⟨colX', fun B hB hB1 hB2 ↦ ?_⟩
      by_cases hxB : x ∈ B
      · let A := B.erase x
        have hxA : x ∉ A := Finset.notMem_erase x B
        have hAY : A ⊆ Y := by
          intro y hy
          have hmem := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (hB hmem.2)).resolve_left hmem.1
        have hB_eq : insert x A = B := Finset.insert_erase hxB
        have hB_card : B.card = A.card + 1 := by
          rw [← hB_eq, Finset.card_insert_of_notMem hxA]
        have hAq : A.card ≤ t := by omega
        have hcol_A : interBlocked C colX' A = interBlocked C colX A := by
          refine interBlocked_congr C fun y hy ↦ ?_
          have hne : y ≠ x := fun heq ↦ hxA (heq ▸ hy)
          exact Function.update_of_ne hne c colX
        have hinter :
            interBlocked C colX' B = blockedCliques C x c ∩ interBlocked C colX A := by
          rw [← hB_eq, interBlocked_insert, hcol_A]
          dsimp only [colX']
          rw [Function.update_self]
        rw [hinter, hB_card]
        have hsub : t + 1 - (A.card + 1) = t - A.card := by omega
        rw [hsub]
        exact hc A hAY hAq
      · have hBY : B ⊆ Y := fun y hy ↦
          (Finset.mem_insert.mp (hB hy)).resolve_left (fun heq ↦ hxB (heq ▸ hy))
        have hcol_B : interBlocked C colX' B = interBlocked C colX B := by
          refine interBlocked_congr C fun y hy ↦ ?_
          have hne : y ≠ x := fun heq ↦ hxB (heq ▸ hy)
          exact Function.update_of_ne hne c colX
        rw [hcol_B]
        exact hY B hBY hB1 hB2
  obtain ⟨colX, hcolX⟩ := hstep Finset.univ
  exact ⟨colX, fun A h1 h2 ↦ hcolX A (Finset.subset_univ A) h1 h2⟩

end GreedyX

/-! ### 3. Clique Completion and DP-$h$-Colorability of $H_t$ -/

section CliqueCompletion

private lemma exists_transversal_of_clique_le_avail {V : Type*}
    {f : V → ℕ} (hf : ∀ v : V, 0 < f v) {K : SimpleGraph V} (C : K.DPCover f) :
    ∀ (n : ℕ) (S : Finset V) (b : V → ℕ) (avail : ∀ v : V, Finset (Fin (f v))),
      S.card = n + 1 →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → K.Adj u v) →
      ∑ v ∈ S, b v ≤ n →
      (∀ v ∈ S, n + 1 - b v ≤ (avail v).card) →
      ∃ col : ∀ v : V, Fin (f v),
        (∀ v ∈ S, col v ∈ avail v) ∧
          ∀ u ∈ S, ∀ v ∈ S, K.Adj u v → ¬ C.graph.Adj ⟨u, col u⟩ ⟨v, col v⟩ := by
  classical
  intro n
  induction n with
  | zero =>
    intro S b avail hScard _ hsum havail
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hScard
    have hb0 : b v₀ = 0 := by simpa using hsum
    have hpos : 0 < (avail v₀).card := by
      have h1 := havail v₀ (Finset.mem_singleton_self v₀)
      rw [hb0] at h1
      omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos
    let col : ∀ v : V, Fin (f v) := Function.update (fun v ↦ ⟨0, hf v⟩) v₀ c₀
    refine ⟨col, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_singleton.mp hv with rfl
      simpa [col] using hc₀
    · intro u hu v hv hadj
      rcases Finset.mem_singleton.mp hu with rfl
      rcases Finset.mem_singleton.mp hv with rfl
      exact False.elim (K.loopless.irrefl _ hadj)
  | @succ n' ih =>
    intro S b avail hScard hclique hsum havail
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image S b hS_ne
    have hb_le_sum : b v₀ ≤ ∑ v ∈ S, b v :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv₀_mem
    have hpos_v₀ : 0 < (avail v₀).card := by
      have h1 := havail v₀ hv₀_mem
      omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos_v₀
    let S' := S.erase v₀
    let avail' : ∀ v : V, Finset (Fin (f v)) := fun v ↦
      (avail v).filter fun c ↦ ¬ C.graph.Adj ⟨v₀, c₀⟩ ⟨v, c⟩
    have hS'_card : S'.card = n' + 1 := by
      rw [Finset.card_erase_of_mem hv₀_mem, hScard]
      rfl
    have hS'_clique : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → K.Adj u v :=
      fun u hu v hv ↦ hclique u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    have hS'_sum : ∑ v ∈ S', b v ≤ n' := by
      have hsplit : b v₀ + ∑ v ∈ S', b v = ∑ v ∈ S, b v := Finset.add_sum_erase S b hv₀_mem
      by_cases hb0 : b v₀ = 0
      · have hzero : ∀ v ∈ S', b v = 0 := by
          intro v hv
          have hvS := Finset.mem_of_mem_erase hv
          have hle := hv₀_max v hvS
          omega
        rw [Finset.sum_eq_zero hzero]
        exact Nat.zero_le n'
      · omega
    have hS'_avail : ∀ v ∈ S', n' + 1 - b v ≤ (avail' v).card := by
      intro v hv
      have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv
      have hadj : K.Adj v₀ v := hclique v₀ hv₀_mem v hvS hv_ne.symm
      let bad : Finset (Fin (f v)) :=
        (avail v).filter fun c ↦ C.graph.Adj ⟨v₀, c₀⟩ ⟨v, c⟩
      have hbad_le : bad.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ ?_
        have h₁ := (Finset.mem_filter.mp hc₁).2
        have h₂ := (Finset.mem_filter.mp hc₂).2
        exact C.adj_unique_right hadj c₀ c₁ c₂ h₁ h₂
      have hsum_filt : (avail' v).card + bad.card = (avail v).card := by
        dsimp only [avail', bad]
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (s := avail v) _
      have hbig := havail v hvS
      omega
    obtain ⟨col', hcol'_avail, hcol'_adj⟩ :=
      ih S' b avail' hS'_card hS'_clique hS'_sum hS'_avail
    let col : ∀ v : V, Fin (f v) := Function.update col' v₀ c₀
    refine ⟨col, ?_, ?_⟩
    · intro v hv
      by_cases hv0 : v = v₀
      · subst hv0
        simpa [col] using hc₀
      · have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hv0, hv⟩
        have hmem := Finset.mem_filter.mp (hcol'_avail v hvS')
        simpa [col, hv0] using hmem.1
    · intro u hu v hv hadj
      by_cases hu0 : u = v₀
      · subst hu0
        by_cases hv0 : v = u
        · subst hv0
          exact False.elim (K.loopless.irrefl _ hadj)
        · have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hv0, hv⟩
          have hmem := (Finset.mem_filter.mp (hcol'_avail v hvS')).2
          dsimp only [col]
          rw [Function.update_self, Function.update_of_ne hv0]
          exact hmem
      · by_cases hv0 : v = v₀
        · subst hv0
          have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu0, hu⟩
          have hmem := (Finset.mem_filter.mp (hcol'_avail u huS')).2
          intro hedge
          dsimp only [col] at hedge
          rw [Function.update_self, Function.update_of_ne hu0] at hedge
          exact hmem hedge.symm
        · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨hu0, hu⟩
          have hvS' : v ∈ S' := Finset.mem_erase.mpr ⟨hv0, hv⟩
          dsimp only [col]
          rw [Function.update_of_ne hu0, Function.update_of_ne hv0]
          exact hcol'_adj u huS' v hvS' hadj

private lemma exists_clique_coloring {t : ℕ} (ht : 1 ≤ t)
    (C : (hGraph t).DPCover (hSizes t))
    (colX : ∀ x : GadgetX t, Fin (hSizes t (.inr x)))
    (hstar : ∀ A : Finset (GadgetX t), 1 ≤ A.card → A.card ≤ t + 1 →
      ((interBlocked C colX A).card + 1) ^ (t + 1) ≤ (kVal t) ^ ((t + 1 - A.card) * t))
    (ℓ : GadgetCliqueIdx t (kVal t)) :
    ∃ colU : ∀ j : Fin (t + 1), Fin (hSizes t (.inl (ℓ, j))),
      (∀ (j : Fin (t + 1)) (i : Fin t),
        ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), colU j⟩) ∧
      (∀ j₁ j₂ : Fin (t + 1), j₁ ≠ j₂ →
        ¬ C.graph.Adj ⟨.inl (ℓ, j₁), colU j₁⟩ ⟨.inl (ℓ, j₂), colU j₂⟩) := by
  classical
  let blockedX : Finset (GadgetX t) :=
    Finset.univ.filter fun x : GadgetX t ↦ ℓ ∈ blockedCliques C x (colX x)
  have hblocked_le : blockedX.card ≤ t := by
    by_contra hnot
    have hge : t + 1 ≤ blockedX.card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
    have hℓ_mem : ℓ ∈ interBlocked C colX A := by
      rw [mem_interBlocked_iff]
      intro y hy
      exact (Finset.mem_filter.mp (hAsub hy)).2
    have hpos : 1 ≤ (interBlocked C colX A).card :=
      Finset.card_pos.mpr ⟨ℓ, hℓ_mem⟩
    have hst := hstar A (by omega) hAcard.le
    rw [hAcard, Nat.sub_self, zero_mul, pow_zero] at hst
    have h2 : 2 ^ (t + 1) ≤ ((interBlocked C colX A).card + 1) ^ (t + 1) :=
      Nat.pow_le_pow_left (by omega) (t + 1)
    have hgt : 1 < 2 ^ (t + 1) := by
      have := Nat.one_lt_pow (Nat.succ_ne_zero t) (by decide : 1 < 2)
      exact this
    omega
  let b : Fin (t + 1) → ℕ := fun j ↦
    (Finset.univ.filter fun i : Fin t ↦ ℓ ∈ blockedCliques C (j, i) (colX (j, i))).card
  have hsum_b : ∑ j : Fin (t + 1), b j ≤ t := by
    have hcard_eq : blockedX.card = ∑ j : Fin (t + 1), b j := by
      dsimp only [b, blockedX]
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
    exact hcard_eq ▸ hblocked_le
  let avail : ∀ j : Fin (t + 1), Finset (Fin (hSizes t (.inl (ℓ, j)))) := fun j ↦
    Finset.univ.filter fun d ↦
      ∀ i : Fin t, ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), d⟩
  have havail : ∀ j : Fin (t + 1), t + 1 - b j ≤ (avail j).card := by
    intro j
    let bad : Finset (Fin (hSizes t (.inl (ℓ, j)))) :=
      Finset.univ.filter fun d ↦
        ∃ i : Fin t, C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), d⟩
    let blockedI : Finset (Fin t) :=
      Finset.univ.filter fun i : Fin t ↦ ℓ ∈ blockedCliques C (j, i) (colX (j, i))
    have hex : ∀ d ∈ bad,
        ∃ i : Fin t, C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), d⟩ :=
      fun d hd ↦ (Finset.mem_filter.mp hd).2
    let f : Fin (hSizes t (.inl (ℓ, j))) → Fin t := fun d ↦
      if hd : d ∈ bad then (hex d hd).choose else ⟨0, ht⟩
    have hfeq : ∀ (d : Fin (hSizes t (.inl (ℓ, j)))) (hd : d ∈ bad),
        (hex d hd).choose = f d := by
      intro d hd
      dsimp only [f]
      split_ifs
      rfl
    have hf_spec : ∀ (d : Fin (hSizes t (.inl (ℓ, j)))) (hd : d ∈ bad),
        C.graph.Adj ⟨.inr (j, f d), colX (j, f d)⟩ ⟨.inl (ℓ, j), d⟩ := by
      intro d hd
      have h := (hex d hd).choose_spec
      rwa [hfeq d hd] at h
    have hf_mem : ∀ d ∈ bad, f d ∈ blockedI := by
      intro d hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_blockedCliques_iff.mpr ?_⟩
      exact ⟨d, hf_spec d hd⟩
    have hf_inj : Set.InjOn f bad := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h₁ : C.graph.Adj ⟨.inr (j, f d₁), colX (j, f d₁)⟩ ⟨.inl (ℓ, j), d₁⟩ := hf_spec d₁ hd₁
      have h₂ : C.graph.Adj ⟨.inr (j, f d₁), colX (j, f d₁)⟩ ⟨.inl (ℓ, j), d₂⟩ :=
        heq ▸ hf_spec d₂ hd₂
      have hadj : (hGraph t).Adj (.inr (j, f d₁)) (.inl (ℓ, j)) :=
        (gadgetGraph_adj_inr_inl t (kVal t) (j, f d₁) (ℓ, j)).mpr rfl
      exact C.adj_unique_right hadj (colX (j, f d₁)) d₁ d₂ h₁ h₂
    have hbad_le : bad.card ≤ b j :=
      Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hsum_card : (avail j).card + bad.card = t + 1 := by
      have hfilt := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun d : Fin (hSizes t (.inl (ℓ, j))) ↦
          ∀ i : Fin t, ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), d⟩)
      have hnot : (Finset.univ.filter fun d : Fin (hSizes t (.inl (ℓ, j))) ↦
          ¬ ∀ i : Fin t, ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), d⟩) = bad := by
        ext d
        simp [bad]
      rw [hnot] at hfilt
      have htot : (avail j).card + bad.card =
          (Finset.univ : Finset (Fin (hSizes t (.inl (ℓ, j))))).card := hfilt
      simpa [Finset.card_univ, Fintype.card_fin, hSizes_inl] using htot
    omega
  let G_ℓ : SimpleGraph (Σ j : Fin (t + 1), Fin (hSizes t (.inl (ℓ, j)))) :=
    C.graph.comap fun p ↦ ⟨.inl (ℓ, p.1), p.2⟩
  let C_ℓ : (⊤ : SimpleGraph (Fin (t + 1))).DPCover (fun j ↦ hSizes t (.inl (ℓ, j))) :=
    { graph := G_ℓ
      not_adj_same_fiber := fun j d₁ d₂ h ↦ C.not_adj_same_fiber (.inl (ℓ, j)) d₁ d₂ h
      not_adj_of_not_adj := by
        intro j₁ j₂ d₁ d₂ hnot h
        have heq : j₁ = j₂ := by
          by_contra hne
          exact hnot hne
        subst heq
        exact C.not_adj_same_fiber (.inl (ℓ, j₁)) d₁ d₂ h
      adj_unique_right := by
        intro j₁ j₂ hj d₁ d₂ d₂' h₁ h₂
        have hadj : (hGraph t).Adj (.inl (ℓ, j₁)) (.inl (ℓ, j₂)) :=
          (gadgetGraph_adj_inl_inl t (kVal t) (ℓ, j₁) (ℓ, j₂)).mpr ⟨rfl, hj⟩
        exact C.adj_unique_right hadj d₁ d₂ d₂' h₁ h₂ }
  have hf_pos : ∀ j : Fin (t + 1), 0 < hSizes t (.inl (ℓ, j)) := by
    intro j
    rw [hSizes_inl]
    exact Nat.succ_pos t
  have hS_card : (Finset.univ : Finset (Fin (t + 1))).card = t + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨colU, hcolU_avail, hcolU_adj⟩ :=
    exists_transversal_of_clique_le_avail hf_pos C_ℓ t Finset.univ b avail hS_card
      (fun u _ v _ huv ↦ huv) hsum_b (fun j _ ↦ havail j)
  refine ⟨colU, ?_, ?_⟩
  · intro j i
    exact (Finset.mem_filter.mp (hcolU_avail j (Finset.mem_univ j))).2 i
  · intro j₁ j₂ hne
    exact hcolU_adj j₁ (Finset.mem_univ j₁) j₂ (Finset.mem_univ j₂) hne

/-- For `1 ≤ t`, the gadget graph `hGraph t` is `hSizes t`-DP-colorable. -/
theorem isDPColorable_hGraph {t : ℕ} (ht : 1 ≤ t) : (hGraph t).IsDPColorable (hSizes t) := by
  intro C
  obtain ⟨colX, hstar⟩ := exists_star_coloring_X ht C
  have hcliques : ∀ ℓ : GadgetCliqueIdx t (kVal t),
      ∃ colU : ∀ j : Fin (t + 1), Fin (hSizes t (.inl (ℓ, j))),
        (∀ (j : Fin (t + 1)) (i : Fin t),
          ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), colU j⟩) ∧
        (∀ j₁ j₂ : Fin (t + 1), j₁ ≠ j₂ →
          ¬ C.graph.Adj ⟨.inl (ℓ, j₁), colU j₁⟩ ⟨.inl (ℓ, j₂), colU j₂⟩) :=
    fun ℓ ↦ exists_clique_coloring ht C colX hstar ℓ
  let colU : ∀ (ℓ : GadgetCliqueIdx t (kVal t)) (j : Fin (t + 1)),
      Fin (hSizes t (.inl (ℓ, j))) := fun ℓ j ↦ (hcliques ℓ).choose j
  have hcolU_X : ∀ (ℓ : GadgetCliqueIdx t (kVal t)) (j : Fin (t + 1)) (i : Fin t),
      ¬ C.graph.Adj ⟨.inr (j, i), colX (j, i)⟩ ⟨.inl (ℓ, j), colU ℓ j⟩ :=
    fun ℓ ↦ (hcliques ℓ).choose_spec.1
  have hcolU_U : ∀ (ℓ : GadgetCliqueIdx t (kVal t)) (j₁ j₂ : Fin (t + 1)), j₁ ≠ j₂ →
      ¬ C.graph.Adj ⟨.inl (ℓ, j₁), colU ℓ j₁⟩ ⟨.inl (ℓ, j₂), colU ℓ j₂⟩ :=
    fun ℓ ↦ (hcliques ℓ).choose_spec.2
  let col : ∀ v : GadgetVertex t (kVal t), Fin (hSizes t v)
    | .inl (ℓ, j) => colU ℓ j
    | .inr x => colX x
  refine ⟨col, ?_⟩
  rintro (⟨ℓ₁, j₁⟩ | x₁) (⟨ℓ₂, j₂⟩ | x₂) hadj
  · rw [gadgetGraph_adj_inl_inl] at hadj
    rcases hadj with ⟨rfl, hne⟩
    exact hcolU_U ℓ₁ j₁ j₂ hne
  · rw [gadgetGraph_adj_inl_inr] at hadj
    change ¬ C.graph.Adj ⟨.inl (ℓ₁, j₁), colU ℓ₁ j₁⟩ ⟨.inr x₂, colX x₂⟩
    have hx : x₂ = (j₁, x₂.2) := Prod.ext hadj.symm rfl
    rw [hx]
    intro hedge
    exact hcolU_X ℓ₁ j₁ x₂.2 hedge.symm
  · rw [gadgetGraph_adj_inr_inl] at hadj
    change ¬ C.graph.Adj ⟨.inr x₁, colX x₁⟩ ⟨.inl (ℓ₂, j₂), colU ℓ₂ j₂⟩
    have hx : x₁ = (j₂, x₁.2) := Prod.ext hadj rfl
    rw [hx]
    exact hcolU_X ℓ₂ j₂ x₁.2
  · rw [gadgetGraph_adj_inr_inr] at hadj
    exact hadj.elim

end CliqueCompletion

/-! ### 4. Offline DP-Chromatic Upper Bound for $G_t$ -/

section MainGraphUpperBound

/-- For `1 ≤ t`, the main graph `mainGraph t` is `(fun _ ↦ kVal t - t + 1)`-DP-colorable. -/
theorem isDPColorable_mainGraph {t : ℕ} (ht : 1 ≤ t) :
    (mainGraph t).IsDPColorable (fun _ ↦ kVal t - t + 1) := by
  classical
  intro C
  let c₀ : Fin (kVal t - t + 1) := ⟨0, kVal_sub_add_one_pos t⟩
  let avail : CopyTuple t → GadgetVertex t (kVal t) → Finset (Fin (kVal t - t + 1)) :=
    fun τ v ↦ Finset.univ.filter fun c ↦
      ∀ y : Fin (kVal t - 2 * t), ¬ C.graph.Adj ⟨.inr y, c₀⟩ ⟨.inl (τ, v), c⟩
  have havail_card : ∀ τ v, hSizes t v ≤ (avail τ v).card := by
    intro τ v
    rcases v with u | x
    · let blocked : Finset (Fin (kVal t - t + 1)) :=
        Finset.univ.filter fun c ↦
          ∃ y : Fin (kVal t - 2 * t), C.graph.Adj ⟨.inr y, c₀⟩ ⟨.inl (τ, .inl u), c⟩
      have hex : ∀ c ∈ blocked,
          ∃ y : Fin (kVal t - 2 * t), C.graph.Adj ⟨.inr y, c₀⟩ ⟨.inl (τ, .inl u), c⟩ :=
        fun c hc ↦ (Finset.mem_filter.mp hc).2
      let f : Fin (kVal t - t + 1) → Fin (kVal t - 2 * t) := fun c ↦
        if hc : c ∈ blocked then (hex c hc).choose else ⟨0, kVal_sub_two_mul_pos t⟩
      have hf_spec : ∀ (c : Fin (kVal t - t + 1)) (hc : c ∈ blocked),
          C.graph.Adj ⟨.inr (f c), c₀⟩ ⟨.inl (τ, .inl u), c⟩ := by
        intro c hc
        dsimp only [f]
        split_ifs
        exact (hex c hc).choose_spec
      have hf_inj : Set.InjOn f blocked := by
        intro c₁ hc₁ c₂ hc₂ heq
        have h₁ : C.graph.Adj ⟨.inr (f c₁), c₀⟩ ⟨.inl (τ, .inl u), c₁⟩ := hf_spec c₁ hc₁
        have h₂ : C.graph.Adj ⟨.inr (f c₁), c₀⟩ ⟨.inl (τ, .inl u), c₂⟩ := heq ▸ hf_spec c₂ hc₂
        have hadj : (mainGraph t).Adj (.inr (f c₁)) (.inl (τ, .inl u)) :=
          (mainGraph_adj_inr_inl_inl t (f c₁) τ u).mpr trivial
        exact C.adj_unique_right hadj c₀ c₁ c₂ h₁ h₂
      have hblocked_le : blocked.card ≤ kVal t - 2 * t := by
        have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hf_inj
        simpa [Finset.card_univ, Fintype.card_fin] using hle
      have hsum : (avail τ (.inl u)).card + blocked.card = kVal t - t + 1 := by
        have hfilt := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun c : Fin (kVal t - t + 1) ↦
            ∀ y : Fin (kVal t - 2 * t), ¬ C.graph.Adj ⟨.inr y, c₀⟩ ⟨.inl (τ, .inl u), c⟩)
        have hnot : (Finset.univ.filter fun c : Fin (kVal t - t + 1) ↦
            ¬ ∀ y : Fin (kVal t - 2 * t),
              ¬ C.graph.Adj ⟨.inr y, c₀⟩ ⟨.inl (τ, .inl u), c⟩) = blocked := by
          ext c
          simp [blocked]
        rw [hnot] at hfilt
        have htot : (avail τ (.inl u)).card + blocked.card =
            (Finset.univ : Finset (Fin (kVal t - t + 1))).card := hfilt
        simpa [Finset.card_univ, Fintype.card_fin] using htot
      have hsub := kVal_sub_add_one_sub_eq t
      rw [hSizes_inl]
      omega
    · have huniv : avail τ (.inr x) = Finset.univ := by
        ext c
        simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro y
        refine C.not_adj_of_not_adj c₀ c ?_
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fin, hSizes_inr]
  have hemb_exists : ∀ (τ : CopyTuple t) (v : GadgetVertex t (kVal t)),
      ∃ emb : Fin (hSizes t v) ↪ Fin (kVal t - t + 1), ∀ a, emb a ∈ avail τ v := by
    intro τ v
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (havail_card τ v)
    have hcard_eq : Fintype.card (Fin (hSizes t v)) = Fintype.card S := by
      simp [Fintype.card_coe, hScard]
    let eS : Fin (hSizes t v) ≃ S := Fintype.equivOfCardEq hcard_eq
    refine ⟨eS.toEmbedding.trans (Function.Embedding.subtype _), fun a ↦ hSsub (eS a).2⟩
  let emb : ∀ (τ : CopyTuple t) (v : GadgetVertex t (kVal t)),
      Fin (hSizes t v) ↪ Fin (kVal t - t + 1) := fun τ v ↦ (hemb_exists τ v).choose
  have hemb_mem : ∀ (τ : CopyTuple t) (v : GadgetVertex t (kVal t)) (a : Fin (hSizes t v)),
      emb τ v a ∈ avail τ v := fun τ v a ↦ (hemb_exists τ v).choose_spec a
  let C_copy : CopyTuple t → (hGraph t).DPCover (hSizes t) := fun τ ↦
    { graph := C.graph.comap fun p : Σ v : GadgetVertex t (kVal t), Fin (hSizes t v) ↦
        ⟨.inl (τ, p.1), emb τ p.1 p.2⟩
      not_adj_same_fiber := fun v i j h ↦ by
        exact C.not_adj_same_fiber (.inl (τ, v)) (emb τ v i) (emb τ v j) h
      not_adj_of_not_adj := fun {u v} i j hnot h ↦ by
        have hnot' : ¬ (mainGraph t).Adj (.inl (τ, u)) (.inl (τ, v)) := by
          intro hadj
          apply hnot
          exact (copyEmbedding t τ).map_rel_iff.mp (by simpa [copyEmbedding_apply] using hadj)
        exact C.not_adj_of_not_adj (u := .inl (τ, u)) (v := .inl (τ, v))
          (emb τ u i) (emb τ v j) hnot' h
      adj_unique_right := fun {u v} huv i j₁ j₂ h₁ h₂ ↦ by
        have huv' : (mainGraph t).Adj (.inl (τ, u)) (.inl (τ, v)) := by
          simpa [copyEmbedding_apply] using (copyEmbedding t τ).map_rel_iff.mpr huv
        exact (emb τ v).injective (C.adj_unique_right huv' (emb τ u i)
          (emb τ v j₁) (emb τ v j₂) h₁ h₂) }
  have hcopy_trans : ∀ τ : CopyTuple t, (C_copy τ).HasTransversal :=
    fun τ ↦ isDPColorable_hGraph ht (C_copy τ)
  let colCopy : ∀ (τ : CopyTuple t) (v : GadgetVertex t (kVal t)), Fin (hSizes t v) :=
    fun τ v ↦ (hcopy_trans τ).choose v
  have hcolCopy : ∀ (τ : CopyTuple t) ⦃u v : GadgetVertex t (kVal t)⦄,
      (hGraph t).Adj u v →
        ¬ C.graph.Adj ⟨.inl (τ, u), emb τ u (colCopy τ u)⟩
          ⟨.inl (τ, v), emb τ v (colCopy τ v)⟩ :=
    fun τ u v huv ↦ (hcopy_trans τ).choose_spec huv
  let col : MainVertex t → Fin (kVal t - t + 1)
    | .inl (τ, v) => emb τ v (colCopy τ v)
    | .inr _ => c₀
  refine ⟨col, ?_⟩
  rintro (⟨τ₁, v₁⟩ | y₁) (⟨τ₂, v₂⟩ | y₂) hadj
  · rw [mainGraph_adj_inl_inl] at hadj
    rcases hadj with ⟨rfl, hadj_h⟩
    exact hcolCopy τ₁ hadj_h
  · have hmem := (Finset.mem_filter.mp (hemb_mem τ₁ v₁ (colCopy τ₁ v₁))).2 y₂
    intro hedge
    exact hmem hedge.symm
  · exact (Finset.mem_filter.mp (hemb_mem τ₂ v₂ (colCopy τ₂ v₂))).2 y₁
  · rw [mainGraph_adj_inr_inr] at hadj
    exact hadj.elim

/-- For `1 ≤ t`, $\chi_{\mathrm{DP}}(\mathrm{mainGraph}\,t) \le \mathrm{kVal}\,t - t + 1$. -/
theorem dpChromaticNumber_mainGraph_le {t : ℕ} (ht : 1 ≤ t) :
    (mainGraph t).dpChromaticNumber ≤ kVal t - t + 1 :=
  Nat.sInf_le (isDPColorable_mainGraph ht)

end MainGraphUpperBound

end Papers.arxiv_2205_07157
