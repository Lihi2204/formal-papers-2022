module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v4),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.WalkReachabilityRaw

/-!
# Linearized Walk Reachability and Power-of-Two Product Linearization

Formalizes the big-$M$ linearizations and repaired reachability ILP of Section 3.3
and Appendix D of Dias, Williams, Mumey, and Tomescu
(`arXiv:2209.00042v4`):

1. **Signed product linearization**:
   `SatisfiesSignedProdLin` and `satisfiesSignedProdLin_iff_eq_mul`.
2. **Repaired walk-reachability ILP (`SatisfiesRepairedWalkReachLin`)**:
   equivalence `satisfiesRepairedWalkReachLin_iff_raw` with `SatisfiesWalkReachRaw` when
   `0 < M_in` bounds incoming flow at every vertex.
3. **Power-of-two product linearization (Remark 7, )**:
   `exists_pow2_prod_linearization`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Section 3.3 (lines 514–661)
  and Appendix D (lines 880–913).
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section PrivateHelpers

private lemma int_cast_isBinary_iff (y : ℤ) :
    Optimization.IsBinary (y : ℝ) ↔ y = 0 ∨ y = 1 := by
  rw [Optimization.isBinary_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Int.cast_eq_zero.mp h)
    · exact Or.inr (by exact_mod_cast h)
  · rintro (rfl | rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private def reboundD {V : Type*} [DecidableEq V] (s : V) (d₀ : V → ℕ)
    (parent : V → Option V) (hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v)
    (v : V) : ℕ :=
  if v = s then 1
  else match h : parent v with
    | none => 0
    | some u => reboundD s d₀ parent hdec u + 1
termination_by d₀ v
decreasing_by exact hdec v u h

private lemma reboundD_source {V : Type*} [DecidableEq V] (s : V) (d₀ : V → ℕ)
    (parent : V → Option V) (hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v) :
    reboundD s d₀ parent hdec s = 1 := by
  rw [reboundD]
  simp

private lemma reboundD_none {V : Type*} [DecidableEq V] (s : V) (d₀ : V → ℕ)
    (parent : V → Option V) (hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v)
    {v : V} (hv : v ≠ s) (hnone : parent v = none) :
    reboundD s d₀ parent hdec v = 0 := by
  rw [reboundD]
  split_ifs with h
  · exact absurd h hv
  · cases hp : parent v <;> simp_all

private lemma reboundD_some {V : Type*} [DecidableEq V] (s : V) (d₀ : V → ℕ)
    (parent : V → Option V) (hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v)
    {v u : V} (hv : v ≠ s) (hsome : parent v = some u) :
    reboundD s d₀ parent hdec v = reboundD s d₀ parent hdec u + 1 := by
  rw [reboundD]
  split_ifs with h
  · exact absurd h hv
  · cases hp : parent v <;> simp_all

private lemma reboundD_le_card {V : Type*} [Fintype V] [DecidableEq V] (s : V) (d₀ : V → ℕ)
    (parent : V → Option V) (hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v)
    (v : V) :
    reboundD s d₀ parent hdec v ≤ Fintype.card V := by
  have hfilt : ∀ n : ℕ, ∀ w : V, d₀ w = n →
      reboundD s d₀ parent hdec w ≤ (Finset.univ.filter fun x : V ↦ d₀ x ≤ d₀ w).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hwn
      by_cases hws : w = s
      · subst hws
        rw [reboundD_source]
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩⟩
      · cases hp : parent w with
        | none =>
          rw [reboundD_none s d₀ parent hdec hws hp]
          exact Nat.zero_le _
        | some u =>
          rw [reboundD_some s d₀ parent hdec hws hp]
          have hlt := hdec w u hp
          have ihu := ih (d₀ u) (hwn ▸ hlt) u rfl
          have hss : (Finset.univ.filter fun x : V ↦ d₀ x ≤ d₀ u) ⊂
              (Finset.univ.filter fun x : V ↦ d₀ x ≤ d₀ w) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, le_rfl⟩, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
              exact hlt
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hx.trans hlt.le
          have hcard := Finset.card_lt_card hss
          omega
  exact (hfilt (d₀ v) v rfl).trans (Finset.card_filter_le Finset.univ _)

private lemma sum_pow2_testBit_nat (K n : ℕ) (hn : n < 2 ^ K) :
    ∑ j : Fin K, 2 ^ j.1 * (if Nat.testBit n j.1 then 1 else 0) = n := by
  induction K generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    simp
  | succ K ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero]
    have h0 : 2 ^ 0 * (if Nat.testBit n 0 then 1 else 0) = n % 2 := by
      simp only [pow_zero, one_mul, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    have hn2 : n / 2 < 2 ^ K := by
      rw [pow_succ'] at hn
      omega
    have htail : (∑ j : Fin K, 2 ^ j.succ.1 * (if Nat.testBit n j.succ.1 then 1 else 0)) =
        2 * ∑ j : Fin K, 2 ^ j.1 * (if Nat.testBit (n / 2) j.1 then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ', Nat.testBit_succ]
      ring
    rw [h0, htail, ih (n / 2) hn2]
    omega

private lemma sum_pow2_testBit_int (x xMax : ℤ) (hx0 : 0 ≤ x) (hxMax : x ≤ xMax) :
    x = ∑ j : Fin (Nat.log 2 xMax.toNat + 1),
      (2 : ℤ) ^ j.1 * (if Nat.testBit x.toNat j.1 then 1 else 0) := by
  have hlt : x.toNat < 2 ^ (Nat.log 2 xMax.toNat + 1) := by
    have hle : x.toNat ≤ xMax.toNat := Int.toNat_le_toNat hxMax
    exact lt_of_le_of_lt hle (Nat.lt_pow_succ_log_self (by decide : 1 < 2) xMax.toNat)
  have hnat := sum_pow2_testBit_nat (Nat.log 2 xMax.toNat + 1) x.toNat hlt
  have hcast : (x.toNat : ℤ) =
      ∑ j : Fin (Nat.log 2 xMax.toNat + 1),
        (2 : ℤ) ^ j.1 * (if Nat.testBit x.toNat j.1 then 1 else 0) := by
    conv_lhs => rw [← hnat]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rwa [Int.toNat_of_nonneg hx0] at hcast

end PrivateHelpers

section SignedProdAndRepairedWalkReachLin

/-- Big-$M$ linearization `\eqref{int_lin}` (–) for
the signed product `phi = y * diff` with binary `y` and `diff ∈ [-M, M]`. -/
def SatisfiesSignedProdLin (M y diff phi : ℤ) : Prop :=
  Optimization.IsBinary (y : ℝ) ∧
  phi ≤ M * y ∧
  -M * y ≤ phi ∧
  phi ≤ diff + (1 - y) * M ∧
  diff - (1 - y) * M ≤ phi

/-- Definitional equality for `SatisfiesSignedProdLin`. -/
theorem satisfiesSignedProdLin_def (M y diff phi : ℤ) :
    SatisfiesSignedProdLin M y diff phi =
      (Optimization.IsBinary (y : ℝ) ∧ phi ≤ M * y ∧ -M * y ≤ phi ∧
        phi ≤ diff + (1 - y) * M ∧ diff - (1 - y) * M ≤ phi) := by rfl

/-- Biconditional characterization for `SatisfiesSignedProdLin`. -/
theorem satisfiesSignedProdLin_iff (M y diff phi : ℤ) :
    SatisfiesSignedProdLin M y diff phi ↔
      Optimization.IsBinary (y : ℝ) ∧ phi ≤ M * y ∧ -M * y ≤ phi ∧
        phi ≤ diff + (1 - y) * M ∧ diff - (1 - y) * M ≤ phi := by rfl

/-- Under `-M ≤ diff ≤ M`, `SatisfiesSignedProdLin M y diff phi` holds if and only
if `y ∈ {0, 1}` and `phi = y * diff`. -/
theorem satisfiesSignedProdLin_iff_eq_mul {M y diff phi : ℤ}
    (hlo : -M ≤ diff) (hhi : diff ≤ M) :
    SatisfiesSignedProdLin M y diff phi ↔ Optimization.IsBinary (y : ℝ) ∧ phi = y * diff := by
  rw [satisfiesSignedProdLin_iff]
  constructor
  · rintro ⟨hy, h1, h2, h3, h4⟩
    refine ⟨hy, ?_⟩
    rcases (int_cast_isBinary_iff y).mp hy with rfl | rfl <;>
      simp at h1 h2 h3 h4 ⊢ <;> omega
  · rintro ⟨hy, rfl⟩
    refine ⟨hy, ?_, ?_, ?_, ?_⟩ <;>
      rcases (int_cast_isBinary_iff y).mp hy with rfl | rfl <;> simp <;> omega

/-- Repaired linearized walk-reachability ILP constraints combining flow conservation, bounded
tree depths `d v ≤ |V|`, repaired , , repaired
 and  with `M_in`, , and
 with `M = |V|`. -/
def SatisfiesRepairedWalkReachLin {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) : Prop :=
  (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
  (∀ v : V, v ≠ s → v ≠ t →
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
  d s = 1 ∧
  (∀ v : V, d v ≤ Fintype.card V) ∧
  (∀ v : V, v ≠ s →
    (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
  (∀ v : V, v ≠ s →
    (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
      M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
  (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
  (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
    SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e) ((d v : ℤ) - (d u : ℤ)) (phi e))

/-- Definitional equality for `SatisfiesRepairedWalkReachLin`. -/
theorem satisfiesRepairedWalkReachLin_def {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    SatisfiesRepairedWalkReachLin D s t M_in x d y phi =
      ((∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
        (∀ v : V, v ≠ s → v ≠ t →
          excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
        d s = 1 ∧
        (∀ v : V, d v ≤ Fintype.card V) ∧
        (∀ v : V, v ≠ s →
          (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
        (∀ v : V, v ≠ s →
          (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
            M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
        (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
        (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
          SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
            ((d v : ℤ) - (d u : ℤ)) (phi e))) := by rfl

/-- Biconditional characterization for `SatisfiesRepairedWalkReachLin`. -/
theorem satisfiesRepairedWalkReachLin_iff {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (s t : V) (M_in : ℤ) (x : Assignment D.AdjHom ℕ) (d : V → ℕ)
    (y phi : Assignment D.AdjHom ℤ) :
    SatisfiesRepairedWalkReachLin D s t M_in x d y phi ↔
      (∑ v : V, ∑ e : D.AdjHom s v, (x e : ℤ)) ≤ 1 ∧
      (∀ v : V, v ≠ s → v ≠ t →
        excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦ (x e : ℤ)) v = 0) ∧
      d s = 1 ∧
      (∀ v : V, d v ≤ Fintype.card V) ∧
      (∀ v : V, v ≠ s →
        (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≥ (d v : ℤ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ)) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v), (x e : ℤ) ≥ y e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, phi e) ∧
      (∀ v : V, v ≠ s →
        (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤
          M_in * ∑ u : V, ∑ e : D.AdjHom u v, y e) ∧
      (∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 1) ∧
      (∀ ⦃u v : V⦄ (e : D.AdjHom u v),
        SatisfiesSignedProdLin (Fintype.card V : ℤ) (y e)
          ((d v : ℤ) - (d u : ℤ)) (phi e)) := by rfl

/-- Exact equivalence between the repaired linearized walk-reachability ILP and the raw
conditional reachability system whenever `0 < M_in` bounds every vertex's incoming `x`-flow. -/
theorem satisfiesRepairedWalkReachLin_iff_raw {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (s t : V) (M_in : ℤ) (hMin : 0 < M_in)
    (x : Assignment D.AdjHom ℕ)
    (hx_bound : ∀ v : V, (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) ≤ M_in) :
    (∃ d y phi, SatisfiesRepairedWalkReachLin D s t M_in x d y phi) ↔
      ∃ d y, SatisfiesWalkReachRaw D s t x d y := by
  classical
  constructor
  · rintro ⟨d, y, phi, hlin⟩
    rw [satisfiesRepairedWalkReachLin_iff] at hlin
    rcases hlin with ⟨hout, hcons, hds, hdle, hreach1, hy_bin, hy_le_x, hlin3, hlin2a, hlin2b,
      hsigned⟩
    refine ⟨d, y, ?_⟩
    rw [satisfiesWalkReachRaw_iff]
    refine ⟨hout, hcons, hds, ?_, hy_bin, ?_, ?_, ?_⟩
    · intro v hvs hvin0
      have hr := hreach1 v hvs
      have hcast0 : (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) = 0 := by
        rw [← natCast_sum_in_eq, hvin0, Nat.cast_zero]
      rw [hcast0, mul_zero] at hr
      omega
    · intro u v e hye
      have hle := hy_le_x e
      rw [hye] at hle
      exact Int.ofNat_le.mp hle
    · intro v hvs hvin
      have hcast1 : (1 : ℤ) ≤ ∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ) := by
        rw [← natCast_sum_in_eq]
        exact Int.ofNat_le.mpr hvin
      have hmul := le_trans hcast1 (hlin2a v hvs)
      have hge1 : 1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, y e := by
        by_contra hlt
        push Not at hlt
        have hle0 : M_in * (∑ u : V, ∑ e : D.AdjHom u v, y e) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hMin.le (by omega)
        omega
      exact le_antisymm (hlin2b v hvs) hge1
    · intro v hvs hvin
      have hphi_eq : ∀ ⦃a b : V⦄ (e : D.AdjHom a b),
          phi e = y e * ((d b : ℤ) - (d a : ℤ)) := by
        intro a b e
        have hda := hdle a
        have hdb := hdle b
        exact ((satisfiesSignedProdLin_iff_eq_mul (by omega) (by omega)).mp
          (hsigned e)).2
      have hcast1 : (1 : ℤ) ≤ ∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ) := by
        rw [← natCast_sum_in_eq]
        exact Int.ofNat_le.mpr hvin
      have hmul := le_trans hcast1 (hlin3 v hvs)
      have hge1 : 1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, phi e := by
        by_contra hlt
        push Not at hlt
        have hle0 : M_in * (∑ u : V, ∑ e : D.AdjHom u v, phi e) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hMin.le (by omega)
        omega
      refine hge1.trans_eq ?_
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ hphi_eq e
  · rintro ⟨d₀, y₀, hraw⟩
    rw [satisfiesWalkReachRaw_iff] at hraw
    rcases hraw with ⟨hout, hcons, _, _, hy₀_bin, hy₀_x, hy₀_sum, hy₀_diff⟩
    have hparent : ∀ v : V, v ≠ s → 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) →
        ∃ (u₀ : V) (e₀ : D.AdjHom u₀ v),
          y₀ e₀ = 1 ∧ d₀ u₀ < d₀ v ∧
          ∀ ⦃u : V⦄ (e : D.AdjHom u v),
            (⟨u, e⟩ : Σ a : V, D.AdjHom a v) ≠ ⟨u₀, e₀⟩ → y₀ e = 0 := by
      intro v hvs hvin
      obtain ⟨u₀, e₀, he₀_one, he₀_other⟩ :=
        unique_of_sum_binary_eq_one y₀ hy₀_bin v (hy₀_sum v hvs hvin)
      have hdiff := hy₀_diff v hvs hvin
      rw [sum_in_mul_eq_single y₀ v u₀ e₀ he₀_other (fun a ↦ (d₀ v : ℤ) - (d₀ a : ℤ)),
        he₀_one, one_mul] at hdiff
      exact ⟨u₀, e₀, he₀_one, by omega, he₀_other⟩
    let parent : V → Option V := fun v ↦
      if h : v ≠ s ∧ 1 ≤ (∑ u : V, ∑ e : D.AdjHom u v, x e) then
        some (hparent v h.1 h.2).choose
      else none
    have hdec : ∀ v u : V, parent v = some u → d₀ u < d₀ v := by
      intro v u hp
      dsimp only [parent] at hp
      split_ifs at hp with h
      · cases hp
        exact (hparent v h.1 h.2).choose_spec.choose_spec.2.1
    let d : V → ℕ := reboundD s d₀ parent hdec
    let y : Assignment D.AdjHom ℤ := fun ⦃u v⦄ e ↦ if v = s then 0 else y₀ e
    let phi : Assignment D.AdjHom ℤ := fun ⦃u v⦄ e ↦ y e * ((d v : ℤ) - (d u : ℤ))
    have hd_le : ∀ v : V, d v ≤ Fintype.card V := reboundD_le_card s d₀ parent hdec
    have hy_bin : ∀ ⦃u v : V⦄ (e : D.AdjHom u v), Optimization.IsBinary ((y e : ℤ) : ℝ) := by
      intro u v e
      dsimp only [y]
      split_ifs
      · simp
      · exact hy₀_bin e
    have hy_in_zero : ∀ v : V, v ≠ s → (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0 →
        ∀ ⦃u : V⦄ (e : D.AdjHom u v), y e = 0 := by
      intro v hvs hvin0 u e
      dsimp only [y]
      simp only [hvs, ↓reduceIte]
      rcases (int_cast_isBinary_iff (y₀ e)).mp (hy₀_bin e) with h | h
      · exact h
      · exfalso
        have hx1 := hy₀_x e h
        have hle : x e ≤ ∑ a : V, ∑ e' : D.AdjHom a v, x e' :=
          le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e))
            (Finset.single_le_sum (f := fun a : V ↦ ∑ e' : D.AdjHom a v, x e')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
        omega
    refine ⟨d, y, phi, ?_⟩
    rw [satisfiesRepairedWalkReachLin_iff]
    refine ⟨hout, hcons, reboundD_source s d₀ parent hdec, hd_le, ?_, hy_bin, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hvs
      by_cases hvin0 : (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0
      · have hnone : parent v = none := by simp [parent, hvs, hvin0]
        have hdv0 : d v = 0 := reboundD_none s d₀ parent hdec hvs hnone
        rw [hdv0, Nat.cast_zero, ← natCast_sum_in_eq, hvin0, Nat.cast_zero, mul_zero]
      · have hvin1 : (1 : ℤ) ≤ ∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ) := by
          rw [← natCast_sum_in_eq]
          exact Int.ofNat_le.mpr (Nat.pos_of_ne_zero hvin0)
        have hdv_le : (d v : ℤ) ≤ (Fintype.card V : ℤ) := Int.ofNat_le.mpr (hd_le v)
        have hmul : (Fintype.card V : ℤ) ≤
            (Fintype.card V : ℤ) * (∑ u : V, ∑ e : D.AdjHom u v, (x e : ℤ)) :=
          le_mul_of_one_le_right (Int.natCast_nonneg _) hvin1
        exact hdv_le.trans hmul
    · intro u v e
      dsimp only [y]
      split_ifs
      · exact Int.natCast_nonneg _
      · rcases (int_cast_isBinary_iff (y₀ e)).mp (hy₀_bin e) with h | h
        · rw [h]; exact Int.natCast_nonneg _
        · rw [h]; exact Int.ofNat_le.mpr (hy₀_x e h)
    · intro v hvs
      by_cases hvin0 : (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0
      · have hphi0 : (∑ u : V, ∑ e : D.AdjHom u v, phi e) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ by
            simp only [phi, hy_in_zero v hvs hvin0 e, zero_mul]
        rw [← natCast_sum_in_eq, hvin0, hphi0]
        simp
      · have hvin : 1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, x e := Nat.pos_of_ne_zero hvin0
        have hp : parent v = some (hparent v hvs hvin).choose := by
          simp [parent, hvs, hvin]
        have hdv : d v = d (hparent v hvs hvin).choose + 1 :=
          reboundD_some s d₀ parent hdec hvs hp
        let u₀ := (hparent v hvs hvin).choose
        let e₀ := (hparent v hvs hvin).choose_spec.choose
        have he₀_one : y₀ e₀ = 1 := (hparent v hvs hvin).choose_spec.choose_spec.1
        have he₀_other : ∀ ⦃u : V⦄ (e : D.AdjHom u v),
            (⟨u, e⟩ : Σ a : V, D.AdjHom a v) ≠ ⟨u₀, e₀⟩ → y₀ e = 0 :=
          (hparent v hvs hvin).choose_spec.choose_spec.2.2
        have hsum_phi : (∑ u : V, ∑ e : D.AdjHom u v, phi e) = 1 := by
          have hcalc : (∑ u : V, ∑ e : D.AdjHom u v, phi e) =
              ∑ u : V, ∑ e : D.AdjHom u v, y₀ e * ((d v : ℤ) - (d u : ℤ)) :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ by
              simp [phi, y, hvs]
          rw [hcalc, sum_in_mul_eq_single y₀ v u₀ e₀ he₀_other (fun a ↦ (d v : ℤ) - (d a : ℤ)),
            he₀_one, one_mul]
          change (d v : ℤ) - (d u₀ : ℤ) = 1
          dsimp only [u₀]
          omega
        rw [hsum_phi, mul_one]
        exact hx_bound v
    · intro v hvs
      by_cases hvin0 : (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0
      · have hy0 : (∑ u : V, ∑ e : D.AdjHom u v, y e) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ hy_in_zero v hvs hvin0 e
        rw [← natCast_sum_in_eq, hvin0, hy0]
        simp
      · have hvin : 1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, x e := Nat.pos_of_ne_zero hvin0
        have hsum_y : (∑ u : V, ∑ e : D.AdjHom u v, y e) = 1 := by
          have hcalc : (∑ u : V, ∑ e : D.AdjHom u v, y e) =
              ∑ u : V, ∑ e : D.AdjHom u v, y₀ e :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp [y, hvs]
          rw [hcalc, hy₀_sum v hvs hvin]
        rw [hsum_y, mul_one]
        exact hx_bound v
    · intro v hvs
      by_cases hvin0 : (∑ u : V, ∑ e : D.AdjHom u v, x e) = 0
      · have hy0 : (∑ u : V, ∑ e : D.AdjHom u v, y e) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦ hy_in_zero v hvs hvin0 e
        omega
      · have hvin : 1 ≤ ∑ u : V, ∑ e : D.AdjHom u v, x e := Nat.pos_of_ne_zero hvin0
        have hcalc : (∑ u : V, ∑ e : D.AdjHom u v, y e) = ∑ u : V, ∑ e : D.AdjHom u v, y₀ e :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp [y, hvs]
        rw [hcalc, hy₀_sum v hvs hvin]
    · intro u v e
      have hdu := hd_le u
      have hdv := hd_le v
      exact (satisfiesSignedProdLin_iff_eq_mul (by omega) (by omega)).mpr ⟨hy_bin e, rfl⟩

end SignedProdAndRepairedWalkReachLin

section PowerOfTwoLinearization

/-- Power-of-two product linearization (Remark 7, ): for bounded
nonnegative integers `0 ≤ x ≤ xMax` and `0 ≤ y ≤ M`, the product `p = x * y` is characterized
by binary expansion variables `b j ∈ {0, 1}` and linearized term variables `phi j` satisfying
`SatisfiesProdLin M (b j) y (phi j)`. -/
theorem exists_pow2_prod_linearization (x y xMax M p : ℤ)
    (hx0 : 0 ≤ x) (hxMax : x ≤ xMax) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    (∃ b phi : Fin (Nat.log 2 xMax.toNat + 1) → ℤ,
      (∀ j, Optimization.IsBinary (b j : ℝ)) ∧
      x = ∑ j : Fin (Nat.log 2 xMax.toNat + 1), (2 : ℤ) ^ j.1 * b j ∧
      (∀ j, 0 ≤ phi j ∧ SatisfiesProdLin M (b j) y (phi j)) ∧
      p = ∑ j : Fin (Nat.log 2 xMax.toNat + 1), (2 : ℤ) ^ j.1 * phi j) ↔
      p = x * y := by
  constructor
  · rintro ⟨b, phi, _, hx_eq, hphi, hp_eq⟩
    have hmul : ∀ j, phi j = b j * y := fun j ↦
      ((satisfiesProdLin_iff_eq_mul (hphi j).1 hy0 hyM).mp (hphi j).2).2
    rw [hp_eq, hx_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul j, mul_assoc]
  · rintro rfl
    let b : Fin (Nat.log 2 xMax.toNat + 1) → ℤ := fun j ↦
      if Nat.testBit x.toNat j.1 then 1 else 0
    let phi : Fin (Nat.log 2 xMax.toNat + 1) → ℤ := fun j ↦ b j * y
    have hb_bin : ∀ j, Optimization.IsBinary (b j : ℝ) := fun j ↦ by
      dsimp only [b]
      split_ifs <;> simp
    have hx_eq : x = ∑ j : Fin (Nat.log 2 xMax.toNat + 1), (2 : ℤ) ^ j.1 * b j :=
      sum_pow2_testBit_int x xMax hx0 hxMax
    refine ⟨b, phi, hb_bin, hx_eq, fun j ↦ ?_, ?_⟩
    · have hb_nn : 0 ≤ b j := by
        dsimp only [b]
        split_ifs <;> norm_num
      have hphi_nn : 0 ≤ phi j := mul_nonneg hb_nn hy0
      exact ⟨hphi_nn, (satisfiesProdLin_iff_eq_mul hphi_nn hy0 hyM).mpr ⟨hb_bin j, rfl⟩⟩
    · conv_lhs => rw [hx_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [phi]
      ring

end PowerOfTwoLinearization

end Papers.arxiv_2209_00042
