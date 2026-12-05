module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.BLCEBackward

/-!
# NP-Completeness of BLCE, SLCE, `k`-BLCE, and `k`-SLCE

Forward correctness of `D^{ψ, k}` and final proofs of Lemmas `lem:NP_hard_2` and `lem:k-BLCE_hard`
and Theorem `thm:NP_c` of `arXiv:2203.11361`, together with concrete non-vacuity witnesses.

## Main results

* `Papers.arxiv_2203_11361.mem_kSLCE_and_kBLCE_blceReduction_iff`:
  `blceReduction k φ ∈ kSLCE k ↔ φ ∈ ExactThreeSAT` and
  `blceReduction k φ ∈ kBLCE k ↔ φ ∈ ExactThreeSAT`.
* `Papers.arxiv_2203_11361.lemma_NP_hard_2`: Lemma `lem:NP_hard_2` (`2-BLCE` and `2-SLCE` are
  NP-hard).
* `Papers.arxiv_2203_11361.lemma_k_BLCE_hard`: Lemma `lem:k-BLCE_hard` (`k-BLCE` and `k-SLCE`
  are NP-hard for all `k ≥ 2`).
* `Papers.arxiv_2203_11361.thm_NP_c`: Theorem `thm:NP_c` (`BLCE`, `SLCE`, `k-BLCE`, `k-SLCE`
  for all `k ≥ 2` are NP-complete).
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Base potential `h0 ∈ {0, 1}` on the base vertices `< 2 + 4 * n + 7 * m` of `D^{ψ, k}`. -/
private def blceH0 (n : ℕ) (ψ : CNF ℕ) (g : ℕ → Bool) (u : ℕ) : ℕ :=
  if u = 0 then 1
  else if u = 1 then 0
  else if u < 2 + 4 * n then
    let i := (u - 2) / 4
    let r := (u - 2) % 4
    if r = 2 then (if g i then 1 else 0)
    else if r = 3 then (if g i then 0 else 1)
    else 0
  else
    let j := (u - (2 + 4 * n)) / 7
    let r := (u - (2 + 4 * n)) % 7
    if 4 ≤ r then
      if Literal.eval g ((ψ.getD j []).getD (r - 4) (0, true)) then 1 else 0
    else 0

/-- Closed-form strict topological rank on the base vertices of `D^{ψ, k}`. -/
private def blceRank0 (n : ℕ) (ψ : CNF ℕ) (g : ℕ → Bool) (u : ℕ) : ℕ :=
  if u = 1 then 0
  else if u = 0 then 1
  else if u < 2 + 4 * n then
    let i := (u - 2) / 4
    let r := (u - 2) % 4
    if r = 0 then (if g i then 200 else 2)
    else if r = 1 then (if g i then 2 else 200)
    else if r = 2 then 4
    else 3
  else
    let j := (u - (2 + 4 * n)) / 7
    let r := (u - (2 + 4 * n)) % 7
    let b0 := Literal.eval g ((ψ.getD j []).getD 0 (0, true))
    let b1 := Literal.eval g ((ψ.getD j []).getD 1 (0, true))
    let b2 := Literal.eval g ((ψ.getD j []).getD 2 (0, true))
    let c0 := 100
    let c1 := if b0 then (if b1 then (if b2 then 60 else 40)
      else (if b2 then 40 else 20)) else 110
    let c2 := if b0 || b1 then (if b2 then 50 else 30) else 120
    let c3 := 40
    if r = 0 then c0
    else if r = 1 then c1
    else if r = 2 then c2
    else if r = 3 then c3
    else if r = 4 then (c0 + c1) / 2
    else if r = 5 then (c1 + c2) / 2
    else (c2 + c3) / 2

/-- Endpoints `(src, dst)` of subdivided arc `e < 1 + 3 * n + 6 * m`. -/
private def blceSubEndpoints (n : ℕ) (ψ : CNF ℕ) (e : ℕ) : ℕ × ℕ :=
  if e = 0 then (0, 1)
  else if e < 1 + 3 * n then
    let i := (e - 1) / 3
    let q := (e - 1) % 3
    if q = 0 then (2 + 4 * i + 2, 2 + 4 * i + 1)
    else if q = 1 then (2 + 4 * i + 2, 2 + 4 * i + 3)
    else (2 + 4 * i + 3, 2 + 4 * i)
  else
    let j := (e - (1 + 3 * n)) / 6
    let q := (e - (1 + 3 * n)) % 6
    let p := q / 2
    if q % 2 = 0 then
      (2 + 4 * n + 7 * j + 4 + p, 2 + 4 * n + 7 * j + p + 1)
    else
      let lit := (ψ.getD j []).getD p (0, true)
      (2 + 4 * n + 7 * j + 4 + p,
        if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1)

private theorem blceH0_le (n : ℕ) (ψ : CNF ℕ) (g : ℕ → Bool) (u : ℕ) :
    blceH0 n ψ g u ≤ 1 := by
  dsimp only [blceH0]; split_ifs <;> omega

/-- Full potential `h' : Fin N → Fin k` for the forward direction of `D^{ψ, k}`. -/
private def blcePot {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool) (u : Fin N) : Fin k :=
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  if hu : u.val < base then ⟨blceH0 n ψ g u.val, by have := blceH0_le n ψ g u.val; omega⟩
  else
    let e := (u.val - base) / d
    let t := (u.val - base) % d
    let sd := blceSubEndpoints n ψ e
    if blceH0 n ψ g sd.1 = 1 ∧ blceH0 n ψ g sd.2 = 0 then
      ⟨t + 2, by
        have hd_eq : d = k - 2 := rfl
        have hdpos : 0 < d := by
          have hlt : u.val < base + (1 + 3 * n + 6 * m) * d := hN ▸ u.isLt
          by_contra hd0; have hdeq : d = 0 := by omega
          rw [hdeq, mul_zero, add_zero] at hlt; omega
        have := Nat.mod_lt (u.val - base) hdpos; omega⟩
    else if blceH0 n ψ g sd.1 = 0 ∧ blceH0 n ψ g sd.2 = 1 then ⟨1, by omega⟩
    else ⟨0, by omega⟩

/-- Full strict topological rank `rank : Fin N → ℕ` for the forward direction of `D^{ψ, k}`. -/
private def blceRank (k n m N : ℕ) (ψ : CNF ℕ) (g : ℕ → Bool) (u : Fin N) : ℕ :=
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  if u.val < base then (blceRank0 n ψ g u.val + 1) * (d + 2)
  else
    let e := (u.val - base) / d
    let t := (u.val - base) % d
    let sd := blceSubEndpoints n ψ e
    if blceH0 n ψ g sd.1 = 1 ∧ blceH0 n ψ g sd.2 = 0 then
      (blceRank0 n ψ g sd.1 + 1) * (d + 2) - (t + 1)
    else if blceH0 n ψ g sd.1 = 0 ∧ blceH0 n ψ g sd.2 = 1 then t
    else (blceRank0 n ψ g sd.1 + 1) * (d + 2) + (t + 1)

/-- Potential equation and strict topological-rank condition along a single arc `(u, v)`. -/
private def BlceForwardArcOK {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool) (u v : Fin N) : Prop :=
  let h' := blcePot hk hN ψ g
  let lab' : Fin N → Fin N → Bool := fun a b => decide ((h' b).val = ((h' a).val + 1) % k)
  let rk := blceRank k n m N ψ g
  (h' v).val = ((h' u).val + if lab' u v then 1 else 0) % k ∧
  (lab' u v = true → rk v < rk u) ∧
  (lab' u v = false → rk u < rk v)

/-- Uniform verification of potential equation and strict rank along any subdivided arc `e`. -/
private theorem blce_forward_sub_check {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool)
    {e src dst : ℕ} (hsd : blceSubEndpoints n ψ e = (src, dst))
    (hsrc_lt : src < 2 + 4 * n + 7 * m) (hdst_lt : dst < 2 + 4 * n + 7 * m)
    (hnot11 : ¬(blceH0 n ψ g src = 1 ∧ blceH0 n ψ g dst = 1))
    (h10 : blceH0 n ψ g src = 1 → blceH0 n ψ g dst = 0 →
      blceRank0 n ψ g dst < blceRank0 n ψ g src)
    (h00 : blceH0 n ψ g src = 0 → blceH0 n ψ g dst = 0 →
      blceRank0 n ψ g src < blceRank0 n ψ g dst)
    (h01 : blceH0 n ψ g src = 0 → blceH0 n ψ g dst = 1 → k - 2 = 0 →
      blceRank0 n ψ g dst < blceRank0 n ψ g src)
    (u v : Fin N) (hsub : subPathArc (2 + 4 * n + 7 * m) e (k - 2) src dst u.val v.val = true) :
    BlceForwardArcOK hk hN ψ g u v := by
  unfold BlceForwardArcOK
  intro h' lab' rk
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  have hbase_eq : base = 2 + 4 * n + 7 * m := rfl
  have hd_eq : d = k - 2 := rfl
  have hne_mod : ∀ b < k, b ≠ (b + 1) % k := by
    intro b hb heq
    by_cases hlt : b + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have : b + 1 = k := by omega
      rw [this, Nat.mod_self] at heq; omega
  have hlab_eq_false : ∀ {a b : Fin N}, (h' a).val = (h' b).val → lab' a b = false := by
    intro a b heq
    simp only [lab', heq, decide_eq_false_iff_not]
    exact hne_mod _ (h' b).isLt
  have hh_base : ∀ {w : Fin N}, w.val < base → (h' w).val = blceH0 n ψ g w.val := by
    intro w hw
    have hw' : w.val < 2 + 4 * n + 7 * m := hw
    simp only [h', blcePot, hw', ↓reduceDIte]
  have hrk_base : ∀ {w : Fin N}, w.val < base → rk w = (blceRank0 n ψ g w.val + 1) * (d + 2) := by
    intro w hw
    have hw' : w.val < 2 + 4 * n + 7 * m := hw
    simp only [rk, blceRank, hw', ↓reduceIte]; rfl
  have hsub_val : ∀ {w : Fin N} (t : ℕ), t < d → w.val = base + e * d + t →
      ¬(w.val < base) ∧ (w.val - base) / d = e ∧ (w.val - base) % d = t := by
    intro w t ht hw
    have heq : w.val - base = t + d * e := by rw [hw, Nat.mul_comm]; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
    · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hh_sub : ∀ {w : Fin N} (t : ℕ) (ht : t < d), w.val = base + e * d + t →
      (h' w).val =
        if blceH0 n ψ g src = 1 ∧ blceH0 n ψ g dst = 0 then t + 2
        else if blceH0 n ψ g src = 0 ∧ blceH0 n ψ g dst = 1 then 1
        else 0 := by
    intro w t ht hw
    obtain ⟨hge, hdiv, hmod⟩ := hsub_val t ht hw
    have hge' : ¬(w.val < 2 + 4 * n + 7 * m) := hge
    have hdiv' : (w.val - (2 + 4 * n + 7 * m)) / (k - 2) = e := hdiv
    have hmod' : (w.val - (2 + 4 * n + 7 * m)) % (k - 2) = t := hmod
    dsimp only [h', blcePot]
    simp only [hge', ↓reduceDIte, hdiv', hmod', hsd]
    split_ifs <;> rfl
  have hrk_sub : ∀ {w : Fin N} (t : ℕ) (ht : t < d), w.val = base + e * d + t →
      rk w =
        if blceH0 n ψ g src = 1 ∧ blceH0 n ψ g dst = 0 then
          (blceRank0 n ψ g src + 1) * (d + 2) - (t + 1)
        else if blceH0 n ψ g src = 0 ∧ blceH0 n ψ g dst = 1 then t
        else (blceRank0 n ψ g src + 1) * (d + 2) + (t + 1) := by
    intro w t ht hw
    obtain ⟨hge, hdiv, hmod⟩ := hsub_val t ht hw
    have hge' : ¬(w.val < 2 + 4 * n + 7 * m) := hge
    have hdiv' : (w.val - (2 + 4 * n + 7 * m)) / (k - 2) = e := hdiv
    have hmod' : (w.val - (2 + 4 * n + 7 * m)) % (k - 2) = t := hmod
    dsimp only [rk, blceRank]
    simp only [hge', ↓reduceIte, hdiv', hmod', hsd]; rfl
  rw [← hbase_eq, ← hd_eq] at hsub
  rw [subPathArc_iff] at hsub
  have h0src := blceH0_le n ψ g src
  have h0dst := blceH0_le n ψ g dst
  rcases hsub with ⟨hd0, hu, hv⟩ | ⟨hdpos, ⟨hu, hv⟩ | ⟨hge, hlt, hv⟩ | ⟨hu, hv⟩⟩
  · -- `d = 0`: direct arc `(src, dst)`
    have hk2 : k = 2 := by omega
    have hhu : (h' u).val = blceH0 n ψ g src := by rw [hh_base (by omega), hu]
    have hhv : (h' v).val = blceH0 n ψ g dst := by rw [hh_base (by omega), hv]
    have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) := by rw [hrk_base (by omega), hu]
    have hrv : rk v = (blceRank0 n ψ g dst + 1) * (d + 2) := by rw [hrk_base (by omega), hv]
    rcases (show blceH0 n ψ g src = 0 ∨ blceH0 n ψ g src = 1 by omega) with hs0 | hs1 <;>
      rcases (show blceH0 n ψ g dst = 0 ∨ blceH0 n ψ g dst = 1 by omega) with hd0' | hd1'
    · have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv, hs0, hd0'])
      simp only [hfl, hhu, hhv, hru, hrv, hs0, hd0', hk2, ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      exact fun _ =>
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right (h00 hs0 hd0') 1) (Nat.succ_pos _)
    · have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, hs0, hd1', hk2, decide_eq_true_eq]
      simp only [htr, hhu, hhv, hru, hrv, hs0, hd1', hk2, ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      exact ⟨trivial, fun _ =>
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right (h01 hs0 hd1' hd0) 1) (Nat.succ_pos _)⟩
    · have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, hs1, hd0', hk2, decide_eq_true_eq]
      simp only [htr, hhu, hhv, hru, hrv, hs1, hd0', hk2, ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      exact ⟨trivial, fun _ =>
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right (h10 hs1 hd0') 1) (Nat.succ_pos _)⟩
    · exact absurd ⟨hs1, hd1'⟩ hnot11
  · -- First edge of subdivided path: `u = src`, `v = base + e * d` (`t = 0`)
    have hv' : v.val = base + e * d + 0 := by omega
    have hhu : (h' u).val = blceH0 n ψ g src := by rw [hh_base (by omega), hu]
    have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) := by rw [hrk_base (by omega), hu]
    rcases (show blceH0 n ψ g src = 0 ∨ blceH0 n ψ g src = 1 by omega) with hs0 | hs1 <;>
      rcases (show blceH0 n ψ g dst = 0 ∨ blceH0 n ψ g dst = 1 by omega) with hd0' | hd1'
    · have hhv : (h' v).val = 0 := by rw [hh_sub 0 hdpos hv']; simp [hs0, hd0']
      have hrv : rk v = (blceRank0 n ψ g src + 1) * (d + 2) + 1 := by
        rw [hrk_sub 0 hdpos hv']; simp [hs0, hd0']
      have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv, hs0])
      simp only [hfl, hhu, hhv, hru, hrv, hs0, ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      exact ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => by omega⟩
    · have hhv : (h' v).val = 1 := by rw [hh_sub 0 hdpos hv']; simp [hs0, hd1']
      have hrv : rk v = 0 := by rw [hrk_sub 0 hdpos hv']; simp [hs0, hd1']
      have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, hs0, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : 1 < k)]
      simp only [htr, hhu, hhv, hru, hrv, hs0, ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => ?_⟩
      have : 1 * (d + 2) ≤ (blceRank0 n ψ g src + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hhv : (h' v).val = 2 := by rw [hh_sub 0 hdpos hv']; simp [hs1, hd0']
      have hrv : rk v = (blceRank0 n ψ g src + 1) * (d + 2) - 1 := by
        rw [hrk_sub 0 hdpos hv']; simp [hs1, hd0']
      have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, hs1, decide_eq_true_eq, Nat.mod_eq_of_lt (by omega : 2 < k)]
      simp only [htr, hhu, hhv, hru, hrv, hs1, ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => ?_⟩
      have : 1 * (d + 2) ≤ (blceRank0 n ψ g src + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · exact absurd ⟨hs1, hd1'⟩ hnot11
  · -- Internal edge: `u = base + e * d + t`, `v = u + 1` (`t + 1 < d`)
    let t := u.val - (base + e * d)
    have ht1 : t + 1 < d := by omega
    have hu_eq : u.val = base + e * d + t := by omega
    have hv_eq : v.val = base + e * d + (t + 1) := by omega
    rcases (show blceH0 n ψ g src = 0 ∨ blceH0 n ψ g src = 1 by omega) with hs0 | hs1 <;>
      rcases (show blceH0 n ψ g dst = 0 ∨ blceH0 n ψ g dst = 1 by omega) with hd0' | hd1'
    · have hhu : (h' u).val = 0 := by rw [hh_sub t (by omega) hu_eq]; simp [hs0, hd0']
      have hhv : (h' v).val = 0 := by rw [hh_sub (t + 1) ht1 hv_eq]; simp [hs0, hd0']
      have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) + (t + 1) := by
        rw [hrk_sub t (by omega) hu_eq]; simp [hs0, hd0']
      have hrv : rk v = (blceRank0 n ψ g src + 1) * (d + 2) + (t + 2) := by
        rw [hrk_sub (t + 1) ht1 hv_eq]; simp [hs0, hd0']
      have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv])
      simp only [hfl, hhu, hhv, hru, hrv, ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      exact ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => by omega⟩
    · have hhu : (h' u).val = 1 := by rw [hh_sub t (by omega) hu_eq]; simp [hs0, hd1']
      have hhv : (h' v).val = 1 := by rw [hh_sub (t + 1) ht1 hv_eq]; simp [hs0, hd1']
      have hru : rk u = t := by rw [hrk_sub t (by omega) hu_eq]; simp [hs0, hd1']
      have hrv : rk v = t + 1 := by rw [hrk_sub (t + 1) ht1 hv_eq]; simp [hs0, hd1']
      have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv])
      simp only [hfl, hhu, hhv, hru, hrv, ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      exact ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => by omega⟩
    · have hhu : (h' u).val = t + 2 := by rw [hh_sub t (by omega) hu_eq]; simp [hs1, hd0']
      have hhv : (h' v).val = t + 3 := by rw [hh_sub (t + 1) ht1 hv_eq]; simp [hs1, hd0']
      have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) - (t + 1) := by
        rw [hrk_sub t (by omega) hu_eq]; simp [hs1, hd0']
      have hrv : rk v = (blceRank0 n ψ g src + 1) * (d + 2) - (t + 2) := by
        rw [hrk_sub (t + 1) ht1 hv_eq]; simp [hs1, hd0']
      have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, decide_eq_true_eq,
          Nat.mod_eq_of_lt (by omega : t + 2 + 1 < k)]
      simp only [htr, hhu, hhv, hru, hrv, ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => ?_⟩
      have : 1 * (d + 2) ≤ (blceRank0 n ψ g src + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · exact absurd ⟨hs1, hd1'⟩ hnot11
  · -- Last edge: `u = base + e * d + (d - 1)`, `v = dst`
    have hhv : (h' v).val = blceH0 n ψ g dst := by rw [hh_base (by omega), hv]
    have hrv : rk v = (blceRank0 n ψ g dst + 1) * (d + 2) := by rw [hrk_base (by omega), hv]
    rcases (show blceH0 n ψ g src = 0 ∨ blceH0 n ψ g src = 1 by omega) with hs0 | hs1 <;>
      rcases (show blceH0 n ψ g dst = 0 ∨ blceH0 n ψ g dst = 1 by omega) with hd0' | hd1'
    · have hhu : (h' u).val = 0 := by rw [hh_sub (d - 1) (by omega) hu]; simp [hs0, hd0']
      have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) + d := by
        rw [hrk_sub (d - 1) (by omega) hu]; simp [hs0, hd0']; omega
      have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv, hd0'])
      simp only [hfl, hhu, hhv, hru, hrv, hd0', ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => ?_⟩
      have hle : (blceRank0 n ψ g src + 2) * (d + 2) ≤ (blceRank0 n ψ g dst + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by have := h00 hs0 hd0'; omega)
      rw [show (blceRank0 n ψ g src + 2) * (d + 2) =
        (blceRank0 n ψ g src + 1) * (d + 2) + (d + 2) by ring] at hle
      omega
    · have hhu : (h' u).val = 1 := by rw [hh_sub (d - 1) (by omega) hu]; simp [hs0, hd1']
      have hru : rk u = d - 1 := by rw [hrk_sub (d - 1) (by omega) hu]; simp [hs0, hd1']
      have hfl : lab' u v = false := hlab_eq_false (by rw [hhu, hhv, hd1'])
      simp only [hfl, hhu, hhv, hru, hrv, hd1', ↓reduceIte, Bool.false_eq_true,
        IsEmpty.forall_iff, true_and]
      refine ⟨by rw [Nat.mod_eq_of_lt (by omega)], fun _ => ?_⟩
      have : 1 * (d + 2) ≤ (blceRank0 n ψ g dst + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hhu : (h' u).val = k - 1 := by
        rw [hh_sub (d - 1) (by omega) hu]; simp [hs1, hd0']; omega
      have hru : rk u = (blceRank0 n ψ g src + 1) * (d + 2) - d := by
        rw [hrk_sub (d - 1) (by omega) hu]; simp [hs1, hd0']; omega
      have htr : lab' u v = true := by
        simp only [lab', hhu, hhv, hd0', decide_eq_true_eq, show k - 1 + 1 = k by omega,
          Nat.mod_self]
      simp only [htr, hhu, hhv, hru, hrv, hd0', ↓reduceIte, Bool.true_eq_false,
        IsEmpty.forall_iff, and_true]
      refine ⟨by rw [show k - 1 + 1 = k by omega, Nat.mod_self], fun _ => ?_⟩
      have hle : (blceRank0 n ψ g dst + 2) * (d + 2) ≤ (blceRank0 n ψ g src + 1) * (d + 2) :=
        Nat.mul_le_mul_right _ (by have := h10 hs1 hd0'; omega)
      rw [show (blceRank0 n ψ g dst + 2) * (d + 2) =
        (blceRank0 n ψ g dst + 1) * (d + 2) + (d + 2) by ring] at hle
      omega
    · exact absurd ⟨hs1, hd1'⟩ hnot11

/-- Direct base-edge check (`h0 u = 0`) for the forward direction of `D^{ψ, k}`. -/
private theorem blce_forward_dir0 {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool) {u v : Fin N}
    (hu : u.val < 2 + 4 * n + 7 * m) (hv : v.val < 2 + 4 * n + 7 * m)
    (hu0 : blceH0 n ψ g u.val = 0)
    (h00 : blceH0 n ψ g v.val = 0 → blceRank0 n ψ g u.val < blceRank0 n ψ g v.val)
    (h01 : blceH0 n ψ g v.val = 1 → blceRank0 n ψ g v.val < blceRank0 n ψ g u.val) :
    BlceForwardArcOK hk hN ψ g u v := by
  unfold BlceForwardArcOK
  intro h' lab' rk
  have hhu : (h' u).val = 0 := by simp only [h', blcePot, hu, ↓reduceDIte]; exact hu0
  have hhv : (h' v).val = blceH0 n ψ g v.val := by simp only [h', blcePot, hv, ↓reduceDIte]
  have hru : rk u = (blceRank0 n ψ g u.val + 1) * ((k - 2) + 2) := by
    simp only [rk, blceRank, hu, ↓reduceIte]
  have hrv : rk v = (blceRank0 n ψ g v.val + 1) * ((k - 2) + 2) := by
    simp only [rk, blceRank, hv, ↓reduceIte]
  have h0v := blceH0_le n ψ g v.val
  rcases (show blceH0 n ψ g v.val = 0 ∨ blceH0 n ψ g v.val = 1 by omega) with hv0 | hv1
  · have hfl : lab' u v = false := by
      simp only [lab', hhu, hhv, hv0, Nat.mod_eq_of_lt (by omega : 1 < k),
        decide_eq_false_iff_not]; omega
    simp only [hfl, hhu, hhv, hru, hrv, hv0, ↓reduceIte, Bool.false_eq_true,
      IsEmpty.forall_iff, true_and]
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega)],
      fun _ => Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right (h00 hv0) 1) (by omega)⟩
  · have htr : lab' u v = true := by
      simp only [lab', hhu, hhv, hv1, Nat.mod_eq_of_lt (by omega : 1 < k), decide_eq_true_eq]
    simp only [htr, hhu, hhv, hru, hrv, hv1, ↓reduceIte, Bool.true_eq_false,
      IsEmpty.forall_iff, and_true]
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega)],
      fun _ => Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right (h01 hv1) 1) (by omega)⟩

/-- Variable-gadget arc check for the forward direction of `D^{ψ, k}`. -/
private theorem blce_forward_var {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool) {i : ℕ} (hi : i < n) {u v : Fin N}
    (hvar : ((((u.val = 2 + 4 * i ∧ v.val = 2 + 4 * i + 2) ∨
        (u.val = 2 + 4 * i + 1 ∧ v.val = 2 + 4 * i + 3)) ∨
        subPathArc (2 + 4 * n + 7 * m) (1 + 3 * i) (k - 2) (2 + 4 * i + 2) (2 + 4 * i + 1)
          u.val v.val = true) ∨
        subPathArc (2 + 4 * n + 7 * m) (1 + 3 * i + 1) (k - 2) (2 + 4 * i + 2) (2 + 4 * i + 3)
          u.val v.val = true) ∨
        subPathArc (2 + 4 * n + 7 * m) (1 + 3 * i + 2) (k - 2) (2 + 4 * i + 3) (2 + 4 * i)
          u.val v.val = true) :
    BlceForwardArcOK hk hN ψ g u v := by
  have hxi_h : blceH0 n ψ g (2 + 4 * i) = 0 := by
    simp only [blceH0, show ¬(2 + 4 * i = 0) by omega, show ¬(2 + 4 * i = 1) by omega,
      show 2 + 4 * i < 2 + 4 * n by omega, show (2 + 4 * i - 2) % 4 = 0 by omega,
      show ¬(0 = 2) by decide, show ¬(0 = 3) by decide, ↓reduceIte]
  have hxbi_h : blceH0 n ψ g (2 + 4 * i + 1) = 0 := by
    simp only [blceH0, show ¬(2 + 4 * i + 1 = 0) by omega,
      show ¬(2 + 4 * i + 1 = 1) by omega, show 2 + 4 * i + 1 < 2 + 4 * n by omega,
      show (2 + 4 * i + 1 - 2) % 4 = 1 by omega,
      show ¬(1 = 2) by decide, show ¬(1 = 3) by decide, ↓reduceIte]
  have hti_h : blceH0 n ψ g (2 + 4 * i + 2) = if g i then 1 else 0 := by
    simp only [blceH0, show ¬(2 + 4 * i + 2 = 0) by omega,
      show ¬(2 + 4 * i + 2 = 1) by omega, show 2 + 4 * i + 2 < 2 + 4 * n by omega,
      show (2 + 4 * i + 2 - 2) / 4 = i by omega,
      show (2 + 4 * i + 2 - 2) % 4 = 2 by omega, ↓reduceIte]
  have hfi_h : blceH0 n ψ g (2 + 4 * i + 3) = if g i then 0 else 1 := by
    simp only [blceH0, show ¬(2 + 4 * i + 3 = 0) by omega,
      show ¬(2 + 4 * i + 3 = 1) by omega, show 2 + 4 * i + 3 < 2 + 4 * n by omega,
      show (2 + 4 * i + 3 - 2) / 4 = i by omega,
      show (2 + 4 * i + 3 - 2) % 4 = 3 by omega, show ¬(3 = 2) by decide, ↓reduceIte]
  have hxi_r : blceRank0 n ψ g (2 + 4 * i) = if g i then 200 else 2 := by
    simp only [blceRank0, show ¬(2 + 4 * i = 1) by omega,
      show ¬(2 + 4 * i = 0) by omega, show 2 + 4 * i < 2 + 4 * n by omega,
      show (2 + 4 * i - 2) / 4 = i by omega,
      show (2 + 4 * i - 2) % 4 = 0 by omega, ↓reduceIte]
  have hxbi_r : blceRank0 n ψ g (2 + 4 * i + 1) = if g i then 2 else 200 := by
    simp only [blceRank0, show ¬(2 + 4 * i + 1 = 1) by omega,
      show ¬(2 + 4 * i + 1 = 0) by omega, show 2 + 4 * i + 1 < 2 + 4 * n by omega,
      show (2 + 4 * i + 1 - 2) / 4 = i by omega,
      show (2 + 4 * i + 1 - 2) % 4 = 1 by omega, show ¬(1 = 0) by decide, ↓reduceIte]
  have hti_r : blceRank0 n ψ g (2 + 4 * i + 2) = 4 := by
    simp only [blceRank0, show ¬(2 + 4 * i + 2 = 1) by omega,
      show ¬(2 + 4 * i + 2 = 0) by omega, show 2 + 4 * i + 2 < 2 + 4 * n by omega,
      show (2 + 4 * i + 2 - 2) % 4 = 2 by omega,
      show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
  have hfi_r : blceRank0 n ψ g (2 + 4 * i + 3) = 3 := by
    simp only [blceRank0, show ¬(2 + 4 * i + 3 = 1) by omega,
      show ¬(2 + 4 * i + 3 = 0) by omega, show 2 + 4 * i + 3 < 2 + 4 * n by omega,
      show (2 + 4 * i + 3 - 2) % 4 = 3 by omega,
      show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ↓reduceIte]
  rcases hvar with (((⟨hu, hv⟩ | ⟨hu, hv⟩) | hs1) | hs2) | hs3
  · refine blce_forward_dir0 hk hN ψ g (by omega) (by omega) (by rw [hu]; exact hxi_h)
      (fun h => by
        rw [hv, hti_h] at h; rw [hu, hv, hxi_r, hti_r]
        cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega)
      (fun h => by
        rw [hv, hti_h] at h; rw [hu, hv, hxi_r, hti_r]
        cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega)
  · refine blce_forward_dir0 hk hN ψ g (by omega) (by omega) (by rw [hu]; exact hxbi_h)
      (fun h => by
        rw [hv, hfi_h] at h; rw [hu, hv, hxbi_r, hfi_r]
        cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega)
      (fun h => by
        rw [hv, hfi_h] at h; rw [hu, hv, hxbi_r, hfi_r]
        cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega)
  · refine blce_forward_sub_check hk hN ψ g (e := 1 + 3 * i) ?_ (by omega) (by omega)
      ?_ ?_ ?_ ?_ u v hs1
    · simp only [blceSubEndpoints, show ¬(1 + 3 * i = 0) by omega,
        show 1 + 3 * i < 1 + 3 * n by omega, show (1 + 3 * i - 1) / 3 = i by omega,
        show (1 + 3 * i - 1) % 3 = 0 by omega, ↓reduceIte]
    · rw [hti_h, hxbi_h]; cases g i <;> simp
    · intro h1 _; rw [hti_r, hxbi_r]; rw [hti_h] at h1
      cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
    · intro h1 _; rw [hti_r, hxbi_r]; rw [hti_h] at h1
      cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
    · intro _ h; rw [hxbi_h] at h; omega
  · refine blce_forward_sub_check hk hN ψ g (e := 1 + 3 * i + 1) ?_ (by omega) (by omega)
      ?_ ?_ ?_ ?_ u v hs2
    · simp only [blceSubEndpoints, show ¬(1 + 3 * i + 1 = 0) by omega,
        show 1 + 3 * i + 1 < 1 + 3 * n by omega, show (1 + 3 * i + 1 - 1) / 3 = i by omega,
        show (1 + 3 * i + 1 - 1) % 3 = 1 by omega, show ¬(1 = 0) by decide, ↓reduceIte]
    · rw [hti_h, hfi_h]; cases g i <;> simp
    · intro _ _; rw [hti_r, hfi_r]; omega
    · intro h1 h2; rw [hti_h] at h1; rw [hfi_h] at h2
      cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;> omega
    · intro _ _ _; rw [hti_r, hfi_r]; omega
  · refine blce_forward_sub_check hk hN ψ g (e := 1 + 3 * i + 2) ?_ (by omega) (by omega)
      ?_ ?_ ?_ ?_ u v hs3
    · simp only [blceSubEndpoints, show ¬(1 + 3 * i + 2 = 0) by omega,
        show 1 + 3 * i + 2 < 1 + 3 * n by omega, show (1 + 3 * i + 2 - 1) / 3 = i by omega,
        show (1 + 3 * i + 2 - 1) % 3 = 2 by omega, show ¬(2 = 0) by decide,
        show ¬(2 = 1) by decide, ↓reduceIte]
    · rw [hfi_h, hxi_h]; cases g i <;> simp
    · intro h1 _; rw [hfi_r, hxi_r]; rw [hfi_h] at h1
      cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
    · intro h1 _; rw [hfi_r, hxi_r]; rw [hfi_h] at h1
      cases hgi : g i <;> simp only [hgi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
    · intro _ h; rw [hxi_h] at h; omega

/-- Clause-gadget arc check for the forward direction of `D^{ψ, k}`. -/
private theorem blce_forward_clause {k n m N : ℕ} (hk : 2 ≤ k)
    (hN : N = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2))
    (ψ : CNF ℕ) (g : ℕ → Bool)
    (hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n)
    {j : ℕ} (hj : j < m)
    (hcl_sat : ∃ p < 3, Literal.eval g ((ψ.getD j []).getD p (0, true)) = true)
    {u v : Fin N}
    (hcl : (u.val = 2 + 4 * n + 7 * j + 3 ∧ v.val = 2 + 4 * n + 7 * j) ∨
      ∃ p < 3,
        let lit := (ψ.getD j []).getD p (0, true)
        (((u.val = 2 + 4 * n + 7 * j + p ∧ v.val = 2 + 4 * n + 7 * j + 4 + p) ∨
          (u.val = (if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1) ∧
           v.val = 2 + 4 * n + 7 * j + 4 + p)) ∨
         subPathArc (2 + 4 * n + 7 * m) (1 + 3 * n + 6 * j + 2 * p) (k - 2)
           (2 + 4 * n + 7 * j + 4 + p) (2 + 4 * n + 7 * j + p + 1) u.val v.val = true) ∨
        subPathArc (2 + 4 * n + 7 * m) (1 + 3 * n + 6 * j + 2 * p + 1) (k - 2)
          (2 + 4 * n + 7 * j + 4 + p)
          (if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1) u.val v.val = true) :
    BlceForwardArcOK hk hN ψ g u v := by
  obtain ⟨p₀, hp₀, hp₀_tr⟩ := hcl_sat
  have hc_h : ∀ q < 4, blceH0 n ψ g (2 + 4 * n + 7 * j + q) = 0 := fun q hq => by
    simp only [blceH0, show ¬(2 + 4 * n + 7 * j + q = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + q = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + q < 2 + 4 * n) by omega,
      show (2 + 4 * n + 7 * j + q - (2 + 4 * n)) % 7 = q by omega,
      show ¬(4 ≤ q) by omega, ↓reduceIte]
  have hl_h : ∀ p (hp : p < 3), blceH0 n ψ g (2 + 4 * n + 7 * j + 4 + p) =
      if Literal.eval g ((ψ.getD j []).getD p (0, true)) then 1 else 0 := fun p hp => by
    simp only [blceH0, show ¬(2 + 4 * n + 7 * j + 4 + p = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + 4 + p = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + 4 + p < 2 + 4 * n) by omega,
      show (2 + 4 * n + 7 * j + 4 + p - (2 + 4 * n)) / 7 = j by omega,
      show (2 + 4 * n + 7 * j + 4 + p - (2 + 4 * n)) % 7 = 4 + p by omega,
      show 4 ≤ 4 + p by omega, show 4 + p - 4 = p by omega, ↓reduceIte]
  have hcl_ranks : ∀ p < 3,
      (Literal.eval g ((ψ.getD j []).getD p (0, true)) = false →
        blceRank0 n ψ g (2 + 4 * n + 7 * j + p) < blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p) ∧
        blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p) <
          blceRank0 n ψ g (2 + 4 * n + 7 * j + p + 1)) ∧
      (Literal.eval g ((ψ.getD j []).getD p (0, true)) = true →
        blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p) < blceRank0 n ψ g (2 + 4 * n + 7 * j + p) ∧
        blceRank0 n ψ g (2 + 4 * n + 7 * j + p + 1) <
          blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p)) ∧
      (2 < blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p) ∧
        blceRank0 n ψ g (2 + 4 * n + 7 * j + 4 + p) < 200) := by
    intro p hp
    simp only [blceRank0,
      show ¬(2 + 4 * n + 7 * j + p = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + p = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + p < 2 + 4 * n) by omega,
      show ¬(2 + 4 * n + 7 * j + 4 + p = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + 4 + p = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + 4 + p < 2 + 4 * n) by omega,
      show ¬(2 + 4 * n + 7 * j + p + 1 = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + p + 1 = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + p + 1 < 2 + 4 * n) by omega,
      show (2 + 4 * n + 7 * j + p - (2 + 4 * n)) / 7 = j by omega,
      show (2 + 4 * n + 7 * j + p - (2 + 4 * n)) % 7 = p by omega,
      show (2 + 4 * n + 7 * j + 4 + p - (2 + 4 * n)) / 7 = j by omega,
      show (2 + 4 * n + 7 * j + 4 + p - (2 + 4 * n)) % 7 = 4 + p by omega,
      show (2 + 4 * n + 7 * j + p + 1 - (2 + 4 * n)) / 7 = j by omega,
      show (2 + 4 * n + 7 * j + p + 1 - (2 + 4 * n)) % 7 = p + 1 by omega, ↓reduceIte]
    generalize hb0 : Literal.eval g ((ψ.getD j []).getD 0 (0, true)) = b0
    generalize hb1 : Literal.eval g ((ψ.getD j []).getD 1 (0, true)) = b1
    generalize hb2 : Literal.eval g ((ψ.getD j []).getD 2 (0, true)) = b2
    have hnotfff : b0 = true ∨ b1 = true ∨ b2 = true := by
      rcases (show p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 by omega) with rfl | rfl | rfl
      · left; exact hb0 ▸ hp₀_tr
      · right; left; exact hb1 ▸ hp₀_tr
      · right; right; exact hb2 ▸ hp₀_tr
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> simp_all
  rcases hcl with ⟨hu, hv⟩ | ⟨p, hp, ((⟨hu, hv⟩ | ⟨hu, hv⟩) | hs1) | hs2⟩
  · refine blce_forward_dir0 hk hN ψ g (by omega) (by omega) (by rw [hu]; exact hc_h 3 (by omega))
      (fun _ => ?_)
      (fun h => by
        have hc0 := hc_h 0 (by omega); simp only [Nat.add_zero] at hc0
        rw [hv, hc0] at h; omega)
    rw [hu, hv]
    simp only [blceRank0,
      show ¬(2 + 4 * n + 7 * j + 3 = 1) by omega,
      show ¬(2 + 4 * n + 7 * j + 3 = 0) by omega,
      show ¬(2 + 4 * n + 7 * j + 3 < 2 + 4 * n) by omega,
      show ¬(2 + 4 * n + 7 * j = 1) by omega,
      show ¬(2 + 4 * n + 7 * j = 0) by omega,
      show ¬(2 + 4 * n + 7 * j < 2 + 4 * n) by omega,
      show (2 + 4 * n + 7 * j + 3 - (2 + 4 * n)) % 7 = 3 by omega,
      show (2 + 4 * n + 7 * j - (2 + 4 * n)) % 7 = 0 by omega,
      show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ↓reduceIte]
    omega
  · refine blce_forward_dir0 hk hN ψ g (by omega) (by omega) (by rw [hu]; exact hc_h p (by omega))
      (fun h => by
        rw [hv, hl_h p hp] at h; rw [hu, hv]
        have hfl : Literal.eval g ((ψ.getD j []).getD p (0, true)) = false := by
          cases hc : Literal.eval g ((ψ.getD j []).getD p (0, true)) <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
        exact ((hcl_ranks p hp).1 hfl).1)
      (fun h => by
        rw [hv, hl_h p hp] at h; rw [hu, hv]
        have htr : Literal.eval g ((ψ.getD j []).getD p (0, true)) = true := by
          cases hc : Literal.eval g ((ψ.getD j []).getD p (0, true)) <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
        exact ((hcl_ranks p hp).2.1 htr).1)
  · set lit := (ψ.getD j []).getD p (0, true)
    have hi : lit.1 < n := hψ_var_lt j hj p hp
    have hx_bounds : (if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1) < 2 + 4 * n + 7 * m := by
      split_ifs <;> omega
    have hx_h0 : blceH0 n ψ g (if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1) = 0 := by
      cases lit.2
      · simp only [Bool.false_eq_true, ↓reduceIte, blceH0,
          show ¬(2 + 4 * lit.1 + 1 = 0) by omega, show ¬(2 + 4 * lit.1 + 1 = 1) by omega,
          show 2 + 4 * lit.1 + 1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 + 1 - 2) % 4 = 1 by omega,
          show ¬(1 = 2) by decide, show ¬(1 = 3) by decide]
      · simp only [↓reduceIte, blceH0, show ¬(2 + 4 * lit.1 = 0) by omega,
          show ¬(2 + 4 * lit.1 = 1) by omega, show 2 + 4 * lit.1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 - 2) % 4 = 0 by omega,
          show ¬(0 = 2) by decide, show ¬(0 = 3) by decide]
    have hx_rk : blceRank0 n ψ g (if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1) =
        if Literal.eval g lit then 200 else 2 := by
      cases hpol : lit.2
      · simp only [Bool.false_eq_true, ↓reduceIte, blceRank0, Literal.eval, hpol,
          show ¬(2 + 4 * lit.1 + 1 = 1) by omega, show ¬(2 + 4 * lit.1 + 1 = 0) by omega,
          show 2 + 4 * lit.1 + 1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 + 1 - 2) / 4 = lit.1 by omega,
          show (2 + 4 * lit.1 + 1 - 2) % 4 = 1 by omega, show ¬(1 = 0) by decide]
        cases g lit.1 <;> rfl
      · simp only [↓reduceIte, blceRank0, Literal.eval, hpol,
          show ¬(2 + 4 * lit.1 = 1) by omega, show ¬(2 + 4 * lit.1 = 0) by omega,
          show 2 + 4 * lit.1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 - 2) / 4 = lit.1 by omega,
          show (2 + 4 * lit.1 - 2) % 4 = 0 by omega]
        cases g lit.1 <;> rfl
    refine blce_forward_dir0 hk hN ψ g (by omega) (by omega) (by rw [hu]; exact hx_h0)
      (fun h => by
        rw [hv, hl_h p hp] at h; rw [hu, hv, hx_rk]
        change (if Literal.eval g lit then 1 else 0) = 0 at h
        have hfl : Literal.eval g lit = false := by
          cases hc : Literal.eval g lit <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
        simp only [hfl, Bool.false_eq_true, ↓reduceIte]; exact (hcl_ranks p hp).2.2.1)
      (fun h => by
        rw [hv, hl_h p hp] at h; rw [hu, hv, hx_rk]
        change (if Literal.eval g lit then 1 else 0) = 1 at h
        have htr : Literal.eval g lit = true := by
          cases hc : Literal.eval g lit <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
        simp only [htr, ↓reduceIte]; exact (hcl_ranks p hp).2.2.2)
  · refine blce_forward_sub_check hk hN ψ g (e := 1 + 3 * n + 6 * j + 2 * p) ?_
      (by omega) (by omega) ?_ ?_ ?_ ?_ u v hs1
    · simp only [blceSubEndpoints,
        show ¬(1 + 3 * n + 6 * j + 2 * p = 0) by omega,
        show ¬(1 + 3 * n + 6 * j + 2 * p < 1 + 3 * n) by omega,
        show (1 + 3 * n + 6 * j + 2 * p - (1 + 3 * n)) / 6 = j by omega,
        show (1 + 3 * n + 6 * j + 2 * p - (1 + 3 * n)) % 6 = 2 * p by omega,
        show (2 * p) / 2 = p by omega, show (2 * p) % 2 = 0 by omega, ↓reduceIte]
    · have hcp := hc_h (p + 1) (by omega); rw [← Nat.add_assoc] at hcp; rw [hcp]; simp
    · intro h _; rw [hl_h p hp] at h
      have htr : Literal.eval g ((ψ.getD j []).getD p (0, true)) = true := by
        cases hc : Literal.eval g ((ψ.getD j []).getD p (0, true)) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
      exact ((hcl_ranks p hp).2.1 htr).2
    · intro h _; rw [hl_h p hp] at h
      have hfl : Literal.eval g ((ψ.getD j []).getD p (0, true)) = false := by
        cases hc : Literal.eval g ((ψ.getD j []).getD p (0, true)) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
      exact ((hcl_ranks p hp).1 hfl).2
    · intro _ h; have hcp := hc_h (p + 1) (by omega); rw [← Nat.add_assoc] at hcp
      rw [hcp] at h; omega
  · set lit := (ψ.getD j []).getD p (0, true)
    have hi : lit.1 < n := hψ_var_lt j hj p hp
    have hx_bounds : (if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1) < 2 + 4 * n + 7 * m := by
      split_ifs <;> omega
    have hx_h0 : blceH0 n ψ g (if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1) = 0 := by
      cases lit.2
      · simp only [Bool.false_eq_true, ↓reduceIte, blceH0,
          show ¬(2 + 4 * lit.1 = 0) by omega, show ¬(2 + 4 * lit.1 = 1) by omega,
          show 2 + 4 * lit.1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 - 2) % 4 = 0 by omega,
          show ¬(0 = 2) by decide, show ¬(0 = 3) by decide]
      · simp only [↓reduceIte, blceH0, show ¬(2 + 4 * lit.1 + 1 = 0) by omega,
          show ¬(2 + 4 * lit.1 + 1 = 1) by omega, show 2 + 4 * lit.1 + 1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 + 1 - 2) % 4 = 1 by omega,
          show ¬(1 = 2) by decide, show ¬(1 = 3) by decide]
    have hx_rk : blceRank0 n ψ g (if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1) =
        if Literal.eval g lit then 2 else 200 := by
      cases hpol : lit.2
      · simp only [Bool.false_eq_true, ↓reduceIte, blceRank0, Literal.eval, hpol,
          show ¬(2 + 4 * lit.1 = 1) by omega, show ¬(2 + 4 * lit.1 = 0) by omega,
          show 2 + 4 * lit.1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 - 2) / 4 = lit.1 by omega,
          show (2 + 4 * lit.1 - 2) % 4 = 0 by omega]
        cases g lit.1 <;> rfl
      · simp only [↓reduceIte, blceRank0, Literal.eval, hpol,
          show ¬(2 + 4 * lit.1 + 1 = 1) by omega, show ¬(2 + 4 * lit.1 + 1 = 0) by omega,
          show 2 + 4 * lit.1 + 1 < 2 + 4 * n by omega,
          show (2 + 4 * lit.1 + 1 - 2) / 4 = lit.1 by omega,
          show (2 + 4 * lit.1 + 1 - 2) % 4 = 1 by omega, show ¬(1 = 0) by decide]
        cases g lit.1 <;> rfl
    refine blce_forward_sub_check hk hN ψ g (e := 1 + 3 * n + 6 * j + 2 * p + 1) ?_
      (by omega) hx_bounds ?_ ?_ ?_ ?_ u v hs2
    · simp only [blceSubEndpoints,
        show ¬(1 + 3 * n + 6 * j + 2 * p + 1 = 0) by omega,
        show ¬(1 + 3 * n + 6 * j + 2 * p + 1 < 1 + 3 * n) by omega,
        show (1 + 3 * n + 6 * j + 2 * p + 1 - (1 + 3 * n)) / 6 = j by omega,
        show (1 + 3 * n + 6 * j + 2 * p + 1 - (1 + 3 * n)) % 6 = 2 * p + 1 by omega,
        show (2 * p + 1) / 2 = p by omega, show ¬((2 * p + 1) % 2 = 0) by omega,
        ↓reduceIte, lit]
    · rw [hx_h0]; simp
    · intro h _; rw [hl_h p hp] at h; rw [hx_rk]
      change (if Literal.eval g lit then 1 else 0) = 1 at h
      have htr : Literal.eval g lit = true := by
        cases hc : Literal.eval g lit <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
      simp only [htr, ↓reduceIte]; exact (hcl_ranks p hp).2.2.1
    · intro h _; rw [hl_h p hp] at h; rw [hx_rk]
      change (if Literal.eval g lit then 1 else 0) = 0 at h
      have hfl : Literal.eval g lit = false := by
        cases hc : Literal.eval g lit <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]; exact (hcl_ranks p hp).2.2.2
    · intro _ h; rw [hx_h0] at h; omega

/-- Forward direction for `D^{ψ, k}`: if `ψ` is satisfiable, then `G ∈ kSLCE k`. -/
private theorem blce_forward {k n m : ℕ} (hk : 2 ≤ k) {ψ : CNF ℕ}
    (hψ_len : ψ.length = m) (hψ_cl3 : ∀ c ∈ ψ, c.length = 3)
    (hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n) :
    let G : DigraphInstance :=
      { n := blceNumVerts k n m
        adj := fun u v => blceAdj k n ψ u.val v.val }
    IsStronglyConnected (toDigraph G) → IsNonTrivial (toDigraph G) →
    (∀ v : Fin G.n, ¬(toDigraph G).Adj v v) →
    ψ.Satisfiable → G ∈ kSLCE k := by
  intro G hSC hNT hloopless ⟨g, hg⟩
  let D := toDigraph G
  let base := 2 + 4 * n + 7 * m
  have hGn_eq : G.n = (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2) := rfl
  have hbase_eq : base = 2 + 4 * n + 7 * m := rfl
  have hcl_sat : ∀ j (hj : j < m),
      ∃ p < 3, Literal.eval g ((ψ.getD j []).getD p (0, true)) = true := by
    intro j hj
    have hjm : j < ψ.length := by omega
    have hcj : ψ[j].length = 3 := hψ_cl3 _ (List.getElem_mem hjm)
    rw [CNF.eval_eq_true_iff] at hg
    have hmem : Clause.eval g ψ[j] = true := hg _ (List.getElem_mem hjm)
    rw [Clause.eval_eq_true_iff] at hmem
    obtain ⟨lit, hlit_mem, hlit_tr⟩ := hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hlit_mem
    refine ⟨p, by omega, ?_⟩
    rw [List.getD_eq_getElem ψ [] hjm, List.getD_eq_getElem _ _ hp]
    simpa [Literal.eval] using hlit_tr
  let h' := blcePot hk hGn_eq ψ g
  let lab' : Fin G.n → Fin G.n → Bool := fun u v => decide ((h' v).val = ((h' u).val + 1) % k)
  let rank := blceRank k n m G.n ψ g
  have hh0_XC : ∀ w,
      ((∃ i < n, w = 2 + 4 * i ∨ w = 2 + 4 * i + 1) ∨
       (∃ j < m, ∃ p < 4, w = 2 + 4 * n + 7 * j + p)) →
      w < base ∧ blceH0 n ψ g w = 0 ∧ 2 ≤ blceRank0 n ψ g w := by
    intro w hw
    rcases hw with ⟨i, hi, hw_eq | hw_eq⟩ | ⟨j, hj, p, hp, hw_eq⟩
    · subst hw_eq
      refine ⟨by omega, ?_, ?_⟩
      · simp only [blceH0, show ¬(2 + 4 * i = 0) by omega, show ¬(2 + 4 * i = 1) by omega,
          show 2 + 4 * i < 2 + 4 * n by omega, show (2 + 4 * i - 2) % 4 = 0 by omega,
          show ¬(0 = 2) by decide, show ¬(0 = 3) by decide, ↓reduceIte]
      · simp only [blceRank0, show ¬(2 + 4 * i = 1) by omega,
          show ¬(2 + 4 * i = 0) by omega, show 2 + 4 * i < 2 + 4 * n by omega,
          show (2 + 4 * i - 2) / 4 = i by omega, show (2 + 4 * i - 2) % 4 = 0 by omega, ↓reduceIte]
        split_ifs <;> omega
    · subst hw_eq
      refine ⟨by omega, ?_, ?_⟩
      · simp only [blceH0, show ¬(2 + 4 * i + 1 = 0) by omega,
          show ¬(2 + 4 * i + 1 = 1) by omega, show 2 + 4 * i + 1 < 2 + 4 * n by omega,
          show (2 + 4 * i + 1 - 2) % 4 = 1 by omega,
          show ¬(1 = 2) by decide, show ¬(1 = 3) by decide, ↓reduceIte]
      · simp only [blceRank0, show ¬(2 + 4 * i + 1 = 1) by omega,
          show ¬(2 + 4 * i + 1 = 0) by omega, show 2 + 4 * i + 1 < 2 + 4 * n by omega,
          show (2 + 4 * i + 1 - 2) / 4 = i by omega, show (2 + 4 * i + 1 - 2) % 4 = 1 by omega,
          show ¬(1 = 0) by decide, ↓reduceIte]
        split_ifs <;> omega
    · subst hw_eq
      refine ⟨by omega, ?_, ?_⟩
      · simp only [blceH0, show ¬(2 + 4 * n + 7 * j + p = 0) by omega,
          show ¬(2 + 4 * n + 7 * j + p = 1) by omega,
          show ¬(2 + 4 * n + 7 * j + p < 2 + 4 * n) by omega,
          show (2 + 4 * n + 7 * j + p - (2 + 4 * n)) % 7 = p by omega,
          show ¬(4 ≤ p) by omega, ↓reduceIte]
      · simp only [blceRank0, show ¬(2 + 4 * n + 7 * j + p = 1) by omega,
          show ¬(2 + 4 * n + 7 * j + p = 0) by omega,
          show ¬(2 + 4 * n + 7 * j + p < 2 + 4 * n) by omega,
          show (2 + 4 * n + 7 * j + p - (2 + 4 * n)) / 7 = j by omega,
          show (2 + 4 * n + 7 * j + p - (2 + 4 * n)) % 7 = p by omega, ↓reduceIte]
        obtain ⟨p₀, hp₀, hp₀_tr⟩ := hcl_sat j hj
        generalize hb0 : Literal.eval g ((ψ.getD j []).getD 0 (0, true)) = b0
        generalize hb1 : Literal.eval g ((ψ.getD j []).getD 1 (0, true)) = b1
        generalize hb2 : Literal.eval g ((ψ.getD j []).getD 2 (0, true)) = b2
        have hnotfff : b0 = true ∨ b1 = true ∨ b2 = true := by
          rcases (show p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 by omega) with rfl | rfl | rfl
          · left; exact hb0 ▸ hp₀_tr
          · right; left; exact hb1 ▸ hp₀_tr
          · right; right; exact hb2 ▸ hp₀_tr
        rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;>
          cases b0 <;> cases b1 <;> cases b2 <;> simp_all
  have hall_arcs : ∀ u v : Fin G.n, D.Adj u v →
      (h' v).val = ((h' u).val + if lab' u v then 1 else 0) % k ∧
      (lab' u v = true → rank v < rank u) ∧
      (lab' u v = false → rank u < rank v) := by
    intro u v huv
    have h : blceAdj k n ψ u.val v.val = true := huv
    rw [blceAdj_eq_true_iff, hψ_len] at h
    rcases h with (((h0_arc | hxc1) | hxc2) | ⟨i, hi, hvar⟩) | ⟨j, hj, hcl⟩
    · refine blce_forward_sub_check hk hGn_eq ψ g (e := 0) (by simp [blceSubEndpoints])
        (by omega) (by omega) ?_ ?_ ?_ ?_ u v h0_arc
      · simp [blceH0]
      · simp [blceRank0]
      · simp [blceH0]
      · simp [blceH0]
    · obtain ⟨hu_lt, hu0, hu_rk⟩ := hh0_XC u.val hxc1.1
      have hv_eq : v.val = 0 := hxc1.2
      refine blce_forward_dir0 hk hGn_eq ψ g hu_lt (by omega) hu0
        (fun h => by simp [blceH0, hv_eq] at h) (fun _ => ?_)
      have hr0 : blceRank0 n ψ g v.val = 1 := by simp [blceRank0, hv_eq]
      omega
    · obtain ⟨hv_lt, hv0, hv_rk⟩ := hh0_XC v.val hxc2.2
      have hu_eq : u.val = 1 := hxc2.1
      refine blce_forward_dir0 hk hGn_eq ψ g (by omega) hv_lt
        (by simp [blceH0, hu_eq]) (fun _ => ?_) (fun h => by rw [hv0] at h; omega)
      have hr1 : blceRank0 n ψ g u.val = 0 := by simp [blceRank0, hu_eq]
      omega
    · exact blce_forward_var hk hGn_eq ψ g hi hvar
    · exact blce_forward_clause hk hGn_eq ψ g hψ_var_lt hj (hcl_sat j hj) hcl
  have hklab' : IsKLabeling D lab' k :=
    isKLabeling_of_potential (by omega) h' (fun u v huv => (hall_arcs u v huv).1)
  have hrank_dec : ∀ u v : Fin G.n, (reverseDigraph D lab').Adj u v → rank v < rank u := by
    intro u v huv
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hall_arcs u v h1).2.1 h2
    · exact (hall_arcs v u h1).2.2 h2
  have hacyc' : IsAcyclic (reverseDigraph D lab') := by
    intro u hu
    have hlt : ∀ {a b : Fin G.n},
        Relation.TransGen (reverseDigraph D lab').Adj a b → rank b < rank a := by
      intro a b htr
      induction htr with
      | single h => exact hrank_dec _ _ h
      | tail _ h ih => exact lt_trans (hrank_dec _ _ h) ih
    exact Nat.lt_irrefl _ (hlt hu)
  obtain ⟨s, hs_seq, hs_lab⟩ :=
    (lemma_car_sequentialUpdateDigraph D hloopless lab').mpr hacyc'
  have hklab_s : IsKLabeling D (updateLabel s) k := by
    intro c hc
    have heq : posArcCount (updateLabel s) c = posArcCount lab' c :=
      posArcCount_congr fun i => hs_lab _ _ (hc.1.2 i)
    rw [heq]; exact hklab' c hc
  exact ⟨s, hs_seq, (prop_klab D hSC hNT s (by omega)).mpr hklab_s⟩

/-- Forward and backward correctness of `blceReduction k` for every `k ≥ 2`. -/
theorem mem_kSLCE_and_kBLCE_blceReduction_iff {k : ℕ} (hk : 2 ≤ k) (φ : CNF ℕ) :
    (blceReduction k φ ∈ kSLCE k ↔ φ ∈ ExactThreeSAT) ∧
    (blceReduction k φ ∈ kBLCE k ↔ φ ∈ ExactThreeSAT) := by
  have himp : ∀ {H : DigraphInstance}, H ∈ kSLCE k → H ∈ kBLCE k :=
    fun ⟨s, _, h⟩ => ⟨s, h⟩
  by_cases hvalid : ∀ c ∈ φ, c.length = 3
  · by_cases hempty : φ.length = 0
    · have hnil : φ = [] := List.eq_nil_of_length_eq_zero hempty
      rw [blceReduction_of_empty k hvalid hempty]
      have hsat : φ ∈ ExactThreeSAT := ⟨hvalid, fun _ => true, by simp [hnil, CNF.eval]⟩
      have hS := blceYesInst_mem_kSLCE hk
      exact ⟨⟨fun _ => hsat, fun _ => hS⟩, ⟨fun _ => hsat, fun _ => ⟨_, hS.choose_spec.2⟩⟩⟩
    · rw [blceReduction_of_valid_nonempty k hvalid hempty]
      dsimp only
      let ψ := CNF.compact φ
      let n := φ.vars.length
      let m := φ.length
      have hψ_len : ψ.length = m := CNF.length_compact φ
      have hψ_cl3 : ∀ c ∈ ψ, c.length = 3 := by
        intro c hc
        have hmap := CNF.map_length_compact φ
        have hmem : c.length ∈ ψ.map List.length := List.mem_map_of_mem hc
        rw [hmap] at hmem
        obtain ⟨c₀, hc₀, hlen⟩ := List.mem_map.mp hmem
        exact hlen.symm.trans (hvalid c₀ hc₀)
      have hψ_var_lt : ∀ j < m, ∀ p < 3, ((ψ.getD j []).getD p (0, true)).1 < n := by
        intro j hj p hp
        have hjm : j < ψ.length := by omega
        have hcj : ψ[j].length = 3 := hψ_cl3 _ (List.getElem_mem hjm)
        rw [List.getD_eq_getElem ψ [] hjm, List.getD_eq_getElem _ _ (by omega)]
        apply CNF.mem_vars_compact_lt φ
        simp only [CNF.vars, List.mem_map, List.mem_flatten]
        exact ⟨_, ⟨ψ[j], List.getElem_mem hjm, List.getElem_mem (by omega)⟩, rfl⟩
      have hmem_Exact : φ ∈ ExactThreeSAT ↔ ψ.Satisfiable :=
        ⟨fun ⟨_, h⟩ => (CNF.satisfiable_compact φ).mpr h,
         fun h => ⟨hvalid, (CNF.satisfiable_compact φ).mp h⟩⟩
      obtain ⟨hSC, hNT, hloopless, hback⟩ := blceDigraph_props_and_back hk hvalid hempty
      have hfwd := blce_forward hk hψ_len hψ_cl3 hψ_var_lt hSC hNT hloopless
      rw [hmem_Exact]
      exact ⟨⟨fun h => hback (himp h), hfwd⟩, ⟨hback, fun h => himp (hfwd h)⟩⟩
  · rw [blceReduction_of_not_valid k hvalid]
    have hnoB := blceNoInst_not_mem_kBLCE hk
    exact ⟨⟨fun h => absurd (himp h) hnoB, fun ⟨h, _⟩ => absurd h hvalid⟩,
      ⟨fun h => absurd h hnoB, fun ⟨h, _⟩ => absurd h hvalid⟩⟩

/-- **Lemma (`lem:NP_hard_2`)**: `2-BLCE` and `2-SLCE` are NP-hard. -/
theorem lemma_NP_hard_2 : NPHard encDigraph (kBLCE 2) ∧ NPHard encDigraph (kSLCE 2) :=
  ⟨ExactThreeSAT_npHard.trans ⟨blceReduction 2, computableInPolyTime_blceReduction 2,
      fun φ => ((mem_kSLCE_and_kBLCE_blceReduction_iff le_rfl φ).2).symm⟩,
   ExactThreeSAT_npHard.trans ⟨blceReduction 2, computableInPolyTime_blceReduction 2,
      fun φ => ((mem_kSLCE_and_kBLCE_blceReduction_iff le_rfl φ).1).symm⟩⟩

/-- **Lemma (`lem:k-BLCE_hard`)**: for every `k ≥ 2`, `k-BLCE` and `k-SLCE` are NP-hard. -/
theorem lemma_k_BLCE_hard {k : ℕ} (hk : 2 ≤ k) :
    NPHard encDigraph (kBLCE k) ∧ NPHard encDigraph (kSLCE k) :=
  ⟨ExactThreeSAT_npHard.trans ⟨blceReduction k, computableInPolyTime_blceReduction k,
      fun φ => ((mem_kSLCE_and_kBLCE_blceReduction_iff hk φ).2).symm⟩,
   ExactThreeSAT_npHard.trans ⟨blceReduction k, computableInPolyTime_blceReduction k,
      fun φ => ((mem_kSLCE_and_kBLCE_blceReduction_iff hk φ).1).symm⟩⟩

/-- **Theorem (`thm:NP_c`)**: `BLCE` and `SLCE` are NP-complete, and for every `k ≥ 2`, `k-BLCE`
and `k-SLCE` are NP-complete. -/
theorem thm_NP_c :
    NPComplete (encPair encDigraph encNat) BLCE ∧
    NPComplete (encPair encDigraph encNat) SLCE ∧
    ∀ k : ℕ, 2 ≤ k → NPComplete encDigraph (kBLCE k) ∧ NPComplete encDigraph (kSLCE k) := by
  have hBLCE_hard : NPHard (encPair encDigraph encNat) BLCE :=
    ExactThreeSAT_npHard.trans ⟨fun φ => (blceReduction 2 φ, 2),
      (computableInPolyTime_blceReduction 2).prod (const 2),
      fun φ => by
        have h := (mem_kSLCE_and_kBLCE_blceReduction_iff le_rfl φ).2
        rw [mem_BLCE_iff]
        exact ⟨fun hx => ⟨le_rfl, h.mpr hx⟩, fun ⟨_, hx⟩ => h.mp hx⟩⟩
  have hSLCE_hard : NPHard (encPair encDigraph encNat) SLCE :=
    ExactThreeSAT_npHard.trans ⟨fun φ => (blceReduction 2 φ, 2),
      (computableInPolyTime_blceReduction 2).prod (const 2),
      fun φ => by
        have h := (mem_kSLCE_and_kBLCE_blceReduction_iff le_rfl φ).1
        rw [mem_SLCE_iff]
        exact ⟨fun hx => ⟨le_rfl, h.mpr hx⟩, fun ⟨_, hx⟩ => h.mp hx⟩⟩
  exact ⟨⟨lemma_NP.2.1, hBLCE_hard⟩, ⟨lemma_NP.2.2.1, hSLCE_hard⟩,
    fun k hk => ⟨⟨lemma_NP.2.2.2.2.1 k, (lemma_k_BLCE_hard hk).1⟩,
      ⟨lemma_NP.2.2.2.2.2 k, (lemma_k_BLCE_hard hk).2⟩⟩⟩

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate joint witness showing the hypotheses of `prop_klab`, `prop_solution`,
`thm_impl`, `lemma_plce`, and `mem_kSLCE_and_kBLCE_blceReduction_iff` are jointly inhabited
on a strongly connected non-trivial digraph (`Fin 4` directed 4-cycle) and non-empty 3-CNF. -/
theorem witness_joint_nonvacuity :
    (blceYesInst 3 ∈ kSLCE 3) ∧
    (blceYesInst 3 ∈ kBLCE 3) ∧
    ([[(0, true), (1, false), (2, true)]] ∈ ExactThreeSAT) ∧
    (blceReduction 3 [[(0, true), (1, false), (2, true)]] ∈ kSLCE 3) := by
  have hyes : blceYesInst 3 ∈ kSLCE 3 := blceYesInst_mem_kSLCE (by omega)
  have hsat : [[(0, true), (1, false), (2, true)]] ∈ ExactThreeSAT :=
    ⟨fun c hc => by rw [List.mem_singleton.mp hc]; rfl, fun _ => true, by decide⟩
  exact ⟨hyes, ⟨hyes.choose, hyes.choose_spec.2⟩, hsat,
    ((mem_kSLCE_and_kBLCE_blceReduction_iff (by omega) _).1).mpr hsat⟩

end Papers.arxiv_2203_11361
