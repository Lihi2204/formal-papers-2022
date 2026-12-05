module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14032.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases

/-!
# Separated Subsequences and Binary $\delta$-Sequence Properties (`arXiv:2202.14032v2`)

Formalizes Section 2.2 (separated subsequences in sequences with the unique maximum property)
and the fundamental properties of binary vector $\delta$-sequences used in Section 3:

* `length_lt_two_pow_numDistinctValues` — any sequence of length `n` with `HasUniqueMax`
  satisfies `n < 2 ^ numDistinctValues a`.
* `containsSeparatedPattern_of_hasUniqueMax` — Lemma `lem:spread_or_all`: if `a` has the
  unique maximum property and `‖a‖ < n ^ (1 / (k + 1))`, then `a` contains every permutation
  `σ : Equiv.Perm (Fin k)` as a separated subsequence.
* `delta_symm`, `testBit_delta_lt`, `delta_trans_eq_max`, `delta_endpoints_eq_max`,
  `delta_zero_last_eq_max`, and `deltaSeq_hasUniqueMax` — Properties `(1)` and `(2)` of
  $\delta$-sequences of strictly increasing binary vectors in `Fin (2 ^ m)`.
* `claim_correspEdge` — Claim `CorrespEdge`: any max-induced subsequence of a $\delta$-sequence
  is realized as the $\delta$-sequence of a subsequence of the underlying vectors.
* `separated_delta_corresp` — any separated subsequence of a $\delta$-sequence of length `k`
  is realized by `2 * k` vectors with matching consecutive-pair $\delta$-values.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### Part A: Separated Subsequences in Unique-Maximum Sequences -/

/-- A contiguous subinterval of a sequence with `HasUniqueMax` also satisfies `HasUniqueMax`. -/
private lemma hasUniqueMax_subinterval {n off len : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (hU : HasUniqueMax a) (hlen : off + len ≤ n) :
    HasUniqueMax (fun i : Fin len => a ⟨off + i.val, by omega⟩) := by
  rw [hasUniqueMax_iff] at hU ⊢
  intro l r hlr
  let l' : Fin n := ⟨off + l.val, by omega⟩
  let r' : Fin n := ⟨off + r.val, by omega⟩
  have hlr' : l' ≤ r' := by
    simp only [Fin.le_def, l', r']
    have := Fin.le_def.mp hlr
    omega
  obtain ⟨m', ⟨hlm', hmr', hmax'⟩, huniq'⟩ := hU l' r' hlr'
  have hlm_val : off + l.val ≤ m'.val := Fin.le_def.mp hlm'
  have hmr_val : m'.val ≤ off + r.val := Fin.le_def.mp hmr'
  let m : Fin len := ⟨m'.val - off, by omega⟩
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Fin.le_def, m]; omega
  · simp only [Fin.le_def, m]; omega
  · intro j hlj hjr
    have hlj_val : l.val ≤ j.val := Fin.le_def.mp hlj
    have hjr_val : j.val ≤ r.val := Fin.le_def.mp hjr
    have hm_eq : (⟨off + m.val, by omega⟩ : Fin n) = m' := by
      ext; simp only [m]; omega
    rw [hm_eq]
    exact hmax' ⟨off + j.val, by omega⟩ (by simp only [Fin.le_def, l']; omega)
      (by simp only [Fin.le_def, r']; omega)
  · intro y ⟨hly, hyr, hymax⟩
    have hly_val : l.val ≤ y.val := Fin.le_def.mp hly
    have hyr_val : y.val ≤ r.val := Fin.le_def.mp hyr
    have hy_eq : (⟨off + y.val, by omega⟩ : Fin n) = m' := by
      apply huniq'
      refine ⟨by simp only [Fin.le_def, l']; omega,
        by simp only [Fin.le_def, r']; omega, ?_⟩
      intro j hlj hjr
      have hlj_val : off + l.val ≤ j.val := Fin.le_def.mp hlj
      have hjr_val : j.val ≤ off + r.val := Fin.le_def.mp hjr
      have hj_eq : (⟨off + (j.val - off), by omega⟩ : Fin n) = j := by
        ext; simp; omega
      have h := hymax ⟨j.val - off, by omega⟩
        (by simp only [Fin.le_def]; omega) (by simp only [Fin.le_def]; omega)
      simpa only [hj_eq] using h
    ext
    have hval : off + y.val = m'.val := congrArg Fin.val hy_eq
    simp only [m]
    omega

/-- Any sequence `a : Fin n → α` with the unique maximum property satisfies
`n < 2 ^ numDistinctValues a`. -/
theorem length_lt_two_pow_numDistinctValues {n : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (hU : HasUniqueMax a) :
    n < 2 ^ numDistinctValues a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.two_pow_pos _
    · have hU' := (hasUniqueMax_iff.mp hU) ⟨0, hn⟩ ⟨n - 1, by omega⟩
        (by simp [Fin.le_def])
      obtain ⟨m, ⟨_, _, hmax⟩, huniq⟩ := hU'
      have hlt_of_ne : ∀ j : Fin n, j ≠ m → a j < a m := by
        intro j hjm
        have hle : a j ≤ a m :=
          hmax j (by simp [Fin.le_def]) (by simp only [Fin.le_def]; omega)
        rcases eq_or_lt_of_le hle with heq | hlt
        · exfalso
          apply hjm
          apply huniq j
          refine ⟨by simp [Fin.le_def], by simp only [Fin.le_def]; omega, ?_⟩
          intro i _ _
          rw [heq]
          exact hmax i (by simp [Fin.le_def]) (by simp only [Fin.le_def]; omega)
        · exact hlt
      let aL : Fin m.val → α := fun i => a ⟨0 + i.val, by omega⟩
      let aR : Fin (n - 1 - m.val) → α := fun i => a ⟨m.val + 1 + i.val, by omega⟩
      have hUL : HasUniqueMax aL := hasUniqueMax_subinterval hU (by omega)
      have hUR : HasUniqueMax aR := hasUniqueMax_subinterval hU (by omega)
      have hm_mem : a m ∈ Finset.univ.image a :=
        Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
      have hM_pos : 1 ≤ numDistinctValues a := by
        rw [numDistinctValues_def]
        exact Finset.card_pos.mpr ⟨a m, hm_mem⟩
      have hsubL : Finset.univ.image aL ⊆ (Finset.univ.image a).erase (a m) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, -, rfl⟩ := hx
        rw [Finset.mem_erase]
        refine ⟨ne_of_lt (hlt_of_ne ⟨0 + i.val, by omega⟩ ?_),
          Finset.mem_image.mpr ⟨⟨0 + i.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
        intro heq
        have := congrArg Fin.val heq
        simp only at this
        omega
      have hsubR : Finset.univ.image aR ⊆ (Finset.univ.image a).erase (a m) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, -, rfl⟩ := hx
        rw [Finset.mem_erase]
        refine ⟨ne_of_lt (hlt_of_ne ⟨m.val + 1 + i.val, by omega⟩ ?_),
          Finset.mem_image.mpr ⟨⟨m.val + 1 + i.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
        intro heq
        have := congrArg Fin.val heq
        simp only at this
        omega
      have hcardL : numDistinctValues aL ≤ numDistinctValues a - 1 := by
        rw [numDistinctValues_def, numDistinctValues_def]
        calc (Finset.univ.image aL).card
            ≤ ((Finset.univ.image a).erase (a m)).card := Finset.card_le_card hsubL
          _ = (Finset.univ.image a).card - 1 := Finset.card_erase_of_mem hm_mem
      have hcardR : numDistinctValues aR ≤ numDistinctValues a - 1 := by
        rw [numDistinctValues_def, numDistinctValues_def]
        calc (Finset.univ.image aR).card
            ≤ ((Finset.univ.image a).erase (a m)).card := Finset.card_le_card hsubR
          _ = (Finset.univ.image a).card - 1 := Finset.card_erase_of_mem hm_mem
      have hL : m.val < 2 ^ (numDistinctValues a - 1) :=
        lt_of_lt_of_le (ih m.val m.isLt aL hUL) (Nat.pow_le_pow_right (by norm_num) hcardL)
      have hR : n - 1 - m.val < 2 ^ (numDistinctValues a - 1) :=
        lt_of_lt_of_le (ih (n - 1 - m.val) (by omega) aR hUR)
          (Nat.pow_le_pow_right (by norm_num) hcardR)
      have hpow : 2 ^ numDistinctValues a = 2 ^ (numDistinctValues a - 1) * 2 := by
        conv_lhs => rw [show numDistinctValues a = (numDistinctValues a - 1) + 1 by omega]
        rw [pow_succ]
      omega

/-- Any constant subsequence of a sequence with `HasUniqueMax` is separated. -/
private lemma isSeparated_of_const_of_hasUniqueMax {n m : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (hU : HasUniqueMax a) {idx : Fin m ↪o Fin n} {c : α}
    (hc : ∀ r : Fin m, a (idx r) = c) :
    IsSeparated idx := by
  rw [isSeparated_iff]
  intro j hj
  have hlt : (idx j).val < (idx ⟨j.val + 1, hj⟩).val :=
    Fin.lt_def.mp (idx.strictMono (by simp [Fin.lt_def]))
  by_contra hnot
  have heq : (idx ⟨j.val + 1, hj⟩).val = (idx j).val + 1 := by omega
  obtain ⟨u, _, huniq⟩ := (hasUniqueMax_iff.mp hU) (idx j) (idx ⟨j.val + 1, hj⟩)
    (le_of_lt (idx.strictMono (by simp [Fin.lt_def])))
  have hmax_all : ∀ x : Fin n, idx j ≤ x → x ≤ idx ⟨j.val + 1, hj⟩ → a x ≤ c := by
    intro x h1 h2
    have h1' : (idx j).val ≤ x.val := Fin.le_def.mp h1
    have h2' : x.val ≤ (idx ⟨j.val + 1, hj⟩).val := Fin.le_def.mp h2
    have hcases : x = idx j ∨ x = idx ⟨j.val + 1, hj⟩ := by
      rcases (by omega : x.val = (idx j).val ∨ x.val = (idx ⟨j.val + 1, hj⟩).val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hcases with rfl | rfl
    · rw [hc j]
    · rw [hc ⟨j.val + 1, hj⟩]
  have hu1 : idx j = u :=
    huniq (idx j) ⟨le_rfl, le_of_lt (idx.strictMono (by simp [Fin.lt_def])),
      fun x h1 h2 => by rw [hc j]; exact hmax_all x h1 h2⟩
  have hu2 : idx ⟨j.val + 1, hj⟩ = u :=
    huniq (idx ⟨j.val + 1, hj⟩) ⟨le_of_lt (idx.strictMono (by simp [Fin.lt_def])), le_rfl,
      fun x h1 h2 => by rw [hc ⟨j.val + 1, hj⟩]; exact hmax_all x h1 h2⟩
  have := congrArg Fin.val (hu1.trans hu2.symm)
  omega

/-- A function `f : Fin n → α` is strictly monotone if it strictly increases at every adjacent
step `i → i + 1`. -/
private lemma fin_strictMono_of_lt_succ {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (h : ∀ (i : Fin n) (hi : i.val + 1 < n), f i < f ⟨i.val + 1, hi⟩) :
    StrictMono f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
  induction d generalizing b with
  | zero =>
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hb]; exact h a (by omega)
  | succ d ih =>
    have hmid : a.val + d + 1 < n := by omega
    have h1 : f a < f ⟨a.val + d + 1, hmid⟩ :=
      ih (by simp only [Fin.lt_def]; omega) (by dsimp)
    have h2 := h ⟨a.val + d + 1, hmid⟩ (by dsimp; omega)
    have hb : (⟨a.val + d + 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    rw [hb] at h2
    exact lt_trans h1 h2

/-- Pigeonhole principle for constant subsequences into a finite target set `S`. -/
private lemma exists_const_subseq_pigeonhole {m : ℕ} {α : Type*}
    (f : Fin m → α) (S : Finset α) (hm : 0 < m) (hmem : ∀ i : Fin m, f i ∈ S) :
    ∃ (v : α) (t : ℕ) (emb : Fin t ↪o Fin m),
      v ∈ S ∧ (∀ r : Fin t, f (emb r) = v) ∧ m ≤ S.card * t := by
  classical
  have hSne : S.Nonempty := ⟨f ⟨0, hm⟩, hmem ⟨0, hm⟩⟩
  obtain ⟨v, hvS, hvmax⟩ :=
    Finset.exists_max_image S (fun x => (Finset.univ.filter fun i : Fin m => f i = x).card) hSne
  let F : Finset (Fin m) := Finset.univ.filter fun i : Fin m => f i = v
  refine ⟨v, F.card, F.orderEmbOfFin rfl, hvS, ?_, ?_⟩
  · intro r
    have hr := Finset.orderEmbOfFin_mem F rfl r
    exact (Finset.mem_filter.mp hr).2
  · have hsum : m = ∑ x ∈ S, (Finset.univ.filter fun i : Fin m => f i = x).card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin m)))
        (t := S) (fun i _ => hmem i)
      simpa using h
    calc m = ∑ x ∈ S, (Finset.univ.filter fun i : Fin m => f i = x).card := hsum
      _ ≤ ∑ _x ∈ S, F.card := Finset.sum_le_sum fun x hx => hvmax x hx
      _ = S.card * F.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Closed form for `∑ r : Fin k, (k - r.val) = k * (k + 1) / 2`. -/
private lemma sum_sub_fin (k : ℕ) :
    ∑ r : Fin k, (k - r.val) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]
    have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    obtain ⟨q, hq⟩ := heven
    have hq1 : k * (k + 1) / 2 = q := by omega
    have hq2 : (k + 1) * (k + 1 + 1) = 2 * (k + 1 + q) := by
      calc (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
        _ = 2 * (k + 1) + (q + q) := by rw [hq]
        _ = 2 * (k + 1 + q) := by ring
    omega

/-- Numerical lower bounds on `M` deduced from `M ^ (k + 1) < n < 2 ^ M` and `1 ≤ k`. -/
private lemma numDistinctValues_bounds {n k M : ℕ} (hk : 1 ≤ k) (hM1 : 1 ≤ M)
    (hpow : M ^ (k + 1) < n) (hn2 : n < 2 ^ M) :
    5 ≤ M ∧ k + 1 < M ∧ (k ≤ 4 → k * (k + 1) / 2 ≤ M) := by
  have hMlt : M ^ (k + 1) < 2 ^ M := lt_trans hpow hn2
  have hM5 : 5 ≤ M := by
    by_contra hlt
    have hM2 : M ^ 2 ≤ M ^ (k + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have hsq : M ^ 2 < 2 ^ M := lt_of_le_of_lt hM2 hMlt
    interval_cases M
    · norm_num at hpow hn2; omega
    · norm_num at hsq
    · norm_num at hsq
    · norm_num at hsq
  have hkM : k + 1 < M := by
    by_contra hle
    push Not at hle
    have h1 : 2 ^ M ≤ M ^ M := Nat.pow_le_pow_left (by omega) M
    have h2 : M ^ M ≤ M ^ (k + 1) := Nat.pow_le_pow_right (by omega) hle
    omega
  have hsmall : k ≤ 4 → k * (k + 1) / 2 ≤ M := by
    intro hk4
    interval_cases k
    · omega
    · omega
    · by_contra hlt
      interval_cases M; norm_num at hMlt
    · by_contra hlt
      interval_cases M <;> norm_num at hMlt
  exact ⟨hM5, hkM, hsmall⟩

/-- An inductively constructed family of `t` constant separated subsequences of `a` with
strictly increasing values, downward interlacing, and controlled lengths. -/
private structure InterlacedPrefix {n : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (k M t : ℕ) where
  A : Fin t → Σ m : ℕ, Fin m ↪o Fin n
  val : Fin t → α
  val_mem : ∀ i : Fin t, val i ∈ Finset.univ.image a
  val_strictMono : StrictMono val
  const : ∀ (i : Fin t) (r : Fin (A i).1), a ((A i).2 r) = val i
  size_gt : ∀ i : Fin t, M ^ (k - i.val) < (A i).1
  recurrence : ∀ (i : ℕ) (hi : i + 1 < t),
    (A ⟨i, by omega⟩).1 - 1 ≤ (M - (i + 1)) * (A ⟨i + 1, hi⟩).1
  interlace : ∀ (i : ℕ) (hi : i + 1 < t) (p q : Fin (A ⟨i + 1, hi⟩).1),
    p < q → ∃ r : Fin (A ⟨i, by omega⟩).1,
      (A ⟨i + 1, hi⟩).2 p < (A ⟨i, by omega⟩).2 r ∧
      (A ⟨i, by omega⟩).2 r < (A ⟨i + 1, hi⟩).2 q

/-- Base case (`t = 1`) of the interlaced constant-subsequence construction. -/
private noncomputable def interlacedBase {n k : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (hpow : (numDistinctValues a) ^ (k + 1) < n) :
    InterlacedPrefix a k (numDistinctValues a) 1 := by
  let M := numDistinctValues a
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hpow
  have hex := exists_const_subseq_pigeonhole a (Finset.univ.image a) hn
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let v0 := Classical.choose hex
  have hv0_spec := Classical.choose_spec hex
  let m0 := Classical.choose hv0_spec
  have hm0_spec := Classical.choose_spec hv0_spec
  let emb0 := Classical.choose hm0_spec
  have hemb0_spec := Classical.choose_spec hm0_spec
  refine
    { A := fun _ => ⟨m0, emb0⟩
      val := fun _ => v0
      val_mem := fun _ => hemb0_spec.1
      val_strictMono := fun i j hij => by omega
      const := fun _ r => hemb0_spec.2.1 r
      size_gt := fun i => by
        have hi0 : i.val = 0 := by omega
        rw [hi0, Nat.sub_zero]
        have hle : n ≤ M * m0 := by
          rw [show M = (Finset.univ.image a).card from numDistinctValues_def a]
          exact hemb0_spec.2.2
        have hlt : M * M ^ k < M * m0 := by
          calc M * M ^ k = M ^ (k + 1) := by rw [pow_succ']
            _ < n := hpow
            _ ≤ M * m0 := hle
        exact Nat.lt_of_mul_lt_mul_left hlt
      recurrence := fun i hi => by omega
      interlace := fun i hi => by omega }

/-- Inductive step (`t → t + 1`) of the interlaced constant-subsequence construction. -/
private noncomputable def interlacedStep {n k t : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (hU : HasUniqueMax a)
    (ht1 : 1 ≤ t) (htk : t < k) (hM5 : 5 ≤ numDistinctValues a)
    (hkM : k + 1 < numDistinctValues a)
    (sys : InterlacedPrefix a k (numDistinctValues a) t) :
    InterlacedPrefix a k (numDistinctValues a) (t + 1) := by
  let M := numDistinctValues a
  let last : Fin t := ⟨t - 1, by omega⟩
  let mLast := (sys.A last).1
  let embLast := (sys.A last).2
  let vLast := sys.val last
  have hmLast_gt : M ^ (k - (t - 1)) < mLast := sys.size_gt last
  have hmid_pos : 0 < mLast - 1 := by
    have h2 : 2 ≤ k - (t - 1) := by omega
    have hsq : 25 ≤ M ^ (k - (t - 1)) := by
      calc 25 = 5 ^ 2 := by norm_num
        _ ≤ M ^ 2 := Nat.pow_le_pow_left hM5 2
        _ ≤ M ^ (k - (t - 1)) := Nat.pow_le_pow_right (by omega) h2
    omega
  have hex_mid : ∀ r : Fin (mLast - 1),
      ∃ u : Fin n,
        embLast ⟨r.val, by omega⟩ < u ∧ u < embLast ⟨r.val + 1, by omega⟩ ∧ vLast < a u := by
    intro r
    let lo := embLast ⟨r.val, by omega⟩
    let hi := embLast ⟨r.val + 1, by omega⟩
    have hlohi : lo < hi := embLast.strictMono (by simp [Fin.lt_def])
    obtain ⟨u, ⟨hlou, huhi, humax⟩, huniq⟩ := (hasUniqueMax_iff.mp hU) lo hi (le_of_lt hlohi)
    have halo : a lo = vLast := sys.const last ⟨r.val, by omega⟩
    have hahi : a hi = vLast := sys.const last ⟨r.val + 1, by omega⟩
    have hle : vLast ≤ a u := halo ▸ humax lo le_rfl (le_of_lt hlohi)
    have hne_val : vLast ≠ a u := by
      intro heq
      have hlo_eq : lo = u := huniq lo ⟨le_rfl, le_of_lt hlohi,
        fun j h1 h2 => by rw [halo, heq]; exact humax j h1 h2⟩
      have hhi_eq : hi = u := huniq hi ⟨le_of_lt hlohi, le_rfl,
        fun j h1 h2 => by rw [hahi, heq]; exact humax j h1 h2⟩
      exact ne_of_lt hlohi (hlo_eq.trans hhi_eq.symm)
    have hlt_val : vLast < a u := lt_of_le_of_ne hle hne_val
    have hlo_ne : lo ≠ u := fun h => by subst h; exact ne_of_lt hlt_val halo.symm
    have hhi_ne : hi ≠ u := fun h => by subst h; exact ne_of_lt hlt_val hahi.symm
    exact ⟨u, lt_of_le_of_ne hlou hlo_ne, lt_of_le_of_ne huhi hhi_ne.symm, hlt_val⟩
  let mid : Fin (mLast - 1) → Fin n := fun r => Classical.choose (hex_mid r)
  have hmid_spec : ∀ r : Fin (mLast - 1),
      embLast ⟨r.val, by omega⟩ < mid r ∧
      mid r < embLast ⟨r.val + 1, by omega⟩ ∧
      vLast < a (mid r) := fun r => Classical.choose_spec (hex_mid r)
  have hmid_strict : StrictMono mid := by
    intro r₁ r₂ hr
    have h1 : mid r₁ < embLast ⟨r₁.val + 1, by omega⟩ := (hmid_spec r₁).2.1
    have h2 : embLast ⟨r₁.val + 1, by omega⟩ ≤ embLast ⟨r₂.val, by omega⟩ :=
      embLast.monotone (by simp only [Fin.le_def]; have := Fin.lt_def.mp hr; omega)
    have h3 : embLast ⟨r₂.val, by omega⟩ < mid r₂ := (hmid_spec r₂).1
    exact lt_trans (lt_of_lt_of_le h1 h2) h3
  let midEmb : Fin (mLast - 1) ↪o Fin n := OrderEmbedding.ofStrictMono mid hmid_strict
  let Snext : Finset α := (Finset.univ.image a).filter fun x => vLast < x
  have hSnext_card : Snext.card ≤ M - t := by
    let prevVals : Finset α := Finset.univ.image sys.val
    have hdisj : Disjoint Snext prevVals := by
      rw [Finset.disjoint_left]
      intro x hxS hxP
      have hgt : vLast < x := (Finset.mem_filter.mp hxS).2
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
      have hjle : j ≤ last := by
        simp only [Fin.le_def, last]; omega
      have hle : sys.val j ≤ vLast := sys.val_strictMono.monotone hjle
      exact not_lt_of_ge hle hgt
    have hsub : Snext ∪ prevVals ⊆ Finset.univ.image a := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxP
      · exact (Finset.mem_filter.mp hxS).1
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
        exact sys.val_mem j
    have hcard_prev : prevVals.card = t := by
      rw [Finset.card_image_of_injective _ sys.val_strictMono.injective, Finset.card_fin]
    have hcard_union : Snext.card + t ≤ M := by
      rw [← hcard_prev, ← Finset.card_union_of_disjoint hdisj]
      simpa [M, numDistinctValues_def] using Finset.card_le_card hsub
    omega
  have hpig := exists_const_subseq_pigeonhole (fun r => a (mid r)) Snext hmid_pos
    (fun r => Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨mid r, Finset.mem_univ _, rfl⟩, (hmid_spec r).2.2⟩)
  let vNew := Classical.choose hpig
  have hvNew_spec := Classical.choose_spec hpig
  let mNew := Classical.choose hvNew_spec
  have hmNew_spec := Classical.choose_spec hvNew_spec
  let sub := Classical.choose hmNew_spec
  have hsub_spec := Classical.choose_spec hmNew_spec
  let embNew : Fin mNew ↪o Fin n := sub.trans midEmb
  have hrec_new : mLast - 1 ≤ (M - t) * mNew :=
    le_trans hsub_spec.2.2 (Nat.mul_le_mul_right mNew hSnext_card)
  have hmNew_gt : M ^ (k - t) < mNew := by
    have hpow_le : M ^ (k - (t - 1)) ≤ mLast - 1 := by omega
    have hpow_split : M ^ (k - (t - 1)) = M * M ^ (k - t) := by
      have hsub_eq : k - (t - 1) = (k - t) + 1 := by omega
      rw [hsub_eq, pow_succ']
    by_contra hle
    push Not at hle
    have h1 : (M - t) * mNew ≤ (M - t) * M ^ (k - t) := Nat.mul_le_mul_left _ hle
    have h2 : (M - t) * M ^ (k - t) < M * M ^ (k - t) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    omega
  have hinter_new : ∀ (p q : Fin mNew), p < q →
      ∃ r : Fin (sys.A last).1,
        embNew p < (sys.A last).2 r ∧ (sys.A last).2 r < embNew q := by
    intro p q hpq
    have hsub_lt : (sub p).val < (sub q).val := Fin.lt_def.mp (sub.strictMono hpq)
    let r : Fin mLast := ⟨(sub p).val + 1, by omega⟩
    refine ⟨r, ?_, ?_⟩
    · exact (hmid_spec (sub p)).2.1
    · have hle : embLast r ≤ embLast ⟨(sub q).val, by omega⟩ :=
        embLast.monotone (by simp only [Fin.le_def, r]; omega)
      exact lt_of_le_of_lt hle (hmid_spec (sub q)).1
  let A' : Fin (t + 1) → Sigma (fun m => Fin m ↪o Fin n) :=
    fun i => if hi : i.val < t then sys.A ⟨i.val, hi⟩ else ⟨mNew, embNew⟩
  let val' : Fin (t + 1) → α :=
    fun i => if hi : i.val < t then sys.val ⟨i.val, hi⟩ else vNew
  have hA_lt : ∀ (i : Fin (t + 1)) (hi : i.val < t), A' i = sys.A ⟨i.val, hi⟩ :=
    fun i hi => by simp only [A', hi, ↓reduceDIte]
  have hA_ge : ∀ (i : Fin (t + 1)) (hi : ¬ i.val < t), A' i = ⟨mNew, embNew⟩ :=
    fun i hi => by simp only [A', hi, ↓reduceDIte]
  have hval_lt : ∀ (i : Fin (t + 1)) (hi : i.val < t), val' i = sys.val ⟨i.val, hi⟩ :=
    fun i hi => by simp only [val', hi, ↓reduceDIte]
  have hval_ge : ∀ (i : Fin (t + 1)) (hi : ¬ i.val < t), val' i = vNew :=
    fun i hi => by simp only [val', hi, ↓reduceDIte]
  refine
    { A := A'
      val := val'
      val_mem := fun i => by
        by_cases hi : i.val < t
        · rw [hval_lt i hi]; exact sys.val_mem ⟨i.val, hi⟩
        · rw [hval_ge i hi]; exact (Finset.mem_filter.mp hsub_spec.1).1
      val_strictMono := fun i j hij => by
        have hij_val : i.val < j.val := Fin.lt_def.mp hij
        by_cases hj : j.val < t
        · have hi : i.val < t := by omega
          rw [hval_lt i hi, hval_lt j hj]
          exact sys.val_strictMono (by simp [Fin.lt_def, hij_val])
        · have hi : i.val < t := by omega
          rw [hval_lt i hi, hval_ge j hj]
          have hle : sys.val ⟨i.val, hi⟩ ≤ vLast :=
            sys.val_strictMono.monotone (by simp only [Fin.le_def, last]; omega)
          exact lt_of_le_of_lt hle (Finset.mem_filter.mp hsub_spec.1).2
      const := fun i => by
        by_cases hi : i.val < t
        · rw [hA_lt i hi, hval_lt i hi]
          exact fun r => sys.const ⟨i.val, hi⟩ r
        · rw [hA_ge i hi, hval_ge i hi]
          exact fun r => hsub_spec.2.1 r
      size_gt := fun i => by
        by_cases hi : i.val < t
        · rw [hA_lt i hi]; exact sys.size_gt ⟨i.val, hi⟩
        · rw [hA_ge i hi]
          have hit : i.val = t := by omega
          rw [hit]
          exact hmNew_gt
      recurrence := fun i hi => by
        by_cases hit : i + 1 < t
        · have hi' : i < t := by omega
          rw [hA_lt ⟨i, by omega⟩ hi', hA_lt ⟨i + 1, by omega⟩ hit]
          exact sys.recurrence i hit
        · have hit_eq : i + 1 = t := by omega
          have hi' : i < t := by omega
          have hi_last : (⟨i, hi'⟩ : Fin t) = last := by
            ext; simp only [last]; omega
          rw [hA_lt ⟨i, by omega⟩ hi', hA_ge ⟨i + 1, by omega⟩ hit]
          rw [hi_last, hit_eq]
          exact hrec_new
      interlace := fun i hi => by
        by_cases h1 : i + 1 < t
        · have h2 : i < t := by omega
          rw [hA_lt ⟨i + 1, by omega⟩ h1, hA_lt ⟨i, by omega⟩ h2]
          exact sys.interlace i h1
        · have h2 : i < t := by omega
          have hi_last : (⟨i, h2⟩ : Fin t) = last := by
            ext; simp only [last]; omega
          rw [hA_ge ⟨i + 1, by omega⟩ h1, hA_lt ⟨i, by omega⟩ h2, hi_last]
          exact hinter_new }

/-- Existence of a full `k`-level interlaced system of constant separated subsequences. -/
private lemma exists_interlacedPrefix {n k : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (hU : HasUniqueMax a) (hk : 1 ≤ k)
    (hpow : (numDistinctValues a) ^ (k + 1) < n)
    (hM5 : 5 ≤ numDistinctValues a) (hkM : k + 1 < numDistinctValues a) :
    Nonempty (InterlacedPrefix a k (numDistinctValues a) k) := by
  suffices ∀ t : ℕ, 1 ≤ t → t ≤ k → Nonempty (InterlacedPrefix a k (numDistinctValues a) t) from
    this k hk le_rfl
  intro t ht1 htk
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht1 with h | h
    · have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨interlacedBase a hpow⟩
    · obtain ⟨sys⟩ := ih (by omega) (by omega)
      exact ⟨interlacedStep hU (by omega) (by omega) hM5 hkM sys⟩

/-- Lower bound on the length of the top level `A_{k - 1}` of an interlaced system:
`k * (k + 1) / 2 ≤ (sys.A ⟨k - 1, _⟩).1`. -/
private lemma top_level_size_ge {n k M : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (hk : 1 ≤ k) (hM5 : 5 ≤ M) (hkM : k + 1 < M)
    (hsmall : k ≤ 4 → k * (k + 1) / 2 ≤ M)
    (sys : InterlacedPrefix a k M k) :
    k * (k + 1) / 2 ≤ (sys.A ⟨k - 1, by omega⟩).1 := by
  by_cases hk4 : k ≤ 4
  · have htop : M < (sys.A ⟨k - 1, by omega⟩).1 := by
      have h := sys.size_gt ⟨k - 1, by omega⟩
      have hsub : k - (k - 1) = 1 := by omega
      simpa [hsub] using h
    exact le_trans (hsmall hk4) (le_of_lt htop)
  · have hk5 : 5 ≤ k := by omega
    have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
        (sys.A ⟨i, by omega⟩).1 ≤ (M - i) * (sys.A ⟨i + 1, hi⟩).1 := by
      intro i hi
      have hrec := sys.recurrence i hi
      have hgt : M ^ (k - i) < (sys.A ⟨i, by omega⟩).1 := sys.size_gt ⟨i, by omega⟩
      have hMle : M ≤ (sys.A ⟨i, by omega⟩).1 := by
        have h1 : M ^ 1 ≤ M ^ (k - i) := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [pow_one] at h1
        omega
      have hpos : 0 < M - (i + 1) := by omega
      have hmul : (M - (i + 1)) * (sys.A ⟨i, by omega⟩).1 ≤
          (M - (i + 1)) * ((M - i) * (sys.A ⟨i + 1, hi⟩).1) := by
        have h1 : (M - i) * ((sys.A ⟨i, by omega⟩).1 - 1) ≤
            (M - i) * ((M - (i + 1)) * (sys.A ⟨i + 1, hi⟩).1) :=
          Nat.mul_le_mul_left (M - i) hrec
        have h2 : (M - (i + 1)) * (sys.A ⟨i, by omega⟩).1 ≤
            (M - i) * ((sys.A ⟨i, by omega⟩).1 - 1) := by
          zify [show i + 1 ≤ M by omega, show i ≤ M by omega,
            show 1 ≤ (sys.A ⟨i, by omega⟩).1 by omega]
          nlinarith
        calc (M - (i + 1)) * (sys.A ⟨i, by omega⟩).1
            ≤ (M - i) * ((sys.A ⟨i, by omega⟩).1 - 1) := h2
          _ ≤ (M - i) * ((M - (i + 1)) * (sys.A ⟨i + 1, hi⟩).1) := h1
          _ = (M - (i + 1)) * ((M - i) * (sys.A ⟨i + 1, hi⟩).1) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hprod_nat : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k),
        M ^ k ≤ (M - 1) * (∏ r ∈ Finset.Ico 1 i, (M - r)) * (sys.A ⟨i, hik⟩).1 := by
      intro i hi1 hik
      induction i with
      | zero => omega
      | succ i ih =>
        rcases eq_or_lt_of_le hi1 with h | h
        · have hi0 : i = 0 := by omega
          subst hi0
          simp only [Finset.Ico_self, Finset.prod_empty, mul_one, zero_add]
          have h0 : M ^ k < (sys.A ⟨0, by omega⟩).1 := by
            simpa using sys.size_gt ⟨0, by omega⟩
          have hrec0 := sys.recurrence 0 (by omega)
          simp only [zero_add] at hrec0
          omega
        · have hprev := ih (by omega) (by omega)
          have hst := hstep i hik
          calc M ^ k
              ≤ (M - 1) * (∏ r ∈ Finset.Ico 1 i, (M - r)) * (sys.A ⟨i, by omega⟩).1 := hprev
            _ ≤ (M - 1) * (∏ r ∈ Finset.Ico 1 i, (M - r)) *
                ((M - i) * (sys.A ⟨i + 1, hik⟩).1) :=
                Nat.mul_le_mul_left _ hst
            _ = (M - 1) * ((∏ r ∈ Finset.Ico 1 i, (M - r)) * (M - i)) *
                (sys.A ⟨i + 1, hik⟩).1 := by ring
            _ = (M - 1) * (∏ r ∈ Finset.Ico 1 (i + 1), (M - r)) *
                (sys.A ⟨i + 1, hik⟩).1 := by
                rw [Finset.prod_Ico_succ_top (by omega)]
    have htop_nat := hprod_nat (k - 1) (by omega) (by omega)
    let mTop := (sys.A ⟨k - 1, by omega⟩).1
    have htop_real : (M : ℝ) ^ k ≤
        (M : ℝ) * (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ) := by
      have hcast : ((M ^ k : ℕ) : ℝ) ≤
          (((M - 1) * (∏ r ∈ Finset.Ico 1 (k - 1), (M - r)) * mTop : ℕ) : ℝ) :=
        Nat.cast_le.mpr htop_nat
      have hprod_cast :
          (((∏ r ∈ Finset.Ico 1 (k - 1), (M - r)) : ℕ) : ℝ) =
          ∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ)) := by
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro r hr
        rw [Finset.mem_Ico] at hr
        exact Nat.cast_sub (by omega)
      have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact Nat.cast_le.mpr (Nat.sub_le M 1)
      have hprod_nonneg : 0 ≤ ∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ)) := by
        apply Finset.prod_nonneg
        intro r hr
        rw [Finset.mem_Ico] at hr
        have : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hprod_cast] at hcast
      have hmul_le : ((M - 1 : ℕ) : ℝ) *
          (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ) ≤
          (M : ℝ) * (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ) := by
        have hnn : 0 ≤ (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ) :=
          mul_nonneg hprod_nonneg (Nat.cast_nonneg _)
        nlinarith
      exact le_trans hcast hmul_le
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_div : (M : ℝ) ^ (k - 1) ≤
        (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ) := by
      have hsplit : (M : ℝ) ^ k = (M : ℝ) * (M : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ']
      rw [hsplit, mul_assoc] at htop_real
      exact le_of_mul_le_mul_left htop_real hMpos
    let A : ℝ := ∑ r ∈ Finset.Ico 1 (k - 1), (r : ℝ)
    have hprod_exp :
        (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) / (M : ℝ) ^ (k - 2) ≤
        Real.exp (-A / (M : ℝ)) := by
      have hcard : (Finset.Ico 1 (k - 1)).card = k - 2 := by
        rw [Nat.card_Ico]; omega
      have hden : (M : ℝ) ^ (k - 2) = ∏ _r ∈ Finset.Ico 1 (k - 1), (M : ℝ) := by
        rw [Finset.prod_const, hcard]
      rw [hden, ← Finset.prod_div_distrib]
      calc ∏ r ∈ Finset.Ico 1 (k - 1), (((M : ℝ) - (r : ℝ)) / (M : ℝ))
          ≤ ∏ r ∈ Finset.Ico 1 (k - 1), Real.exp (-(r : ℝ) / (M : ℝ)) := by
            apply Finset.prod_le_prod₀
            · intro r hr
              rw [Finset.mem_Ico] at hr
              apply div_nonneg _ (le_of_lt hMpos)
              have : (r : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
              linarith
            · intro r _
              have heq : ((M : ℝ) - (r : ℝ)) / (M : ℝ) = -(r : ℝ) / (M : ℝ) + 1 := by
                field_simp
                ring
              rw [heq]
              exact Real.add_one_le_exp _
        _ = Real.exp (∑ r ∈ Finset.Ico 1 (k - 1), (-(r : ℝ) / (M : ℝ))) := by
            rw [Real.exp_sum]
        _ = Real.exp (-A / (M : ℝ)) := by
            congr 1
            simp only [A, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have hprod_mul_exp :
        (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * Real.exp (A / (M : ℝ)) ≤
        (M : ℝ) ^ (k - 2) := by
      have h1 := mul_le_mul_of_nonneg_right hprod_exp
        (mul_nonneg (pow_nonneg (le_of_lt hMpos) (k - 2)) (le_of_lt (Real.exp_pos (A / (M : ℝ)))))
      have hpow_ne : (M : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hMpos)
      have hL : ((∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) / (M : ℝ) ^ (k - 2)) *
          ((M : ℝ) ^ (k - 2) * Real.exp (A / (M : ℝ))) =
          (∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * Real.exp (A / (M : ℝ)) := by
        field_simp [hpow_ne]
      have hR : Real.exp (-A / (M : ℝ)) * ((M : ℝ) ^ (k - 2) * Real.exp (A / (M : ℝ))) =
          (M : ℝ) ^ (k - 2) := by
        calc Real.exp (-A / (M : ℝ)) * ((M : ℝ) ^ (k - 2) * Real.exp (A / (M : ℝ)))
            = (M : ℝ) ^ (k - 2) * (Real.exp (-A / (M : ℝ)) * Real.exp (A / (M : ℝ))) := by ring
          _ = (M : ℝ) ^ (k - 2) * Real.exp (-A / (M : ℝ) + A / (M : ℝ)) := by
              rw [← Real.exp_add]
          _ = (M : ℝ) ^ (k - 2) := by
              rw [neg_div, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have hmTop_exp : (M : ℝ) * Real.exp (A / (M : ℝ)) ≤ (mTop : ℝ) := by
      have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (k - 2) := pow_pos hMpos (k - 2)
      have hpow_split : (M : ℝ) ^ (k - 1) = (M : ℝ) ^ (k - 2) * (M : ℝ) := by
        conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
        rw [pow_succ]
      have h1 : (M : ℝ) ^ (k - 2) * ((M : ℝ) * Real.exp (A / (M : ℝ))) ≤
          (M : ℝ) ^ (k - 2) * (mTop : ℝ) := by
        calc (M : ℝ) ^ (k - 2) * ((M : ℝ) * Real.exp (A / (M : ℝ)))
            = (M : ℝ) ^ (k - 1) * Real.exp (A / (M : ℝ)) := by rw [hpow_split]; ring
          _ ≤ ((∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) * (mTop : ℝ)) *
              Real.exp (A / (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_div (le_of_lt (Real.exp_pos _))
          _ = ((∏ r ∈ Finset.Ico 1 (k - 1), ((M : ℝ) - (r : ℝ))) *
              Real.exp (A / (M : ℝ))) * (mTop : ℝ) := by ring
          _ ≤ (M : ℝ) ^ (k - 2) * (mTop : ℝ) :=
              mul_le_mul_of_nonneg_right hprod_mul_exp (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left h1 hpow_pos
    have hexp_A : Real.exp 1 * A ≤ (M : ℝ) * Real.exp (A / (M : ℝ)) := by
      have h1 : A / (M : ℝ) ≤ Real.exp (A / (M : ℝ) - 1) := by
        linarith [Real.add_one_le_exp (A / (M : ℝ) - 1)]
      rw [Real.exp_sub] at h1
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (le_of_lt hMpos) (le_of_lt (Real.exp_pos 1)))
      have hL : (M : ℝ) * Real.exp 1 * (A / (M : ℝ)) = Real.exp 1 * A := by
        field_simp [ne_of_gt hMpos]
      have hR : (M : ℝ) * Real.exp 1 * (Real.exp (A / (M : ℝ)) / Real.exp 1) =
          (M : ℝ) * Real.exp (A / (M : ℝ)) := by
        field_simp [ne_of_gt (Real.exp_pos 1)]
      linarith
    have hA_val : A = ((k : ℝ) - 2) * ((k : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ r ∈ Finset.Ico 1 (k - 1), r = (k - 2) * (k - 1) := by
        have hsum_range : ∑ r ∈ Finset.range (k - 1), r = (k - 1) * (k - 2) / 2 := by
          have := Finset.sum_range_id (k - 1)
          simpa [show k - 1 - 1 = k - 2 by omega] using this
        have hIco_eq : ∑ r ∈ Finset.Ico 1 (k - 1), r = ∑ r ∈ Finset.range (k - 1), r := by
          rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k - 1)]
          simp
        rw [hIco_eq, hsum_range]
        have hev : Even ((k - 2) * (k - 1)) := by
          simpa [show k - 2 + 1 = k - 1 by omega] using Nat.even_mul_succ_self (k - 2)
        obtain ⟨q, hq⟩ := hev
        have hcomm : (k - 1) * (k - 2) = (k - 2) * (k - 1) := Nat.mul_comm _ _
        omega
      have hcast : (2 : ℝ) * A = ((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        have h := congrArg (Nat.cast (R := ℝ)) hnat
        simp only [A, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h ⊢
        exact h
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
      push_cast at hcast
      linarith
    have hfinal_real : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (mTop : ℝ) := by
      have hdiv_le : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        have h2 : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := Nat.mul_div_le _ 2
        have hcast : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
          exact_mod_cast h2
        linarith
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hk_real : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
      have hA_nonneg : 0 ≤ A := by rw [hA_val]; nlinarith
      have hquad : (k : ℝ) * ((k : ℝ) + 1) / 2 ≤ Real.exp 1 * A := by
        rw [hA_val]
        nlinarith [sq_nonneg ((k : ℝ) - 5)]
      exact le_trans hdiv_le (le_trans hquad (le_trans hexp_A hmTop_exp))
    exact Nat.cast_le.mp hfinal_real

/-- Downward interlacing extraction: given `d + 1` strictly increasing indices at level `r + d`,
there is an index at level `r` lying between the first and last of them. -/
private lemma extract_from_interlaced {n k M : ℕ} {α : Type*} [LinearOrder α]
    {a : Fin n → α} (sys : InterlacedPrefix a k M k) :
    ∀ (d r : ℕ) (hrd : r + d < k) (f : Fin (d + 1) ↪o Fin (sys.A ⟨r + d, hrd⟩).1),
      ∃ idx : Fin (sys.A ⟨r, by omega⟩).1,
        (sys.A ⟨r + d, hrd⟩).2 (f ⟨0, by omega⟩) ≤ (sys.A ⟨r, by omega⟩).2 idx ∧
        (sys.A ⟨r, by omega⟩).2 idx ≤ (sys.A ⟨r + d, hrd⟩).2 (f ⟨d, by omega⟩) := by
  intro d
  induction d with
  | zero =>
    intro r hrd f
    exact ⟨f ⟨0, by omega⟩, le_rfl, le_rfl⟩
  | succ d ih =>
    intro r hrd f
    have hex_g : ∀ t : Fin (d + 1),
        ∃ u : Fin (sys.A ⟨r + d, by omega⟩).1,
          (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t.val, by omega⟩) <
            (sys.A ⟨r + d, by omega⟩).2 u ∧
          (sys.A ⟨r + d, by omega⟩).2 u <
            (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t.val + 1, by omega⟩) := fun t =>
      sys.interlace (r + d) hrd (f ⟨t.val, by omega⟩) (f ⟨t.val + 1, by omega⟩)
        (f.strictMono (by simp [Fin.lt_def]))
    let g : Fin (d + 1) → Fin (sys.A ⟨r + d, by omega⟩).1 := fun t => Classical.choose (hex_g t)
    have hg_spec : ∀ t : Fin (d + 1),
        (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t.val, by omega⟩) < (sys.A ⟨r + d, by omega⟩).2 (g t) ∧
        (sys.A ⟨r + d, by omega⟩).2 (g t) <
          (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t.val + 1, by omega⟩) :=
      fun t => Classical.choose_spec (hex_g t)
    have hg_strict : StrictMono g := by
      intro t₁ t₂ ht
      have h1 : (sys.A ⟨r + d, by omega⟩).2 (g t₁) <
          (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t₁.val + 1, by omega⟩) := (hg_spec t₁).2
      have h2 : (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t₁.val + 1, by omega⟩) ≤
          (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t₂.val, by omega⟩) :=
        (sys.A ⟨r + d + 1, hrd⟩).2.monotone
          (f.monotone (by simp only [Fin.le_def]; have := Fin.lt_def.mp ht; omega))
      have h3 : (sys.A ⟨r + d + 1, hrd⟩).2 (f ⟨t₂.val, by omega⟩) <
          (sys.A ⟨r + d, by omega⟩).2 (g t₂) := (hg_spec t₂).1
      exact ((sys.A ⟨r + d, by omega⟩).2.lt_iff_lt).mp (lt_trans (lt_of_lt_of_le h1 h2) h3)
    obtain ⟨idx, hlo, hhi⟩ := ih r (by omega) (OrderEmbedding.ofStrictMono g hg_strict)
    refine ⟨idx, ?_, ?_⟩
    · exact le_trans (le_of_lt (hg_spec ⟨0, by omega⟩).1) hlo
    · exact le_trans hhi (le_of_lt (hg_spec ⟨d, by omega⟩).2)

/-- Lemma `lem:spread_or_all`: If `a : Fin n → α` has the unique maximum property and
`numDistinctValues a < n ^ (1 / (k + 1))`, then `a` contains every permutation
`σ : Equiv.Perm (Fin k)` as a separated subsequence. -/
theorem containsSeparatedPattern_of_hasUniqueMax {n k : ℕ} {α : Type*} [LinearOrder α]
    (a : Fin n → α) (hU : HasUniqueMax a)
    (hdist : (numDistinctValues a : ℝ) < (n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)))
    (σ : Equiv.Perm (Fin k)) :
    ContainsSeparatedPattern a σ := by
  rw [containsSeparatedPattern_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨OrderEmbedding.ofStrictMono (fun i : Fin 0 => Fin.elim0 i)
      (fun i => Fin.elim0 i), ?_, ?_⟩
    · rw [isSeparated_iff]; intro j; exact Fin.elim0 j
    · rw [isOrderIsomorphic_def]; intro i; exact Fin.elim0 i
  · let M := numDistinctValues a
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hne : ((1 : ℝ) / ((k : ℝ) + 1)) ≠ 0 := by positivity
      rw [Nat.cast_zero, Real.zero_rpow hne] at hdist
      linarith [Nat.cast_nonneg (α := ℝ) M]
    have hM1 : 1 ≤ M := by
      rw [show M = numDistinctValues a from rfl, numDistinctValues_def]
      exact Finset.card_pos.mpr ⟨a ⟨0, hn_pos⟩,
        Finset.mem_image.mpr ⟨⟨0, hn_pos⟩, Finset.mem_univ _, rfl⟩⟩
    have hpow : M ^ (k + 1) < n := by
      have hlt_pow : ((M : ℝ)) ^ (k + 1) < ((n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) :=
        pow_lt_pow_left₀ hdist (Nat.cast_nonneg M) (by omega)
      have hrhs : ((n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        have hmul : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
          push_cast
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        rw [hmul, Real.rpow_one]
      rw [hrhs] at hlt_pow
      exact_mod_cast hlt_pow
    have hn2 : n < 2 ^ M := length_lt_two_pow_numDistinctValues a hU
    obtain ⟨hM5, hkM, hsmall⟩ := numDistinctValues_bounds hk hM1 hpow hn2
    obtain ⟨sys⟩ := exists_interlacedPrefix a hU hk hpow hM5 hkM
    let topIdx : Fin k := ⟨k - 1, by omega⟩
    let mTop := (sys.A topIdx).1
    have htop_le : k * (k + 1) / 2 ≤ mTop :=
      top_level_size_ge hk hM5 hkM hsmall sys
    let u : Fin mTop ↪o Fin n := (sys.A topIdx).2
    have hu_sep : IsSeparated u :=
      isSeparated_of_const_of_hasUniqueMax hU (sys.const topIdx)
    let len : Fin k → ℕ := fun j => k - (σ j).val
    have hlen_pos : ∀ j : Fin k, 1 ≤ len j := fun j => by
      have := (σ j).isLt; simp only [len]; omega
    let off : Fin k → ℕ :=
      fun j => ∑ t ∈ Finset.univ.filter (fun t : Fin k => t < j), len t
    have hsum_all : ∑ t : Fin k, len t = k * (k + 1) / 2 := by
      change ∑ t : Fin k, (k - (σ t).val) = k * (k + 1) / 2
      rw [Equiv.sum_comp σ (fun r : Fin k => k - r.val)]
      exact sum_sub_fin k
    have hoff_bound : ∀ j : Fin k, off j + len j ≤ mTop := by
      intro j
      have hj_not : j ∉ Finset.univ.filter (fun t : Fin k => t < j) := by simp
      have hle : off j + len j ≤ ∑ t : Fin k, len t := by
        have h1 : off j + len j =
            ∑ t ∈ insert j (Finset.univ.filter (fun t : Fin k => t < j)), len t := by
          rw [Finset.sum_insert hj_not, add_comm]
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have hex_s : ∀ j : Fin k,
        ∃ idx : Fin (sys.A (σ j)).1,
          u ⟨off j, by have := hoff_bound j; have := hlen_pos j; omega⟩ ≤
            (sys.A (σ j)).2 idx ∧
          (sys.A (σ j)).2 idx ≤
            u ⟨off j + (len j - 1), by have := hoff_bound j; have := hlen_pos j; omega⟩ := by
      intro j
      let r : ℕ := (σ j).val
      let d : ℕ := len j - 1
      have hrd : r + d = k - 1 := by
        have := (σ j).isLt
        simp only [r, d, len]
        omega
      have hrd_lt : r + d < k := by omega
      have hd1 : d + 1 = len j := by
        have := hlen_pos j
        simp only [d]
        omega
      have htop_eq : (⟨r + d, hrd_lt⟩ : Fin k) = topIdx := by ext; exact hrd
      let blk : Fin (d + 1) ↪o Fin (sys.A ⟨r + d, hrd_lt⟩).1 :=
        OrderEmbedding.ofStrictMono
          (fun t => ⟨off j + t.val, by
            rw [htop_eq]; have := hoff_bound j; have := t.isLt; omega⟩)
          (fun t₁ t₂ ht => by
            simp only [Fin.lt_def] at ht ⊢; omega)
      obtain ⟨idx, hlo, hhi⟩ := extract_from_interlaced sys d r hrd_lt blk
      have hσ_eq : (⟨r, by omega⟩ : Fin k) = σ j := by ext; rfl
      have hcast_eq : ∀ {a b : Fin k} (hab : a = b) (x : Fin (sys.A a).1) (y : Fin (sys.A b).1),
          x.val = y.val → (sys.A a).2 x = (sys.A b).2 y := by
        rintro a _ rfl x y hxy
        exact congrArg (sys.A a).2 (Fin.ext hxy)
      have hcast_subst : ∀ {a b : Fin k} (hab : a = b) (x : Fin (sys.A a).1),
          (sys.A b).2 (hab ▸ x) = (sys.A a).2 x := by
        rintro a _ rfl x; rfl
      refine ⟨hσ_eq ▸ idx, ?_, ?_⟩
      · rw [hcast_subst hσ_eq idx]
        have h0 : (sys.A ⟨r + d, hrd_lt⟩).2 (blk ⟨0, by omega⟩) =
            u ⟨off j, by have := hoff_bound j; have := hlen_pos j; omega⟩ :=
          hcast_eq htop_eq _ _ (Nat.add_zero _)
        rw [← h0]; exact hlo
      · rw [hcast_subst hσ_eq idx]
        have hd_eq : (sys.A ⟨r + d, hrd_lt⟩).2 (blk ⟨d, by omega⟩) =
            u ⟨off j + (len j - 1), by have := hoff_bound j; have := hlen_pos j; omega⟩ :=
          hcast_eq htop_eq _ _ rfl
        rw [← hd_eq]; exact hhi
    let s : Fin k → Fin n := fun j => (sys.A (σ j)).2 (Classical.choose (hex_s j))
    have hs_bounds : ∀ j : Fin k,
        u ⟨off j, by have := hoff_bound j; have := hlen_pos j; omega⟩ ≤ s j ∧
        s j ≤ u ⟨off j + (len j - 1), by have := hoff_bound j; have := hlen_pos j; omega⟩ :=
      fun j => Classical.choose_spec (hex_s j)
    have hs_step : ∀ (j : Fin k) (hj : j.val + 1 < k),
        (s j).val + 1 < (s ⟨j.val + 1, hj⟩).val := by
      intro j hj
      let j' : Fin k := ⟨j.val + 1, hj⟩
      have hfilt : Finset.univ.filter (fun t : Fin k => t < j') =
          insert j (Finset.univ.filter (fun t : Fin k => t < j)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, j']
        omega
      have hj_not : j ∉ Finset.univ.filter (fun t : Fin k => t < j) := by simp
      have hoff_succ : off j' = off j + len j := by
        simp only [off, hfilt, Finset.sum_insert hj_not]
        ring
      have hlen_j := hlen_pos j
      have hlen_j' := hlen_pos j'
      have hbound_j := hoff_bound j
      have hbound_j' := hoff_bound j'
      have h1 : (s j).val ≤ (u ⟨off j + (len j - 1), by omega⟩).val :=
        Fin.le_def.mp (hs_bounds j).2
      have h2 : (u ⟨off j', by omega⟩).val ≤ (s j').val :=
        Fin.le_def.mp (hs_bounds j').1
      have h3 := (isSeparated_iff.mp hu_sep) ⟨off j + (len j - 1), by omega⟩ (by dsimp; omega)
      have hidx_eq :
          (⟨off j + (len j - 1) + 1, by omega⟩ : Fin mTop) =
          ⟨off j', by omega⟩ := by
        ext; simp only [hoff_succ]; omega
      rw [hidx_eq] at h3
      change (s j).val + 1 < (s j').val
      omega
    have hs_strict : StrictMono s := by
      apply fin_strictMono_of_lt_succ
      intro j hj
      exact Fin.lt_def.mpr (Nat.lt_of_succ_lt (hs_step j hj))
    let sEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono s hs_strict
    refine ⟨sEmb, ?_, ?_⟩
    · rw [isSeparated_iff]
      intro j hj
      exact hs_step j hj
    · rw [isOrderIsomorphic_def]
      intro j₁ j₂
      have hval1 : a (sEmb j₁) = sys.val (σ j₁) := sys.const (σ j₁) _
      have hval2 : a (sEmb j₂) = sys.val (σ j₂) := sys.const (σ j₂) _
      simp only [Function.comp_apply, hval1, hval2]
      exact sys.val_strictMono.lt_iff_lt

/-! ### Part B: Binary Vector $\delta$-Sequence Properties -/

/-- Symmetry of `delta`: `delta v w h = delta w v h.symm`. -/
lemma delta_symm {m : ℕ} (v w : Fin (2 ^ m)) (h : v ≠ w) :
    delta v w h = delta w v h.symm := by
  ext
  simp only [delta_val, Nat.xor_comm]

/-- Helper: `x.testBit d` is determined by `(x / 2 ^ d) % 2`. -/
private lemma div_two_pow_mod_two_of_testBit {x d : ℕ} :
    x.testBit d = true ↔ (x / 2 ^ d) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  simp

/-- Helper: decomposing `x % 2 ^ (d + 1)` at bit `d`. -/
private lemma mod_two_pow_succ (x d : ℕ) :
    x % 2 ^ (d + 1) = 2 ^ d * ((x / 2 ^ d) % 2) + x % 2 ^ d := by
  have h1 : x % (2 ^ d * 2) = x % 2 ^ d + 2 ^ d * ((x / 2 ^ d) % 2) :=
    Nat.mod_mul
  rw [pow_succ, h1, add_comm]

/-- For `v < w` in `Fin (2 ^ m)`, at bit `d = delta v w _`, `v` has bit `0`, `w` has bit `1`,
and all strictly higher bits of `v` and `w` agree. -/
theorem testBit_delta_lt {m : ℕ} {v w : Fin (2 ^ m)} (hvw : v < w) :
    v.val.testBit (delta v w (ne_of_lt hvw)).val = false ∧
    w.val.testBit (delta v w (ne_of_lt hvw)).val = true ∧
    ∀ b : ℕ, (delta v w (ne_of_lt hvw)).val < b → v.val.testBit b = w.val.testBit b := by
  let d := (delta v w (ne_of_lt hvw)).val
  have hd_eq : d = Nat.log 2 (v.val ^^^ w.val) := delta_val v w (ne_of_lt hvw)
  have hxor_ne : v.val ^^^ w.val ≠ 0 := by
    intro h0
    apply ne_of_lt hvw
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro b
    have hb : (v.val ^^^ w.val).testBit b = false := by rw [h0]; simp
    rw [Nat.testBit_xor] at hb
    cases hv : v.val.testBit b <;> cases hw : w.val.testBit b <;> simp_all
  have hlow : 2 ^ d ≤ v.val ^^^ w.val := by
    rw [hd_eq]; exact Nat.pow_log_le_self 2 hxor_ne
  have hhigh : v.val ^^^ w.val < 2 ^ (d + 1) := by
    rw [hd_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hag : ∀ b : ℕ, d < b → v.val.testBit b = w.val.testBit b := by
    intro b hb
    have hlt_b : v.val ^^^ w.val < 2 ^ b :=
      lt_of_lt_of_le hhigh (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hfalse : (v.val ^^^ w.val).testBit b = false := Nat.testBit_lt_two_pow hlt_b
    rw [Nat.testBit_xor] at hfalse
    cases hv : v.val.testBit b <;> cases hw : w.val.testBit b <;> simp_all
  have hdiff : v.val.testBit d ≠ w.val.testBit d := by
    have hdiv1 : (v.val ^^^ w.val) / 2 ^ d = 1 := by
      rw [pow_succ] at hhigh
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have htrue : (v.val ^^^ w.val).testBit d = true := by
      rw [div_two_pow_mod_two_of_testBit, hdiv1]
    rw [Nat.testBit_xor] at htrue
    cases hv : v.val.testBit d <;> cases hw : w.val.testBit d <;> simp_all
  have hdiv_eq : v.val / 2 ^ (d + 1) = w.val / 2 ^ (d + 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact hag (k + (d + 1)) (by omega)
  have hmod_lt : v.val % 2 ^ (d + 1) < w.val % 2 ^ (d + 1) := by
    have hv_decomp := Nat.div_add_mod v.val (2 ^ (d + 1))
    have hw_decomp := Nat.div_add_mod w.val (2 ^ (d + 1))
    have hlt_val : v.val < w.val := Fin.lt_def.mp hvw
    rw [hdiv_eq] at hv_decomp
    omega
  cases hv : v.val.testBit d with
  | false =>
    cases hw : w.val.testBit d with
    | false => exact absurd (hv.trans hw.symm) hdiff
    | true => exact ⟨rfl, rfl, hag⟩
  | true =>
    cases hw : w.val.testBit d with
    | true => exact absurd (hv.trans hw.symm) hdiff
    | false =>
      exfalso
      have hv1 : (v.val / 2 ^ d) % 2 = 1 := div_two_pow_mod_two_of_testBit.mp hv
      have hw0 : (w.val / 2 ^ d) % 2 = 0 := by
        have hne : (w.val / 2 ^ d) % 2 ≠ 1 := fun h => by
          have := div_two_pow_mod_two_of_testBit.mpr h
          rw [hw] at this
          exact Bool.false_ne_true this
        omega
      have hv_mod := mod_two_pow_succ v.val d
      have hw_mod := mod_two_pow_succ w.val d
      rw [hv1] at hv_mod
      rw [hw0] at hw_mod
      have hw_lt : w.val % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      omega

/-- Converse characterization of `delta`: if `v` and `w` differ at bit `d` and agree on all
strictly higher bits, then `delta v w h = d`. -/
private lemma delta_eq_of_testBit {m : ℕ} {v w : Fin (2 ^ m)} (h : v ≠ w) (d : Fin m)
    (hdiff : v.val.testBit d.val ≠ w.val.testBit d.val)
    (hag : ∀ b : ℕ, d.val < b → v.val.testBit b = w.val.testBit b) :
    delta v w h = d := by
  ext
  rw [delta_val]
  let x := v.val ^^^ w.val
  have hx_d : x.testBit d.val = true := by
    simp only [x, Nat.testBit_xor]
    cases hv : v.val.testBit d.val <;> cases hw : w.val.testBit d.val <;> simp_all
  have hx_ge : 2 ^ d.val ≤ x := by
    by_contra hlt
    push Not at hlt
    have hfalse := Nat.testBit_lt_two_pow hlt
    rw [hx_d] at hfalse
    exact Bool.false_ne_true hfalse.symm
  have hx_div0 : x / 2 ^ (d.val + 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
    simp only [x, Nat.testBit_xor, hag (k + (d.val + 1)) (by omega), Bool.xor_self]
  have hx_lt : x < 2 ^ (d.val + 1) := by
    have := Nat.div_add_mod x (2 ^ (d.val + 1))
    have hmod := Nat.mod_lt x (Nat.two_pow_pos (d.val + 1))
    rw [hx_div0, mul_zero, zero_add] at this
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨hx_ge, hx_lt⟩

/-- Property `(2)` for three vertices: if `u < v < w`, then
`delta u w = max (delta u v) (delta v w)` and `delta u v ≠ delta v w`. -/
theorem delta_trans_eq_max {m : ℕ} {u v w : Fin (2 ^ m)} (huv : u < v) (hvw : v < w) :
    delta u w (ne_of_lt (huv.trans hvw)) =
      max (delta u v (ne_of_lt huv)) (delta v w (ne_of_lt hvw)) ∧
    delta u v (ne_of_lt huv) ≠ delta v w (ne_of_lt hvw) := by
  obtain ⟨hu1, hv1, hag1⟩ := testBit_delta_lt huv
  obtain ⟨hv2, hw2, hag2⟩ := testBit_delta_lt hvw
  let d1 := delta u v (ne_of_lt huv)
  let d2 := delta v w (ne_of_lt hvw)
  have hne : d1 ≠ d2 := by
    intro heq
    have h1 : v.val.testBit d1.val = true := hv1
    have h2 : v.val.testBit d1.val = false := by rw [heq]; exact hv2
    rw [h1] at h2
    exact Bool.false_ne_true h2.symm
  refine ⟨?_, hne⟩
  apply delta_eq_of_testBit
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt)]
      have h1 : u.val.testBit d2.val = v.val.testBit d2.val := hag1 d2.val (Fin.lt_def.mp hlt)
      rw [h1, hv2, hw2]
      exact Bool.false_ne_true
    · rw [max_eq_left (le_of_lt hgt)]
      have h2 : v.val.testBit d1.val = w.val.testBit d1.val := hag2 d1.val (Fin.lt_def.mp hgt)
      rw [hu1, ← h2, hv1]
      exact Bool.false_ne_true
  · intro b hb
    have hb1 : d1.val < b := lt_of_le_of_lt (Fin.le_def.mp (le_max_left d1 d2)) hb
    have hb2 : d2.val < b := lt_of_le_of_lt (Fin.le_def.mp (le_max_right d1 d2)) hb
    exact (hag1 b hb1).trans (hag2 b hb2)

/-- Property `(2)`: for any strictly increasing `v : Fin (k + 1) ↪o Fin (2 ^ m)` and `i < j`,
`delta (v i) (v j)` equals the maximum of `deltaSeq v t` for `i ≤ t < j`. -/
theorem delta_endpoints_eq_max {m k : ℕ} (v : Fin (k + 1) ↪o Fin (2 ^ m))
    {i j : Fin (k + 1)} (hij : i < j) :
    delta (v i) (v j) (ne_of_lt (v.strictMono hij)) =
      (Finset.univ.filter fun t : Fin k => i.val ≤ t.val ∧ t.val < j.val).sup'
        ⟨⟨i.val, by have := Fin.lt_def.mp hij; omega⟩, by
          simp [Fin.lt_def.mp hij]⟩
        (deltaSeq v) := by
  have hdiff_pos : 0 < j.val - i.val := by
    have := Fin.lt_def.mp hij; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hdiff_pos
  induction d generalizing j with
  | zero =>
    have hj_eq : j.val = i.val + 1 := by omega
    have hfilt : (Finset.univ.filter fun t : Fin k => i.val ≤ t.val ∧ t.val < j.val) =
        {⟨i.val, by omega⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp only [hfilt, Finset.sup'_singleton, deltaSeq_apply]
    have hi_eq : (⟨i.val, by omega⟩ : Fin k).castSucc = i := by ext; rfl
    have hj_eq' : (⟨i.val, by omega⟩ : Fin k).succ = j := by ext; simpa using hj_eq.symm
    simp only [hi_eq, hj_eq']
  | succ d ih =>
    let mid : Fin (k + 1) := ⟨i.val + (d + 1), by omega⟩
    have himid : i < mid := by simp only [Fin.lt_def, mid]; omega
    have hmidj : mid < j := by simp only [Fin.lt_def, mid]; omega
    have hj_mid : j.val = mid.val + 1 := by simp only [mid]; omega
    have htrans := (delta_trans_eq_max (v.strictMono himid) (v.strictMono hmidj)).1
    have hih := ih himid (by simp only [mid]; omega) (by simp only [mid]; omega)
    let midk : Fin k := ⟨mid.val, by omega⟩
    have hmid_eq : delta (v mid) (v j) (ne_of_lt (v.strictMono hmidj)) = deltaSeq v midk := by
      rw [deltaSeq_apply]
      have h1 : midk.castSucc = mid := by ext; rfl
      have h2 : midk.succ = j := by ext; simpa [midk] using hj_mid.symm
      simp only [h1, h2]
    let Sprev : Finset (Fin k) :=
      Finset.univ.filter fun t : Fin k => i.val ≤ t.val ∧ t.val < mid.val
    have hSprev_ne : Sprev.Nonempty :=
      ⟨⟨i.val, by omega⟩, by
        simp only [Sprev, Finset.mem_filter, Finset.mem_univ, true_and, mid]; omega⟩
    have hfilt : (Finset.univ.filter fun t : Fin k => i.val ≤ t.val ∧ t.val < j.val) =
        insert midk Sprev := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sprev,
        Fin.ext_iff, midk]
      omega
    rw [htrans, hih, hmid_eq]
    simp only [hfilt, Finset.sup'_insert hSprev_ne]
    exact max_comm _ _

/-- Corollary of Property `(2)`: for `0 < k`, `delta (v 0) (v (Fin.last k))` is the global
maximum of `deltaSeq v`. -/
theorem delta_zero_last_eq_max {m k : ℕ} (hk : 0 < k) (v : Fin (k + 1) ↪o Fin (2 ^ m)) :
    delta (v 0) (v (Fin.last k))
      (ne_of_lt (v.strictMono (by simp [Fin.lt_def, hk]))) =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (deltaSeq v) := by
  have h := delta_endpoints_eq_max v (i := 0) (j := Fin.last k) (by simp [Fin.lt_def, hk])
  have hfilt : (Finset.univ.filter fun t : Fin k => (0 : Fin (k + 1)).val ≤ t.val ∧
      t.val < (Fin.last k).val) = Finset.univ := by
    ext t
    simp
  simpa only [hfilt] using h

/-- Property `(1)`: the $\delta$-sequence of any strictly increasing sequence of binary vectors
in `Fin (2 ^ m)` has the unique maximum property. -/
theorem deltaSeq_hasUniqueMax {m k : ℕ} (v : Fin (k + 1) ↪o Fin (2 ^ m)) :
    HasUniqueMax (deltaSeq v) := by
  rw [hasUniqueMax_iff]
  intro l r hlr
  let I : Finset (Fin k) := Finset.Icc l r
  have hIne : I.Nonempty := ⟨l, Finset.mem_Icc.mpr ⟨le_rfl, hlr⟩⟩
  obtain ⟨p, hpI, hpmax⟩ := Finset.exists_max_image I (deltaSeq v) hIne
  have hpl : l ≤ p := (Finset.mem_Icc.mp hpI).1
  have hpr : p ≤ r := (Finset.mem_Icc.mp hpI).2
  refine ⟨p, ⟨hpl, hpr, fun j hlj hjr => hpmax j (Finset.mem_Icc.mpr ⟨hlj, hjr⟩)⟩, ?_⟩
  intro q ⟨hql, hqr, hqmax⟩
  by_contra hqp
  have haux : ∀ x y : Fin k, l ≤ x → x < y → y ≤ r →
      (∀ j : Fin k, l ≤ j → j ≤ r → deltaSeq v j ≤ deltaSeq v x) →
      deltaSeq v x = deltaSeq v y → False := by
    intro x y hlx hxy hyr hxmax hxy_eq
    let d := deltaSeq v x
    have hx_bit : (v x.succ).val.testBit d.val = true := by
      have h := (testBit_delta_lt (v.strictMono (Fin.castSucc_lt_succ (i := x)))).2.1
      simpa only [d, deltaSeq_apply] using h
    have hy_bit : (v y.castSucc).val.testBit d.val = false := by
      have h := (testBit_delta_lt (v.strictMono (Fin.castSucc_lt_succ (i := y)))).1
      simpa only [d, hxy_eq, deltaSeq_apply] using h
    have hle_mid : x.succ ≤ y.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      have := Fin.lt_def.mp hxy
      omega
    rcases eq_or_lt_of_le hle_mid with heq | hlt
    · rw [heq] at hx_bit
      rw [hx_bit] at hy_bit
      exact Bool.false_ne_true hy_bit.symm
    · have hmid_le : delta (v x.succ) (v y.castSucc) (ne_of_lt (v.strictMono hlt)) ≤ d := by
        rw [delta_endpoints_eq_max v hlt]
        apply Finset.sup'_le
        intro t ht
        rw [Finset.mem_filter] at ht
        simp only [Fin.val_succ, Fin.val_castSucc] at ht
        exact hxmax t
          (by simp only [Fin.le_def]; have := Fin.le_def.mp hlx; omega)
          (by simp only [Fin.le_def]; have := Fin.le_def.mp hyr; omega)
      obtain ⟨hmid_x, _, hmid_ag⟩ := testBit_delta_lt (v.strictMono hlt)
      rcases eq_or_lt_of_le hmid_le with hdeq | hdlt
      · rw [hdeq] at hmid_x
        rw [hx_bit] at hmid_x
        exact Bool.false_ne_true hmid_x.symm
      · have hsame := hmid_ag d.val (Fin.lt_def.mp hdlt)
        rw [hx_bit, hy_bit] at hsame
        exact Bool.false_ne_true hsame.symm
  have hpq_eq : deltaSeq v p = deltaSeq v q :=
    le_antisymm (hqmax p hpl hpr) (hpmax q (Finset.mem_Icc.mpr ⟨hql, hqr⟩))
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · exact haux q p hql hlt hpr hqmax hpq_eq.symm
  · exact haux p q hpl hgt hqr (fun j hlj hjr => hpmax j (Finset.mem_Icc.mpr ⟨hlj, hjr⟩)) hpq_eq

/-- Claim `CorrespEdge`: if `idx : Fin k ↪o Fin l` is a max-induced subsequence of `deltaSeq v`,
then there is a strictly increasing subsequence `w : Fin (k + 1) ↪o Fin (2 ^ m)` of `v`
such that `deltaSeq w = deltaSeq v ∘ idx`. -/
theorem claim_correspEdge {m l k : ℕ} (v : Fin (l + 1) ↪o Fin (2 ^ m))
    (idx : Fin k ↪o Fin l) (hMI : IsMaxInduced (deltaSeq v) idx) :
    ∃ w : Fin (k + 1) ↪o Fin (2 ^ m),
      (∀ s : Fin (k + 1), ∃ r : Fin (l + 1), w s = v r) ∧
      deltaSeq w = deltaSeq v ∘ idx := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let w : Fin 1 ↪o Fin (2 ^ m) :=
      OrderEmbedding.ofStrictMono (fun _ => v 0) (fun a b hab => by omega)
    refine ⟨w, fun _ => ⟨0, rfl⟩, ?_⟩
    funext i
    exact Fin.elim0 i
  · let j : Fin (k + 1) → Fin (l + 1) := fun s =>
      if hs0 : s.val = 0 then (idx ⟨0, hk⟩).castSucc
      else if hsk : s.val = k then (idx ⟨k - 1, by omega⟩).succ
      else if deltaSeq v (idx ⟨s.val - 1, by omega⟩) < deltaSeq v (idx ⟨s.val, by omega⟩)
        then (idx ⟨s.val - 1, by omega⟩).succ
        else (idx ⟨s.val, by omega⟩).castSucc
    have hj_left : ∀ s : Fin k, (j s.castSucc).val ≤ (idx s).val := by
      intro s
      by_cases hs0 : s.val = 0
      · have hs_eq : s = ⟨0, hk⟩ := Fin.ext hs0
        simp only [j, Fin.val_castSucc, hs0, ↓reduceDIte]
        rw [hs_eq]
      · have hsk : s.val ≠ k := by omega
        simp only [j, Fin.val_castSucc, hs0, hsk, ↓reduceDIte]
        split_ifs
        · have hlt : (idx ⟨s.val - 1, by omega⟩).val < (idx s).val :=
            Fin.lt_def.mp (idx.strictMono (by simp only [Fin.lt_def]; omega))
          simp only [Fin.val_succ]
          omega
        · simp only [Fin.val_castSucc]
          exact le_rfl
    have hj_right : ∀ s : Fin k, (idx s).val + 1 ≤ (j s.succ).val := by
      intro s
      have hs0 : s.val + 1 ≠ 0 := by omega
      by_cases hsk : s.val + 1 = k
      · have hs_eq : s = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hk0 : k ≠ 0 := by omega
        simp only [j, Fin.val_succ, hsk, hk0, ↓reduceDIte]
        exact le_of_eq (congrArg (fun x => (idx x).val + 1) hs_eq)
      · simp only [j, Fin.val_succ, hs0, hsk, ↓reduceDIte]
        split_ifs
        · simp [Fin.val_succ]
        · have hlt : (idx s).val < (idx ⟨s.val + 1, by omega⟩).val :=
            Fin.lt_def.mp (idx.strictMono (by simp only [Fin.lt_def]; omega))
          simp only [Fin.val_castSucc]
          omega
    have hj_strict : StrictMono j := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro s
      have h1 := hj_left s
      have h2 := hj_right s
      exact Fin.lt_def.mpr (by omega)
    let jEmb : Fin (k + 1) ↪o Fin (l + 1) := OrderEmbedding.ofStrictMono j hj_strict
    let w : Fin (k + 1) ↪o Fin (2 ^ m) := jEmb.trans v
    refine ⟨w, fun s => ⟨j s, rfl⟩, ?_⟩
    funext s
    rw [Function.comp_apply, deltaSeq_apply]
    simp only [w, RelEmbedding.trans_apply, jEmb, OrderEmbedding.coe_ofStrictMono]
    have hlt_j : j s.castSucc < j s.succ := hj_strict Fin.castSucc_lt_succ
    rw [delta_endpoints_eq_max v hlt_j]
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht
      rw [Finset.mem_filter] at ht
      have ht_lo : (j s.castSucc).val ≤ t.val := ht.2.1
      have ht_hi : t.val < (j s.succ).val := ht.2.2
      rcases lt_trichotomy t (idx s) with hlt | rfl | hgt
      · have hs0 : s.val ≠ 0 := by
          intro h0
          have hs_eq : s = ⟨0, hk⟩ := Fin.ext h0
          have hj0 : (j s.castSucc).val = (idx s).val := by
            simp only [j, Fin.val_castSucc, h0, ↓reduceDIte]
            rw [hs_eq]
          have := Fin.lt_def.mp hlt
          omega
        have hsk : s.val ≠ k := by omega
        have hcond : deltaSeq v (idx ⟨s.val - 1, by omega⟩) < deltaSeq v (idx s) := by
          by_contra hnot
          have hj_eq : (j s.castSucc).val = (idx s).val := by
            simp only [j, Fin.val_castSucc, hs0, hsk, ↓reduceDIte, hnot, ↓reduceIte]
          have := Fin.lt_def.mp hlt
          omega
        have hj_eq : (j s.castSucc).val = (idx ⟨s.val - 1, by omega⟩).val + 1 := by
          simp only [j, Fin.val_castSucc, hs0, hsk, ↓reduceDIte, hcond, ↓reduceIte, Fin.val_succ]
        have hMI_s := (isMaxInduced_iff.mp hMI) ⟨s.val - 1, by omega⟩ (by dsimp; omega) t
          (by simp only [Fin.le_def]; omega)
          (by
            have hs_eq : (⟨s.val - 1 + 1, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
            rw [hs_eq]
            exact le_of_lt hlt)
        have hs_eq : (⟨s.val - 1 + 1, by omega⟩ : Fin k) = s := Fin.ext (by dsimp; omega)
        rw [hs_eq, max_eq_right (le_of_lt hcond)] at hMI_s
        exact hMI_s
      · exact le_rfl
      · have hs0 : s.val + 1 ≠ 0 := by omega
        have hsk : s.val + 1 ≠ k := by
          intro hk_eq
          have hs_eq : s = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hk0 : k ≠ 0 := by omega
          have hjk : (j s.succ).val = (idx s).val + 1 := by
            simp only [j, Fin.val_succ, hk_eq, hk0, ↓reduceDIte]
            exact congrArg (fun x => (idx x).val + 1) hs_eq.symm
          have := Fin.lt_def.mp hgt
          omega
        have hcond : ¬ (deltaSeq v (idx s) < deltaSeq v (idx ⟨s.val + 1, by omega⟩)) := by
          intro hlt_v
          have hlt_v' : deltaSeq v (idx ⟨s.val + 1 - 1, by omega⟩) <
              deltaSeq v (idx ⟨s.val + 1, by omega⟩) := by
            simpa only [show (⟨s.val + 1 - 1, by omega⟩ : Fin k) = s from
              Fin.ext (Nat.add_sub_cancel _ _)] using hlt_v
          have hj_eq : (j s.succ).val = (idx s).val + 1 := by
            simp only [j, Fin.val_succ, hs0, hsk, ↓reduceDIte, hlt_v', ↓reduceIte]
            simp
          have := Fin.lt_def.mp hgt
          omega
        have hcond' : ¬ (deltaSeq v (idx ⟨s.val + 1 - 1, by omega⟩) <
            deltaSeq v (idx ⟨s.val + 1, by omega⟩)) := by
          simpa only [show (⟨s.val + 1 - 1, by omega⟩ : Fin k) = s from
            Fin.ext (Nat.add_sub_cancel _ _)] using hcond
        have hj_eq : (j s.succ).val = (idx ⟨s.val + 1, by omega⟩).val := by
          simp only [j, Fin.val_succ, hs0, hsk, ↓reduceDIte, hcond', ↓reduceIte, Fin.val_castSucc]
        have hMI_s := (isMaxInduced_iff.mp hMI) s (by omega) t
          (le_of_lt hgt)
          (by simp only [Fin.le_def]; omega)
        have hle_v : deltaSeq v (idx ⟨s.val + 1, by omega⟩) ≤ deltaSeq v (idx s) :=
          not_lt.mp hcond
        rw [max_eq_left hle_v] at hMI_s
        exact hMI_s
    · have hmem : idx s ∈ Finset.univ.filter
          (fun t : Fin l => (j s.castSucc).val ≤ t.val ∧ t.val < (j s.succ).val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj_left s, by have := hj_right s; omega⟩
      exact Finset.le_sup' (deltaSeq v) hmem

/-- Separated $\delta$-correspondence: if `idx : Fin k ↪o Fin l` is a separated subsequence of
`deltaSeq v`, then there exist `2 * k` strictly increasing vertices `w` among `v` such that
the consecutive disjoint pairs `(w (2 * s), w (2 * s + 1))` realize `deltaSeq v (idx s)`. -/
theorem separated_delta_corresp {m l k : ℕ} (v : Fin (l + 1) ↪o Fin (2 ^ m))
    (idx : Fin k ↪o Fin l) (hSep : IsSeparated idx) :
    ∃ w : Fin (2 * k) ↪o Fin (2 ^ m),
      (∀ s : Fin (2 * k), ∃ r : Fin (l + 1), w s = v r) ∧
      ∀ s : Fin k,
        delta (w ⟨2 * s.val, by omega⟩) (w ⟨2 * s.val + 1, by omega⟩)
          (ne_of_lt (w.strictMono (Fin.lt_def.mpr (by dsimp; omega)))) =
          deltaSeq v (idx s) := by
  let j : Fin (2 * k) → Fin (l + 1) := fun i =>
    if i.val % 2 = 0 then (idx ⟨i.val / 2, by omega⟩).castSucc
    else (idx ⟨i.val / 2, by omega⟩).succ
  have hj_strict : StrictMono j := by
    apply fin_strictMono_of_lt_succ
    intro i hi
    by_cases heven : i.val % 2 = 0
    · have hodd : (i.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.val + 1) / 2 = i.val / 2 := by omega
      simp only [j, heven, hodd, ↓reduceIte, hdiv]
      exact Fin.castSucc_lt_succ
    · have hodd : (i.val + 1) % 2 = 0 := by omega
      have hdiv : (i.val + 1) / 2 = i.val / 2 + 1 := by omega
      simp only [j, heven, hodd, ↓reduceIte]
      have hsep := (isSeparated_iff.mp hSep) ⟨i.val / 2, by omega⟩ (by dsimp; omega)
      have hidx_eq : (⟨(i.val + 1) / 2, by omega⟩ : Fin k) = ⟨i.val / 2 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx_eq]
      exact Fin.lt_def.mpr hsep
  let jEmb : Fin (2 * k) ↪o Fin (l + 1) := OrderEmbedding.ofStrictMono j hj_strict
  let w : Fin (2 * k) ↪o Fin (2 ^ m) := jEmb.trans v
  refine ⟨w, fun s => ⟨j s, rfl⟩, fun s => ?_⟩
  have hj0 : j ⟨2 * s.val, by omega⟩ = (idx s).castSucc := by
    simp only [j, Nat.mul_mod_right, ↓reduceIte]
    have hdiv : 2 * s.val / 2 = s.val := by omega
    simp [hdiv]
  have hj1 : j ⟨2 * s.val + 1, by omega⟩ = (idx s).succ := by
    have hmod : (2 * s.val + 1) % 2 ≠ 0 := by omega
    simp only [j, hmod, ↓reduceIte]
    have hdiv : (2 * s.val + 1) / 2 = s.val := by omega
    simp [hdiv]
  simp only [w, RelEmbedding.trans_apply, jEmb, OrderEmbedding.coe_ofStrictMono,
    hj0, hj1, deltaSeq_apply]

end Papers.arxiv_2202_14032

end
