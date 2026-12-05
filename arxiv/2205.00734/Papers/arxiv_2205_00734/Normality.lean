module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00734.Defs
public import Papers.arxiv_2205_00734.LexWords
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normality of the Palindrome-Block Sequence `x = w₁ w̃₁ w₂ w̃₂ ⋯`

This module proves unconditionally under standard Lean axioms that the sequence
`targetSeq k hk` ($x = w_1 \widetilde{w}_1 w_2 \widetilde{w}_2 \cdots$) from Proposition
`pro:formal` of Olivier Carton and Sylvain Perifel, *Deterministic pushdown automata can compress
some normal sequences* (`arXiv:2205.00734`, `main.tex` lines 277–288) is normal over `Fin k` for
every integer `k ≥ 2`:

* `periodic_mod_card_bounds`: periodic residue counting for `(j / d) % p = c` on `0 ≤ j < m`.
* `abs_occurrences_take_lexWord_sub_le`: uniform discrepancy bound for arbitrary prefixes of `w_n`.
* `abs_occurrences_take_blockWord_sub_le`: uniform discrepancy bound for arbitrary prefixes of
  `w_n w̃_n`.
* `isNormal_targetSeq`: `IsNormal (targetSeq k (by omega))` for every `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Periodic Residue Counting and Geometric Sum Bound -/

private theorem periodic_mod_card_bounds {d p c m : ℕ} (hd : 0 < d) (hp : 0 < p) (hc : c < p) :
    (m / (d * p)) * d ≤ ((Finset.range m).filter (fun j ↦ (j / d) % p = c)).card ∧
    ((Finset.range m).filter (fun j ↦ (j / d) % p = c)).card ≤ (m / (d * p) + 1) * d := by
  set P := d * p
  have hP : 0 < P := Nat.mul_pos hd hp
  set q := m / P
  set S := (Finset.range m).filter (fun j ↦ (j / d) % p = c)
  constructor
  · -- Inject `Fin q × Fin d` into `S` via `(a, b) ↦ a * P + c * d + b`.
    let f : Fin q × Fin d → ℕ := fun ab ↦ ab.1.val * P + c * d + ab.2.val
    have hmaps : ∀ ab ∈ (Finset.univ : Finset (Fin q × Fin d)), f ab ∈ S := by
      rintro ⟨a, b⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : (a.val + 1) * P ≤ q * P := Nat.mul_le_mul_right P a.isLt
        have h2 : q * P ≤ m := Nat.div_mul_le_self m P
        have h3 : (c + 1) * d ≤ p * d := Nat.mul_le_mul_right d hc
        have hP_eq : P = p * d := by dsimp only [P]; ring
        have hb : b.val < d := b.isLt
        dsimp only [f]
        nlinarith
      · have hmul : f (a, b) = (a.val * p + c) * d + b.val := by dsimp only [f, P]; ring
        rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.isLt,
          Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have hinj : Function.Injective f := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h1 : f (a₁, b₁) = (a₁.val * p + c) * d + b₁.val := by dsimp only [f, P]; ring
      have h2 : f (a₂, b₂) = (a₂.val * p + c) * d + b₂.val := by dsimp only [f, P]; ring
      rw [h1, h2] at h
      have hdiv := congrArg (· / d) h
      rw [Nat.add_comm _ b₁.val, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b₁.isLt,
        Nat.add_comm _ b₂.val, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b₂.isLt,
        Nat.zero_add, Nat.zero_add] at hdiv
      have ha : a₁.val = a₂.val := by
        have : a₁.val * p = a₂.val * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp this
      have hb : b₁.val = b₂.val := by rw [ha] at h; omega
      exact Prod.ext (Fin.ext ha) (Fin.ext hb)
    calc
      q * d = (Finset.univ : Finset (Fin q × Fin d)).card := by simp
      _ = ((Finset.univ : Finset (Fin q × Fin d)).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  · -- Inject `S` into `Fin (q + 1) × Fin d` via `j ↦ (j / P, j % d)`.
    have hlt_P : ∀ j ∈ S, j / P < q + 1 := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hle : j / P ≤ m / P := Nat.div_le_div_right hjm.le
      omega
    let g : ℕ → ℕ × ℕ := fun j ↦ (j / P, j % d)
    have hmaps : ∀ j ∈ S, g j ∈ Finset.range (q + 1) ×ˢ Finset.range d := by
      intro j hj
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (hlt_P j hj), Finset.mem_range.mpr (Nat.mod_lt j hd)⟩
    have hinj : Set.InjOn g S := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hc₁ : (j₁ / d) % p = c := (Finset.mem_filter.mp hj₁).2
      have hc₂ : (j₂ / d) % p = c := (Finset.mem_filter.mp hj₂).2
      have hdivP : j₁ / P = j₂ / P := congrArg Prod.fst heq
      have hmodd : j₁ % d = j₂ % d := congrArg Prod.snd heq
      have hjd₁ : j₁ / d = (j₁ / P) * p + c := by
        have h := Nat.div_add_mod (j₁ / d) p
        rw [Nat.div_div_eq_div_mul, hc₁] at h
        dsimp only [P]
        rw [mul_comm]
        exact h.symm
      have hjd₂ : j₂ / d = (j₂ / P) * p + c := by
        have h := Nat.div_add_mod (j₂ / d) p
        rw [Nat.div_div_eq_div_mul, hc₂] at h
        dsimp only [P]
        rw [mul_comm]
        exact h.symm
      have hjd : j₁ / d = j₂ / d := by rw [hjd₁, hjd₂, hdivP]
      have hs₁ := Nat.div_add_mod j₁ d
      have hs₂ := Nat.div_add_mod j₂ d
      rw [hjd, hmodd] at hs₁
      omega
    calc
      S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (q + 1) ×ˢ Finset.range d).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = (q + 1) * d := by simp

private theorem periodic_mod_card_abs_sub_le {d p c m : ℕ} (hd : 0 < d) (hp : 0 < p) (hc : c < p) :
    |(((Finset.range m).filter (fun j ↦ (j / d) % p = c)).card : ℝ) - (m : ℝ) / (p : ℝ)| ≤
      (d : ℝ) := by
  obtain ⟨hlo, hhi⟩ := periodic_mod_card_bounds (m := m) hd hp hc
  set q := m / (d * p)
  have hP_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm_lo : (q * d : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hP_pos]
    have hnat : q * (d * p) ≤ m := Nat.div_mul_le_self m (d * p)
    have hcast : (q : ℝ) * ((d : ℝ) * (p : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_hi : (m : ℝ) / (p : ℝ) ≤ ((q + 1) * d : ℝ) := by
    rw [div_le_iff₀ hP_pos]
    have hnat : m ≤ (q + 1) * (d * p) := by
      rw [mul_comm]
      exact le_of_lt (Nat.lt_mul_div_succ m (Nat.mul_pos hd hp))
    have hcast : (m : ℝ) ≤ ((q : ℝ) + 1) * ((d : ℝ) * (p : ℝ)) := by exact_mod_cast hnat
    linarith
  have hloR : (q * d : ℝ) ≤ (((Finset.range m).filter (fun j ↦ (j / d) % p = c)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Finset.range m).filter (fun j ↦ (j / d) % p = c)).card : ℝ) ≤
      ((q + 1) * d : ℝ) := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

private theorem sum_pow_le_two_mul_pow {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), (k : ℝ) ^ s ≤ 2 * (k : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_nn : (0 : ℝ) ≤ (k : ℝ) ^ N := by positivity
    have hmul : 2 * (k : ℝ) ^ N ≤ (k : ℝ) * (k : ℝ) ^ N := mul_le_mul_of_nonneg_right hkR hpow_nn
    rw [pow_succ']
    linarith

/-! ## Discrepancy Bounds for Prefixes of `w_n` and `w_n w̃_n` -/

private theorem abs_occurrences_lexWord_sub_le {k n ℓ : ℕ} (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) {u : List (Fin k)} (hu : u.length = ℓ) :
    |(occurrences u (lexWord k n) : ℝ) - ((lexWord k n).length : ℝ) / ((k : ℝ) ^ ℓ)| ≤
      (ℓ : ℝ) := by
  have hn : 0 < n := by omega
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  have hw : 0 < (lexWord k n).length := by rw [hlen]; exact Nat.mul_pos hn (pow_pos hk n)
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hcyc := cyclicOccurrences_lexWord_of_le hk hℓ hℓn hu
  have hle_cyc : occurrences u (lexWord k n) ≤ cyclicOccurrences u (lexWord k n) :=
    occurrences_le_cyclicOccurrences hu_ne hw
  have hcyc_le : cyclicOccurrences u (lexWord k n) ≤ occurrences u (lexWord k n) + ℓ := by
    simpa [hu] using cyclicOccurrences_le_occurrences_add hu_ne hw
  have hratio : ((lexWord k n).length : ℝ) / ((k : ℝ) ^ ℓ) = ((n * k ^ (n - ℓ) : ℕ) : ℝ) := by
    rw [hlen]
    have hk_ne : (k : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (by omega))
    have hpow : (k : ℝ) ^ n = (k : ℝ) ^ (n - ℓ) * (k : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓn]
    push_cast
    rw [hpow]
    field_simp
  rw [hratio]
  rw [hcyc] at hle_cyc hcyc_le
  have h1 : (occurrences u (lexWord k n) : ℝ) ≤ ((n * k ^ (n - ℓ) : ℕ) : ℝ) := by
    exact_mod_cast hle_cyc
  have h2 : ((n * k ^ (n - ℓ) : ℕ) : ℝ) ≤ (occurrences u (lexWord k n) : ℝ) + (ℓ : ℝ) := by
    exact_mod_cast hcyc_le
  rw [abs_le]
  constructor <;> linarith

/-- Uniform discrepancy bound for any prefix of length `M` of `lexWord k n`
(`k ≥ 2`, `1 ≤ ℓ ≤ n`). -/
theorem abs_occurrences_take_lexWord_sub_le {k n ℓ M : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) {u : List (Fin k)} (hu : u.length = ℓ) (hM : M ≤ (lexWord k n).length) :
    |(occurrences u ((lexWord k n).take M) : ℝ) - (M : ℝ) / ((k : ℝ) ^ ℓ)| ≤
      (2 * (ℓ : ℝ) + 2) * (k : ℝ) ^ n + 2 * (n : ℝ) + (ℓ : ℝ) := by
  have hk0 : 0 < k := by omega
  have hn : 0 < n := by omega
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hlen : (lexWord k n).length = n * k ^ n := length_lexWord k n
  set m := M / n
  set r := M % n
  have hr : r < n := Nat.mod_lt M hn
  have hM_eq : M = m * n + r := by
    dsimp only [m, r]
    rw [mul_comm]
    exact (Nat.div_add_mod M n).symm
  have hm_le : m ≤ k ^ n := by
    rw [hlen] at hM
    exact Nat.le_of_mul_le_mul_right (by linarith) hn
  set W := (lexWord k n).take (m * n)
  set tail := ((lexWord k n).drop (m * n)).take r
  have hW_len : W.length = m * n := by
    simp only [W, List.length_take]
    have : m * n ≤ (lexWord k n).length := by omega
    exact Nat.min_eq_left this
  have htail_len : tail.length = r := by
    simp only [tail, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have hsplit : (lexWord k n).take M = W ++ tail := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_append, hW_len, htail_len]
      rw [Nat.min_eq_left hM, hM_eq]
    · intro i h₁ h₂
      have hiM : i < M := by simp only [List.length_take, Nat.min_eq_left hM] at h₁; exact h₁
      rw [List.getElem_take]
      by_cases him : i < m * n
      · rw [List.getElem_append_left (by omega)]
        simp [W]
      · rw [List.getElem_append_right (by omega)]
        simp only [tail, List.getElem_take, List.getElem_drop, hW_len]
        congr 1
        omega
  -- Step 1: Bound `|occurrences u (W ++ tail) - occurrences u W| ≤ r + ℓ`.
  have hge_W : occurrences u W ≤ occurrences u (W ++ tail) :=
    le_trans (Nat.le_add_right _ _) (occurrences_append_ge hu_ne)
  have hle_W : occurrences u (W ++ tail) ≤ occurrences u W + r + ℓ := by
    have h1 := occurrences_append_le (v₁ := W) (v₂ := tail) hu_ne
    have h2 : occurrences u tail ≤ r := by
      have := occurrences_le_length (v := tail) hu_ne
      omega
    omega
  -- Step 2: Partition occurrences in `W` into within-word (`p % n + ℓ ≤ n`) and cross-word.
  have hW_card : occurrences u W =
      ((Finset.range (m * n)).filter (fun p ↦ u <+: W.drop p)).card := by
    rw [occurrences_eq_card_range_length hu_ne, hW_len]
  set S := (Finset.range (m * n)).filter (fun p ↦ u <+: W.drop p)
  set S_in := S.filter (fun p ↦ p % n + ℓ ≤ n)
  set S_cross := S.filter (fun p ↦ n < p % n + ℓ)
  have hS_split : S.card = S_in.card + S_cross.card := by
    have hdisj : Disjoint S_in S_cross := by
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      have := (Finset.mem_filter.mp h₁).2
      have := (Finset.mem_filter.mp h₂).2
      omega
    have hunion : S = S_in ∪ S_cross := by
      ext p
      simp only [S_in, S_cross, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h : p % n + ℓ ≤ n
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound `S_cross.card ≤ m * ℓ`.
  have hcross_le : S_cross.card ≤ m * ℓ := by
    let g : ℕ → ℕ × ℕ := fun p ↦ (p / n, p % n)
    have hmaps : ∀ p ∈ S_cross, g p ∈ Finset.range m ×ˢ Finset.Ico (n - ℓ) n := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpr := Finset.mem_range.mp (Finset.mem_filter.mp hpS).1
      have hgt := (Finset.mem_filter.mp hp).2
      refine Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨by dsimp only [g]; omega, ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hn).mpr hpr
      · exact Nat.mod_lt p hn
    have hinj : Set.InjOn g S_cross := by
      intro p₁ _ p₂ _ heq
      have h1 : p₁ / n = p₂ / n := congrArg Prod.fst heq
      have h2 : p₁ % n = p₂ % n := congrArg Prod.snd heq
      have hs₁ := Nat.div_add_mod p₁ n
      have hs₂ := Nat.div_add_mod p₂ n
      rw [h1, h2] at hs₁
      omega
    calc
      S_cross.card = (S_cross.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range m ×ˢ Finset.Ico (n - ℓ) n).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = m * (n - (n - ℓ)) := by simp [Nat.card_Ico]
      _ ≤ m * ℓ := Nat.mul_le_mul_left m (by omega)
  -- Express `S_in.card` as a sum over offsets `t ∈ range (n - ℓ + 1)` of periodic residue counts.
  have hSin_eq : S_in.card =
      ∑ t ∈ Finset.range (n - ℓ + 1),
        ((Finset.range m).filter (fun j ↦ (j / k ^ (n - t - ℓ)) % k ^ ℓ = wordVal u)).card := by
    have hmaps : ∀ p ∈ S_in, p % n ∈ Finset.range (n - ℓ + 1) := by
      intro p hp
      have hle := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    refine Finset.card_bij (fun p _ ↦ p / n) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpIn, hpt⟩
      rcases Finset.mem_filter.mp hpIn with ⟨hpS, _⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpr, hpre⟩
      rw [Finset.mem_range] at hpr
      have hj_lt : p / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hpr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩
      have hp_eq : p = (p / n) * n + t := by have := Nat.div_add_mod p n; linarith
      have htake : (W.drop p).take ℓ = u := by
        rcases hpre with ⟨s, hs⟩
        have h := congrArg (List.take ℓ) hs
        simpa [hu, List.take_left'] using h.symm
      have hsub : (W.drop p).take ℓ = ((baseWord hk0 n (p / n)).drop t).take ℓ := by
        apply List.ext_getElem
        · have hpm : p + ℓ ≤ m * n := by
            have : (p / n + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj_lt
            have : t + ℓ ≤ n := by omega
            linarith
          simp [hW_len, Nat.min_eq_left (by omega : ℓ ≤ m * n - p),
            Nat.min_eq_left (by omega : ℓ ≤ n - t)]
        · intro d hd₁ hd₂
          have hd : d < ℓ := by
            simp only [List.length_take, List.length_drop, length_baseWord] at hd₂; omega
          have hp_d : p + d < m * n := by
            have : (p / n + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj_lt
            linarith
          simp only [W, List.getElem_take, List.getElem_drop, getElem_baseWord]
          have hget := getElem_lexWord_mul_add hk0 (q := p / n) (r := t + d)
            (lt_of_lt_of_le hj_lt hm_le) (by omega)
          have hidx : p + d = (p / n) * n + (t + d) := by omega
          simp only [hidx]
          exact hget
      rw [hsub, baseWord_subword hk0 (by omega)] at htake
      have hval := congrArg wordVal htake
      rw [wordVal_baseWord hk0 (Nat.mod_lt _ (pow_pos hk0 ℓ))] at hval
      exact hval
    · intro p₁ hp₁ p₂ hp₂ hdiv
      have ht₁ : p₁ % n = t := (Finset.mem_filter.mp hp₁).2
      have ht₂ : p₂ % n = t := (Finset.mem_filter.mp hp₂).2
      have hs₁ := Nat.div_add_mod p₁ n
      have hs₂ := Nat.div_add_mod p₂ n
      rw [hdiv, ht₁, ← ht₂] at hs₁
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjr, hmod⟩
      rw [Finset.mem_range] at hjr
      have hp_lt : j * n + t < m * n := by
        have : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hjr
        have htn : t < n := by omega
        linarith
      have hrem : (j * n + t) % n = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (j * n + t) / n = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      refine ⟨j * n + t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hp_lt, ?_⟩, by rw [hrem]; omega⟩, hrem⟩, hdiv⟩
      have htake : (W.drop (j * n + t)).take ℓ = u := by
        have h1 : (W.drop (j * n + t)).take ℓ = ((baseWord hk0 n j).drop t).take ℓ := by
          apply List.ext_getElem
          · have hpm : j * n + t + ℓ ≤ m * n := by
              have : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hjr
              have : t + ℓ ≤ n := by omega
              linarith
            simp [hW_len, Nat.min_eq_left (by omega : ℓ ≤ m * n - (j * n + t)),
              Nat.min_eq_left (by omega : ℓ ≤ n - t)]
          · intro d hd₁ hd₂
            have hd : d < ℓ := by
              simp only [List.length_take, List.length_drop, length_baseWord] at hd₂; omega
            simp only [W, List.getElem_take, List.getElem_drop, getElem_baseWord]
            have hidx : j * n + t + d = j * n + (t + d) := by omega
            simp only [hidx]
            exact getElem_lexWord_mul_add hk0 (lt_of_lt_of_le hjr hm_le) (by omega)
        rw [h1, baseWord_subword hk0 (by omega), hmod, ← hu, baseWord_wordVal hk0 u]
      have happ := List.take_append_drop ℓ (W.drop (j * n + t))
      rw [htake] at happ
      exact ⟨_, happ⟩
  -- Step 3: Bound `|S_in.card - (n - ℓ + 1) * m / k^ℓ| ≤ 2 * k^n`.
  have hSin_err :
      |(S_in.card : ℝ) - ((n - ℓ + 1 : ℕ) : ℝ) * ((m : ℝ) / ((k : ℝ) ^ ℓ))| ≤
        2 * (k : ℝ) ^ n := by
    rw [hSin_eq]
    have hsum_const :
        ((n - ℓ + 1 : ℕ) : ℝ) * ((m : ℝ) / (k : ℝ) ^ ℓ) =
          ∑ _t ∈ Finset.range (n - ℓ + 1), ((m : ℝ) / (k : ℝ) ^ ℓ) := by
      simp
    rw [hsum_const, Nat.cast_sum, ← Finset.sum_sub_distrib]
    have h1 := Finset.abs_sum_le_sum_abs
      (fun t ↦ (((Finset.range m).filter
        (fun j ↦ (j / k ^ (n - t - ℓ)) % k ^ ℓ = wordVal u)).card : ℝ) -
        (m : ℝ) / (k : ℝ) ^ ℓ)
      (Finset.range (n - ℓ + 1))
    have h2 : ∑ t ∈ Finset.range (n - ℓ + 1),
        |(((Finset.range m).filter
          (fun j ↦ (j / k ^ (n - t - ℓ)) % k ^ ℓ = wordVal u)).card : ℝ) -
          (m : ℝ) / (k : ℝ) ^ ℓ| ≤
        ∑ t ∈ Finset.range (n - ℓ + 1), (k : ℝ) ^ (n - t - ℓ) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hwu : wordVal u < k ^ ℓ := by simpa [hu] using wordVal_lt u
      have hper := periodic_mod_card_abs_sub_le (m := m) (pow_pos hk0 (n - t - ℓ))
        (pow_pos hk0 ℓ) hwu
      simpa using hper
    have hsum_rev : ∑ t ∈ Finset.range (n - ℓ + 1), (k : ℝ) ^ (n - t - ℓ) =
        ∑ s ∈ Finset.range (n - ℓ + 1), (k : ℝ) ^ s := by
      refine Finset.sum_bij (fun t _ ↦ n - ℓ - t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_range] at ht₁ ht₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        exact ⟨n - ℓ - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _; congr 1; omega
    have hgeom : ∑ s ∈ Finset.range (n - ℓ + 1), (k : ℝ) ^ s ≤ 2 * (k : ℝ) ^ (n - ℓ) :=
      sum_pow_le_two_mul_pow hk (n - ℓ)
    have hpow_le : (k : ℝ) ^ (n - ℓ) ≤ (k : ℝ) ^ n :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (Nat.sub_le n ℓ)
    linarith
  -- Step 4: Combine all error terms.
  have hsplit_err :
      |(occurrences u (W ++ tail) : ℝ) - (occurrences u W : ℝ)| ≤ (n : ℝ) + (ℓ : ℝ) := by
    have h1 : (occurrences u W : ℝ) ≤ (occurrences u (W ++ tail) : ℝ) := by exact_mod_cast hge_W
    have h2 : (occurrences u (W ++ tail) : ℝ) ≤ (occurrences u W : ℝ) + (r : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast hle_W
    have hrR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.le
    rw [abs_le]
    constructor <;> linarith
  have hcrossR : (S_cross.card : ℝ) ≤ (ℓ : ℝ) * (k : ℝ) ^ n := by
    have h1 : S_cross.card ≤ ℓ * k ^ n := by
      calc S_cross.card ≤ m * ℓ := hcross_le
      _ = ℓ * m := mul_comm m ℓ
      _ ≤ ℓ * k ^ n := Nat.mul_le_mul_left ℓ hm_le
    exact_mod_cast h1
  have hmain_diff :
      |((n - ℓ + 1 : ℕ) : ℝ) * ((m : ℝ) / ((k : ℝ) ^ ℓ)) - (M : ℝ) / ((k : ℝ) ^ ℓ)| ≤
        (ℓ : ℝ) * (k : ℝ) ^ n + (n : ℝ) := by
    have hkℓ_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ℓ :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    have hMcast : (M : ℝ) = (m : ℝ) * (n : ℝ) + (r : ℝ) := by exact_mod_cast hM_eq
    have hncast : ((n - ℓ + 1 : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) + 1 := by
      have : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓn
      push_cast
      linarith
    have hnum : ((n - ℓ + 1 : ℕ) : ℝ) * (m : ℝ) - (M : ℝ) =
        -((ℓ : ℝ) - 1) * (m : ℝ) - (r : ℝ) := by
      rw [hMcast, hncast]; ring
    have hfrac : ((n - ℓ + 1 : ℕ) : ℝ) * ((m : ℝ) / ((k : ℝ) ^ ℓ)) - (M : ℝ) / ((k : ℝ) ^ ℓ) =
        (((n - ℓ + 1 : ℕ) : ℝ) * (m : ℝ) - (M : ℝ)) / ((k : ℝ) ^ ℓ) := by ring
    rw [hfrac, hnum, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ) ^ ℓ)]
    have hnum_le : |-((ℓ : ℝ) - 1) * (m : ℝ) - (r : ℝ)| ≤ (ℓ : ℝ) * (k : ℝ) ^ n + (n : ℝ) := by
      have hmR : (m : ℝ) ≤ (k : ℝ) ^ n := by exact_mod_cast hm_le
      have hrR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.le
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      rw [abs_le]
      constructor <;> nlinarith
    exact (div_le_self (abs_nonneg _) hkℓ_ge1).trans hnum_le
  rw [hsplit]
  have hW_eq : (occurrences u W : ℝ) = (S_in.card : ℝ) + (S_cross.card : ℝ) := by
    rw [hW_card, hS_split]; push_cast; rfl
  have hS_cross_nn : (0 : ℝ) ≤ (S_cross.card : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at hsplit_err hSin_err hmain_diff ⊢
  constructor <;> linarith

/-- Uniform discrepancy bound for any prefix of length `M` of `blockWord k n` (`k ≥ 2`,
`1 ≤ ℓ ≤ n`). -/
theorem abs_occurrences_take_blockWord_sub_le {k n ℓ M : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) {u : List (Fin k)} (hu : u.length = ℓ) (hM : M ≤ (blockWord k n).length) :
    |(occurrences u ((blockWord k n).take M) : ℝ) - (M : ℝ) / ((k : ℝ) ^ ℓ)| ≤
      (2 * (ℓ : ℝ) + 2) * (k : ℝ) ^ n + 2 * (n : ℝ) + 5 * (ℓ : ℝ) := by
  have hk0 : 0 < k := by omega
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hur_ne : u.reverse ≠ [] := by simp [hu_ne]
  by_cases hle : M ≤ (lexWord k n).length
  · rw [blockWord_eq_append_reverse, List.take_append_of_le_length hle]
    have h := abs_occurrences_take_lexWord_sub_le hk hℓ hℓn hu hle
    have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    linarith
  · set w := lexWord k n
    set M' := M - w.length
    have hM' : M' ≤ w.length := by
      simp only [blockWord_eq_append_reverse, List.length_append, List.length_reverse] at hM
      change M ≤ w.length + w.length at hM
      dsimp only [M']
      omega
    have hM_eq : M = w.length + M' := by dsimp only [M']; omega
    have htake_blk : (blockWord k n).take M = w ++ w.reverse.take M' := by
      rw [blockWord_eq_append_reverse, List.take_append,
        List.take_of_length_le (le_of_not_ge hle)]
    rw [htake_blk]
    -- Relate `w.reverse.take M'` to `w.drop (w.length - M')` via reversal.
    have hrev_take : w.reverse.take M' = (w.drop (w.length - M')).reverse := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hM']
        omega
      · intro i h₁ h₂
        have hi : i < M' := by
          simpa only [List.length_take, List.length_reverse, Nat.min_eq_left hM'] using h₁
        simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop,
          List.length_drop]
        congr 1
        omega
    have hocc_rev : occurrences u (w.reverse.take M') =
        occurrences u.reverse (w.drop (w.length - M')) := by
      rw [hrev_take, ← occurrences_reverse u.reverse, List.reverse_reverse]
    -- Split `w = w.take (w.length - M') ++ w.drop (w.length - M')`.
    have hw_split : w = w.take (w.length - M') ++ w.drop (w.length - M') :=
      (List.take_append_drop (w.length - M') w).symm
    have hge_split :
        occurrences u.reverse (w.take (w.length - M')) +
          occurrences u.reverse (w.drop (w.length - M')) ≤ occurrences u.reverse w := by
      conv_rhs => rw [hw_split]
      exact occurrences_append_ge hur_ne
    have hle_split :
        occurrences u.reverse w ≤
          occurrences u.reverse (w.take (w.length - M')) +
            occurrences u.reverse (w.drop (w.length - M')) + ℓ := by
      conv_lhs => rw [hw_split]
      simpa [hu] using occurrences_append_le (v₁ := w.take (w.length - M'))
        (v₂ := w.drop (w.length - M')) hur_ne
    have hge_blk : occurrences u w + occurrences u (w.reverse.take M') ≤
        occurrences u (w ++ w.reverse.take M') := occurrences_append_ge hu_ne
    have hle_blk : occurrences u (w ++ w.reverse.take M') ≤
        occurrences u w + occurrences u (w.reverse.take M') + ℓ := by
      simpa [hu] using occurrences_append_le (v₁ := w) (v₂ := w.reverse.take M') hu_ne
    have hw_u := abs_occurrences_lexWord_sub_le hk0 hℓ hℓn hu
    have hw_ur := abs_occurrences_lexWord_sub_le hk0 hℓ hℓn (u := u.reverse) (by simpa using hu)
    have hpref := abs_occurrences_take_lexWord_sub_le hk hℓ hℓn (u := u.reverse) (by simpa using hu)
      (M := w.length - M') (Nat.sub_le _ _)
    have hMcast : (M : ℝ) = (w.length : ℝ) + (M' : ℝ) := by exact_mod_cast hM_eq
    have hsub_cast : ((w.length - M' : ℕ) : ℝ) = (w.length : ℝ) - (M' : ℝ) := Nat.cast_sub hM'
    rw [hocc_rev] at hge_blk hle_blk
    have hge_blkR : (occurrences u w : ℝ) + (occurrences u.reverse (w.drop (w.length - M')) : ℝ) ≤
        (occurrences u (w ++ w.reverse.take M') : ℝ) := by exact_mod_cast hge_blk
    have hle_blkR : (occurrences u (w ++ w.reverse.take M') : ℝ) ≤
        (occurrences u w : ℝ) + (occurrences u.reverse (w.drop (w.length - M')) : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast hle_blk
    have hge_spR :
        (occurrences u.reverse (w.take (w.length - M')) : ℝ) +
          (occurrences u.reverse (w.drop (w.length - M')) : ℝ) ≤
        (occurrences u.reverse w : ℝ) := by exact_mod_cast hge_split
    have hle_spR :
        (occurrences u.reverse w : ℝ) ≤
        (occurrences u.reverse (w.take (w.length - M')) : ℝ) +
          (occurrences u.reverse (w.drop (w.length - M')) : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast hle_split
    rw [hMcast, add_div]
    rw [hsub_cast, sub_div] at hpref
    rw [abs_le] at hw_u hw_ur hpref ⊢
    constructor <;> linarith

/-! ## Normality of `targetSeq k hk` -/

private theorem abs_occurrences_blockWord_sub_le {k n ℓ : ℕ} (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ ≤ n) {u : List (Fin k)} (hu : u.length = ℓ) :
    |(occurrences u (blockWord k n) : ℝ) - ((blockWord k n).length : ℝ) / ((k : ℝ) ^ ℓ)| ≤
      3 * (ℓ : ℝ) := by
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hge : occurrences u (lexWord k n) + occurrences u (lexWord k n).reverse ≤
      occurrences u (blockWord k n) := by
    rw [blockWord_eq_append_reverse]
    exact occurrences_append_ge hu_ne
  have hle : occurrences u (blockWord k n) ≤
      occurrences u (lexWord k n) + occurrences u (lexWord k n).reverse + ℓ := by
    rw [blockWord_eq_append_reverse]
    simpa [hu] using
      occurrences_append_le (v₁ := lexWord k n) (v₂ := (lexWord k n).reverse) hu_ne
  have hrev : occurrences u (lexWord k n).reverse = occurrences u.reverse (lexWord k n) := by
    rw [← occurrences_reverse u.reverse, List.reverse_reverse]
  have h1 := abs_occurrences_lexWord_sub_le hk hℓ hℓn hu
  have h2 := abs_occurrences_lexWord_sub_le hk hℓ hℓn (u := u.reverse) (by simpa using hu)
  have hlen_blk : ((blockWord k n).length : ℝ) =
      ((lexWord k n).length : ℝ) + ((lexWord k n).length : ℝ) := by
    simp only [blockWord_eq_append_reverse, List.length_append, List.length_reverse]
    push_cast
    ring
  rw [hrev] at hge hle
  have hgeR : (occurrences u (lexWord k n) : ℝ) + (occurrences u.reverse (lexWord k n) : ℝ) ≤
      (occurrences u (blockWord k n) : ℝ) := by exact_mod_cast hge
  have hleR : (occurrences u (blockWord k n) : ℝ) ≤
      (occurrences u (lexWord k n) : ℝ) + (occurrences u.reverse (lexWord k n) : ℝ) + (ℓ : ℝ) := by
    exact_mod_cast hle
  rw [hlen_blk, add_div]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

private theorem abs_occurrences_cumBlockLen_sub_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    {u : List (Fin k)} (hu : u.length = ℓ) (n : ℕ) :
    |(occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k n)) : ℝ) -
        (cumBlockLen k n : ℝ) / ((k : ℝ) ^ ℓ)| ≤
      (cumBlockLen k ℓ : ℝ) + 4 * (ℓ : ℝ) * (n : ℝ) := by
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hu; omega
  have hkℓ_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ℓ :=
    one_le_pow₀ (by exact_mod_cast hk)
  induction n with
  | zero =>
    simp only [cumBlockLen_zero, prefixWord_zero, Nat.cast_zero, zero_div, sub_zero, mul_zero,
      add_zero]
    rw [occurrences_eq_zero_of_length_lt (by simp [hu]; omega)]
    simp only [Nat.cast_zero, abs_zero]
    exact Nat.cast_nonneg _
  | succ m ih =>
    by_cases hml : m + 1 ≤ ℓ
    · have hocc_le : occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k (m + 1))) ≤
          cumBlockLen k ℓ := by
        calc
          occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k (m + 1)))
              ≤ (prefixWord (targetSeq k hk) (cumBlockLen k (m + 1))).length :=
              occurrences_le_length hu_ne
          _ = cumBlockLen k (m + 1) := length_prefixWord _ _
          _ ≤ cumBlockLen k ℓ := (cumBlockLen_strictMono hk).monotone hml
      have hcum_le : (cumBlockLen k (m + 1) : ℝ) ≤ (cumBlockLen k ℓ : ℝ) := by
        exact_mod_cast (cumBlockLen_strictMono hk).monotone hml
      have hocc_leR : (occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k (m + 1))) : ℝ) ≤
          (cumBlockLen k ℓ : ℝ) := by exact_mod_cast hocc_le
      have hdiv_le : (cumBlockLen k (m + 1) : ℝ) / ((k : ℝ) ^ ℓ) ≤ (cumBlockLen k ℓ : ℝ) :=
        (div_le_self (Nat.cast_nonneg _) hkℓ_ge1).trans hcum_le
      have h1 : (0 : ℝ) ≤
          (occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k (m + 1))) : ℝ) :=
        Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (cumBlockLen k (m + 1) : ℝ) / ((k : ℝ) ^ ℓ) := by positivity
      have h3 : (0 : ℝ) ≤ 4 * (ℓ : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      rw [abs_le]
      constructor <;> linarith
    · have hℓm : ℓ ≤ m + 1 := by omega
      rw [prefixWord_targetSeq_cumBlockLen_succ hk m]
      have hge := occurrences_append_ge
        (v₁ := prefixWord (targetSeq k hk) (cumBlockLen k m))
        (v₂ := blockWord k (m + 1)) hu_ne
      have hle : occurrences u
            (prefixWord (targetSeq k hk) (cumBlockLen k m) ++ blockWord k (m + 1)) ≤
          occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k m)) +
            occurrences u (blockWord k (m + 1)) + ℓ := by
        simpa [hu] using occurrences_append_le
          (v₁ := prefixWord (targetSeq k hk) (cumBlockLen k m))
          (v₂ := blockWord k (m + 1)) hu_ne
      have hblk := abs_occurrences_blockWord_sub_le hk hℓ hℓm hu
      have hcum : (cumBlockLen k (m + 1) : ℝ) =
          (cumBlockLen k m : ℝ) + ((blockWord k (m + 1)).length : ℝ) := by
        rw [cumBlockLen_succ]; push_cast; rfl
      have hgeR :
          (occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k m)) : ℝ) +
            (occurrences u (blockWord k (m + 1)) : ℝ) ≤
          (occurrences u
            (prefixWord (targetSeq k hk) (cumBlockLen k m) ++ blockWord k (m + 1)) : ℝ) := by
        exact_mod_cast hge
      have hleR :
          (occurrences u
            (prefixWord (targetSeq k hk) (cumBlockLen k m) ++ blockWord k (m + 1)) : ℝ) ≤
          (occurrences u (prefixWord (targetSeq k hk) (cumBlockLen k m)) : ℝ) +
            (occurrences u (blockWord k (m + 1)) : ℝ) + (ℓ : ℝ) := by
        exact_mod_cast hle
      rw [hcum, add_div]
      push_cast
      rw [abs_le] at ih hblk ⊢
      constructor <;> linarith

private theorem prefixWord_targetSeq_eq_cumBlockLen_append_take {k : ℕ} (hk : 0 < k) (N : ℕ) :
    prefixWord (targetSeq k hk) N =
      prefixWord (targetSeq k hk) (cumBlockLen k (blockIndex k hk N)) ++
        (blockWord k (blockIndex k hk N + 1)).take (N - cumBlockLen k (blockIndex k hk N)) := by
  set n := blockIndex k hk N
  have hlo : cumBlockLen k n ≤ N := cumBlockLen_blockIndex_le hk N
  have hhi : N < cumBlockLen k (n + 1) := lt_cumBlockLen_blockIndex_succ hk N
  have hM : N - cumBlockLen k n ≤ (blockWord k (n + 1)).length := by
    rw [cumBlockLen_succ] at hhi
    omega
  apply List.ext_getElem
  · simp [Nat.min_eq_left hM]; omega
  · intro i h₁ h₂
    rw [getElem_prefixWord]
    by_cases hi : i < cumBlockLen k n
    · rw [List.getElem_append_left (by simp [hi]), getElem_prefixWord]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [length_prefixWord, List.getElem_take]
      have hlt : i - cumBlockLen k n < (blockWord k (n + 1)).length := by
        simp only [length_prefixWord] at h₁
        omega
      have heq : i = cumBlockLen k n + (i - cumBlockLen k n) := by omega
      conv_lhs => rw [heq]
      exact targetSeq_eq_blockWord_getElem hk hlt

/-- The infinite sequence `x = w₁ w̃₁ w₂ w̃₂ w₃ w̃₃ ⋯` is normal over `Fin k` for every `k ≥ 2`
(`main.tex` lines 281–287). -/
theorem isNormal_targetSeq {k : ℕ} (hk : 2 ≤ k) :
    IsNormal (targetSeq k (by omega)) := by
  rw [isNormal_iff]
  have hk0 : 0 < k := by omega
  intro u
  rw [Fintype.card_fin]
  rcases eq_or_ne u [] with rfl | hu_ne
  · -- Empty word `u = []`: `occurrences [] (prefixWord x n) = n + 1`, so `(n + 1) / n → 1`.
    simp only [occurrences_nil, List.length_nil, pow_zero, div_one, length_prefixWord]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : 1 / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq]
    have hdiff : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp; ring
    rw [hdiff, abs_of_pos (by positivity), div_lt_iff₀ hnR]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  · -- Nonempty word `u` of length `ℓ ≥ 1`.
    set ℓ := u.length
    have hℓ : 1 ≤ ℓ := List.length_pos_iff.mpr hu_ne
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K : ℝ := (cumBlockLen k ℓ : ℝ) + (ℓ + 1 : ℝ) * (k : ℝ) + (2 * (ℓ : ℝ) + 2) +
      (6 * (ℓ : ℝ) + 4)
    have hK_pos : 0 < K := by positivity
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (K / ε)
    set n₀ := max (max n₁ 2) ℓ
    refine ⟨cumBlockLen k n₀, fun N hN ↦ ?_⟩
    set n := blockIndex k hk0 N
    have hn_ge_n₀ : n₀ ≤ n := by
      by_contra hlt
      push Not at hlt
      have h1 : n + 1 ≤ n₀ := hlt
      have h2 := (cumBlockLen_strictMono hk0).monotone h1
      have h3 : N < cumBlockLen k (n + 1) := lt_cumBlockLen_blockIndex_succ hk0 N
      omega
    have hn_ge_2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_n₀
    have hn_ge_ℓ : ℓ ≤ n := le_trans (le_max_right _ _) hn_ge_n₀
    have hn_ge_n₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_n₀
    have hlo : cumBlockLen k n ≤ N := cumBlockLen_blockIndex_le hk0 N
    have hhi : N < cumBlockLen k (n + 1) := lt_cumBlockLen_blockIndex_succ hk0 N
    set M := N - cumBlockLen k n
    have hM_le : M ≤ (blockWord k (n + 1)).length := by
      rw [cumBlockLen_succ] at hhi; omega
    have hN_eq : N = cumBlockLen k n + M := by omega
    -- Lower bound `N ≥ 2 * n * k ^ n`.
    have hN_ge_blk : 2 * n * k ^ n ≤ N := by
      have hblk : (blockWord k n).length ≤ cumBlockLen k n := by
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
        rw [hn', cumBlockLen_succ]
        exact Nat.le_add_left _ _
      rw [length_blockWord] at hblk
      omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < 2 * n * k ^ n := Nat.mul_pos (by omega) (pow_pos hk0 n)
      exact Nat.cast_pos.mpr (by omega)
    -- Bound total discrepancy `|occurrences u (prefixWord x N) - N / k^ℓ|`.
    have hpref_split := prefixWord_targetSeq_eq_cumBlockLen_append_take hk0 N
    have hge_tot := occurrences_append_ge
      (v₁ := prefixWord (targetSeq k hk0) (cumBlockLen k n))
      (v₂ := (blockWord k (n + 1)).take M) hu_ne
    have hle_tot : occurrences u (prefixWord (targetSeq k hk0) N) ≤
        occurrences u (prefixWord (targetSeq k hk0) (cumBlockLen k n)) +
          occurrences u ((blockWord k (n + 1)).take M) + ℓ := by
      rw [hpref_split]
      exact occurrences_append_le hu_ne
    have herr_cum := abs_occurrences_cumBlockLen_sub_le hk0 hℓ rfl n
    have herr_part := abs_occurrences_take_blockWord_sub_le hk hℓ (by omega : ℓ ≤ n + 1)
      (u := u) rfl hM_le
    have hN_cast : (N : ℝ) = (cumBlockLen k n : ℝ) + (M : ℝ) := by exact_mod_cast hN_eq
    have hge_totR :
        (occurrences u (prefixWord (targetSeq k hk0) (cumBlockLen k n)) : ℝ) +
          (occurrences u ((blockWord k (n + 1)).take M) : ℝ) ≤
        (occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) := by
      rw [hpref_split]
      exact_mod_cast hge_tot
    have hle_totR :
        (occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) ≤
        (occurrences u (prefixWord (targetSeq k hk0) (cumBlockLen k n)) : ℝ) +
          (occurrences u ((blockWord k (n + 1)).take M) : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast hle_tot
    have htot_err :
        |(occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) - (N : ℝ) / ((k : ℝ) ^ ℓ)| ≤
          (cumBlockLen k ℓ : ℝ) + (2 * (ℓ : ℝ) + 2) * (k : ℝ) ^ (n + 1) +
            (4 * (ℓ : ℝ) + 2) * (n : ℝ) + (6 * (ℓ : ℝ) + 2) := by
      rw [hN_cast, add_div]
      push_cast at herr_part
      rw [abs_le] at herr_cum herr_part ⊢
      constructor <;> linarith
    -- Divide by `N ≥ 2 * n * k^n` and simplify to `≤ K / n < ε`.
    have hkn_ge_n : (n : ℝ) ≤ (k : ℝ) ^ n := by
      have hnat : n ≤ k ^ n :=
        le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hk n)
      exact_mod_cast hnat
    have hkn_ge_1 : (1 : ℝ) ≤ (k : ℝ) ^ n :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_geR : 2 * (n : ℝ) * (k : ℝ) ^ n ≤ (N : ℝ) := by exact_mod_cast hN_ge_blk
    have hnum_le :
        (cumBlockLen k ℓ : ℝ) + (2 * (ℓ : ℝ) + 2) * (k : ℝ) ^ (n + 1) +
          (4 * (ℓ : ℝ) + 2) * (n : ℝ) + (6 * (ℓ : ℝ) + 2) ≤
        K * (2 * (k : ℝ) ^ n) := by
      have hpow1 : (k : ℝ) ^ (n + 1) = (k : ℝ) * (k : ℝ) ^ n := by rw [pow_succ']
      rw [hpow1]
      dsimp only [K]
      have hc1 : (cumBlockLen k ℓ : ℝ) ≤ (cumBlockLen k ℓ : ℝ) * (2 * (k : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      have hc2 : (4 * (ℓ : ℝ) + 2) * (n : ℝ) ≤ (2 * (ℓ : ℝ) + 2) * (2 * (k : ℝ) ^ n) := by
        nlinarith
      have hc3 : (6 * (ℓ : ℝ) + 2) ≤ (6 * (ℓ : ℝ) + 4) * (2 * (k : ℝ) ^ n) := by
        nlinarith
      nlinarith
    rw [Real.dist_eq]
    have hdiv_eq :
        (occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) / (N : ℝ) - 1 / ((k : ℝ) ^ ℓ) =
          ((occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) - (N : ℝ) / ((k : ℝ) ^ ℓ)) /
            (N : ℝ) := by
      field_simp
    rw [hdiv_eq, abs_div, abs_of_pos hN_pos]
    have hle_Kn :
        |(occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) - (N : ℝ) / ((k : ℝ) ^ ℓ)| /
          (N : ℝ) ≤ K / (n : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hn_posR]
      calc
        |(occurrences u (prefixWord (targetSeq k hk0) N) : ℝ) - (N : ℝ) / ((k : ℝ) ^ ℓ)| *
            (n : ℝ)
            ≤ ((cumBlockLen k ℓ : ℝ) + (2 * (ℓ : ℝ) + 2) * (k : ℝ) ^ (n + 1) +
                (4 * (ℓ : ℝ) + 2) * (n : ℝ) + (6 * (ℓ : ℝ) + 2)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right htot_err hn_posR.le
        _ ≤ (K * (2 * (k : ℝ) ^ n)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hnum_le hn_posR.le
        _ = K * (2 * (n : ℝ) * (k : ℝ) ^ n) := by ring
        _ ≤ K * (N : ℝ) := mul_le_mul_of_nonneg_left hN_geR hK_pos.le
    have hKn_lt : K / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_posR]
      have hn_gt : K / ε < (n : ℝ) :=
        lt_of_lt_of_le hn₁ (by exact_mod_cast hn_ge_n₁)
      have := (div_lt_iff₀ hε).mp hn_gt
      linarith
    exact lt_of_le_of_lt hle_Kn hKn_lt

end Papers.arxiv_2205_00734
