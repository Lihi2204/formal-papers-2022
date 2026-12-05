module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.NaiveMM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tiled Matrix Multiplication Trace and Reuse-Distance Bounds

This module formalizes Section 5.2 of Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 620–637).

## Main definitions

* `tiledMMIdx` and `tiledMMTrace`: exact memory access trace of the 5-nested tiled matrix
  multiplication loop with `D × D` tiles (`main.tex:623-628`).

## Main results

* `tiledMM_dmd_bounds`: Theorem 3 (`main.tex:631-636`), proving
  `N^4 / D + N^3 * D < traceDmd (tiledMMTrace N D) < 2√3 * N^4 / D + √2 * N^3 * D`
  for all `N ≥ 4` and `D ∣ N` with `1 ≤ D ≤ N`.
* `tiledMM_sqrt_tile_bounds`: optimal-tile (`D = √N`) `Θ(N^{3.5})` specialization.
-/

public section

namespace Papers.arxiv_2203_02536

section TiledMM

/-- Indexing function for the 5-nested tiled matrix multiplication loop (`main.tex:623-628`)
operating on `N × N` matrices with `D × D` tiles (`q = N / D`, accessing `C[i,j], A[i,k], B[k,j]`
at each inner iteration). -/
def tiledMMIdx (N D t : ℕ) : MMAddr :=
  let q := N / D
  let step := t / 3
  let r := t % 3
  let kOff := step % D
  let jOff := (step / D) % D
  let i := (step / (D * D)) % N
  let kkIdx := (step / (N * (D * D))) % q
  let jjIdx := step / (q * (N * (D * D)))
  let j := jjIdx * D + jOff
  let k := kkIdx * D + kOff
  if r = 0 then MMAddr.C i j
  else if r = 1 then MMAddr.A i k
  else MMAddr.B k j

/-- Exact memory access trace of tiled `N × N` matrix multiplication with `D × D` tiles
(`main.tex:623-628`). -/
def tiledMMTrace (N D : ℕ) : List MMAddr :=
  (List.range (3 * N ^ 3)).map (tiledMMIdx N D)

/-- Length of `tiledMMTrace N D`. -/
theorem tiledMMTrace_length (N D : ℕ) : (tiledMMTrace N D).length = 3 * N ^ 3 := by
  simp [tiledMMTrace]

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
def tiledPos (N D jjIdx kkIdx i jOff kOff r : ℕ) : ℕ :=
  3 * ((((jjIdx * (N / D) + kkIdx) * N + i) * D + jOff) * D + kOff) + r

private theorem mul_add_lt_mul {a b A B : ℕ} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  calc a * B + b < a * B + B := Nat.add_lt_add_left hb _
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right B ha

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledPos_lt {N D jjIdx kkIdx i jOff kOff r : ℕ}
    (_ : 0 < D) (hdvd : D ∣ N)
    (hjj : jjIdx < N / D) (hkk : kkIdx < N / D) (hi : i < N)
    (hj : jOff < D) (hk : kOff < D) (hr : r < 3) :
    tiledPos N D jjIdx kkIdx i jOff kOff r < 3 * N ^ 3 := by
  unfold tiledPos
  set q := N / D
  have hqD : q * D = N := Nat.div_mul_cancel hdvd
  have h1 : jOff * D + kOff < D * D := mul_add_lt_mul hj hk
  have h2 : (i * D + jOff) * D + kOff < N * (D * D) := by
    have : (i * D + jOff) * D + kOff = i * (D * D) + (jOff * D + kOff) := by ring
    rw [this]; exact mul_add_lt_mul hi h1
  have h3 : ((kkIdx * N + i) * D + jOff) * D + kOff < q * (N * (D * D)) := by
    have : ((kkIdx * N + i) * D + jOff) * D + kOff =
        kkIdx * (N * (D * D)) + ((i * D + jOff) * D + kOff) := by ring
    rw [this]; exact mul_add_lt_mul hkk h2
  have h4 : (((jjIdx * q + kkIdx) * N + i) * D + jOff) * D + kOff < q * (q * (N * (D * D))) := by
    have : (((jjIdx * q + kkIdx) * N + i) * D + jOff) * D + kOff =
        jjIdx * (q * (N * (D * D))) + (((kkIdx * N + i) * D + jOff) * D + kOff) := by ring
    rw [this]; exact mul_add_lt_mul hjj h3
  have hpow : q * (q * (N * (D * D))) = N ^ 3 := by
    calc q * (q * (N * (D * D))) = (q * D) * (q * D) * N := by ring
      _ = N * N * N := by rw [hqD]
      _ = N ^ 3 := by ring
  omega

private theorem tiledMMIdx_pos {N D jjIdx kkIdx i jOff kOff : ℕ}
    (hD : 0 < D) (_ : D ∣ N)
    (hjj : jjIdx < N / D) (hkk : kkIdx < N / D) (hi : i < N)
    (hj : jOff < D) (hk : kOff < D) :
    tiledMMIdx N D (tiledPos N D jjIdx kkIdx i jOff kOff 0) =
      MMAddr.C i (jjIdx * D + jOff) ∧
    tiledMMIdx N D (tiledPos N D jjIdx kkIdx i jOff kOff 1) =
      MMAddr.A i (kkIdx * D + kOff) ∧
    tiledMMIdx N D (tiledPos N D jjIdx kkIdx i jOff kOff 2) =
      MMAddr.B (kkIdx * D + kOff) (jjIdx * D + jOff) := by
  set q := N / D with hq_def
  have hN : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hq : 0 < q := Nat.pos_of_ne_zero (by omega)
  have hD2 : 0 < D * D := Nat.mul_pos hD hD
  have hND2 : 0 < N * (D * D) := Nat.mul_pos hN hD2
  have hqND2 : 0 < q * (N * (D * D)) := Nat.mul_pos hq hND2
  set S := (((jjIdx * q + kkIdx) * N + i) * D + jOff) * D + kOff with hS_def
  have hkOff : S % D = kOff := by
    have : S = kOff + (((jjIdx * q + kkIdx) * N + i) * D + jOff) * D := by ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hdivD : S / D = ((jjIdx * q + kkIdx) * N + i) * D + jOff := by
    have : S = kOff + D * (((jjIdx * q + kkIdx) * N + i) * D + jOff) := by ring
    rw [this, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hjOff : (S / D) % D = jOff := by
    rw [hdivD, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h1 : jOff * D + kOff < D * D := mul_add_lt_mul hj hk
  have h2 : (i * D + jOff) * D + kOff < N * (D * D) := by
    have : (i * D + jOff) * D + kOff = i * (D * D) + (jOff * D + kOff) := by ring
    rw [this]; exact mul_add_lt_mul hi h1
  have h3 : ((kkIdx * N + i) * D + jOff) * D + kOff < q * (N * (D * D)) := by
    have : ((kkIdx * N + i) * D + jOff) * D + kOff =
        kkIdx * (N * (D * D)) + ((i * D + jOff) * D + kOff) := by ring
    rw [this]; exact mul_add_lt_mul hkk h2
  have hdivD2 : S / (D * D) = (jjIdx * q + kkIdx) * N + i := by
    have : S = (jOff * D + kOff) + (D * D) * ((jjIdx * q + kkIdx) * N + i) := by ring
    rw [this, Nat.add_mul_div_left _ _ hD2, Nat.div_eq_of_lt h1, Nat.zero_add]
  have hi_eq : (S / (D * D)) % N = i := by
    rw [hdivD2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hdivND2 : S / (N * (D * D)) = jjIdx * q + kkIdx := by
    have : S = ((i * D + jOff) * D + kOff) + (N * (D * D)) * (jjIdx * q + kkIdx) := by ring
    rw [this, Nat.add_mul_div_left _ _ hND2, Nat.div_eq_of_lt h2, Nat.zero_add]
  have hkk_eq : (S / (N * (D * D))) % q = kkIdx := by
    rw [hdivND2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkk]
  have hjj_eq : S / (q * (N * (D * D))) = jjIdx := by
    have : S = (((kkIdx * N + i) * D + jOff) * D + kOff) + (q * (N * (D * D))) * jjIdx := by ring
    rw [this, Nat.add_mul_div_left _ _ hqND2, Nat.div_eq_of_lt h3, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold tiledMMIdx tiledPos
    rw [← hq_def, ← hS_def]
    have hd : (3 * S + 0) / 3 = S := by omega
    have hm : (3 * S + 0) % 3 = 0 := by omega
    simp only [hd, hm, ↓reduceIte, hjOff, hi_eq, hjj_eq]
  · unfold tiledMMIdx tiledPos
    rw [← hq_def, ← hS_def]
    have hd : (3 * S + 1) / 3 = S := by omega
    have hm : (3 * S + 1) % 3 = 1 := by omega
    simp only [hd, hm, one_ne_zero, ↓reduceIte, hkOff, hi_eq, hkk_eq]
  · unfold tiledMMIdx tiledPos
    rw [← hq_def, ← hS_def]
    have hd : (3 * S + 2) / 3 = S := by omega
    have hm : (3 * S + 2) % 3 = 2 := by omega
    simp only [hd, hm, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      hkOff, hjOff, hkk_eq, hjj_eq]

private theorem mod_mul_decomp (s a b : ℕ) :
    s % (a * b) = (s / b % a) * b + s % b := by
  have h1 : s / b % a = s % (a * b) / b := (Nat.mod_mul_left_div_self s b a).symm
  have h2 : s % b = s % (a * b) % b := (Nat.mod_mul_left_mod s a b).symm
  rw [h1, h2, Nat.mul_comm (s % (a * b) / b) b]
  exact (Nat.div_add_mod (s % (a * b)) b).symm

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledDecomp {N D t : ℕ} (hD : 0 < D) (hdvd : D ∣ N) (ht : t < 3 * N ^ 3) :
    ∃ jjIdx kkIdx i jOff kOff r,
      jjIdx < N / D ∧ kkIdx < N / D ∧ i < N ∧ jOff < D ∧ kOff < D ∧ r < 3 ∧
      t = tiledPos N D jjIdx kkIdx i jOff kOff r := by
  set q := N / D with hq_def
  have hqD : q * D = N := Nat.div_mul_cancel hdvd
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0] at ht
    simp at ht
  have hq : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, zero_mul] at hqD
    omega
  have hpow : q * (q * (N * (D * D))) = N ^ 3 := by
    calc q * (q * (N * (D * D))) = (q * D) * (q * D) * N := by ring
      _ = N * N * N := by rw [hqD]
      _ = N ^ 3 := by ring
  set s := t / 3
  have hstep_lt : s < q * (q * (N * (D * D))) := by omega
  refine ⟨s / (q * (N * (D * D))), (s / (N * (D * D))) % q, (s / (D * D)) % N,
    (s / D) % D, s % D, t % 3,
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
    Nat.mod_lt _ hq, Nat.mod_lt _ hN, Nat.mod_lt _ hD, Nat.mod_lt _ hD,
    Nat.mod_lt _ (by omega), ?_⟩
  unfold tiledPos
  rw [← hq_def]
  have e1 : s = s / (q * (N * (D * D))) * (q * (N * (D * D))) + s % (q * (N * (D * D))) := by
    have := Nat.div_add_mod s (q * (N * (D * D))); linarith
  have e2 : s % (q * (N * (D * D))) =
      (s / (N * (D * D)) % q) * (N * (D * D)) + s % (N * (D * D)) :=
    mod_mul_decomp s q (N * (D * D))
  have e3 : s % (N * (D * D)) =
      (s / (D * D) % N) * (D * D) + s % (D * D) :=
    mod_mul_decomp s N (D * D)
  have e4 : s % (D * D) = (s / D % D) * D + s % D :=
    mod_mul_decomp s D D
  have hs : s = (((s / (q * (N * (D * D))) * q + s / (N * (D * D)) % q) * N +
      s / (D * D) % N) * D + s / D % D) * D + s % D := by
    calc s = s / (q * (N * (D * D))) * (q * (N * (D * D))) + s % (q * (N * (D * D))) := e1
      _ = s / (q * (N * (D * D))) * (q * (N * (D * D))) +
            ((s / (N * (D * D)) % q) * (N * (D * D)) + s % (N * (D * D))) := by rw [e2]
      _ = s / (q * (N * (D * D))) * (q * (N * (D * D))) +
            ((s / (N * (D * D)) % q) * (N * (D * D)) +
              ((s / (D * D) % N) * (D * D) + s % (D * D))) := by rw [e3]
      _ = s / (q * (N * (D * D))) * (q * (N * (D * D))) +
            ((s / (N * (D * D)) % q) * (N * (D * D)) +
              ((s / (D * D) % N) * (D * D) + ((s / D % D) * D + s % D))) := by rw [e4]
      _ = _ := by ring
  have e5 : t = 3 * s + t % 3 := by omega
  conv_lhs => rw [e5, hs]

private theorem lex_mul_lt_iff {B a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B) :
    a₁ * B + b₁ < a₂ * B + b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  constructor
  · intro h
    by_cases hlt : a₁ < a₂
    · exact Or.inl hlt
    · have heq : a₁ = a₂ := by
        by_contra hne
        have : a₂ + 1 ≤ a₁ := by omega
        nlinarith
      subst heq
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (h | ⟨rfl, h⟩)
    · have : a₁ + 1 ≤ a₂ := h; nlinarith
    · omega

private theorem lex_mul_eq_iff {B a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B) :
    a₁ * B + b₁ = a₂ * B + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h1 : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : a₁ + 1 ≤ a₂ := hlt; nlinarith
      · have : a₂ + 1 ≤ a₁ := hlt; nlinarith
    subst h1; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem lex_step {P Q R S : Prop} :
    (P ∨ Q ∧ R) ∨ (Q ∧ S) ↔ P ∨ Q ∧ (R ∨ S) := by tauto

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledPos_lt_iff {N D jj₁ kk₁ i₁ j₁ k₁ r₁ jj₂ kk₂ i₂ j₂ k₂ r₂ : ℕ}
    (hkk₁ : kk₁ < N / D) (hi₁ : i₁ < N) (hj₁ : j₁ < D) (hk₁ : k₁ < D) (hr₁ : r₁ < 3)
    (hkk₂ : kk₂ < N / D) (hi₂ : i₂ < N) (hj₂ : j₂ < D) (hk₂ : k₂ < D) (hr₂ : r₂ < 3) :
    tiledPos N D jj₁ kk₁ i₁ j₁ k₁ r₁ < tiledPos N D jj₂ kk₂ i₂ j₂ k₂ r₂ ↔
      jj₁ < jj₂ ∨ (jj₁ = jj₂ ∧ (kk₁ < kk₂ ∨ (kk₁ = kk₂ ∧ (i₁ < i₂ ∨
        (i₁ = i₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧ (k₁ < k₂ ∨ (k₁ = k₂ ∧ r₁ < r₂))))))))) := by
  unfold tiledPos
  have h0 : ∀ a b, 3 * a + b = a * 3 + b := fun a b ↦ by ring
  rw [h0, h0, lex_mul_lt_iff hr₁ hr₂,
    lex_mul_lt_iff hk₁ hk₂, lex_mul_eq_iff hk₁ hk₂, and_assoc, lex_step,
    lex_mul_lt_iff hj₁ hj₂, lex_mul_eq_iff hj₁ hj₂, and_assoc, lex_step,
    lex_mul_lt_iff hi₁ hi₂, lex_mul_eq_iff hi₁ hi₂, and_assoc, lex_step,
    lex_mul_lt_iff hkk₁ hkk₂, lex_mul_eq_iff hkk₁ hkk₂, and_assoc, lex_step]

private theorem tiledMM_footprint_card_le (N D : ℕ) (hD : 0 < D) (hdvd : D ∣ N)
    (s : Finset ℕ) (hs : ∀ t ∈ s, t < 3 * N ^ 3) :
    (s.image (tiledMMIdx N D)).card ≤ 3 * N ^ 2 := by
  set U : Finset MMAddr :=
    ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.A p.1 p.2)) ∪
    (((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.B p.1 p.2)) ∪
     ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.C p.1 p.2)))
  have hsub : s.image (tiledMMIdx N D) ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    obtain ⟨jj, kk, i, jo, ko, r, hjj, hkk, hi, hjo, hko, hr, hteq⟩ :=
      tiledDecomp hD hdvd (hs t ht)
    have hqD : (N / D) * D = N := Nat.div_mul_cancel hdvd
    have hjj' : jj + 1 ≤ N / D := hjj
    have hkk' : kk + 1 ≤ N / D := hkk
    have hj_lt : jj * D + jo < N := by nlinarith
    have hk_lt : kk * D + ko < N := by nlinarith
    rw [hteq]
    have hrr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrr with rfl | rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).1]
      exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, jj * D + jo),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj_lt⟩, rfl⟩))
    · rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.1]
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, kk * D + ko),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hk_lt⟩, rfl⟩)
    · rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.2]
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(kk * D + ko, jj * D + jo),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt, Finset.mem_range.mpr hj_lt⟩, rfl⟩))
  have hcardU : U.card ≤ 3 * N ^ 2 := by
    calc U.card ≤ ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.A p.1 p.2)).card +
        (((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.B p.1 p.2)).card +
         ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.C p.1 p.2)).card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ N * N + (N * N + N * N) := by
        have hA : ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.A p.1 p.2)).card ≤
            N * N := Finset.card_image_le.trans (by simp)
        have hB : ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.B p.1 p.2)).card ≤
            N * N := Finset.card_image_le.trans (by simp)
        have hC : ((Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.C p.1 p.2)).card ≤
            N * N := Finset.card_image_le.trans (by simp)
        omega
      _ = 3 * N ^ 2 := by ring
  exact (Finset.card_le_card hsub).trans hcardU

private theorem tiled_mul_inj {D a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < D) (hb₂ : b₂ < D)
    (heq : a₁ * D + b₁ = a₂ * D + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : a₁ + 1 ≤ a₂ := h; nlinarith
    · have : a₂ + 1 ≤ a₁ := h; nlinarith
  subst h1
  exact ⟨rfl, by omega⟩

private theorem prevAccess_tiledPos_eq_none {N D jj kk i jo ko r : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hkk : kk < N / D) (hi : i < N) (hjo : jo < D) (hko : ko < D) (hr : r < 3)
    (hne : ∀ jjs kks is jos kos rs, jjs < N / D → kks < N / D → is < N → jos < D → kos < D →
      rs < 3 →
      (jjs < jj ∨ (jjs = jj ∧ (kks < kk ∨ (kks = kk ∧ (is < i ∨ (is = i ∧ (jos < jo ∨
        (jos = jo ∧ (kos < ko ∨ (kos = ko ∧ rs < r)))))))))) →
      tiledMMIdx N D (tiledPos N D jjs kks is jos kos rs) ≠
        tiledMMIdx N D (tiledPos N D jj kk i jo ko r)) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj kk i jo ko r) = none := by
  rw [prevAccess_eq_none_iff]
  intro ht s hs
  have hs_lt : s < 3 * N ^ 3 := by
    simp only [tiledMMTrace, List.length_map, List.length_range] at ht; omega
  obtain ⟨jjs, kks, is, jos, kos, rs, hjjs, hkks, his, hjos, hkos, hrs, hseq⟩ :=
    tiledDecomp hD hdvd hs_lt
  have hord := (tiledPos_lt_iff hkks his hjos hkos hrs hkk hi hjo hko hr).mp (hseq ▸ hs)
  simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
  rw [hseq]
  exact hne jjs kks is jos kos rs hjjs hkks his hjos hkos hrs hord

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledB_zero {N D jj kk jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hN : 0 < N) (hjo : jo < D) (hko : ko < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj kk 0 jo ko 2) = none := by
  refine prevAccess_tiledPos_eq_none hD hdvd hkk hN hjo hko (by omega)
    fun jjs kks is jos kos rs hjjs hkks his hjos hkos hrs hord ↦ ?_
  rw [(tiledMMIdx_pos hD hdvd hjj hkk hN hjo hko).2.2]
  have hrr : rs = 0 ∨ rs = 1 ∨ rs = 2 := by omega
  rcases hrr with rfl | rfl | rfl
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).1]; exact MMAddr.noConfusion
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.1]; exact MMAddr.noConfusion
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.2]
    intro heq; injection heq with hk_eq hj_eq
    rcases tiled_mul_inj hkos hko hk_eq with ⟨rfl, rfl⟩
    rcases tiled_mul_inj hjos hjo hj_eq with ⟨rfl, rfl⟩
    rcases hord with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;> omega

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledB_succ {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i + 1 < N) (hjo : jo < D) (hko : ko < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj kk (i + 1) jo ko 2) =
      some (tiledPos N D jj kk i jo ko 2) := by
  have ht_lt : tiledPos N D jj kk (i + 1) jo ko 2 < (tiledMMTrace N D).length := by
    simp only [tiledMMTrace, List.length_map, List.length_range]
    exact tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  have hs_lt : tiledPos N D jj kk i jo ko 2 < tiledPos N D jj kk (i + 1) jo ko 2 :=
    (tiledPos_lt_iff hkk (by omega) hjo hko (by omega) hkk hi hjo hko (by omega)).mpr
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self i)⟩⟩)
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd hjj hkk (by omega) hjo hko).2.2,
      (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.2]
  · intro r hsr hrt
    have hr_lt : r < 3 * N ^ 3 := by
      simp only [tiledMMTrace, List.length_map, List.length_range] at ht_lt; omega
    obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hreq⟩ :=
      tiledDecomp hD hdvd hr_lt
    have h1 := (tiledPos_lt_iff hkk (by omega) hjo hko (by omega) hkkr hir hjor hkor hrr).mp
      (hreq ▸ hsr)
    have h2 := (tiledPos_lt_iff hkkr hir hjor hkor hrr hkk hi hjo hko (by omega)).mp (hreq ▸ hrt)
    simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [hreq, (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.2]
    have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
    rcases hrr' with rfl | rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]
      intro heq; injection heq with hk_eq hj_eq
      rcases tiled_mul_inj hkor hko hk_eq with ⟨rfl, rfl⟩
      rcases tiled_mul_inj hjor hjo hj_eq with ⟨rfl, rfl⟩
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩⟩⟩ <;> omega

private lemma mem_image_Icc_tiledMMIdx {N D a b : ℕ} {x : MMAddr}
    (hD : 0 < D) (hdvd : D ∣ N) (hb : b < 3 * N ^ 3)
    (hx : x ∈ (Finset.Icc a b).image (tiledMMIdx N D)) :
    ∃ jjr kkr ir jor kor rr,
      jjr < N / D ∧ kkr < N / D ∧ ir < N ∧ jor < D ∧ kor < D ∧ rr < 3 ∧
      ¬ tiledPos N D jjr kkr ir jor kor rr < a ∧
      ¬ b < tiledPos N D jjr kkr ir jor kor rr ∧
      x = tiledMMIdx N D (tiledPos N D jjr kkr ir jor kor rr) := by
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  rcases Finset.mem_Icc.mp hr with ⟨hlo, hhi⟩
  obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hreq⟩ :=
    tiledDecomp hD hdvd (Nat.lt_of_le_of_lt hhi hb)
  exact ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr,
    by rw [← hreq]; omega, by rw [← hreq]; omega, by rw [hreq]⟩

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledB_rd_bounds {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i + 1 < N) (hjo : jo < D) (hko : ko < D) :
    D * D ≤ ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo ko 2) |>.take
      (tiledPos N D jj kk (i + 1) jo ko 2 - tiledPos N D jj kk i jo ko 2 + 1)).toFinset.card ∧
    ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo ko 2) |>.take
      (tiledPos N D jj kk (i + 1) jo ko 2 - tiledPos N D jj kk i jo ko 2 + 1)).toFinset.card ≤
      D * D + 4 * D := by
  have hs_le : tiledPos N D jj kk i jo ko 2 ≤ tiledPos N D jj kk (i + 1) jo ko 2 :=
    (tiledPos_lt_iff hkk (by omega) hjo hko (by omega) hkk hi hjo hko (by omega)).mpr
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self i)⟩⟩) |>.le
  have ht_lt : tiledPos N D jj kk (i + 1) jo ko 2 < 3 * N ^ 3 :=
    tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  rw [tiledMMTrace, slice_toFinset_map_range (3 * N ^ 3) (tiledMMIdx N D) hs_le ht_lt]
  let SB : Finset MMAddr := (Finset.range D ×ˢ Finset.range D).image
    (fun p ↦ MMAddr.B (kk * D + p.1) (jj * D + p.2))
  let SA : Finset MMAddr := ({i, i + 1} ×ˢ Finset.range D).image
    (fun p ↦ MMAddr.A p.1 (kk * D + p.2))
  let SC : Finset MMAddr := ({i, i + 1} ×ˢ Finset.range D).image
    (fun p ↦ MMAddr.C p.1 (jj * D + p.2))
  constructor
  · have hsub : SB ⊆ (Finset.Icc (tiledPos N D jj kk i jo ko 2)
        (tiledPos N D jj kk (i + 1) jo ko 2)).image (tiledMMIdx N D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨k', j'⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hk', hj'⟩
      rw [Finset.mem_range] at hk' hj'
      by_cases hge : jo * D + ko ≤ j' * D + k'
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i j' k' 2,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk (by omega) hj' hk').2.2⟩
        · unfold tiledPos; nlinarith
        · exact (tiledPos_lt_iff hkk (by omega) hj' hk' (by omega) hkk hi hjo hko (by omega)).mpr
            (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self i)⟩⟩) |>.le
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk (i + 1) j' k' 2,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk hi hj' hk').2.2⟩
        · exact (tiledPos_lt_iff hkk (by omega) hjo hko (by omega) hkk hi hj' hk' (by omega)).mpr
            (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self i)⟩⟩) |>.le
        · unfold tiledPos; nlinarith
    have hcB : SB.card = D * D := by
      rw [Finset.card_image_of_injective _ (fun p q h ↦ by
        injection h with h1 h2; exact Prod.ext (by omega) (by omega)),
        Finset.card_product, Finset.card_range]
    exact hcB ▸ Finset.card_le_card hsub
  · have hsub : (Finset.Icc (tiledPos N D jj kk i jo ko 2)
        (tiledPos N D jj kk (i + 1) jo ko 2)).image (tiledMMIdx N D) ⊆ SB ∪ (SA ∪ SC) := by
      intro x hx
      obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hlo', hhi', hx_eq⟩ :=
        mem_image_Icc_tiledMMIdx hD hdvd ht_lt hx
      rw [tiledPos_lt_iff hkkr hir hjor hkor hrr hkk (by omega) hjo hko (by omega)] at hlo'
      rw [tiledPos_lt_iff hkk hi hjo hko (by omega) hkkr hir hjor hkor hrr] at hhi'
      push Not at hlo' hhi'
      have hjj_eq : jjr = jj := by have := hlo'.1; have := hhi'.1; omega
      subst hjj_eq
      have hkk_eq : kkr = kk := by have := (hlo'.2 rfl).1; have := (hhi'.2 rfl).1; omega
      subst hkk_eq
      have hir_cases : ir = i ∨ ir = i + 1 := by
        have := ((hlo'.2 rfl).2 rfl).1; have := ((hhi'.2 rfl).2 rfl).1; omega
      have hir_mem : ir ∈ ({i, i + 1} : Finset ℕ) := by simp [hir_cases]
      rw [hx_eq]
      have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
      rcases hrr' with rfl | rfl | rfl
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(ir, jor),
            Finset.mem_product.mpr ⟨hir_mem, Finset.mem_range.mpr hjor⟩, rfl⟩))
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(ir, kor),
            Finset.mem_product.mpr ⟨hir_mem, Finset.mem_range.mpr hkor⟩, rfl⟩))
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(kor, jor),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hkor, Finset.mem_range.mpr hjor⟩, rfl⟩)
    calc ((Finset.Icc _ _).image (tiledMMIdx N D)).card ≤ (SB ∪ (SA ∪ SC)).card :=
          Finset.card_le_card hsub
      _ ≤ SB.card + (SA.card + SC.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ D * D + (2 * D + 2 * D) := by
          have hcB : SB.card ≤ D * D := Finset.card_image_le.trans (by simp)
          have hcA : SA.card ≤ 2 * D := Finset.card_image_le.trans (by
            rw [Finset.card_product, Finset.card_range]
            exact Nat.mul_le_mul_right D Finset.card_le_two)
          have hcC : SC.card ≤ 2 * D := Finset.card_image_le.trans (by
            rw [Finset.card_product, Finset.card_range]
            exact Nat.mul_le_mul_right D Finset.card_le_two)
          omega
      _ = D * D + 4 * D := by ring

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledA_cold {N D kk i ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hkk : kk < N / D) (hi : i < N) (hko : ko < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D 0 kk i 0 ko 1) = none := by
  have hq : 0 < N / D := Nat.pos_of_ne_zero (by omega)
  refine prevAccess_tiledPos_eq_none hD hdvd hkk hi hD hko (by omega)
    fun jjs kks is jos kos rs hjjs hkks his hjos hkos hrs hord ↦ ?_
  rw [(tiledMMIdx_pos hD hdvd hq hkk hi hD hko).2.1]
  have hrr : rs = 0 ∨ rs = 1 ∨ rs = 2 := by omega
  rcases hrr with rfl | rfl | rfl
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).1]; exact MMAddr.noConfusion
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.1]
    intro heq; injection heq with hi_eq hk_eq
    subst hi_eq
    rcases tiled_mul_inj hkos hko hk_eq with ⟨rfl, rfl⟩
    rcases hord with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;> omega
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledA_within {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i < N) (hjo : jo + 1 < D) (hko : ko < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj kk i (jo + 1) ko 1) =
      some (tiledPos N D jj kk i jo ko 1) := by
  have ht_lt : tiledPos N D jj kk i (jo + 1) ko 1 < (tiledMMTrace N D).length := by
    simp only [tiledMMTrace, List.length_map, List.length_range]
    exact tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  have hs_lt : tiledPos N D jj kk i jo ko 1 < tiledPos N D jj kk i (jo + 1) ko 1 :=
    (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk hi hjo hko (by omega)).mpr
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self jo)⟩⟩⟩)
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd hjj hkk hi (by omega) hko).2.1,
      (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.1]
  · intro r hsr hrt
    have hr_lt : r < 3 * N ^ 3 := by
      simp only [tiledMMTrace, List.length_map, List.length_range] at ht_lt; omega
    obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hreq⟩ :=
      tiledDecomp hD hdvd hr_lt
    have h1 := (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkkr hir hjor hkor hrr).mp
      (hreq ▸ hsr)
    have h2 := (tiledPos_lt_iff hkkr hir hjor hkor hrr hkk hi hjo hko (by omega)).mp (hreq ▸ hrt)
    simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [hreq, (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).2.1]
    have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
    rcases hrr' with rfl | rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]
      intro heq; injection heq with hi_eq hk_eq
      subst hi_eq
      rcases tiled_mul_inj hkor hko hk_eq with ⟨rfl, rfl⟩
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩⟩⟩ <;> omega
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledA_within_rd_bounds {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i < N) (hjo : jo + 1 < D) (hko : ko < D) :
    2 * D ≤ ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo ko 1) |>.take
      (tiledPos N D jj kk i (jo + 1) ko 1 - tiledPos N D jj kk i jo ko 1 + 1)).toFinset.card ∧
    ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo ko 1) |>.take
      (tiledPos N D jj kk i (jo + 1) ko 1 - tiledPos N D jj kk i jo ko 1 + 1)).toFinset.card ≤
      2 * D + 2 := by
  have hs_le : tiledPos N D jj kk i jo ko 1 ≤ tiledPos N D jj kk i (jo + 1) ko 1 :=
    (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk hi hjo hko (by omega)).mpr
      (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self jo)⟩⟩⟩) |>.le
  have ht_lt : tiledPos N D jj kk i (jo + 1) ko 1 < 3 * N ^ 3 :=
    tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  rw [tiledMMTrace, slice_toFinset_map_range (3 * N ^ 3) (tiledMMIdx N D) hs_le ht_lt]
  let SA : Finset MMAddr := (Finset.range D).image (fun k' ↦ MMAddr.A i (kk * D + k'))
  let SB1 : Finset MMAddr := (Finset.Ico ko D).image
    (fun k' ↦ MMAddr.B (kk * D + k') (jj * D + jo))
  let SB2 : Finset MMAddr := (Finset.range ko).image
    (fun k' ↦ MMAddr.B (kk * D + k') (jj * D + (jo + 1)))
  let SC : Finset MMAddr :=
    {MMAddr.C i (jj * D + jo), MMAddr.C i (jj * D + (jo + 1))}
  constructor
  · have hsub : SA ∪ (SB1 ∪ SB2) ⊆ (Finset.Icc (tiledPos N D jj kk i jo ko 1)
        (tiledPos N D jj kk i (jo + 1) ko 1)).image (tiledMMIdx N D) := by
      intro x hx
      simp only [Finset.mem_union, SA, SB1, SB2, Finset.mem_image, Finset.mem_range,
        Finset.mem_Ico] at hx
      rcases hx with ⟨k', hk', rfl⟩ | ⟨k', ⟨hkk', hk'⟩, rfl⟩ | ⟨k', hk', rfl⟩
      · by_cases hle : ko ≤ k'
        · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i jo k' 1,
            Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk hi (by omega) hk').2.1⟩
          · unfold tiledPos; omega
          · unfold tiledPos; nlinarith
        · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i (jo + 1) k' 1,
            Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hk').2.1⟩
          · unfold tiledPos; nlinarith
          · unfold tiledPos; omega
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i jo k' 2,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk hi (by omega) hk').2.2⟩
        · unfold tiledPos; omega
        · unfold tiledPos; nlinarith
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i (jo + 1) k' 2,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, (tiledMMIdx_pos hD hdvd hjj hkk hi hjo (by omega)).2.2⟩
        · unfold tiledPos; nlinarith
        · unfold tiledPos; omega
    have hd1 : Disjoint SA (SB1 ∪ SB2) := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [SA, SB1, SB2, Finset.mem_union, Finset.mem_image] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact MMAddr.noConfusion h
    have hd2 : Disjoint SB1 SB2 := by
      rw [Finset.disjoint_left]; intro x hx hy
      simp only [SB1, SB2, Finset.mem_image] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩
      injection h with _ h2; omega
    have hcard : (SA ∪ (SB1 ∪ SB2)).card = 2 * D := by
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      have hA : SA.card = D := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with _ h2; omega),
          Finset.card_range]
      have hB1 : SB1.card = D - ko := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h1 _; omega),
          Nat.card_Ico]
      have hB2 : SB2.card = ko := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h with h1 _; omega),
          Finset.card_range]
      omega
    exact hcard ▸ Finset.card_le_card hsub
  · have hsub : (Finset.Icc (tiledPos N D jj kk i jo ko 1)
        (tiledPos N D jj kk i (jo + 1) ko 1)).image (tiledMMIdx N D) ⊆
        SA ∪ ((SB1 ∪ SB2) ∪ SC) := by
      intro x hx
      obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hlo', hhi', hx_eq⟩ :=
        mem_image_Icc_tiledMMIdx hD hdvd ht_lt hx
      rw [tiledPos_lt_iff hkkr hir hjor hkor hrr hkk hi (by omega) hko (by omega)] at hlo'
      rw [tiledPos_lt_iff hkk hi hjo hko (by omega) hkkr hir hjor hkor hrr] at hhi'
      push Not at hlo' hhi'
      have hjj_eq : jjr = jj := by have := hlo'.1; have := hhi'.1; omega
      subst hjj_eq
      have hkk_eq : kkr = kk := by have := (hlo'.2 rfl).1; have := (hhi'.2 rfl).1; omega
      subst hkk_eq
      have hir_eq : ir = i := by
        have := ((hlo'.2 rfl).2 rfl).1; have := ((hhi'.2 rfl).2 rfl).1; omega
      subst hir_eq
      have hjor_cases : jor = jo ∨ jor = jo + 1 := by
        have := (((hlo'.2 rfl).2 rfl).2 rfl).1; have := (((hhi'.2 rfl).2 rfl).2 rfl).1; omega
      rw [hx_eq]
      have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
      rcases hrr' with rfl | rfl | rfl
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [SC, hjor_cases]))
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨kor, Finset.mem_range.mpr hkor, rfl⟩)
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]
        rcases hjor_cases with rfl | rfl
        · have hkge : ko ≤ kor := by
            have := ((((hlo'.2 rfl).2 rfl).2 rfl).2 rfl).1; omega
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨kor, Finset.mem_Ico.mpr ⟨hkge, hkor⟩, rfl⟩)))
        · have hklt : kor < ko := by
            have h1 := ((((hhi'.2 rfl).2 rfl).2 rfl).2 rfl).1
            have h2 := ((((hhi'.2 rfl).2 rfl).2 rfl).2 rfl).2
            by_contra hge
            have hkeq : kor = ko := by omega
            have := h2 hkeq.symm; omega
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨kor, Finset.mem_range.mpr hklt, rfl⟩)))
    calc ((Finset.Icc _ _).image (tiledMMIdx N D)).card ≤ (SA ∪ ((SB1 ∪ SB2) ∪ SC)).card :=
          Finset.card_le_card hsub
      _ ≤ SA.card + (SB1.card + SB2.card + SC.card) := by
          have h1 := Finset.card_union_le SA ((SB1 ∪ SB2) ∪ SC)
          have h2 := Finset.card_union_le (SB1 ∪ SB2) SC
          have h3 := Finset.card_union_le SB1 SB2
          omega
      _ ≤ D + ((D - ko) + ko + 2) := by
          have hA : SA.card ≤ D := Finset.card_image_le.trans (by simp)
          have hB1 : SB1.card ≤ D - ko := Finset.card_image_le.trans (by simp)
          have hB2 : SB2.card ≤ ko := Finset.card_image_le.trans (by simp)
          have hC : SC.card ≤ 2 := Finset.card_le_two
          omega
      _ = 2 * D + 2 := by omega

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledA_cross {N D jj kk i ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj + 1 < N / D) (hkk : kk < N / D) (hi : i < N) (hko : ko < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D (jj + 1) kk i 0 ko 1) =
      some (tiledPos N D jj kk i (D - 1) ko 1) := by
  have ht_lt : tiledPos N D (jj + 1) kk i 0 ko 1 < (tiledMMTrace N D).length := by
    simp only [tiledMMTrace, List.length_map, List.length_range]
    exact tiledPos_lt hD hdvd hjj hkk hi hD hko (by omega)
  have hs_lt : tiledPos N D jj kk i (D - 1) ko 1 < tiledPos N D (jj + 1) kk i 0 ko 1 :=
    (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk hi hD hko (by omega)).mpr
      (Or.inl (Nat.lt_succ_self jj))
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd (by omega) hkk hi (by omega) hko).2.1,
      (tiledMMIdx_pos hD hdvd hjj hkk hi hD hko).2.1]
  · intro r hsr hrt
    have hr_lt : r < 3 * N ^ 3 := by
      simp only [tiledMMTrace, List.length_map, List.length_range] at ht_lt; omega
    obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hreq⟩ :=
      tiledDecomp hD hdvd hr_lt
    have h1 := (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkkr hir hjor hkor hrr).mp
      (hreq ▸ hsr)
    have h2 := (tiledPos_lt_iff hkkr hir hjor hkor hrr hkk hi hD hko (by omega)).mp (hreq ▸ hrt)
    simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [hreq, (tiledMMIdx_pos hD hdvd hjj hkk hi hD hko).2.1]
    have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
    rcases hrr' with rfl | rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]
      intro heq; injection heq with hi_eq hk_eq
      subst hi_eq
      rcases tiled_mul_inj hkor hko hk_eq with ⟨rfl, rfl⟩
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩⟩⟩ <;> omega
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledA_cross_rd_bounds {N D jj kk i ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj + 1 < N / D) (hkk : kk < N / D) (hi : i < N) (hko : ko < D) :
    N ^ 2 ≤ ((tiledMMTrace N D).drop (tiledPos N D jj kk i (D - 1) ko 1) |>.take
      (tiledPos N D (jj + 1) kk i 0 ko 1 - tiledPos N D jj kk i (D - 1) ko 1 + 1)).toFinset.card ∧
    ((tiledMMTrace N D).drop (tiledPos N D jj kk i (D - 1) ko 1) |>.take
      (tiledPos N D (jj + 1) kk i 0 ko 1 - tiledPos N D jj kk i (D - 1) ko 1 + 1)).toFinset.card ≤
      3 * N ^ 2 := by
  have hs_le : tiledPos N D jj kk i (D - 1) ko 1 ≤ tiledPos N D (jj + 1) kk i 0 ko 1 :=
    (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk hi hD hko (by omega)).mpr
      (Or.inl (Nat.lt_succ_self jj)) |>.le
  have ht_lt : tiledPos N D (jj + 1) kk i 0 ko 1 < 3 * N ^ 3 :=
    tiledPos_lt hD hdvd hjj hkk hi hD hko (by omega)
  rw [tiledMMTrace, slice_toFinset_map_range (3 * N ^ 3) (tiledMMIdx N D) hs_le ht_lt]
  constructor
  · let SA : Finset MMAddr :=
      (Finset.range N ×ˢ Finset.range N).image (fun p ↦ MMAddr.A p.1 p.2)
    have hsub : SA ⊆ (Finset.Icc (tiledPos N D jj kk i (D - 1) ko 1)
        (tiledPos N D (jj + 1) kk i 0 ko 1)).image (tiledMMIdx N D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨i', k'⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hi', hk'⟩
      rw [Finset.mem_range] at hi' hk'
      let kk' := k' / D
      let ko' := k' % D
      have hkk' : kk' < N / D :=
        Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, Nat.div_mul_cancel hdvd])
      have hko' : ko' < D := Nat.mod_lt _ hD
      have hk_eq : kk' * D + ko' = k' := by
        dsimp only [kk', ko']
        have := Nat.div_add_mod k' D
        rw [Nat.mul_comm] at this
        exact this
      by_cases hgt : (kk < kk') ∨ (kk = kk' ∧ (i < i' ∨ (i = i' ∧ ko ≤ ko')))
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk' i' (D - 1) ko' 1,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · rcases hgt with h | ⟨rfl, h | ⟨rfl, h⟩⟩
          · exact (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk' hi' (by omega) hko'
              (by omega)).mpr (Or.inr ⟨rfl, Or.inl h⟩) |>.le
          · exact (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk hi' (by omega) hko'
              (by omega)).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩) |>.le
          · unfold tiledPos; omega
        · exact (tiledPos_lt_iff hkk' hi' (by omega) hko' (by omega) hkk hi hD hko (by omega)).mpr
            (Or.inl (Nat.lt_succ_self jj)) |>.le
        · rw [(tiledMMIdx_pos hD hdvd (by omega) hkk' hi' (by omega) hko').2.1, hk_eq]
      · refine Finset.mem_image.mpr ⟨tiledPos N D (jj + 1) kk' i' 0 ko' 1,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · exact (tiledPos_lt_iff hkk hi (by omega) hko (by omega) hkk' hi' hD hko' (by omega)).mpr
            (Or.inl (Nat.lt_succ_self jj)) |>.le
        · push Not at hgt
          by_cases hlt1 : kk' < kk
          · exact (tiledPos_lt_iff hkk' hi' hD hko' (by omega) hkk hi hD hko (by omega)).mpr
              (Or.inr ⟨rfl, Or.inl hlt1⟩) |>.le
          · have hkeq : kk' = kk := by omega
            subst hkeq
            by_cases hlt2 : i' < i
            · exact (tiledPos_lt_iff hkk hi' hD hko' (by omega) hkk hi hD hko (by omega)).mpr
                (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt2⟩⟩) |>.le
            · have hieq : i' = i := by have := (hgt.2 rfl).1; omega
              subst hieq
              have hko_le : ko' < ko := (hgt.2 rfl).2 rfl
              unfold tiledPos; omega
        · rw [(tiledMMIdx_pos hD hdvd hjj hkk' hi' hD hko').2.1, hk_eq]
    have hcA : SA.card = N ^ 2 := by
      rw [Finset.card_image_of_injective _ (fun p q h ↦ by
        injection h with h1 h2; exact Prod.ext h1 h2),
        Finset.card_product, Finset.card_range, sq]
    exact hcA ▸ Finset.card_le_card hsub
  · exact tiledMM_footprint_card_le N D hD hdvd _ (fun t ht ↦
      Nat.lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 ht_lt)

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledC_cold {N D jj i jo : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hi : i < N) (hjo : jo < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj 0 i jo 0 0) = none := by
  have hq : 0 < N / D := Nat.pos_of_ne_zero (by omega)
  refine prevAccess_tiledPos_eq_none hD hdvd hq hi hjo hD (by omega)
    fun jjs kks is jos kos rs hjjs hkks his hjos hkos hrs hord ↦ ?_
  rw [(tiledMMIdx_pos hD hdvd hjj hq hi hjo hD).1]
  have hrr : rs = 0 ∨ rs = 1 ∨ rs = 2 := by omega
  rcases hrr with rfl | rfl | rfl
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).1]
    intro heq; injection heq with hi_eq hj_eq
    subst hi_eq
    rcases tiled_mul_inj hjos hjo hj_eq with ⟨rfl, rfl⟩
    rcases hord with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;> omega
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.1]; exact MMAddr.noConfusion
  · rw [(tiledMMIdx_pos hD hdvd hjjs hkks his hjos hkos).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledC_within {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i < N) (hjo : jo < D) (hko : ko + 1 < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj kk i jo (ko + 1) 0) =
      some (tiledPos N D jj kk i jo ko 0) := by
  have ht_lt : tiledPos N D jj kk i jo (ko + 1) 0 < (tiledMMTrace N D).length := by
    simp only [tiledMMTrace, List.length_map, List.length_range]
    exact tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  have hs_lt : tiledPos N D jj kk i jo ko 0 < tiledPos N D jj kk i jo (ko + 1) 0 := by
    unfold tiledPos; omega
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo (by omega)).1,
      (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).1]
  · intro r hsr hrt
    have hcases : r = tiledPos N D jj kk i jo ko 1 ∨ r = tiledPos N D jj kk i jo ko 2 := by
      unfold tiledPos at hsr hrt ⊢; omega
    simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko).1]
    rcases hcases with rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo (by omega)).2.1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjj hkk hi hjo (by omega)).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledC_within_rd_eq {N D jj kk i jo ko : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk < N / D) (hi : i < N) (hjo : jo < D) (hko : ko + 1 < D) :
    ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo ko 0) |>.take
      (tiledPos N D jj kk i jo (ko + 1) 0 -
        tiledPos N D jj kk i jo ko 0 + 1)).toFinset.card = 3 := by
  have hs_le : tiledPos N D jj kk i jo ko 0 ≤ tiledPos N D jj kk i jo (ko + 1) 0 := by
    unfold tiledPos; omega
  have ht_lt : tiledPos N D jj kk i jo (ko + 1) 0 < 3 * N ^ 3 :=
    tiledPos_lt hD hdvd hjj hkk hi hjo hko (by omega)
  rw [tiledMMTrace, slice_toFinset_map_range (3 * N ^ 3) (tiledMMIdx N D) hs_le ht_lt]
  have hdiff : tiledPos N D jj kk i jo (ko + 1) 0 = tiledPos N D jj kk i jo ko 0 + 3 := by
    unfold tiledPos; omega
  have h1 : tiledPos N D jj kk i jo ko 0 + 1 = tiledPos N D jj kk i jo ko 1 := by
    unfold tiledPos; omega
  have h2 : tiledPos N D jj kk i jo ko 0 + 2 = tiledPos N D jj kk i jo ko 2 := by
    unfold tiledPos; omega
  have hicc : Finset.Icc (tiledPos N D jj kk i jo ko 0) (tiledPos N D jj kk i jo (ko + 1) 0) =
      {tiledPos N D jj kk i jo ko 0, tiledPos N D jj kk i jo ko 1,
       tiledPos N D jj kk i jo ko 2, tiledPos N D jj kk i jo (ko + 1) 0} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hicc, Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  have hp0 := tiledMMIdx_pos hD hdvd hjj hkk hi hjo (by omega : ko < D)
  have hp1 := tiledMMIdx_pos hD hdvd hjj hkk hi hjo hko
  rw [hp0.1, hp0.2.1, hp0.2.2, hp1.1]
  have hmem : MMAddr.C i (jj * D + jo) ∈
      ({MMAddr.A i (kk * D + ko), MMAddr.B (kk * D + ko) (jj * D + jo),
        MMAddr.C i (jj * D + jo)} : Finset MMAddr) := by simp
  rw [Finset.insert_eq_of_mem hmem]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem prevAccess_tiledC_cross {N D jj kk i jo : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk + 1 < N / D) (hi : i < N) (hjo : jo < D) :
    prevAccess (tiledMMTrace N D) (tiledPos N D jj (kk + 1) i jo 0 0) =
      some (tiledPos N D jj kk i jo (D - 1) 0) := by
  have ht_lt : tiledPos N D jj (kk + 1) i jo 0 0 < (tiledMMTrace N D).length := by
    simp only [tiledMMTrace, List.length_map, List.length_range]
    exact tiledPos_lt hD hdvd hjj hkk hi hjo hD (by omega)
  have hs_lt : tiledPos N D jj kk i jo (D - 1) 0 < tiledPos N D jj (kk + 1) i jo 0 0 :=
    (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) hkk hi hjo hD (by omega)).mpr
      (Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self kk)⟩)
  rw [prevAccess_eq_some_iff]
  refine ⟨ht_lt, hs_lt, ?_, ?_⟩
  · simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [(tiledMMIdx_pos hD hdvd hjj (by omega) hi hjo (by omega)).1,
      (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hD).1]
  · intro r hsr hrt
    have hr_lt : r < 3 * N ^ 3 := by
      simp only [tiledMMTrace, List.length_map, List.length_range] at ht_lt; omega
    obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hreq⟩ :=
      tiledDecomp hD hdvd hr_lt
    have h1 := (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) hkkr hir hjor hkor hrr).mp
      (hreq ▸ hsr)
    have h2 := (tiledPos_lt_iff hkkr hir hjor hkor hrr hkk hi hjo hD (by omega)).mp (hreq ▸ hrt)
    simp only [tiledMMTrace, List.getElem_map, List.getElem_range]
    rw [hreq, (tiledMMIdx_pos hD hdvd hjj hkk hi hjo hD).1]
    have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
    rcases hrr' with rfl | rfl | rfl
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]
      intro heq; injection heq with hi_eq hj_eq
      subst hi_eq
      rcases tiled_mul_inj hjor hjo hj_eq with ⟨rfl, rfl⟩
      rcases h1 with h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h | ⟨_, h⟩⟩⟩⟩⟩ <;>
        rcases h2 with g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g | ⟨_, g⟩⟩⟩⟩⟩ <;> omega
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]; exact MMAddr.noConfusion
    · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]; exact MMAddr.noConfusion

/-- Helper lemma for tiled MM trace indexing and reuse distances. -/
theorem tiledC_cross_rd_bounds {N D jj kk i jo : ℕ}
    (hD : 0 < D) (hdvd : D ∣ N)
    (hjj : jj < N / D) (hkk : kk + 1 < N / D) (hi : i < N) (hjo : jo < D) :
    N * D ≤ ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo (D - 1) 0) |>.take
      (tiledPos N D jj (kk + 1) i jo 0 0 - tiledPos N D jj kk i jo (D - 1) 0 + 1)).toFinset.card ∧
    ((tiledMMTrace N D).drop (tiledPos N D jj kk i jo (D - 1) 0) |>.take
      (tiledPos N D jj (kk + 1) i jo 0 0 - tiledPos N D jj kk i jo (D - 1) 0 + 1)).toFinset.card ≤
      min (3 * N ^ 2) (3 * N * D + 2 * D ^ 2) := by
  have hs_le : tiledPos N D jj kk i jo (D - 1) 0 ≤ tiledPos N D jj (kk + 1) i jo 0 0 :=
    (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) hkk hi hjo hD (by omega)).mpr
      (Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self kk)⟩) |>.le
  have ht_lt : tiledPos N D jj (kk + 1) i jo 0 0 < 3 * N ^ 3 :=
    tiledPos_lt hD hdvd hjj hkk hi hjo hD (by omega)
  rw [tiledMMTrace, slice_toFinset_map_range (3 * N ^ 3) (tiledMMIdx N D) hs_le ht_lt]
  let SC : Finset MMAddr :=
    (Finset.range N ×ˢ Finset.range D).image (fun p ↦ MMAddr.C p.1 (jj * D + p.2))
  let SA : Finset MMAddr :=
    (Finset.range N ×ˢ ({kk, kk + 1} ×ˢ Finset.range D)).image
      (fun p ↦ MMAddr.A p.1 (p.2.1 * D + p.2.2))
  let SB : Finset MMAddr :=
    (({kk, kk + 1} ×ˢ Finset.range D) ×ˢ Finset.range D).image
      (fun p ↦ MMAddr.B (p.1.1 * D + p.1.2) (jj * D + p.2))
  constructor
  · have hsub : SC ⊆ (Finset.Icc (tiledPos N D jj kk i jo (D - 1) 0)
        (tiledPos N D jj (kk + 1) i jo 0 0)).image (tiledMMIdx N D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨i', jo'⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hi', hjo'⟩
      rw [Finset.mem_range] at hi' hjo'
      by_cases hge : (i < i') ∨ (i = i' ∧ jo ≤ jo')
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj kk i' jo' (D - 1) 0,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          (tiledMMIdx_pos hD hdvd hjj (by omega) hi' hjo' (by omega)).1⟩
        · rcases hge with h | ⟨rfl, h⟩
          · exact (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) (by omega) hi' hjo'
              (by omega) (by omega)).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩) |>.le
          · by_cases hlt : jo < jo'
            · exact (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) (by omega) hi hjo'
                (by omega) (by omega)).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩⟩)
                |>.le
            · have : jo = jo' := by omega
              subst this; exact le_rfl
        · exact (tiledPos_lt_iff (by omega) hi' hjo' (by omega) (by omega) hkk hi hjo hD
            (by omega)).mpr (Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self kk)⟩) |>.le
      · refine Finset.mem_image.mpr ⟨tiledPos N D jj (kk + 1) i' jo' 0 0,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          (tiledMMIdx_pos hD hdvd hjj hkk hi' hjo' hD).1⟩
        · exact (tiledPos_lt_iff (by omega) hi hjo (by omega) (by omega) hkk hi' hjo' hD
            (by omega)).mpr (Or.inr ⟨rfl, Or.inl (Nat.lt_succ_self kk)⟩) |>.le
        · push Not at hge
          by_cases hlt : i' < i
          · exact (tiledPos_lt_iff hkk hi' hjo' hD (by omega) hkk hi hjo hD (by omega)).mpr
              (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hlt⟩⟩) |>.le
          · have hieq : i' = i := by omega
            subst hieq
            have hjlt : jo' < jo := hge.2 rfl
            exact (tiledPos_lt_iff hkk hi hjo' hD (by omega) hkk hi hjo hD (by omega)).mpr
              (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl hjlt⟩⟩⟩) |>.le
    have hcC : SC.card = N * D := by
      rw [Finset.card_image_of_injective _ (fun p q h ↦ by
        injection h with h1 h2; exact Prod.ext h1 (by omega)),
        Finset.card_product, Finset.card_range, Finset.card_range]
    exact hcC ▸ Finset.card_le_card hsub
  · refine le_min (tiledMM_footprint_card_le N D hD hdvd _ (fun t ht ↦
      Nat.lt_of_le_of_lt (Finset.mem_Icc.mp ht).2 ht_lt)) ?_
    have hsub : (Finset.Icc (tiledPos N D jj kk i jo (D - 1) 0)
        (tiledPos N D jj (kk + 1) i jo 0 0)).image (tiledMMIdx N D) ⊆ SC ∪ (SA ∪ SB) := by
      intro x hx
      obtain ⟨jjr, kkr, ir, jor, kor, rr, hjjr, hkkr, hir, hjor, hkor, hrr, hlo', hhi', hx_eq⟩ :=
        mem_image_Icc_tiledMMIdx hD hdvd ht_lt hx
      rw [tiledPos_lt_iff hkkr hir hjor hkor hrr (by omega) hi hjo (by omega) (by omega)] at hlo'
      rw [tiledPos_lt_iff hkk hi hjo hD (by omega) hkkr hir hjor hkor hrr] at hhi'
      push Not at hlo' hhi'
      have hjj_eq : jjr = jj := by have := hlo'.1; have := hhi'.1; omega
      subst hjj_eq
      have hkkr_cases : kkr = kk ∨ kkr = kk + 1 := by
        have := (hlo'.2 rfl).1; have := (hhi'.2 rfl).1; omega
      have hkkr_mem : kkr ∈ ({kk, kk + 1} : Finset ℕ) := by simp [hkkr_cases]
      rw [hx_eq]
      have hrr' : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
      rcases hrr' with rfl | rfl | rfl
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(ir, jor),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hir, Finset.mem_range.mpr hjor⟩, rfl⟩)
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.1]
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(ir, (kkr, kor)),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hir,
              Finset.mem_product.mpr ⟨hkkr_mem, Finset.mem_range.mpr hkor⟩⟩, rfl⟩))
      · rw [(tiledMMIdx_pos hD hdvd hjjr hkkr hir hjor hkor).2.2]
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨((kkr, kor), jor),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hkkr_mem, Finset.mem_range.mpr hkor⟩,
              Finset.mem_range.mpr hjor⟩, rfl⟩))
    calc ((Finset.Icc _ _).image (tiledMMIdx N D)).card ≤ (SC ∪ (SA ∪ SB)).card :=
          Finset.card_le_card hsub
      _ ≤ SC.card + (SA.card + SB.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ N * D + (2 * N * D + 2 * D ^ 2) := by
          have hcC : SC.card ≤ N * D := Finset.card_image_le.trans (by simp)
          have hcA : SA.card ≤ 2 * N * D := Finset.card_image_le.trans (by
            simp only [Finset.card_product, Finset.card_range]
            have h2 : ({kk, kk + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
            nlinarith)
          have hcB : SB.card ≤ 2 * D ^ 2 := Finset.card_image_le.trans (by
            simp only [Finset.card_product, Finset.card_range]
            have h2 : ({kk, kk + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
            nlinarith)
          omega
      _ = 3 * N * D + 2 * D ^ 2 := by ring


end TiledMM

end Papers.arxiv_2203_02536
