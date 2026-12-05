module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2207_07532.Preliminaries

/-!
# Local Rainbow Colorings: Paths and Stars

This file formalizes the lower bounds on the local rainbow number $C(n, H)$ for the short path
$P_4$, stars $S_4$ and $S_t$ ($t \ge 5$), the auxiliary disconnected graphs $P_2 \sqcup K_2 \sqcup
K_2$ and $P_2 \sqcup P_2$ (together with arbitrary isolated-vertex extensions), and the resulting
lower bound for paths $P_t$ with $t \ge 5$.

## Main declarations

* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_five`:
  $n^{1/5} = O(C(n, P_4))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_starGraph_four_sum_bot`,
  `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_starGraph_four`:
  $n^{1/3} = O(C(n, S_4 \sqcup r K_1))$ and $n^{1/3} = O(C(n, S_4))$.
* `isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two_sum_bot`
  and `isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two`
  (in `Papers.arxiv_2207_07532`):
  $n^{1/3} = O(C(n, (P_2 \sqcup K_2 \sqcup K_2) \sqcup r K_1))$ and
  $n^{1/3} = O(C(n, P_2 \sqcup K_2 \sqcup K_2))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self_sum_bot`,
  `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self`:
  $n^{1/3} = O(C(n, (P_2 \sqcup P_2) \sqcup r K_1))$ and $n^{1/3} = O(C(n, P_2 \sqcup P_2))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph_of_five_le`:
  $n^{1/3} = O(C(n, P_t))$ for all $t \ge 5$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_starGraph`:
  $n^{1/2} = O(C(n, S_t))$ for all $t \ge 5$.

## Source correspondence

Formalizes Section 4.1 (, lines 286–300), Section 4.2 (,
lines 309–353, including Remarks , , and Section
), Theorem  items 1–2, and Theorem  of
Cheng and Xu, *Local Rainbow Colorings for Various Graphs*, `arXiv:2207.07532`
(`main.tex`).

## Formalization Notes

In Remark  (`main.tex`, line 328), applying
the pigeonhole principle to the $k^2$-coloring $e \mapsto (f_s(e), f_{s'}(e))$ yields two distinct
edges $e_1, e_2 \in M$ satisfying $f_s(e_1) = f_s(e_2)$ and $f_{s'}(e_1) = f_{s'}(e_2)$ rather than
the printed cross-coloring equality $f_s(e_1) = f_{s'}(e_1)$ and $f_s(e_2) = f_{s'}(e_2)$; the
stated bound $C(n, P_2 \sqcup K_2 \sqcup K_2) = \Omega(n^{1/3})$ holds as claimed (see
`README.md#formalization-notes` and `Papers.arxiv_2207_07532.Counterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section Helpers

private lemma not_hasLocalRainbowColoring_of_ge_three {W : Type*} {H : SimpleGraph W}
    {α c : ℝ} {N₀ : ℕ}
    (hc_three : ∀ n : ℕ, N₀ ≤ n → (3 : ℝ) ≤ c * (n : ℝ) ^ α)
    (hge3 : ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ c * (n : ℝ) ^ α →
      ¬ HasLocalRainbowColoring n H k) :
    ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ c * (n : ℝ) ^ α →
      ¬ HasLocalRainbowColoring n H k := by
  intro n hn k _ hkc hcol
  by_cases hk3 : 3 ≤ k
  · exact hge3 n hn k hk3 hkc hcol
  · exact hge3 n hn 3 le_rfl (hc_three n hn) (hcol.mono_colors (by omega))

private lemma exists_emb_mem_sdiff {V : Type*} (A S_used : Finset V) {r : ℕ}
    (hr : S_used.card + r ≤ A.card) :
    ∃ emb : Fin r ↪ V, ∀ j : Fin r, emb j ∈ A ∧ emb j ∉ S_used := by
  classical
  have hcard_le : A.card ≤ (A \ S_used).card + S_used.card := Finset.card_le_card_sdiff_add_card
  have hr_le : r ≤ (A \ S_used).card := by omega
  let e : Fin (A \ S_used).card ≃ {v : V // v ∈ A \ S_used} := (A \ S_used).equivFin.symm
  let emb : Fin r ↪ V :=
    ⟨fun j ↦ (e (Fin.castLE hr_le j)).1, fun j₁ j₂ heq ↦
      Fin.castLE_injective hr_le (e.injective (Subtype.ext heq))⟩
  refine ⟨emb, fun j ↦ ?_⟩
  exact Finset.mem_sdiff.mp (e (Fin.castLE hr_le j)).2

private lemma get_congr {V K : Type*} {C : TopEdgeLabeling V K}
    {u u' v v' : V} (hu : u = u') (hv : v = v') (h : u ≠ v) (h' : u' ≠ v') :
    C.get u v h = C.get u' v' h' := by
  subst hu hv
  rfl

private lemma get_copy_eq {W K : Type*} {n : ℕ} {H : SimpleGraph W}
    {f : Fin n → TopEdgeLabeling (Fin n) K} (T : H.Copy (⊤ : SimpleGraph (Fin n)))
    {w a b c d : W} {hab : T a ≠ T b} {hcd : T c ≠ T d}
    {v a' b' c' d' : Fin n} {hab' : a' ≠ b'} {hcd' : c' ≠ d'}
    (heq : (f v).get a' b' hab' = (f v).get c' d' hcd')
    (hw : T w = v) (ha : T a = a') (hb : T b = b') (hc : T c = c') (hd : T d = d') :
    (f (T w)).get (T a) (T b) hab = (f (T w)).get (T c) (T d) hcd := by
  rw [hw]
  exact (get_congr ha hb hab hab').trans (heq.trans (get_congr hc.symm hd.symm hcd' hcd))

private lemma get_copy_eq_comm_left {W K : Type*} {n : ℕ} {H : SimpleGraph W}
    {f : Fin n → TopEdgeLabeling (Fin n) K} (T : H.Copy (⊤ : SimpleGraph (Fin n)))
    {w a b c d : W} {hab : T a ≠ T b} {hcd : T c ≠ T d}
    {v a' b' c' d' : Fin n} {hab' : b' ≠ a'} {hcd' : c' ≠ d'}
    (heq : (f v).get b' a' hab' = (f v).get c' d' hcd')
    (hw : T w = v) (ha : T a = a') (hb : T b = b') (hc : T c = c') (hd : T d = d') :
    (f (T w)).get (T a) (T b) hab = (f (T w)).get (T c) (T d) hcd :=
  get_copy_eq T ((EdgeLabeling.get_comm b' a' hab'.symm).trans heq) hw ha hb hc hd

private lemma vec3_inj {V : Type*} {a₀ a₁ a₂ : V}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    Function.Injective ![a₀, a₁, a₂] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h12 | exact absurd hij.symm h12

private lemma vec5_inj {V : Type*} {a₀ a₁ a₂ a₃ a₄ : V}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h34 | exact absurd hij.symm h34

private lemma vec6_inj {V : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ : V}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h45 : a₄ ≠ a₅) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij h01 | exact absurd hij.symm h01
    | exact absurd hij h02 | exact absurd hij.symm h02
    | exact absurd hij h03 | exact absurd hij.symm h03
    | exact absurd hij h04 | exact absurd hij.symm h04
    | exact absurd hij h05 | exact absurd hij.symm h05
    | exact absurd hij h12 | exact absurd hij.symm h12
    | exact absurd hij h13 | exact absurd hij.symm h13
    | exact absurd hij h14 | exact absurd hij.symm h14
    | exact absurd hij h15 | exact absurd hij.symm h15
    | exact absurd hij h23 | exact absurd hij.symm h23
    | exact absurd hij h24 | exact absurd hij.symm h24
    | exact absurd hij h25 | exact absurd hij.symm h25
    | exact absurd hij h34 | exact absurd hij.symm h34
    | exact absurd hij h35 | exact absurd hij.symm h35
    | exact absurd hij h45 | exact absurd hij.symm h45

private lemma exists_star_base {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k ^ 2 ≤ n)
    (f : Fin n → TopEdgeLabeling (Fin n) (Fin k)) :
    ∃ (x s s' : Fin n) (A : Finset (Fin n)),
      s ≠ s' ∧ x ≠ s ∧ x ≠ s' ∧ x ∉ A ∧ s ∉ A ∧ s' ∉ A ∧
      (∀ (h₁ : x ≠ s) (h₂ : x ≠ s'), (f x).get x s h₁ = (f x).get x s' h₂) ∧
      (∀ p ∈ A, ∀ (h₁ : x ≠ s) (h₂ : x ≠ s'), (f p).get x s h₁ = (f p).get x s' h₂) ∧
      (n : ℝ) / (96 * (k : ℝ)) ≤ (A.card : ℝ) := by
  classical
  obtain ⟨x, S, P, hxS, hP_eq, _, hS_le, hmono, htriples⟩ := lemma_star hk hn f
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_ge18 : 18 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let R : Fin n × Fin n → Fin n → Prop :=
    fun q p ↦ ∃ (h₁ : x ≠ q.1) (h₂ : x ≠ q.2), (f p).get x q.1 h₁ = (f p).get x q.2 h₂
  have hSoff_ne : S.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero :
        (((S.offDiag ×ˢ P).filter fun q ↦ R q.1 q.2).card : ℝ) = 0 := by
      simp [hemp]
    rw [hzero] at htriples
    have hpos : (0 : ℝ) < (n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3) := by positivity
    linarith
  obtain ⟨⟨s, s'⟩, hs_off, hfiber⟩ :=
    exists_fst_fiber_card_ge_real S.offDiag P R hSoff_ne htriples
  have hss' : s ≠ s' := (Finset.mem_offDiag.mp hs_off).2.2
  have hsS : s ∈ S := (Finset.mem_offDiag.mp hs_off).1
  have hs'S : s' ∈ S := (Finset.mem_offDiag.mp hs_off).2.1
  have hxs : x ≠ s := fun h ↦ hxS (h ▸ hsS)
  have hxs' : x ≠ s' := fun h ↦ hxS (h ▸ hs'S)
  let A : Finset (Fin n) := P.filter fun p ↦ R (s, s') p
  have hxA : x ∉ A := by
    intro h
    have hP := (Finset.mem_filter.mp h).1
    rw [hP_eq, Finset.mem_sdiff] at hP
    exact hP.2 (Finset.mem_insert_self x S)
  have hsA : s ∉ A := by
    intro h
    have hP := (Finset.mem_filter.mp h).1
    rw [hP_eq, Finset.mem_sdiff] at hP
    exact hP.2 (Finset.mem_insert_of_mem hsS)
  have hs'A : s' ∉ A := by
    intro h
    have hP := (Finset.mem_filter.mp h).1
    rw [hP_eq, Finset.mem_sdiff] at hP
    exact hP.2 (Finset.mem_insert_of_mem hs'S)
  have hkn_le : 2 * k ≤ n := by nlinarith
  have hk_le_n : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_rpos, one_mul]
    have h1 : k ≤ n := by omega
    exact_mod_cast h1
  have hS_upper : (S.card : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by linarith
  have hSoff_le : (S.offDiag.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hnat : S.offDiag.card ≤ S.card ^ 2 := by
      rw [Finset.offDiag_card, sq]
      exact Nat.sub_le _ _
    have hreal : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast hnat
    have hsq : (S.card : ℝ) ^ 2 ≤ (2 * ((n : ℝ) / (k : ℝ))) ^ 2 := by gcongr
    calc (S.offDiag.card : ℝ)
        ≤ (S.card : ℝ) ^ 2 := hreal
      _ ≤ (2 * ((n : ℝ) / (k : ℝ))) ^ 2 := hsq
      _ = 4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
  have hSoff_pos : (0 : ℝ) < (S.offDiag.card : ℝ) := by exact_mod_cast hSoff_ne.card_pos
  have hA_bound : (n : ℝ) / (96 * (k : ℝ)) ≤ (A.card : ℝ) := by
    have hdiv :
        ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
          ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (S.offDiag.card : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hSoff_pos hSoff_le
    have heq :
        ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) =
          (n : ℝ) / (96 * (k : ℝ)) := by
      field_simp [hn_pos.ne', hk_rpos.ne']
      ring
    rw [heq] at hdiv
    exact hdiv.trans hfiber
  refine ⟨x, s, s', A, hss', hxs, hxs', hxA, hsA, hs'A, ?_, ?_, hA_bound⟩
  · exact fun h₁ h₂ ↦ hmono s hsS s' hs'S h₁ h₂
  · intro p hp h₁ h₂
    obtain ⟨h₁', h₂', heq⟩ := (Finset.mem_filter.mp hp).2
    simpa only [Subsingleton.elim h₁ h₁', Subsingleton.elim h₂ h₂'] using heq

private lemma nat_le_card_of_mul_k_le {n k m : ℕ} (hk : 1 ≤ k) (hkm : 96 * k * m ≤ n)
    {A : Finset (Fin n)} (hA : (n : ℝ) / (96 * (k : ℝ)) ≤ (A.card : ℝ)) :
    m ≤ A.card := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : ((96 * k * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkm
  have h2 : (m : ℝ) ≤ (n : ℝ) / (96 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast at h1
    linarith
  exact_mod_cast h2.trans hA

private lemma mul_cube_le_of_sq_le {n k b : ℕ} (hk3 : 1000 * k ^ 3 ≤ n)
    (hb : 1000 * b ^ 2 ≤ n) :
    96 * k * b ≤ n := by
  have hb3 : 885 * b ^ 3 ≤ n ^ 2 := by
    rcases b with _ | b'
    · simp
    · have h2 : (1000 * (b' + 1) ^ 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hb 2
      have hb_pow : 885 * (b' + 1) ^ 3 ≤ (1000 * (b' + 1) ^ 2) ^ 2 := by
        calc 885 * (b' + 1) ^ 3
            ≤ 1000000 * (b' + 1) ^ 3 * 1 := by omega
          _ ≤ 1000000 * (b' + 1) ^ 3 * (b' + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (1000 * (b' + 1) ^ 2) ^ 2 := by ring
      exact hb_pow.trans h2
  have hcube : (96 * k * b) ^ 3 ≤ n ^ 3 := by
    have hcoeff : 884736 * (b ^ 3 * k ^ 3) ≤ 885000 * (b ^ 3 * k ^ 3) :=
      Nat.mul_le_mul_right (b ^ 3 * k ^ 3) (by decide)
    calc (96 * k * b) ^ 3
        = 884736 * (b ^ 3 * k ^ 3) := by ring
      _ ≤ 885000 * (b ^ 3 * k ^ 3) := hcoeff
      _ = (885 * b ^ 3) * (1000 * k ^ 3) := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul hb3 hk3
      _ = n ^ 3 := by ring
  by_contra hlt
  push Not at hlt
  have hpow : n ^ 3 < (96 * k * b) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
  omega

private lemma le_of_pow_le_two {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpow : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  omega

end Helpers

section PathFour

private lemma not_hasLocalRainbowColoring_pathGraph_five_of_bound {n k : ℕ}
    (hk : 1 ≤ k) (hkc : (k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)) :
    ¬ HasLocalRainbowColoring (2 * n) (pathGraph 5) k := by
  classical
  rintro ⟨f, hf⟩
  have hn_pos_nat : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    have hrhs : (1 / 2 : ℝ) * ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) = 0 := by simp
    rw [hrhs] at hkc
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow5 : (k : ℝ) ^ 5 ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hkc 5
  have hrpow5 : ((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hk5_le_real : (32 : ℝ) * (k : ℝ) ^ 5 ≤ (n : ℝ) := by
    rw [mul_pow, hrpow5] at hpow5
    linarith
  have hk5_le : 32 * k ^ 5 ≤ n := by exact_mod_cast hk5_le_real
  have hk2_le : 6 * k ^ 2 ≤ n := by
    have hk_pow : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by decide)
    omega
  have hk5_lt : 2 * k ^ 5 < n := by
    have hk5_pos : 0 < k ^ 5 := Nat.pow_pos hk
    omega
  have hk_pos : 0 < k := hk
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
  let aEmb : Fin n ↪ Fin (2 * n) := Fin.castLEEmb (by omega)
  let bEmb : Fin n ↪ Fin (2 * n) :=
    ⟨fun i ↦ ⟨n + i.1, by omega⟩, fun i j h ↦ by
      have hval : n + i.1 = n + j.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let A : Finset (Fin (2 * n)) := Finset.univ.image aEmb
  let B : Finset (Fin (2 * n)) := Finset.univ.image bEmb
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ aEmb.injective, Finset.card_fin]
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ bEmb.injective, Finset.card_fin]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_image, Finset.mem_univ, true_and] at hvA hvB
    obtain ⟨i, rfl⟩ := hvA
    obtain ⟨j, hj⟩ := hvB
    have hval : n + j.1 = i.1 := congrArg Fin.val hj
    omega
  have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  let J : Finset (Fin (2 * n) × (Fin (2 * n) × Fin (2 * n))) := B ×ˢ (B ×ˢ B)
  have hJ_card : J.card = n ^ 3 := by
    rw [Finset.card_product, Finset.card_product, hB_card]
    ring
  have hJ_ne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hc : J.card = 0 := by simp [h]
    rw [hJ_card] at hc
    have hpos : 0 < n ^ 3 := Nat.pow_pos hn_pos_nat
    omega
  let R : Fin (2 * n) → Fin (2 * n) × (Fin (2 * n) × Fin (2 * n)) → Prop :=
    fun a t ↦
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        ∃ (h₁ : a ≠ t.1) (h₂ : a ≠ t.2.1) (h₃ : a ≠ t.2.2),
          (f a).get a t.1 h₁ = (f a).get a t.2.1 h₂ ∧
            (f a).get a t.2.1 h₂ = (f a).get a t.2.2 h₃
  have hfiber_ge : ∀ a ∈ A,
      (n : ℝ) ^ 3 / (2 * (k : ℝ) ^ 2) ≤ ((J.filter fun t ↦ R a t).card : ℝ) := by
    intro a ha
    let ga : Fin (2 * n) → Fin k :=
      fun b ↦ if h : a ≠ b then (f a).get a b h else ⟨0, hk_pos⟩
    have hfilt_eq :
        J.filter (fun t ↦ R a t) =
          (B ×ˢ (B ×ˢ B)).filter fun t ↦
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
              ga t.1 = ga t.2.1 ∧ ga t.2.1 = ga t.2.2 := by
      ext ⟨b₁, b₂, b₃⟩
      simp only [J, Finset.mem_filter, Finset.mem_product, R]
      refine and_congr_right fun ⟨hb₁, hb₂, hb₃⟩ ↦ ?_
      have ha₁ := hAB_ne a ha b₁ hb₁
      have ha₂ := hAB_ne a ha b₂ hb₂
      have ha₃ := hAB_ne a ha b₃ hb₃
      simp [ga, ha₁, ha₂, ha₃]
    rw [hfilt_eq]
    have htri := card_monochromatic_ordered_triples_ge B hk ga
    rw [hB_card] at htri
    have hstep :
        (n : ℝ) ^ 3 / (2 * (k : ℝ) ^ 2) ≤
          (n : ℝ) ^ 3 / (k : ℝ) ^ 2 - 3 * (n : ℝ) ^ 2 := by
      have hk2_rpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hk2_rpos
      have hk2_real : 6 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hk2_le
      have hlhs :
          (k : ℝ) ^ 2 * ((n : ℝ) ^ 3 / (2 * (k : ℝ) ^ 2)) = (n : ℝ) ^ 3 / 2 := by
        field_simp [hk2_rpos.ne']
      have hrhs :
          (k : ℝ) ^ 2 * ((n : ℝ) ^ 3 / (k : ℝ) ^ 2 - 3 * (n : ℝ) ^ 2) =
            (n : ℝ) ^ 3 - 3 * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        field_simp [hk2_rpos.ne']
      rw [hlhs, hrhs]
      nlinarith
    exact hstep.trans htri
  have htotal :
      (n : ℝ) ^ 4 / (2 * (k : ℝ) ^ 2) ≤
        (((A ×ˢ J).filter fun p ↦ R p.1 p.2).card : ℝ) := by
    have hsum_eq :
        ((A ×ˢ J).filter fun p ↦ R p.1 p.2).card = ∑ a ∈ A, (J.filter fun t ↦ R a t).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum_eq, Nat.cast_sum]
    calc (n : ℝ) ^ 4 / (2 * (k : ℝ) ^ 2)
        = (A.card : ℝ) * ((n : ℝ) ^ 3 / (2 * (k : ℝ) ^ 2)) := by rw [hA_card]; ring
      _ = ∑ _a ∈ A, (n : ℝ) ^ 3 / (2 * (k : ℝ) ^ 2) := by simp
      _ ≤ _ := Finset.sum_le_sum fun a ha ↦ hfiber_ge a ha
  obtain ⟨⟨b₁, b₂, b₃⟩, hbJ, hA'_ge⟩ := exists_snd_fiber_card_ge_real A J R hJ_ne htotal
  have hb₁ : b₁ ∈ B := (Finset.mem_product.mp hbJ).1
  have hb₂ : b₂ ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp hbJ).2).1
  have hb₃ : b₃ ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp hbJ).2).2
  let A' : Finset (Fin (2 * n)) := A.filter fun a ↦ R a (b₁, b₂, b₃)
  have hA'_bound : (n : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (A'.card : ℝ) := by
    have hdiv :
        ((n : ℝ) ^ 4 / (2 * (k : ℝ) ^ 2)) / (J.card : ℝ) = (n : ℝ) / (2 * (k : ℝ) ^ 2) := by
      rw [hJ_card]
      push_cast
      field_simp [hn_rpos.ne', hk_rpos.ne']
    rwa [hdiv] at hA'_ge
  have hA'_ne : A'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hzero : (A'.card : ℝ) = 0 := by simp [hemp]
    rw [hzero] at hA'_bound
    have hpos : (0 : ℝ) < (n : ℝ) / (2 * (k : ℝ) ^ 2) := by positivity
    linarith
  obtain ⟨a₀, ha₀⟩ := hA'_ne
  obtain ⟨hb₁₂, hb₁₃, hb₂₃, _⟩ := (Finset.mem_filter.mp ha₀).2
  let g : Fin (2 * n) → Fin k × Fin k × Fin k :=
    fun a ↦
      if h : b₂ ≠ a then
        ((f b₁).get b₂ a h, (f b₂).get b₂ a h, (f b₃).get b₂ a h)
      else
        (⟨0, hk_pos⟩, ⟨0, hk_pos⟩, ⟨0, hk_pos⟩)
  obtain ⟨c₀, hc₀⟩ := exists_monochromatic_subset_ge A' g (by simp [hk_pos])
  simp only [Fintype.card_prod, Fintype.card_fin] at hc₀
  let A'' : Finset (Fin (2 * n)) := A'.filter fun a ↦ g a = c₀
  have hA''_gt1 : 1 < A''.card := by
    by_contra hle
    have hA''_le1 : A''.card ≤ 1 := by omega
    have hA'_le : A'.card ≤ k ^ 3 := by
      calc A'.card
          ≤ k * (k * k) * A''.card := hc₀
        _ ≤ k * (k * k) * 1 := Nat.mul_le_mul_left _ hA''_le1
        _ = k ^ 3 := by ring
    have hA'_real : (A'.card : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hA'_le
    have hcomb : (n : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (k : ℝ) ^ 3 := hA'_bound.trans hA'_real
    have hmul : (n : ℝ) ≤ 2 * (k : ℝ) ^ 5 := by
      have hk2_pos : (0 : ℝ) < 2 * (k : ℝ) ^ 2 := by positivity
      have h2 := (div_le_iff₀' hk2_pos).mp hcomb
      linarith
    have hnat : n ≤ 2 * k ^ 5 := by exact_mod_cast hmul
    omega
  obtain ⟨a₁, a₂, ha₁_mem, ha₂_mem, ha₁₂⟩ := Finset.one_lt_card_iff.mp hA''_gt1
  have ha₁A' : a₁ ∈ A' := (Finset.mem_filter.mp ha₁_mem).1
  have ha₂A' : a₂ ∈ A' := (Finset.mem_filter.mp ha₂_mem).1
  have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁A').1
  have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂A').1
  have ha₁b₁ : a₁ ≠ b₁ := hAB_ne a₁ ha₁A b₁ hb₁
  have ha₁b₂ : a₁ ≠ b₂ := hAB_ne a₁ ha₁A b₂ hb₂
  have ha₁b₃ : a₁ ≠ b₃ := hAB_ne a₁ ha₁A b₃ hb₃
  have ha₂b₁ : a₂ ≠ b₁ := hAB_ne a₂ ha₂A b₁ hb₁
  have ha₂b₂ : a₂ ≠ b₂ := hAB_ne a₂ ha₂A b₂ hb₂
  have ha₂b₃ : a₂ ≠ b₃ := hAB_ne a₂ ha₂A b₃ hb₃
  let φ : Fin 5 → Fin (2 * n) := ![b₁, a₁, b₂, a₂, b₃]
  have hφ_inj : Function.Injective φ :=
    vec5_inj ha₁b₁.symm hb₁₂ ha₂b₁.symm hb₁₃ ha₁b₂ ha₁₂ ha₁b₃ ha₂b₂.symm hb₂₃ ha₂b₃
  let T : (pathGraph 5).Copy (⊤ : SimpleGraph (Fin (2 * n))) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hg_eq : g a₁ = g a₂ :=
    (Finset.mem_filter.mp ha₁_mem).2.trans (Finset.mem_filter.mp ha₂_mem).2.symm
  have hg_a₁ : g a₁ = ((f b₁).get b₂ a₁ ha₁b₂.symm, (f b₂).get b₂ a₁ ha₁b₂.symm,
      (f b₃).get b₂ a₁ ha₁b₂.symm) := by
    dsimp only [g]
    split_ifs with h
    · rfl
    · exact (h ha₁b₂.symm).elim
  have hg_a₂ : g a₂ = ((f b₁).get b₂ a₂ ha₂b₂.symm, (f b₂).get b₂ a₂ ha₂b₂.symm,
      (f b₃).get b₂ a₂ ha₂b₂.symm) := by
    dsimp only [g]
    split_ifs with h
    · rfl
    · exact (h ha₂b₂.symm).elim
  rw [hg_a₁, hg_a₂, Prod.mk.injEq, Prod.mk.injEq] at hg_eq
  rcases hg_eq with ⟨hb₁_eq, hb₂_eq, hb₃_eq⟩
  have ha₁_cols : (f a₁).get a₁ b₁ ha₁b₁ = (f a₁).get a₁ b₂ ha₁b₂ := by
    obtain ⟨_, _, _, h₁, h₂, _, h12, _⟩ := (Finset.mem_filter.mp ha₁A').2
    exact (get_congr rfl rfl ha₁b₁ h₁).trans (h12.trans (get_congr rfl rfl h₂ ha₁b₂))
  have ha₂_cols : (f a₂).get a₂ b₂ ha₂b₂ = (f a₂).get a₂ b₃ ha₂b₃ := by
    obtain ⟨_, _, _, _, h₂, h₃, _, h23⟩ := (Finset.mem_filter.mp ha₂A').2
    exact (get_congr rfl rfl ha₂b₂ h₂).trans (h23.trans (get_congr rfl rfl h₃ ha₂b₃))
  refine not_isLocalRainbowColoring_of_copy_adj T ?_ hf
  intro w
  fin_cases w
  · refine ⟨1, 2, 2, 3, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, ?_⟩
    exact get_copy_eq_comm_left T hb₁_eq rfl rfl rfl rfl rfl
  · refine ⟨0, 1, 1, 2, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, ?_⟩
    exact get_copy_eq_comm_left T ha₁_cols rfl rfl rfl rfl rfl
  · refine ⟨1, 2, 2, 3, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, ?_⟩
    exact get_copy_eq_comm_left T hb₂_eq rfl rfl rfl rfl rfl
  · refine ⟨2, 3, 3, 4, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, ?_⟩
    exact get_copy_eq_comm_left T ha₂_cols rfl rfl rfl rfl rfl
  · refine ⟨1, 2, 2, 3, by simp [pathGraph_adj], by simp [pathGraph_adj], by decide, ?_⟩
    exact get_copy_eq_comm_left T hb₃_eq rfl rfl rfl rfl rfl

/-- Lower bound on the local rainbow number of the 4-edge path $P_4$:
$n^{1/5} = O(C(n, P_4))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_five :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph 5) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_of_scaled (m := 2) (N₀ := 1) (by decide) (by norm_num)
    (by norm_num) fun _ _ _ hk hkc ↦ not_hasLocalRainbowColoring_pathGraph_five_of_bound hk hkc

end PathFour

section OneThirdBounds

private lemma star_third_cube_and_two_sq {n k : ℕ}
    (hkc : (k : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    1000 * k ^ 3 ≤ n ∧ 2 * k ^ 2 ≤ n := by
  have hpow3 : (k : ℝ) ^ 3 ≤ ((1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k) hkc 3
  have hrpow3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hk3_real : (1000 : ℝ) * (k : ℝ) ^ 3 ≤ (n : ℝ) := by
    rw [mul_pow, hrpow3] at hpow3
    linarith
  have hk3 : 1000 * k ^ 3 ≤ n := by exact_mod_cast hk3_real
  refine ⟨hk3, ?_⟩
  rcases k with _ | k'
  · omega
  · have h1 : 2 * (k' + 1) ^ 2 ≤ 1000 * (k' + 1) ^ 3 := by
      calc 2 * (k' + 1) ^ 2
          ≤ 1000 * (k' + 1) ^ 2 * 1 := by omega
        _ ≤ 1000 * (k' + 1) ^ 2 * (k' + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 1000 * (k' + 1) ^ 3 := by ring
    omega

private lemma one_third_three_le_of_ge {n : ℕ} (hn : 27000 ≤ n) :
    (3 : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : ((27000 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (30 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : (30 : ℝ) = ((27000 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [show (27000 : ℝ) = (30 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
  linarith

private lemma not_hasLocalRainbowColoring_starGraph_four_sum_bot_of_bound (r : ℕ) {n k : ℕ}
    (hn : max 27000 (1000 * (r + 2) ^ 2) ≤ n) (hk : 1 ≤ k)
    (hkc : (k : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring n (starGraph (0 : Fin 5) ⊕g (⊥ : SimpleGraph (Fin r))) k := by
  classical
  refine not_hasLocalRainbowColoring_of_ge_three
    (fun _ hm ↦ one_third_three_le_of_ge ((le_max_left _ _).trans hm)) ?_ n hn k hk hkc
  intro m hm k' hk'3 hk'c ⟨f, hf⟩
  have hmr : 1000 * (r + 2) ^ 2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hk3_le, hk2_le⟩ := star_third_cube_and_two_sq hk'c
  obtain ⟨x, s, s', A, hss', hxs, hxs', hxA, hsA, hs'A, hfx, hfA, hA_ge⟩ :=
    exists_star_base hk'3 hk2_le f
  have hk'_pos : 0 < k' := by omega
  let g : Fin m → Fin k' × Fin k' :=
    fun a ↦ if h : x ≠ a then ((f s).get x a h, (f s').get x a h)
      else (⟨0, hk'_pos⟩, ⟨0, hk'_pos⟩)
  obtain ⟨c₀, hc₀⟩ := exists_monochromatic_subset_ge A g (by simp [hk'_pos])
  simp only [Fintype.card_prod, Fintype.card_fin] at hc₀
  let A'' : Finset (Fin m) := A.filter fun a ↦ g a = c₀
  have hA''_gt1 : 1 < A''.card := by
    by_contra hle
    have hA''_le1 : A''.card ≤ 1 := by omega
    have hA_le : A.card ≤ k' ^ 2 := by
      calc A.card
          ≤ k' * k' * A''.card := hc₀
        _ ≤ k' * k' * 1 := Nat.mul_le_mul_left _ hA''_le1
        _ = k' ^ 2 := by ring
    have hA_real : (A.card : ℝ) ≤ (k' : ℝ) ^ 2 := by exact_mod_cast hA_le
    have hcomb : (m : ℝ) / (96 * (k' : ℝ)) ≤ (k' : ℝ) ^ 2 := hA_ge.trans hA_real
    have hmul : (m : ℝ) ≤ 96 * (k' : ℝ) ^ 3 := by
      have hpos : (0 : ℝ) < 96 * (k' : ℝ) := by positivity
      have h2 := (div_le_iff₀' hpos).mp hcomb
      linarith
    have hnat : m ≤ 96 * k' ^ 3 := by exact_mod_cast hmul
    have hk3_pos : 0 < k' ^ 3 := Nat.pow_pos hk'_pos
    omega
  obtain ⟨a, a', ha_mem, ha'_mem, haa'⟩ := Finset.one_lt_card_iff.mp hA''_gt1
  have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
  have ha'A : a' ∈ A := (Finset.mem_filter.mp ha'_mem).1
  have hxa : x ≠ a := fun h ↦ hxA (h ▸ haA)
  have hxa' : x ≠ a' := fun h ↦ hxA (h ▸ ha'A)
  have hsa : s ≠ a := fun h ↦ hsA (h ▸ haA)
  have hsa' : s ≠ a' := fun h ↦ hsA (h ▸ ha'A)
  have hs'a : s' ≠ a := fun h ↦ hs'A (h ▸ haA)
  have hs'a' : s' ≠ a' := fun h ↦ hs'A (h ▸ ha'A)
  have hr2_le_A : ({a, a'} : Finset (Fin m)).card + r ≤ A.card := by
    have hcard_le : ({a, a'} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hr2_le : r + 2 ≤ A.card :=
      nat_le_card_of_mul_k_le hk'_pos (mul_cube_le_of_sq_le hk3_le hmr) hA_ge
    omega
  obtain ⟨emb, hemb⟩ := exists_emb_mem_sdiff A {a, a'} hr2_le_A
  let leftMap : Fin 5 → Fin m := ![x, s, s', a, a']
  let φ : Fin 5 ⊕ Fin r → Fin m := Sum.elim leftMap emb
  have hleft_inj : Function.Injective leftMap :=
    vec5_inj hxs hxs' hxa hxa' hss' hsa hsa' hs'a hs'a' haa'
  have hφ_inj : Function.Injective φ := by
    rintro (i | j) (i' | j') hij
    · exact congrArg Sum.inl (hleft_inj hij)
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb j'
      fin_cases i
      · exact hxA (by rw [show x = emb j' from hij] at *; exact hjA)
      · exact hsA (by rw [show s = emb j' from hij] at *; exact hjA)
      · exact hs'A (by rw [show s' = emb j' from hij] at *; exact hjA)
      · exact hjnot (by rw [show a = emb j' from hij]; exact Finset.mem_insert_self _ _)
      · exact hjnot (by
          rw [show a' = emb j' from hij]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb j
      fin_cases i'
      · exact hxA (by rw [show emb j = x from hij] at hjA; exact hjA)
      · exact hsA (by rw [show emb j = s from hij] at hjA; exact hjA)
      · exact hs'A (by rw [show emb j = s' from hij] at hjA; exact hjA)
      · exact hjnot (by rw [← show emb j = a from hij]; exact Finset.mem_insert_self _ _)
      · exact hjnot (by
          rw [← show emb j = a' from hij]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact congrArg Sum.inr (emb.injective hij)
  let T : (starGraph (0 : Fin 5) ⊕g (⊥ : SimpleGraph (Fin r))).Copy
      (⊤ : SimpleGraph (Fin m)) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hg_eq : g a = g a' :=
    (Finset.mem_filter.mp ha_mem).2.trans (Finset.mem_filter.mp ha'_mem).2.symm
  have hga : g a = ((f s).get x a hxa, (f s').get x a hxa) := by
    dsimp only [g]
    split_ifs
    rfl
  have hga' : g a' = ((f s).get x a' hxa', (f s').get x a' hxa') := by
    dsimp only [g]
    split_ifs
    rfl
  rw [hga, hga', Prod.mk.injEq] at hg_eq
  rcases hg_eq with ⟨hs_eq, hs'_eq⟩
  refine not_isLocalRainbowColoring_of_copy_adj T ?_ hf
  rintro (i | j)
  · fin_cases i
    · refine ⟨.inl 0, .inl 1, .inl 0, .inl 2, by simp [starGraph_adj], by simp [starGraph_adj],
        by simp, ?_⟩
      exact get_copy_eq T (hfx hxs hxs') rfl rfl rfl rfl rfl
    · refine ⟨.inl 0, .inl 3, .inl 0, .inl 4, by simp [starGraph_adj], by simp [starGraph_adj],
        by simp, ?_⟩
      exact get_copy_eq T hs_eq rfl rfl rfl rfl rfl
    · refine ⟨.inl 0, .inl 3, .inl 0, .inl 4, by simp [starGraph_adj], by simp [starGraph_adj],
        by simp, ?_⟩
      exact get_copy_eq T hs'_eq rfl rfl rfl rfl rfl
    · refine ⟨.inl 0, .inl 1, .inl 0, .inl 2, by simp [starGraph_adj], by simp [starGraph_adj],
        by simp, ?_⟩
      exact get_copy_eq T (hfA a haA hxs hxs') rfl rfl rfl rfl rfl
    · refine ⟨.inl 0, .inl 1, .inl 0, .inl 2, by simp [starGraph_adj], by simp [starGraph_adj],
        by simp, ?_⟩
      exact get_copy_eq T (hfA a' ha'A hxs hxs') rfl rfl rfl rfl rfl
  · refine ⟨.inl 0, .inl 1, .inl 0, .inl 2, by simp [starGraph_adj], by simp [starGraph_adj],
      by simp, ?_⟩
    exact get_copy_eq T (hfA (emb j) (hemb j).1 hxs hxs') rfl rfl rfl rfl rfl

/-- Lower bound on the local rainbow number of the 4-leaf star $S_4$ together with $r$ isolated
vertices: $n^{1/3} = O(C(n, S_4 \sqcup r K_1))$ as $n \to \infty$ for every $r \in \mathbb{N}$. -/
theorem isBigO_rpow_localRainbowNumber_starGraph_four_sum_bot (r : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n (starGraph (0 : Fin 5) ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ)) :=
  isBigO_rpow_localRainbowNumber (by norm_num) (by norm_num)
    (fun _ hn _ hk hkc ↦ not_hasLocalRainbowColoring_starGraph_four_sum_bot_of_bound r hn hk hkc)

/-- Lower bound on the local rainbow number of the 4-leaf star $S_4$:
$n^{1/3} = O(C(n, S_4))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_starGraph_four :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (starGraph (0 : Fin 5)) : ℝ)) := by
  let e : (starGraph (0 : Fin 5) ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g starGraph (0 : Fin 5) :=
    { toEquiv := Equiv.sumEmpty (Fin 5) (Fin 0)
      map_rel_iff' := by
        rintro (u | i) (v | j)
        · simp
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  exact (isBigO_rpow_localRainbowNumber_congr e).mp
    (isBigO_rpow_localRainbowNumber_starGraph_four_sum_bot 0)

private lemma not_hasLocalRainbowColoring_p2_k2_k2_sum_bot_of_bound (r : ℕ) {n k : ℕ}
    (hn : max 27000 (1000 * (r + 4) ^ 2) ≤ n) (hk : 1 ≤ k)
    (hkc : (k : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring n
        ((pathGraph 3 ⊕g matchingGraph 2) ⊕g (⊥ : SimpleGraph (Fin r))) k := by
  classical
  refine not_hasLocalRainbowColoring_of_ge_three
    (fun _ hm ↦ one_third_three_le_of_ge ((le_max_left _ _).trans hm)) ?_ n hn k hk hkc
  intro m hm k' hk'3 hk'c ⟨f, hf⟩
  have hmr : 1000 * (r + 4) ^ 2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hk3_le, hk2_le⟩ := star_third_cube_and_two_sq hk'c
  obtain ⟨x, s, s', A, hss', hxs, hxs', hxA, hsA, hs'A, hfx, hfA, hA_ge⟩ :=
    exists_star_base hk'3 hk2_le f
  have hk'_pos : 0 < k' := by omega
  have hmatch_le : 2 * (k' ^ 2 + 1) ≤ A.card := by
    have h1 : 1 ≤ k' ^ 2 := Nat.pow_pos hk'_pos
    have hmul_le : 96 * k' * (2 * (k' ^ 2 + 1)) ≤ m := by
      calc 96 * k' * (2 * (k' ^ 2 + 1))
          ≤ 96 * k' * (2 * (k' ^ 2 + k' ^ 2)) := by gcongr
        _ = 384 * k' ^ 3 := by ring
        _ ≤ 1000 * k' ^ 3 := by omega
        _ ≤ m := hk3_le
    exact nat_le_card_of_mul_k_le hk'_pos hmul_le hA_ge
  obtain ⟨emb_m, hemb_m⟩ := exists_matching_in_finset A hmatch_le
  have he_ne : ∀ i : Fin (k' ^ 2 + 1), emb_m (i, 0) ≠ emb_m (i, 1) := by
    intro i h
    have hp := emb_m.injective h
    exact Fin.zero_ne_one (congrArg Prod.snd hp)
  let g : Fin (k' ^ 2 + 1) → Fin k' × Fin k' :=
    fun i ↦ ((f s).get (emb_m (i, 0)) (emb_m (i, 1)) (he_ne i),
      (f s').get (emb_m (i, 0)) (emb_m (i, 1)) (he_ne i))
  have hcard_lt : Fintype.card (Fin k' × Fin k') < Fintype.card (Fin (k' ^ 2 + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← sq]
    exact Nat.lt_succ_self _
  obtain ⟨i₁, i₂, hi₁₂, hg_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  let u₁ := emb_m (i₁, 0)
  let v₁ := emb_m (i₁, 1)
  let u₂ := emb_m (i₂, 0)
  let v₂ := emb_m (i₂, 1)
  have hu₁A : u₁ ∈ A := hemb_m (i₁, 0)
  have hv₁A : v₁ ∈ A := hemb_m (i₁, 1)
  have hu₂A : u₂ ∈ A := hemb_m (i₂, 0)
  have hv₂A : v₂ ∈ A := hemb_m (i₂, 1)
  have hr4_le_A : ({u₁, v₁, u₂, v₂} : Finset (Fin m)).card + r ≤ A.card := by
    have hcard_le : ({u₁, v₁, u₂, v₂} : Finset (Fin m)).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact Finset.card_le_two
    have hr4_le : r + 4 ≤ A.card :=
      nat_le_card_of_mul_k_le hk'_pos (mul_cube_le_of_sq_le hk3_le hmr) hA_ge
    omega
  obtain ⟨emb_r, hemb_r⟩ := exists_emb_mem_sdiff A {u₁, v₁, u₂, v₂} hr4_le_A
  let leftBase : Fin 3 → Fin m := ![s, x, s']
  let matchMap : Fin 2 × Fin 2 → Fin m := fun p ↦
    if p.1 = 0 then (if p.2 = 0 then u₁ else v₁)
    else (if p.2 = 0 then u₂ else v₂)
  let leftMap : Fin 3 ⊕ Fin 2 × Fin 2 → Fin m := Sum.elim leftBase matchMap
  let φ : (Fin 3 ⊕ Fin 2 × Fin 2) ⊕ Fin r → Fin m := Sum.elim leftMap emb_r
  have hleft_mem : ∀ p : Fin 2 × Fin 2, matchMap p ∈ ({u₁, v₁, u₂, v₂} : Finset (Fin m)) := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [matchMap]
  have hleft_in_A : ∀ p : Fin 2 × Fin 2, matchMap p ∈ A := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [matchMap, hu₁A, hv₁A, hu₂A, hv₂A]
  have hleft_inj : Function.Injective leftMap := by
    rintro (i | ⟨a, b⟩) (i' | ⟨a', b'⟩) hij
    · exact congrArg Sum.inl (vec3_inj hxs.symm hss' hxs' hij)
    · exfalso
      have hmem : matchMap (a', b') ∈ A := hleft_in_A (a', b')
      change leftBase i = matchMap (a', b') at hij
      rw [← hij] at hmem
      fin_cases i
      · exact hsA hmem
      · exact hxA hmem
      · exact hs'A hmem
    · exfalso
      have hmem : matchMap (a, b) ∈ A := hleft_in_A (a, b)
      change matchMap (a, b) = leftBase i' at hij
      rw [hij] at hmem
      fin_cases i'
      · exact hsA hmem
      · exact hxA hmem
      · exact hs'A hmem
    · refine congrArg Sum.inr ?_
      change matchMap (a, b) = matchMap (a', b') at hij
      fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
        dsimp only [matchMap] at hij
      · rfl
      · exact absurd (congrArg Prod.snd (emb_m.injective hij)) Fin.zero_ne_one
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂
      · exact absurd (congrArg Prod.snd (emb_m.injective hij)) Fin.zero_ne_one.symm
      · rfl
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂.symm
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂.symm
      · rfl
      · exact absurd (congrArg Prod.snd (emb_m.injective hij)) Fin.zero_ne_one
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂.symm
      · exact absurd (congrArg Prod.fst (emb_m.injective hij)) hi₁₂.symm
      · exact absurd (congrArg Prod.snd (emb_m.injective hij)) Fin.zero_ne_one.symm
      · rfl
  have hφ_inj : Function.Injective φ := by
    rintro (w₁ | j₁) (w₂ | j₂) hij
    · exact congrArg Sum.inl (hleft_inj hij)
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb_r j₂
      rcases w₁ with i | p
      · change leftBase i = emb_r j₂ at hij
        fin_cases i
        · exact hsA (by rw [show s = emb_r j₂ from hij] at *; exact hjA)
        · exact hxA (by rw [show x = emb_r j₂ from hij] at *; exact hjA)
        · exact hs'A (by rw [show s' = emb_r j₂ from hij] at *; exact hjA)
      · change matchMap p = emb_r j₂ at hij
        exact hjnot (hij ▸ hleft_mem p)
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb_r j₁
      rcases w₂ with i | p
      · change emb_r j₁ = leftBase i at hij
        fin_cases i
        · exact hsA (by rw [show emb_r j₁ = s from hij] at hjA; exact hjA)
        · exact hxA (by rw [show emb_r j₁ = x from hij] at hjA; exact hjA)
        · exact hs'A (by rw [show emb_r j₁ = s' from hij] at hjA; exact hjA)
      · change emb_r j₁ = matchMap p at hij
        exact hjnot (hij.symm ▸ hleft_mem p)
    · exact congrArg Sum.inr (emb_r.injective hij)
  let T : ((pathGraph 3 ⊕g matchingGraph 2) ⊕g (⊥ : SimpleGraph (Fin r))).Copy
      (⊤ : SimpleGraph (Fin m)) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hpair_eq := Prod.mk.inj hg_eq
  refine not_isLocalRainbowColoring_of_copy_adj T ?_ hf
  rintro ((i | ⟨a, b⟩) | j)
  · fin_cases i
    · refine ⟨.inl (.inr (0, 0)), .inl (.inr (0, 1)), .inl (.inr (1, 0)), .inl (.inr (1, 1)),
        by simp [matchingGraph_adj], by simp [matchingGraph_adj], by simp, ?_⟩
      exact get_copy_eq T hpair_eq.1 rfl rfl rfl rfl rfl
    · refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
        by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
      exact get_copy_eq_comm_left T (hfx hxs hxs') rfl rfl rfl rfl rfl
    · refine ⟨.inl (.inr (0, 0)), .inl (.inr (0, 1)), .inl (.inr (1, 0)), .inl (.inr (1, 1)),
        by simp [matchingGraph_adj], by simp [matchingGraph_adj], by simp, ?_⟩
      exact get_copy_eq T hpair_eq.2 rfl rfl rfl rfl rfl
  · have hmem : matchMap (a, b) ∈ A := hleft_in_A (a, b)
    refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
      by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
    exact get_copy_eq_comm_left T (hfA (matchMap (a, b)) hmem hxs hxs') rfl rfl rfl rfl rfl
  · refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
      by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
    exact get_copy_eq_comm_left T (hfA (emb_r j) (hemb_r j).1 hxs hxs') rfl rfl rfl rfl rfl

/-- Lower bound on the local rainbow number of $P_2 \sqcup K_2 \sqcup K_2$ together with $r$
isolated vertices: $n^{1/3} = O(C(n, (P_2 \sqcup K_2 \sqcup K_2) \sqcup r K_1))$ as $n \to \infty$
for every $r \in \mathbb{N}$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two_sum_bot (r : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n
          ((pathGraph 3 ⊕g matchingGraph 2) ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ)) :=
  isBigO_rpow_localRainbowNumber (by norm_num) (by norm_num)
    (fun _ hn _ hk hkc ↦
      not_hasLocalRainbowColoring_p2_k2_k2_sum_bot_of_bound r hn hk hkc)

/-- Lower bound on the local rainbow number of $P_2 \sqcup K_2 \sqcup K_2$:
$n^{1/3} = O(C(n, P_2 \sqcup K_2 \sqcup K_2))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph 3 ⊕g matchingGraph 2) : ℝ)) := by
  let e : ((pathGraph 3 ⊕g matchingGraph 2) ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      (pathGraph 3 ⊕g matchingGraph 2) :=
    { toEquiv := Equiv.sumEmpty _ (Fin 0)
      map_rel_iff' := by
        rintro (u | i) (v | j)
        · simp
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  exact (isBigO_rpow_localRainbowNumber_congr e).mp
    (isBigO_rpow_localRainbowNumber_pathGraph_three_sum_matchingGraph_two_sum_bot 0)

private lemma not_hasLocalRainbowColoring_p2_p2_sum_bot_of_bound (r : ℕ) {n k : ℕ}
    (hn : max 27000 (1000 * (r + 3) ^ 2) ≤ n) (hk : 1 ≤ k)
    (hkc : (k : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring n
        ((pathGraph 3 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))) k := by
  classical
  refine not_hasLocalRainbowColoring_of_ge_three
    (fun _ hm ↦ one_third_three_le_of_ge ((le_max_left _ _).trans hm)) ?_ n hn k hk hkc
  intro m hm k' hk'3 hk'c ⟨f, hf⟩
  have hmr : 1000 * (r + 3) ^ 2 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hk3_le, hk2_le⟩ := star_third_cube_and_two_sq hk'c
  obtain ⟨x, s, s', A, hss', hxs, hxs', hxA, hsA, hs'A, hfx, hfA, hA_ge⟩ :=
    exists_star_base hk'3 hk2_le f
  have hk'_pos : 0 < k' := by omega
  have hA_card_ge : k' ^ 2 + 2 ≤ A.card := by
    have h2 : 2 ≤ k' ^ 2 := by
      have h9 : 9 ≤ k' ^ 2 := by nlinarith only [hk'3]
      omega
    have hmul_le : 96 * k' * (k' ^ 2 + 2) ≤ m := by
      calc 96 * k' * (k' ^ 2 + 2)
          ≤ 96 * k' * (k' ^ 2 + k' ^ 2) := by gcongr
        _ = 192 * k' ^ 3 := by ring
        _ ≤ 1000 * k' ^ 3 := by omega
        _ ≤ m := hk3_le
    exact nat_le_card_of_mul_k_le hk'_pos hmul_le hA_ge
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpA⟩ := hA_ne
  let B' := A.erase p
  have hB'_card : k' ^ 2 < B'.card := by
    rw [Finset.card_erase_of_mem hpA]
    omega
  have hcard_lt : Fintype.card (Fin k' × Fin k') < Fintype.card {a : Fin m // a ∈ B'} := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← sq]
    exact hB'_card
  have hpa_ne : ∀ a : {a : Fin m // a ∈ B'}, p ≠ a.1 := fun a h ↦
    (Finset.mem_erase.mp a.2).1 h.symm
  let g : {a : Fin m // a ∈ B'} → Fin k' × Fin k' :=
    fun a ↦ ((f s).get p a.1 (hpa_ne a), (f s').get p a.1 (hpa_ne a))
  obtain ⟨⟨a, haB'⟩, ⟨b, hbB'⟩, hab_sub, hg_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have hab : a ≠ b := fun h ↦ hab_sub (Subtype.ext h)
  have hpa : p ≠ a := fun h ↦ (Finset.mem_erase.mp haB').1 h.symm
  have hpb : p ≠ b := fun h ↦ (Finset.mem_erase.mp hbB').1 h.symm
  have haA : a ∈ A := (Finset.mem_erase.mp haB').2
  have hbA : b ∈ A := (Finset.mem_erase.mp hbB').2
  have hr3_le_A : ({p, a, b} : Finset (Fin m)).card + r ≤ A.card := by
    have hcard_le : ({p, a, b} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
    have hr3_le : r + 3 ≤ A.card :=
      nat_le_card_of_mul_k_le hk'_pos (mul_cube_le_of_sq_le hk3_le hmr) hA_ge
    omega
  obtain ⟨emb_r, hemb_r⟩ := exists_emb_mem_sdiff A {p, a, b} hr3_le_A
  let leftL : Fin 3 → Fin m := ![s, x, s']
  let leftR : Fin 3 → Fin m := ![a, p, b]
  let leftMap : Fin 3 ⊕ Fin 3 → Fin m := Sum.elim leftL leftR
  let φ : (Fin 3 ⊕ Fin 3) ⊕ Fin r → Fin m := Sum.elim leftMap emb_r
  have hleft_inj : Function.Injective leftMap := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (vec3_inj hxs.symm hss' hxs' hij)
    · exfalso
      have hmem : leftR j ∈ A := by
        fin_cases j <;> simp [leftR, hpA, haA, hbA]
      change leftL i = leftR j at hij
      rw [← hij] at hmem
      fin_cases i
      · exact hsA hmem
      · exact hxA hmem
      · exact hs'A hmem
    · exfalso
      have hmem : leftR i ∈ A := by
        fin_cases i <;> simp [leftR, hpA, haA, hbA]
      change leftR i = leftL j at hij
      rw [hij] at hmem
      fin_cases j
      · exact hsA hmem
      · exact hxA hmem
      · exact hs'A hmem
    · exact congrArg Sum.inr (vec3_inj hpa.symm hab hpb hij)
  have hφ_inj : Function.Injective φ := by
    rintro (w₁ | j₁) (w₂ | j₂) hij
    · exact congrArg Sum.inl (hleft_inj hij)
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb_r j₂
      rcases w₁ with i | i
      · change leftL i = emb_r j₂ at hij
        fin_cases i
        · exact hsA (by rw [show s = emb_r j₂ from hij] at *; exact hjA)
        · exact hxA (by rw [show x = emb_r j₂ from hij] at *; exact hjA)
        · exact hs'A (by rw [show s' = emb_r j₂ from hij] at *; exact hjA)
      · change leftR i = emb_r j₂ at hij
        fin_cases i
        · exact hjnot (by rw [show a = emb_r j₂ from hij]; simp)
        · exact hjnot (by rw [show p = emb_r j₂ from hij]; simp)
        · exact hjnot (by rw [show b = emb_r j₂ from hij]; simp)
    · exfalso
      obtain ⟨hjA, hjnot⟩ := hemb_r j₁
      rcases w₂ with i | i
      · change emb_r j₁ = leftL i at hij
        fin_cases i
        · exact hsA (by rw [show emb_r j₁ = s from hij] at hjA; exact hjA)
        · exact hxA (by rw [show emb_r j₁ = x from hij] at hjA; exact hjA)
        · exact hs'A (by rw [show emb_r j₁ = s' from hij] at hjA; exact hjA)
      · change emb_r j₁ = leftR i at hij
        fin_cases i
        · exact hjnot (by rw [← show emb_r j₁ = a from hij]; simp)
        · exact hjnot (by rw [← show emb_r j₁ = p from hij]; simp)
        · exact hjnot (by rw [← show emb_r j₁ = b from hij]; simp)
    · exact congrArg Sum.inr (emb_r.injective hij)
  let T : ((pathGraph 3 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Copy
      (⊤ : SimpleGraph (Fin m)) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hpair_eq := Prod.mk.inj hg_eq
  refine not_isLocalRainbowColoring_of_copy_adj T ?_ hf
  rintro ((i | i) | j)
  · fin_cases i
    · refine ⟨.inl (.inr 0), .inl (.inr 1), .inl (.inr 1), .inl (.inr 2),
        by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
      exact get_copy_eq_comm_left T hpair_eq.1 rfl rfl rfl rfl rfl
    · refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
        by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
      exact get_copy_eq_comm_left T (hfx hxs hxs') rfl rfl rfl rfl rfl
    · refine ⟨.inl (.inr 0), .inl (.inr 1), .inl (.inr 1), .inl (.inr 2),
        by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
      exact get_copy_eq_comm_left T hpair_eq.2 rfl rfl rfl rfl rfl
  · have hmem : leftR i ∈ A := by
      fin_cases i <;> simp [leftR, haA, hpA, hbA]
    refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
      by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
    exact get_copy_eq_comm_left T (hfA (leftR i) hmem hxs hxs') rfl rfl rfl rfl rfl
  · refine ⟨.inl (.inl 0), .inl (.inl 1), .inl (.inl 1), .inl (.inl 2),
      by simp [pathGraph_adj], by simp [pathGraph_adj], by simp, ?_⟩
    exact get_copy_eq_comm_left T (hfA (emb_r j) (hemb_r j).1 hxs hxs') rfl rfl rfl rfl rfl

/-- Lower bound on the local rainbow number of $P_2 \sqcup P_2$ together with $r$ isolated
vertices: $n^{1/3} = O(C(n, (P_2 \sqcup P_2) \sqcup r K_1))$ as $n \to \infty$ for every
$r \in \mathbb{N}$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self_sum_bot (r : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n
          ((pathGraph 3 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ)) :=
  isBigO_rpow_localRainbowNumber (by norm_num) (by norm_num)
    (fun _ hn _ hk hkc ↦ not_hasLocalRainbowColoring_p2_p2_sum_bot_of_bound r hn hk hkc)

/-- Lower bound on the local rainbow number of $P_2 \sqcup P_2$:
$n^{1/3} = O(C(n, P_2 \sqcup P_2))$ as $n \to \infty$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph 3 ⊕g pathGraph 3) : ℝ)) := by
  let e : ((pathGraph 3 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin 0))) ≃g
      (pathGraph 3 ⊕g pathGraph 3) :=
    { toEquiv := Equiv.sumEmpty _ (Fin 0)
      map_rel_iff' := by
        rintro (u | i) (v | j)
        · simp
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i }
  exact (isBigO_rpow_localRainbowNumber_congr e).mp
    (isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self_sum_bot 0)

/-- Lower bound on the local rainbow number of paths of length $t \ge 5$:
$n^{1/3} = O(C(n, P_t))$ as $n \to \infty$ for every $t \ge 5$. -/
theorem isBigO_rpow_localRainbowNumber_pathGraph_of_five_le {t : ℕ} (ht : 5 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph (t + 1)) : ℝ)) := by
  let f : (Fin 3 ⊕ Fin 3) ⊕ Fin (t - 5) → Fin (t + 1)
    | .inl (.inl i) => ⟨i.1, by omega⟩
    | .inl (.inr i) => ⟨3 + i.1, by omega⟩
    | .inr j => ⟨6 + j.1, by omega⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ((i | i) | j) ((i' | i') | j') h
      · have hval := congrArg Fin.val h
        exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by simpa [f] using hval))
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        omega
      · have hval := congrArg Fin.val h
        simp [f] at hval
        exact congrArg Sum.inr (Fin.ext (by omega))
    · intro v
      by_cases hv3 : v.1 < 3
      · exact ⟨.inl (.inl ⟨v.1, hv3⟩), Fin.ext rfl⟩
      · by_cases hv6 : v.1 < 6
        · refine ⟨.inl (.inr ⟨v.1 - 3, by omega⟩), Fin.ext ?_⟩
          simp [f]
          omega
        · refine ⟨.inr ⟨v.1 - 6, by omega⟩, Fin.ext ?_⟩
          simp [f]
          omega
  let φ : ((pathGraph 3 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin (t - 5)))).Copy
      (pathGraph (t + 1)) :=
    { toHom :=
        { toFun := f
          map_rel' := by
            rintro ((i | i) | j) ((i' | i') | j') hadj
            · simp only [sum_adj, pathGraph_adj] at hadj ⊢
              simpa [f] using hadj
            · simp at hadj
            · simp at hadj
            · simp at hadj
            · simp only [sum_adj, pathGraph_adj] at hadj ⊢
              simp only [f]
              omega
            · simp at hadj
            · simp at hadj
            · simp at hadj
            · simp at hadj }
      injective' := hf_bij.injective }
  exact isBigO_rpow_localRainbowNumber_of_bijective_copy φ hf_bij
    (isBigO_rpow_localRainbowNumber_pathGraph_three_sum_self_sum_bot (t - 5))

end OneThirdBounds

section StarsFiveOrMore

private lemma half_three_le_of_ge {n : ℕ} (hn : 8100 ≤ n) :
    (3 : ℝ) ≤ (1 / 30 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have h1 : ((8100 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (90 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hpow : (90 : ℝ) = ((8100 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [show (8100 : ℝ) = (90 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
  linarith

private lemma not_hasLocalRainbowColoring_starGraph_of_bound {t : ℕ} (ht : 5 ≤ t) {n k : ℕ}
    (hn : max 8100 (11 * t ^ 2) ≤ n) (hk : 1 ≤ k)
    (hkc : (k : ℝ) ≤ (1 / 30 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2)) :
    ¬ HasLocalRainbowColoring n (starGraph (0 : Fin (t + 1))) k := by
  classical
  refine not_hasLocalRainbowColoring_of_ge_three
    (fun _ hm ↦ half_three_le_of_ge ((le_max_left _ _).trans hm)) ?_ n hn k hk hkc
  intro m hm k' hk'3 hk'c ⟨f, hf⟩
  have hmt : 11 * t ^ 2 ≤ m := (le_max_right _ _).trans hm
  have hpow2 : (k' : ℝ) ^ 2 ≤ ((1 / 30 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg k') hk'c 2
  have hrpow2 : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have hk2_real : (900 : ℝ) * (k' : ℝ) ^ 2 ≤ (m : ℝ) := by
    rw [mul_pow, hrpow2] at hpow2
    linarith
  have hk2_900 : 900 * k' ^ 2 ≤ m := by exact_mod_cast hk2_real
  have hk2_2 : 2 * k' ^ 2 ≤ m := by omega
  obtain ⟨x, s, s', A, hss', hxs, hxs', hxA, hsA, hs'A, hfx, hfA, hA_ge⟩ :=
    exists_star_base hk'3 hk2_2 f
  have hk'_pos : 0 < k' := by omega
  have h4k_lt_A : 4 * k' < A.card := by
    by_contra hle
    have hA_le : A.card ≤ 4 * k' := by omega
    have hA_real : (A.card : ℝ) ≤ 4 * (k' : ℝ) := by exact_mod_cast hA_le
    have hcomb : (m : ℝ) / (96 * (k' : ℝ)) ≤ 4 * (k' : ℝ) := hA_ge.trans hA_real
    have hmul : (m : ℝ) ≤ 384 * (k' : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) < 96 * (k' : ℝ) := by positivity
      have h2 := (div_le_iff₀' hpos).mp hcomb
      linarith
    have hnat : m ≤ 384 * k' ^ 2 := by exact_mod_cast hmul
    have hk2_pos : 0 < k' ^ 2 := Nat.pow_pos hk'_pos
    omega
  have ht_le_A : t ≤ A.card := by
    have hmul_sq : (96 * k' * t) ^ 2 ≤ m ^ 2 := by
      have hcoeff : 9216 * (t ^ 2 * k' ^ 2) ≤ 9900 * (t ^ 2 * k' ^ 2) :=
        Nat.mul_le_mul_right (t ^ 2 * k' ^ 2) (by decide)
      calc (96 * k' * t) ^ 2
          = 9216 * (t ^ 2 * k' ^ 2) := by ring
        _ ≤ 9900 * (t ^ 2 * k' ^ 2) := hcoeff
        _ = (11 * t ^ 2) * (900 * k' ^ 2) := by ring
        _ ≤ m * m := Nat.mul_le_mul hmt hk2_900
        _ = m ^ 2 := by ring
    exact nat_le_card_of_mul_k_le hk'_pos (le_of_pow_le_two hmul_sq) hA_ge
  let g : Fin 2 → Fin m → Fin k' := fun i p ↦
    if h : x ≠ p then (if i = 0 then (f s).get x p h else (f s').get x p h)
    else ⟨0, hk'_pos⟩
  have hcard_lt : (∑ _i : Fin 2, (3 - 1) * Fintype.card (Fin k')) < A.card := by
    simpa [Nat.mul_comm] using
      (show 2 * (2 * k') < A.card by omega)
  obtain ⟨p₀, hp₀A, hpop⟩ :=
    exists_mem_forall_color_class_ge A g (fun _ ↦ 3) (fun _ ↦ by decide) hcard_lt
  have hC₀_ge : 3 ≤ (A.filter fun y ↦ g 0 y = g 0 p₀).card := hpop 0
  have hC₁_ge : 3 ≤ (A.filter fun y ↦ g 1 y = g 1 p₀).card := hpop 1
  have hp₀_C₀ : p₀ ∈ A.filter fun y ↦ g 0 y = g 0 p₀ :=
    Finset.mem_filter.mpr ⟨hp₀A, rfl⟩
  have hC₀_erase_ne : ((A.filter fun y ↦ g 0 y = g 0 p₀).erase p₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp₀_C₀]
    omega
  obtain ⟨p₁, hp₁_mem⟩ := hC₀_erase_ne
  have hp₁₀ : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_mem).1
  have hp₁A : p₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hp₁_mem).2).1
  have hp₁_col : g 0 p₁ = g 0 p₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hp₁_mem).2).2
  have hC₁_erase_ne :
      (((A.filter fun y ↦ g 1 y = g 1 p₀).erase p₀).erase p₁).Nonempty := by
    rw [← Finset.card_pos]
    have h1 :
        ((A.filter fun y ↦ g 1 y = g 1 p₀).erase p₀).card - 1 ≤
          (((A.filter fun y ↦ g 1 y = g 1 p₀).erase p₀).erase p₁).card :=
      Finset.pred_card_le_card_erase
    have h2 :
        (A.filter fun y ↦ g 1 y = g 1 p₀).card - 1 ≤
          ((A.filter fun y ↦ g 1 y = g 1 p₀).erase p₀).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨p₂, hp₂_mem⟩ := hC₁_erase_ne
  have hp₂₁ : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂_mem).1
  have hp₂₀ : p₂ ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂_mem).2).1
  have hp₂A : p₂ ∈ A :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂_mem).2).2).1
  have hp₂_col : g 1 p₂ = g 1 p₀ :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp₂_mem).2).2).2
  have hS₃_card : ({p₀, p₁, p₂} : Finset (Fin m)).card + (t - 5) ≤ A.card := by
    have hcard_le : ({p₀, p₁, p₂} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨emb_r, hemb_r⟩ := exists_emb_mem_sdiff A {p₀, p₁, p₂} hS₃_card
  let headVec : Fin 6 → Fin m := ![x, s, s', p₀, p₁, p₂]
  let φ : Fin (t + 1) → Fin m := fun i ↦
    if hi : i.1 < 6 then headVec ⟨i.1, hi⟩
    else emb_r ⟨i.1 - 6, by omega⟩
  have hxp₀ : x ≠ p₀ := fun h ↦ hxA (h ▸ hp₀A)
  have hxp₁ : x ≠ p₁ := fun h ↦ hxA (h ▸ hp₁A)
  have hxp₂ : x ≠ p₂ := fun h ↦ hxA (h ▸ hp₂A)
  have hsp₀ : s ≠ p₀ := fun h ↦ hsA (h ▸ hp₀A)
  have hsp₁ : s ≠ p₁ := fun h ↦ hsA (h ▸ hp₁A)
  have hsp₂ : s ≠ p₂ := fun h ↦ hsA (h ▸ hp₂A)
  have hs'p₀ : s' ≠ p₀ := fun h ↦ hs'A (h ▸ hp₀A)
  have hs'p₁ : s' ≠ p₁ := fun h ↦ hs'A (h ▸ hp₁A)
  have hs'p₂ : s' ≠ p₂ := fun h ↦ hs'A (h ▸ hp₂A)
  have hhead_inj : Function.Injective headVec :=
    vec6_inj hxs hxs' hxp₀ hxp₁ hxp₂ hss' hsp₀ hsp₁ hsp₂ hs'p₀ hs'p₁ hs'p₂
      hp₁₀.symm hp₂₀.symm hp₂₁.symm
  have hhead_disj : ∀ (k₆ : Fin 6) (j₀ : Fin (t - 5)), headVec k₆ ≠ emb_r j₀ := by
    intro k₆ j₀ heq
    obtain ⟨hjA, hjnot⟩ := hemb_r j₀
    fin_cases k₆
    · exact hxA (by rw [show x = emb_r j₀ from heq] at *; exact hjA)
    · exact hsA (by rw [show s = emb_r j₀ from heq] at *; exact hjA)
    · exact hs'A (by rw [show s' = emb_r j₀ from heq] at *; exact hjA)
    · exact hjnot (by rw [show p₀ = emb_r j₀ from heq]; simp)
    · exact hjnot (by rw [show p₁ = emb_r j₀ from heq]; simp)
    · exact hjnot (by rw [show p₂ = emb_r j₀ from heq]; simp)
  have hφ_in_A : ∀ i : Fin (t + 1), 3 ≤ i.1 → φ i ∈ A := by
    intro i hi3
    by_cases hi6 : i.1 < 6
    · simp only [φ, hi6, ↓reduceDIte]
      have hsub : i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
      rcases hsub with h | h | h
      · simp [headVec, h, hp₀A]
      · simp [headVec, h, hp₁A]
      · simp [headVec, h, hp₂A]
    · simp only [φ, hi6, ↓reduceDIte]
      exact (hemb_r _).1
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      have heq₆ := congrArg Fin.val (hhead_inj hij)
      exact Fin.ext (by simpa using heq₆)
    · exfalso
      simp only [φ, hi, hj, ↓reduceDIte] at hij
      exact hhead_disj ⟨i.1, hi⟩ ⟨j.1 - 6, by omega⟩ hij
    · exfalso
      simp only [φ, hi, hj, ↓reduceDIte] at hij
      exact hhead_disj ⟨j.1, hj⟩ ⟨i.1 - 6, by omega⟩ hij.symm
    · simp only [φ, hi, hj, ↓reduceDIte] at hij
      have hsub : i.1 - 6 = j.1 - 6 := congrArg Fin.val (emb_r.injective hij)
      exact Fin.ext (by omega)
  let T : (starGraph (0 : Fin (t + 1))).Copy (⊤ : SimpleGraph (Fin m)) :=
    ⟨⟨φ, fun hadj ↦ hφ_inj.ne hadj.ne⟩, hφ_inj⟩
  have hx_val0 : T 0 = x := by simp [T, φ, headVec]
  have hx_val1 : T ⟨1, by omega⟩ = s := by simp [T, φ, headVec]
  have hx_val2 : T ⟨2, by omega⟩ = s' := by simp [T, φ, headVec]
  have hx_val3 : T ⟨3, by omega⟩ = p₀ := by simp [T, φ, headVec]
  have hx_val4 : T ⟨4, by omega⟩ = p₁ := by simp [T, φ, headVec]
  have hx_val5 : T ⟨5, by omega⟩ = p₂ := by simp [T, φ, headVec]
  have hg_col0 : ∀ p : Fin m, ∀ h : x ≠ p, g 0 p = (f s).get x p h := by
    intro p h
    simp [g, h]
  have hg_col1 : ∀ p : Fin m, ∀ h : x ≠ p, g 1 p = (f s').get x p h := by
    intro p h
    simp [g, h]
  have hs_eq : (f s).get x p₁ hxp₁ = (f s).get x p₀ hxp₀ := by
    rw [← hg_col0 p₁ hxp₁, ← hg_col0 p₀ hxp₀]
    exact hp₁_col
  have hs'_eq : (f s').get x p₂ hxp₂ = (f s').get x p₀ hxp₀ := by
    rw [← hg_col1 p₂ hxp₂, ← hg_col1 p₀ hxp₀]
    exact hp₂_col
  refine not_isLocalRainbowColoring_of_copy_adj T ?_ hf
  intro w
  by_cases hw3 : w.1 < 3
  · have hcases : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 := by omega
    rcases hcases with hw0 | hw1 | hw2
    · have hw_eq : w = 0 := Fin.ext hw0
      rw [hw_eq]
      refine ⟨0, ⟨1, by omega⟩, 0, ⟨2, by omega⟩,
        starGraph_center_adj (by simp [Fin.ext_iff]),
        starGraph_center_adj (by simp [Fin.ext_iff]), by simp [Fin.ext_iff], ?_⟩
      exact get_copy_eq T (hfx hxs hxs') hx_val0 hx_val0 hx_val1 hx_val0 hx_val2
    · have hw_eq : w = ⟨1, by omega⟩ := Fin.ext hw1
      rw [hw_eq]
      refine ⟨0, ⟨4, by omega⟩, 0, ⟨3, by omega⟩,
        starGraph_center_adj (by simp [Fin.ext_iff]),
        starGraph_center_adj (by simp [Fin.ext_iff]), by simp [Fin.ext_iff], ?_⟩
      exact get_copy_eq T hs_eq hx_val1 hx_val0 hx_val4 hx_val0 hx_val3
    · have hw_eq : w = ⟨2, by omega⟩ := Fin.ext hw2
      rw [hw_eq]
      refine ⟨0, ⟨5, by omega⟩, 0, ⟨3, by omega⟩,
        starGraph_center_adj (by simp [Fin.ext_iff]),
        starGraph_center_adj (by simp [Fin.ext_iff]), by simp [Fin.ext_iff], ?_⟩
      exact get_copy_eq T hs'_eq hx_val2 hx_val0 hx_val5 hx_val0 hx_val3
  · have hwA : φ w ∈ A := hφ_in_A w (by omega)
    refine ⟨0, ⟨1, by omega⟩, 0, ⟨2, by omega⟩,
      starGraph_center_adj (by simp [Fin.ext_iff]),
      starGraph_center_adj (by simp [Fin.ext_iff]), by simp [Fin.ext_iff], ?_⟩
    exact get_copy_eq T (hfA (φ w) hwA hxs hxs') (show T w = φ w from rfl)
      hx_val0 hx_val1 hx_val0 hx_val2

/-- Lower bound on the local rainbow number of stars with at least $5$ leaves:
$n^{1/2} = O(C(n, S_t))$ as $n \to \infty$ for every $t \ge 5$. -/
theorem isBigO_rpow_localRainbowNumber_starGraph {t : ℕ} (ht : 5 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (starGraph (0 : Fin (t + 1))) : ℝ)) :=
  isBigO_rpow_localRainbowNumber (by norm_num) (by norm_num)
    (fun _ hn _ hk hkc ↦ not_hasLocalRainbowColoring_starGraph_of_bound ht hn hk hkc)

end StarsFiveOrMore

end Papers.arxiv_2207_07532
