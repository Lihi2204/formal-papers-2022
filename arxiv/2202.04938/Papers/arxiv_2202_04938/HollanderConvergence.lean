module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_04938.BetaExpansion
public import Papers.arxiv_2202_04938.PositionalSystem

/-!
# Prefix Convergence and Hollander's Theorem

This module formalizes prefix-topology convergence of finite words to right-infinite words,
Hollander's words $w_k$ and $w_k 0^\omega$ for simple Parry bases, and Hollander's prefix
convergence theorem for $\mathrm{rep}_U(U(i) - 1)$ in positional numeration systems with dominant
root $\beta > 1$ (covering both the non-simple-Parry and simple-Parry cases).

## Main declarations

- `WordSeqTendsto`: prefix-topology convergence $\lim_{i \to \infty} u_i = a$ of finite words to a
  right-infinite word, with `WordSeqTendsto.unique` and `wordSeqTendsto_infPrefix`.
- `hollanderWord`, `hollanderInfWord`: the finite words
  $w_k = (t_1 \cdots t_{n-1}(t_n - 1))^k t_1 \cdots t_n$ and zero-padded infinite words
  $w_k 0^\omega$ for a simple Parry base $\beta$.
- `pro_convergence_real_bases_not_simple`, `pro_convergence_real_bases_simple`,
  `pro_convergence_real_bases`: Hollander's theorem on $\mathrm{rep}_U(U(i) - 1)$ for positional
  numeration systems with dominant root $\beta > 1$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 5:
- `\label{Pro : ConvergenceRealBases}` (lines 477–484) — `hollanderWord`, `hollanderInfWord`,
  `pro_convergence_real_bases_not_simple`, `pro_convergence_real_bases_simple`,
  `pro_convergence_real_bases`.

-/

public section

open Filter

namespace Papers.arxiv_2202_04938

section PrefixConvergence

/-- Convergence of a sequence of finite words `u : ℕ → List ℕ` to an infinite word `a : ℕ → ℕ` in
the prefix topology: every finite prefix of `a` eventually agrees with the prefix of `u i`. -/
def WordSeqTendsto (u : ℕ → List ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ ℓ : ℕ, ∃ I : ℕ, ∀ i ≥ I, (u i).take ℓ = List.infPrefix a ℓ

/-- Definitional unfolding for `WordSeqTendsto`. -/
lemma wordSeqTendsto_def (u : ℕ → List ℕ) (a : ℕ → ℕ) :
    WordSeqTendsto u a = ∀ ℓ : ℕ, ∃ I : ℕ, ∀ i ≥ I, (u i).take ℓ = List.infPrefix a ℓ := by
  rfl

/-- Logical characterization of `WordSeqTendsto`. -/
@[simp] lemma wordSeqTendsto_iff {u : ℕ → List ℕ} {a : ℕ → ℕ} :
    WordSeqTendsto u a ↔
      ∀ ℓ : ℕ, ∃ I : ℕ, ∀ i ≥ I, (u i).take ℓ = List.infPrefix a ℓ := by
  rfl

/-- Limits in the prefix topology are unique. -/
lemma WordSeqTendsto.unique {u : ℕ → List ℕ} {a b : ℕ → ℕ}
    (ha : WordSeqTendsto u a) (hb : WordSeqTendsto u b) : a = b := by
  ext n
  obtain ⟨I₁, h₁⟩ := ha (n + 1)
  obtain ⟨I₂, h₂⟩ := hb (n + 1)
  have heq : List.infPrefix a (n + 1) = List.infPrefix b (n + 1) :=
    (h₁ (max I₁ I₂) (le_max_left _ _)).symm.trans (h₂ (max I₁ I₂) (le_max_right _ _))
  have hget := congrArg (fun l : List ℕ ↦ l[n]?) heq
  simp only [List.getElem?_infPrefix, Nat.lt_succ_self, ↓reduceIte, Option.some.injEq] at hget
  exact hget

/-- The prefix sequence `i ↦ List.infPrefix a i` converges to `a`. -/
lemma wordSeqTendsto_infPrefix (a : ℕ → ℕ) : WordSeqTendsto (List.infPrefix a) a := by
  intro ℓ
  refine ⟨ℓ, fun i hi ↦ ?_⟩
  apply List.ext_getElem (by simp [hi])
  intro j hj _
  simp only [List.length_take, List.length_infPrefix, Nat.min_eq_left hi] at hj
  simp [List.getElem_infPrefix]

/-- For a simple Parry base `β` with `d_β(1) = t_1 ⋯ t_n 0^ω` (`n ≥ 1`), the finite word
`w_k = (t_1 ⋯ t_{n-1} (t_n - 1))^k t_1 ⋯ t_n`. -/
noncomputable def hollanderWord (β : ℝ) (n k : ℕ) : List ℕ :=
  (List.replicate k
      (List.ofFn fun j : Fin n ↦
        if j.1 = n - 1 then betaExpansion β 1 (n - 1) - 1
        else betaExpansion β 1 j.1)).flatten ++
    List.infPrefix (betaExpansion β 1) n

/-- Definitional unfolding for `hollanderWord`. -/
lemma hollanderWord_def (β : ℝ) (n k : ℕ) :
    hollanderWord β n k =
      (List.replicate k
          (List.ofFn fun j : Fin n ↦
            if j.1 = n - 1 then betaExpansion β 1 (n - 1) - 1
            else betaExpansion β 1 j.1)).flatten ++
        List.infPrefix (betaExpansion β 1) n := by
  rfl

/-- The length of `hollanderWord β n k` is `(k + 1) * n`. -/
@[simp] lemma length_hollanderWord (β : ℝ) (n k : ℕ) :
    (hollanderWord β n k).length = (k + 1) * n := by
  simp only [hollanderWord_def, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_ofFn, List.length_infPrefix, smul_eq_mul]
  ring

/-- The zero-padded infinite word `w_k 0^ω` attached to `hollanderWord β n k`. -/
noncomputable def hollanderInfWord (β : ℝ) (n k : ℕ) : ℕ → ℕ :=
  fun j ↦ if hj : j < (hollanderWord β n k).length then (hollanderWord β n k)[j] else 0

/-- Definitional unfolding for `hollanderInfWord`. -/
lemma hollanderInfWord_def (β : ℝ) (n k : ℕ) :
    hollanderInfWord β n k =
      fun j ↦ if hj : j < (hollanderWord β n k).length then (hollanderWord β n k)[j] else 0 := by
  rfl

private lemma getElem_flatten_replicate {α : Type*} (b : List α) (k j : ℕ)
    (hj : j < (List.replicate k b).flatten.length) :
    (List.replicate k b).flatten[j]'hj =
      b[j % b.length]'(Nat.mod_lt j (by
        by_contra h0
        have hb0 : b.length = 0 := by omega
        simp [List.length_flatten, List.map_replicate, hb0] at hj)) := by
  induction k generalizing j with
  | zero => simp at hj
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
    by_cases hjb : j < b.length
    · rw [List.getElem_append_left hjb]
      simp [Nat.mod_eq_of_lt hjb]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hjb)]
      have hlt : j - b.length < (List.replicate k b).flatten.length := by
        simp only [List.length_append] at hj; omega
      rw [ih (j - b.length) hlt]
      have hmod : (j - b.length) % b.length = j % b.length := by
        rw [← Nat.add_mod_right (j - b.length) b.length,
          Nat.sub_add_cancel (Nat.le_of_not_lt hjb)]
      simp only [hmod]

/-- Explicit pointwise evaluation of `hollanderInfWord β n k`. -/
lemma hollanderInfWord_apply (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    hollanderInfWord β n k j =
      if j < k * n then
        if j % n = n - 1 then betaExpansion β 1 (n - 1) - 1 else betaExpansion β 1 (j % n)
      else if j < (k + 1) * n then
        betaExpansion β 1 (j - k * n)
      else 0 := by
  set b : List ℕ := List.ofFn fun r : Fin n ↦
    if r.1 = n - 1 then betaExpansion β 1 (n - 1) - 1 else betaExpansion β 1 r.1
  have hblen : b.length = n := by simp [b]
  have hflen : (List.replicate k b).flatten.length = k * n := by
    simp [List.length_flatten, List.map_replicate, hblen]
  have htot_len :
      ((List.replicate k b).flatten ++ List.infPrefix (betaExpansion β 1) n).length =
        (k + 1) * n := by
    simp only [List.length_append, hflen, List.length_infPrefix]
    ring
  have hkn : k * n < (k + 1) * n := by rw [Nat.succ_mul]; omega
  rw [hollanderInfWord_def]
  by_cases hj1 : j < k * n
  · have hj_tot : j < (hollanderWord β n k).length := by rw [length_hollanderWord]; omega
    have hj_rhs :
        j < ((List.replicate k b).flatten ++ List.infPrefix (betaExpansion β 1) n).length := by
      rw [htot_len]; omega
    have hget := congrArg (fun l : List ℕ ↦ l[j]?) (hollanderWord_def β n k)
    rw [List.getElem?_eq_getElem hj_tot, List.getElem?_eq_getElem hj_rhs,
      Option.some.injEq] at hget
    simp only [hj_tot, ↓reduceDIte, hj1, ↓reduceIte]
    rw [hget, List.getElem_append_left (by rw [hflen]; exact hj1), getElem_flatten_replicate]
    simp only [b, hblen, List.getElem_ofFn]
  · by_cases hj2 : j < (k + 1) * n
    · have hj_tot : j < (hollanderWord β n k).length := by rw [length_hollanderWord]; omega
      have hj_rhs :
          j < ((List.replicate k b).flatten ++ List.infPrefix (betaExpansion β 1) n).length := by
        rw [htot_len]; omega
      have hget := congrArg (fun l : List ℕ ↦ l[j]?) (hollanderWord_def β n k)
      rw [List.getElem?_eq_getElem hj_tot, List.getElem?_eq_getElem hj_rhs,
        Option.some.injEq] at hget
      simp only [hj_tot, ↓reduceDIte, hj1, ↓reduceIte, hj2]
      rw [hget, List.getElem_append_right (by rw [hflen]; exact Nat.le_of_not_lt hj1)]
      simp only [hflen, List.getElem_infPrefix]
    · have hj_tot : ¬ j < (hollanderWord β n k).length := by rw [length_hollanderWord]; omega
      simp only [hj_tot, ↓reduceDIte, hj1, ↓reduceIte, hj2]

/-- Shifting `hollanderInfWord β n (k + 1)` by one block of length `n` yields
`hollanderInfWord β n k`. -/
lemma hollanderInfWord_succ_add (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    hollanderInfWord β n (k + 1) (n + j) = hollanderInfWord β n k j := by
  rw [hollanderInfWord_apply β hn, hollanderInfWord_apply β hn]
  have h1 : n + j < (k + 1) * n ↔ j < k * n := by ring_nf; omega
  have h2 : n + j < (k + 1 + 1) * n ↔ j < (k + 1) * n := by ring_nf; omega
  have hmod : (n + j) % n = j % n := Nat.add_mod_left n j
  have hsub : n + j - (k + 1) * n = j - k * n := by
    have : (k + 1) * n = n + k * n := by ring
    omega
  simp only [h1, h2, hmod, hsub]

/-- For a simple Parry base with `d_β(1) = t_1 ⋯ t_n 0^ω`, `hollanderInfWord β n 0 = d_β(1)`. -/
lemma hollanderInfWord_zero_eq_betaExpansion {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hz : ∀ i ≥ n, betaExpansion β 1 i = 0) :
    hollanderInfWord β n 0 = betaExpansion β 1 := by
  ext j
  rw [hollanderInfWord_apply β hn]
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hz j (Nat.le_of_not_lt hj)]

/-- On indices `j < k * n`, `hollanderInfWord β n k` agrees with `quasiGreedyBetaExpansion β`. -/
lemma hollanderInfWord_eq_quasiGreedy_of_lt {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n)
    (ht : betaExpansion β 1 (n - 1) ≠ 0) (hz : ∀ i ≥ n, betaExpansion β 1 i = 0)
    {k j : ℕ} (hj : j < k * n) :
    hollanderInfWord β n k j = quasiGreedyBetaExpansion β j := by
  rw [hollanderInfWord_apply β hn, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
    quasiGreedyBetaExpansion_of_isSimpleParry hβ hn ht hz]

end PrefixConvergence

section HollanderTheorem

/-- Remainder sequence obtained during the greedy decomposition of `U i - 1` of length `i`. -/
private def greedyRem (U : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => U i - 1
  | j + 1 => greedyRem U i j % U (i - 1 - j)

/-- Scaled real remainders `greedyRem U i j / U (i - j)` for `j ≤ i`. -/
private noncomputable def greedyScaledRem (U : ℕ → ℕ) (i j : ℕ) : ℝ :=
  (greedyRem U i j : ℝ) / (U (i - j) : ℝ)

private lemma drop_greedyRepAux_sub_one (U : ℕ → ℕ) (i : ℕ) :
    ∀ j ≤ i, (greedyRepAux U i (U i - 1)).drop j = greedyRepAux U (i - j) (greedyRem U i j)
  | 0, _ => by simp [greedyRem]
  | j + 1, hj => by
    have ih := drop_greedyRepAux_sub_one U i j (by omega)
    have hsplit : i - j = (i - 1 - j) + 1 := by omega
    rw [← List.drop_drop, ih, hsplit, greedyRepAux_succ, List.drop_succ_cons, List.drop_zero]
    rw [show i - (j + 1) = i - 1 - j by omega, greedyRem]

private lemma getElem_greedyRep_sub_one {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {i j : ℕ} (hj : j < i) :
    (greedyRep U (U i - 1))[j]'(by rw [length_greedyRep_apply_sub_one hU]; exact hj) =
      greedyRem U i j / U (i - 1 - j) := by
  have hdrop := drop_greedyRepAux_sub_one U i j hj.le
  have hsplit : i - j = (i - 1 - j) + 1 := by omega
  rw [hsplit, greedyRepAux_succ] at hdrop
  have hget : ((greedyRepAux U i (U i - 1)).drop j)[0]'(by simp; omega) =
      greedyRem U i j / U (i - 1 - j) := by
    simp [hdrop]
  simpa [greedyRep_apply_sub_one hU i] using hget

private lemma greedyRem_lt {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    ∀ j ≤ i, greedyRem U i j < U (i - j)
  | 0, _ => by simpa [greedyRem] using Nat.sub_lt (hU.pos_apply i) Nat.zero_lt_one
  | j + 1, _ => by
    simpa [greedyRem, show i - (j + 1) = i - 1 - j by omega]
      using Nat.mod_lt (greedyRem U i j) (hU.pos_apply (i - 1 - j))

private lemma greedyScaledRem_nonneg (U : ℕ → ℕ) (i j : ℕ) : 0 ≤ greedyScaledRem U i j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma greedyScaledRem_lt_one {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {i j : ℕ} (hj : j ≤ i) : greedyScaledRem U i j < 1 := by
  have hpos : (0 : ℝ) < (U (i - j) : ℝ) := by exact_mod_cast hU.pos_apply (i - j)
  rw [greedyScaledRem, div_lt_one hpos]
  exact_mod_cast greedyRem_lt hU i j hj

private lemma greedyScaledRem_zero_eq {U : ℕ → ℕ} (hU : IsPositionalNumeration U) (i : ℕ) :
    greedyScaledRem U i 0 = 1 - 1 / (U i : ℝ) := by
  have hpos : (0 : ℝ) < (U i : ℝ) := by exact_mod_cast hU.pos_apply i
  rw [greedyScaledRem, Nat.sub_zero, greedyRem, Nat.cast_sub (hU.one_le_apply i), Nat.cast_one,
    sub_div, div_self hpos.ne']

private lemma tendsto_greedyScaledRem_zero {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    Tendsto (fun i : ℕ ↦ greedyScaledRem U i 0) atTop (nhds 1) := by
  have hinv : Tendsto (fun i : ℕ ↦ (1 : ℝ) / (U i : ℝ)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
      (fun i ↦ one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hU.add_one_le_apply i))
  simpa only [greedyScaledRem_zero_eq hU, sub_zero] using tendsto_const_nhds.sub hinv

private lemma greedyScaledRem_step {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {i j : ℕ} (hj : j < i) :
    ((U (i - j) : ℝ) / (U (i - 1 - j) : ℝ)) * greedyScaledRem U i j =
      ((greedyRem U i j / U (i - 1 - j) : ℕ) : ℝ) + greedyScaledRem U i (j + 1) := by
  have hpos1 : (U (i - j) : ℝ) ≠ 0 := by exact_mod_cast (hU.pos_apply (i - j)).ne'
  have hpos2 : (U (i - 1 - j) : ℝ) ≠ 0 := by exact_mod_cast (hU.pos_apply (i - 1 - j)).ne'
  have hsub : i - (j + 1) = i - 1 - j := by omega
  have hdivmod : (greedyRem U i j : ℝ) =
      ((greedyRem U i j / U (i - 1 - j) : ℕ) : ℝ) * (U (i - 1 - j) : ℝ) +
        (greedyRem U i (j + 1) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' (greedyRem U i j) (U (i - 1 - j))).symm
  rw [greedyScaledRem, greedyScaledRem, hsub, mul_comm, div_mul_div_cancel₀ hpos1, hdivmod,
    add_div, mul_div_cancel_right₀ _ hpos2]

private lemma greedyDigit_eq_floor {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {i j : ℕ} (hj : j < i) :
    greedyRem U i j / U (i - 1 - j) =
      Nat.floor (((U (i - j) : ℝ) / (U (i - 1 - j) : ℝ)) * greedyScaledRem U i j) := by
  rw [greedyScaledRem_step hU hj]
  symm
  refine (Nat.floor_eq_iff
    (add_nonneg (Nat.cast_nonneg _) (greedyScaledRem_nonneg U i (j + 1)))).mpr
    ⟨le_add_of_nonneg_right (greedyScaledRem_nonneg U i (j + 1)), ?_⟩
  linarith [greedyScaledRem_lt_one hU (by omega : j + 1 ≤ i)]

private lemma tendsto_ratio_shift {U : ℕ → ℕ} {β : ℝ}
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β)) (j : ℕ) :
    Tendsto (fun i : ℕ ↦ (U (i - j) : ℝ) / (U (i - 1 - j) : ℝ)) atTop (nhds β) := by
  have hsub_tend : Tendsto (fun i : ℕ ↦ i - 1 - j) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + j + 1, fun i hi ↦ by omega⟩
  refine (hdom.comp hsub_tend).congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with i hi
  simp only [Function.comp_apply, show i - 1 - j + 1 = i - j by omega]

/-- Hollander's theorem in the non-simple-Parry case: if `U` has dominant root `β > 1` which is
not a simple Parry number, then `lim_{i → ∞} greedyRep U (U i - 1) = d_β(1)`. -/
theorem pro_convergence_real_bases_not_simple {U : ℕ → ℕ} {β : ℝ}
    (hU : IsPositionalNumeration U) (hβ : 1 < β)
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β))
    (hnot : ¬ IsSimpleParry β) :
    WordSeqTendsto (fun i ↦ greedyRep U (U i - 1)) (betaExpansion β 1) := by
  have hstep : ∀ j : ℕ,
      Tendsto (fun i : ℕ ↦ greedyScaledRem U i j) atTop (nhds (betaRemainder β 1 j)) ∧
        ∀ᶠ i in atTop, j < i ∧ greedyRem U i j / U (i - 1 - j) = betaExpansion β 1 j := by
    intro j
    induction j with
    | zero =>
      have h0 : Tendsto (fun i : ℕ ↦ greedyScaledRem U i 0) atTop (nhds (betaRemainder β 1 0)) := by
        rw [betaRemainder_zero]
        exact tendsto_greedyScaledRem_zero hU
      have hmul : Tendsto (fun i : ℕ ↦
          ((U (i - 0) : ℝ) / (U (i - 1 - 0) : ℝ)) * greedyScaledRem U i 0)
          atTop (nhds (β * betaRemainder β 1 0)) :=
        (tendsto_ratio_shift hdom 0).mul h0
      have hr1_pos : 0 < betaRemainder β 1 1 :=
        lt_of_le_of_ne (betaRemainder_nonneg (zero_lt_one.trans hβ).le zero_le_one 1) fun h0' ↦
          hnot ((isSimpleParry_iff_exists_betaRemainder_eq_zero hβ).mpr ⟨1, le_rfl, h0'.symm⟩)
      have hr1_lt : betaRemainder β 1 1 < 1 := betaRemainder_lt_one_of_pos le_rfl
      have hioo : Set.Ioo (betaExpansion β 1 0 : ℝ) ((betaExpansion β 1 0 : ℝ) + 1) ∈
          nhds (β * betaRemainder β 1 0) :=
        Ioo_mem_nhds (by linarith [betaRemainder_succ β 1 0])
          (by linarith [betaRemainder_succ β 1 0])
      refine ⟨h0, ?_⟩
      filter_upwards [eventually_ge_atTop 1, hmul.eventually hioo] with i hi ⟨hlo, hhi⟩
      refine ⟨hi, ?_⟩
      rw [greedyDigit_eq_floor hU hi]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo.le)).mpr ⟨hlo.le, hhi⟩
    | succ j ih =>
      have hrem_next : Tendsto (fun i : ℕ ↦ greedyScaledRem U i (j + 1)) atTop
          (nhds (betaRemainder β 1 (j + 1))) := by
        have hmul : Tendsto (fun i : ℕ ↦
            ((U (i - j) : ℝ) / (U (i - 1 - j) : ℝ)) * greedyScaledRem U i j -
              (betaExpansion β 1 j : ℝ))
            atTop (nhds (β * betaRemainder β 1 j - (betaExpansion β 1 j : ℝ))) :=
          ((tendsto_ratio_shift hdom j).mul ih.1).sub tendsto_const_nhds
        rw [betaRemainder_succ]
        refine hmul.congr' ?_
        filter_upwards [ih.2] with i ⟨hji, hdig⟩
        have hst := greedyScaledRem_step hU hji
        rw [hdig] at hst
        linarith
      have hmul : Tendsto (fun i : ℕ ↦
          ((U (i - (j + 1)) : ℝ) / (U (i - 1 - (j + 1)) : ℝ)) * greedyScaledRem U i (j + 1))
          atTop (nhds (β * betaRemainder β 1 (j + 1))) :=
        (tendsto_ratio_shift hdom (j + 1)).mul hrem_next
      have hr_pos : 0 < betaRemainder β 1 (j + 2) :=
        lt_of_le_of_ne (betaRemainder_nonneg (zero_lt_one.trans hβ).le zero_le_one (j + 2))
          fun h0' ↦ hnot ((isSimpleParry_iff_exists_betaRemainder_eq_zero hβ).mpr
            ⟨j + 2, by omega, h0'.symm⟩)
      have hr_lt : betaRemainder β 1 (j + 2) < 1 := betaRemainder_lt_one_of_pos (by omega)
      have hioo :
          Set.Ioo (betaExpansion β 1 (j + 1) : ℝ) ((betaExpansion β 1 (j + 1) : ℝ) + 1) ∈
            nhds (β * betaRemainder β 1 (j + 1)) :=
        Ioo_mem_nhds (by linarith [betaRemainder_succ β 1 (j + 1)])
          (by linarith [betaRemainder_succ β 1 (j + 1)])
      refine ⟨hrem_next, ?_⟩
      filter_upwards [eventually_ge_atTop (j + 2), hmul.eventually hioo] with i hi ⟨hlo, hhi⟩
      refine ⟨by omega, ?_⟩
      rw [greedyDigit_eq_floor hU (by omega)]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo.le)).mpr ⟨hlo.le, hhi⟩
  intro ℓ
  have hall : ∀ᶠ i in atTop, ℓ ≤ i ∧
      ∀ j ∈ Finset.range ℓ, greedyRem U i j / U (i - 1 - j) = betaExpansion β 1 j := by
    refine (eventually_ge_atTop ℓ).and ?_
    exact (Finset.eventually_all (Finset.range ℓ)).mpr fun j _ ↦ (hstep j).2.mono fun _ h ↦ h.2
  obtain ⟨I, hI⟩ := eventually_atTop.mp hall
  refine ⟨I, fun i hi ↦ ?_⟩
  obtain ⟨hℓi, hdigs⟩ := hI i hi
  apply List.ext_getElem (by simp [length_greedyRep_apply_sub_one hU, hℓi])
  intro j hj _
  simp only [List.length_take, length_greedyRep_apply_sub_one hU, Nat.min_eq_left hℓi] at hj
  rw [List.getElem_take, List.getElem_infPrefix, getElem_greedyRep_sub_one hU (hj.trans_le hℓi)]
  exact hdigs j (Finset.mem_range.mpr hj)

private lemma greedy_zero_tail {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {β : ℝ} (hβ : 1 < β) :
    ∀ L : ℕ, ∃ δ > 0, ∀ i s : ℕ, s + L ≤ i → greedyScaledRem U i s < δ →
      (∀ r < L, (U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) < β + 1) →
      ∀ r < L, greedyRem U i (s + r) / U (i - 1 - (s + r)) = 0 := by
  intro L
  have hβ1 : (1 : ℝ) < β + 1 := by linarith
  have hβ1pos : 0 < β + 1 := by linarith
  refine ⟨1 / (β + 1) ^ L, by positivity, fun i s hsi hxs hq ↦ ?_⟩
  have hbound : ∀ r ≤ L, greedyScaledRem U i (s + r) < (β + 1) ^ r / (β + 1) ^ L := by
    intro r hr
    induction r with
    | zero => simpa using hxs
    | succ r ih =>
      have hrlt : r < L := by omega
      have hsr : s + r < i := by omega
      have hstep := greedyScaledRem_step hU hsr
      have hq_nonneg : 0 ≤ (U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) := by positivity
      have hmul_lt : ((U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ)) *
          greedyScaledRem U i (s + r) < (β + 1) ^ (r + 1) / (β + 1) ^ L := by
        calc ((U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ)) * greedyScaledRem U i (s + r)
            < (β + 1) * ((β + 1) ^ r / (β + 1) ^ L) := by
              rcases eq_or_lt_of_le (greedyScaledRem_nonneg U i (s + r)) with h0 | hpos
              · rw [← h0, mul_zero]; positivity
              · exact mul_lt_mul'' (hq r hrlt) (ih hrlt.le) hq_nonneg hpos.le
          _ = (β + 1) ^ (r + 1) / (β + 1) ^ L := by rw [pow_succ', mul_div_assoc']
      have hle_one : (β + 1) ^ (r + 1) / (β + 1) ^ L ≤ 1 := by
        rw [div_le_one (pow_pos hβ1pos L)]
        exact pow_le_pow_right₀ hβ1.le hr
      have hd0 : greedyRem U i (s + r) / U (i - 1 - (s + r)) = 0 := by
        rw [greedyDigit_eq_floor hU hsr]
        exact Nat.floor_eq_zero.mpr (hmul_lt.trans_le hle_one)
      rw [hd0, Nat.cast_zero, zero_add] at hstep
      simpa only [← Nat.add_assoc, ← hstep] using hmul_lt
  intro r hr
  have hsr : s + r < i := by omega
  rw [greedyDigit_eq_floor hU hsr]
  have hq_nonneg : 0 ≤ (U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) := by positivity
  have hmul_lt : ((U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ)) *
      greedyScaledRem U i (s + r) < (β + 1) ^ (r + 1) / (β + 1) ^ L := by
    calc ((U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ)) * greedyScaledRem U i (s + r)
        < (β + 1) * ((β + 1) ^ r / (β + 1) ^ L) := by
          rcases eq_or_lt_of_le (greedyScaledRem_nonneg U i (s + r)) with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul'' (hq r hr) (hbound r hr.le) hq_nonneg hpos.le
      _ = (β + 1) ^ (r + 1) / (β + 1) ^ L := by rw [pow_succ', mul_div_assoc']
  have hle_one : (β + 1) ^ (r + 1) / (β + 1) ^ L ≤ 1 := by
    rw [div_le_one (pow_pos hβ1pos L)]
    exact pow_le_pow_right₀ hβ1.le (by omega)
  exact Nat.floor_eq_zero.mpr (hmul_lt.trans_le hle_one)

private lemma betaRemainder_pos_of_lt_last {β : ℝ} (hβ : 1 < β) {n : ℕ}
    (ht : betaExpansion β 1 (n - 1) ≠ 0) {m : ℕ} (hm : m < n) :
    0 < betaRemainder β 1 m := by
  refine lt_of_le_of_ne
    (betaRemainder_nonneg (zero_lt_one.trans hβ).le zero_le_one m) fun h0 ↦ ?_
  have hzero : ∀ k ≥ m, betaRemainder β 1 k = 0 ∧ betaExpansion β 1 k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero =>
      exact ⟨h0.symm, by rw [Nat.add_zero, betaExpansion_apply, ← h0, mul_zero, Nat.floor_zero]⟩
    | succ d ih =>
      obtain ⟨ihr, ihd⟩ := ih (by omega)
      have hr : betaRemainder β 1 (m + d + 1) = 0 := by
        rw [betaRemainder_succ, ihr, ihd, mul_zero, Nat.cast_zero, sub_zero]
      exact ⟨hr, by rw [← Nat.add_assoc, betaExpansion_apply, hr, mul_zero, Nat.floor_zero]⟩
  exact ht (hzero (n - 1) (by omega)).2

private lemma greedy_prefix_approx {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {β : ℝ}
    (hβ : 1 < β) {n : ℕ} (ht : betaExpansion β 1 (n - 1) ≠ 0) :
    ∀ m ≤ n - 1, ∀ η > 0, ∃ δ > 0, ∀ i s : ℕ, s + m ≤ i →
      1 - δ < greedyScaledRem U i s →
      (∀ r < m, |(U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) - β| < δ) →
      (∀ r < m, greedyRem U i (s + r) / U (i - 1 - (s + r)) = betaExpansion β 1 r) ∧
        |greedyScaledRem U i (s + m) - betaRemainder β 1 m| < η := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  intro m
  induction m with
  | zero =>
    intro _ η hη
    refine ⟨η, hη, fun i s hsi hxs _ ↦ ⟨fun _ hr ↦ absurd hr (Nat.not_lt_zero _), ?_⟩⟩
    have hlt1 := greedyScaledRem_lt_one hU (by omega : s ≤ i)
    simp only [Nat.add_zero, betaRemainder_zero, abs_lt]
    constructor <;> linarith
  | succ m ih =>
    intro hmn η hη
    have hm1_lt : m + 1 < n := by omega
    have hr_pos : 0 < betaRemainder β 1 (m + 1) := betaRemainder_pos_of_lt_last hβ ht hm1_lt
    have hr_lt : betaRemainder β 1 (m + 1) < 1 := betaRemainder_lt_one_of_pos (Nat.succ_pos m)
    set γ := min (min (betaRemainder β 1 (m + 1)) (1 - betaRemainder β 1 (m + 1))) η
    have hγ : 0 < γ := lt_min (lt_min hr_pos (sub_pos.mpr hr_lt)) hη
    obtain ⟨δ₁, hδ₁, hIH⟩ := ih (by omega) (γ / (2 * β)) (by positivity)
    refine ⟨min δ₁ (γ / 2), lt_min hδ₁ (by positivity), fun i s hsi hxs hq ↦ ?_⟩
    obtain ⟨hdigs, hrem⟩ := hIH i s (by omega) (by linarith [min_le_left δ₁ (γ / 2)])
      (fun r hr ↦ (hq r (by omega)).trans_le (min_le_left _ _))
    have hsm : s + m < i := by omega
    set q := (U (i - (s + m)) : ℝ) / (U (i - 1 - (s + m)) : ℝ)
    set x := greedyScaledRem U i (s + m)
    have hq_close : |q - β| < γ / 2 := (hq m (Nat.lt_succ_self m)).trans_le (min_le_right _ _)
    have hx0 : 0 ≤ x := greedyScaledRem_nonneg U i (s + m)
    have hx1 : x < 1 := greedyScaledRem_lt_one hU (by omega)
    have hmul_close : |q * x - β * betaRemainder β 1 m| < γ := by
      have hdecomp : q * x - β * betaRemainder β 1 m =
          (q - β) * x + β * (x - betaRemainder β 1 m) := by ring
      rw [hdecomp]
      calc |(q - β) * x + β * (x - betaRemainder β 1 m)|
          ≤ |(q - β) * x| + |β * (x - betaRemainder β 1 m)| := abs_add_le _ _
        _ = |q - β| * |x| + |β| * |x - betaRemainder β 1 m| := by rw [abs_mul, abs_mul]
        _ = |q - β| * x + β * |x - betaRemainder β 1 m| := by
            rw [abs_of_nonneg hx0, abs_of_pos hβpos]
        _ ≤ |q - β| * 1 + β * |x - betaRemainder β 1 m| := by gcongr
        _ < γ / 2 * 1 + β * (γ / (2 * β)) := by gcongr
        _ = γ := by field_simp; ring
    have hγ1 : γ ≤ betaRemainder β 1 (m + 1) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hγ2 : γ ≤ 1 - betaRemainder β 1 (m + 1) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hγ3 : γ ≤ η := min_le_right _ _
    have hrec := betaRemainder_succ β 1 m
    have habs := abs_lt.mp hmul_close
    have hlo : (betaExpansion β 1 m : ℝ) < q * x := by linarith
    have hhi : q * x < (betaExpansion β 1 m : ℝ) + 1 := by linarith
    have hdig_m : greedyRem U i (s + m) / U (i - 1 - (s + m)) = betaExpansion β 1 m := by
      rw [greedyDigit_eq_floor hU hsm]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo.le)).mpr ⟨hlo.le, hhi⟩
    have hstep_m := greedyScaledRem_step hU hsm
    rw [hdig_m] at hstep_m
    have hnext_eq : greedyScaledRem U i (s + (m + 1)) - betaRemainder β 1 (m + 1) =
        q * x - β * betaRemainder β 1 m := by
      rw [← Nat.add_assoc, hrec]
      linarith
    refine ⟨fun r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hdigs r) (fun h ↦ h ▸ hdig_m), ?_⟩
    rw [hnext_eq]
    exact hmul_close.trans_le hγ3

private lemma greedy_block_simple {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {β : ℝ}
    (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) (ht : betaExpansion β 1 (n - 1) ≠ 0)
    (hz : ∀ i ≥ n, betaExpansion β 1 i = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ i s : ℕ, s + n ≤ i →
      1 - δ < greedyScaledRem U i s →
      (∀ r < n, |(U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) - β| < δ) →
      (∀ r < n - 1, greedyRem U i (s + r) / U (i - 1 - (s + r)) = betaExpansion β 1 r) ∧
        ((greedyRem U i (s + (n - 1)) / U (i - 1 - (s + (n - 1))) = betaExpansion β 1 (n - 1) ∧
            greedyScaledRem U i (s + n) < ε) ∨
          (greedyRem U i (s + (n - 1)) / U (i - 1 - (s + (n - 1))) =
              betaExpansion β 1 (n - 1) - 1 ∧
            1 - ε < greedyScaledRem U i (s + n))) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hrn0 : betaRemainder β 1 n = 0 := by
    have hsum := betaExpansion_tail_hasSum hβ zero_le_one le_rfl n
    have h0 : (fun k : ℕ ↦ (betaExpansion β 1 (n + k) : ℝ) / β ^ (k + 1)) = 0 :=
      funext fun k ↦ by simp [hz (n + k) (by omega)]
    rw [h0] at hsum
    exact (hasSum_zero.unique hsum).symm
  have hmul_last : β * betaRemainder β 1 (n - 1) = (betaExpansion β 1 (n - 1) : ℝ) := by
    have hs := betaRemainder_succ β 1 (n - 1)
    rw [Nat.sub_add_cancel hn, hrn0] at hs
    linarith
  intro ε hε
  set ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨δ₁, hδ₁, hpre⟩ := greedy_prefix_approx hU hβ ht (n - 1) le_rfl (ε' / (2 * β))
    (by positivity)
  refine ⟨min δ₁ (ε' / 2), lt_min hδ₁ (by positivity), fun i s hsi hxs hq ↦ ?_⟩
  obtain ⟨hdigs, hrem⟩ := hpre i s (by omega) (by linarith [min_le_left δ₁ (ε' / 2)])
    (fun r hr ↦ (hq r (by omega)).trans_le (min_le_left _ _))
  have hslast : s + (n - 1) < i := by omega
  set q := (U (i - (s + (n - 1))) : ℝ) / (U (i - 1 - (s + (n - 1))) : ℝ)
  set x := greedyScaledRem U i (s + (n - 1))
  set t := betaExpansion β 1 (n - 1)
  have hq_close : |q - β| < ε' / 2 :=
    (hq (n - 1) (by omega)).trans_le (min_le_right _ _)
  have hx0 : 0 ≤ x := greedyScaledRem_nonneg U i (s + (n - 1))
  have hx1 : x < 1 := greedyScaledRem_lt_one hU (by omega)
  have hmul_close : |q * x - (t : ℝ)| < ε' := by
    rw [← hmul_last]
    have hdecomp : q * x - β * betaRemainder β 1 (n - 1) =
        (q - β) * x + β * (x - betaRemainder β 1 (n - 1)) := by ring
    rw [hdecomp]
    calc |(q - β) * x + β * (x - betaRemainder β 1 (n - 1))|
        ≤ |(q - β) * x| + |β * (x - betaRemainder β 1 (n - 1))| := abs_add_le _ _
      _ = |q - β| * x + β * |x - betaRemainder β 1 (n - 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_pos hβpos]
      _ ≤ |q - β| * 1 + β * |x - betaRemainder β 1 (n - 1)| := by gcongr
      _ < ε' / 2 * 1 + β * (ε' / (2 * β)) := by gcongr
      _ = ε' := by field_simp; ring
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have habs := abs_lt.mp hmul_close
  have hstep := greedyScaledRem_step hU hslast
  have hsn_eq : s + (n - 1) + 1 = s + n := by omega
  refine ⟨hdigs, ?_⟩
  by_cases hge : (t : ℝ) ≤ q * x
  · left
    have hdig : greedyRem U i (s + (n - 1)) / U (i - 1 - (s + (n - 1))) = t := by
      rw [greedyDigit_eq_floor hU hslast]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hge)).mpr ⟨hge, by linarith⟩
    rw [hdig, hsn_eq] at hstep
    exact ⟨hdig, by linarith⟩
  · right
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    have hcast_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub ht1, Nat.cast_one]
    have hlo : ((t - 1 : ℕ) : ℝ) ≤ q * x := by rw [hcast_sub]; linarith
    have hhi : q * x < ((t - 1 : ℕ) : ℝ) + 1 := by rw [hcast_sub]; linarith
    have hdig : greedyRem U i (s + (n - 1)) / U (i - 1 - (s + (n - 1))) = t - 1 := by
      rw [greedyDigit_eq_floor hU hslast]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlo)).mpr ⟨hlo, hhi⟩
    rw [hdig, hsn_eq, hcast_sub] at hstep
    exact ⟨hdig, by linarith⟩

private lemma greedy_blocks_simple {U : ℕ → ℕ} (hU : IsPositionalNumeration U) {β : ℝ}
    (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n) (ht : betaExpansion β 1 (n - 1) ≠ 0)
    (hz : ∀ i ≥ n, betaExpansion β 1 i = 0) :
    ∀ M : ℕ, ∃ δ > 0, ∀ i s : ℕ, s + M * n ≤ i →
      1 - δ < greedyScaledRem U i s →
      (∀ r < M * n, |(U (i - (s + r)) : ℝ) / (U (i - 1 - (s + r)) : ℝ) - β| < δ) →
      ∃ k ≤ M, ∀ j < M * n,
        greedyRem U i (s + j) / U (i - 1 - (s + j)) = hollanderInfWord β n k j := by
  intro M
  induction M with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ ⟨0, le_rfl, fun _ hj ↦ by simp at hj⟩⟩
  | succ M ih =>
    obtain ⟨δ_zero, hδ_zero, hzero⟩ := greedy_zero_tail hU hβ (M * n)
    obtain ⟨δ_next, hδ_next, hnext⟩ := ih
    obtain ⟨δ_blk, hδ_blk, hblk⟩ := greedy_block_simple hU hβ hn ht hz
      (min δ_zero δ_next) (lt_min hδ_zero hδ_next)
    refine ⟨min (min δ_blk δ_next) 1, lt_min (lt_min hδ_blk hδ_next) zero_lt_one,
      fun i s hsi hxs hq ↦ ?_⟩
    have hM1 : (M + 1) * n = n + M * n := by ring
    obtain ⟨hpre, hbr⟩ := hblk i s (by omega)
      (by linarith [min_le_left (min δ_blk δ_next) 1, min_le_left δ_blk δ_next])
      (fun r hr ↦ (hq r (by omega)).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rcases hbr with ⟨hlast, hrem_small⟩ | ⟨hlast, hrem_close⟩
    · have hq_tail : ∀ r < M * n,
          (U (i - (s + n + r)) : ℝ) / (U (i - 1 - (s + n + r)) : ℝ) < β + 1 := by
        intro r hr
        have h1 := (hq (n + r) (by omega)).trans_le (min_le_right _ _)
        rw [Nat.add_assoc]
        linarith [(abs_lt.mp h1).2]
      have hzeros := hzero i (s + n) (by omega) (hrem_small.trans_le (min_le_left _ _)) hq_tail
      refine ⟨0, Nat.zero_le _, fun j hj ↦ ?_⟩
      rw [hollanderInfWord_zero_eq_betaExpansion hn hz]
      by_cases hjn : j < n
      · rcases eq_or_lt_of_le (show j ≤ n - 1 by omega) with rfl | hjlt
        · exact hlast
        · exact hpre j hjlt
      · rw [hz j (Nat.le_of_not_lt hjn)]
        have hsub : j = n + (j - n) := by omega
        rw [hsub, ← Nat.add_assoc]
        exact hzeros (j - n) (by omega)
    · have hq_next : ∀ r < M * n,
          |(U (i - (s + n + r)) : ℝ) / (U (i - 1 - (s + n + r)) : ℝ) - β| < δ_next := by
        intro r hr
        rw [Nat.add_assoc]
        exact (hq (n + r) (by omega)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨k, hkM, htail⟩ := hnext i (s + n) (by omega)
        (by linarith [min_le_right δ_zero δ_next]) hq_next
      refine ⟨k + 1, Nat.succ_le_succ hkM, fun j hj ↦ ?_⟩
      by_cases hjn : j < n
      · have hjk : j < (k + 1) * n := by nlinarith
        rw [hollanderInfWord_apply β hn, ite_eq_left_iff.mpr fun h ↦ absurd hjk h,
          Nat.mod_eq_of_lt hjn]
        by_cases hjeq : j = n - 1
        · subst hjeq; simp [hlast]
        · simp [hjeq, hpre j (by omega)]
      · have hsub : j = n + (j - n) := by omega
        rw [hsub, hollanderInfWord_succ_add β hn, ← Nat.add_assoc]
        exact htail (j - n) (by omega)

/-- Hollander's theorem in the simple Parry case: for every prefix length `ℓ`, eventually every
`greedyRep U (U i - 1)` agrees on its length-`ℓ` prefix with `w_k 0^ω` for some `k : ℕ`. -/
theorem pro_convergence_real_bases_simple {U : ℕ → ℕ} {β : ℝ} {n : ℕ}
    (hU : IsPositionalNumeration U) (hβ : 1 < β)
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β))
    (hn : 1 ≤ n) (ht : betaExpansion β 1 (n - 1) ≠ 0)
    (hz : ∀ i ≥ n, betaExpansion β 1 i = 0) :
    ∀ ℓ : ℕ, ∃ I : ℕ, ∀ i ≥ I, ∃ k : ℕ,
      (greedyRep U (U i - 1)).take ℓ = List.infPrefix (hollanderInfWord β n k) ℓ := by
  intro ℓ
  obtain ⟨δ, hδ, hblks⟩ := greedy_blocks_simple hU hβ hn ht hz ℓ
  have hrem0 := (tendsto_greedyScaledRem_zero hU).eventually (Ioi_mem_nhds (sub_lt_self 1 hδ))
  have hrat := hdom.eventually (Metric.ball_mem_nhds β hδ)
  obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp hrem0
  obtain ⟨I₂, hI₂⟩ := eventually_atTop.mp hrat
  refine ⟨max I₁ (I₂ + ℓ * n), fun i hi ↦ ?_⟩
  have hi_len : ℓ * n ≤ i := by
    have : I₂ + ℓ * n ≤ i := le_trans (le_max_right _ _) hi
    omega
  have hℓi : ℓ ≤ i := le_trans (Nat.le_mul_of_pos_right ℓ hn) hi_len
  have hq : ∀ r < ℓ * n, |(U (i - (0 + r)) : ℝ) / (U (i - 1 - (0 + r)) : ℝ) - β| < δ := by
    intro r hr
    have hidx : I₂ ≤ i - 1 - r := by
      have : I₂ + ℓ * n ≤ i := le_trans (le_max_right _ _) hi
      omega
    have hball := hI₂ (i - 1 - r) hidx
    rw [Real.dist_eq, show i - 1 - r + 1 = i - r by omega] at hball
    simpa only [Nat.zero_add] using hball
  obtain ⟨k, _, hdigs⟩ := hblks i 0 (by simpa using hi_len)
    (hI₁ i (le_trans (le_max_left _ _) hi)) hq
  refine ⟨k, List.ext_getElem (by simp [length_greedyRep_apply_sub_one hU, hℓi]) fun j hj _ ↦ ?_⟩
  simp only [List.length_take, length_greedyRep_apply_sub_one hU, Nat.min_eq_left hℓi] at hj
  rw [List.getElem_take, List.getElem_infPrefix, getElem_greedyRep_sub_one hU (hj.trans_le hℓi)]
  simpa only [Nat.zero_add] using hdigs j (lt_of_lt_of_le hj (Nat.le_mul_of_pos_right ℓ hn))

/-- Combined statement of Hollander's theorem for positional numeration systems with dominant root
`β > 1`. -/
theorem pro_convergence_real_bases {U : ℕ → ℕ} {β : ℝ}
    (hU : IsPositionalNumeration U) (hβ : 1 < β)
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β)) :
    (¬ IsSimpleParry β → WordSeqTendsto (fun i ↦ greedyRep U (U i - 1)) (betaExpansion β 1)) ∧
      (IsSimpleParry β → ∃ n : ℕ, 1 ≤ n ∧ betaExpansion β 1 (n - 1) ≠ 0 ∧
        (∀ i ≥ n, betaExpansion β 1 i = 0) ∧
        ∀ ℓ : ℕ, ∃ I : ℕ, ∀ i ≥ I, ∃ k : ℕ,
          (greedyRep U (U i - 1)).take ℓ = List.infPrefix (hollanderInfWord β n k) ℓ) := by
  refine ⟨pro_convergence_real_bases_not_simple hU hβ hdom, fun hsp ↦ ?_⟩
  classical
  have hex : ∃ m : ℕ, ∀ i ≥ m, betaExpansion β 1 i = 0 := (isSimpleParry_iff.mp hsp).2
  let n := Nat.find hex
  have hn1 : 1 ≤ n := by
    by_contra h0
    have h1 := (Nat.find_spec hex) 0 (by omega)
    have h2 := betaExpansion_one_zero_pos hβ
    omega
  have hnz : betaExpansion β 1 (n - 1) ≠ 0 := fun hz ↦
    Nat.find_min hex (Nat.sub_lt hn1 zero_lt_one) fun i hi ↦
      (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ hz) fun h ↦ (Nat.find_spec hex) i (by omega)
  exact ⟨n, hn1, hnz, Nat.find_spec hex,
    pro_convergence_real_bases_simple hU hβ hdom hn1 hnz (Nat.find_spec hex)⟩

end HollanderTheorem

end Papers.arxiv_2202_04938
