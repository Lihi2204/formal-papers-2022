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

public import Papers.arxiv_2202_04938.HollanderConvergence
public import Papers.arxiv_2202_04938.MainCharacterization

/-!
# Lexicographically Greatest Words Characterization of Bertrand Systems

This module completes Section 5 of Charlier–Cisternino–Stipulanti, proving the refinement of
Hollander's theorem ruling out $w_k 0^\omega$ ($k \ge 1$) as limits of
$\mathrm{rep}_U(U(i) - 1)$, the full unconditional characterization of Bertrand numeration systems
via $\mathrm{rep}_U(U(i) - 1)$ (`\label{Thm : ConvergenceBertrand}`), and the exact case-by-case
correspondence between `\label{Thm : NewBertrand}` and `\label{Thm : ConvergenceBertrand}`.

## Main declarations

- `pro_convergence_wj_not_possible`: if $\lim_{i \to \infty} \mathrm{rep}_U(U(i) - 1)$ exists for a
  positional numeration system with dominant root $\beta > 1$, then the limit equals either
  $d_\beta^*(1)$ or $d_\beta(1)$.
- `isBertrandNumeration_of_greedyRep_eq_infPrefix_cases`: sufficiency half of
  `\label{Thm : ConvergenceBertrand}`.
- `greedyRep_eq_infPrefix_of_isBertrand_of_dominantRoot`: dominant-root necessity step combining
  `\label{Lem : ConvergenceBertrand}` with `pro_convergence_wj_not_possible`.
- `thm_convergence_bertrand`: full unconditional characterization
  `\label{Thm : ConvergenceBertrand}` of Bertrand numeration systems via
  $\mathrm{rep}_U(U(i) - 1) = \mathrm{Pref}_i(a)$ for
  $a \in \{10^\omega, d_\beta^*(1), d_\beta(1)\}$.
- `numerationLanguage_eq_canonicalBetaShiftSet_iff_greedyRep_eq`,
  `numerationLanguage_eq_nonCanonicalBetaShiftSet_iff_greedyRep_eq`,
  `thm_convergence_bertrand_case_correspondence`: individual equivalence between the three cases of
  `thm_new_bertrand_iff` and the three cases of `thm_convergence_bertrand`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938v1`), Section 5,
lines 561–592:
- `\label{Pro : ConvergenceWjNotPossible}` (lines 566–573) — `pro_convergence_wj_not_possible`.
- `\label{Thm : ConvergenceBertrand}` (lines 577–589) —
  `isBertrandNumeration_of_greedyRep_eq_infPrefix_cases`,
  `greedyRep_eq_infPrefix_of_isBertrand_of_dominantRoot`, `thm_convergence_bertrand`.
- Case-correspondence remark (line 591) — `thm_convergence_bertrand_case_correspondence`.

-/

public section

namespace Papers.arxiv_2202_04938

open Filter

section RefinementOfHollander

private lemma evalDigits_infPrefix_le_of_take {U : ℕ → ℕ} {w : List ℕ} {a : ℕ → ℕ} {n : ℕ}
    (htake : w.take n = List.infPrefix a n) :
    evalDigits (fun r ↦ U (r + (w.length - n))) (List.infPrefix a n) ≤ evalDigits U w := by
  have hsplit : evalDigits U w =
      evalDigits (fun r ↦ U (r + (w.length - n))) (List.infPrefix a n) +
        evalDigits U (w.drop n) := by
    conv_lhs => rw [← List.take_append_drop n w, htake, evalDigits_append]
    simp only [List.length_drop]
  omega

private lemma evalDigits_lt_add_unit_of_take {U : ℕ → ℕ} (hU : IsPositionalNumeration U)
    {i n : ℕ} (hni : n ≤ i) {a : ℕ → ℕ}
    (htake : (greedyRep U (U i - 1)).take n = List.infPrefix a n) :
    U i - 1 < evalDigits (fun r ↦ U (r + (i - n))) (List.infPrefix a n) + U (i - n) := by
  set w := greedyRep U (U i - 1)
  have hwlen : w.length = i := length_greedyRep_apply_sub_one hU i
  have hval : evalDigits U w = U i - 1 := evalDigits_greedyRep hU (U i - 1)
  have hrem : evalDigits U (w.drop n) < U (i - n) := by
    have h := evalDigits_drop_greedyRep_lt hU (U i - 1) (k := i - n) (by rw [hwlen]; omega)
    rwa [hwlen, Nat.sub_sub_self hni] at h
  have hsplit : evalDigits U w =
      evalDigits (fun r ↦ U (r + (i - n))) (List.infPrefix a n) + evalDigits U (w.drop n) := by
    conv_lhs => rw [← List.take_append_drop n w, htake, evalDigits_append]
    simp only [List.length_drop, hwlen]
  omega

private lemma evalDigits_inc_last (U : ℕ → ℕ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ht : 1 ≤ a (n - 1)) :
    evalDigits U (List.infPrefix (fun j ↦ if j = n - 1 then a (n - 1) - 1 else a j) n) + U 0 =
      evalDigits U (List.infPrefix a n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel] at ht ⊢
  have hpre :
      List.infPrefix (fun j ↦ if j = m then a m - 1 else a j) m = List.infPrefix a m := by
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.length_infPrefix] at hj
    simp [List.getElem_infPrefix, Nat.ne_of_lt hj]
  rw [List.infPrefix_succ, List.infPrefix_succ, hpre, evalDigits_append, evalDigits_append]
  simp only [List.length_singleton, evalDigits_singleton, ↓reduceIte]
  have h1 : (a m - 1) * U 0 + U 0 = a m * U 0 := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel ht]
  omega

/-- Refinement of Hollander's theorem (`\label{Pro : ConvergenceWjNotPossible}`): if a positional
numeration system `U` has dominant root `β > 1` and `lim_{i → ∞} greedyRep U (U i - 1) = a`, then
`a = d_β^*(1)` or `a = d_β(1)`. -/
theorem pro_convergence_wj_not_possible {U : ℕ → ℕ} {β : ℝ} {a : ℕ → ℕ}
    (hU : IsPositionalNumeration U) (hβ : 1 < β)
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β))
    (hlim : WordSeqTendsto (fun i ↦ greedyRep U (U i - 1)) a) :
    a = quasiGreedyBetaExpansion β ∨ a = betaExpansion β 1 := by
  by_cases hsp : IsSimpleParry β
  · obtain ⟨n, hn1, hnz, hz, hconv⟩ := (pro_convergence_real_bases hU hβ hdom).2 hsp
    have hmatch : ∀ ℓ : ℕ, ∃ k : ℕ,
        List.infPrefix a ℓ = List.infPrefix (hollanderInfWord β n k) ℓ := by
      intro ℓ
      obtain ⟨I₁, hI₁⟩ := wordSeqTendsto_iff.mp hlim ℓ
      obtain ⟨I₂, hI₂⟩ := hconv ℓ
      obtain ⟨k, hk⟩ := hI₂ (max I₁ I₂) (le_max_right _ _)
      exact ⟨k, (hI₁ (max I₁ I₂) (le_max_left _ _)).symm.trans hk⟩
    by_cases hall : ∀ m : ℕ, a (m * n + (n - 1)) = betaExpansion β 1 (n - 1) - 1
    · left
      ext j
      set m := j / n
      obtain ⟨k, hk⟩ := hmatch ((m + 1) * n)
      have hk_gt : m < k := by
        by_contra hle
        have hmk : k * n ≤ m * n := Nat.mul_le_mul_right n (Nat.le_of_not_lt hle)
        have hm1 : (m + 1) * n = m * n + n := Nat.succ_mul m n
        have hk1 : (k + 1) * n = k * n + n := Nat.succ_mul k n
        have hkn : k * n + (n - 1) < (m + 1) * n := by omega
        have hget := congrArg (fun l : List ℕ ↦ l[k * n + (n - 1)]?) hk
        simp only [List.getElem?_infPrefix, ite_eq_left hkn, Option.some.injEq] at hget
        rw [hall k, hollanderInfWord_apply β hn1,
          ite_eq_right (show ¬ k * n + (n - 1) < k * n by omega),
          ite_eq_left (show k * n + (n - 1) < (k + 1) * n by omega),
          Nat.add_sub_cancel_left] at hget
        have ht1 : 1 ≤ betaExpansion β 1 (n - 1) := Nat.pos_of_ne_zero hnz
        omega
      have hj_lt : j < (m + 1) * n := by
        have hdiv : n * m + j % n = j := Nat.div_add_mod j n
        have hmod := Nat.mod_lt j hn1
        have hm1 : (m + 1) * n = n * m + n := by rw [Nat.succ_mul, Nat.mul_comm]
        omega
      have hget := congrArg (fun l : List ℕ ↦ l[j]?) hk
      simp only [List.getElem?_infPrefix, ite_eq_left hj_lt, Option.some.injEq] at hget
      rw [hget]
      have hjk : j < k * n := by
        have hm_le : (m + 1) * n ≤ k * n := Nat.mul_le_mul_right n hk_gt
        omega
      exact hollanderInfWord_eq_quasiGreedy_of_lt hβ hn1 hnz hz hjk
    · classical
      have hex : ∃ m : ℕ, a (m * n + (n - 1)) ≠ betaExpansion β 1 (n - 1) - 1 := by
        push Not at hall; exact hall
      let k := Nat.find hex
      have hk_spec : a (k * n + (n - 1)) ≠ betaExpansion β 1 (n - 1) - 1 := Nat.find_spec hex
      have hk_min : ∀ m < k, a (m * n + (n - 1)) = betaExpansion β 1 (n - 1) - 1 :=
        fun m hm ↦ not_not.mp (Nat.find_min hex hm)
      have ha_eq : a = hollanderInfWord β n k := by
        ext j
        set ℓ := max (j + 1) ((k + 1) * n)
        obtain ⟨k', hk'⟩ := hmatch ℓ
        have hkk' : k' = k := by
          rcases lt_trichotomy k' k with hlt | rfl | hgt
          · exfalso
            have hk1 : (k' + 1) * n ≤ k * n := Nat.mul_le_mul_right n hlt
            have hk_le : (k + 1) * n = k * n + n := Nat.succ_mul k n
            have hk'_le : (k' + 1) * n = k' * n + n := Nat.succ_mul k' n
            have hidx : k' * n + (n - 1) < ℓ :=
              lt_of_lt_of_le (by omega) (le_max_right _ _)
            have hget := congrArg (fun l : List ℕ ↦ l[k' * n + (n - 1)]?) hk'
            simp only [List.getElem?_infPrefix, ite_eq_left hidx, Option.some.injEq] at hget
            rw [hk_min k' hlt, hollanderInfWord_apply β hn1,
              ite_eq_right (show ¬ k' * n + (n - 1) < k' * n by omega),
              ite_eq_left (show k' * n + (n - 1) < (k' + 1) * n by omega),
              Nat.add_sub_cancel_left] at hget
            have ht1 : 1 ≤ betaExpansion β 1 (n - 1) := Nat.pos_of_ne_zero hnz
            omega
          · rfl
          · exfalso
            have hk1 : (k + 1) * n ≤ k' * n := Nat.mul_le_mul_right n hgt
            have hk_le : (k + 1) * n = k * n + n := Nat.succ_mul k n
            have hidx : k * n + (n - 1) < ℓ :=
              lt_of_lt_of_le (by omega) (le_max_right _ _)
            have hget := congrArg (fun l : List ℕ ↦ l[k * n + (n - 1)]?) hk'
            simp only [List.getElem?_infPrefix, ite_eq_left hidx, Option.some.injEq] at hget
            rw [hollanderInfWord_apply β hn1,
              ite_eq_left (show k * n + (n - 1) < k' * n by omega),
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega),
              ite_eq_left rfl] at hget
            exact hk_spec hget
        subst hkk'
        have hjℓ : j < ℓ := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
        have hget := congrArg (fun l : List ℕ ↦ l[j]?) hk'
        simp only [List.getElem?_infPrefix, ite_eq_left hjℓ, Option.some.injEq] at hget
        exact hget
      rcases hk_eq : k with _ | k'
      · right
        rw [ha_eq, hk_eq, hollanderInfWord_zero_eq_betaExpansion hn1 hz]
      · exfalso
        rw [hk_eq] at ha_eq
        rw [ha_eq, wordSeqTendsto_iff] at hlim
        obtain ⟨I₁, hI₁⟩ := hlim n
        obtain ⟨I₂, hI₂⟩ := hlim ((k' + 2) * n)
        set i := max (max I₁ n) I₂
        have hi_n : n ≤ i := le_trans (le_max_right _ _) (le_max_left _ _)
        have hpre_i : (greedyRep U (U i - 1)).take n =
            List.infPrefix (fun j ↦ if j = n - 1 then betaExpansion β 1 (n - 1) - 1
              else betaExpansion β 1 j) n := by
          rw [hI₁ i (le_trans (le_max_left _ _) (le_max_left _ _))]
          apply List.ext_getElem (by simp)
          intro j hj _
          rw [List.length_infPrefix] at hj
          have hjn : j < (k' + 1) * n := by
            have hle : 1 * n ≤ (k' + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos k')
            omega
          rw [List.getElem_infPrefix, List.getElem_infPrefix,
            hollanderInfWord_apply β hn1, ite_eq_left hjn, Nat.mod_eq_of_lt hj]
        have ht1 : 1 ≤ betaExpansion β 1 (n - 1) := Nat.pos_of_ne_zero hnz
        have hlt_left : U i - 1 <
            evalDigits (fun r ↦ U (r + (i - n))) (List.infPrefix (betaExpansion β 1) n) := by
          have h1 := evalDigits_lt_add_unit_of_take hU hi_n hpre_i
          have h2 := evalDigits_inc_last (fun r ↦ U (r + (i - n))) (betaExpansion β 1) hn1 ht1
          simp only [Nat.zero_add] at h2
          omega
        set m := i + (k' + 1) * n
        have hm_ge : I₂ ≤ m := le_trans (le_max_right _ _) (Nat.le_add_right _ _)
        have hpre_m := hI₂ m hm_ge
        set s := (greedyRep U (U m - 1)).drop ((k' + 1) * n)
        have hslen : s.length = i := by
          simp only [s, List.length_drop, length_greedyRep_apply_sub_one hU, m]
          omega
        have hs_lt : evalDigits U s < U i := by
          have h := evalDigits_drop_greedyRep_lt hU (U m - 1) (k := i) (by
            rw [length_greedyRep_apply_sub_one hU]; exact Nat.le_add_right i _)
          rwa [length_greedyRep_apply_sub_one hU, show m - i = (k' + 1) * n by omega] at h
        have hs_take : s.take n = List.infPrefix (betaExpansion β 1) n := by
          apply List.ext_getElem (by simp [hslen, hi_n])
          intro j hj _
          simp only [List.length_take, hslen, Nat.min_eq_left hi_n] at hj
          rw [List.getElem_take, List.getElem_drop, List.getElem_infPrefix]
          have hmul_k2 : (k' + 2) * n = (k' + 1) * n + n := Nat.succ_mul (k' + 1) n
          have hj_tot : (k' + 1) * n + j < (k' + 2) * n := by omega
          have hget := congrArg (fun l : List ℕ ↦ l[(k' + 1) * n + j]?) hpre_m
          have hlen_m : (k' + 1) * n + j < (greedyRep U (U m - 1)).length := by
            rw [length_greedyRep_apply_sub_one hU]; omega
          rw [List.getElem?_take_of_lt hj_tot, List.getElem?_eq_getElem hlen_m,
            List.getElem?_infPrefix, ite_eq_left hj_tot, Option.some.injEq] at hget
          have hj_tot' : (k' + 1) * n + j < (k' + 1 + 1) * n := hj_tot
          rw [hget, hollanderInfWord_apply β hn1,
            ite_eq_right (show ¬ (k' + 1) * n + j < (k' + 1) * n by omega),
            ite_eq_left hj_tot', Nat.add_sub_cancel_left]
        have hle_right :
            evalDigits (fun r ↦ U (r + (i - n))) (List.infPrefix (betaExpansion β 1) n) ≤
              evalDigits U s := by
          simpa only [hslen] using evalDigits_infPrefix_le_of_take (U := U) hs_take
        omega
  · right
    exact hlim.unique (pro_convergence_real_bases_not_simple hU hβ hdom hsp)

end RefinementOfHollander

section BertrandCharacterization

/-- Sufficiency half of the lexicographically-greatest-word characterization of Bertrand numeration
systems: any of the three prefix conditions forces `U` to be Bertrand. -/
theorem isBertrandNumeration_of_greedyRep_eq_infPrefix_cases {U : ℕ → ℕ}
    (hU : IsPositionalNumeration U)
    (h : (∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (fun j ↦ if j = 0 then 1 else 0) i) ∨
      (∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (quasiGreedyBetaExpansion β) i) ∨
      (∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (betaExpansion β 1) i)) :
    IsBertrandNumeration U := by
  have hof : ∀ a : ℕ → ℕ, (∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix a i) →
      IsBertrandNumeration U := fun a ha ↦
    (isBertrandNumeration_iff_exists_infWord hU).mpr ⟨a, fun n ↦
      mem_alphabetSet_of_greedyRep hU <| by
        rw [ha (n + 1)]
        exact List.mem_infPrefix.mpr ⟨n, Nat.lt_succ_self n, rfl⟩, ha⟩
  rcases h with h1 | ⟨_, _, h2⟩ | ⟨_, _, h3⟩
  · exact hof _ h1
  · exact hof _ h2
  · exact hof _ h3

/-- Dominant-root necessity half: a Bertrand numeration system `U` with dominant root `β > 1`
satisfies either `rep_U(U(i) - 1) = Pref_i(d_β^*(1))` for all `i`, or
`rep_U(U(i) - 1) = Pref_i(d_β(1))` for all `i`. -/
theorem greedyRep_eq_infPrefix_of_isBertrand_of_dominantRoot {U : ℕ → ℕ} {β : ℝ}
    (hB : IsBertrandNumeration U) (hβ : 1 < β)
    (hdom : Tendsto (fun i : ℕ ↦ (U (i + 1) : ℝ) / (U i : ℝ)) atTop (nhds β)) :
    (∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (quasiGreedyBetaExpansion β) i) ∨
      (∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (betaExpansion β 1) i) := by
  obtain ⟨a, _, ha⟩ := (isBertrandNumeration_iff_exists_infWord hB.1).mp hB
  have hlim : WordSeqTendsto (fun i ↦ greedyRep U (U i - 1)) a := by
    simpa only [ha] using wordSeqTendsto_infPrefix a
  rcases pro_convergence_wj_not_possible hB.1 hβ hdom hlim with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr ha

/-- Full characterization of Bertrand numeration systems via lexicographically greatest words of
each length (`\label{Thm : ConvergenceBertrand}`): a positional numeration system `U` is Bertrand
iff `rep_U(U(i) - 1) = Pref_i(10^ω)` for all `i`, or `rep_U(U(i) - 1) = Pref_i(d_β^*(1))` for all
`i` for some `β > 1`, or `rep_U(U(i) - 1) = Pref_i(d_β(1))` for all `i` for some `β > 1`. -/
theorem thm_convergence_bertrand {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    IsBertrandNumeration U ↔
      (∀ i : ℕ, greedyRep U (U i - 1) =
        List.infPrefix (fun j ↦ if j = 0 then 1 else 0) i) ∨
      (∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) =
          List.infPrefix (quasiGreedyBetaExpansion β) i) ∨
      (∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) =
          List.infPrefix (betaExpansion β 1) i) := by
  refine ⟨fun hB ↦ ?_, isBertrandNumeration_of_greedyRep_eq_infPrefix_cases hU⟩
  rcases (thm_new_bertrand_iff hU).mp hB with hadd | ⟨β, hβ, hNU⟩ | ⟨β, hβ, hNU⟩
  · left
    intro i
    rw [show U = fun k ↦ k + 1 from funext hadd, Nat.add_sub_cancel]
    exact greedyRep_add_one_sub_one i
  · have hdom := (thm_new_bertrand_canonical hB hβ hNU).2.2.2.2.2.2
    rcases greedyRep_eq_infPrefix_of_isBertrand_of_dominantRoot hB hβ hdom with hq | hb
    · exact Or.inr (Or.inl ⟨β, hβ, hq⟩)
    · exact Or.inr (Or.inr ⟨β, hβ, hb⟩)
  · have hdom := (thm_new_bertrand_nonCanonical hB hβ hNU).2.2.2.2.2.2
    rcases greedyRep_eq_infPrefix_of_isBertrand_of_dominantRoot hB hβ hdom with hq | hb
    · exact Or.inr (Or.inl ⟨β, hβ, hq⟩)
    · exact Or.inr (Or.inr ⟨β, hβ, hb⟩)

/-- For a fixed `β > 1`, `N_U = Fac(S_β)` iff `rep_U(U(i) - 1) = Pref_i(d_β^*(1))` for all `i`. -/
lemma numerationLanguage_eq_canonicalBetaShiftSet_iff_greedyRep_eq {U : ℕ → ℕ}
    (hU : IsPositionalNumeration U) {β : ℝ} (hβ : 1 < β) :
    numerationLanguage U = infSetFactors (canonicalBetaShiftSet β) ↔
      ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (quasiGreedyBetaExpansion β) i := by
  rw [canonicalBetaShiftSet_eq_of_one_lt hβ]
  refine ⟨fun hNU ↦ greedyRep_eq_infPrefix_of_numerationLanguage_shiftMax hU
      (one_le_quasiGreedyBetaExpansion_zero hβ)
      (toLex_shift_quasiGreedyBetaExpansion_le hβ) hNU,
    fun hrep ↦ numerationLanguage_eq_infSetFactors_of_greedyRep_eq hU
      (one_le_quasiGreedyBetaExpansion_zero hβ)
      (fun m _ ↦ toLex_shift_quasiGreedyBetaExpansion_le hβ m) hrep⟩

/-- For a fixed `β > 1`, `N_U = Fac(S_β')` iff `rep_U(U(i) - 1) = Pref_i(d_β(1))` for all `i`. -/
lemma numerationLanguage_eq_nonCanonicalBetaShiftSet_iff_greedyRep_eq {U : ℕ → ℕ}
    (hU : IsPositionalNumeration U) {β : ℝ} (hβ : 1 < β) :
    numerationLanguage U = infSetFactors (nonCanonicalBetaShiftSet β) ↔
      ∀ i : ℕ, greedyRep U (U i - 1) = List.infPrefix (betaExpansion β 1) i := by
  rw [nonCanonicalBetaShiftSet_eq β]
  refine ⟨fun hNU ↦ greedyRep_eq_infPrefix_of_numerationLanguage_shiftMax hU
      (betaExpansion_one_zero_pos hβ)
      (toLex_shift_betaExpansion_one_le hβ) hNU,
    fun hrep ↦ numerationLanguage_eq_infSetFactors_of_greedyRep_eq hU
      (betaExpansion_one_zero_pos hβ)
      (fun m _ ↦ toLex_shift_betaExpansion_one_le hβ m) hrep⟩

/-- Exact case-by-case correspondence between the three cases of `\label{Thm : NewBertrand}`
(`thm_new_bertrand_iff`) and the three cases of `\label{Thm : ConvergenceBertrand}`
(`thm_convergence_bertrand`). -/
theorem thm_convergence_bertrand_case_correspondence {U : ℕ → ℕ} (hU : IsPositionalNumeration U) :
    ((∀ i : ℕ, U i = i + 1) ↔
      ∀ i : ℕ, greedyRep U (U i - 1) =
        List.infPrefix (fun j ↦ if j = 0 then 1 else 0) i) ∧
    ((∃ β > 1, numerationLanguage U = infSetFactors (canonicalBetaShiftSet β)) ↔
      ∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) =
          List.infPrefix (quasiGreedyBetaExpansion β) i) ∧
    ((∃ β > 1, numerationLanguage U = infSetFactors (nonCanonicalBetaShiftSet β)) ↔
      ∃ β : ℝ, 1 < β ∧
        ∀ i : ℕ, greedyRep U (U i - 1) =
          List.infPrefix (betaExpansion β 1) i) := by
  refine ⟨⟨fun h i ↦ ?_, fun h i ↦ ?_⟩,
    exists_congr fun β ↦ and_congr_right fun hβ ↦
      numerationLanguage_eq_canonicalBetaShiftSet_iff_greedyRep_eq hU hβ,
    exists_congr fun β ↦ and_congr_right fun hβ ↦
      numerationLanguage_eq_nonCanonicalBetaShiftSet_iff_greedyRep_eq hU hβ⟩
  · rw [show U = fun k ↦ k + 1 from funext h, Nat.add_sub_cancel]
    exact greedyRep_add_one_sub_one i
  · have hrec := satisfiesBertrandRecurrence_of_greedyRep_eq_infPrefix hU h
    exact congrFun ((eq_bertrandSeqOfWord_of_satisfiesBertrandRecurrence hrec).trans
      (eq_bertrandSeqOfWord_of_satisfiesBertrandRecurrence
        satisfiesBertrandRecurrence_unary).symm) i

end BertrandCharacterization

end Papers.arxiv_2202_04938
