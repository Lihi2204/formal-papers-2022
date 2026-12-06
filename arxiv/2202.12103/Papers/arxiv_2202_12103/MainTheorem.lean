module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Papers.arxiv_2202_12103.Defs

import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.Abel

/-!
# Multiplicative Inverse Theorem for Upho Posets

This module formalizes the main theorem (`thm:main`), strict-chain power equation, and
alternative truncated Möbius-inversion proof (`rem:moebius`) of
Sam Hopkins, *A note on Möbius functions of upho posets* (`arXiv:2202.12103`), isolated inside
`namespace Papers.arxiv_2202_12103`.

## Main declarations

- `Papers.arxiv_2202_12103.botStrictChainFinset`: the finite set of strict chains
  `⊥ = p₀ < p₁ < ⋯ < p_m` ending at rank `i`, represented as strictly monotone maps
  `p : Fin (m + 1) → P` with `p 0 = ⊥` and `grade ℕ (p (Fin.last m)) = i`.
- `Papers.arxiv_2202_12103.coeff_rankGenFun_sub_one_pow`: Eq. `\eqref{eqn:chains}`, proving that
  `PowerSeries.coeff i ((rankGenFun R P - 1) ^ m)` equals the number of strict chains
  `⊥ = p₀ < p₁ < ⋯ < p_m` with `grade ℕ p_m = i`.
- `Papers.arxiv_2202_12103.charGenFun_mul_rankGenFun`: `charGenFun R P * rankGenFun R P = 1` over
  any ring `R`.
- `Papers.arxiv_2202_12103.rankGenFun_mul_charGenFun`: `rankGenFun R P * charGenFun R P = 1` over
  any ring `R`.
- `Papers.arxiv_2202_12103.charGenFun_eq_invOfUnit_rankGenFun` and
  `Papers.arxiv_2202_12103.charGenFun_eq_inv_rankGenFun`: $\chi_P(x) = F_P(x)^{-1}$ in
  $R\llbracket X \rrbracket$ (`invOfUnit` over any `Ring R`, and `⁻¹` over any `Field K`).
- `Papers.arxiv_2202_12103.trunc_charGenFun_mul_rankGenFun_eq_one` and
  `Papers.arxiv_2202_12103.charGenFun_mul_rankGenFun_of_moebius_inversion`: the alternative proof
  of `thm:main` via truncation / formal-power-series limit Möbius inversion.

## Source correspondence

- `upho_moebius.tex`:
  - Theorem (, ll. 79–81): `charGenFun_mul_rankGenFun`,
    `rankGenFun_mul_charGenFun`, `charGenFun_eq_invOfUnit_rankGenFun`,
    `charGenFun_eq_inv_rankGenFun`.
  - Equation (, ll. 107–109): `botStrictChainFinset`,
    `coeff_rankGenFun_sub_one_pow`.
  - Proof via Philip Hall's theorem (ll. 105–124): `charGenFun_mul_rankGenFun`.
  - Remark (, ll. 126–130):
    `trunc_charGenFun_mul_rankGenFun_eq_one`,
    `charGenFun_mul_rankGenFun_of_moebius_inversion`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PowerSeries

namespace Papers.arxiv_2202_12103

section StrictChainPower

/-- Strict chains of length `m` starting at `⊥` and ending at grade `i`, represented as maps
`p : Fin (m + 1) → P` with `p 0 = ⊥`, `StrictMono p`, and `grade ℕ (p (Fin.last m)) = i`. -/
noncomputable def botStrictChainFinset (P : Type*) [PartialOrder P] [OrderBot P]
    [GradeMinOrder ℕ P] [IsFiniteTypeGraded P] (m i : ℕ) :
    Finset (Fin (m + 1) → P) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (m + 1) ↦
      (Finset.Iic i).biUnion (rankLevelFinset P)).filter
    fun p ↦ p 0 = ⊥ ∧ StrictMono p ∧ grade ℕ (p (Fin.last m)) = i

variable {P : Type*} [PartialOrder P] [OrderBot P] [GradeMinOrder ℕ P] [IsFiniteTypeGraded P]

theorem botStrictChainFinset_def (m i : ℕ) :
    botStrictChainFinset P m i = by
      classical
      exact (Fintype.piFinset fun _ : Fin (m + 1) ↦
          (Finset.Iic i).biUnion (rankLevelFinset P)).filter
        fun p ↦ p 0 = ⊥ ∧ StrictMono p ∧ grade ℕ (p (Fin.last m)) = i :=
  rfl

@[simp, grind =]
theorem mem_botStrictChainFinset {m i : ℕ} {p : Fin (m + 1) → P} :
    p ∈ botStrictChainFinset P m i ↔
      p 0 = ⊥ ∧ StrictMono p ∧ grade ℕ (p (Fin.last m)) = i := by
  classical
  rw [botStrictChainFinset_def, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨_, h0, hmono, hlast⟩
    exact ⟨h0, hmono, hlast⟩
  · rintro ⟨h0, hmono, hlast⟩
    refine ⟨fun j ↦ mem_biUnion.mpr ⟨grade ℕ (p j), mem_Iic.mpr ?_, mem_rankLevelFinset.mpr rfl⟩,
      h0, hmono, hlast⟩
    rw [← hlast]
    exact grade_mono (hmono.monotone (Fin.le_last j))

private lemma botStrictChainFinset_zero_eq (i : ℕ) :
    botStrictChainFinset P 0 i =
      if i = 0 then {fun _ ↦ (⊥ : P)} else ∅ := by
  classical
  split_ifs with hi
  · subst hi
    ext p
    simp only [mem_botStrictChainFinset, Fin.last_zero, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, -, -⟩
      ext k
      have hk : k = 0 := Fin.ext (by omega)
      rw [hk, h0]
    · rintro rfl
      refine ⟨rfl, fun a b hab ↦ absurd (Fin.ext (by omega) : a = b) hab.ne, ?_⟩
      rw [grade_bot, Nat.bot_eq_zero]
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_botStrictChainFinset, Fin.last_zero] at hp
    have hbot := hp.1
    rw [hbot, grade_bot, Nat.bot_eq_zero] at hp
    exact hi hp.2.2.symm

@[simp]
theorem card_botStrictChainFinset_zero (i : ℕ) :
    (botStrictChainFinset P 0 i).card = if i = 0 then 1 else 0 := by
  rw [botStrictChainFinset_zero_eq]
  split_ifs <;> simp

/-- **Strict-chain power identity**: in a finite-type `ℕ`-graded upho partial order `P` with
minimum `⊥` and `GradeMinOrder`, the coefficient of `x^i` in `(F_P(x) - 1)^m` counts strict chains
`⊥ = p₀ < p₁ < ⋯ < p_m` ending at rank `i`. -/
theorem coeff_rankGenFun_sub_one_pow [IsUpho P] (R : Type*) [Ring R] (m i : ℕ) :
    PowerSeries.coeff i ((rankGenFun R P - 1) ^ m) =
      ((botStrictChainFinset P m i).card : R) := by
  classical
  induction m generalizing i with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, card_botStrictChainFinset_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    have hcoeff_sub : ∀ k : ℕ, PowerSeries.coeff k (rankGenFun R P - 1) =
        if k = 0 then 0 else ((rankLevelFinset P k).card : R) := by
      intro k
      rw [map_sub, coeff_rankGenFun, PowerSeries.coeff_one]
      cases k with
      | zero => simp
      | succ k => simp
    simp_rw [hcoeff_sub]
    have hnat :
        ∑ jk ∈ Finset.antidiagonal i,
            (botStrictChainFinset P m jk.1).card *
              (if jk.2 = 0 then 0 else (rankLevelFinset P jk.2).card) =
          (botStrictChainFinset P (m + 1) i).card := by
      calc
        ∑ jk ∈ Finset.antidiagonal i,
            (botStrictChainFinset P m jk.1).card *
              (if jk.2 = 0 then 0 else (rankLevelFinset P jk.2).card)
            = ∑ jk ∈ Finset.antidiagonal i,
                ∑ p ∈ botStrictChainFinset P m jk.1,
                  ((rankLevelFinset P (grade ℕ (p (Fin.last m)) + jk.2)).filter
                    fun q ↦ p (Fin.last m) < q).card := by
          refine Finset.sum_congr rfl fun jk _ ↦ ?_
          by_cases hjk2 : jk.2 = 0
          · simp only [hjk2, ↓reduceIte, mul_zero, add_zero]
            symm
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro q hq hlt
            rw [mem_rankLevelFinset] at hq
            have hgr : grade ℕ (p (Fin.last m)) < grade ℕ q := grade_strictMono hlt
            omega
          · simp only [hjk2, ↓reduceIte, ← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hfilter :
                (rankLevelFinset P (grade ℕ (p (Fin.last m)) + jk.2)).filter
                    (fun q ↦ p (Fin.last m) < q) =
                  (rankLevelFinset P (grade ℕ (p (Fin.last m)) + jk.2)).filter
                    (fun q ↦ p (Fin.last m) ≤ q) := by
              ext q
              simp only [Finset.mem_filter, mem_rankLevelFinset]
              refine ⟨fun ⟨hq, hlt⟩ ↦ ⟨hq, hlt.le⟩, fun ⟨hq, hle⟩ ↦ ⟨hq, lt_of_le_of_ne hle ?_⟩⟩
              rintro rfl
              omega
            rw [hfilter, IsUpho.card_filter_le_rankLevelFinset_eq]
        _ = (botStrictChainFinset P (m + 1) i).card := by
          have hfiber :
              (botStrictChainFinset P (m + 1) i).card =
                ∑ jk ∈ Finset.antidiagonal i,
                  ((botStrictChainFinset P (m + 1) i).filter
                    fun p ↦ grade ℕ (p (Fin.last m).castSucc) = jk.1 ∧ jk.2 = i - jk.1).card := by
            have hdisj :
                Set.PairwiseDisjoint (Finset.antidiagonal i : Set (ℕ × ℕ))
                  (fun jk ↦ (botStrictChainFinset P (m + 1) i).filter
                    fun p ↦ grade ℕ (p (Fin.last m).castSucc) = jk.1 ∧ jk.2 = i - jk.1) := by
              intro jk₁ _ jk₂ _ hne
              refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
              rw [Finset.mem_filter] at hp₁ hp₂
              have h1 : jk₁.1 = jk₂.1 := hp₁.2.1.symm.trans hp₂.2.1
              exact Prod.ext h1 (hp₁.2.2.trans (by rw [h1]; exact hp₂.2.2.symm))
            rw [← Finset.card_biUnion hdisj]
            congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter]
            constructor
            · intro hp
              have hlast := (mem_botStrictChainFinset.mp hp).2.2
              have hmono := (mem_botStrictChainFinset.mp hp).2.1
              have hle : grade ℕ (p (Fin.last m).castSucc) ≤ i := by
                rw [← hlast]
                exact grade_mono (hmono.monotone (Fin.castSucc_lt_last _).le)
              refine ⟨(grade ℕ (p (Fin.last m).castSucc),
                i - grade ℕ (p (Fin.last m).castSucc)),
                Nat.add_sub_of_le hle, hp, rfl, rfl⟩
            · rintro ⟨_, _, hp, -, -⟩
              exact hp
          rw [hfiber]
          refine Finset.sum_congr rfl fun jk hjk ↦ ?_
          rw [Finset.mem_antidiagonal] at hjk
          rw [← Finset.card_sigma]
          symm
          refine Finset.card_bij'
            (fun p _ ↦ (⟨Fin.init p, p (Fin.last (m + 1))⟩ : Σ _ : (Fin (m + 1) → P), P))
            (fun (pq : Σ _ : (Fin (m + 1) → P), P) _ ↦
              (Fin.snoc (α := fun _ ↦ P) pq.1 pq.2 : Fin (m + 2) → P)) ?_ ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter, mem_botStrictChainFinset] at hp
            rcases hp with ⟨⟨hp0, hpmono, hplast⟩, hgrad, _⟩
            rw [Finset.mem_sigma, mem_botStrictChainFinset, Finset.mem_filter,
              mem_rankLevelFinset]
            refine ⟨⟨?_, ?_, hgrad⟩, ?_, ?_⟩
            · change p (0 : Fin (m + 1)).castSucc = ⊥
              exact hp0
            · intro a b hab
              exact hpmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
            · change grade ℕ (p (Fin.last (m + 1))) =
                  grade ℕ (p (Fin.last m).castSucc) + jk.2
              rw [hplast, hgrad, hjk]
            · exact hpmono (Fin.castSucc_lt_last (Fin.last m))
          · rintro ⟨p, q⟩ hpq
            rw [Finset.mem_sigma, mem_botStrictChainFinset, Finset.mem_filter,
              mem_rankLevelFinset] at hpq
            rcases hpq with ⟨⟨hp0, hpmono, hplast⟩, hqgr, hpq_lt⟩
            dsimp only at hp0 hpmono hplast hqgr hpq_lt
            rw [Finset.mem_filter, mem_botStrictChainFinset]
            refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
            · change Fin.snoc (α := fun _ ↦ P) p q 0 = ⊥
              rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
                Fin.snoc_castSucc, hp0]
            · intro a b hab
              refine Fin.lastCases ?_ (fun b' ↦ ?_) b hab
              · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun a' _ ↦ ?_) a
                have hle : p a' ≤ p (Fin.last m) := hpmono.monotone (Fin.le_last a')
                simpa [Fin.snoc_castSucc, Fin.snoc_last] using hle.trans_lt hpq_lt
              · refine Fin.lastCases (fun h ↦ absurd (h.trans (Fin.castSucc_lt_last b'))
                    (lt_irrefl _)) (fun a' h ↦ ?_) a
                simpa [Fin.snoc_castSucc] using hpmono (Fin.castSucc_lt_castSucc_iff.mp h)
            · change grade ℕ (Fin.snoc (α := fun _ ↦ P) p q (Fin.last (m + 1))) = i
              rw [Fin.snoc_last, hqgr, hplast, hjk]
            · change grade ℕ (Fin.snoc (α := fun _ ↦ P) p q (Fin.last m).castSucc) = jk.1
              rw [Fin.snoc_castSucc, hplast]
            · omega
          · intro p _
            exact Fin.snoc_init_self p
          · rintro ⟨p, q⟩ _
            ext <;> simp [Fin.init_snoc, Fin.snoc_last]
    have hcast := congrArg (Nat.cast (R := R)) hnat
    push_cast at hcast
    exact hcast

end StrictChainPower

section MainTheorem

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
  [GradeMinOrder ℕ P] [IsFiniteTypeGraded P]

private lemma strictChains_bot_card_eq [DecidableEq P] [DecidableLT P] (m : ℕ) (q : P) :
    (IncidenceAlgebra.strictChains (⊥ : P) q m).card =
      ∑ i ∈ Finset.Iic (grade ℕ q),
        ((botStrictChainFinset P (m + 1) i).filter fun p ↦ p (Fin.last (m + 1)) = q).card := by
  classical
  by_cases hbotq : (⊥ : P) < q
  · have hsingle :
        Finset.Iic (grade ℕ q) =
          insert (grade ℕ q) ((Finset.Iic (grade ℕ q)).erase (grade ℕ q)) :=
      (Finset.insert_erase (mem_Iic.mpr le_rfl)).symm
    have hzero :
        ∀ i ∈ (Finset.Iic (grade ℕ q)).erase (grade ℕ q),
          ((botStrictChainFinset P (m + 1) i).filter fun p ↦ p (Fin.last (m + 1)) = q).card =
            0 := by
      intro i hi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      rw [mem_botStrictChainFinset] at hp
      intro hlast
      rw [hlast] at hp
      exact (Finset.ne_of_mem_erase hi) hp.2.2.symm
    rw [hsingle, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_eq_zero hzero, add_zero]
    refine Finset.card_bij
      (fun f _ ↦ (Fin.cons (α := fun _ ↦ P) (⊥ : P)
        (Fin.snoc (α := fun _ ↦ P) f q) : Fin (m + 2) → P)) ?_ ?_ ?_
    · intro f hf
      rw [IncidenceAlgebra.mem_strictChains] at hf
      rcases hf with ⟨-, hfmem, hfmono⟩
      rw [Finset.mem_filter, mem_botStrictChainFinset]
      refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
      · intro a b hab
        refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j _ ↦ ?_) b)
          (fun i ↦ Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) (fun j hij ↦ ?_) b) a hab
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simpa [Fin.cons_succ, Fin.snoc_last] using hbotq
          · simpa [Fin.cons_succ, Fin.snoc_castSucc] using (mem_Ioo.mp (hfmem j')).1
        · have hij' : i < j := Fin.succ_lt_succ_iff.mp hij
          change Fin.snoc (α := fun _ ↦ P) f q i < Fin.snoc (α := fun _ ↦ P) f q j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij'
          · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using (mem_Ioo.mp (hfmem i')).2
          · refine Fin.lastCases (fun h ↦ absurd (h.trans (Fin.castSucc_lt_last j')) (lt_irrefl _))
              (fun i' h ↦ ?_) i
            simpa [Fin.snoc_castSucc] using hfmono (Fin.castSucc_lt_castSucc_iff.mp h)
      · change grade ℕ (Fin.cons (α := fun _ ↦ P) (⊥ : P)
          (Fin.snoc (α := fun _ ↦ P) f q) (Fin.succ (Fin.last m))) = grade ℕ q
        simp [Fin.snoc_last]
      · change Fin.cons (α := fun _ ↦ P) (⊥ : P)
          (Fin.snoc (α := fun _ ↦ P) f q) (Fin.succ (Fin.last m)) = q
        simp [Fin.snoc_last]
    · intro f₁ _ f₂ _ hEq
      ext i
      have hi := congrFun hEq i.castSucc.succ
      simpa [Fin.cons_succ, Fin.snoc_castSucc] using hi
    · intro p hp
      rw [Finset.mem_filter, mem_botStrictChainFinset] at hp
      rcases hp with ⟨⟨hp0, hpmono, -⟩, hplast⟩
      let f : Fin m → P := fun i ↦ p i.castSucc.succ
      refine ⟨f,
        IncidenceAlgebra.mem_strictChains.mpr ⟨hbotq, fun i ↦ mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change (⊥ : P) < p i.castSucc.succ
        rw [← hp0]
        exact hpmono (Fin.succ_pos _)
      · change p i.castSucc.succ < q
        rw [← hplast]
        exact hpmono (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i))
      · intro i j hij
        exact hpmono (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
      · ext k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simpa using hp0.symm
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simpa [Fin.cons_succ, Fin.snoc_last] using hplast.symm
          · simp [f, Fin.cons_succ, Fin.snoc_castSucc]
  · rw [IncidenceAlgebra.strictChains_eq_empty_of_not_lt hbotq, Finset.card_empty]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    rw [mem_botStrictChainFinset] at hp
    intro hplast
    apply hbotq
    rw [← hp.1, ← hplast]
    exact hp.2.1 (Fin.succ_pos (Fin.last m))

omit [LocallyFiniteOrder P] in
private lemma botStrictChainFinset_eq_empty_of_lt (m i : ℕ) (hi : i < m) :
    botStrictChainFinset P m i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_botStrictChainFinset] at hp
  have hmono_grade : StrictMono (fun k : Fin (m + 1) ↦ grade ℕ (p k)) :=
    grade_strictMono.comp hp.2.1
  have hle : ∀ k : Fin (m + 1), k.1 ≤ grade ℕ (p k) := by
    intro k
    induction k using Fin.induction with
    | zero => simp [hp.1]
    | succ k ih =>
      have hlt : grade ℕ (p k.castSucc) < grade ℕ (p k.succ) :=
        hmono_grade Fin.castSucc_lt_succ
      have hval : k.succ.1 = k.castSucc.1 + 1 := rfl
      omega
  have hlast := hle (Fin.last m)
  rw [Fin.val_last, hp.2.2] at hlast
  omega

omit [LocallyFiniteOrder P] in
private lemma coeff_rankGenFun_sub_one_pow_eq_zero_of_lt [IsUpho P] (R : Type*) [Ring R]
    {m i : ℕ} (hi : i < m) :
    PowerSeries.coeff i ((rankGenFun R P - 1) ^ m) = 0 := by
  rw [coeff_rankGenFun_sub_one_pow, botStrictChainFinset_eq_empty_of_lt m i hi,
    Finset.card_empty, Nat.cast_zero]

private lemma coeff_charGenFun_eq_alternating_sum_strictChains (R : Type*) [Ring R] (i : ℕ) :
    PowerSeries.coeff i (charGenFun R P) =
      ∑ m ∈ Finset.range (i + 1), (-1 : R) ^ m *
        ((botStrictChainFinset P m i).card : R) := by
  classical
  rw [coeff_charGenFun]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [rankLevelFinset_zero_eq_singleton_bot, Finset.sum_singleton, IncidenceAlgebra.mu_self,
      Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, card_botStrictChainFinset_zero]
    simp
  · have hmu :
        ∀ q ∈ rankLevelFinset P i,
          IncidenceAlgebra.mu R (⊥ : P) q =
            ∑ m ∈ Finset.Ico 1 (i + 1), (-1 : R) ^ m *
              ∑ j ∈ Finset.Iic (grade ℕ q),
                ((botStrictChainFinset P m j).filter
                  fun p ↦ p (Fin.last m) = q).card := by
      intro q hq
      have hq_gr : grade ℕ q = i := mem_rankLevelFinset.mp hq
      have hq_ne : (⊥ : P) ≠ q := by
        rintro rfl
        rw [grade_bot, Nat.bot_eq_zero] at hq_gr
        omega
      have hhall := IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains (𝕜 := R)
        (a := (⊥ : P)) (b := q) (Nat.lt_succ_self _)
      rw [hhall, ite_eq_right hq_ne, zero_add]
      have hvanish :
          ∀ m : ℕ, i < m →
            ((IncidenceAlgebra.strictChains (⊥ : P) q (m - 1)).card : R) = 0 := by
        intro m hm
        suffices IncidenceAlgebra.strictChains (⊥ : P) q (m - 1) = ∅ by
          rw [this, Finset.card_empty, Nat.cast_zero]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        rw [IncidenceAlgebra.mem_strictChains] at hf
        rcases hf with ⟨-, hfmem, hfmono⟩
        have hm1 : 1 ≤ m := by omega
        have hlt_gr : ∀ k : ℕ, (hk : k < m - 1) → k + 1 ≤ grade ℕ (f ⟨k, hk⟩) := by
          intro k
          induction k with
          | zero =>
            intro hk
            have h0 : (⊥ : P) < f ⟨0, hk⟩ := (Finset.mem_Ioo.mp (hfmem ⟨0, hk⟩)).1
            have hgr := grade_strictMono (𝕆 := ℕ) h0
            rw [grade_bot, Nat.bot_eq_zero] at hgr
            exact hgr
          | succ k ih =>
            intro hk
            have hk' : k < m - 1 := Nat.lt_of_succ_lt hk
            have hlt : grade ℕ (f ⟨k, hk'⟩) < grade ℕ (f ⟨k + 1, hk⟩) :=
              grade_strictMono (𝕆 := ℕ) (hfmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
            have := ih hk'
            omega
        have hlt_q : m - 1 + 1 ≤ grade ℕ q := by
          cases hm_eq : m - 1 with
          | zero => omega
          | succ r =>
            have hlast := hlt_gr r (by omega)
            have hfq : f ⟨r, by omega⟩ < q := (Finset.mem_Ioo.mp (hfmem ⟨r, by omega⟩)).2
            have hgr := grade_strictMono (𝕆 := ℕ) hfq
            omega
        omega
      let N := max (i + 1) (#(Finset.Ioc (⊥ : P) q) + 1)
      have htrunc :
          ∑ k ∈ Finset.Ico 1 (#(Finset.Ioc (⊥ : P) q) + 1),
            (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) =
          ∑ k ∈ Finset.Ico 1 (i + 1),
            (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) := by
        have hsub1 : Finset.Ico 1 (#(Finset.Ioc (⊥ : P) q) + 1) ⊆ Finset.Ico 1 N :=
          Finset.Ico_subset_Ico_right (le_max_right _ _)
        have hsub2 : Finset.Ico 1 (i + 1) ⊆ Finset.Ico 1 N :=
          Finset.Ico_subset_Ico_right (le_max_left _ _)
        have h1 :
            ∑ k ∈ Finset.Ico 1 (#(Finset.Ioc (⊥ : P) q) + 1),
              (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) =
            ∑ k ∈ Finset.Ico 1 N,
              (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) := by
          refine Finset.sum_subset hsub1 fun k hk hnot ↦ ?_
          rw [Finset.mem_Ico] at hk hnot
          have hcard : #(Finset.Ioc (⊥ : P) q) ≤ k - 1 := by omega
          rw [IncidenceAlgebra.strictChains_eq_empty_of_card_Ioc_le hcard, Finset.card_empty,
            Nat.cast_zero, smul_zero]
        have h2 :
            ∑ k ∈ Finset.Ico 1 (i + 1),
              (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) =
            ∑ k ∈ Finset.Ico 1 N,
              (-1 : ℤ) ^ k • ((IncidenceAlgebra.strictChains (⊥ : P) q (k - 1)).card : R) := by
          refine Finset.sum_subset hsub2 fun k hk hnot ↦ ?_
          rw [Finset.mem_Ico] at hk hnot
          have hki : i < k := by omega
          rw [hvanish k hki, smul_zero]
        exact h1.trans h2.symm
      rw [htrunc]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, ← Int.cast_smul_eq_zsmul R, smul_eq_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      congr 1
      have hstrict :
          (IncidenceAlgebra.strictChains (⊥ : P) q k).card =
            ∑ i ∈ Finset.Iic (grade ℕ q),
              ((botStrictChainFinset P (k + 1) i).filter fun p ↦ p (Fin.last (k + 1)) = q).card :=
        strictChains_bot_card_eq (P := P) k q
      rw [hstrict, Nat.cast_sum]
    rw [Finset.sum_congr rfl hmu]
    have hsplit : Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1)) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), card_botStrictChainFinset_zero,
      ite_eq_right hi_pos.ne', Nat.cast_zero, mul_zero, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsum_nat :
        ∑ q ∈ rankLevelFinset P i, ∑ j ∈ Finset.Iic (grade ℕ q),
          ((botStrictChainFinset P m j).filter fun p ↦ p (Fin.last m) = q).card =
          (botStrictChainFinset P m i).card := by
      have hinner : ∀ q ∈ rankLevelFinset P i,
          ∑ j ∈ Finset.Iic (grade ℕ q),
            ((botStrictChainFinset P m j).filter fun p ↦ p (Fin.last m) = q).card =
            ((botStrictChainFinset P m i).filter fun p ↦ p (Fin.last m) = q).card := by
        intro q hq
        have hq_gr : grade ℕ q = i := mem_rankLevelFinset.mp hq
        rw [hq_gr]
        refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h (mem_Iic.mpr le_rfl)).elim)
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hlast
        rw [mem_botStrictChainFinset] at hp
        rw [hlast, hq_gr] at hp
        exact hj hp.2.2.symm
      rw [Finset.sum_congr rfl hinner]
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := botStrictChainFinset P m i) (t := rankLevelFinset P i)
        (f := fun p ↦ p (Fin.last m)) fun p hp ↦ by
          simp only [Finset.mem_coe, mem_rankLevelFinset]
          exact (mem_botStrictChainFinset.mp hp).2.2
      exact hpart.symm
    rw [← Nat.cast_sum, hsum_nat]

private lemma neg_pow_eq_zsmul_pow {A : Type*} [Ring A] (f : A) (m : ℕ) :
    (-f) ^ m = (-1 : ℤ) ^ m • f ^ m := by
  rw [neg_eq_neg_one_mul, (Commute.neg_one_left f).mul_pow, ← Int.cast_one, ← Int.cast_neg,
    ← Int.cast_pow, ← zsmul_eq_mul]

/-- **Multiplicative inverse theorem (product form)**: in a locally finite, finite-type
`ℕ`-graded upho partial order `P` with `OrderBot` and `GradeMinOrder`,
$\chi_P(x) \cdot F_P(x) = 1$ in $R\llbracket X \rrbracket$ over any ring `R`. -/
theorem charGenFun_mul_rankGenFun [IsUpho P] (R : Type*) [Ring R] :
    charGenFun R P * rankGenFun R P = 1 := by
  classical
  have hchar : ∀ i : ℕ, PowerSeries.coeff i (charGenFun R P) =
      PowerSeries.coeff i (∑ m ∈ Finset.range (i + 1), (-(rankGenFun R P - 1)) ^ m) := by
    intro i
    rw [coeff_charGenFun_eq_alternating_sum_strictChains, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [neg_pow_eq_zsmul_pow (rankGenFun R P - 1) m, map_zsmul, coeff_rankGenFun_sub_one_pow,
      ← Int.cast_smul_eq_zsmul R, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  let S : R⟦X⟧ := -(rankGenFun R P - 1)
  have hid : rankGenFun R P = 1 - S := by
    dsimp [S]
    abel
  ext i
  rw [PowerSeries.coeff_mul]
  have hsum :
      ∑ jk ∈ Finset.antidiagonal i,
          PowerSeries.coeff jk.1 (charGenFun R P) * PowerSeries.coeff jk.2 (rankGenFun R P) =
        ∑ jk ∈ Finset.antidiagonal i,
          PowerSeries.coeff jk.1 (∑ m ∈ Finset.range (i + 1), S ^ m) *
            PowerSeries.coeff jk.2 (rankGenFun R P) := by
    refine Finset.sum_congr rfl fun jk hjk ↦ ?_
    have hjk1 : jk.1 ≤ i := (Finset.mem_antidiagonal.mp hjk) ▸ Nat.le_add_right jk.1 jk.2
    rw [hchar jk.1]
    congr 1
    rw [map_sum, map_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjk1)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm hnot
    have hlt : jk.1 < m := by omega
    change PowerSeries.coeff jk.1 ((-(rankGenFun R P - 1)) ^ m) = 0
    rw [neg_pow_eq_zsmul_pow, map_zsmul, coeff_rankGenFun_sub_one_pow_eq_zero_of_lt R hlt,
      smul_zero]
  rw [hsum, ← PowerSeries.coeff_mul, hid, geom_sum_mul_neg]
  have hzero : PowerSeries.coeff i (S ^ (i + 1)) = 0 := by
    change PowerSeries.coeff i ((-(rankGenFun R P - 1)) ^ (i + 1)) = 0
    rw [neg_pow_eq_zsmul_pow, map_zsmul,
      coeff_rankGenFun_sub_one_pow_eq_zero_of_lt R (Nat.lt_succ_self i), smul_zero]
  rw [map_sub, hzero, sub_zero]

/-- **Multiplicative inverse theorem (reversed product form)**:
$F_P(x) \cdot \chi_P(x) = 1$ in $R\llbracket X \rrbracket$ over any ring `R`. -/
theorem rankGenFun_mul_charGenFun [IsUpho P] (R : Type*) [Ring R] :
    rankGenFun R P * charGenFun R P = 1 := by
  have h1 := charGenFun_mul_rankGenFun (P := P) R
  have hcomm : Commute (rankGenFun R P) (charGenFun R P) := by
    let u : (R⟦X⟧)ˣ :=
      ⟨rankGenFun R P,
       PowerSeries.invOfUnit (rankGenFun R P) 1,
       PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P)),
       PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P))⟩
    have hinv : charGenFun R P = PowerSeries.invOfUnit (rankGenFun R P) 1 := by
      have h := Units.inv_eq_of_mul_eq_one_left (u := u) (a := charGenFun R P) h1
      exact h.symm
    rw [hinv]
    exact PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P)) |>.trans
      (PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P))).symm
  rw [← hcomm] at h1
  exact h1

/-- **Multiplicative inverse theorem (`invOfUnit` form over any ring `R`)**:
$\chi_P(x) = F_P(x)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem charGenFun_eq_invOfUnit_rankGenFun [IsUpho P] (R : Type*) [Ring R] :
    charGenFun R P = PowerSeries.invOfUnit (rankGenFun R P) 1 := by
  let u : (R⟦X⟧)ˣ :=
    ⟨rankGenFun R P,
     PowerSeries.invOfUnit (rankGenFun R P) 1,
     PowerSeries.mul_invOfUnit _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P)),
     PowerSeries.invOfUnit_mul _ 1 (constantCoeff_rankGenFun_eq_one (R := R) (P := P))⟩
  exact (Units.inv_eq_of_mul_eq_one_left (u := u) (charGenFun_mul_rankGenFun R)).symm

/-- **Multiplicative inverse theorem (field inverse form)**: over any field `K`,
$\chi_P(x) = F_P(x)^{-1}$ in $K\llbracket X \rrbracket$. -/
theorem charGenFun_eq_inv_rankGenFun [IsUpho P] (K : Type*) [Field K] :
    charGenFun K P = (rankGenFun K P)⁻¹ := by
  rw [charGenFun_eq_invOfUnit_rankGenFun, PowerSeries.invOfUnit_eq' (rankGenFun K P) 1]
  simp [constantCoeff_rankGenFun_eq_one (R := K) (P := P)]

end MainTheorem

section MoebiusInversionProof

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
  [GradeMinOrder ℕ P] [IsFiniteTypeGraded P]

/-- Truncation form of the Möbius-inversion proof: for any degree cutoff `n : ℕ`, the polynomial
truncation of `charGenFun R P * rankGenFun R P` agrees with `1` up to degree `< n`. -/
theorem trunc_charGenFun_mul_rankGenFun_eq_one [IsUpho P] (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.trunc n (charGenFun R P * rankGenFun R P) = PowerSeries.trunc n 1 := by
  classical
  ext k
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    let f : P → R⟦X⟧ := fun p ↦ PowerSeries.monomial (grade ℕ p) (1 : R)
    have hcoeff_prod :
        ∑ jk ∈ Finset.antidiagonal k,
            PowerSeries.coeff jk.1 (charGenFun R P) * PowerSeries.coeff jk.2 (rankGenFun R P) =
          ∑ q ∈ (Finset.range (k + 1)).biUnion (rankLevelFinset P),
            IncidenceAlgebra.mu R (⊥ : P) q *
              PowerSeries.coeff k (PowerSeries.monomial (grade ℕ q) (1 : R) * rankGenFun R P) := by
      have hleft :
          ∑ jk ∈ Finset.antidiagonal k,
              PowerSeries.coeff jk.1 (charGenFun R P) * PowerSeries.coeff jk.2 (rankGenFun R P) =
            ∑ jk ∈ Finset.antidiagonal k,
              ∑ q ∈ rankLevelFinset P jk.1,
                IncidenceAlgebra.mu R (⊥ : P) q * ((rankLevelFinset P jk.2).card : R) := by
        refine Finset.sum_congr rfl fun jk _ ↦ ?_
        rw [coeff_charGenFun, coeff_rankGenFun, Finset.sum_mul]
      rw [hleft]
      have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) (rankLevelFinset P) := by
        intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun p h1 h2 ↦ hij ?_
        exact (mem_rankLevelFinset.mp h1).symm.trans (mem_rankLevelFinset.mp h2)
      rw [Finset.sum_biUnion hdisj]
      have hreindex :
          ∑ x ∈ Finset.range (k + 1),
              ∑ q ∈ rankLevelFinset P x,
                IncidenceAlgebra.mu R (⊥ : P) q *
                  PowerSeries.coeff k (PowerSeries.monomial (grade ℕ q) (1 : R) *
                    rankGenFun R P) =
            ∑ jk ∈ Finset.antidiagonal k,
              ∑ q ∈ rankLevelFinset P jk.1,
                IncidenceAlgebra.mu R (⊥ : P) q * ((rankLevelFinset P jk.2).card : R) := by
        calc
          ∑ x ∈ Finset.range (k + 1),
              ∑ q ∈ rankLevelFinset P x,
                IncidenceAlgebra.mu R (⊥ : P) q *
                  PowerSeries.coeff k (PowerSeries.monomial (grade ℕ q) (1 : R) *
                    rankGenFun R P)
              = ∑ x ∈ Finset.range (k + 1),
                  ∑ q ∈ rankLevelFinset P x,
                    IncidenceAlgebra.mu R (⊥ : P) q * ((rankLevelFinset P (k - x)).card : R) := by
            refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun q hq ↦ ?_
            have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
            have hqgr : grade ℕ q = x := mem_rankLevelFinset.mp hq
            rw [hqgr, PowerSeries.monomial_eq_C_mul_X_pow (r := (1 : R)) (n := x),
              map_one, one_mul, mul_comm (X ^ x), PowerSeries.coeff_mul_X_pow',
              ite_eq_left hxk, coeff_rankGenFun]
          _ = ∑ jk ∈ Finset.antidiagonal k,
                ∑ q ∈ rankLevelFinset P jk.1,
                  IncidenceAlgebra.mu R (⊥ : P) q * ((rankLevelFinset P jk.2).card : R) := by
            symm
            refine Finset.sum_bij (fun jk _ ↦ jk.1) ?_ ?_ ?_ ?_
            · intro jk hjk
              rw [Finset.mem_antidiagonal] at hjk
              rw [Finset.mem_range]
              omega
            · intro jk₁ hjk₁ jk₂ hjk₂ hEq
              rw [Finset.mem_antidiagonal] at hjk₁ hjk₂
              exact Prod.ext hEq (by omega)
            · intro x hx
              rw [Finset.mem_range] at hx
              exact ⟨(x, k - x),
                Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hx)), rfl⟩
            · intro jk hjk
              rw [Finset.mem_antidiagonal] at hjk
              rw [show k - jk.1 = jk.2 by omega]
      exact hreindex.symm
    rw [hcoeff_prod]
    let B : Finset P := (Finset.range (k + 1)).biUnion (rankLevelFinset P)
    have hcoeff_expand :
        ∀ q ∈ B,
          PowerSeries.coeff k (PowerSeries.monomial (grade ℕ q) (1 : R) * rankGenFun R P) =
            ∑ p ∈ B.filter (q ≤ ·), PowerSeries.coeff k (f p) := by
      intro q hq
      have hq_le : grade ℕ q ≤ k := by
        obtain ⟨x, hx, hqx⟩ := Finset.mem_biUnion.mp hq
        rw [mem_rankLevelFinset] at hqx
        rw [hqx]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [PowerSeries.monomial_eq_C_mul_X_pow, map_one, one_mul, mul_comm (X ^ grade ℕ q),
        PowerSeries.coeff_mul_X_pow', ite_eq_left hq_le, coeff_rankGenFun,
        ← IsUpho.card_filter_le_rankLevelFinset_eq (P := P) q (k - grade ℕ q),
        Nat.add_sub_of_le hq_le]
      have hfilter_eq :
          B.filter (fun p ↦ q ≤ p ∧ grade ℕ p = k) =
            (rankLevelFinset P k).filter (q ≤ ·) := by
        ext p
        simp only [B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
          mem_rankLevelFinset]
        exact ⟨fun ⟨_, hqp, hpk⟩ ↦ ⟨hpk, hqp⟩,
          fun ⟨hpk, hqp⟩ ↦ ⟨⟨k, Nat.lt_succ_self k, hpk⟩, hqp, hpk⟩⟩
      calc
        (((rankLevelFinset P k).filter (q ≤ ·)).card : R)
            = ((B.filter (fun p ↦ q ≤ p ∧ grade ℕ p = k)).card : R) := by
          rw [hfilter_eq]
        _ = ∑ p ∈ B.filter (q ≤ ·), PowerSeries.coeff k (f p) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hqp : q ≤ p
          · by_cases hpgr : grade ℕ p = k
            · simp [f, hqp, hpgr]
            · simp [f, hqp, hpgr, PowerSeries.coeff_monomial, Ne.symm hpgr]
          · simp [hqp]
    calc
      ∑ q ∈ B, IncidenceAlgebra.mu R (⊥ : P) q *
          PowerSeries.coeff k (PowerSeries.monomial (grade ℕ q) (1 : R) * rankGenFun R P)
          = ∑ q ∈ B, IncidenceAlgebra.mu R (⊥ : P) q *
              ∑ p ∈ B.filter (q ≤ ·), PowerSeries.coeff k (f p) :=
        Finset.sum_congr rfl fun q hq ↦ by rw [hcoeff_expand q hq]
      _ = ∑ p ∈ B, (∑ q ∈ Finset.Icc (⊥ : P) p, IncidenceAlgebra.mu R (⊥ : P) q) *
            PowerSeries.coeff k (f p) := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hIcc_eq : Finset.Icc (⊥ : P) p = B.filter (· ≤ p) := by
          ext q
          simp only [B, Finset.mem_Icc, bot_le, true_and, Finset.mem_filter,
            Finset.mem_biUnion, Finset.mem_range, mem_rankLevelFinset]
          refine ⟨fun hqp ↦ ⟨⟨grade ℕ q, ?_, rfl⟩, hqp⟩, fun ⟨_, hqp⟩ ↦ hqp⟩
          obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
          rw [mem_rankLevelFinset] at hpj
          rw [Finset.mem_range] at hj
          have hgr := grade_mono (𝕆 := ℕ) hqp
          omega
        rw [hIcc_eq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp
      _ = ∑ p ∈ B, (if (⊥ : P) = p then (1 : R) else 0) * PowerSeries.coeff k (f p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [IncidenceAlgebra.sum_Icc_mu_right]
      _ = PowerSeries.coeff k (f (⊥ : P)) := by
        have hbotB : (⊥ : P) ∈ B := Finset.mem_biUnion.mpr
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), by simp⟩
        rw [Finset.sum_eq_single (⊥ : P) (fun p _ hpne ↦ by simp [hpne.symm])
          (fun h ↦ (h hbotB).elim)]
        simp
      _ = if k = 0 then 1 else 0 := by
        simp [f]
  · simp

/-- Alternative proof of `charGenFun R P * rankGenFun R P = 1` via truncated Möbius inversion:
taking the limit of `trunc_charGenFun_mul_rankGenFun_eq_one` in the product topology on formal
power series yields `charGenFun R P * rankGenFun R P = 1`. -/
theorem charGenFun_mul_rankGenFun_of_moebius_inversion [IsUpho P] (R : Type*) [CommRing R] :
    charGenFun R P * rankGenFun R P = 1 := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have : T2Space R := inferInstance
  open scoped PowerSeries.WithPiTopology in
  have h1 : Filter.Tendsto
      (fun n ↦ (PowerSeries.trunc n (charGenFun R P * rankGenFun R P) : R⟦X⟧))
      Filter.atTop (nhds (charGenFun R P * rankGenFun R P)) :=
    PowerSeries.WithPiTopology.tendsto_trunc_atTop R _
  open scoped PowerSeries.WithPiTopology in
  have h2 : Filter.Tendsto
      (fun n ↦ (PowerSeries.trunc n (1 : R⟦X⟧) : R⟦X⟧))
      Filter.atTop (nhds (1 : R⟦X⟧)) :=
    PowerSeries.WithPiTopology.tendsto_trunc_atTop R _
  have heq : (fun n ↦ (PowerSeries.trunc n (charGenFun R P * rankGenFun R P) : R⟦X⟧)) =
      (fun n ↦ (PowerSeries.trunc n (1 : R⟦X⟧) : R⟦X⟧)) := by
    funext n
    exact congrArg Polynomial.toPowerSeries (trunc_charGenFun_mul_rankGenFun_eq_one (P := P) R n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end MoebiusInversionProof

end Papers.arxiv_2202_12103
