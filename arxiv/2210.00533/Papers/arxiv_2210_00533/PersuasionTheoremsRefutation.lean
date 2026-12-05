module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rony Bou Rouphael, Maël Le Treust,
   "Strategic Communication via Cascade Multiple-Description Network", arXiv:2210.00533 (v1),
   https://arxiv.org/abs/2210.00533. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00533.Defs
public import Papers.arxiv_2210_00533.PersuasionSingleLetterBound
public import Papers.arxiv_2210_00533.PersuasionBlockUpperBound

/-!
# Public Refutations of Theorems 2, 3, and 4 (`arXiv:2210.00533v1`)

Combining the single-letter lower bound `≥ 1 / 3` (`one_third_le_unconstrainedSingleLetterCost` and
`one_third_le_unconstrainedSingleLetterCostOn`) with the blocklength upper bound `≤ 1 / 4` at
`n = 2` and `≤ 1 / 4 + (n % 2) / (4 * n)` for all `n ≥ 1` (`encoderBlockCost_persuasion_le` and
`encoderBlockCost_persuasion_two_le`), this module establishes `sorry`-free standard-Lean-axiom
disproofs of Theorems 2, 3 (both literal and repaired), and 4 of Bou Rouphael and Le Treust
(`arXiv:2210.00533v1`).
-/

public section

namespace Papers.arxiv_2210_00533

open scoped BigOperators ENNReal
open InformationTheory

private lemma persuasionC1_apply (u v : Fin 2) :
    persuasionC1 u v = if u = v then 0 else 1 := rfl

private lemma relayRestrictedSingleLetterCostLiteral_eq {U V : Type*}
    [Fintype U] [Fintype V] (P_U : PMF U) (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ) :
    relayRestrictedSingleLetterCostLiteral P_U c₁ c₂ c₃ R₂ =
      unconstrainedSingleLetterCost P_U c₁ c₂ c₃ := rfl

private lemma persuasion_logb_card : Real.logb 2 (Fintype.card (Fin 2)) = 1 := by
  rw [Fintype.card_fin]
  norm_num

private lemma relayRestrictedSingleLetterCost_persuasion_eq :
    relayRestrictedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3 1 =
      unconstrainedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3 := by
  rw [relayRestrictedSingleLetterCost_def, unconstrainedSingleLetterCost_def]
  have hset : ∀ Q_W1 : DiscreteChannel (Fin 2) (Fin 2),
      relayRestrictedBR (W₁ := Fin 2) (W₂ := Fin 2) persuasionPU persuasionC2 persuasionC3 1 Q_W1 =
        unconstrainedRelayBR (W₁ := Fin 2) (W₂ := Fin 2) persuasionPU persuasionC2 persuasionC3
          Q_W1 := by
    intro Q_W1
    ext p
    simp only [mem_relayRestrictedBR_iff, mem_unconstrainedRelayBR_iff]
    have hmi : ∀ Q_W2 : DiscreteChannel (Fin 2) (Fin 2),
        channelMutualInfo (channelOutputPMF persuasionPU Q_W1) Q_W2 ≤ 1 := fun Q_W2 ↦ by
      calc
        channelMutualInfo (channelOutputPMF persuasionPU Q_W1) Q_W2
          ≤ Real.logb 2 (Fintype.card (Fin 2)) := channelMutualInfo_le_logb_card_right _ Q_W2
        _ = 1 := persuasion_logb_card
    constructor
    · rintro ⟨_, hp2, hmin⟩
      exact ⟨hp2, fun q hq2 ↦ hmin q (hmi q.1) hq2⟩
    · rintro ⟨hp2, hmin⟩
      exact ⟨hmi p.1, hp2, fun q _ hq2 ↦ hmin q hq2⟩
  simp_rw [hset]

private lemma encoderRestrictedSingleLetterCost_persuasion_eq :
    encoderRestrictedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3 1 =
      unconstrainedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3 := by
  rw [encoderRestrictedSingleLetterCost_def, unconstrainedSingleLetterCost_def]
  have huniv : encoderRestrictedTargetSet (W₁ := Fin 2) persuasionPU 1 = Set.univ := by
    ext Q_W1
    simp only [mem_encoderRestrictedTargetSet_iff, Set.mem_univ, iff_true]
    calc
      channelMutualInfo persuasionPU Q_W1
        ≤ Real.logb 2 (Fintype.card (Fin 2)) :=
          channelMutualInfo_le_logb_card_left persuasionPU Q_W1
      _ = 1 := persuasion_logb_card
  rw [huniv, Set.image_univ]

private lemma persuasion_blockCost_inf_le :
    sInf (Set.range fun n : ℕ ↦
      encoderBlockCost (n + 1) persuasionPU persuasionC1 persuasionC2 persuasionC3 1 1) ≤
        1 / 4 := by
  have hbdd : BddBelow (Set.range fun n : ℕ ↦
      encoderBlockCost (n + 1) persuasionPU persuasionC1 persuasionC2 persuasionC3 1 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [encoderBlockCost_def]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨σ, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro _ ⟨⟨μ, τ⟩, _, rfl⟩
    dsimp only
    rw [longRunCost_def]
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ ↦ ?_))
    rcases (by omega : u t = 0 ∨ u t = 1) with hut | hut <;>
      rcases (by omega : v t = 0 ∨ v t = 1) with hvt | hvt <;>
      simp [persuasionC1_apply, hut, hvt]
  exact (csInf_le hbdd ⟨1, rfl⟩).trans encoderBlockCost_persuasion_two_le

private lemma persuasion_blockCost_eventually_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      encoderBlockCost (n + 1) persuasionPU persuasionC1 persuasionC2 persuasionC3 1 1 ≤
        3 / 10 := by
  rw [Filter.eventually_atTop]
  refine ⟨10, fun n hn ↦ ?_⟩
  have h1 := encoderBlockCost_persuasion_le (n + 1) (by omega)
  have hlt : (n + 1) % 2 < 2 := Nat.mod_lt (n + 1) (by decide)
  have hmod : (((n + 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (n + 1) % 2 ≤ 1)
  have hn_ge : (11 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ n + 1)
  have hdiv_le : (((n + 1) % 2 : ℕ) : ℝ) / (4 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / 44 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Public refutation of Theorem 2 (`2cmdn`, `main.tex:576-581`), `sInf` form:
the multi-letter infimum `inf_{n ≥ 1} Γ_e^n(R, R)` is NOT equal to `Γ_e` in general. -/
theorem not_theorem2_unconstrained_inf :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ),
          let R := Real.logb 2 (Fintype.card U)
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R R) =
            unconstrainedSingleLetterCost P_U c₁ c₂ c₃) := by
  intro h
  have hinst := h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
    persuasionC1 persuasionC2 persuasionC3
  dsimp only at hinst
  rw [persuasion_logb_card] at hinst
  have hinf_le := persuasion_blockCost_inf_le
  have hsl_ge := one_third_le_unconstrainedSingleLetterCost
  linarith

/-- Public refutation of Theorem 2 (`2cmdn`, `main.tex:576-581`), `Filter.Tendsto` form:
`Γ_e^n(R, R)` does NOT converge to `Γ_e` as `n → ∞` in general. -/
theorem not_theorem2_unconstrained_tendsto :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ),
          let R := Real.logb 2 (Fintype.card U)
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R R)
            Filter.atTop (nhds (unconstrainedSingleLetterCost P_U c₁ c₂ c₃))) := by
  intro h
  have hinst := h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
    persuasionC1 persuasionC2 persuasionC3
  dsimp only at hinst
  rw [persuasion_logb_card] at hinst
  have hlim_le : unconstrainedSingleLetterCost
      persuasionPU persuasionC1 persuasionC2 persuasionC3 ≤ 3 / 10 :=
    le_of_tendsto hinst persuasion_blockCost_eventually_le
  have hsl_ge := one_third_le_unconstrainedSingleLetterCost
  linarith

/-- Public refutation of Theorem 2 (`2cmdn`) for arbitrary finite auxiliary alphabets
`W₁, W₂` with `|W₂| ≥ 2` (and `Nonempty W₁`). -/
theorem not_theorem2_unconstrained_arbitrary_alphabets (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂] [Nonempty W₁] (hw2 : 2 ≤ Fintype.card W₂) :
    ¬ (∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ),
          let R := Real.logb 2 (Fintype.card U)
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R R) =
            unconstrainedSingleLetterCostOn W₁ W₂ P_U c₁ c₂ c₃) := by
  intro h
  have hinst := h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
    persuasionC1 persuasionC2 persuasionC3
  dsimp only at hinst
  rw [persuasion_logb_card] at hinst
  have hinf_le := persuasion_blockCost_inf_le
  have hsl_ge := one_third_le_unconstrainedSingleLetterCostOn W₁ W₂ hw2
  linarith

private lemma refute_eq_unconstrained {R₁ R₂ g : ℝ}
    (hR₁ : R₁ = 1) (hR₂ : R₂ = 1)
    (hg : g = unconstrainedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3)
    (h : sInf (Set.range fun n : ℕ ↦
        encoderBlockCost (n + 1) persuasionPU persuasionC1 persuasionC2 persuasionC3 R₁ R₂) =
        g) : False := by
  rw [hR₁, hR₂, hg] at h
  have hinf_le := persuasion_blockCost_inf_le
  have hsl_ge := one_third_le_unconstrainedSingleLetterCost
  linarith

private lemma refute_tendsto_unconstrained {R₁ R₂ g : ℝ}
    (hR₁ : R₁ = 1) (hR₂ : R₂ = 1)
    (hg : g = unconstrainedSingleLetterCost persuasionPU persuasionC1 persuasionC2 persuasionC3)
    (h : Filter.Tendsto (fun n : ℕ ↦
        encoderBlockCost (n + 1) persuasionPU persuasionC1 persuasionC2 persuasionC3 R₁ R₂)
      Filter.atTop (nhds g)) : False := by
  rw [hR₁, hR₂, hg] at h
  have hlim_le : unconstrainedSingleLetterCost
      persuasionPU persuasionC1 persuasionC2 persuasionC3 ≤ 3 / 10 :=
    le_of_tendsto h persuasion_blockCost_eventually_le
  have hsl_ge := one_third_le_unconstrainedSingleLetterCost
  linarith

/-- Public refutation of literal Theorem 3 (`relrest`, `main.tex:832-834`):
for `R₂ > 0` and `R₁ = log₂ |U|`, neither `inf_{n ≥ 1} Γ_e^n(R₁, R₂) = Γ_e^{r,literal}(R₂)`
nor `lim_{n → ∞} Γ_e^n(R₁, R₂) = Γ_e^{r,literal}(R₂)` holds in general. -/
theorem not_theorem3_relayRestricted_literal :
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ), 0 < R₂ →
          let R₁ := Real.logb 2 (Fintype.card U)
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            relayRestrictedSingleLetterCostLiteral P_U c₁ c₂ c₃ R₂) ∧
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ), 0 < R₂ →
          let R₁ := Real.logb 2 (Fintype.card U)
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (relayRestrictedSingleLetterCostLiteral P_U c₁ c₂ c₃ R₂))) :=
  ⟨fun h ↦ refute_eq_unconstrained persuasion_logb_card rfl
      (relayRestrictedSingleLetterCostLiteral_eq persuasionPU persuasionC1 persuasionC2
        persuasionC3 1)
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one),
   fun h ↦ refute_tendsto_unconstrained persuasion_logb_card rfl
      (relayRestrictedSingleLetterCostLiteral_eq persuasionPU persuasionC1 persuasionC2
        persuasionC3 1)
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one)⟩

/-- Public refutation of repaired Theorem 3 (`relrest`, `main.tex:832-834`):
even with `ℚ_2^r(ℚ_{W_1|U})` replacing `ℚ_2(ℚ_{W_1|U})`, neither
`inf_{n ≥ 1} Γ_e^n(R₁, R₂) = Γ_e^r(R₂)` nor `lim_{n → ∞} Γ_e^n(R₁, R₂) = Γ_e^r(R₂)`
holds in general. -/
theorem not_theorem3_relayRestricted_repaired :
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ), 0 < R₂ →
          let R₁ := Real.logb 2 (Fintype.card U)
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            relayRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₂) ∧
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₂ : ℝ), 0 < R₂ →
          let R₁ := Real.logb 2 (Fintype.card U)
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (relayRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₂))) :=
  ⟨fun h ↦ refute_eq_unconstrained persuasion_logb_card rfl
      relayRestrictedSingleLetterCost_persuasion_eq
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one),
   fun h ↦ refute_tendsto_unconstrained persuasion_logb_card rfl
      relayRestrictedSingleLetterCost_persuasion_eq
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one)⟩

/-- Public refutation of Theorem 4 (`main.tex:874-877`):
for `R₁ > 0` and `R₂ = log₂ |U|`, neither `inf_{n ≥ 1} Γ_e^n(R₁, R₂) = \tilde{Γ}_e(R₁)`
nor `lim_{n → ∞} Γ_e^n(R₁, R₂) = \tilde{Γ}_e(R₁)` holds in general. -/
theorem not_theorem4_encoderRestricted :
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ : ℝ), 0 < R₁ →
          let R₂ := Real.logb 2 (Fintype.card U)
          sInf (Set.range fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂) =
            encoderRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₁) ∧
    (¬ ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
        (P_U : PMF U), (∀ u, P_U u ≠ 0) →
        ∀ (c₁ c₂ c₃ : U → V → ℝ) (R₁ : ℝ), 0 < R₁ →
          let R₂ := Real.logb 2 (Fintype.card U)
          Filter.Tendsto (fun n : ℕ ↦ encoderBlockCost (n + 1) P_U c₁ c₂ c₃ R₁ R₂)
            Filter.atTop (nhds (encoderRestrictedSingleLetterCost P_U c₁ c₂ c₃ R₁))) :=
  ⟨fun h ↦ refute_eq_unconstrained rfl persuasion_logb_card
      encoderRestrictedSingleLetterCost_persuasion_eq
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one),
   fun h ↦ refute_tendsto_unconstrained rfl persuasion_logb_card
      encoderRestrictedSingleLetterCost_persuasion_eq
      (h (Fin 2) (Fin 2) persuasionPU persuasionPU_ne_zero
        persuasionC1 persuasionC2 persuasionC3 1 zero_lt_one)⟩

end Papers.arxiv_2210_00533

end
