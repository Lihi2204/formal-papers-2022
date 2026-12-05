module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa Bednarczuk, Giovanni Bruccola, Gabriele Scrivanti, The Hung Tran, "Calculus rules for proximal
ε-subdifferentials and inexact proximity operators for weakly convex functions", arXiv:2211.14525v2
(2024-04-23), https://arxiv.org/abs/2211.14525. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2211_14525.Type1Prox

/-!
# Intended-Domain Witnesses for `arXiv:2211.14525v2`

Joint intended-domain non-vacuity witnesses on the two-dimensional Euclidean Hilbert space
`EuclideanSpace ℝ (Fin 2)` and on `ℝ` for Sections 2–4 of `eccarx.tex` (lines 254–890).

## Main declarations

* `Papers.arxiv_2211_14525.witnessBall`, `Papers.arxiv_2211_14525.witnessBall_apply`,
  `Papers.arxiv_2211_14525.witnessBall_nonneg`, `Papers.arxiv_2211_14525.witnessBall_isProper`,
  `Papers.arxiv_2211_14525.witnessBall_lowerSemicontinuous`,
  `Papers.arxiv_2211_14525.witnessBall_isWeaklyConvexEReal`,
  `Papers.arxiv_2211_14525.witnessBall_isGammaRho`,
  `Papers.arxiv_2211_14525.witnessBall_not_convex`,
  `Papers.arxiv_2211_14525.witnessNonconvex`, `Papers.arxiv_2211_14525.witnessNonconvex_apply`,
  `Papers.arxiv_2211_14525.witnessNonconvex_continuous`,
  `Papers.arxiv_2211_14525.witnessNonconvex_isWeaklyConvexEReal`,
  `Papers.arxiv_2211_14525.witnessNonconvex_isGammaRho`,
  `Papers.arxiv_2211_14525.witnessNonconvex_not_convex`:
  non-convex, non-smooth, `VariationalAnalysis.IsGammaRho (1 / 2)` functionals on
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2211_14525.witness_examples_sec2`:
  joint witness tying together `exampleOneFun` and `exampleTwoFun` on `ℝ`.
* `Papers.arxiv_2211_14525.witness_prop1_globalization`,
  `Papers.arxiv_2211_14525.witness_prop2_domain`,
  `Papers.arxiv_2211_14525.witness_prop3_theo2_and_theo3`,
  `Papers.arxiv_2211_14525.witness_sec4_inexact_prox_joint`,
  `Papers.arxiv_2211_14525.witness_prop4_prop5_standing_hypotheses`,
  `Papers.arxiv_2211_14525.witness_prop5_exact_equivalence`:
  joint satisfaction of Sections 2–4, standing-hypothesis non-vacuity for Props. 4–5, and
  Proposition 5's exact (`ε = 0`, `1 / α > ρ`) equivalence on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Intended-domain witnesses (`eccarx.tex` lines 254–890): `witnessBall`, `witnessNonconvex`,
  `witness_examples_sec2`, `witness_prop1_globalization`, `witness_prop2_domain`,
  `witness_prop3_theo2_and_theo3`, `witness_sec4_inexact_prox_joint`,
  `witness_prop4_prop5_standing_hypotheses`, `witness_prop5_exact_equivalence`.
* Section 2 examples ( and ,
  `eccarx.tex` lines 292–298, 438–452): `witness_examples_sec2`.
* Section 2–3 results (, , ,
  , , `eccarx.tex` lines 303–699):
  `witness_prop1_globalization`, `witness_prop2_domain`, `witness_prop3_theo2_and_theo3`.
* Section 4 (, , ,
  , `eccarx.tex` lines 716–890): `witness_sec4_inexact_prox_joint`,
  `witness_prop4_prop5_standing_hypotheses`, `witness_prop5_exact_equivalence`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2211_14525

/-! ### Non-convex, non-smooth, extended-real witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section IntendedDomainWitnesses

/-- A non-convex, non-smooth, extended-real `(1/2)`-weakly convex functional on
`EuclideanSpace ℝ (Fin 2)`: equals `‖x‖ - (1/4)‖x‖²` on the closed ball `‖x‖ ≤ 2` and `⊤`
outside. -/
@[expose] def witnessBall (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if ‖x‖ ≤ 2 then ((‖x‖ - 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤

/-- Evaluation of `witnessBall`. -/
@[simp, grind =]
theorem witnessBall_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessBall x = if ‖x‖ ≤ 2 then ((‖x‖ - 1 / 4 * ‖x‖ ^ 2 : ℝ) : EReal) else ⊤ := rfl

/-- `witnessBall` is nonnegative everywhere. -/
theorem witnessBall_nonneg (x : EuclideanSpace ℝ (Fin 2)) : (0 : EReal) ≤ witnessBall x := by
  rw [witnessBall_apply]
  split_ifs with h
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  · exact le_top

/-- `witnessBall` is proper. -/
theorem witnessBall_isProper : TauCeti.IsProper witnessBall := by
  refine TauCeti.isProper_iff.2 ⟨fun x hx ↦ ?_, 0, by rw [witnessBall_apply]; simp⟩
  have hle := witnessBall_nonneg x; rw [hx] at hle
  exact EReal.coe_ne_bot 0 (le_bot_iff.1 hle)

/-- `witnessBall` is lower semicontinuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessBall_lowerSemicontinuous : LowerSemicontinuous witnessBall := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have heq : witnessBall ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, le_bot_iff, Set.mem_empty_iff_false, iff_false]
      exact witnessBall_isProper.ne_bot x
    exact heq ▸ isClosed_empty
  | top =>
    have heq : witnessBall ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
    exact heq ▸ isClosed_univ
  | coe r =>
    have heq : witnessBall ⁻¹' Set.Iic (r : EReal) =
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 2} ∩
          {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ - 1 / 4 * ‖x‖ ^ 2 ≤ r} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq,
        witnessBall_apply]
      by_cases hx : ‖x‖ ≤ 2
      · simp only [hx, ite_true, EReal.coe_le_coe_iff, true_and]
      · simp [hx]
    rw [heq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)

/-- `witnessBall` satisfies `VariationalAnalysis.IsWeaklyConvexEReal (1 / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessBall_isWeaklyConvexEReal :
    VariationalAnalysis.IsWeaklyConvexEReal (1 / 2) witnessBall := by
  rw [VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add witnessBall_isProper.ne_bot]
  refine ⟨by norm_num, ?_⟩
  have hepi : {p : EuclideanSpace ℝ (Fin 2) × ℝ |
        witnessBall p.1 + (((1 / 2 : ℝ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ≤ 2} ∩
        {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, witnessBall_apply]
    by_cases hx : ‖x‖ ≤ 2
    · simp only [hx, ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hid : ‖x‖ - 1 / 4 * ‖x‖ ^ 2 + 1 / 2 / 2 * ‖x‖ ^ 2 = ‖x‖ := by ring
      rw [hid]
      exact ⟨fun hr ↦ ⟨trivial, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩
    · simp only [hx, ite_false, EReal.top_add_coe, top_le_iff, false_and, iff_false]
      exact EReal.coe_ne_top _
  rw [hepi]
  refine Convex.inter ?_ ?_
  · intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 2 + b * 2 := by gcongr
      _ = 2 := by linear_combination 2 * hab
  · intro ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * rx + b * ry := by gcongr

/-- `witnessBall` belongs to `Γ_{1/2}` (`VariationalAnalysis.IsGammaRho (1 / 2)`). -/
theorem witnessBall_isGammaRho : VariationalAnalysis.IsGammaRho (1 / 2) witnessBall :=
  ⟨witnessBall_isProper, witnessBall_lowerSemicontinuous, witnessBall_isWeaklyConvexEReal⟩

/-- `witnessBall` is genuinely non-convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessBall_not_convex :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessBall p.1 ≤ p.2} := by
  intro hconv
  set x₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (2 : ℝ)
  set x₂ : EuclideanSpace ℝ (Fin 2) := 0
  have hx₁_norm : ‖x₁‖ = 2 := by
    simp [x₁, PiLp.norm_single]
  have hx₁ : (x₁, (1 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessBall p.1 ≤ p.2} := by
    simp only [Set.mem_ofPred_eq, witnessBall_apply, hx₁_norm, le_refl, ↓reduceIte,
      EReal.coe_le_coe_iff]
    norm_num
  have hx₂ : (x₂, (0 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessBall p.1 ≤ p.2} := by
    simp [x₂, witnessBall_apply]
  have hmid := hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [x₁, x₂]
  have hmid_norm : ‖(1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂‖ = 1 := by
    rw [hmid_eq, PiLp.norm_single]
    norm_num
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, witnessBall_apply, hmid_norm] at hmid
  norm_num [EReal.coe_le_coe_iff] at hmid

/-- A second non-convex, continuous, `(1/2)`-weakly convex functional on `EuclideanSpace ℝ (Fin 2)`
given by `x ↦ max (-(1/4)‖x‖²) (-1)`. -/
@[expose] def witnessNonconvex (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((max (-1 / 4 * ‖x‖ ^ 2) (-1) : ℝ) : EReal)

/-- Evaluation of `witnessNonconvex`. -/
@[simp, grind =]
theorem witnessNonconvex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessNonconvex x = ((max (-1 / 4 * ‖x‖ ^ 2) (-1) : ℝ) : EReal) := rfl

/-- `witnessNonconvex` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessNonconvex_continuous : Continuous witnessNonconvex :=
  continuous_coe_real_ereal.comp
    ((continuous_const.mul (continuous_norm.pow 2)).max continuous_const)

private lemma isWeaklyConvexEReal_max_neg_quad {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] :
    VariationalAnalysis.IsWeaklyConvexEReal (1 / 2)
      (fun x : X ↦ ((max (-1 / 4 * ‖x‖ ^ 2) (-1) : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isWeaklyConvexEReal_iff_convex_epigraph_add
    (fun _ ↦ EReal.coe_ne_bot _)]
  refine ⟨by norm_num, ?_⟩
  have hconv : ConvexOn ℝ Set.univ
      (fun x : X ↦ max (-1 / 4 * ‖x‖ ^ 2) (-1) + 1 / 2 / 2 * ‖x‖ ^ 2) := by
    have heq : (fun x : X ↦ max (-1 / 4 * ‖x‖ ^ 2) (-1) + 1 / 2 / 2 * ‖x‖ ^ 2) =
        fun x : X ↦ max (0 : ℝ) (1 / 4 * ‖x‖ ^ 2 - 1) := by
      ext x
      rw [← max_add_add_right]
      congr 1 <;> ring
    rw [heq]
    refine ConvexOn.sup (convexOn_const 0 convex_univ) ?_
    have hnorm_conv : ConvexOn ℝ Set.univ (fun x : X ↦ ‖x‖ ^ 2) := by
      refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
      simp only [smul_eq_mul]
      have htri : ‖s • a + t • b‖ ≤ s * ‖a‖ + t * ‖b‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : s * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - (s * ‖a‖ + t * ‖b‖) ^ 2 =
          s * t * (‖a‖ - ‖b‖) ^ 2 := by
        linear_combination (s * ‖a‖ ^ 2 + t * ‖b‖ ^ 2) * hst.symm
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hs ht]
    exact (hnorm_conv.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add_const (-1)
  convert hconv.convex_epigraph using 1
  ext ⟨z, r⟩
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- `witnessNonconvex` satisfies `VariationalAnalysis.IsWeaklyConvexEReal (1 / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessNonconvex_isWeaklyConvexEReal :
    VariationalAnalysis.IsWeaklyConvexEReal (1 / 2) witnessNonconvex :=
  isWeaklyConvexEReal_max_neg_quad

/-- `witnessNonconvex` belongs to `Γ_{1/2}` (`VariationalAnalysis.IsGammaRho (1 / 2)`). -/
theorem witnessNonconvex_isGammaRho :
    VariationalAnalysis.IsGammaRho (1 / 2) witnessNonconvex :=
  ⟨TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    witnessNonconvex_continuous.lowerSemicontinuous, witnessNonconvex_isWeaklyConvexEReal⟩

/-- `witnessNonconvex` is genuinely non-convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witnessNonconvex_not_convex :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessNonconvex p.1 ≤ p.2} := by
  intro hconv
  set x₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (2 : ℝ)
  set x₂ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (-2 : ℝ)
  have hx₁_norm : ‖x₁‖ = 2 := by simp [x₁, PiLp.norm_single]
  have hx₂_norm : ‖x₂‖ = 2 := by simp [x₂, PiLp.norm_single]
  have hx₁ : (x₁, (-1 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessNonconvex p.1 ≤ p.2} := by
    simp [witnessNonconvex_apply, hx₁_norm]
    norm_num
  have hx₂ : (x₂, (-1 : ℝ)) ∈ {p : EuclideanSpace ℝ (Fin 2) × ℝ | witnessNonconvex p.1 ≤ p.2} := by
    simp [witnessNonconvex_apply, hx₂_norm]
    norm_num
  have hmid := hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = 0 := by
    ext i
    fin_cases i <;> simp [x₁, x₂]
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, hmid_eq, witnessNonconvex_apply, norm_zero, EReal.coe_le_coe_iff] at hmid
  norm_num at hmid

/-- **Joint Section 2 witness (`Prop. 1` Jourani globalization)**: on `EuclideanSpace ℝ (Fin 2)`,
`witnessBall` is `(2, 1/4)`-paraconvex and its local and global `(2, 1/4)`-subdifferentials coincide
at every point, with `0 ∈ ∂^{Loc}_{(2, 1/4)} witnessBall 0`. -/
theorem witness_prop1_globalization :
    IsGammaParaconvexWith 2 (1 / 4) witnessBall ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        localGammaSubdifferential 2 (1 / 4) witnessBall x₀ =
          globalGammaSubdifferential 2 (1 / 4) witnessBall x₀) ∧
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
        localGammaSubdifferential 2 (1 / 4) witnessBall 0 := by
  have hpara : IsGammaParaconvexWith 2 (1 / 4) witnessBall := by
    have h := (isWeaklyConvexEReal_iff_isGammaParaconvexWith
      (by norm_num : (0 : ℝ) < 1 / 2)).1 witnessBall_isWeaklyConvexEReal
    rwa [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at h
  have hglob := localGammaSubdifferential_eq_global_of_isGammaParaconvexWith
    (by norm_num : (1 : ℝ) < 2) hpara
  refine ⟨hpara, hglob, ?_⟩
  rw [hglob 0, mem_globalGammaSubdifferential_iff]
  refine ⟨witnessBall_isProper.ne_bot 0, by simp [witnessBall_apply], fun x ↦ ?_⟩
  simp only [zero_apply, zero_sub, Real.rpow_two, witnessBall_apply, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    show (0 : ℝ) ≤ 2 by norm_num, ite_true, EReal.coe_zero, zero_add]
  split_ifs with h
  · rw [EReal.coe_le_coe_iff]
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  · exact le_top

/-- **Joint Section 2 witness (`Prop. 2` effective domain)**: the effective domain of
`∂^{1/8}_{(2, 1/4)} witnessBall` equals `dom witnessBall = closedBall 0 2`. -/
theorem witness_prop2_domain :
    {x₀ : EuclideanSpace ℝ (Fin 2) |
        (VariationalAnalysis.proxEpsSubdiff (1 / 4) (1 / 8) witnessBall x₀).Nonempty} =
      {x₀ : EuclideanSpace ℝ (Fin 2) | witnessBall x₀ ≠ ⊤} ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {x₀ : EuclideanSpace ℝ (Fin 2) |
        (VariationalAnalysis.proxEpsSubdiff (1 / 4) (1 / 8) witnessBall x₀).Nonempty} := by
  have hdom := dom_proxEpsSubdiff_eq_dom_of_isGammaRho witnessBall_isGammaRho
    (by norm_num : (0 : ℝ) < 1 / 8)
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hdom
  refine ⟨hdom, ?_⟩
  rw [hdom]
  simp [witnessBall_apply]

/-- **Joint Section 3 witness (`Prop. 3`, `Theo. 2`, and `Theo. 3`)**:
`(witnessBall, witnessNonconvex)` on `EuclideanSpace ℝ (Fin 2)` satisfies the qualification
hypothesis at `0`, yielding attained `(1)`-conjugate decomposition, the exact sum rule for
`∂^{1/8}_{(2, 1/2)} (witnessBall + witnessNonconvex) 0`, and the smooth sum inclusion (`Theo. 3`)
for `‖·‖²/2 + witnessBall`. -/
theorem witness_prop3_theo2_and_theo3 :
    (∃ p₀ p₁ : EuclideanSpace ℝ (Fin 2), (0 : EuclideanSpace ℝ (Fin 2)) = p₀ + p₁ ∧
      rhoConjugate (1 / 2 + 1 / 2) (witnessBall + witnessNonconvex) 0 =
        rhoConjugate (1 / 2) witnessBall p₀ + rhoConjugate (1 / 2) witnessNonconvex p₁) ∧
    VariationalAnalysis.proxEpsSubdiff ((1 / 2 + 1 / 2) / 2) (1 / 8)
        (witnessBall + witnessNonconvex) 0 =
      ⋃ (ε₀ : ℝ) (_ : 0 ≤ ε₀) (ε₁ : ℝ) (_ : 0 ≤ ε₁) (_ : ε₀ + ε₁ ≤ 1 / 8),
        (VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) ε₀ witnessBall 0 +
          VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) ε₁ witnessNonconvex 0) ∧
    VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) (1 / 8)
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          ((‖z - 0‖ ^ 2 / (2 * 1) : ℝ) : EReal) + witnessBall z) 0 ⊆
      {(1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - 0)} +
        VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2 + (1 / 1) / 2) (1 / 8) witnessBall 0 := by
  have hqual_conj : ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      witnessBall x₀ ≠ ⊤ ∧ witnessNonconvex x₀ ≠ ⊤ ∧
        (ContinuousAt witnessBall x₀ ∨ ContinuousAt witnessNonconvex x₀) :=
    ⟨0, by simp [witnessBall_apply], EReal.coe_ne_top _,
      Or.inr witnessNonconvex_continuous.continuousAt⟩
  have hqual_sum : ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      witnessBall x₀ ≠ ⊤ ∧ witnessNonconvex x₀ ≠ ⊤ ∧
        (ContinuousAt (fun z ↦ witnessBall z + (((1 / 2 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀ ∨
          ContinuousAt
            (fun z ↦ witnessNonconvex z + (((1 / 2 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x₀) := by
    refine ⟨0, by simp [witnessBall_apply], EReal.coe_ne_top _, Or.inr ?_⟩
    have hpos : Continuous
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (((1 / 2 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).comp
      (witnessNonconvex_continuous.continuousAt.prodMk hpos.continuousAt)
  exact ⟨rhoConjugate_add_eq witnessBall_isProper.ne_bot witnessBall_isWeaklyConvexEReal
      witnessNonconvex_isGammaRho.isProper.ne_bot witnessNonconvex_isWeaklyConvexEReal hqual_conj 0,
    proxEpsSubdiff_add_eq_biUnion witnessBall_isProper.ne_bot witnessBall_isWeaklyConvexEReal
      witnessNonconvex_isGammaRho.isProper.ne_bot witnessNonconvex_isWeaklyConvexEReal
      hqual_sum (1 / 8) 0,
    proxEpsSubdiff_coe_add_subset_of_hasLipschitzGrad
      (hasLipschitzGrad_norm_sub_sq_div one_pos (0 : EuclideanSpace ℝ (Fin 2)))
      witnessBall (1 / 2) (1 / 8) 0⟩

/-- **Joint Section 4 (`Prop. 4`, `Prop. 5`, `Cor. 1`, sharp Type-1 equivalence) witness on
`EuclideanSpace ℝ (Fin 2)`**: exhibits both a strictly inexact proximal point
`xε = PiLp.single 2 0 (1/4) ≠ 0` (with `xε ∉ VariationalAnalysis.epsProxSet 0 1 witnessBall 0`)
and the exact proximal point `0 ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0`, verifying all
Section 4 inclusions, the sharp Type-1 equivalence (`ρ = 1/2 < 1⁻¹ = α⁻¹`) at `xε`, and
Proposition 5's exact (`ε = 0`, `1/α > ρ`) equivalence at `0`. -/
theorem witness_sec4_inexact_prox_joint :
    let xε : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 / 4 : ℝ)
    xε ∈ VariationalAnalysis.epsProxSet (1 / 2) 1 witnessBall 0 ∧
      xε ∉ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ∧
      (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - xε) ∈
        VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2 + 1 / (2 * 1)) (1 / 2) witnessBall xε ∧
      (∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 1 / 2 ∧
        ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 / (2 * 1 * (1 - 1 * (1 / 2))) ≤ ε₀ ∧
          (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - xε - e) ∈
            VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) ε₁ witnessBall xε) ∧
      (∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 / (2 * 1) ≤ 1 / 2 ∧
        (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - xε - e) ∈
          VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) (1 / 2) witnessBall xε) ∧
      (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) ∈
        VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall 0 := by
  intro xε
  have hxε_norm : ‖xε‖ = 1 / 4 := by simp [xε, PiLp.norm_single]
  have hxε_in : xε ∈ VariationalAnalysis.epsProxSet (1 / 2) 1 witnessBall 0 := by
    rw [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨witnessBall_isProper.ne_bot xε, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top ?_ (EReal.coe_ne_top _), fun x ↦ ?_⟩
    · simp only [witnessBall_apply, hxε_norm, show (1 / 4 : ℝ) ≤ 2 by norm_num, ite_true, ne_eq,
        EReal.coe_ne_top, not_false_eq_true]
    · have hle_xε : witnessBall xε + ((‖xε - 0‖ ^ 2 / (2 * 1) : ℝ) : EReal) ≤
          ((1 / 2 : ℝ) : EReal) := by
        simp only [witnessBall_apply, sub_zero, hxε_norm, show (1 / 4 : ℝ) ≤ 2 by norm_num,
          ite_true, ← EReal.coe_add, EReal.coe_le_coe_iff]
        norm_num
      have hge_x : ((1 / 2 : ℝ) : EReal) ≤
          witnessBall x + ((‖x - 0‖ ^ 2 / (2 * 1) : ℝ) : EReal) + ((1 / 2 : ℝ) : EReal) := by
        have h1 : (0 : EReal) ≤ witnessBall x := witnessBall_nonneg x
        have h2 : (0 : EReal) ≤ ((‖x - 0‖ ^ 2 / (2 * 1) : ℝ) : EReal) := by
          rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
        calc ((1 / 2 : ℝ) : EReal) = 0 + 0 + ((1 / 2 : ℝ) : EReal) := by simp
          _ ≤ witnessBall x + ((‖x - 0‖ ^ 2 / (2 * 1) : ℝ) : EReal) + ((1 / 2 : ℝ) : EReal) :=
              add_le_add (add_le_add h1 h2) le_rfl
      exact hle_xε.trans hge_x
  have hxε_not0 : xε ∉ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 := by
    rw [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff]
    rintro ⟨_, _, hmin⟩
    have h0 := hmin 0
    simp only [witnessBall_apply, sub_zero, hxε_norm, show (1 / 4 : ℝ) ≤ 2 by norm_num, ite_true,
      norm_zero, show (0 : ℝ) ≤ 2 by norm_num, sub_zero, EReal.coe_zero, add_zero] at h0
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h0
    norm_num at h0
  have hzero_in :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 := by
    rw [VariationalAnalysis.mem_epsProxSet_iff, VariationalAnalysis.isEpsSolution_iff]
    refine ⟨EReal.add_ne_bot_iff.2 ⟨witnessBall_isProper.ne_bot 0, EReal.coe_ne_bot _⟩,
      by simp [witnessBall_apply], fun x ↦ ?_⟩
    simp only [witnessBall_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, show (0 : ℝ) ≤ 2 by norm_num, ite_true, zero_div,
      EReal.coe_zero, add_zero]
    have h1 : (0 : EReal) ≤ witnessBall x := witnessBall_nonneg x
    have h2 : (0 : EReal) ≤ ((‖x‖ ^ 2 / (2 * 1) : ℝ) : EReal) := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; positivity
    simpa [witnessBall_apply] using add_le_add h1 h2
  have htype2 := smul_sub_mem_proxEpsSubdiff_of_mem_epsProxSet
    (by norm_num : (0 : ℝ) ≤ 1 / 2) one_pos hxε_in
  have htype1_sharp := (mem_epsProxSet_iff_exists_type1 one_pos
    (by norm_num : (1 / 2 : ℝ) < (1 : ℝ)⁻¹) witnessBall_isProper.ne_bot
    witnessBall_isWeaklyConvexEReal 0 xε).1 hxε_in
  have hcor1 := exists_norm_sq_le_mem_proxEpsSubdiff_of_mem_epsProxSet
    one_pos witnessBall_isProper.ne_bot witnessBall_isWeaklyConvexEReal hxε_in
  have hzero_exact :
      (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) ∈
        VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall 0 :=
    (mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half one_pos
      (by norm_num : (1 / 2 : ℝ) < (1 : ℝ)⁻¹) witnessBall_isProper.ne_bot
      witnessBall_isWeaklyConvexEReal 0 0).1 hzero_in
  exact ⟨hxε_in, hxε_not0, hzero_in, htype2, htype1_sharp, hcor1, hzero_exact⟩

/-- **Standing-hypothesis non-vacuity witness for Proposition 4 and Proposition 5**: on
`EuclideanSpace ℝ (Fin 2)`, `witnessBall` is non-convex, belongs to `Γ_{1/2}`, and is bounded
below, while `ρ = 1/2`, `ε = 1/2`, `α = 1` satisfy `0 ≤ ε`, `0 < α`, and `ρ < α⁻¹` with a
strictly inexact proximal point `xε` at `y = 0`. -/
theorem witness_prop4_prop5_standing_hypotheses :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (ρ ε α : ℝ) (y xε : EuclideanSpace ℝ (Fin 2)),
      VariationalAnalysis.IsGammaRho ρ f ∧
        (∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), (M : EReal) ≤ f x) ∧
        ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ p.2} ∧
        0 ≤ ε ∧ 0 < α ∧ ρ < α⁻¹ ∧
        xε ∈ VariationalAnalysis.epsProxSet ε α f y ∧
        xε ∉ VariationalAnalysis.epsProxSet 0 α f y := by
  have hjoint := witness_sec4_inexact_prox_joint
  dsimp only at hjoint
  refine ⟨witnessBall, 1 / 2, 1 / 2, 1, 0, PiLp.single 2 (0 : Fin 2) (1 / 4 : ℝ),
    witnessBall_isGammaRho, ⟨0, witnessBall_nonneg⟩, witnessBall_not_convex,
    by norm_num, one_pos, by norm_num, hjoint.1, hjoint.2.1⟩

/-- **Proposition 5 exact (`ε = 0`, `1/α > ρ`) equivalence witness**:
on `EuclideanSpace ℝ (Fin 2)`, `witnessBall` satisfies `VariationalAnalysis.IsGammaRho (1 / 2)`
and `1 / 2 < 1⁻¹` (`1 / α > ρ`), so both the direct and existential `ε = 0` equivalences hold for
every `x₀`, witnessed positively at `0` and negatively at `PiLp.single 2 0 (1 / 4)`. -/
theorem witness_prop5_exact_equivalence :
    let xε : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 / 4 : ℝ)
    VariationalAnalysis.IsGammaRho (1 / 2) witnessBall ∧
      (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) < (1 : ℝ)⁻¹ ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        (x₀ ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ↔
          (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - x₀) ∈
            VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall x₀) ∧
        (x₀ ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ↔
          ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 0 ∧
            ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 / (2 * 1) ≤ ε₀ ∧
              (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - x₀ - e) ∈
                VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) ε₁ witnessBall x₀)) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ∧
        (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - 0) ∈
          VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall 0) ∧
      (xε ∉ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ∧
        (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - xε) ∉
          VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall xε) := by
  intro xε
  have hjoint := witness_sec4_inexact_prox_joint
  dsimp only at hjoint
  have hstep : (1 / 2 : ℝ) < (1 : ℝ)⁻¹ := by norm_num
  have heq : ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      (x₀ ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ↔
        (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - x₀) ∈
          VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall x₀) ∧
      (x₀ ∈ VariationalAnalysis.epsProxSet 0 1 witnessBall 0 ↔
        ∃ ε₀ ε₁ : ℝ, 0 ≤ ε₀ ∧ 0 ≤ ε₁ ∧ ε₀ + ε₁ ≤ 0 ∧
          ∃ e : EuclideanSpace ℝ (Fin 2), ‖e‖ ^ 2 / (2 * 1) ≤ ε₀ ∧
            (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - x₀ - e) ∈
              VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) ε₁ witnessBall x₀) :=
    fun x₀ ↦
      ⟨mem_epsProxSet_zero_iff_smul_sub_mem_proxEpsSubdiff_half one_pos hstep
        witnessBall_isProper.ne_bot witnessBall_isWeaklyConvexEReal 0 x₀,
       mem_epsProxSet_zero_iff_exists_type1 one_pos hstep witnessBall_isProper.ne_bot
        witnessBall_isWeaklyConvexEReal 0 x₀⟩
  have hnot_sub : (1 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) - xε) ∉
      VariationalAnalysis.proxEpsSubdiff (1 / 2 / 2) 0 witnessBall xε :=
    mt (heq xε).1.2 hjoint.2.1
  exact ⟨witnessBall_isGammaRho, one_pos, hstep, heq,
    ⟨hjoint.2.2.1, hjoint.2.2.2.2.2.2⟩, ⟨hjoint.2.1, hnot_sub⟩⟩

/-- **Section 2 examples witness ( and )**:
ties together `exampleOneFun` (`f(x) = ||x| - 1|` on `ℝ`, `(1, 2)`-paraconvex and non-convex with
`∂^{Loc}_{(1, 2)} f(0) = ∂_{(1, 2)} f(0) = [-1, 1]`) and `exampleTwoFun` (`f(x) = ||x|^2 - 1|`
on `ℝ`, `(2, 1)`-paraconvex, `(·)^2`-paraconvex, `2`-weakly convex in `Γ_2(ℝ)`, and non-convex
with `0 ∈ ∂_{(2, 1)} f(0) = ∂^{Loc}_{(2, 1)} f(0)` and `0 ∈ crit_1 f`). -/
theorem witness_examples_sec2 :
    IsGammaParaconvexWith 1 2 exampleOneFun ∧
      IsGammaParaconvex 1 exampleOneFun ∧
      ¬ Convex ℝ {p : ℝ × ℝ | exampleOneFun p.1 ≤ p.2} ∧
      localGammaSubdifferential 1 2 exampleOneFun 0 =
        (fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc (-1) 1 ∧
      localGammaSubdifferential 1 2 exampleOneFun 0 =
        globalGammaSubdifferential 1 2 exampleOneFun 0 ∧
      IsGammaParaconvexWith 2 1 exampleTwoFun ∧
      IsAlphaParaconvex (fun t : ℝ ↦ t ^ 2) exampleTwoFun ∧
      VariationalAnalysis.IsWeaklyConvexEReal 2 exampleTwoFun ∧
      VariationalAnalysis.IsGammaRho 2 exampleTwoFun ∧
      ¬ Convex ℝ {p : ℝ × ℝ | exampleTwoFun p.1 ≤ p.2} ∧
      (∀ x₀ : ℝ, localGammaSubdifferential 2 1 exampleTwoFun x₀ =
        globalGammaSubdifferential 2 1 exampleTwoFun x₀) ∧
      (0 : StrongDual ℝ ℝ) ∈ globalGammaSubdifferential 2 1 exampleTwoFun 0 ∧
      (0 : ℝ) ∈ VariationalAnalysis.proxEpsSubdiff 1 0 exampleTwoFun 0 ∧
      VariationalAnalysis.IsEpsCritical 1 0 exampleTwoFun 0 := by
  have h1_nonconv : ¬ Convex ℝ {p : ℝ × ℝ | exampleOneFun p.1 ≤ p.2} := by
    intro hconv
    have hpos : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | exampleOneFun p.1 ≤ p.2} := by
      simp [exampleOneFun_apply]
    have hneg : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | exampleOneFun p.1 ≤ p.2} := by
      simp [exampleOneFun_apply]
    have hmid := hconv hpos hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, exampleOneFun_apply] at hmid
    rw [EReal.coe_le_coe_iff] at hmid
    norm_num at hmid
  have h2_nonconv : ¬ Convex ℝ {p : ℝ × ℝ | exampleTwoFun p.1 ≤ p.2} := by
    intro hconv
    have hpos : ((1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | exampleTwoFun p.1 ≤ p.2} := by
      simp [exampleTwoFun_apply]
    have hneg : ((-1 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | exampleTwoFun p.1 ≤ p.2} := by
      simp [exampleTwoFun_apply]
    have hmid := hconv hpos hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, exampleTwoFun_apply] at hmid
    rw [EReal.coe_le_coe_iff] at hmid
    norm_num at hmid
  have h2_alpha : IsAlphaParaconvex (fun t : ℝ ↦ t ^ 2) exampleTwoFun := by
    simpa only [Real.rpow_two] using
      (isGammaParaconvex_iff_isAlphaParaconvex_rpow one_lt_two exampleTwoFun).1
        ⟨fun _ ↦ EReal.coe_ne_bot _, 1, exampleTwoFun_isGammaParaconvexWith⟩
  exact ⟨exampleOneFun_isGammaParaconvexWith, exampleOneFun_isGammaParaconvex, h1_nonconv,
    localGammaSubdifferential_exampleOneFun_eq_image,
    localGammaSubdifferential_exampleOneFun_eq_global,
    exampleTwoFun_isGammaParaconvexWith, h2_alpha, exampleTwoFun_isWeaklyConvexEReal,
    exampleTwoFun_isGammaRho, h2_nonconv,
    localGammaSubdifferential_eq_global_of_isGammaParaconvexWith (by norm_num : (1 : ℝ) < 2)
      exampleTwoFun_isGammaParaconvexWith,
    zero_mem_globalGammaSubdifferential_exampleTwoFun,
    zero_mem_proxEpsSubdiff_exampleTwoFun,
    zero_isEpsCritical_exampleTwoFun⟩

end IntendedDomainWitnesses

end Papers.arxiv_2211_14525

end

end
