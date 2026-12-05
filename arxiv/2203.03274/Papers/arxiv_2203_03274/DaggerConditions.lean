module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, Michael Levin, Jeremy Siegert,
   "Mardesic factorization theorem for asymptotic dimension", arXiv:2203.03274,
   https://arxiv.org/abs/2203.03274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03274.FactorizationSplit

/-!
# Verification of the Inductive $\dagger$-Conditions (`arXiv:2203.03274v1`, Claim 4.2)

This module proves Claim 4.2 of Jerzy Dydak, Michael Levin, and Jeremy
Siegert, *Mardesic factorization theorem for asymptotic dimension* (`arXiv:2203.03274v1`),
under standard Lean axioms:

- `Dagger1 S p i` (`\dagger 1`): `#(S.Fp p i j) ≤ w(Y)`.
- `Dagger2 S p i` (`\dagger 2`): `S.Fp p i j` is pairwise disjoint, each member is a union of
  elements of `S.ℱX i j`, and each element of `S.ℱX i j` lies in a member of `S.Fp p i j`.
- `Dagger3 S p i` (`\dagger 3`): `S.Fp (p + 1) i j` refines `S.Fp p i j` and agrees with it on
  `Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))`.
- `Dagger4 S p i` (`\dagger 4`): `starCover (⋃ j, S.Fp (p + 1) i j)` refines
  `⋃ j, S.Fp p (i + 1) j`.
- `Dagger5 S p i` (`\dagger 5`): distinct elements of `S.Fp p (i + 1) j` are separated by
  `⋃ k, S.Fp (p + 1) i k`.
- `dagger_conditions`: all five conditions hold for every `p, i : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set
open scoped Cardinal

universe u v

section ScaleHelpers

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {n : ℕ} (S : FactorizationSetup f n)

private lemma two_mul_base_ball_lt_r_succ_div_ten (i : ℕ) :
    2 * (((i : ℝ) + 1) * S.r i + 2 * S.R i) < S.r (i + 1) / 10 := by
  have hR : 0 < S.R i := S.hW.R_pos i
  have hrR : S.r i < S.R i := S.hW.r_lt_R i
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hstep : (100 * ((i : ℝ) + 1) + 1) * S.R i < S.r (i + 1) := S.hW.step_lt i
  have h1 : ((i : ℝ) + 1) * S.r i ≤ ((i : ℝ) + 1) * S.R i :=
    mul_le_mul_of_nonneg_left hrR.le (by linarith)
  have h2 : (20 * ((i : ℝ) + 1) + 40) * S.R i ≤ (100 * ((i : ℝ) + 1) + 1) * S.R i :=
    mul_le_mul_of_nonneg_right (by linarith) hR.le
  linarith

private lemma base_ball_add_two_R_le_next (p i : ℕ) :
    ((i : ℝ) + 1) * S.r (p + i) + 2 * S.R i ≤
      (((i + 1 : ℕ) : ℝ) + 1) * S.r (p + (i + 1)) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hcast : (((i + 1 : ℕ) : ℝ) + 1) = ((i : ℝ) + 1) + 1 := by push_cast; ring
  rw [hcast]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [zero_add]
    have h2R : 2 * S.R i ≤ S.r (i + 1) := (S.hW.two_mul_R_lt_r_succ i).le
    have hle : S.r i ≤ S.r (i + 1) := S.hW.r_strictMono.monotone (Nat.le_succ i)
    nlinarith
  · have h2R : 2 * S.R i ≤ S.r (p + i) :=
      le_trans (S.hW.two_mul_R_lt_r_succ i).le (S.hW.r_strictMono.monotone (by omega))
    have hle_next : S.r (p + i) ≤ S.r (p + (i + 1)) :=
      S.hW.r_strictMono.monotone (by omega)
    nlinarith

private lemma starSet_ℱX_subset_closedBall (i : ℕ) (x : X) (z : X)
    (hz : z ∈ starSet {x} (⋃ k, S.ℱX i k)) :
    dist z x ≤ S.R i := by
  rcases mem_starSet_singleton_iff.mp hz with rfl | ⟨F, hF, hxF, hzF⟩
  · rw [dist_self]; exact (S.hW.R_pos i).le
  · rcases mem_iUnion.mp hF with ⟨k, hFk⟩
    exact (Metric.isBoundedCover_def _ _).mp (S.hW.isBoundedCover i k) F hFk z hzF x hxF

private lemma starSet_ℱX_diam_lt (i : ℕ) (x : X) :
    ∀ a ∈ starSet {x} (⋃ k, S.ℱX i k), ∀ b ∈ starSet {x} (⋃ k, S.ℱX i k),
      dist a b ≤ S.r (i + 1) := by
  intro a ha b hb
  have ha' := starSet_ℱX_subset_closedBall S i x a ha
  have hb' := starSet_ℱX_subset_closedBall S i x b hb
  calc dist a b ≤ dist a x + dist x b := dist_triangle a x b
    _ = dist a x + dist b x := by rw [dist_comm x b]
    _ ≤ S.R i + S.R i := add_le_add ha' hb'
    _ = 2 * S.R i := (two_mul (S.R i)).symm
    _ ≤ S.r (i + 1) := (S.hW.two_mul_R_lt_r_succ i).le

private lemma starSet_ℱX_subset_ball_of_not_disjoint (i : ℕ) {ρ : ℝ} (x : X)
    (hnd : ¬ Disjoint (starSet {x} (⋃ k, S.ℱX i k)) (Metric.closedBall S.b ρ)) :
    starSet {x} (⋃ k, S.ℱX i k) ⊆ Metric.closedBall S.b (ρ + 2 * S.R i) := by
  rw [Set.not_disjoint_iff] at hnd
  obtain ⟨w, hw_star, hw_ball⟩ := hnd
  intro y hy
  rw [Metric.mem_closedBall] at hw_ball ⊢
  have hyx := starSet_ℱX_subset_closedBall S i x y hy
  have hwx := starSet_ℱX_subset_closedBall S i x w hw_star
  have htri : dist y S.b ≤ dist y x + dist x w + dist w S.b := dist_triangle4 y x w S.b
  rw [dist_comm x w] at htri
  linarith

end ScaleHelpers

section SplitFamilyInvariants

private lemma isScaleDisjointFamily_of_union_disjoint {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {ℱ ℋ : Set (Set X)}
    (hℱ_disj : Metric.IsScaleDisjointFamily r ℱ)
    (hℋ_pw : ℋ.Pairwise Disjoint)
    (hℋ_union : ∀ H ∈ ℋ, ∃ 𝒮 ⊆ ℱ, H = ⋃₀ 𝒮) :
    Metric.IsScaleDisjointFamily r ℋ := by
  rw [Metric.isScaleDisjointFamily_iff] at hℱ_disj ⊢
  intro H₁ H₂ hH₁ hH₂ hne x hx y hy
  obtain ⟨𝒮₁, h𝒮₁, rfl⟩ := hℋ_union H₁ hH₁
  obtain ⟨𝒮₂, h𝒮₂, rfl⟩ := hℋ_union H₂ hH₂
  rcases mem_sUnion.mp hx with ⟨F₁, hF₁, hxF₁⟩
  rcases mem_sUnion.mp hy with ⟨F₂, hF₂, hyF₂⟩
  have hFne : F₁ ≠ F₂ := by
    rintro rfl
    exact Set.disjoint_left.mp (hℋ_pw hH₁ hH₂ hne)
      (subset_sUnion_of_mem hF₁ hxF₁) (subset_sUnion_of_mem hF₂ hxF₁)
  exact hℱ_disj (h𝒮₁ hF₁) (h𝒮₂ hF₂) hFne x hxF₁ y hyF₂

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {n : ℕ} (S : FactorizationSetup f n)

private lemma splitFamilyBy_card_le (p i : ℕ) (j : Fin (n + 1)) (ℋ 𝒢 : Set (Set X)) :
    Cardinal.lift.{v} #(S.splitFamilyBy p i j ℋ 𝒢) ≤
      Cardinal.lift.{v} #𝒢 *
        (1 + Cardinal.lift.{v} #ℋ + Cardinal.lift.{v} #ℋ + 1) := by
  let g : (Σ A : ↥𝒢, ↥(S.splitSetBy p i j ℋ A.1)) → ↥(S.splitFamilyBy p i j ℋ 𝒢) :=
    fun q ↦ ⟨q.2.1, mem_iUnion₂.mpr ⟨q.1.1, q.1.2, q.2.2⟩⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨E, hE⟩
    rcases mem_iUnion₂.mp hE with ⟨A, hA, hEA⟩
    exact ⟨⟨⟨A, hA⟩, ⟨E, hEA⟩⟩, rfl⟩
  have h1 : #(S.splitFamilyBy p i j ℋ 𝒢) ≤ #𝒢 * (1 + #ℋ + #ℋ + 1) := by
    calc #(S.splitFamilyBy p i j ℋ 𝒢)
        ≤ #(Σ A : ↥𝒢, ↥(S.splitSetBy p i j ℋ A.1)) := Cardinal.mk_le_of_surjective hg_surj
      _ = Cardinal.sum fun A : ↥𝒢 ↦ #(S.splitSetBy p i j ℋ A.1) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum fun _A : ↥𝒢 ↦ (1 + #ℋ + #ℋ + 1) :=
          Cardinal.sum_le_sum _ _ fun A ↦ S.splitSetBy_card_le p i j ℋ A.1
      _ = #𝒢 * (1 + #ℋ + #ℋ + 1) := by simp
  calc Cardinal.lift.{v} #(S.splitFamilyBy p i j ℋ 𝒢)
      ≤ Cardinal.lift.{v} (#𝒢 * (1 + #ℋ + #ℋ + 1)) := Cardinal.lift_le.mpr h1
    _ = Cardinal.lift.{v} #𝒢 *
          (1 + Cardinal.lift.{v} #ℋ + Cardinal.lift.{v} #ℋ + 1) := by
        simp only [Cardinal.lift_mul, Cardinal.lift_add, Cardinal.lift_one]

private lemma splitFamilyBy_isUnion (p i : ℕ) (j : Fin (n + 1)) (ℋ 𝒢 : Set (Set X)) :
    ∀ E ∈ S.splitFamilyBy p i j ℋ 𝒢, ∃ 𝒮 ⊆ S.ℱX i j, E = ⋃₀ 𝒮 := by
  intro E hE
  rcases mem_iUnion₂.mp hE with ⟨A, _, hEA⟩
  obtain ⟨𝒮, h𝒮, rfl⟩ := S.splitSetBy_isUnion p i j ℋ A hEA
  exact ⟨𝒮, fun F hF ↦ (h𝒮 hF).1, rfl⟩

private lemma splitFamilyBy_refines (p i : ℕ) (j : Fin (n + 1)) (ℋ 𝒢 : Set (Set X)) :
    Metric.CoverRefines (S.splitFamilyBy p i j ℋ 𝒢) 𝒢 := by
  intro E hE
  rcases mem_iUnion₂.mp hE with ⟨A, hA, hEA⟩
  obtain ⟨𝒮, h𝒮, rfl⟩ := S.splitSetBy_isUnion p i j ℋ A hEA
  refine ⟨A, hA, fun x hx ↦ ?_⟩
  rcases mem_sUnion.mp hx with ⟨F, hF, hxF⟩
  exact (h𝒮 hF).2 hxF

private lemma splitFamilyBy_pairwiseDisjoint (p i : ℕ) (j : Fin (n + 1))
    {ℋ 𝒢 : Set (Set X)} (h𝒢_pw : 𝒢.Pairwise Disjoint)
    (hℋ_disj : Metric.IsScaleDisjointFamily (S.r (i + 1)) ℋ) :
    (S.splitFamilyBy p i j ℋ 𝒢).Pairwise Disjoint := by
  intro E₁ hE₁ E₂ hE₂ hne
  rcases mem_iUnion₂.mp hE₁ with ⟨A₁, hA₁, hE₁A⟩
  rcases mem_iUnion₂.mp hE₂ with ⟨A₂, hA₂, hE₂A⟩
  by_cases hA12 : A₁ = A₂
  · subst hA12
    exact S.splitSetBy_pairwiseDisjoint p i j hℋ_disj A₁ hE₁A hE₂A hne
  · obtain ⟨𝒮₁, h𝒮₁, rfl⟩ := S.splitSetBy_isUnion p i j ℋ A₁ hE₁A
    obtain ⟨𝒮₂, h𝒮₂, rfl⟩ := S.splitSetBy_isUnion p i j ℋ A₂ hE₂A
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_sUnion.mp hx₁ with ⟨F₁, hF₁, hxF₁⟩
    rcases mem_sUnion.mp hx₂ with ⟨F₂, hF₂, hxF₂⟩
    exact Set.disjoint_left.mp (h𝒢_pw hA₁ hA₂ hA12)
      ((h𝒮₁ hF₁).2 hxF₁) ((h𝒮₂ hF₂).2 hxF₂)

private lemma splitFamilyBy_covers (p i : ℕ) (j : Fin (n + 1)) (ℋ 𝒢 : Set (Set X))
    (h𝒢 : ∀ F ∈ S.ℱX i j, ∃ A ∈ 𝒢, F ⊆ A) :
    ∀ F ∈ S.ℱX i j, ∃ E ∈ S.splitFamilyBy p i j ℋ 𝒢, F ⊆ E := by
  intro F hF
  obtain ⟨A, hA, hFA⟩ := h𝒢 F hF
  obtain ⟨E, hEA, hFE⟩ := S.splitSetBy_covers p i j ℋ A hF hFA
  exact ⟨E, mem_iUnion₂.mpr ⟨A, hA, hEA⟩, hFE⟩

private lemma splitFamilyBy_ball_eq (p i : ℕ) (j : Fin (n + 1)) (ℋ 𝒢 : Set (Set X))
    (h𝒢 : ∀ A ∈ 𝒢, ∃ 𝒮 ⊆ S.ℱX i j, A = ⋃₀ 𝒮) :
    let B := Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))
    ∀ A ∈ 𝒢, (A ∩ B).Nonempty →
      ∃ E ∈ S.splitFamilyBy p i j ℋ 𝒢, E ∩ B = A ∩ B := by
  intro B A hA hAB
  obtain ⟨E, hEA, hEB⟩ := S.splitSetBy_ball_eq p i j ℋ (h𝒢 A hA) hAB
  exact ⟨E, mem_iUnion₂.mpr ⟨A, hA, hEA⟩, hEB⟩

private inductive SplitBranch (S : FactorizationSetup f n) (p i : ℕ) (ℋ : Set (Set X))
    (F_x E_mid : Set X) : Prop
  | ball :
      (Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i)) ∩ F_x).Nonempty →
      E_mid ⊆ Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i) + S.R i) →
      SplitBranch S p i ℋ F_x E_mid
  | sub : (∃ H ∈ ℋ, E_mid ⊆ H) → SplitBranch S p i ℋ F_x E_mid
  | close :
      (∃ H ∈ ℋ, (∀ H' ∈ ℋ, ¬ F_x ⊆ H') ∧ IsRClose E_mid H (S.r (i + 1) / 10)) →
      SplitBranch S p i ℋ F_x E_mid
  | rem : (∀ H ∈ ℋ, ¬ F_x ⊆ H ∧ ¬ IsRClose F_x H (S.r (i + 1) / 10)) →
      SplitBranch S p i ℋ F_x E_mid

private lemma splitSetBy_mem_branch (p i : ℕ) (j : Fin (n + 1)) (ℋ : Set (Set X))
    {A E : Set X} (hE : E ∈ S.splitSetBy p i j ℋ A) {x : X} (hxE : x ∈ E) :
    ∃ F_x ∈ S.ℱX i j, x ∈ F_x ∧ F_x ⊆ E ∧ SplitBranch S p i ℋ F_x E := by
  let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
  let δ : ℝ := S.r (i + 1) / 10
  let 𝒜 : Set (Set X) := {F ∈ S.ℱX i j | F ⊆ A}
  let 𝒜₁ : Set (Set X) := {F ∈ 𝒜 | (Metric.closedBall S.b ρ ∩ F).Nonempty}
  let 𝒜₂ : Set X → Set (Set X) := fun H ↦ {F ∈ 𝒜 \ 𝒜₁ | F ⊆ H}
  let 𝒜₃ : Set X → Set (Set X) := fun H ↦
    {F ∈ 𝒜 \ 𝒜₁ | (∀ H' ∈ ℋ, ¬ F ⊆ H') ∧ IsRClose F H δ}
  let 𝒜₄ : Set (Set X) := {F ∈ 𝒜 \ 𝒜₁ | ∀ H ∈ ℋ, ¬ F ⊆ H ∧ ¬ IsRClose F H δ}
  rw [FactorizationSetup.splitSetBy_def] at hE
  rcases hE with ((h1 | ⟨H, rfl⟩) | ⟨H, rfl⟩) | h4
  · rw [mem_singleton_iff] at h1; subst h1
    rcases mem_sUnion.mp hxE with ⟨F_x, hFx, hxFx⟩
    refine ⟨F_x, hFx.1.1, hxFx, subset_sUnion_of_mem hFx, SplitBranch.ball hFx.2 ?_⟩
    rintro z hz
    rcases mem_sUnion.mp hz with ⟨F, hF, hzF⟩
    obtain ⟨w, hwB, hwF⟩ := hF.2
    rw [Metric.mem_closedBall] at hwB ⊢
    have hzw : dist z w ≤ S.R i :=
      (Metric.isBoundedCover_def _ _).mp (S.hW.isBoundedCover i j) F hF.1.1 z hzF w hwF
    linarith [dist_triangle z w S.b]
  · rcases mem_sUnion.mp hxE with ⟨F_x, hFx, hxFx⟩
    exact ⟨F_x, hFx.1.1.1, hxFx, subset_sUnion_of_mem hFx,
      SplitBranch.sub ⟨H.1, H.2, sUnion_subset fun _ hF ↦ hF.2⟩⟩
  · rcases mem_sUnion.mp hxE with ⟨F_x, hFx, hxFx⟩
    refine ⟨F_x, hFx.1.1.1, hxFx, subset_sUnion_of_mem hFx,
      SplitBranch.close ⟨H.1, H.2, hFx.2.1, fun z hz ↦ ?_⟩⟩
    rcases mem_sUnion.mp hz with ⟨F, hF, hzF⟩
    exact hF.2.2 hzF
  · rw [mem_singleton_iff] at h4; subst h4
    rcases mem_sUnion.mp hxE with ⟨F_x, hFx, hxFx⟩
    exact ⟨F_x, hFx.1.1.1, hxFx, subset_sUnion_of_mem hFx, SplitBranch.rem hFx.2⟩

private noncomputable def splitStepRec (p i : ℕ) (𝒢₀ : Set (Set X))
    (ℋ_next : Fin (n + 1) → Set (Set X)) (j : Fin (n + 1)) (k : ℕ) : Set (Set X) :=
  Nat.rec 𝒢₀ (fun m acc ↦
    if hm : m < n + 1 then S.splitFamilyBy p i j (ℋ_next ⟨m, hm⟩) acc else acc) k

private lemma foldl_splitFamilyBy_eq (p i : ℕ) (𝒢₀ : Set (Set X))
    (ℋ_next : Fin (n + 1) → Set (Set X)) (j : Fin (n + 1)) (k : ℕ) (hk : k ≤ n + 1) :
    Fin.foldl k (fun acc (s : Fin k) ↦
      S.splitFamilyBy p i j (ℋ_next ⟨s.1, Nat.lt_of_lt_of_le s.2 hk⟩) acc) 𝒢₀ =
    splitStepRec S p i 𝒢₀ ℋ_next j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hk)]
    have hstep_succ : splitStepRec S p i 𝒢₀ ℋ_next j (k + 1) =
        if hm : k < n + 1 then S.splitFamilyBy p i j (ℋ_next ⟨k, hm⟩)
          (splitStepRec S p i 𝒢₀ ℋ_next j k)
        else splitStepRec S p i 𝒢₀ ℋ_next j k := rfl
    rw [hstep_succ]
    split_ifs with hm
    · rfl
    · exact False.elim (hm (Nat.lt_of_succ_le hk))

private lemma splitStep_mem_branch (p i : ℕ) (𝒢_prev : Fin (n + 1) → Set (Set X))
    (ℋ_next : Fin (n + 1) → Set (Set X)) (j : Fin (n + 1))
    (h𝒢_union : ∀ A ∈ 𝒢_prev j, ∃ 𝒮 ⊆ S.ℱX i j, A = ⋃₀ 𝒮)
    {E : Set X} (hE : E ∈ S.splitStep p i 𝒢_prev ℋ_next j) {x : X} (hxE : x ∈ E)
    (t : Fin (n + 1)) :
    ∃ F_x ∈ S.ℱX i j, x ∈ F_x ∧ F_x ⊆ E ∧ ∃ E_mid : Set X,
      E ⊆ E_mid ∧ SplitBranch S p i (ℋ_next t) F_x E_mid := by
  let step : ℕ → Set (Set X) := splitStepRec S p i (𝒢_prev j) ℋ_next j
  have hE_step : E ∈ step (n + 1) := by
    have h1 := foldl_splitFamilyBy_eq S p i (𝒢_prev j) ℋ_next j (n + 1) le_rfl
    rw [FactorizationSetup.splitStep_def] at hE
    rwa [h1] at hE
  have hstep_union : ∀ k, ∀ U ∈ step k, ∃ 𝒮 ⊆ S.ℱX i j, U = ⋃₀ 𝒮 := by
    intro k
    induction k with
    | zero => exact h𝒢_union
    | succ k ih =>
      have hstep_succ : step (k + 1) =
          if hm : k < n + 1 then S.splitFamilyBy p i j (ℋ_next ⟨k, hm⟩) (step k)
          else step k := rfl
      rw [hstep_succ]
      split_ifs with hk
      · exact splitFamilyBy_isUnion S p i j (ℋ_next ⟨k, hk⟩) (step k)
      · exact ih
  have hex_up : ∀ k, t.1 + 1 ≤ k → ∀ U ∈ step k, x ∈ U →
      ∃ F_x ∈ S.ℱX i j, x ∈ F_x ∧ F_x ⊆ U ∧ ∃ E_mid : Set X,
        U ⊆ E_mid ∧ SplitBranch S p i (ℋ_next t) F_x E_mid := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro U hU hxU
      have hstep_succ : step (t.1 + 1) =
          if hm : t.1 < n + 1 then S.splitFamilyBy p i j (ℋ_next ⟨t.1, hm⟩) (step t.1)
          else step t.1 := rfl
      rw [hstep_succ] at hU
      split_ifs at hU with hm
      · rcases mem_iUnion₂.mp hU with ⟨A, _, hUA⟩
        obtain ⟨F_x, hFx, hxFx, hFxU, hbr⟩ := splitSetBy_mem_branch S p i j (ℋ_next t) hUA hxU
        exact ⟨F_x, hFx, hxFx, hFxU, U, subset_rfl, hbr⟩
      · exact False.elim (hm t.2)
    | succ k hle ih =>
      intro U hU hxU
      have hstep_succ : step (k + 1) =
          if hm : k < n + 1 then S.splitFamilyBy p i j (ℋ_next ⟨k, hm⟩) (step k)
          else step k := rfl
      rw [hstep_succ] at hU
      split_ifs at hU with hk
      · obtain ⟨V, hV, hUV⟩ := (splitFamilyBy_refines S p i j (ℋ_next ⟨k, hk⟩) (step k)) U hU
        obtain ⟨F_x, hFx, hxFx, _, E_mid, hVE, hbr⟩ := ih V hV (hUV hxU)
        obtain ⟨𝒮, h𝒮, rfl⟩ := hstep_union (k + 1) U
          (by rw [hstep_succ]; split_ifs; exact hU)
        rcases mem_sUnion.mp hxU with ⟨F_x', hFx', hxFx'⟩
        refine ⟨F_x', h𝒮 hFx', hxFx', subset_sUnion_of_mem hFx', E_mid, hUV.trans hVE, ?_⟩
        have hF_eq : F_x = F_x' := by
          by_contra hne
          have hgt := (Metric.isScaleDisjointFamily_iff.mp (S.hW.isScaleDisjointFamily i j))
            hFx (h𝒮 hFx') hne x hxFx x hxFx'
          rw [dist_self] at hgt
          exact (S.hW.r_pos i).not_gt hgt
        rwa [← hF_eq]
      · exact ih U hU hxU
  exact hex_up (n + 1) (Nat.succ_le_of_lt t.2) E hE_step hxE

end SplitFamilyInvariants

section DaggerConditions

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {n : ℕ} (S : FactorizationSetup f n)

/-- Condition `(†1)` at `(p, i)`: `#(S.Fp p i j) ≤ w(Y)` (with universe lifts). -/
def Dagger1 (p i : ℕ) : Prop :=
  ∀ j : Fin (n + 1),
    Cardinal.lift.{v} #(S.Fp p i j) ≤ Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y)

/-- Condition `(†2)` at `(p, i)`: pairwise disjointness, union representation from `S.ℱX i j`,
and covering of `S.ℱX i j`. -/
structure Dagger2 (p i : ℕ) : Prop where
  pairwiseDisjoint : ∀ j : Fin (n + 1), (S.Fp p i j).Pairwise Disjoint
  isUnion : ∀ j : Fin (n + 1), ∀ E ∈ S.Fp p i j, ∃ 𝒮 ⊆ S.ℱX i j, E = ⋃₀ 𝒮
  covers : ∀ j : Fin (n + 1), ∀ F ∈ S.ℱX i j, ∃ E ∈ S.Fp p i j, F ⊆ E

/-- Condition `(†3)` at `(p, i)`: `S.Fp (p + 1) i j` refines `S.Fp p i j` and agrees with it on
`Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))`. -/
structure Dagger3 (p i : ℕ) : Prop where
  refines : ∀ j : Fin (n + 1), Metric.CoverRefines (S.Fp (p + 1) i j) (S.Fp p i j)
  ball_eq : ∀ j : Fin (n + 1), ∀ A ∈ S.Fp p i j,
    (A ∩ Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))).Nonempty →
      ∃ E ∈ S.Fp (p + 1) i j,
        E ∩ Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i)) =
          A ∩ Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))

/-- Condition `(†4)` at `(p, i)`: `starCover (⋃ j, S.Fp (p + 1) i j)` refines
`⋃ j, S.Fp p (i + 1) j`. -/
def Dagger4 (p i : ℕ) : Prop :=
  Metric.CoverRefines (starCover (⋃ j, S.Fp (p + 1) i j)) (⋃ j, S.Fp p (i + 1) j)

/-- Condition `(†5)` at `(p, i)`: distinct elements of `S.Fp p (i + 1) j` are separated by
`⋃ k, S.Fp (p + 1) i k`. -/
def Dagger5 (p i : ℕ) : Prop :=
  ∀ j : Fin (n + 1), (S.Fp p (i + 1) j).Pairwise (Separates (⋃ k, S.Fp (p + 1) i k))

private lemma dagger2_hasLebesgueNumberGE (p i : ℕ) (h2 : Dagger2 S p i) :
    Metric.HasLebesgueNumberGE (S.r i) (⋃ j, S.Fp p i j) := by
  rw [Metric.hasLebesgueNumberGE_def]
  intro B hBne hB
  obtain ⟨F, hF, hBF⟩ :=
    (Metric.hasLebesgueNumberGE_def _ _).mp (S.hW.hasLebesgueNumberGE i) B hBne hB
  rcases mem_iUnion.mp hF with ⟨j, hFj⟩
  obtain ⟨E, hEj, hFE⟩ := h2.covers j F hFj
  exact ⟨E, mem_iUnion.mpr ⟨j, hEj⟩, hBF.trans hFE⟩

private lemma dagger2_isScaleDisjointFamily (p i : ℕ) (h2 : Dagger2 S p i) (j : Fin (n + 1)) :
    Metric.IsScaleDisjointFamily (S.r i) (S.Fp p i j) :=
  isScaleDisjointFamily_of_union_disjoint (S.hW.isScaleDisjointFamily i j)
    (h2.pairwiseDisjoint j) (h2.isUnion j)

private lemma dagger1_succ (p i : ℕ) (h1_cur : Dagger1 S p i) (h1_next : Dagger1 S p (i + 1)) :
    Dagger1 S (p + 1) i := by
  intro j
  let W : Cardinal.{max u v} := Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y)
  have hW_inf : Cardinal.aleph0 ≤ W := by
    simpa [W] using Cardinal.lift_le.{u}.mpr S.hY_inf
  let step : ℕ → Set (Set X) := splitStepRec S p i (S.Fp p i j) (S.Fp p (i + 1)) j
  have hk_bound : ∀ k, Cardinal.lift.{v} #↥(step k) ≤ W := by
    intro k
    induction k with
    | zero => exact h1_cur j
    | succ k ih =>
      have hstep_succ : step (k + 1) =
          if hm : k < n + 1 then S.splitFamilyBy p i j (S.Fp p (i + 1) ⟨k, hm⟩) (step k)
          else step k := rfl
      rw [hstep_succ]
      split_ifs with hm
      · have hmul := splitFamilyBy_card_le S p i j (S.Fp p (i + 1) ⟨k, hm⟩) (step k)
        have hH : Cardinal.lift.{v} #(S.Fp p (i + 1) ⟨k, hm⟩) ≤ W := h1_next ⟨k, hm⟩
        have hsum : 1 + W + W + 1 ≤ W := by
          have h1 : 1 + W = W := by
            rw [add_comm 1 W]
            exact Cardinal.add_one_of_aleph0_le hW_inf
          have h2 : W + W = W := Cardinal.add_eq_self hW_inf
          have h3 : W + 1 = W := Cardinal.add_one_of_aleph0_le hW_inf
          rw [h1, h2, h3]
        have hprod : W * W = W := Cardinal.mul_eq_self hW_inf
        calc Cardinal.lift.{v} #(S.splitFamilyBy p i j (S.Fp p (i + 1) ⟨k, hm⟩) (step k))
            ≤ Cardinal.lift.{v} #↥(step k) *
                (1 + Cardinal.lift.{v} #(S.Fp p (i + 1) ⟨k, hm⟩) +
                  Cardinal.lift.{v} #(S.Fp p (i + 1) ⟨k, hm⟩) + 1) := hmul
          _ ≤ W * (1 + W + W + 1) :=
              mul_le_mul' ih (add_le_add (add_le_add (add_le_add le_rfl hH) hH) le_rfl)
          _ ≤ W * W := mul_le_mul_of_nonneg_left hsum zero_le
          _ = W := hprod
      · exact ih
  have heq : S.Fp (p + 1) i j = step (n + 1) :=
    foldl_splitFamilyBy_eq S p i (S.Fp p i j) (S.Fp p (i + 1)) j (n + 1) le_rfl
  rw [heq]
  exact hk_bound (n + 1)

private lemma dagger23_succ (p i : ℕ) (h2_cur : Dagger2 S p i) (h2_next : Dagger2 S p (i + 1)) :
    Dagger2 S (p + 1) i ∧ Dagger3 S p i := by
  let B := Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))
  have hstep_all : ∀ j : Fin (n + 1),
      (S.Fp (p + 1) i j).Pairwise Disjoint ∧
      (∀ E ∈ S.Fp (p + 1) i j, ∃ 𝒮 ⊆ S.ℱX i j, E = ⋃₀ 𝒮) ∧
      (∀ F ∈ S.ℱX i j, ∃ E ∈ S.Fp (p + 1) i j, F ⊆ E) ∧
      Metric.CoverRefines (S.Fp (p + 1) i j) (S.Fp p i j) ∧
      (∀ A ∈ S.Fp p i j, (A ∩ B).Nonempty →
        ∃ E ∈ S.Fp (p + 1) i j, E ∩ B = A ∩ B) := by
    intro j
    let step : ℕ → Set (Set X) := splitStepRec S p i (S.Fp p i j) (S.Fp p (i + 1)) j
    have hfold_eq : S.Fp (p + 1) i j = step (n + 1) :=
      foldl_splitFamilyBy_eq S p i (S.Fp p i j) (S.Fp p (i + 1)) j (n + 1) le_rfl
    have hinv : ∀ k,
        (step k).Pairwise Disjoint ∧
        (∀ E ∈ step k, ∃ 𝒮 ⊆ S.ℱX i j, E = ⋃₀ 𝒮) ∧
        (∀ F ∈ S.ℱX i j, ∃ E ∈ step k, F ⊆ E) ∧
        Metric.CoverRefines (step k) (S.Fp p i j) ∧
        (∀ A ∈ S.Fp p i j, (A ∩ B).Nonempty → ∃ E ∈ step k, E ∩ B = A ∩ B) := by
      intro k
      induction k with
      | zero =>
        exact ⟨h2_cur.pairwiseDisjoint j, h2_cur.isUnion j, h2_cur.covers j,
          fun E hE ↦ ⟨E, hE, subset_rfl⟩, fun A hA _ ↦ ⟨A, hA, rfl⟩⟩
      | succ k ih =>
        obtain ⟨hpw, hunion, hcov, href, hball⟩ := ih
        have hstep_succ : step (k + 1) =
            if hm : k < n + 1 then S.splitFamilyBy p i j (S.Fp p (i + 1) ⟨k, hm⟩) (step k)
            else step k := rfl
        rw [hstep_succ]
        split_ifs with hm
        · have hℋ_disj := dagger2_isScaleDisjointFamily S p (i + 1) h2_next ⟨k, hm⟩
          refine ⟨splitFamilyBy_pairwiseDisjoint S p i j hpw hℋ_disj,
            splitFamilyBy_isUnion S p i j _ (step k),
            splitFamilyBy_covers S p i j _ (step k) hcov,
            (splitFamilyBy_refines S p i j _ (step k)).trans href,
            fun A hA hAB ↦ ?_⟩
          obtain ⟨E₀, hE₀, hE₀B⟩ := hball A hA hAB
          have hE₀B_ne : (E₀ ∩ B).Nonempty := hE₀B ▸ hAB
          obtain ⟨E₁, hE₁, hE₁B⟩ := splitFamilyBy_ball_eq S p i j _ (step k) hunion E₀ hE₀ hE₀B_ne
          exact ⟨E₁, hE₁, hE₁B.trans hE₀B⟩
        · exact ⟨hpw, hunion, hcov, href, hball⟩
    have heq : S.Fp (p + 1) i j = step (n + 1) := hfold_eq
    rw [heq]
    exact hinv (n + 1)
  exact ⟨⟨fun j ↦ (hstep_all j).1, fun j ↦ (hstep_all j).2.1, fun j ↦ (hstep_all j).2.2.1⟩,
    ⟨fun j ↦ (hstep_all j).2.2.2.1, fun j ↦ (hstep_all j).2.2.2.2⟩⟩

private lemma dagger45_step (p i : ℕ)
    (h2_cur : Dagger2 S p i) (h2_next : Dagger2 S p (i + 1)) (h3_cur : Dagger3 S p i)
    (hprev : p = 0 ∨ ∃ q, p = q + 1 ∧ Dagger3 S q (i + 1) ∧ Dagger4 S q i ∧ Dagger5 S q i) :
    Dagger4 S p i ∧ Dagger5 S p i := by
  let ρ : ℝ := ((i : ℝ) + 1) * S.r (p + i)
  let δ : ℝ := S.r (i + 1) / 10
  have hℋ_disj : ∀ t : Fin (n + 1), Metric.IsScaleDisjointFamily (S.r (i + 1)) (S.Fp p (i + 1) t) :=
    fun t ↦ dagger2_isScaleDisjointFamily S p (i + 1) h2_next t
  have h_close_unique : ∀ (t : Fin (n + 1)) {E_mid F H : Set X},
      F ∈ S.Fp p (i + 1) t → H ∈ S.Fp p (i + 1) t →
      (E_mid ∩ F).Nonempty → IsRClose E_mid H δ → H = F ∧ IsRClose E_mid F δ := by
    intro t E_mid F H hF hH ⟨y, hyE, hyF⟩ hclose
    obtain ⟨h, hhH, hyh⟩ := hclose hyE
    have hHF : H = F := by
      by_contra hne
      have hgt := (Metric.isScaleDisjointFamily_iff.mp (hℋ_disj t)) hH hF hne h hhH y hyF
      rw [dist_comm] at hgt
      have hr_pos := S.hW.r_pos (i + 1)
      dsimp only [δ] at hyh
      linarith
    exact ⟨hHF, hHF ▸ hclose⟩
  have h_close_no_other : ∀ (t : Fin (n + 1)) {E F F' : Set X},
      F ∈ S.Fp p (i + 1) t → F' ∈ S.Fp p (i + 1) t →
      IsRClose E F δ → (E ∩ F').Nonempty → F' = F := by
    intro t E F F' hF hF' hclose ⟨z, hzE, hzF'⟩
    obtain ⟨h, hhF, hzh⟩ := hclose hzE
    by_contra hne
    have hgt := (Metric.isScaleDisjointFamily_iff.mp (hℋ_disj t)) hF' hF hne z hzF' h hhF
    have hr_pos := S.hW.r_pos (i + 1)
    dsimp only [δ] at hzh
    linarith
  have h_isRClose_of_mem : ∀ {F_x F : Set X}, F_x ∈ ⋃ j, S.ℱX i j → (F_x ∩ F).Nonempty →
      IsRClose F_x F δ := by
    intro F_x F hFx ⟨w, hwFx, hwF⟩ z hzFx
    rcases mem_iUnion.mp hFx with ⟨j, hFxj⟩
    have hzw : dist z w ≤ S.R i :=
      (Metric.isBoundedCover_def _ _).mp (S.hW.isBoundedCover i j) F_x hFxj z hzFx w hwFx
    have hR : 0 < S.R i := S.hW.R_pos i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hstep : (100 * ((i : ℝ) + 1) + 1) * S.R i < S.r (i + 1) := S.hW.step_lt i
    have h10 : (10 : ℝ) * S.R i ≤ (100 * ((i : ℝ) + 1) + 1) * S.R i :=
      mul_le_mul_of_nonneg_right (by linarith) hR.le
    refine Metric.mem_thicken.mpr ⟨w, hwF, ?_⟩
    dsimp only [δ]
    linarith
  have h_dagger5_nonball : ∀ (x : X) (t : Fin (n + 1)) {E F F' : Set X},
      E ∈ ⋃ j, S.Fp (p + 1) i j → x ∈ E →
      F ∈ S.Fp p (i + 1) t → x ∈ F →
      F' ∈ S.Fp p (i + 1) t → (E ∩ F').Nonempty →
      ¬ (Metric.closedBall S.b ρ ∩ starSet {x} (⋃ k, S.ℱX i k)).Nonempty →
      F' = F := by
    intro x t E F F' hE hxE hF hxF hF' hEF' hnoBall
    rcases mem_iUnion.mp hE with ⟨j, hEj⟩
    obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
      splitStep_mem_branch S p i (S.Fp p i) (S.Fp p (i + 1)) j (h2_cur.isUnion j) hEj hxE t
    have hFx_star : F_x ⊆ starSet {x} (⋃ k, S.ℱX i k) :=
      fun z hz ↦ mem_starSet_singleton_iff.mpr
        (Or.inr ⟨F_x, mem_iUnion.mpr ⟨j, hFx⟩, hxFx, hz⟩)
    cases hbr with
    | ball hball _ =>
      obtain ⟨w, hwB, hwFx⟩ := hball
      exact (hnoBall ⟨w, hwB, hFx_star hwFx⟩).elim
    | sub hsub =>
      obtain ⟨H, hHt, hEH⟩ := hsub
      have hHF : H = F := by
        by_contra hne
        exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hHt hF hne)
          (hEH (hEMid hxE)) hxF
      obtain ⟨z, hzE, hzF'⟩ := hEF'
      by_contra hne
      exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF hF' (Ne.symm hne))
        (hHF ▸ hEH (hEMid hzE)) hzF'
    | close hclose =>
      obtain ⟨H, hHt, _, hEMidH⟩ := hclose
      obtain ⟨_, hEMidF⟩ := h_close_unique t hF hHt ⟨x, hEMid hxE, hxF⟩ hEMidH
      obtain ⟨z, hzE, hzF'⟩ := hEF'
      exact h_close_no_other t hF hF' hEMidF ⟨z, hEMid hzE, hzF'⟩
    | rem hrem =>
      exact ((hrem F hF).2
        (h_isRClose_of_mem (mem_iUnion.mpr ⟨j, hFx⟩) ⟨x, hxFx, hxF⟩)).elim
  have h_dagger4_nonball_of_sub : ∀ (x : X) (F : Set X) (t : Fin (n + 1)),
      F ∈ S.Fp p (i + 1) t →
      starSet {x} (⋃ k, S.ℱX i k) ⊆ F →
      ¬ (Metric.closedBall S.b ρ ∩ starSet {x} (⋃ k, S.ℱX i k)).Nonempty →
      starSet {x} (⋃ j, S.Fp (p + 1) i j) ⊆ F := by
    intro x F t hFt hstarF hnoBall y hy
    rcases mem_starSet_singleton_iff.mp hy with rfl | ⟨E, hE, hxE, hyE⟩
    · exact hstarF (subset_starSet {y} _ (mem_singleton y))
    · rcases mem_iUnion.mp hE with ⟨j, hEj⟩
      obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
        splitStep_mem_branch S p i (S.Fp p i) (S.Fp p (i + 1)) j (h2_cur.isUnion j) hEj hxE t
      have hFx_star : F_x ⊆ starSet {x} (⋃ k, S.ℱX i k) :=
        fun z hz ↦ mem_starSet_singleton_iff.mpr
          (Or.inr ⟨F_x, mem_iUnion.mpr ⟨j, hFx⟩, hxFx, hz⟩)
      cases hbr with
      | ball hball _ =>
        obtain ⟨w, hwB, hwFx⟩ := hball
        exact (hnoBall ⟨w, hwB, hFx_star hwFx⟩).elim
      | sub hsub =>
        obtain ⟨H, hHt, hEH⟩ := hsub
        have hHF : H = F := by
          by_contra hne
          exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hHt hFt hne)
            (hEH (hEMid hxE)) (hstarF (subset_starSet {x} _ (mem_singleton x)))
        exact hHF ▸ hEH (hEMid hyE)
      | close hclose =>
        obtain ⟨_, _, hnotSub, _⟩ := hclose
        exact (hnotSub F hFt (hFx_star.trans hstarF)).elim
      | rem hrem =>
        exact ((hrem F hFt).1 (hFx_star.trans hstarF)).elim
  have hpoint : ∀ x : X,
      (∃ F ∈ ⋃ j, S.Fp p (i + 1) j, starSet {x} (⋃ j, S.Fp (p + 1) i j) ⊆ F) ∧
      (∀ (t : Fin (n + 1)) {E F F' : Set X},
        E ∈ ⋃ j, S.Fp (p + 1) i j → x ∈ E →
        F ∈ S.Fp p (i + 1) t → x ∈ F →
        F' ∈ S.Fp p (i + 1) t → (E ∩ F').Nonempty → F' = F) := by
    intro x
    by_cases hdisj_ball : Disjoint (starSet {x} (⋃ k, S.ℱX i k)) (Metric.closedBall S.b ρ)
    · have hnoBall_star :
          ¬ (Metric.closedBall S.b ρ ∩ starSet {x} (⋃ k, S.ℱX i k)).Nonempty := by
        rintro ⟨w, hwB, hwS⟩
        exact Set.disjoint_left.mp hdisj_ball hwS hwB
      obtain ⟨F, hF, hstarF⟩ :=
        (Metric.hasLebesgueNumberGE_def _ _).mp (dagger2_hasLebesgueNumberGE S p (i + 1) h2_next)
          (starSet {x} (⋃ k, S.ℱX i k))
          ⟨x, subset_starSet {x} _ (mem_singleton x)⟩
          (starSet_ℱX_diam_lt S i x)
      rcases mem_iUnion.mp hF with ⟨t₀, hFt₀⟩
      refine ⟨⟨F, hF, h_dagger4_nonball_of_sub x F t₀ hFt₀ hstarF hnoBall_star⟩, ?_⟩
      intro t E F₁ F₂ hE hxE hF₁ hxF₁ hF₂ hEF₂
      exact h_dagger5_nonball x t hE hxE hF₁ hxF₁ hF₂ hEF₂ hnoBall_star
    · have hstar_sub_ball :
          starSet {x} (⋃ k, S.ℱX i k) ⊆ Metric.closedBall S.b (ρ + 2 * S.R i) :=
        starSet_ℱX_subset_ball_of_not_disjoint S i x hdisj_ball
      have hx_star : x ∈ starSet {x} (⋃ k, S.ℱX i k) :=
        subset_starSet {x} _ (mem_singleton x)
      rcases hprev with rfl | ⟨q, rfl, h3_q_next, h4_q, h5_q⟩
      · -- Case 2: `p = 0` and `starSet {x} ℱX_i` meets `closedBall S.b ρ`
        let B' := Metric.closedBall S.b (ρ + 2 * S.R i)
        have hB'_diam : ∀ a ∈ B', ∀ b ∈ B', dist a b ≤ S.r (i + 1) := by
          intro a ha b hb
          rw [Metric.mem_closedBall] at ha hb
          have htri : dist a b ≤ dist a S.b + dist S.b b := dist_triangle a S.b b
          rw [dist_comm S.b b] at htri
          have hlt := two_mul_base_ball_lt_r_succ_div_ten S i
          have hr_pos := S.hW.r_pos (i + 1)
          have hρ0 : ρ = ((i : ℝ) + 1) * S.r i := by simp [ρ]
          linarith
        obtain ⟨F, hF, hB'F⟩ :=
          (Metric.hasLebesgueNumberGE_def _ _).mp (dagger2_hasLebesgueNumberGE S 0 (i + 1) h2_next)
            B' ⟨x, hstar_sub_ball hx_star⟩ hB'_diam
        rcases mem_iUnion.mp hF with ⟨t₀, hFt₀⟩
        have hstarF : starSet {x} (⋃ k, S.ℱX i k) ⊆ F := hstar_sub_ball.trans hB'F
        refine ⟨⟨F, hF, fun y hy ↦ ?_⟩, ?_⟩
        · rcases mem_starSet_singleton_iff.mp hy with rfl | ⟨E, hE, hxE, hyE⟩
          · exact hstarF hx_star
          · rcases mem_iUnion.mp hE with ⟨j, hEj⟩
            obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
              splitStep_mem_branch S 0 i (S.Fp 0 i) (S.Fp 0 (i + 1)) j (h2_cur.isUnion j) hEj hxE t₀
            have hFx_star : F_x ⊆ starSet {x} (⋃ k, S.ℱX i k) :=
              fun z hz ↦ mem_starSet_singleton_iff.mpr
                (Or.inr ⟨F_x, mem_iUnion.mpr ⟨j, hFx⟩, hxFx, hz⟩)
            cases hbr with
            | ball _ hball_sub =>
              refine hB'F (Metric.mem_closedBall.mpr ?_)
              have hz := Metric.mem_closedBall.mp (hball_sub (hEMid hyE))
              have hR : 0 < S.R i := S.hW.R_pos i
              linarith
            | sub hsub =>
              obtain ⟨H, hHt, hEH⟩ := hsub
              have hHF : H = F := by
                by_contra hne
                exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t₀ hHt hFt₀ hne)
                  (hEH (hEMid hxE)) (hstarF hx_star)
              exact hHF ▸ hEH (hEMid hyE)
            | close hclose =>
              obtain ⟨_, _, hnotSub, _⟩ := hclose
              exact (hnotSub F hFt₀ (hFx_star.trans hstarF)).elim
            | rem hrem =>
              exact ((hrem F hFt₀).1 (hFx_star.trans hstarF)).elim
        · intro t E F₁ F₂ hE hxE hF₁ hxF₁ hF₂ hEF₂
          rcases mem_iUnion.mp hE with ⟨j, hEj⟩
          obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
            splitStep_mem_branch S 0 i (S.Fp 0 i) (S.Fp 0 (i + 1)) j (h2_cur.isUnion j) hEj hxE t
          cases hbr with
          | ball _ hball_sub =>
            refine h_close_no_other t hF₁ hF₂
              (fun z hzE ↦ Metric.mem_thicken.mpr ⟨x, hxF₁, ?_⟩) hEF₂
            have hzb := Metric.mem_closedBall.mp (hball_sub (hEMid hzE))
            have hxb := Metric.mem_closedBall.mp (hball_sub (hEMid hxE))
            have htri : dist z x ≤ dist z S.b + dist S.b x := dist_triangle z S.b x
            rw [dist_comm S.b x] at htri
            have hR : 0 < S.R i := S.hW.R_pos i
            have hlt := two_mul_base_ball_lt_r_succ_div_ten S i
            have hρ0 : ρ = ((i : ℝ) + 1) * S.r i := by simp [ρ]
            dsimp only [δ]
            linarith
          | sub hsub =>
            obtain ⟨H, hHt, hEH⟩ := hsub
            have hHF : H = F₁ := by
              by_contra hne
              exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hHt hF₁ hne)
                (hEH (hEMid hxE)) hxF₁
            obtain ⟨z, hzE, hzF₂⟩ := hEF₂
            by_contra hne
            exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF₁ hF₂ (Ne.symm hne))
              (hHF ▸ hEH (hEMid hzE)) hzF₂
          | close hclose =>
            obtain ⟨H, hHt, _, hEMidH⟩ := hclose
            obtain ⟨_, hEMidF₁⟩ := h_close_unique t hF₁ hHt ⟨x, hEMid hxE, hxF₁⟩ hEMidH
            obtain ⟨z, hzE, hzF₂⟩ := hEF₂
            exact h_close_no_other t hF₁ hF₂ hEMidF₁ ⟨z, hEMid hzE, hzF₂⟩
          | rem hrem =>
            exact ((hrem F₁ hF₁).2
              (h_isRClose_of_mem (mem_iUnion.mpr ⟨j, hFx⟩) ⟨x, hxFx, hxF₁⟩)).elim
      · -- Case 3: `p = q + 1` and `starSet {x} ℱX_i` meets `closedBall S.b ρ`
        let B_next := Metric.closedBall S.b ((((i + 1 : ℕ) : ℝ) + 1) * S.r (q + (i + 1)))
        have hrad_le : ρ + 2 * S.R i ≤ (((i + 1 : ℕ) : ℝ) + 1) * S.r (q + (i + 1)) := by
          have h2R : 2 * S.R i ≤ S.r (q + (i + 1)) :=
            le_trans (S.hW.two_mul_R_lt_r_succ i).le (S.hW.r_strictMono.monotone (by omega))
          have hρq : ρ = ((i : ℝ) + 1) * S.r (q + (i + 1)) := by
            dsimp only [ρ]; congr 2; omega
          have hcast : (((i + 1 : ℕ) : ℝ) + 1) * S.r (q + (i + 1)) =
              ((i : ℝ) + 1) * S.r (q + (i + 1)) + S.r (q + (i + 1)) := by push_cast; ring
          linarith
        have hball_sub_next : Metric.closedBall S.b (ρ + S.R i) ⊆ B_next := by
          intro z hz
          rw [Metric.mem_closedBall] at hz ⊢
          have hR : 0 < S.R i := S.hW.R_pos i
          linarith
        have hstar_sub_Bnext : starSet {x} (⋃ k, S.ℱX i k) ⊆ B_next := by
          intro z hz
          have hz' := Metric.mem_closedBall.mp (hstar_sub_ball hz)
          exact Metric.mem_closedBall.mpr (hz'.trans hrad_le)
        have hstar_sub_Fp : starSet {x} (⋃ k, S.ℱX i k) ⊆ starSet {x} (⋃ j, S.Fp (q + 1) i j) := by
          intro z hz
          rcases mem_starSet_singleton_iff.mp hz with rfl | ⟨G, hG, hxG, hzG⟩
          · exact subset_starSet {z} _ (mem_singleton z)
          · rcases mem_iUnion.mp hG with ⟨k, hGk⟩
            obtain ⟨A, hAk, hGA⟩ := h2_cur.covers k G hGk
            exact mem_starSet_singleton_iff.mpr
              (Or.inr ⟨A, mem_iUnion.mpr ⟨k, hAk⟩, hGA hxG, hGA hzG⟩)
        obtain ⟨F₀, hF₀, hstarF₀⟩ := (Metric.coverRefines_def _ _).mp (h4_q)
          (starSet {x} (⋃ j, S.Fp (q + 1) i j)) (mem_range_self x)
        rcases mem_iUnion.mp hF₀ with ⟨t₀, hF₀t₀⟩
        obtain ⟨F, hFt₀, hFB_eq⟩ := h3_q_next.ball_eq t₀ F₀ hF₀t₀
          ⟨x, hstarF₀ (hstar_sub_Fp hx_star), hstar_sub_Bnext hx_star⟩
        have hstarF : starSet {x} (⋃ k, S.ℱX i k) ⊆ F := by
          intro z hz
          have hmem : z ∈ F₀ ∩ B_next := ⟨hstarF₀ (hstar_sub_Fp hz), hstar_sub_Bnext hz⟩
          rw [← hFB_eq] at hmem
          exact hmem.1
        refine ⟨⟨F, mem_iUnion.mpr ⟨t₀, hFt₀⟩, fun y hy ↦ ?_⟩, ?_⟩
        · rcases mem_starSet_singleton_iff.mp hy with rfl | ⟨E, hE, hxE, hyE⟩
          · exact hstarF hx_star
          · rcases mem_iUnion.mp hE with ⟨j, hEj⟩
            obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
              splitStep_mem_branch S (q + 1) i (S.Fp (q + 1) i) (S.Fp (q + 1) (i + 1)) j
                (h2_cur.isUnion j) hEj hxE t₀
            have hFx_star : F_x ⊆ starSet {x} (⋃ k, S.ℱX i k) :=
              fun z hz ↦ mem_starSet_singleton_iff.mpr
                (Or.inr ⟨F_x, mem_iUnion.mpr ⟨j, hFx⟩, hxFx, hz⟩)
            cases hbr with
            | ball _ hball_sub =>
              obtain ⟨A, hAj, hEA⟩ := (Metric.coverRefines_def _ _).mp (h3_cur.refines j) E hEj
              have hAF₀ : A ⊆ F₀ :=
                Set.Subset.trans (fun z hzA ↦ mem_starSet_singleton_iff.mpr
                  (Or.inr ⟨A, mem_iUnion.mpr ⟨j, hAj⟩, hEA hxE, hzA⟩)) hstarF₀
              have hy_mem : y ∈ F₀ ∩ B_next :=
                ⟨hAF₀ (hEA hyE), hball_sub_next (hball_sub (hEMid hyE))⟩
              rw [← hFB_eq] at hy_mem
              exact hy_mem.1
            | sub hsub =>
              obtain ⟨H, hHt, hEH⟩ := hsub
              have hHF : H = F := by
                by_contra hne
                exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t₀ hHt hFt₀ hne)
                  (hEH (hEMid hxE)) (hstarF hx_star)
              exact hHF ▸ hEH (hEMid hyE)
            | close hclose =>
              obtain ⟨_, _, hnotSub, _⟩ := hclose
              exact (hnotSub F hFt₀ (hFx_star.trans hstarF)).elim
            | rem hrem =>
              exact ((hrem F hFt₀).1 (hFx_star.trans hstarF)).elim
        · intro t E F₁ F₂ hE hxE hF₁ hxF₁ hF₂ hEF₂
          rcases mem_iUnion.mp hE with ⟨j, hEj⟩
          obtain ⟨F_x, hFx, hxFx, _, E_mid, hEMid, hbr⟩ :=
            splitStep_mem_branch S (q + 1) i (S.Fp (q + 1) i) (S.Fp (q + 1) (i + 1)) j
              (h2_cur.isUnion j) hEj hxE t
          cases hbr with
          | ball _ hball_sub =>
            obtain ⟨A, hAj, hEA⟩ := (Metric.coverRefines_def _ _).mp (h3_cur.refines j) E hEj
            obtain ⟨G₁, hG₁t, hF₁G₁⟩ :=
              (Metric.coverRefines_def _ _).mp (h3_q_next.refines t) F₁ hF₁
            obtain ⟨G₂, hG₂t, hF₂G₂⟩ :=
              (Metric.coverRefines_def _ _).mp (h3_q_next.refines t) F₂ hF₂
            obtain ⟨z, hzE, hzF₂⟩ := hEF₂
            have hG₁₂ : G₁ = G₂ := by
              by_contra hne
              have hsep := h5_q t hG₁t hG₂t hne
              rw [separates_iff, Set.disjoint_left] at hsep
              refine hsep (mem_starSet_iff.mpr (Or.inr ⟨A, mem_iUnion.mpr ⟨j, hAj⟩,
                ⟨x, hF₁G₁ hxF₁, hEA hxE⟩, hEA hzE⟩)) (hF₂G₂ hzF₂)
            subst hG₁₂
            obtain ⟨F₀', hF₀'t, hF₀'B⟩ := h3_q_next.ball_eq t G₁ hG₁t
              ⟨x, hF₁G₁ hxF₁, hstar_sub_Bnext hx_star⟩
            have hxF₀' : x ∈ F₀' := by
              have hmem : x ∈ G₁ ∩ B_next := ⟨hF₁G₁ hxF₁, hstar_sub_Bnext hx_star⟩
              rw [← hF₀'B] at hmem
              exact hmem.1
            have hzF₀' : z ∈ F₀' := by
              have hmem : z ∈ G₁ ∩ B_next :=
                ⟨hF₂G₂ hzF₂, hball_sub_next (hball_sub (hEMid hzE))⟩
              rw [← hF₀'B] at hmem
              exact hmem.1
            have hF₁_eq : F₁ = F₀' := by
              by_contra hne
              exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF₁ hF₀'t hne) hxF₁ hxF₀'
            have hF₂_eq : F₂ = F₀' := by
              by_contra hne
              exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF₂ hF₀'t hne) hzF₂ hzF₀'
            exact hF₂_eq.trans hF₁_eq.symm
          | sub hsub =>
            obtain ⟨H, hHt, hEH⟩ := hsub
            have hHF : H = F₁ := by
              by_contra hne
              exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hHt hF₁ hne)
                (hEH (hEMid hxE)) hxF₁
            obtain ⟨z, hzE, hzF₂⟩ := hEF₂
            by_contra hne
            exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF₁ hF₂ (Ne.symm hne))
              (hHF ▸ hEH (hEMid hzE)) hzF₂
          | close hclose =>
            obtain ⟨H, hHt, _, hEMidH⟩ := hclose
            obtain ⟨_, hEMidF₁⟩ := h_close_unique t hF₁ hHt ⟨x, hEMid hxE, hxF₁⟩ hEMidH
            obtain ⟨z, hzE, hzF₂⟩ := hEF₂
            exact h_close_no_other t hF₁ hF₂ hEMidF₁ ⟨z, hEMid hzE, hzF₂⟩
          | rem hrem =>
            exact ((hrem F₁ hF₁).2
              (h_isRClose_of_mem (mem_iUnion.mpr ⟨j, hFx⟩) ⟨x, hxFx, hxF₁⟩)).elim
  refine ⟨?_, ?_⟩
  · intro U hU
    rcases mem_starCover_iff.mp hU with ⟨x, rfl⟩
    exact (hpoint x).1
  · intro t F₁ hF₁ F₂ hF₂ hne
    rw [separates_iff, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_starSet_iff.mp hz₁ with hz₁F₁ | ⟨E, hE, ⟨x, hxF₁, hxE⟩, hzE⟩
    · exact Set.disjoint_left.mp (h2_next.pairwiseDisjoint t hF₁ hF₂ hne) hz₁F₁ hz₂
    · exact hne ((hpoint x).2 t hE hxE hF₁ hxF₁ hF₂ ⟨z, hzE, hz₂⟩).symm

/-- **Claim 4.2**: All five inductive $\dagger$-conditions hold for
`S.Fp p i` for every `p, i : ℕ`. -/
theorem dagger_conditions (p i : ℕ) :
    Dagger1 S p i ∧ Dagger2 S p i ∧ Dagger3 S p i ∧ Dagger4 S p i ∧ Dagger5 S p i := by
  let Level12 : ℕ → Prop := fun m ↦ ∀ a b : ℕ, a + b = m → Dagger1 S a b ∧ Dagger2 S a b
  let Level345 : ℕ → Prop := fun m ↦
    ∀ a b : ℕ, a + b = m → Dagger3 S a b ∧ Dagger4 S a b ∧ Dagger5 S a b
  have h0 : Level12 0 := by
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    exact ⟨fun j ↦ S.hF0_card 0 j,
      ⟨fun j ↦ S.hF0_disj 0 j, fun j ↦ S.hF0_union 0 j, fun j ↦ S.hF0_cov 0 j⟩⟩
  have hstep : ∀ m : ℕ, Level12 m → (∀ k < m, Level345 k) → Level12 (m + 1) ∧ Level345 m := by
    intro m hm hlt
    have hind : ∀ k : ℕ, k ≤ m + 1 →
        (Dagger1 S k (m + 1 - k) ∧ Dagger2 S k (m + 1 - k)) ∧
        (∀ q, k = q + 1 → Dagger3 S q (m + 1 - k) ∧ Dagger4 S q (m + 1 - k) ∧
          Dagger5 S q (m + 1 - k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        exact ⟨⟨fun j ↦ S.hF0_card (m + 1) j,
          ⟨fun j ↦ S.hF0_disj (m + 1) j, fun j ↦ S.hF0_union (m + 1) j,
            fun j ↦ S.hF0_cov (m + 1) j⟩⟩, fun _ h ↦ (Nat.succ_ne_zero _ h.symm).elim⟩
      | succ q ih =>
        intro hq_le
        obtain ⟨⟨h1_q_next, h2_q_next⟩, h345_prev⟩ := ih (Nat.le_of_succ_le hq_le)
        let b := m + 1 - (q + 1)
        have hb_succ : m + 1 - q = b + 1 := by omega
        have hqb : q + b = m := by omega
        rw [hb_succ] at h1_q_next h2_q_next
        obtain ⟨h1_qb, h2_qb⟩ := hm q b hqb
        obtain ⟨h2_succ, h3_qb⟩ := dagger23_succ S q b h2_qb h2_q_next
        have h1_succ := dagger1_succ S q b h1_qb h1_q_next
        have hprev : q = 0 ∨
            ∃ r, q = r + 1 ∧ Dagger3 S r (b + 1) ∧ Dagger4 S r b ∧ Dagger5 S r b := by
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · exact Or.inl rfl
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
            have h3_rb_succ : Dagger3 S r (b + 1) := by
              have h := (h345_prev r rfl).1
              rwa [hb_succ] at h
            have hr2 : r + b < m := by omega
            exact Or.inr ⟨r, rfl, h3_rb_succ,
              (hlt (r + b) hr2 r b rfl).2.1, (hlt (r + b) hr2 r b rfl).2.2⟩
        obtain ⟨h4_qb, h5_qb⟩ := dagger45_step S q b h2_qb h2_q_next h3_qb hprev
        refine ⟨⟨h1_succ, h2_succ⟩, fun q' hqq' ↦ ?_⟩
        obtain rfl := Nat.succ.inj hqq'
        exact ⟨h3_qb, h4_qb, h5_qb⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h := (hind a (by omega)).1
      have hb : m + 1 - a = b := by omega
      rwa [hb] at h
    · intro a b hab
      have h := (hind (a + 1) (by omega)).2 a rfl
      have hb : m + 1 - (a + 1) = b := by omega
      rwa [hb] at h
  have hall : ∀ m : ℕ, Level12 m ∧ ∀ k < m, Level345 k := by
    intro m
    induction m with
    | zero => exact ⟨h0, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    | succ m ih =>
      obtain ⟨h12_succ, h345_m⟩ := hstep m ih.1 ih.2
      refine ⟨h12_succ, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ih.2 k hlt
      · exact h345_m
  let m := p + i
  have h12 := (hall m).1 p i rfl
  have h345 := (hall (m + 1)).2 m (Nat.lt_succ_self m) p i rfl
  exact ⟨h12.1, h12.2, h345.1, h345.2.1, h345.2.2⟩

end DaggerConditions

end Papers.arxiv_2203_03274
