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

public import Papers.arxiv_2203_03274.DaggerConditions
public import Papers.arxiv_2203_03274.WitnessMetric

/-!
# Mardesic Factorization Theorem for Asymptotic Dimension (`arXiv:2203.03274v1`, Theorem 1.1)

This module completes Section 4 and proves Theorem 1.1 of Jerzy Dydak,
Michael Levin, and Jeremy Siegert, *Mardesic factorization theorem for asymptotic dimension*
(`arXiv:2203.03274v1`), under standard Lean axioms:

1. **Stabilized limit covers `Flim` and Claim 4.3**:
   - `FactorizationSetup.flimCell` and `FactorizationSetup.Flim`: the stabilized family
     $\mathcal{F}_{ij}$ agreeing with $\mathcal{F}^p_{ij}$ on $\mathbb{B}(b, (i+1) r_{p+i})$.
   - `FactorizationSetup.Flim_refines` (Claim 4.3(i)): $\mathcal{F}^X_i$ refines $\mathcal{F}_i$ and
     $\mathcal{F}_i$ refines $\mathcal{F}^p_i$ for every $p$.
   - `FactorizationSetup.Flim_definesAsymptoticDimLE` (Claim 4.3(ii)): $\mathcal{F}$ defines
     $\mathrm{asdim} \le n$.
2. **Claim 4.4**:
   - `mardesic_factorization_coarselyClose`: taking a maximal subset $Z \subseteq X$ separated by
     $\mathcal{F}_1$ equipped with $d_{\mathcal{F}}$, we have $w(Z) \le w(Y)$,
     $\mathrm{asdim}(Z) \le n$, coarsely continuous maps $g : X \to Z$ and $h = f|_Z : Z \to Y$,
     and $f$ coarsely close to $h \circ g$.
3. **Theorem 1.1**:
   - `mardesic_factorization_of_hasAsdimLE` and `mardesic_factorization`: every coarsely
     continuous map $f : X \to Y$ between metric spaces factors exactly as $f = h \circ g$ through
     coarsely continuous maps $g : X \to Z$ and $h : Z \to Y$ with
     $\mathrm{asdim}(Z) \le \mathrm{asdim}(X)$ and $w(Z) \le w(Y)$.
-/

@[expose] public section

namespace Papers.arxiv_2203_03274

open Set
open scoped Cardinal

universe u v

section LimitCoversAndClaim43

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable {f : X → Y} {n : ℕ} (S : FactorizationSetup f n)

/-- The closed ball $\mathbb{B}(b, (i+1)r_{p+i})$ on which $\mathcal{F}^p_{ij}$ stabilizes. -/
noncomputable def FactorizationSetup.limitBall (p i : ℕ) : Set X :=
  Metric.closedBall S.b (((i : ℝ) + 1) * S.r (p + i))

private lemma limitBall_mono {p q i : ℕ} (hpq : p ≤ q) :
    S.limitBall p i ⊆ S.limitBall q i := by
  intro x hx
  rw [FactorizationSetup.limitBall, Metric.mem_closedBall] at hx ⊢
  have hi : 0 ≤ (i : ℝ) + 1 := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hr : S.r (p + i) ≤ S.r (q + i) :=
    S.hW.r_strictMono.monotone (Nat.add_le_add_right hpq i)
  exact hx.trans (mul_le_mul_of_nonneg_left hr hi)

private lemma exists_mem_limitBall (i : ℕ) (x : X) :
    ∃ p : ℕ, x ∈ S.limitBall p i := by
  obtain ⟨k, hk⟩ := S.hW.exists_r_gt (dist x S.b)
  refine ⟨k, ?_⟩
  rw [FactorizationSetup.limitBall, Metric.mem_closedBall]
  have hr_pos : 0 < S.r k := S.hW.r_pos k
  have hr_mono : S.r k ≤ S.r (k + i) := S.hW.r_strictMono.monotone (Nat.le_add_right k i)
  have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  calc dist x S.b ≤ S.r k := hk.le
    _ = 1 * S.r k := (one_mul _).symm
    _ ≤ ((i : ℝ) + 1) * S.r (k + i) := mul_le_mul hi hr_mono hr_pos.le (by linarith)

private lemma dagger3_refines_iter {p q i : ℕ} (hpq : p ≤ q) (j : Fin (n + 1)) :
    Metric.CoverRefines (S.Fp q i j) (S.Fp p i j) := by
  induction hpq with
  | refl => exact fun F hF ↦ ⟨F, hF, Subset.rfl⟩
  | @step m hm ih =>
    intro F hF
    obtain ⟨G, hG, hFG⟩ := (dagger_conditions S m i).2.2.1.refines j F hF
    obtain ⟨H, hH, hGH⟩ := ih G hG
    exact ⟨H, hH, hFG.trans hGH⟩

private lemma dagger3_ball_eq_iter {p q i : ℕ} (hpq : p ≤ q) (j : Fin (n + 1))
    {A : Set X} (hA : A ∈ S.Fp p i j) (hAB : (A ∩ S.limitBall p i).Nonempty) :
    ∃ E ∈ S.Fp q i j, E ∩ S.limitBall p i = A ∩ S.limitBall p i := by
  induction hpq with
  | refl => exact ⟨A, hA, rfl⟩
  | @step m hm ih =>
    obtain ⟨E, hE, hEB⟩ := ih
    have hEB_next : (E ∩ S.limitBall m i).Nonempty := by
      rcases hAB with ⟨z, hzA, hzB⟩
      have hzE : z ∈ E ∩ S.limitBall p i := hEB ▸ ⟨hzA, hzB⟩
      exact ⟨z, hzE.1, limitBall_mono S hm hzE.2⟩
    obtain ⟨E', hE', hE'B⟩ := (dagger_conditions S m i).2.2.1.ball_eq j E hE hEB_next
    change E' ∩ S.limitBall m i = E ∩ S.limitBall m i at hE'B
    refine ⟨E', hE', ?_⟩
    have hsub : S.limitBall p i ⊆ S.limitBall m i := limitBall_mono S hm
    calc E' ∩ S.limitBall p i = (E' ∩ S.limitBall m i) ∩ S.limitBall p i := by
          rw [inter_assoc, inter_eq_self_of_subset_right hsub]
      _ = (E ∩ S.limitBall m i) ∩ S.limitBall p i := by rw [hE'B]
      _ = E ∩ S.limitBall p i := by
          rw [inter_assoc, inter_eq_self_of_subset_right hsub]
      _ = A ∩ S.limitBall p i := hEB

/-- The stabilized limit cell $\mathcal{F}_{ij}(x)$ containing `x : X` in color `j` at scale `i`. -/
noncomputable def FactorizationSetup.flimCell (i : ℕ) (j : Fin (n + 1)) (x : X) : Set X :=
  ⋃ (p : ℕ) (_ : x ∈ S.limitBall p i) (F ∈ S.Fp p i j) (_ : x ∈ F),
    F ∩ S.limitBall p i

private lemma mem_flimCell_iff {i : ℕ} {j : Fin (n + 1)} {x y : X} :
    y ∈ S.flimCell i j x ↔
      ∃ p : ℕ, x ∈ S.limitBall p i ∧ ∃ F ∈ S.Fp p i j, x ∈ F ∧ y ∈ F ∧ y ∈ S.limitBall p i := by
  simp only [FactorizationSetup.flimCell, mem_iUnion, mem_inter_iff, exists_prop]

/-- The stabilized limit family $\mathcal{F}_{ij}$ of Section 4. -/
def FactorizationSetup.Flim (i : ℕ) (j : Fin (n + 1)) : Set (Set X) :=
  {U : Set X | U.Nonempty ∧ ∃ x : X, S.flimCell i j x = U}

private lemma flimCell_subset_of_mem {p i : ℕ} {j : Fin (n + 1)} {F : Set X}
    (hF : F ∈ S.Fp p i j) {x : X} (hxF : x ∈ F) :
    S.flimCell i j x ⊆ F := by
  intro y hy
  obtain ⟨q, hxBq, Fq, hFq, hxFq, hyFq, hyBq⟩ := (mem_flimCell_iff S).mp hy
  rcases le_total q p with hqp | hpq
  · obtain ⟨H, hH, hHB⟩ := dagger3_ball_eq_iter S hqp j hFq ⟨x, hxFq, hxBq⟩
    have hxH : x ∈ H := by
      have hmem : x ∈ Fq ∩ S.limitBall q i := ⟨hxFq, hxBq⟩
      rw [← hHB] at hmem
      exact hmem.1
    have hHF : H = F := by
      by_contra hne
      exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hH hF hne)
        hxH hxF
    have hymem : y ∈ Fq ∩ S.limitBall q i := ⟨hyFq, hyBq⟩
    rw [← hHB, hHF] at hymem
    exact hymem.1
  · obtain ⟨H, hH, hFqH⟩ := dagger3_refines_iter S hpq j Fq hFq
    have hHF : H = F := by
      by_contra hne
      exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hH hF hne)
        (hFqH hxFq) hxF
    exact hHF ▸ hFqH hyFq

private lemma flimCell_inter_ball_eq {p i : ℕ} {j : Fin (n + 1)} {F : Set X}
    (hF : F ∈ S.Fp p i j) {x : X} (hxF : x ∈ F) (hxB : x ∈ S.limitBall p i) :
    S.flimCell i j x ∩ S.limitBall p i = F ∩ S.limitBall p i := by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (flimCell_subset_of_mem S hF hxF)
  · intro y ⟨hyF, hyB⟩
    exact ⟨(mem_flimCell_iff S).mpr ⟨p, hxB, F, hF, hxF, hyF, hyB⟩, hyB⟩

private lemma flim_inter_ball_eq {p i : ℕ} {j : Fin (n + 1)} {U : Set X}
    (hU : U ∈ S.Flim i j) (hUB : (U ∩ S.limitBall p i).Nonempty) :
    ∃ F ∈ S.Fp p i j, U ∩ S.limitBall p i = F ∩ S.limitBall p i ∧ U ⊆ F := by
  rcases hU with ⟨_, x, rfl⟩
  rcases hUB with ⟨z, hzU, hzBp⟩
  obtain ⟨q, hxBq, Fq, hFq, hxFq, hzFq, hzBq⟩ := (mem_flimCell_iff S).mp hzU
  let r := max p q
  obtain ⟨Fr, hFr, hFrB⟩ := dagger3_ball_eq_iter S (le_max_right p q) j hFq ⟨x, hxFq, hxBq⟩
  have hxFr : x ∈ Fr := by
    have hmem : x ∈ Fq ∩ S.limitBall q i := ⟨hxFq, hxBq⟩
    rw [← hFrB] at hmem
    exact hmem.1
  have hzFr : z ∈ Fr := by
    have hmem : z ∈ Fq ∩ S.limitBall q i := ⟨hzFq, hzBq⟩
    rw [← hFrB] at hmem
    exact hmem.1
  obtain ⟨F, hF, hFrF⟩ := dagger3_refines_iter S (le_max_left p q) j Fr hFr
  have hxF : x ∈ F := hFrF hxFr
  have hzF : z ∈ F := hFrF hzFr
  refine ⟨F, hF, ?_, flimCell_subset_of_mem S hF hxF⟩
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (flimCell_subset_of_mem S hF hxF)
  · intro w ⟨hwF, hwBp⟩
    obtain ⟨H, hH, hHB⟩ := dagger3_ball_eq_iter S (le_max_left p q) j hF ⟨z, hzF, hzBp⟩
    have hzH : z ∈ H := by
      have hmem : z ∈ F ∩ S.limitBall p i := ⟨hzF, hzBp⟩
      rw [← hHB] at hmem
      exact hmem.1
    have hHFr : H = Fr := by
      by_contra hne
      exact Set.disjoint_left.mp ((dagger_conditions S r i).2.1.pairwiseDisjoint j hH hFr hne)
        hzH hzFr
    have hwFr : w ∈ Fr := by
      have hmem : w ∈ F ∩ S.limitBall p i := ⟨hwF, hwBp⟩
      rw [← hHB, hHFr] at hmem
      exact hmem.1
    have hxBr : x ∈ S.limitBall r i := limitBall_mono S (le_max_right p q) hxBq
    have hwBr : w ∈ S.limitBall r i := limitBall_mono S (le_max_left p q) hwBp
    exact ⟨(mem_flimCell_iff S).mpr ⟨r, hxBr, Fr, hFr, hxFr, hwFr, hwBr⟩, hwBp⟩

private lemma flim_pairwiseDisjoint (i : ℕ) (j : Fin (n + 1)) :
    (S.Flim i j).Pairwise Disjoint := by
  intro U₁ hU₁ U₂ hU₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases hU₁ with ⟨_, x₁, rfl⟩
  rcases hU₂ with ⟨_, x₂, rfl⟩
  obtain ⟨p₁, hx₁B⟩ := exists_mem_limitBall S i x₁
  obtain ⟨p₂, hx₂B⟩ := exists_mem_limitBall S i x₂
  obtain ⟨pz, hzB⟩ := exists_mem_limitBall S i z
  let p := max (max p₁ p₂) pz
  have hx₁Bp : x₁ ∈ S.limitBall p i :=
    limitBall_mono S ((le_max_left p₁ p₂).trans (le_max_left _ pz)) hx₁B
  have hx₂Bp : x₂ ∈ S.limitBall p i :=
    limitBall_mono S ((le_max_right p₁ p₂).trans (le_max_left _ pz)) hx₂B
  have hzBp : z ∈ S.limitBall p i := limitBall_mono S (le_max_right _ pz) hzB
  obtain ⟨F₁, hF₁, _, hsub₁⟩ := flim_inter_ball_eq S
    ⟨⟨z, hz₁⟩, x₁, rfl⟩ ⟨z, hz₁, hzBp⟩
  obtain ⟨F₂, hF₂, _, hsub₂⟩ := flim_inter_ball_eq S
    ⟨⟨z, hz₂⟩, x₂, rfl⟩ ⟨z, hz₂, hzBp⟩
  have hF12 : F₁ = F₂ := by
    by_contra hFne
    exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hF₁ hF₂ hFne)
      (hsub₁ hz₁) (hsub₂ hz₂)
  subst hF12
  have hx₁F : x₁ ∈ F₁ := by
    obtain ⟨q, hx₁Bq, Fq, hFq, hx₁Fq, _, _⟩ := (mem_flimCell_iff S).mp hz₁
    rcases le_total q p with hqp | hpq
    · obtain ⟨K, hK, hKB⟩ := dagger3_ball_eq_iter S hqp j hFq ⟨x₁, hx₁Fq, hx₁Bq⟩
      have hx₁K : x₁ ∈ K := by
        have hmem : x₁ ∈ Fq ∩ S.limitBall q i := ⟨hx₁Fq, hx₁Bq⟩
        rw [← hKB] at hmem
        exact hmem.1
      have hKF : K = F₁ := by
        by_contra hKne
        exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hK hF₁ hKne)
          (flimCell_subset_of_mem S hK hx₁K hz₁) (hsub₁ hz₁)
      exact hKF ▸ hx₁K
    · obtain ⟨K, hK, hFqK⟩ := dagger3_refines_iter S hpq j Fq hFq
      have hx₁K : x₁ ∈ K := hFqK hx₁Fq
      have hKF : K = F₁ := by
        by_contra hKne
        exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hK hF₁ hKne)
          (flimCell_subset_of_mem S hK hx₁K hz₁) (hsub₁ hz₁)
      exact hKF ▸ hx₁K
  have hx₂F : x₂ ∈ F₁ := by
    obtain ⟨q, hx₂Bq, Fq, hFq, hx₂Fq, _, _⟩ := (mem_flimCell_iff S).mp hz₂
    rcases le_total q p with hqp | hpq
    · obtain ⟨K, hK, hKB⟩ := dagger3_ball_eq_iter S hqp j hFq ⟨x₂, hx₂Fq, hx₂Bq⟩
      have hx₂K : x₂ ∈ K := by
        have hmem : x₂ ∈ Fq ∩ S.limitBall q i := ⟨hx₂Fq, hx₂Bq⟩
        rw [← hKB] at hmem
        exact hmem.1
      have hKF : K = F₁ := by
        by_contra hKne
        exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hK hF₁ hKne)
          (flimCell_subset_of_mem S hK hx₂K hz₂) (hsub₂ hz₂)
      exact hKF ▸ hx₂K
    · obtain ⟨K, hK, hFqK⟩ := dagger3_refines_iter S hpq j Fq hFq
      have hx₂K : x₂ ∈ K := hFqK hx₂Fq
      have hKF : K = F₁ := by
        by_contra hKne
        exact Set.disjoint_left.mp ((dagger_conditions S p i).2.1.pairwiseDisjoint j hK hF₁ hKne)
          (flimCell_subset_of_mem S hK hx₂K hz₂) (hsub₂ hz₂)
      exact hKF ▸ hx₂K
  apply hne
  ext w
  obtain ⟨pw, hwB⟩ := exists_mem_limitBall S i w
  let r := max p pw
  have hx₁Br : x₁ ∈ S.limitBall r i := limitBall_mono S (le_max_left p pw) hx₁Bp
  have hx₂Br : x₂ ∈ S.limitBall r i := limitBall_mono S (le_max_left p pw) hx₂Bp
  have hwBr : w ∈ S.limitBall r i := limitBall_mono S (le_max_right p pw) hwB
  obtain ⟨Fr, hFr, hFrB⟩ := dagger3_ball_eq_iter S (le_max_left p pw) j hF₁ ⟨x₁, hx₁F, hx₁Bp⟩
  have hx₁Fr : x₁ ∈ Fr := by
    have hmem : x₁ ∈ F₁ ∩ S.limitBall p i := ⟨hx₁F, hx₁Bp⟩
    rw [← hFrB] at hmem
    exact hmem.1
  have hx₂Fr : x₂ ∈ Fr := by
    have hmem : x₂ ∈ F₁ ∩ S.limitBall p i := ⟨hx₂F, hx₂Bp⟩
    rw [← hFrB] at hmem
    exact hmem.1
  have heq₁ := flimCell_inter_ball_eq S hFr hx₁Fr hx₁Br
  have heq₂ := flimCell_inter_ball_eq S hFr hx₂Fr hx₂Br
  constructor
  · intro hw₁
    have hmem : w ∈ Fr ∩ S.limitBall r i := heq₁ ▸ ⟨hw₁, hwBr⟩
    exact (heq₂ ▸ hmem).1
  · intro hw₂
    have hmem : w ∈ Fr ∩ S.limitBall r i := heq₂ ▸ ⟨hw₂, hwBr⟩
    exact (heq₁ ▸ hmem).1

/-- **Claim 4.3(i)**: $\mathcal{F}^X_i$ refines $\mathcal{F}_i$, and
$\mathcal{F}_i$ refines $\mathcal{F}^p_i$ for every $p : \mathbb{N}$. -/
theorem FactorizationSetup.Flim_refines (i : ℕ) :
    Metric.CoverRefines (⋃ j, S.ℱX i j) (⋃ j, S.Flim i j) ∧
      ∀ p : ℕ, Metric.CoverRefines (⋃ j, S.Flim i j) (⋃ j, S.Fp p i j) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    rcases mem_iUnion.mp hF with ⟨j, hFj⟩
    by_cases hFne : F.Nonempty
    · rcases hFne with ⟨x₀, hx₀⟩
      let U := S.flimCell i j x₀
      have hx₀U : x₀ ∈ U := by
        obtain ⟨p₀, hx₀B⟩ := exists_mem_limitBall S i x₀
        obtain ⟨Fp₀, hFp₀, hFFp₀⟩ := (dagger_conditions S p₀ i).2.1.covers j F hFj
        exact (mem_flimCell_iff S).mpr ⟨p₀, hx₀B, Fp₀, hFp₀, hFFp₀ hx₀, hFFp₀ hx₀, hx₀B⟩
      refine ⟨U, mem_iUnion.mpr ⟨j, ⟨x₀, hx₀U⟩, x₀, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨p₀, hx₀B⟩ := exists_mem_limitBall S i x₀
      obtain ⟨py, hyB⟩ := exists_mem_limitBall S i y
      let p := max p₀ py
      have hx₀Bp : x₀ ∈ S.limitBall p i := limitBall_mono S (le_max_left p₀ py) hx₀B
      have hyBp : y ∈ S.limitBall p i := limitBall_mono S (le_max_right p₀ py) hyB
      obtain ⟨Fp, hFp, hFFp⟩ := (dagger_conditions S p i).2.1.covers j F hFj
      exact (mem_flimCell_iff S).mpr ⟨p, hx₀Bp, Fp, hFp, hFFp hx₀, hFFp hy, hyBp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      subst hFne
      obtain ⟨Fp₀, hFp₀, hbFp₀⟩ := (S.hW.isCoverFamily i) S.b
      rcases mem_iUnion.mp hFp₀ with ⟨j₀, hFp₀j₀⟩
      obtain ⟨p₀, hbB⟩ := exists_mem_limitBall S i S.b
      obtain ⟨E₀, hE₀, hFp₀E₀⟩ := (dagger_conditions S p₀ i).2.1.covers j₀ Fp₀ hFp₀j₀
      have hbU : S.b ∈ S.flimCell i j₀ S.b :=
        (mem_flimCell_iff S).mpr ⟨p₀, hbB, E₀, hE₀, hFp₀E₀ hbFp₀, hFp₀E₀ hbFp₀, hbB⟩
      exact ⟨S.flimCell i j₀ S.b, mem_iUnion.mpr ⟨j₀, ⟨S.b, hbU⟩, S.b, rfl⟩, empty_subset _⟩
  · intro p U hU
    rcases mem_iUnion.mp hU with ⟨j, hUj⟩
    rcases hUj with ⟨⟨x, hxU⟩, x', rfl⟩
    obtain ⟨q, _, Fq, hFq, hx'Fq, _, _⟩ := (mem_flimCell_iff S).mp hxU
    let r := max p q
    obtain ⟨𝒮, h𝒮, hFq_eq⟩ := (dagger_conditions S q i).2.1.isUnion j Fq hFq
    rcases mem_sUnion.mp (hFq_eq ▸ hx'Fq) with ⟨F₀, hF₀, hx'F₀⟩
    obtain ⟨Er, hEr, hF₀Er⟩ := (dagger_conditions S r i).2.1.covers j F₀ (h𝒮 hF₀)
    obtain ⟨Ep, hEp, hErEp⟩ := dagger3_refines_iter S (le_max_left p q) j Er hEr
    exact ⟨Ep, mem_iUnion.mpr ⟨j, hEp⟩,
      (flimCell_subset_of_mem S hEr (hF₀Er hx'F₀)).trans hErEp⟩

/-- **Claim 4.3(ii)**: the stabilized sequence `S.Flim` defines `asdim ≤ n`. -/
theorem FactorizationSetup.Flim_definesAsymptoticDimLE :
    DefinesAsymptoticDimLE n S.Flim := by
  refine ⟨fun i ↦ ?_, fun i j ↦ flim_pairwiseDisjoint S i j, fun i ↦ ?_, fun i j ↦ ?_,
    fun x y ↦ ?_⟩
  · intro x
    obtain ⟨F, hF, hxF⟩ := S.hW.isCoverFamily i x
    obtain ⟨U, hU, hFU⟩ := (S.Flim_refines i).1 F hF
    exact ⟨U, hU, hFU hxF⟩
  · intro V hV
    rcases mem_starCover_iff.mp hV with ⟨x, hxV⟩
    subst hxV
    have hex_Fp : ∀ p : ℕ, ∃ j : Fin (n + 1), ∃ F ∈ S.Fp p (i + 1) j,
        starSet {x} (⋃ k, S.Flim i k) ⊆ F := by
      intro p
      obtain ⟨F, hF, hstarF⟩ := (dagger_conditions S p i).2.2.2.1
        (starSet {x} (⋃ k, S.Fp (p + 1) i k)) (mem_range_self x)
      rcases mem_iUnion.mp hF with ⟨j, hFj⟩
      refine ⟨j, F, hFj, fun z hz ↦ hstarF ?_⟩
      rcases mem_starSet_singleton_iff.mp hz with hzx | ⟨E, hE, hxE, hzE⟩
      · rw [hzx]
        exact subset_starSet {x} _ (mem_singleton x)
      · obtain ⟨E', hE', hEE'⟩ := (S.Flim_refines i).2 (p + 1) E hE
        exact mem_starSet_singleton_iff.mpr (Or.inr ⟨E', hE', hEE' hxE, hEE' hzE⟩)
    choose j_of F_of hF_of_mem hF_of_sub using hex_Fp
    obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber j_of
    have hj₀_set : Set.Infinite (j_of ⁻¹' {j₀}) := Set.infinite_coe_iff.mp hj₀_inf
    obtain ⟨p₀, hp₀_eq⟩ := hj₀_set.nonempty
    obtain ⟨px, hxB⟩ := exists_mem_limitBall S (i + 1) x
    obtain ⟨p₁, hp₁_eq, hp₁_ge⟩ := hj₀_set.exists_gt (max p₀ px)
    let U := S.flimCell (i + 1) j₀ x
    have hxF₁ : x ∈ F_of p₁ := hF_of_sub p₁ (subset_starSet {x} _ (mem_singleton x))
    have hxU : x ∈ U := by
      have hxBp₁ : x ∈ S.limitBall p₁ (i + 1) :=
        limitBall_mono S ((le_max_right p₀ px).trans hp₁_ge.le) hxB
      exact (mem_flimCell_iff S).mpr
        ⟨p₁, hxBp₁, F_of p₁, hp₁_eq ▸ hF_of_mem p₁, hxF₁, hxF₁, hxBp₁⟩
    refine ⟨U, mem_iUnion.mpr ⟨j₀, ⟨x, hxU⟩, x, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨py, hyB⟩ := exists_mem_limitBall S (i + 1) y
    obtain ⟨p, hp_eq, hp_ge⟩ := hj₀_set.exists_gt (max px py)
    have hxBp : x ∈ S.limitBall p (i + 1) :=
      limitBall_mono S ((le_max_left px py).trans hp_ge.le) hxB
    have hyBp : y ∈ S.limitBall p (i + 1) :=
      limitBall_mono S ((le_max_right px py).trans hp_ge.le) hyB
    have hxFp : x ∈ F_of p := hF_of_sub p (subset_starSet {x} _ (mem_singleton x))
    have hyFp : y ∈ F_of p := hF_of_sub p hy
    exact (mem_flimCell_iff S).mpr
      ⟨p, hxBp, F_of p, hp_eq ▸ hF_of_mem p, hxFp, hyFp, hyBp⟩
  · intro U₁ hU₁ U₂ hU₂ hne
    rw [separates_iff, Set.disjoint_left]
    intro z hz₁ hz₂
    rcases mem_starSet_iff.mp hz₁ with hz₁U₁ | ⟨E, hE, ⟨x₁, hx₁U₁, hx₁E⟩, hzE⟩
    · exact Set.disjoint_left.mp (flim_pairwiseDisjoint S (i + 1) j hU₁ hU₂ hne) hz₁U₁ hz₂
    · obtain ⟨p₁, hx₁B⟩ := exists_mem_limitBall S (i + 1) x₁
      obtain ⟨pz, hzB⟩ := exists_mem_limitBall S (i + 1) z
      let p := max p₁ pz
      have hx₁Bp : x₁ ∈ S.limitBall p (i + 1) := limitBall_mono S (le_max_left p₁ pz) hx₁B
      have hzBp : z ∈ S.limitBall p (i + 1) := limitBall_mono S (le_max_right p₁ pz) hzB
      obtain ⟨F₁, hF₁, _, hU₁F₁⟩ := flim_inter_ball_eq S hU₁ ⟨x₁, hx₁U₁, hx₁Bp⟩
      obtain ⟨F₂, hF₂, heq₂, hU₂F₂⟩ := flim_inter_ball_eq S hU₂ ⟨z, hz₂, hzBp⟩
      have hF12 : F₁ ≠ F₂ := by
        rintro rfl
        have hmem : x₁ ∈ F₁ ∩ S.limitBall p (i + 1) := ⟨hU₁F₁ hx₁U₁, hx₁Bp⟩
        rw [← heq₂] at hmem
        exact Set.disjoint_left.mp (flim_pairwiseDisjoint S (i + 1) j hU₁ hU₂ hne) hx₁U₁ hmem.1
      obtain ⟨E', hE', hEE'⟩ := (S.Flim_refines i).2 (p + 1) E hE
      have hsep := (dagger_conditions S p i).2.2.2.2 j hF₁ hF₂ hF12
      rw [separates_iff, Set.disjoint_left] at hsep
      exact hsep (mem_starSet_iff.mpr (Or.inr ⟨E', hE', ⟨x₁, hU₁F₁ hx₁U₁, hEE' hx₁E⟩, hEE' hzE⟩))
        (hU₂F₂ hz₂)
  · obtain ⟨i, hi⟩ := S.hW.definesAsymptoticDimLE.exists_starSet_mem x y
    rcases mem_starSet_singleton_iff.mp hi with hyx | ⟨F, hF, hxF, hyF⟩
    · rw [hyx]
      exact ⟨0, subset_starSet {x} _ (mem_singleton x)⟩
    · obtain ⟨U, hU, hFU⟩ := (S.Flim_refines i).1 F hF
      exact ⟨i, mem_starSet_singleton_iff.mpr (Or.inr ⟨U, hU, hFU hxF, hFU hyF⟩)⟩

private lemma flim_iUnion_zero_card_le :
    Cardinal.lift.{v} #(⋃ j : Fin (n + 1), S.Flim 0 j) ≤
      Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) := by
  let W : Cardinal.{max u v} := Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y)
  have hW_inf : Cardinal.aleph0 ≤ W := by
    simpa [W] using Cardinal.lift_le.{u}.mpr S.hY_inf
  have hj_le : ∀ j : Fin (n + 1), Cardinal.lift.{v} #(S.Flim 0 j) ≤ W := by
    intro j
    have hex_p : ∀ U : ↥(S.Flim 0 j), ∃ p : ℕ, (U.1 ∩ S.limitBall p 0).Nonempty := by
      rintro ⟨U, ⟨x, hxU⟩, _⟩
      obtain ⟨p, hxB⟩ := exists_mem_limitBall S 0 x
      exact ⟨p, x, hxU, hxB⟩
    choose p_of hp_of using hex_p
    have hex_F : ∀ U : ↥(S.Flim 0 j),
        ∃ F : ↥(S.Fp (p_of U) 0 j),
          U.1 ∩ S.limitBall (p_of U) 0 = F.1 ∩ S.limitBall (p_of U) 0 := by
      intro U
      obtain ⟨F, hF, hFB, _⟩ := flim_inter_ball_eq S U.2 (hp_of U)
      exact ⟨⟨F, hF⟩, hFB⟩
    choose F_of hF_of using hex_F
    let φ : ↥(S.Flim 0 j) → Σ p : ℕ, ↥(S.Fp p 0 j) := fun U ↦ ⟨p_of U, F_of U⟩
    have hφ_inj : Function.Injective φ := by
      intro U₁ U₂ heq
      have hp_eq : p_of U₁ = p_of U₂ := congrArg Sigma.fst heq
      have hF_eq : (F_of U₁).1 = (F_of U₂).1 :=
        congrArg (fun s : Σ p : ℕ, ↥(S.Fp p 0 j) ↦ s.2.1) heq
      rcases hp_of U₁ with ⟨z, hz₁, hzB⟩
      have hz₂ : z ∈ U₂.1 := by
        have h1 : z ∈ (F_of U₁).1 ∩ S.limitBall (p_of U₁) 0 := hF_of U₁ ▸ ⟨hz₁, hzB⟩
        have h2 : z ∈ (F_of U₂).1 ∩ S.limitBall (p_of U₂) 0 := by
          rw [← hF_eq, ← hp_eq]
          exact h1
        exact (hF_of U₂ ▸ h2).1
      ext1
      by_contra hUne
      exact Set.disjoint_left.mp (flim_pairwiseDisjoint S 0 j U₁.2 U₂.2 hUne) hz₁ hz₂
    have hcard_le : Cardinal.lift.{v} #(S.Flim 0 j) ≤
        Cardinal.sum fun p : ℕ ↦ Cardinal.lift.{v} #(S.Fp p 0 j) := by
      have h1 := Cardinal.lift_le.{v}.mpr (Cardinal.mk_le_of_injective hφ_inj)
      simpa [Cardinal.mk_sigma, Cardinal.lift_sum] using h1
    have hsum_le : (Cardinal.sum fun p : ℕ ↦ Cardinal.lift.{v} #(S.Fp p 0 j)) ≤
        Cardinal.aleph0 * W := by
      calc (Cardinal.sum fun p : ℕ ↦ Cardinal.lift.{v} #(S.Fp p 0 j))
          ≤ Cardinal.sum fun _ : ℕ ↦ W :=
            Cardinal.sum_le_sum _ _ fun p ↦ (dagger_conditions S p 0).1 j
        _ = Cardinal.aleph0 * W := by simp [Cardinal.sum_const]
    exact hcard_le.trans (hsum_le.trans (Cardinal.mul_eq_right hW_inf
      (le_rfl.trans hW_inf) (Cardinal.aleph0_ne_zero)).le)
  have hunion_eq : (⋃ j : Fin (n + 1), S.Flim 0 j) =
      (⋃ j : ULift.{u} (Fin (n + 1)), S.Flim 0 j.down) := by
    ext U
    simp
  have h1 : #(⋃ j : ULift.{u} (Fin (n + 1)), S.Flim 0 j.down) ≤
      #(ULift.{u} (Fin (n + 1))) * ⨆ j : ULift.{u} (Fin (n + 1)), #(S.Flim 0 j.down) :=
    Cardinal.mk_iUnion_le (fun j : ULift.{u} (Fin (n + 1)) ↦ S.Flim 0 j.down)
  rw [hunion_eq]
  have h2 : Cardinal.lift.{v} #(⋃ j : ULift.{u} (Fin (n + 1)), S.Flim 0 j.down) ≤
      Cardinal.lift.{v} #(ULift.{u} (Fin (n + 1))) *
        Cardinal.lift.{v} (⨆ j : ULift.{u} (Fin (n + 1)), #(S.Flim 0 j.down)) := by
    simpa [Cardinal.lift_mul] using Cardinal.lift_le.{v}.mpr h1
  have hsup_le : Cardinal.lift.{v} (⨆ j : ULift.{u} (Fin (n + 1)), #(S.Flim 0 j.down)) ≤ W := by
    rw [Cardinal.lift_iSup Cardinal.bddAbove_of_small]
    exact ciSup_le fun j ↦ hj_le j.down
  have hfin_le : Cardinal.lift.{v} #(ULift.{u} (Fin (n + 1))) ≤ W := by
    have hcard_fin : Cardinal.lift.{v} #(ULift.{u} (Fin (n + 1))) =
        ((n + 1 : ℕ) : Cardinal.{max u v}) := by
      simp
    rw [hcard_fin]
    exact (Cardinal.natCast_le_aleph0).trans hW_inf
  have hfin_ne : Cardinal.lift.{v} #(ULift.{u} (Fin (n + 1))) ≠ 0 := by
    simp
  exact h2.trans ((mul_le_mul_of_nonneg_left hsup_le zero_le).trans
    (Cardinal.mul_eq_right hW_inf hfin_le hfin_ne).le)

end LimitCoversAndClaim43

section Claim44AndTheorem11

private lemma starSet_Flim_mono {X : Type*} {n : ℕ} {ℱ : ℕ → Fin (n + 1) → Set (Set X)}
    (hDef : DefinesAsymptoticDimLE n ℱ) {i k : ℕ} (hik : i ≤ k) (A : Set X) :
    starSet A (⋃ j, ℱ i j) ⊆ starSet A (⋃ j, ℱ k j) := by
  induction hik with
  | refl => exact Subset.rfl
  | @step m hm ih =>
    refine ih.trans fun z hz ↦ ?_
    rcases mem_starSet_iff.mp hz with hzA | ⟨F, hF, ⟨a, haA, haF⟩, hzF⟩
    · exact mem_starSet_iff.mpr (Or.inl hzA)
    · obtain ⟨G, hG, hstarG⟩ := (Metric.coverRefines_def _ _).mp (hDef.star_refines m)
        (starSet {a} (⋃ j, ℱ m j)) (mem_range_self a)
      have haG : a ∈ G := hstarG (subset_starSet {a} _ (mem_singleton a))
      have hzG : z ∈ G := hstarG (mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, haF, hzF⟩))
      exact mem_starSet_iff.mpr (Or.inr ⟨G, hG, ⟨a, haA, haG⟩, hzG⟩)

/-- **Claim 4.4**: for any `S : FactorizationSetup f n`, taking a maximal subset
`Z ⊆ X` separated by `⋃ j, S.Flim 0 j` equipped with `witnessMetricSpace`, we obtain `w(Z) ≤ w(Y)`,
`asdim Z ≤ n`, coarsely continuous maps `g : X → Z` and `h : Z → Y`, and `f` coarsely close to
`h ∘ g`. -/
theorem mardesic_factorization_coarselyClose {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {n : ℕ} (S : FactorizationSetup f n) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (g : X → Z) (h : Z → Y),
      IsCoarselyContinuous g ∧
      IsCoarselyContinuous h ∧
      IsCoarselyClose f (h ∘ g) ∧
      @CoarseSpace.HasAsymptoticDimLE n Z (CoarseSpace.ofPseudoMetricSpace Z) ∧
      Cardinal.lift.{v} (TopologicalSpace.topologicalWeight Z) ≤
        Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) := by
  classical
  let hDef : DefinesAsymptoticDimLE n S.Flim := S.Flim_definesAsymptoticDimLE
  obtain ⟨Z0, hZ0_sep, hZ0_max⟩ :=
      zorn_subset {Z : Set X | SeparatesPoints S.Flim Z} fun C hC hchain ↦ by
    refine ⟨⋃₀ C, fun x hx y hy hxy ↦ ?_, fun Z hZC ↦ subset_sUnion_of_mem hZC⟩
    rcases mem_sUnion.mp hx with ⟨Z₁, hZ₁C, hxZ₁⟩
    rcases mem_sUnion.mp hy with ⟨Z₂, hZ₂C, hyZ₂⟩
    rcases hchain.total hZ₁C hZ₂C with h12 | h21
    · exact hC hZ₂C x (h12 hxZ₁) y hyZ₂ hxy
    · exact hC hZ₁C x hxZ₁ y (h21 hyZ₂) hxy
  have hZ0_dense : ∀ x : X, ∃ z ∈ Z0, x ∈ starSet {z} (⋃ j, S.Flim 0 j) := by
    intro x
    by_cases hxZ0 : x ∈ Z0
    · exact ⟨x, hxZ0, subset_starSet {x} _ (mem_singleton x)⟩
    · have hnot_sep : ¬ SeparatesPoints S.Flim (insert x Z0) := by
        intro hsep
        have hsub := hZ0_max hsep (subset_insert x Z0)
        exact hxZ0 (hsub (mem_insert x Z0))
      rw [separatesPoints_def] at hnot_sep
      push Not at hnot_sep
      rcases hnot_sep with ⟨a, ha, b, hb, hab, hnot_ab⟩
      rw [separates_iff, disjoint_singleton_right] at hnot_ab
      have hb_star : b ∈ starSet {a} (⋃ j, S.Flim 0 j) := not_not.mp hnot_ab
      rcases mem_insert_iff.mp ha with rfl | haZ0
      · rcases mem_insert_iff.mp hb with rfl | hbZ0
        · exact (hab rfl).elim
        · exact ⟨b, hbZ0, starSet_singleton_symm.mp hb_star⟩
      · rcases mem_insert_iff.mp hb with rfl | hbZ0
        · exact ⟨a, haZ0, hb_star⟩
        · exact (hnot_ab (disjoint_singleton_right.mp
            (separates_iff.mp (hZ0_sep a haZ0 b hbZ0 hab)))).elim
  let _instZ : MetricSpace Z0 := witnessMetricSpace hDef hZ0_sep
  choose z_of hz_of_mem hz_of_star using hZ0_dense
  let g : X → Z0 := fun x ↦ ⟨z_of x, hz_of_mem x⟩
  let h : Z0 → Y := fun z ↦ f z.1
  have hg_cont : @IsCoarselyContinuous X Z0 _ _instZ g := by
    rw [@isCoarselyContinuous_def X Z0 _ _instZ]
    intro D _ 𝒰 _ h𝒰
    obtain ⟨i, hi⟩ := S.hW.exists_r_gt D
    refine ⟨((i + 2 : ℕ) : ℝ), Nat.cast_nonneg (i + 2), ?_⟩
    rw [@Metric.isBoundedCover_def Z0 _instZ.toPseudoMetricSpace]
    rintro _ ⟨U, hU, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    by_cases hUne : U.Nonempty
    · obtain ⟨F₀, hF₀, hUF₀⟩ := (Metric.hasLebesgueNumberGE_def _ _).mp
        (S.hW.hasLebesgueNumberGE i) U hUne fun a ha b hb ↦
          ((Metric.isBoundedCover_def _ _).mp h𝒰 U hU a ha b hb).trans hi.le
      obtain ⟨F, hF, hF₀F⟩ := (S.Flim_refines i).1 F₀ hF₀
      have hstar_sub : ∀ x ∈ F, F ⊆ starSet {(g x).1} (⋃ j, S.Flim (i + 1) j) := by
        intro x hxF w hwF
        have hx_i : x ∈ starSet {(g x).1} (⋃ j, S.Flim i j) :=
          starSet_Flim_mono hDef (Nat.zero_le i) {(g x).1} (hz_of_star x)
        obtain ⟨G, hG, hstarG⟩ := (Metric.coverRefines_def _ _).mp (hDef.star_refines i)
          (starSet {x} (⋃ j, S.Flim i j)) (mem_range_self x)
        have hgG : (g x).1 ∈ G := hstarG (starSet_singleton_symm.mp hx_i)
        have hwG : w ∈ G := hstarG (mem_starSet_singleton_iff.mpr (Or.inr ⟨F, hF, hxF, hwF⟩))
        exact mem_starSet_singleton_iff.mpr (Or.inr ⟨G, hG, hgG, hwG⟩)
      have hx₂_g₁ : x₂ ∈ starSet {(g x₁).1} (⋃ j, S.Flim (i + 1) j) :=
        hstar_sub x₁ (hF₀F (hUF₀ hx₁)) (hF₀F (hUF₀ hx₂))
      have hx₂_g₂ : x₂ ∈ starSet {(g x₂).1} (⋃ j, S.Flim (i + 1) j) :=
        hstar_sub x₂ (hF₀F (hUF₀ hx₂)) (hF₀F (hUF₀ hx₂))
      obtain ⟨G, hG, hstarG⟩ := (Metric.coverRefines_def _ _).mp (hDef.star_refines (i + 1))
        (starSet {x₂} (⋃ j, S.Flim (i + 1) j)) (mem_range_self x₂)
      have hg₁G : (g x₁).1 ∈ G := hstarG (starSet_singleton_symm.mp hx₂_g₁)
      have hg₂G : (g x₂).1 ∈ G := hstarG (starSet_singleton_symm.mp hx₂_g₂)
      change (witnessDistNat hDef (g x₁).1 (g x₂).1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ)
      exact_mod_cast (witnessDistNat_le_iff_mem_starSet hDef).mpr
        (mem_starSet_singleton_iff.mpr (Or.inr ⟨G, hG, hg₁G, hg₂G⟩))
    · exact (hUne ⟨x₁, hx₁⟩).elim
  have hh_cont : @IsCoarselyContinuous Z0 Y _instZ _ h := by
    rw [@isCoarselyContinuous_def Z0 Y _instZ _]
    intro D _ 𝒰 _ h𝒰
    obtain ⟨i, hi⟩ := exists_nat_ge D
    obtain ⟨DY, hDY₀, hDY⟩ := S.hℱY_bdd (i + 1)
    refine ⟨DY, hDY₀, ?_⟩
    rw [Metric.isBoundedCover_def] at hDY ⊢
    rintro _ ⟨U, hU, rfl⟩ _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have hd : (witnessDistNat hDef z₁.1 z₂.1 : ℝ) ≤ D :=
      (@Metric.isBoundedCover_def Z0 _instZ.toPseudoMetricSpace D 𝒰).mp h𝒰 U hU z₁ hz₁ z₂ hz₂
    have hle_i : witnessDistNat hDef z₁.1 z₂.1 ≤ i := by exact_mod_cast hd.trans hi
    have hz₂_star : z₂.1 ∈ starSet {z₁.1} (⋃ j, S.Flim i j) :=
      (witnessDistNat_le_iff_mem_starSet hDef).mp hle_i
    obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hDef.star_refines i)
      (starSet {z₁.1} (⋃ j, S.Flim i j)) (mem_range_self z₁.1)
    obtain ⟨F0, hF0, hFF0⟩ := (S.Flim_refines (i + 1)).2 0 F hF
    rcases mem_iUnion.mp hF0 with ⟨j, hF0j⟩
    obtain ⟨W, hWY, hWsub⟩ := (Metric.coverRefines_def _ _).mp (S.hF0_ref (i + 1) j)
      (f '' F0) (mem_image_of_mem (Set.image f) hF0j)
    exact hDY W hWY (f z₁.1)
      (hWsub (mem_image_of_mem f (hFF0 (hstarF (subset_starSet {z₁.1} _ (mem_singleton z₁.1))))))
      (f z₂.1) (hWsub (mem_image_of_mem f (hFF0 (hstarF hz₂_star))))
  have hclose : IsCoarselyClose f (h ∘ g) := by
    obtain ⟨DY, hDY₀, hDY⟩ := S.hℱY_bdd 1
    refine ⟨DY + 1, by linarith, fun x ↦ ?_⟩
    obtain ⟨F, hF, hstarF⟩ := (Metric.coverRefines_def _ _).mp (hDef.star_refines 0)
      (starSet {(g x).1} (⋃ j, S.Flim 0 j)) (mem_range_self (g x).1)
    obtain ⟨F0, hF0, hFF0⟩ := (S.Flim_refines 1).2 0 F hF
    rcases mem_iUnion.mp hF0 with ⟨j, hF0j⟩
    obtain ⟨W, hWY, hWsub⟩ := (Metric.coverRefines_def _ _).mp (S.hF0_ref 1 j)
      (f '' F0) (mem_image_of_mem (Set.image f) hF0j)
    have hle : dist (f x) (f (g x).1) ≤ DY :=
      (Metric.isBoundedCover_def _ _).mp hDY W hWY
        (f x) (hWsub (mem_image_of_mem f (hFF0 (hstarF (hz_of_star x)))))
        (f (g x).1) (hWsub (mem_image_of_mem f
          (hFF0 (hstarF (subset_starSet {(g x).1} _ (mem_singleton (g x).1))))))
    exact hle.trans (by linarith)
  have hasdim :
      @CoarseSpace.HasAsymptoticDimLE n Z0
        (@CoarseSpace.ofPseudoMetricSpace Z0 _instZ.toPseudoMetricSpace) :=
    (@hasAsdimLE_iff_hasAsymptoticDimLE n Z0 _instZ).mp
      (witnessMetric_hasAsdimLE (n := n) hDef hZ0_sep)
  have hwZ0 : Cardinal.lift.{v}
      (@TopologicalSpace.topologicalWeight Z0 _instZ.toUniformSpace.toTopologicalSpace) ≤
      Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) := by
    have hex_U : ∀ z : Z0, ∃ U : ↥(⋃ j : Fin (n + 1), S.Flim 0 j), z.1 ∈ U.1 := by
      intro z
      obtain ⟨U, hU, hzU⟩ := hDef.isCoverFamily 0 z.1
      exact ⟨⟨U, hU⟩, hzU⟩
    choose U_of hU_of using hex_U
    have hU_inj : Function.Injective U_of := by
      intro z₁ z₂ heq
      by_contra hne
      have hval_ne : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
      have hsep := separates_singleton_iff.mp (hZ0_sep z₁.1 z₁.2 z₂.1 z₂.2 hval_ne)
      exact hsep.2 (U_of z₁).1 (U_of z₁).2 ⟨hU_of z₁, heq ▸ hU_of z₂⟩
    have hcardZ0 : Cardinal.lift.{v} #Z0 ≤
        Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) :=
      (Cardinal.lift_le.{v}.mpr (Cardinal.mk_le_of_injective hU_inj)).trans
        (flim_iUnion_zero_card_le S)
    let ℬZ : Set (Set Z0) :=
      Set.range fun p : Z0 × ℕ ↦
        @Metric.ball Z0 _instZ.toPseudoMetricSpace p.1 (1 / ((p.2 : ℝ) + 1))
    have hℬZ :
        @TopologicalSpace.IsTopologicalBasis Z0 _instZ.toUniformSpace.toTopologicalSpace ℬZ := by
      refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds Z0
        _instZ.toUniformSpace.toTopologicalSpace ℬZ ?_ ?_
      · rintro _ ⟨⟨z, k⟩, rfl⟩
        exact @Metric.isOpen_ball Z0 _instZ.toPseudoMetricSpace z (1 / ((k : ℝ) + 1))
      · intro z U hzU hU
        obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff Z0 _instZ.toPseudoMetricSpace).mp hU z hzU
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        refine ⟨@Metric.ball Z0 _instZ.toPseudoMetricSpace z (1 / ((k : ℝ) + 1)),
          ⟨⟨z, k⟩, rfl⟩,
          @Metric.mem_ball_self Z0 _instZ.toPseudoMetricSpace z _ (by positivity),
          fun w hw ↦ hball ((@Metric.mem_ball Z0 _instZ.toPseudoMetricSpace).mpr
            (((@Metric.mem_ball Z0 _instZ.toPseudoMetricSpace).mp hw).trans (by simpa using hk)))⟩
    have hw_met :
        @TopologicalSpace.topologicalWeight Z0 _instZ.toUniformSpace.toTopologicalSpace ≤
          max Cardinal.aleph0 #Z0 := by
      have h1 := @topologicalWeight_le_card_basis Z0 _instZ.toUniformSpace.toTopologicalSpace ℬZ hℬZ
      have h2 : #ℬZ ≤ #(Z0 × ℕ) := Cardinal.mk_range_le
      have h3 : #(Z0 × ℕ) ≤ max Cardinal.aleph0 #Z0 := by
        simp only [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_denumerable,
          Cardinal.lift_aleph0, mul_comm]
        exact Cardinal.mul_le_max_of_aleph0_le_left le_rfl
      exact h1.trans (h2.trans h3)
    have hW_inf : Cardinal.aleph0 ≤ Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) := by
      simpa using Cardinal.lift_le.{u}.mpr S.hY_inf
    calc Cardinal.lift.{v}
          (@TopologicalSpace.topologicalWeight Z0 _instZ.toUniformSpace.toTopologicalSpace)
        ≤ Cardinal.lift.{v} (max Cardinal.aleph0 #Z0) := Cardinal.lift_le.{v}.mpr hw_met
      _ = max Cardinal.aleph0 (Cardinal.lift.{v} #Z0) := by simp [Cardinal.lift_max]
      _ ≤ Cardinal.lift.{u} (TopologicalSpace.topologicalWeight Y) :=
          max_le hW_inf hcardZ0
  exact ⟨Z0, _instZ, g, h, hg_cont, hh_cont, hclose, hasdim, hwZ0⟩

/-- **Theorem 1.1 (, bounded-dimension form)**: every coarsely continuous
map `f : X → Y` from a metric space `X` with `asdim X ≤ n` into a metric space `Y` of infinite
topological weight factors through coarsely continuous maps `g : X → Z` and `h : Z → Y` with
`asdim Z ≤ n` and `w(Z) ≤ w(Y)`. -/
theorem mardesic_factorization_of_hasAsdimLE {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsCoarselyContinuous f)
    (hY_inf : Cardinal.aleph0 ≤ TopologicalSpace.topologicalWeight Y)
    {n : ℕ} (hX : HasAsdimLE n X) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (g : X → Z) (h : Z → Y),
      IsCoarselyContinuous g ∧
      IsCoarselyContinuous h ∧
      f = h ∘ g ∧
      @CoarseSpace.HasAsymptoticDimLE n Z (CoarseSpace.ofPseudoMetricSpace Z) ∧
      TopologicalSpace.topologicalWeight Z ≤ TopologicalSpace.topologicalWeight Y := by
  by_cases hX_empty : IsEmpty X
  · refine ⟨X, inferInstance, id, f, isCoarselyContinuous_id, hf, rfl,
      hasAsdimLE_iff_hasAsymptoticDimLE.mp hX, ?_⟩
    have hw0 : TopologicalSpace.topologicalWeight X = 0 := by
      refine le_antisymm ?_ zero_le
      have hb : TopologicalSpace.IsTopologicalBasis (∅ : Set (Set X)) :=
        TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
          (fun _ h ↦ False.elim h) (fun x _ _ ↦ isEmptyElim x)
      exact (topologicalWeight_le_card_basis hb).trans_eq (by simp)
    rw [hw0]
    exact zero_le
  · rw [not_isEmpty_iff] at hX_empty
    rcases hX_empty with ⟨b⟩
    obtain ⟨S⟩ := exists_factorizationSetup hf b hY_inf hX
    obtain ⟨Z₀, instZ₀, g₀, h₀, hg₀, hh₀, hclose₀, hasdim₀, hw₀⟩ :=
      mardesic_factorization_coarselyClose S
    rw [Cardinal.lift_id, Cardinal.lift_id] at hw₀
    obtain ⟨Z, instZ, g, h, hg, hh, hcomp, hasdim_le, hw_le⟩ :=
      @factorization_of_coarselyClose X Y Z₀ _ _ instZ₀ f g₀ h₀ hf hg₀ hh₀ hclose₀ hY_inf
    have hasdimZ : @CoarseSpace.HasAsymptoticDimLE n Z (CoarseSpace.ofPseudoMetricSpace Z) :=
      (@CoarseSpace.asymptoticDim_le_natCast_iff Z (CoarseSpace.ofPseudoMetricSpace Z) n).mp
        (hasdim_le.trans
          ((@CoarseSpace.asymptoticDim_le_natCast_iff Z₀
            (CoarseSpace.ofPseudoMetricSpace Z₀) n).mpr hasdim₀))
    have hwZ :
        @TopologicalSpace.topologicalWeight Z instZ.toUniformSpace.toTopologicalSpace ≤
          TopologicalSpace.topologicalWeight Y :=
      hw_le.trans (max_le hw₀ le_rfl)
    exact ⟨Z, instZ, g, h, hg, hh, hcomp, hasdimZ, hwZ⟩

/-- **Theorem 1.1 (, Mardesic factorization theorem for asymptotic
dimension)**: let `f : X → Y` be a coarsely continuous map between metric spaces. Then `f`
factors through coarsely continuous maps `g : X → Z` and `h : Z → Y` with `asdim Z ≤ asdim X`
and `w(Z) ≤ w(Y)`. -/
theorem mardesic_factorization {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsCoarselyContinuous f) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (g : X → Z) (h : Z → Y),
      IsCoarselyContinuous g ∧
      IsCoarselyContinuous h ∧
      f = h ∘ g ∧
      @CoarseSpace.asymptoticDim Z (CoarseSpace.ofPseudoMetricSpace Z) ≤
        @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) ∧
      TopologicalSpace.topologicalWeight Z ≤ TopologicalSpace.topologicalWeight Y := by
  by_cases hY_inf : Cardinal.aleph0 ≤ TopologicalSpace.topologicalWeight Y
  · cases hd : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) with
    | top =>
      refine ⟨Y, inferInstance, f, id, hf, isCoarselyContinuous_id, rfl, le_top, le_rfl⟩
    | coe n =>
      have hX : HasAsdimLE n X :=
        hasAsdimLE_iff_hasAsymptoticDimLE.mpr
          ((@CoarseSpace.asymptoticDim_le_natCast_iff X
            (CoarseSpace.ofPseudoMetricSpace X) n).mp hd.le)
      obtain ⟨Z, instZ, g, h, hg, hh, hcomp, hasdimZ, hwZ⟩ :=
        mardesic_factorization_of_hasAsdimLE hf hY_inf hX
      exact ⟨Z, instZ, g, h, hg, hh, hcomp,
        (@CoarseSpace.asymptoticDim_le_natCast_iff Z
          (CoarseSpace.ofPseudoMetricSpace Z) n).mpr hasdimZ, hwZ⟩
  · push Not at hY_inf
    obtain ⟨ℬ, hℬ, hℬcard⟩ := TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight Y
    have hℬ_fin : Finite ℬ := Cardinal.lt_aleph0_iff_finite.mp (hℬcard.trans_lt hY_inf)
    let sig : Y → Set ℬ := fun y ↦ {B : ℬ | y ∈ (B : Set Y)}
    have hsig_inj : Function.Injective sig := by
      intro y₁ y₂ heq
      by_contra hne
      have hdist : 0 < dist y₁ y₂ := dist_pos.mpr hne
      obtain ⟨B, hBℬ, hy₁B, hBsub⟩ :=
        hℬ.exists_subset_of_mem_open (Metric.mem_ball_self hdist) Metric.isOpen_ball
      have hmem : (⟨B, hBℬ⟩ : ℬ) ∈ sig y₁ := hy₁B
      rw [heq] at hmem
      have hlt : dist y₂ y₁ < dist y₁ y₂ := Metric.mem_ball.mp (hBsub hmem)
      rw [dist_comm] at hlt
      exact lt_irrefl _ hlt
    have hY_fin : Finite Y := Finite.of_injective sig hsig_inj
    let Z : Type u := Set.range f
    let g : X → Z := Set.rangeFactorization f
    let h : Z → Y := Subtype.val
    have hg : IsCoarselyContinuous g := by
      rw [isCoarselyContinuous_def]
      intro D hD 𝒰 h𝒰cov h𝒰bdd
      obtain ⟨S, hS₀, hS⟩ := hf D hD 𝒰 h𝒰cov h𝒰bdd
      refine ⟨S, hS₀, ?_⟩
      rw [Metric.isBoundedCover_def] at hS ⊢
      rintro _ ⟨U, hU, rfl⟩ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      exact hS (f '' U) (mem_image_of_mem (Set.image f) hU)
        (f x₁) (mem_image_of_mem f hx₁) (f x₂) (mem_image_of_mem f hx₂)
    have hh : IsCoarselyContinuous h := by
      rw [isCoarselyContinuous_def]
      intro D hD 𝒰 _ h𝒰bdd
      refine ⟨D, hD, ?_⟩
      rw [Metric.isBoundedCover_def] at h𝒰bdd ⊢
      rintro _ ⟨U, hU, rfl⟩ _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      exact h𝒰bdd U hU z₁ hz₁ z₂ hz₂
    have hZ_fin : Finite Z := Subtype.finite
    let _instFintypeZ : Fintype Z := Fintype.ofFinite Z
    have hasdimZ_zero : @CoarseSpace.asymptoticDim Z (CoarseSpace.ofPseudoMetricSpace Z) = 0 := by
      rw [@CoarseSpace.asymptoticDim_eq_zero_iff Z (CoarseSpace.ofPseudoMetricSpace Z),
        ← hasAsdimLE_iff_hasAsymptoticDimLE, hasAsdimLE_def]
      intro r _
      let D : ℝ := ∑ z₁ : Z, ∑ z₂ : Z, dist z₁ z₂
      have hD₀ : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      refine ⟨D, hD₀, fun _ ↦ {Set.univ}, ?_, ?_, ?_⟩
      · intro _
        rw [Metric.isBoundedCover_def]
        rintro _ rfl z₁ _ z₂ _
        have h1 : dist z₁ z₂ ≤ ∑ w : Z, dist z₁ w :=
          Finset.single_le_sum (f := fun w : Z ↦ dist z₁ w) (fun w _ ↦ dist_nonneg)
            (Finset.mem_univ z₂)
        have h2 : (∑ w : Z, dist z₁ w) ≤ ∑ u : Z, ∑ w : Z, dist u w :=
          Finset.single_le_sum (f := fun u : Z ↦ ∑ w : Z, dist u w)
            (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Finset.mem_univ z₁)
        exact h1.trans h2
      · intro _
        rw [Metric.isScaleDisjointFamily_iff]
        rintro U V hU hV hne
        rw [mem_singleton_iff.mp hU, mem_singleton_iff.mp hV] at hne
        exact (hne rfl).elim
      · rw [Metric.isCoverFamily_def]
        exact fun z ↦ ⟨Set.univ, mem_iUnion.mpr ⟨0, mem_singleton _⟩, mem_univ z⟩
    have hwZ : TopologicalSpace.topologicalWeight Z ≤ TopologicalSpace.topologicalWeight Y := by
      simpa only [Cardinal.lift_id] using
        TopologicalSpace.topologicalWeight_le_of_isEmbedding_lift
          (Topology.IsEmbedding.subtypeVal (p := (· ∈ Set.range f)))
    exact ⟨Z, inferInstance, g, h, hg, hh, rfl, hasdimZ_zero.le.trans bot_le, hwZ⟩

end Claim44AndTheorem11

end Papers.arxiv_2203_03274
