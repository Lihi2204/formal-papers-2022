module

public import Papers.arxiv_2209_02507.UnitSubBreadth
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counterexample to the Literal Statement of Proposition 3.11

Formalization of the 6-dimensional free 2-step nilpotent Lie algebra counterexample over any
field `K` showing that in Proposition 3.11 (`\label{prr3.10}`), the hypotheses `b(L) = 2`,
`b_A(L) = 1`, and `dim (L / C_L(A)) ≥ 2` allow `dim [L, L] = 3` (with `dim (A / Z(L)) = 1` and
`dim (L / Z(L)) = 3`).

## Main declarations

- `Papers.«arxiv-2209.02507».not_prr3_10`:
  6-dimensional free 2-step nilpotent Lie algebra on 3 generators over any field `K`, witnessing
  `b(L) = 2`, `b_A(L) = 1`, `dim (L / C_L(A)) = 2`, and `dim [L, L] = 3 ≠ 2`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2209.02507`, lines 565–606):
  Proposition 3.11 (`\label{prr3.10}`). In Case 2 (`C_L(A) = A`), lines 594–595 miswrite the
  sign of `dim (C_L(A) ∩ ker ad_x)` and conclude `dim [L, L] = 2`.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

section Counterexamples

private lemma span_singleton_le_of_mem {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {S : Submodule K L} {x : L} (hx : x ∈ S) : (K ∙ x) ≤ S :=
  (Submodule.span_singleton_le_iff_mem x S).mpr hx

private lemma inf_span_singleton_eq_bot {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (S : Submodule K L) {v : L} (hv : v ∉ S) : S ⊓ (K ∙ v) = ⊥ := by
  rw [eq_bot_iff]; intro w ⟨hwS, hwv⟩
  rcases Submodule.mem_span_singleton.mp hwv with ⟨c, rfl⟩
  by_cases hc : c = 0
  · simp [hc]
  · exfalso; exact hv (by simpa [hc] using S.smul_mem c⁻¹ hwS)

private lemma finrank_sup_span_singleton_eq {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [Module.Finite K L] (S : Submodule K L) {v : L} (hv : v ∉ S) :
    Module.finrank K ↥(S ⊔ (K ∙ v)) = Module.finrank K ↥S + 1 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0.symm ▸ S.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
  rw [inf_span_singleton_eq_bot S hv, finrank_bot, add_zero, finrank_span_singleton hv0] at h
  exact h

section
universe u

private def counterexampleBracket (K : Type u) [CommRing K] :
    ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K]
      ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) where
  toFun p :=
    { toFun := fun q ↦
        (0, ![p.1 0 * q.1 1 - p.1 1 * q.1 0,
              p.1 0 * q.1 2 - p.1 2 * q.1 0,
              p.1 1 * q.1 2 - p.1 2 * q.1 1])
      map_add' := fun q₁ q₂ ↦ Prod.ext (by simp)
        (funext fun i ↦ by fin_cases i <;> simp <;> ring)
      map_smul' := fun r q ↦ Prod.ext (by simp)
        (funext fun i ↦ by fin_cases i <;> simp <;> ring) }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ Prod.ext (by simp)
    (funext fun i ↦ by fin_cases i <;> simp <;> ring)
  map_smul' r p := LinearMap.ext fun q ↦ Prod.ext (by simp)
    (funext fun i ↦ by fin_cases i <;> simp <;> ring)

private lemma counterexampleBracket_apply (K : Type u) [CommRing K]
    (p q : (Fin 3 → K) × (Fin 3 → K)) :
    counterexampleBracket K p q =
      (0, ![p.1 0 * q.1 1 - p.1 1 * q.1 0,
            p.1 0 * q.1 2 - p.1 2 * q.1 0,
            p.1 1 * q.1 2 - p.1 2 * q.1 1]) := rfl

private instance counterexampleLieSuperalgebra (K : Type u) [CommRing K] :
    LieSuperalgebra K (purelyEvenGrading K ((Fin 3 → K) × (Fin 3 → K))) where
  bracket := counterexampleBracket K
  bracket_mem_grading {i j p q} hp hq := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · exact mem_purelyEvenGrading_zero K _ _
      · rw [(mem_purelyEvenGrading_one_iff (R := K) (M := _)).mp hq, map_zero]
        exact Submodule.zero_mem _
    · rw [(mem_purelyEvenGrading_one_iff (R := K) (M := _)).mp hp, map_zero,
        LinearMap.zero_apply]
      exact Submodule.zero_mem _
  bracket_skew {i j p q} hp hq := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · change counterexampleBracket K p q =
          -(koszulSign 0 0 • counterexampleBracket K q p)
        rw [koszulSign_zero_left, one_smul]
        apply eq_neg_of_add_eq_zero_left
        rw [counterexampleBracket_apply, counterexampleBracket_apply]
        exact Prod.ext (by simp) (funext fun k ↦ by fin_cases k <;> simp <;> ring)
      · rw [(mem_purelyEvenGrading_one_iff (R := K) (M := _)).mp hq, map_zero, map_zero,
          LinearMap.zero_apply, smul_zero, neg_zero]
    · rw [(mem_purelyEvenGrading_one_iff (R := K) (M := _)).mp hp, map_zero, map_zero,
        LinearMap.zero_apply, smul_zero, neg_zero]
  bracket_jacobi {i j r p q} _ _ := by
    have hbr0 (u v w : (Fin 3 → K) × (Fin 3 → K)) :
        counterexampleBracket K (counterexampleBracket K u v) w = 0 := by
      rw [counterexampleBracket_apply, counterexampleBracket_apply]
      refine Prod.ext rfl (funext fun k ↦ ?_)
      fin_cases k <;> simp
    have hbr0' (u v w : (Fin 3 → K) × (Fin 3 → K)) :
        counterexampleBracket K u (counterexampleBracket K v w) = 0 := by
      rw [counterexampleBracket_apply, counterexampleBracket_apply]
      refine Prod.ext rfl (funext fun k ↦ ?_)
      fin_cases k <;> simp
    change counterexampleBracket K r (counterexampleBracket K p q) =
      counterexampleBracket K (counterexampleBracket K r p) q +
        koszulSign i j • counterexampleBracket K p (counterexampleBracket K r q)
    rw [hbr0', hbr0, hbr0', smul_zero, add_zero]

/-- Counterexample to the literal statement of Proposition 3.11 (`\label{prr3.10}`): over any
field `K`, the 6-dimensional free 2-step nilpotent Lie algebra on 3 generators (with pure even
grading) satisfies `b(L) = 2`, `b_A(L) = 1`, and `dim (L / C_L(A)) = 2`, yet
`dim [L, L] = 3 ≠ 2`. -/
theorem not_prr3_10 (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ) (A : Submodule K L),
      IsNilpotent ℒ ∧ IsMaximalAbelianIdeal ℒ A ∧
        totalBreadth ℒ = 2 ∧ subTotalBreadth ℒ A = 1 ∧
        2 ≤ Module.finrank K (L ⧸ centralizerSubmodule ℒ (A : Set L)) ∧
        Module.finrank K (derivedSubmodule ℒ) ≠ 2 := by
  let ℒ := purelyEvenGrading K ((Fin 3 → K) × (Fin 3 → K))
  have hbr_apply (u v : (Fin 3 → K) × (Fin 3 → K)) :
      bracket ℒ u v = counterexampleBracket K u v := rfl
  let A : Submodule K ((Fin 3 → K) × (Fin 3 → K)) :=
    { carrier := {p | p.1 1 = 0 ∧ p.1 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hp hq ↦ ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
      smul_mem' := fun c _ hp ↦ ⟨by simp [hp.1], by simp [hp.2]⟩ }
  let e₀ : (Fin 3 → K) × (Fin 3 → K) := (![1, 0, 0], 0)
  let e₁ : (Fin 3 → K) × (Fin 3 → K) := (![0, 1, 0], 0)
  let e₂ : (Fin 3 → K) × (Fin 3 → K) := (![0, 0, 1], 0)
  let z₀ : (Fin 3 → K) × (Fin 3 → K) := (0, ![1, 0, 0])
  let z₁ : (Fin 3 → K) × (Fin 3 → K) := (0, ![0, 1, 0])
  let z₂ : (Fin 3 → K) × (Fin 3 → K) := (0, ![0, 0, 1])
  have he₀A : e₀ ∈ A := ⟨rfl, rfl⟩
  have hbr_e01 : bracket ℒ e₀ e₁ = z₀ := by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply, e₀, e₁, z₀];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₀, e₁, z₀])]
  have hbr_e02 : bracket ℒ e₀ e₂ = z₁ := by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply, e₀, e₂, z₁];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₀, e₂, z₁])]
  have hbr_e12 : bracket ℒ e₁ e₂ = z₂ := by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply, e₁, e₂, z₂];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₁, e₂, z₂])]
  have hbr_e10 : bracket ℒ e₁ e₀ = -z₀ := by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply, e₀, e₁, z₀];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₀, e₁, z₀])]
  have hN : IsNilpotent ℒ := ⟨2, by
    rw [eq_bot_iff, lowerCentralSeries_succ, bracketSubmodule_le_iff]
    intro p _ q hq
    have hq1 : q ∈ lowerCentralSeries ℒ 1 := hq
    rw [lowerCentralSeries_one_eq_derivedSubmodule] at hq1
    have hq_fst : q.1 = 0 := by
      have hle : derivedSubmodule ℒ ≤ LinearMap.ker (LinearMap.fst K (Fin 3 → K) (Fin 3 → K)) :=
        (derivedSubmodule_le_iff ℒ).mpr fun _ _ ↦ rfl
      exact hle hq1
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, hq_fst])]⟩
  have hA_ab : IsAbelianSubalgebra ℒ A := fun p hp q hq ↦ by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, hp.1, hp.2, hq.1, hq.2])]
  have hA : IsMaximalAbelianIdeal ℒ A := by
    refine ⟨(isGradedIdeal_iff ℒ).mpr ⟨fun i p hp ↦ ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩,
      hA_ab, fun B _ hBab hAB ↦ ?_⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · simpa [proj_of_mem_same ℒ (mem_purelyEvenGrading_zero K _ p)] using hp
      · rw [proj_of_mem_ne ℒ (mem_purelyEvenGrading_zero K _ p) (by decide)]; exact A.zero_mem
    · refine le_antisymm (fun b hbB ↦ ?_) hAB
      let b' := b - (b.1 0) • e₀ - (b.2 0) • z₀ - (b.2 1) • z₁ - (b.2 2) • z₂
      have hb'B : b' ∈ B :=
        B.sub_mem (B.sub_mem (B.sub_mem (B.sub_mem hbB
          (B.smul_mem _ (hAB he₀A))) (B.smul_mem _ (hAB ⟨rfl, rfl⟩)))
          (B.smul_mem _ (hAB ⟨rfl, rfl⟩))) (B.smul_mem _ (hAB ⟨rfl, rfl⟩))
      have h0 := hBab e₀ (hAB he₀A) b' hb'B
      have h1 : b.1 1 = 0 := by
        have := congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 0) h0
        simp only [hbr_apply, counterexampleBracket_apply] at this
        simpa [b', e₀, z₀, z₁, z₂, Matrix.vecHead, Matrix.vecTail] using this
      have h2 : b.1 2 = 0 := by
        have := congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 1) h0
        simp only [hbr_apply, counterexampleBracket_apply] at this
        simpa [b', e₀, z₀, z₁, z₂, Matrix.vecHead, Matrix.vecTail] using this
      exact ⟨h1, h2⟩
  have hCA : centralizerSubmodule ℒ (A : Set ((Fin 3 → K) × (Fin 3 → K))) = A := by
    refine le_antisymm (fun c hcC ↦ ?_)
      ((isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA_ab)
    have h0 := (mem_centralizerSubmodule_iff ℒ).mp hcC e₀ he₀A
    have h1 : c.1 1 = 0 := by
      have := congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 0) h0
      simpa [hbr_apply, counterexampleBracket_apply, e₀] using this
    have h2 : c.1 2 = 0 := by
      have := congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 1) h0
      simpa [hbr_apply, counterexampleBracket_apply, e₀] using this
    exact ⟨h1, h2⟩
  have hcodimC : 2 ≤ Module.finrank K
      (((Fin 3 → K) × (Fin 3 → K)) ⧸
        centralizerSubmodule ℒ (A : Set ((Fin 3 → K) × (Fin 3 → K)))) := by
    rw [hCA]
    let φ : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun p ↦ ![p.1 1, p.1 2]
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
    have hker : LinearMap.ker φ = A := by
      ext p; simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, A,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
        fun ⟨h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h1, h2]⟩
    have hsurj : Function.Surjective φ := fun v ↦
      ⟨(![0, v 0, v 1], 0), by ext i; fin_cases i <;> simp [φ]⟩
    have heq := ((Submodule.quotEquivOfEq _ _ hker).symm.trans
      (φ.quotKerEquivOfSurjective hsurj)).finrank_eq
    rw [heq, Module.finrank_pi]; norm_num
  have hz_indep (α β γ : K) (h : α • z₀ + β • z₁ + γ • z₂ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [z₀, z₁, z₂] using congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 0) h
    · simpa [z₀, z₁, z₂] using congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 1) h
    · simpa [z₀, z₁, z₂] using congrArg (fun p : (Fin 3 → K) × (Fin 3 → K) ↦ p.2 2) h
  have hz0_ne : z₀ ≠ 0 := fun h ↦ one_ne_zero (hz_indep 1 0 0 (by simp [h])).1
  have hz1_not_z0 : z₁ ∉ (K ∙ z₀) := fun hm ↦ by
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    exact neg_ne_zero.mpr one_ne_zero
      (hz_indep c (-1) 0 (by rw [hc, neg_one_smul, zero_smul]; abel)).2.1
  have hz2_not_z01 : z₂ ∉ (K ∙ z₀) ⊔ (K ∙ z₁) := fun hm ↦ by
    rcases Submodule.mem_sup.mp hm with ⟨y0, hy0, y1, hy1, hsum⟩
    rcases Submodule.mem_span_singleton.mp hy0 with ⟨c₀, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy1 with ⟨c₁, rfl⟩
    exact neg_ne_zero.mpr one_ne_zero (hz_indep c₀ c₁ (-1) (by rw [hsum, neg_one_smul]; abel)).2.2
  have hdim01 : Module.finrank K ↥((K ∙ z₀) ⊔ (K ∙ z₁)) = 2 := by
    rw [finrank_sup_span_singleton_eq (K ∙ z₀) hz1_not_z0, finrank_span_singleton hz0_ne]
  have hdim012 : Module.finrank K ↥(((K ∙ z₀) ⊔ (K ∙ z₁)) ⊔ (K ∙ z₂)) = 3 := by
    rw [finrank_sup_span_singleton_eq ((K ∙ z₀) ⊔ (K ∙ z₁)) hz2_not_z01, hdim01]
  have hbr_z (p z : (Fin 3 → K) × (Fin 3 → K)) (hz : z.1 = 0) : bracket ℒ p z = 0 := by
    ext k <;> [simp [hbr_apply, counterexampleBracket_apply];
      (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, hz])]
  have hb : totalBreadth ℒ = 2 := by
    refine le_antisymm ((totalBreadth_le_iff ℒ).mpr fun p ↦ ?_) ?_
    · rw [elemBreadth_def]
      have hspan_all (u v : (Fin 3 → K) × (Fin 3 → K))
          (hsp : LinearMap.range (ad ℒ p) ≤ (K ∙ u) ⊔ (K ∙ v)) :
          Module.finrank K (LinearMap.range (ad ℒ p)) ≤ 2 := by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (K ∙ v)
        have hu : Module.finrank K ↥(K ∙ u) ≤ 1 := by
          by_cases hu0 : u = 0
          · rw [hu0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
          · exact (finrank_span_singleton hu0).le
        have hv : Module.finrank K ↥(K ∙ v) ≤ 1 := by
          by_cases hv0 : v = 0
          · rw [hv0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
          · exact (finrank_span_singleton hv0).le
        have hmono := Submodule.finrank_mono hsp; omega
      have hq_decomp (q : (Fin 3 → K) × (Fin 3 → K)) :
          q = (q.1 0) • e₀ + (q.1 1) • e₁ + (q.1 2) • e₂ +
            (q.2 0) • z₀ + (q.2 1) • z₁ + (q.2 2) • z₂ := by
        ext k <;> (fin_cases k <;> simp [e₀, e₁, e₂, z₀, z₁, z₂])
      have hrel : (p.1 0) • bracket ℒ p e₀ + (p.1 1) • bracket ℒ p e₁ +
          (p.1 2) • bracket ℒ p e₂ = 0 := by
        ext k <;> [simp [hbr_apply, counterexampleBracket_apply];
          (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₀, e₁, e₂] <;> ring)]
      have hmem_of_e (u v : (Fin 3 → K) × (Fin 3 → K))
          (h0 : bracket ℒ p e₀ ∈ (K ∙ u) ⊔ (K ∙ v))
          (h1 : bracket ℒ p e₁ ∈ (K ∙ u) ⊔ (K ∙ v))
          (h2 : bracket ℒ p e₂ ∈ (K ∙ u) ⊔ (K ∙ v)) :
          LinearMap.range (ad ℒ p) ≤ (K ∙ u) ⊔ (K ∙ v) := by
        rintro _ ⟨q, rfl⟩; rw [hq_decomp q]
        simp only [ad_apply, map_add, map_smul,
          hbr_z p z₀ rfl, hbr_z p z₁ rfl, hbr_z p z₂ rfl, smul_zero, add_zero]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
      by_cases hp0 : p.1 0 ≠ 0
      · refine hspan_all (bracket ℒ p e₁) (bracket ℒ p e₂) (hmem_of_e _ _ ?_
          (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
        have he0 : bracket ℒ p e₀ =
            (-(p.1 0)⁻¹) • ((p.1 1) • bracket ℒ p e₁ + (p.1 2) • bracket ℒ p e₂) := by
          rw [add_assoc] at hrel
          have hs := congrArg (((p.1 0)⁻¹) • ·) (eq_neg_of_add_eq_zero_left hrel)
          simpa [smul_smul, inv_mul_cancel₀ hp0, add_comm] using hs
        rw [he0]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
      · push Not at hp0
        by_cases hp1 : p.1 1 ≠ 0
        · refine hspan_all (bracket ℒ p e₀) (bracket ℒ p e₂) (hmem_of_e _ _
            (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
          rw [hp0, zero_smul, zero_add] at hrel
          have he1 : bracket ℒ p e₁ = (-(p.1 1)⁻¹) • ((p.1 2) • bracket ℒ p e₂) := by
            have hs := congrArg (((p.1 1)⁻¹) • ·) (eq_neg_of_add_eq_zero_left hrel)
            simpa [smul_smul, inv_mul_cancel₀ hp1] using hs
          rw [he1]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
        · push Not at hp1
          refine hspan_all (bracket ℒ p e₀) (bracket ℒ p e₁) (hmem_of_e _ _
            (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) ?_)
          have he2 : bracket ℒ p e₂ = 0 := by
            ext k <;> [simp [hbr_apply, counterexampleBracket_apply];
              (fin_cases k <;> simp [hbr_apply, counterexampleBracket_apply, e₂, hp0, hp1])]
          rw [he2]; exact Submodule.zero_mem _
    · have hle : (K ∙ z₀) ⊔ (K ∙ z₁) ≤ LinearMap.range (ad ℒ e₀) :=
        sup_le (span_singleton_le_of_mem ⟨e₁, hbr_e01⟩) (span_singleton_le_of_mem ⟨e₂, hbr_e02⟩)
      have h2 : 2 ≤ elemBreadth ℒ e₀ := by
        rw [elemBreadth_def, ← hdim01]
        exact Submodule.finrank_mono hle
      exact h2.trans (elemBreadth_le_totalBreadth ℒ e₀)
  have hbA : subTotalBreadth ℒ A = 1 := by
    refine le_antisymm ((subTotalBreadth_le_iff ℒ).mpr fun p ↦ ?_) ?_
    · rw [subBreadthElem_def]
      have hle : LinearMap.range ((ad ℒ p).domRestrict A) ≤ (K ∙ bracket ℒ p e₀) := by
        rintro _ ⟨⟨a, haA⟩, rfl⟩
        have ha_eq : a = (a.1 0) • e₀ + (a.2 0) • z₀ + (a.2 1) • z₁ + (a.2 2) • z₂ := by
          ext k <;> (fin_cases k <;> simp [e₀, z₀, z₁, z₂, haA.1, haA.2])
        have hbr_a : bracket ℒ p a = (a.1 0) • bracket ℒ p e₀ := by
          conv_lhs => rw [ha_eq]
          simp only [map_add, map_smul, hbr_z p z₀ rfl, hbr_z p z₁ rfl, hbr_z p z₂ rfl,
            smul_zero, add_zero]
        change bracket ℒ p a ∈ (K ∙ bracket ℒ p e₀)
        rw [hbr_a]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (Submodule.finrank_mono hle).trans (by
        by_cases h0 : bracket ℒ p e₀ = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
        · exact (finrank_span_singleton h0).le)
    · have h1 : 1 ≤ subBreadthElem ℒ A e₁ := by
        rw [subBreadthElem_def, ← finrank_span_singleton (K := K) (neg_ne_zero.mpr hz0_ne)]
        exact Submodule.finrank_mono (span_singleton_le_of_mem ⟨⟨e₀, he₀A⟩, hbr_e10⟩)
      exact h1.trans (subBreadthElem_le_subTotalBreadth ℒ A e₁)
  have hsub_der : ((K ∙ z₀) ⊔ (K ∙ z₁)) ⊔ (K ∙ z₂) ≤ derivedSubmodule ℒ :=
    sup_le (sup_le (span_singleton_le_of_mem (hbr_e01 ▸ bracket_mem_derivedSubmodule ℒ e₀ e₁))
      (span_singleton_le_of_mem (hbr_e02 ▸ bracket_mem_derivedSubmodule ℒ e₀ e₂)))
      (span_singleton_le_of_mem (hbr_e12 ▸ bracket_mem_derivedSubmodule ℒ e₁ e₂))
  have hder_ge : 3 ≤ Module.finrank K (derivedSubmodule ℒ) :=
    hdim012.symm.trans_le (Submodule.finrank_mono hsub_der)
  exact ⟨(Fin 3 → K) × (Fin 3 → K), inferInstance, inferInstance, inferInstance,
    ℒ, inferInstance, inferInstance, A, hN, hA, hb, hbA, hcodimC, by omega⟩
end

end Counterexamples

end Papers.arxiv_2209_02507
