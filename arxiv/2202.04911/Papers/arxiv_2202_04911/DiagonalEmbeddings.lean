module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.LineActions
public import PaperLib.Dynamics.Circle.ProjectiveRigidity
public import Mathlib.Topology.CompactOpen

/-!
# Topologically Diagonal Embeddings and Militon Rigidity

This module formalizes Definition 4.2 (`IsTopologicallyDiagonalEmbedding`), Militon's rigidity
theorem for effective actions of $\widetilde{\mathrm{PSL}}(2, \mathbb{R})$ on $\mathbb{R}$,
and the resulting compact-open continuity of the one-parameter translation subgroup, under
standard Lean axioms.

## Main declarations

- `IsTopologicallyDiagonalEmbedding`: topologically diagonal embeddings of line homeomorphism
  subgroups.
- `lemma_4_3`: every injective homomorphism $\widetilde{\mathrm{PSL}}(2, \mathbb{R}) \to
  \mathrm{Homeo}(\mathbb{R})$ is a topologically diagonal embedding.
- `continuous_uncurry_of_isTopologicallyDiagonalEmbedding_addRightHom`, `corollary_4_4`:
  compact-open and pointwise continuity of the image of the translation subgroup.

## Source correspondence

- `main.tex` (Section 4):
  - Definition 4.2: `IsTopologicallyDiagonalEmbedding`.
  - `\label{mili}`: `lemma_4_3`.
  - `\label{continu}`: `corollary_4_4`.

-/

@[expose] public section

open Filter Function Set Topology
open scoped MatrixGroups

namespace Papers.arxiv_2202_04911

/-! ### Topologically Diagonal Embeddings and Militon's Theorem -/

section TopologicallyDiagonalEmbedding

/-- A homomorphism `φ : G →* (ℝ ≃ₜ ℝ)` is a *topologically diagonal
embedding* of `ρ : G →* (ℝ ≃ₜ ℝ)` if every `φ g` is orientation-preserving and `ℝ` contains
pairwise disjoint open subsets `I n` equipped with homeomorphisms `f n : ℝ ≃ₜ I n` such that
`φ g` acts as `f n ∘ ρ g ∘ (f n)⁻¹` on each `I n` and fixes all points outside `⋃ n, I n`. -/
def IsTopologicallyDiagonalEmbedding {G : Type*} [Group G] (ρ φ : G →* (ℝ ≃ₜ ℝ)) : Prop :=
  (∀ g, StrictMono (φ g)) ∧
    ∃ (ι : Type) (I : ι → Set ℝ) (f : ∀ n : ι, ℝ ≃ₜ I n),
      (∀ n, IsOpen (I n)) ∧ Pairwise (Function.onFun Disjoint I) ∧
      (∀ g n x (hx : x ∈ I n), φ g x = (f n (ρ g ((f n).symm ⟨x, hx⟩)) : ℝ)) ∧
      (∀ g x, (∀ n, x ∉ I n) → φ g x = x)

/-- Definitional unfolding of `IsTopologicallyDiagonalEmbedding`. -/
theorem isTopologicallyDiagonalEmbedding_def {G : Type*} [Group G] (ρ φ : G →* (ℝ ≃ₜ ℝ)) :
    IsTopologicallyDiagonalEmbedding ρ φ =
      ((∀ g, StrictMono (φ g)) ∧
        ∃ (ι : Type) (I : ι → Set ℝ) (f : ∀ n : ι, ℝ ≃ₜ I n),
          (∀ n, IsOpen (I n)) ∧ Pairwise (Function.onFun Disjoint I) ∧
          (∀ g n x (hx : x ∈ I n), φ g x = (f n (ρ g ((f n).symm ⟨x, hx⟩)) : ℝ)) ∧
          (∀ g x, (∀ n, x ∉ I n) → φ g x = x)) := rfl

/-- Logical characterization of `IsTopologicallyDiagonalEmbedding`. -/
@[simp, grind =]
theorem isTopologicallyDiagonalEmbedding_iff {G : Type*} [Group G] (ρ φ : G →* (ℝ ≃ₜ ℝ)) :
    IsTopologicallyDiagonalEmbedding ρ φ ↔
      ((∀ g, StrictMono (φ g)) ∧
        ∃ (ι : Type) (I : ι → Set ℝ) (f : ∀ n : ι, ℝ ≃ₜ I n),
          (∀ n, IsOpen (I n)) ∧ Pairwise (Function.onFun Disjoint I) ∧
          (∀ g n x (hx : x ∈ I n), φ g x = (f n (ρ g ((f n).symm ⟨x, hx⟩)) : ℝ)) ∧
          (∀ g x, (∀ n, x ∉ I n) → φ g x = x)) := Iff.rfl

private def homeomorphToUnitsCircleDeg1Lift (f : ℝ ≃ₜ ℝ) (hf : StrictMono f)
    (hper : ∀ x : ℝ, f (x + 1) = f x + 1) : Units CircleDeg1Lift where
  val := { toFun := f, monotone' := hf.monotone, map_add_one' := hper }
  inv :=
    { toFun := f.symm
      monotone' := fun a b hab ↦ by
        by_contra hlt; have := hf (not_le.mp hlt)
        rw [f.apply_symm_apply, f.apply_symm_apply] at this; exact hab.not_gt this
      map_add_one' := fun y ↦ f.injective (by rw [f.apply_symm_apply, hper, f.apply_symm_apply]) }
  val_inv := CircleDeg1Lift.ext fun x ↦ f.apply_symm_apply x
  inv_val := CircleDeg1Lift.ext fun x ↦ f.symm_apply_apply x

private lemma descend_toPSL2 {A : Type*} [Group A] (f : Dynamics.UniversalCoverPSL2 →* A)
    (hτ : f Dynamics.UniversalCoverPSL2.centralShift = 1) :
    ∃ F : PSL(2, ℝ) →* A, ∀ γ, F (Dynamics.UniversalCoverPSL2.toPSL2 γ) = f γ := by
  have hker : Dynamics.UniversalCoverPSL2.toPSL2.ker ≤ f.ker := by
    rw [Dynamics.UniversalCoverPSL2.ker_toPSL2, Subgroup.zpowers_le]; exact hτ
  let e := QuotientGroup.quotientKerEquivOfSurjective
    Dynamics.UniversalCoverPSL2.toPSL2 Dynamics.UniversalCoverPSL2.surjective_toPSL2
  refine ⟨(QuotientGroup.lift _ f hker).comp e.symm.toMonoidHom, fun γ ↦ ?_⟩
  have hq : e.symm (Dynamics.UniversalCoverPSL2.toPSL2 γ) = QuotientGroup.mk γ :=
    e.injective (by rw [MulEquiv.apply_symm_apply]; rfl)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]; rw [hq]; rfl

private lemma hom_circleDeg1Lift_eq_of_proj_eq
    (u v : Dynamics.UniversalCoverPSL2 →* Units CircleDeg1Lift)
    (h : ∀ γ, CircleDeg1Lift.toUnitAddCircleHomeo (u γ) =
      CircleDeg1Lift.toUnitAddCircleHomeo (v γ)) : u = v := by
  have hdiff_ker : ∀ γ : Dynamics.UniversalCoverPSL2,
      u γ * (v γ)⁻¹ ∈ MonoidHom.range CircleDeg1Lift.intShiftHom := fun γ ↦ by
    rw [← CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom, MonoidHom.mem_ker,
      map_mul, map_inv, h γ, mul_inv_cancel]
  let d : Dynamics.UniversalCoverPSL2 →* Multiplicative ℤ :=
    { toFun := fun γ ↦ Classical.choose (hdiff_ker γ)
      map_one' := CircleDeg1Lift.injective_intShiftHom (calc
        CircleDeg1Lift.intShiftHom (Classical.choose (hdiff_ker 1)) = u 1 * (v 1)⁻¹ :=
          Classical.choose_spec (hdiff_ker 1)
        _ = 1 * 1⁻¹ := by rw [map_one, map_one]
        _ = CircleDeg1Lift.intShiftHom 1 := by simp)
      map_mul' := fun γ₁ γ₂ ↦ CircleDeg1Lift.injective_intShiftHom (by
        let k₁ := Classical.choose (hdiff_ker γ₁); let k₂ := Classical.choose (hdiff_ker γ₂)
        let k₁₂ := Classical.choose (hdiff_ker (γ₁ * γ₂))
        have hk₁ : CircleDeg1Lift.intShiftHom k₁ = u γ₁ * (v γ₁)⁻¹ :=
          Classical.choose_spec (hdiff_ker γ₁)
        have hk₂ : CircleDeg1Lift.intShiftHom k₂ = u γ₂ * (v γ₂)⁻¹ :=
          Classical.choose_spec (hdiff_ker γ₂)
        have hk₁₂ : CircleDeg1Lift.intShiftHom k₁₂ = u (γ₁ * γ₂) * (v (γ₁ * γ₂))⁻¹ :=
          Classical.choose_spec (hdiff_ker (γ₁ * γ₂))
        have hcent := Subgroup.mem_center_iff.mp
          (CircleDeg1Lift.intShiftHom_mem_center k₂) (u γ₁)
        calc CircleDeg1Lift.intShiftHom k₁₂
          _ = u γ₁ * u γ₂ * ((v γ₂)⁻¹ * (v γ₁)⁻¹) := by rw [hk₁₂, map_mul, map_mul, mul_inv_rev]
          _ = u γ₁ * CircleDeg1Lift.intShiftHom k₂ * (v γ₁)⁻¹ := by rw [hk₂]; group
          _ = CircleDeg1Lift.intShiftHom k₂ * (u γ₁ * (v γ₁)⁻¹) := by rw [hcent]; group
          _ = CircleDeg1Lift.intShiftHom (k₁ * k₂) := by
            rw [← hk₁, ← map_mul, mul_comm k₂ k₁]) }
  have hd1 := Dynamics.UniversalCoverPSL2.hom_int_eq_one d
  ext γ : 1; have hspec := Classical.choose_spec (hdiff_ker γ)
  have hdγ : d γ = 1 := by rw [hd1]; rfl
  change Classical.choose (hdiff_ker γ) = 1 at hdγ; rw [hdγ, map_one] at hspec
  exact eq_of_mul_inv_eq_one hspec.symm

private lemma strictMono_of_hom_universalCoverPSL2
    (φ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ)) (γ : Dynamics.UniversalCoverPSL2) :
    StrictMono (φ γ) := by
  have hdich : ∀ f : ℝ ≃ₜ ℝ, StrictMono f ∨ StrictAnti f :=
    fun f ↦ f.continuous.strictMono_of_inj f.injective
  have hnot : ∀ f : ℝ ≃ₜ ℝ, StrictMono f → StrictAnti f → False :=
    fun f hm ha ↦ lt_asymm (hm zero_lt_one) (ha zero_lt_one)
  let sgn : (ℝ ≃ₜ ℝ) →* ℤˣ :=
    { toFun := fun f ↦ @ite _ (StrictMono f) (Classical.propDecidable _) 1 (-1)
      map_one' := by
        classical
        exact ite_eq_left fun _ _ h ↦ h
      map_mul' := fun f g ↦ by
        classical
        rcases hdich f with hf | hf <;> rcases hdich g with hg | hg
        · have hfg : StrictMono (f * g) := fun _ _ hab ↦ hf (hg hab)
          simp [hf, hg, hfg]
        · have hfg : StrictAnti (f * g) := fun _ _ hab ↦ hf (hg hab)
          have hnm : ¬ StrictMono (f * g) := fun hm ↦ hnot (f * g) hm hfg
          have hng : ¬ StrictMono g := fun hm ↦ hnot g hm hg
          simp [hf, hng, hnm]
        · have hfg : StrictAnti (f * g) := fun _ _ hab ↦ hf (hg hab)
          have hnm : ¬ StrictMono (f * g) := fun hm ↦ hnot (f * g) hm hfg
          have hnf : ¬ StrictMono f := fun hm ↦ hnot f hm hf
          simp [hnf, hg, hnm]
        · have hfg : StrictMono (f * g) := fun _ _ hab ↦ hf (hg hab)
          have hnf : ¬ StrictMono f := fun hm ↦ hnot f hm hf
          have hng : ¬ StrictMono g := fun hm ↦ hnot g hm hg
          simp [hnf, hng, hfg] }
  let τ := Dynamics.UniversalCoverPSL2.centralShift
  let w := Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd (1 / 2 : ℝ))
  have hw2 : w ^ 2 = τ := by
    dsimp only [w, τ]; rw [Dynamics.UniversalCoverPSL2.centralShift_def, ← map_pow]
    congr 1; exact Multiplicative.toAdd.injective (by simp)
  have hτ : (sgn.comp φ) τ = 1 := by
    rw [← hw2, map_pow]
    rcases Int.units_eq_one_or ((sgn.comp φ) w) with h | h <;> simp [h]
  obtain ⟨F, hF⟩ := descend_toPSL2 (sgn.comp φ) hτ
  have hF_eq_one : F = 1 := by
    have _ : IsSimpleGroup PSL(2, ℝ) := Dynamics.UniversalCoverPSL2.isSimpleGroup_psl2Real
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal F.ker with hbot | htop
    · exfalso; have hinj := (MonoidHom.ker_eq_bot_iff F).mp hbot
      let v := Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd (1 / 3 : ℝ))
      have hv3 : v ^ 3 = τ := by
        dsimp only [v, τ]; rw [Dynamics.UniversalCoverPSL2.centralShift_def, ← map_pow]
        congr 1; exact Multiplicative.toAdd.injective (by
          rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]; norm_num)
      have hFv3 : (F (Dynamics.UniversalCoverPSL2.toPSL2 v)) ^ 3 = 1 := by
        rw [← map_pow, ← map_pow, hv3, hF, hτ]
      have hFv : F (Dynamics.UniversalCoverPSL2.toPSL2 v) = 1 := by
        rcases Int.units_eq_one_or (F (Dynamics.UniversalCoverPSL2.toPSL2 v)) with h | h
        · exact h
        · rw [h] at hFv3; exact absurd hFv3 (by decide)
      have hv1 : Dynamics.UniversalCoverPSL2.toPSL2 v = 1 := hinj (hFv.trans (map_one F).symm)
      have hmem : v ∈ Dynamics.UniversalCoverPSL2.toPSL2.ker := hv1
      rw [Dynamics.UniversalCoverPSL2.ker_toPSL2, Subgroup.mem_zpowers_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have h0 := congr_arg
        (fun δ : Dynamics.UniversalCoverPSL2 ↦ ((δ : Units CircleDeg1Lift) : CircleDeg1Lift) 0) hk
      rw [Dynamics.UniversalCoverPSL2.centralShift_zpow_apply,
        Dynamics.UniversalCoverPSL2.translate_ofAdd_apply] at h0
      have h3 : (3 * k : ℤ) = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
      omega
    · apply MonoidHom.ext; intro q; exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top q)
  have hsgn : sgn (φ γ) = 1 := by
    change (sgn.comp φ) γ = 1
    rw [← hF γ, hF_eq_one]; rfl
  classical
  by_contra hns
  have hne : sgn (φ γ) = -1 := ite_eq_right hns
  rw [hsgn] at hne
  exact absurd hne (by decide)

/-- Militon's rigidity theorem: every injective homomorphism
`φ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ)` is a topologically diagonal embedding of
`Dynamics.UniversalCoverPSL2.toHomeomorphHom`. -/
theorem lemma_4_3 (φ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ))
    (hφ : Function.Injective φ) :
    IsTopologicallyDiagonalEmbedding Dynamics.UniversalCoverPSL2.toHomeomorphHom φ := by
  have hstrict : ∀ γ : Dynamics.UniversalCoverPSL2, StrictMono (φ γ) :=
    strictMono_of_hom_universalCoverPSL2 φ
  refine ⟨hstrict, ?_⟩
  let τ := Dynamics.UniversalCoverPSL2.centralShift
  let Fset : Set ℝ := {x : ℝ | φ τ x = x}; let U : Set ℝ := {x : ℝ | φ τ x ≠ x}
  have hU_open : IsOpen U := (isClosed_eq (φ τ).continuous continuous_id).isOpen_compl
  have hτ_ne : τ ≠ 1 := fun h1 ↦ by
    have h0 := congr_arg
      (fun γ : Dynamics.UniversalCoverPSL2 ↦ ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) 0) h1
    dsimp only [τ] at h0
    rw [Dynamics.UniversalCoverPSL2.centralShift_def,
      Dynamics.UniversalCoverPSL2.translate_ofAdd_apply] at h0
    change (0 : ℝ) + 1 = 0 at h0; norm_num at h0
  have hU_ne : U.Nonempty := by
    by_contra hE; apply hτ_ne; apply hφ; rw [map_one]
    ext x; by_contra hx; exact hE ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hU_ne
  let I₀ : Set ℝ := connectedComponentIn U x₀
  have hpres_F : ∀ (γ : Dynamics.UniversalCoverPSL2) (x : ℝ), x ∈ Fset → φ γ x ∈ Fset :=
    fun γ x hx ↦ by
      have hc := DFunLike.congr_fun (show φ γ * φ τ = φ τ * φ γ by
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp
          Dynamics.UniversalCoverPSL2.centralShift_mem_center γ]) x
      change φ γ (φ τ x) = φ τ (φ γ x) at hc; change φ τ (φ γ x) = φ γ x; rw [← hc, hx]
  let actF : Dynamics.UniversalCoverPSL2 →* Equiv.Perm Fset :=
    { toFun := fun γ ↦
        { toFun := fun x ↦ ⟨φ γ x.1, hpres_F γ x.1 x.2⟩
          invFun := fun y ↦ ⟨(φ γ).symm y.1, by have h := hpres_F γ⁻¹ y.1 y.2; rwa [map_inv] at h⟩
          left_inv := fun x ↦ Subtype.ext ((φ γ).symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((φ γ).apply_symm_apply y.1) }
      map_one' := by ext ⟨x, hx⟩; change (φ 1 x) = x; simp
      map_mul' := fun γ₁ γ₂ ↦ by
        ext ⟨x, hx⟩; change φ (γ₁ * γ₂) x = φ γ₁ (φ γ₂ x); rw [map_mul, Homeomorph.mul_apply] }
  obtain ⟨barActF, hbarActF⟩ := descend_toPSL2 actF (by ext ⟨x, hx⟩; exact hx)
  have hbarActF_eq_one : barActF = 1 := by
    have _ : IsSimpleGroup PSL(2, ℝ) := Dynamics.UniversalCoverPSL2.isSimpleGroup_psl2Real
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal barActF.ker with hbot | htop
    · exfalso; have hinj := (MonoidHom.ker_eq_bot_iff barActF).mp hbot
      let w := Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd (1 / 2 : ℝ))
      have hw2 : w ^ 2 = τ := by
        dsimp only [w, τ]; rw [Dynamics.UniversalCoverPSL2.centralShift_def, ← map_pow]
        congr 1; exact Multiplicative.toAdd.injective (by simp)
      have hw_ne : Dynamics.UniversalCoverPSL2.toPSL2 w ≠ 1 := fun hw1 ↦ by
        have hmem : w ∈ Dynamics.UniversalCoverPSL2.toPSL2.ker := hw1
        rw [Dynamics.UniversalCoverPSL2.ker_toPSL2, Subgroup.mem_zpowers_iff] at hmem
        obtain ⟨k, hk⟩ := hmem
        have h0 := congr_arg
          (fun γ : Dynamics.UniversalCoverPSL2 ↦ ((γ : Units CircleDeg1Lift) : CircleDeg1Lift) 0) hk
        rw [Dynamics.UniversalCoverPSL2.centralShift_zpow_apply,
          Dynamics.UniversalCoverPSL2.translate_ofAdd_apply] at h0
        have h2 : (2 * k : ℤ) = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
        omega
      have hbar_w : barActF (Dynamics.UniversalCoverPSL2.toPSL2 w) = 1 := by
        rw [hbarActF]; ext ⟨x, hx⟩
        exact (fix_sq_iff_of_strictMono (hstrict w) x).mp (by rw [← map_pow, hw2]; exact hx)
      exact hw_ne (hinj (hbar_w.trans (map_one barActF).symm))
    · apply MonoidHom.ext; intro q; exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top q)
  have hfix_F : ∀ (γ : Dynamics.UniversalCoverPSL2) (x : ℝ), x ∈ Fset → φ γ x = x := fun γ x hx ↦
    congr_arg (fun p : Equiv.Perm Fset ↦ (p ⟨x, hx⟩).1)
      ((hbarActF γ).symm.trans (by rw [hbarActF_eq_one]))
  let U' : Type := {y : U // connectedComponentIn U y.1 ≠ I₀}
  let s' : Setoid U' :=
    { r := fun a b ↦ connectedComponentIn U a.1.1 = connectedComponentIn U b.1.1
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let ι : Type := Option (Quotient s')
  let I : ι → Set ℝ := fun n ↦ match n with
    | none => I₀
    | some q => connectedComponentIn U (Quotient.out q).1.1
  have comp_disj : ∀ {a b : ℝ}, connectedComponentIn U a ≠ connectedComponentIn U b →
      Disjoint (connectedComponentIn U a) (connectedComponentIn U b) := fun {a b} hne ↦
    disjoint_left.mpr fun z hza hzb ↦ hne ((connectedComponentIn_eq hza).trans
      (connectedComponentIn_eq hzb).symm)
  have hI_open : ∀ n : ι, IsOpen (I n) := fun n ↦ by
    cases n <;> exact hU_open.connectedComponentIn
  have hI_disj : Pairwise (Function.onFun Disjoint I) := fun n m hnm ↦ by
    rw [Function.onFun]
    cases n with
    | none =>
      cases m with
      | none => exact absurd rfl hnm
      | some q => exact comp_disj (Quotient.out q).2.symm
    | some q₁ =>
      cases m with
      | none => exact comp_disj (Quotient.out q₁).2
      | some q₂ =>
        exact comp_disj fun heq ↦ hnm (congrArg some (by
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound heq))
  have houtside : ∀ (γ : Dynamics.UniversalCoverPSL2) (x : ℝ), (∀ n : ι, x ∉ I n) → φ γ x = x :=
    fun γ x hnot ↦ by
      by_cases hxU : x ∈ U
      · by_cases heq : connectedComponentIn U x = I₀
        · exact absurd
            (show x ∈ I none by change x ∈ I₀; rw [← heq]; exact mem_connectedComponentIn hxU)
            (hnot none)
        · refine absurd ?_ (hnot (some (Quotient.mk s' ⟨⟨x, hxU⟩, heq⟩)))
          have hrel : s'.r (Quotient.out (Quotient.mk s' ⟨⟨x, hxU⟩, heq⟩)) ⟨⟨x, hxU⟩, heq⟩ :=
            Quotient.exact (Quotient.out_eq _)
          change x ∈ connectedComponentIn U (Quotient.out (Quotient.mk s' ⟨⟨x, hxU⟩, heq⟩)).1.1
          rw [hrel]; exact mem_connectedComponentIn hxU
      · exact hfix_F γ x (not_not.mp hxU)
  have hcomp_pt : ∀ (z : ℝ) (hz : z ∈ U), ∃ f_z : ℝ ≃ₜ connectedComponentIn U z,
      ∀ γ (x : ℝ) (hx : x ∈ connectedComponentIn U z), φ γ x =
        (f_z (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ ((f_z).symm ⟨x, hx⟩)) : ℝ) := by
    intro z hz
    have hI_img : ∀ γ, φ γ '' connectedComponentIn U z = connectedComponentIn U z := fun γ ↦
      strictMono_image_eq_of_fix_compl hU_open hz (hstrict γ)
        fun w hw ↦ hfix_F γ w (not_not.mp hw)
    let φ_n :
        Dynamics.UniversalCoverPSL2 →* (connectedComponentIn U z ≃ₜ connectedComponentIn U z) :=
      { toFun := fun γ ↦ restrictHomeo (φ γ) (connectedComponentIn U z) (hI_img γ)
        map_one' := by ext ⟨x, hx⟩; simp [restrictHomeo_apply]
        map_mul' := fun γ₁ γ₂ ↦ by
          ext ⟨x, hx⟩; simp [Homeomorph.mul_apply, restrictHomeo_apply] }
    obtain ⟨e_n, _⟩ := Real.exists_homeomorph_connectedComponentIn_of_isOpen hU_open hz
    let ψ₀ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ) :=
      { toFun := fun γ ↦ e_n.trans ((φ_n γ).trans e_n.symm)
        map_one' := by ext t; simp
        map_mul' := fun γ₁ γ₂ ↦ by ext t; simp [Homeomorph.mul_apply] }
    have hψ₀_τ_free : ∀ t : ℝ, ψ₀ τ t ≠ t := fun t ht ↦ by
      have he := congr_arg e_n ht; change e_n (e_n.symm (φ_n τ (e_n t))) = e_n t at he
      rw [e_n.apply_symm_apply] at he
      exact connectedComponentIn_subset U _ (e_n t).2 (congr_arg Subtype.val he)
    obtain ⟨h₀, hh₀⟩ := (ψ₀ τ).exists_conj_addRight_one_of_forall_ne hψ₀_τ_free
    let e₁ : ℝ ≃ₜ connectedComponentIn U z := h₀.symm.trans e_n
    let ψ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ) :=
      { toFun := fun γ ↦ conjHomeo h₀ (ψ₀ γ)
        map_one' := by ext t; simp [conjHomeo_apply]
        map_mul' := fun γ₁ γ₂ ↦ by rw [map_mul, conjHomeo_mul] }
    have hψ_τ : ∀ t : ℝ, ψ τ t = t + 1 := hh₀
    have hψ_strict : ∀ γ, StrictMono (ψ γ) :=
      strictMono_of_hom_universalCoverPSL2 ψ
    have hψ_per : ∀ γ (t : ℝ), ψ γ (t + 1) = ψ γ t + 1 := fun γ t ↦ by
      have hc := DFunLike.congr_fun (show ψ γ * ψ τ = ψ τ * ψ γ by
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp
          Dynamics.UniversalCoverPSL2.centralShift_mem_center γ]) t
      rw [Homeomorph.mul_apply, Homeomorph.mul_apply, hψ_τ, hψ_τ] at hc; exact hc
    let u : Dynamics.UniversalCoverPSL2 →* Units CircleDeg1Lift :=
      { toFun := fun γ ↦ homeomorphToUnitsCircleDeg1Lift (ψ γ) (hψ_strict γ) (hψ_per γ)
        map_one' := Units.ext (CircleDeg1Lift.ext fun t ↦ by change ψ 1 t = t; rw [map_one]; rfl)
        map_mul' := fun γ₁ γ₂ ↦ Units.ext (CircleDeg1Lift.ext fun t ↦ by
          change ψ (γ₁ * γ₂) t = ψ γ₁ (ψ γ₂ t); rw [map_mul, Homeomorph.mul_apply]) }
    let ρ_pre := CircleDeg1Lift.toUnitAddCircleHomeo.comp u
    have hρ_pre_τ : ρ_pre τ = 1 := by
      dsimp only [ρ_pre, MonoidHom.comp_apply]; rw [CircleDeg1Lift.toUnitAddCircleHomeo_eq_one_iff]
      refine ⟨1, Units.ext (CircleDeg1Lift.ext fun t ↦ ?_)⟩
      rw [CircleDeg1Lift.intShiftHom_apply, Int.cast_one, add_comm]; exact hψ_τ t
    obtain ⟨ρ_circ, hρ_circ⟩ := descend_toPSL2 ρ_pre hρ_pre_τ
    have hρ_circ_ne : ρ_circ ≠ 1 := fun h1 ↦ by
      have hu1 := hom_circleDeg1Lift_eq_of_proj_eq u 1 fun γ ↦ by
        dsimp only [MonoidHom.one_apply]; rw [map_one]
        change ρ_pre γ = 1; rw [← hρ_circ γ, h1]; rfl
      have h0 : ((u τ : Units CircleDeg1Lift) : CircleDeg1Lift) 0 = 0 := by rw [hu1]; rfl
      have h0' : ((u τ : Units CircleDeg1Lift) : CircleDeg1Lift) 0 = 1 := by
        change ψ τ 0 = 1; rw [hψ_τ 0, zero_add]
      linarith
    obtain ⟨h_circ, hh_circ⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_conj_circleActionHom ρ_circ hρ_circ_ne
    have hH_ex : ∃ H : ℝ ≃ₜ ℝ, Dynamics.IsCircleMapLift H h_circ ∧
        ((StrictMono H ∧ ∀ x : ℝ, H (x + 1) = H x + 1) ∨
         (StrictAnti H ∧ ∀ x : ℝ, H (x + 1) = H x - 1)) := by
      rcases Dynamics.hasDegPosOneLift_or_hasDegNegOneLift h_circ with
        ⟨H, hL, hsm, hper⟩ | ⟨H, hL, hsa, hper⟩
      · exact ⟨H, hL, Or.inl ⟨hsm, hper⟩⟩
      · exact ⟨H, hL, Or.inr ⟨hsa, hper⟩⟩
    obtain ⟨H, hHL, hH_deg⟩ := hH_ex
    have hL_strict : ∀ γ : Dynamics.UniversalCoverPSL2,
        StrictMono (conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ)) := fun γ ↦ by
      have hg := Dynamics.UniversalCoverPSL2.strictMono_toHomeomorphHom γ
      rcases hH_deg with ⟨hsm, _⟩ | ⟨hsa, _⟩
      · exact hsm.comp (hg.comp fun a b hab ↦ by
          by_contra hle; have h1 := hsm.monotone (not_lt.mp hle)
          change H (H.symm b) ≤ H (H.symm a) at h1
          rw [H.apply_symm_apply, H.apply_symm_apply] at h1; exact hab.not_ge h1)
      · exact fun a b hab ↦ hsa (hg (by
          by_contra hle; have h1 := hsa.antitone (not_lt.mp hle)
          change H (H.symm b) ≤ H (H.symm a) at h1
          rw [H.apply_symm_apply, H.apply_symm_apply] at h1; exact hab.not_ge h1))
    have hL_per : ∀ γ (x : ℝ),
        conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ) (x + 1) =
          conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ) x + 1 := fun γ x ↦ by
      have hγ_per : ∀ y : ℝ, Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (y + 1) =
          Dynamics.UniversalCoverPSL2.toHomeomorphHom γ y + 1 := fun y ↦ by
        rw [Dynamics.UniversalCoverPSL2.toHomeomorphHom_apply,
          Dynamics.UniversalCoverPSL2.toHomeomorphHom_apply, CircleDeg1Lift.map_add_one]
      rcases hH_deg with ⟨_, hper⟩ | ⟨_, hper⟩
      · have hsymm : H.symm (x + 1) = H.symm x + 1 :=
          H.injective (by rw [H.apply_symm_apply, hper, H.apply_symm_apply])
        change H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm (x + 1))) =
          H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm x)) + 1
        rw [hsymm, hγ_per, hper]
      · have hsymm : H.symm (x + 1) = H.symm x - 1 := H.injective (by
          have h1 := hper (H.symm x - 1); rw [sub_add_cancel, H.apply_symm_apply] at h1
          rw [H.apply_symm_apply]; linarith)
        have hg_sub : ∀ y : ℝ, Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (y - 1) =
            Dynamics.UniversalCoverPSL2.toHomeomorphHom γ y - 1 := fun y ↦ by
          have h1 := hγ_per (y - 1); rw [sub_add_cancel] at h1; linarith
        have hH_sub : ∀ y : ℝ, H (y - 1) = H y + 1 := fun y ↦ by
          have h1 := hper (y - 1); rw [sub_add_cancel] at h1; linarith
        change H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm (x + 1))) =
          H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm x)) + 1
        rw [hsymm, hg_sub, hH_sub]
    let L : Dynamics.UniversalCoverPSL2 →* Units CircleDeg1Lift :=
      { toFun := fun γ ↦ homeomorphToUnitsCircleDeg1Lift
          (conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ)) (hL_strict γ) (hL_per γ)
        map_one' := Units.ext (CircleDeg1Lift.ext fun x ↦ by
          change (conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom 1)) x = x
          rw [map_one, conjHomeo_apply]; simp)
        map_mul' := fun γ₁ γ₂ ↦ Units.ext (CircleDeg1Lift.ext fun x ↦ by
          change conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom (γ₁ * γ₂)) x =
            conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ₁)
              (conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ₂) x)
          rw [map_mul, conjHomeo_mul, Homeomorph.mul_apply]) }
    have huL := hom_circleDeg1Lift_eq_of_proj_eq u L fun γ ↦ by
      symm; ext w; induction w using QuotientAddGroup.induction_on with | H x =>
      rw [CircleDeg1Lift.toUnitAddCircleHomeo_coe]
      change ((H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm x)) : ℝ) : UnitAddCircle) =
        ρ_pre γ (x : UnitAddCircle)
      rw [hHL.semiconj.eq]
      have hsymm_coe : ((H.symm x : ℝ) : UnitAddCircle) = h_circ.symm (x : UnitAddCircle) :=
        h_circ.injective (by rw [h_circ.apply_symm_apply, ← hHL.semiconj.eq, H.apply_symm_apply])
      have hact : ((Dynamics.UniversalCoverPSL2.toHomeomorphHom γ (H.symm x) : ℝ) :
          UnitAddCircle) = Matrix.ProjectiveSpecialLinearGroup.circleActionHom
            (Dynamics.UniversalCoverPSL2.toPSL2 γ) (h_circ.symm (x : UnitAddCircle)) := by
        rw [← hsymm_coe, Matrix.ProjectiveSpecialLinearGroup.circleActionHom_toPSL2,
          CircleDeg1Lift.toUnitAddCircleHomeo_coe]; rfl
      rw [hact]
      have hc := congr_arg (fun f : UnitAddCircle ≃ₜ UnitAddCircle ↦ f (x : UnitAddCircle))
        (hh_circ (Dynamics.UniversalCoverPSL2.toPSL2 γ))
      simp only [Homeomorph.mul_apply] at hc
      have hsymm_eq : h_circ⁻¹ (x : UnitAddCircle) = h_circ.symm (x : UnitAddCircle) := rfl
      rw [hsymm_eq] at hc; rw [← hc, hρ_circ γ]
    refine ⟨H.trans e₁, fun γ x hx ↦ ?_⟩
    have huL_pt := congr_arg (fun w : Units CircleDeg1Lift ↦
      (w : CircleDeg1Lift) (e₁.symm ⟨x, hx⟩)) (DFunLike.congr_fun huL γ)
    dsimp only [u, L, homeomorphToUnitsCircleDeg1Lift] at huL_pt
    have h1 : ψ γ (e₁.symm ⟨x, hx⟩) =
        conjHomeo H (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ) (e₁.symm ⟨x, hx⟩) := huL_pt
    have h2 : ψ γ (e₁.symm ⟨x, hx⟩) =
        e₁.symm ⟨φ γ x, by rw [← hI_img γ]; exact mem_image_of_mem _ hx⟩ := by
      change e₁.symm (φ_n γ (e₁ (e₁.symm ⟨x, hx⟩))) = _
      rw [e₁.apply_symm_apply]; rfl
    rw [h2, conjHomeo_apply] at h1
    have h3 := congr_arg (fun y : ℝ ↦ (e₁ y).1) h1
    rw [congr_arg Subtype.val (e₁.apply_symm_apply _)] at h3; exact h3
  have hcomp_conj : ∀ n : ι, ∃ f_n : ℝ ≃ₜ I n, ∀ γ (x : ℝ) (hx : x ∈ I n),
      φ γ x = (f_n (Dynamics.UniversalCoverPSL2.toHomeomorphHom γ ((f_n).symm ⟨x, hx⟩)) : ℝ) :=
    fun n ↦ match n with
      | none => hcomp_pt x₀ hx₀
      | some q => hcomp_pt (Quotient.out q).1.1 (Quotient.out q).1.2
  choose f hf using hcomp_conj
  exact ⟨ι, I, f, hI_open, hI_disj, fun γ n x hx ↦ hf n γ x hx, houtside⟩

end TopologicallyDiagonalEmbedding

/-! ### Continuity of the One-Parameter Translation Subgroup -/

section ContinuityCorollary

/-- Uncurried joint continuity for a topologically diagonal embedding of
`Homeomorph.addRightHom`. -/
theorem continuous_uncurry_of_isTopologicallyDiagonalEmbedding_addRightHom
    {ψ : Multiplicative ℝ →* (ℝ ≃ₜ ℝ)}
    (hdiag : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom ψ) :
    Continuous (fun p : ℝ × ℝ ↦ ψ (Multiplicative.ofAdd p.1) p.2) := by
  rcases hdiag with ⟨_, ι, I, f, hI_open, _, hf, houtside⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ ψ (Multiplicative.ofAdd p.1) p.2
  rw [continuous_iff_continuousAt]; intro ⟨a₀, x₀⟩
  by_cases hx₀ : ∃ n : ι, x₀ ∈ I n
  · obtain ⟨n, hn⟩ := hx₀
    have hcomp : ContinuousAt (fun p : ℝ × I n ↦
        (f n (Homeomorph.addRightHom (Multiplicative.ofAdd p.1) ((f n).symm p.2)) : ℝ))
        (a₀, ⟨x₀, hn⟩) :=
      (continuous_subtype_val.comp ((f n).continuous.comp
        (((f n).symm.continuous.comp continuous_snd).add continuous_fst))).continuousAt
    rw [Metric.continuousAt_iff] at hcomp ⊢; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hcomp ε hε
    obtain ⟨r, hr, hI_ball⟩ := Metric.isOpen_iff.mp (hI_open n) x₀ hn
    refine ⟨min δ r, lt_min hδ hr, fun ⟨a, x⟩ hax ↦ ?_⟩
    have hxI : x ∈ I n := hI_ball
      ((le_max_right (dist a a₀) (dist x x₀)).trans_lt (hax.trans_le (min_le_right _ _)))
    have hres := hball (show dist (a, (⟨x, hxI⟩ : I n)) (a₀, ⟨x₀, hn⟩) < δ by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(le_max_left _ _).trans_lt (hax.trans_le (min_le_left _ _)),
        (le_max_right _ _).trans_lt (hax.trans_le (min_le_left _ _))⟩)
    dsimp only at hres
    simpa only [G, hf (Multiplicative.ofAdd a) n x hxI, hf (Multiplicative.ofAdd a₀) n x₀ hn]
      using hres
  · push Not at hx₀
    have hG0' : (ψ (Multiplicative.ofAdd a₀)) x₀ = x₀ := houtside _ x₀ hx₀
    let T_lo := ψ (Multiplicative.ofAdd (a₀ - 1)); let T_hi := ψ (Multiplicative.ofAdd (a₀ + 1))
    have hlo0 : T_lo x₀ = x₀ := houtside _ x₀ hx₀; have hhi0 : T_hi x₀ = x₀ := houtside _ x₀ hx₀
    have hsqueeze : ∀ (a : ℝ), |a - a₀| < 1 → ∀ x : ℝ,
        min (T_lo x) (T_hi x) ≤ G (a, x) ∧ G (a, x) ≤ max (T_lo x) (T_hi x) := fun a ha x ↦ by
      have ha_lo : a₀ - 1 < a := by linarith [(abs_lt.mp ha).1]
      have ha_hi : a < a₀ + 1 := by linarith [(abs_lt.mp ha).2]
      by_cases hx : ∃ n : ι, x ∈ I n
      · obtain ⟨n, hn⟩ := hx
        rw [show G (a, x) = (f n ((f n).symm ⟨x, hn⟩ + a) : ℝ) from hf _ n x hn,
          show T_lo x = (f n ((f n).symm ⟨x, hn⟩ + (a₀ - 1)) : ℝ) from hf _ n x hn,
          show T_hi x = (f n ((f n).symm ⟨x, hn⟩ + (a₀ + 1)) : ℝ) from hf _ n x hn]
        rcases (continuous_subtype_val.comp (f n).continuous).strictMono_of_inj
            (Subtype.val_injective.comp (f n).injective) with hsm | hsa
        · exact ⟨(min_le_left _ _).trans (hsm (by linarith)).le,
            (hsm (by linarith)).le.trans (le_max_right _ _)⟩
        · exact ⟨(min_le_right _ _).trans (hsa (by linarith)).le,
            (hsa (by linarith)).le.trans (le_max_left _ _)⟩
      · push Not at hx
        rw [show G (a, x) = x from houtside _ x hx, show T_lo x = x from houtside _ x hx,
          show T_hi x = x from houtside _ x hx]; simp
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp T_lo.continuous.continuousAt ε hε
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp T_hi.continuous.continuousAt ε hε
    refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun ⟨a, x⟩ hax ↦ ?_⟩
    have ha_dist : dist a a₀ < 1 :=
      (le_max_left (dist a a₀) (dist x x₀)).trans_lt (hax.trans_le (min_le_left _ _))
    have hlo : dist (T_lo x) x₀ < ε := by
      simpa [hlo0] using hball₁ ((le_max_right (dist a a₀) (dist x x₀)).trans_lt
        (hax.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hhi : dist (T_hi x) x₀ < ε := by
      simpa [hhi0] using hball₂ ((le_max_right (dist a a₀) (dist x x₀)).trans_lt
        (hax.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.dist_eq] at hlo hhi ha_dist ⊢
    obtain ⟨hs_lo, hs_hi⟩ := hsqueeze a ha_dist x
    change |G (a, x) - (ψ (Multiplicative.ofAdd a₀)) x₀| < ε; rw [hG0']
    rcases min_choice (T_lo x) (T_hi x) with _ | _ <;>
      rcases max_choice (T_lo x) (T_hi x) with _ | _ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hlo).1, (abs_lt.mp hhi).1],
        by linarith [(abs_lt.mp hlo).2, (abs_lt.mp hhi).2]⟩

private lemma continuous_compactOpen_of_isTopologicallyDiagonalEmbedding_addRightHom
    {ψ : Multiplicative ℝ →* (ℝ ≃ₜ ℝ)}
    (hdiag : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom ψ) :
    Continuous (fun a : ℝ ↦ (ψ (Multiplicative.ofAdd a) : C(ℝ, ℝ))) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_uncurry_of_isTopologicallyDiagonalEmbedding_addRightHom hdiag)

/-- For any injective homomorphism
`φ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ)`, the image of the translation one-parameter
subgroup is continuous in the compact-open topology on `C(ℝ, ℝ)` and hence pointwise continuous. -/
theorem corollary_4_4 (φ : Dynamics.UniversalCoverPSL2 →* (ℝ ≃ₜ ℝ))
    (hφ : Function.Injective φ) :
    Continuous (fun a : ℝ ↦
      (φ (Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd a)) : C(ℝ, ℝ))) ∧
    ∀ x : ℝ, Continuous (fun a : ℝ ↦
      φ (Dynamics.UniversalCoverPSL2.translate (Multiplicative.ofAdd a)) x) := by
  rcases lemma_4_3 φ hφ with ⟨hstrict, ι, I, f, hIo, hId, hf, houtside⟩
  let ψ : Multiplicative ℝ →* (ℝ ≃ₜ ℝ) := φ.comp Dynamics.UniversalCoverPSL2.translate
  have hdiag_ψ : IsTopologicallyDiagonalEmbedding Homeomorph.addRightHom ψ := by
    refine ⟨fun a ↦ hstrict _, ι, I, f, hIo, hId, fun a n x hx ↦ ?_, fun a x hx ↦ houtside _ x hx⟩
    have h1 := hf (Dynamics.UniversalCoverPSL2.translate a) n x hx
    have htr : Dynamics.UniversalCoverPSL2.toHomeomorphHom
        (Dynamics.UniversalCoverPSL2.translate a) = Homeomorph.addRightHom a := by
      obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective a
      ext t; rw [Dynamics.UniversalCoverPSL2.toHomeomorphHom_apply,
        Dynamics.UniversalCoverPSL2.translate_ofAdd_apply,
        Homeomorph.addRightHom_apply, toAdd_ofAdd, add_comm]
    rwa [htr] at h1
  have hcont_co := continuous_compactOpen_of_isTopologicallyDiagonalEmbedding_addRightHom hdiag_ψ
  exact ⟨hcont_co, fun x ↦ (continuous_eval_const (F := C(ℝ, ℝ)) x).comp hcont_co⟩

end ContinuityCorollary

end Papers.arxiv_2202_04911

end
