module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.CaseTwoOrbit

/-!
# Boundary Subgroup Reductions and the Simplified Eq. (3.9) Identity

This module establishes the boundary subgroup reduction isomorphisms for `P_{m + 1, last}`,
`P_{m + 1, i} ⊓ P_{m + 1, last}`, and `Q_{m + 1, i, last}`, proves the three sum-simplification
identities (including Eq. (3.8)), and deduces the simplified `t = 2` character-degree
reduction formula Eq. (3.9) for `n ≥ 5`.

## Main declarations

* `Papers.arxiv_2201_07071.trivialColSubgroupLastEquiv`,
  `Papers.arxiv_2201_07071.trivialColSubgroupInfLastEquiv`,
  `Papers.arxiv_2201_07071.qSubgroupLastEquiv`: boundary subgroup reduction isomorphisms.
* `Papers.arxiv_2201_07071.sum_trivialColSubgroup_inf_last`,
  `Papers.arxiv_2201_07071.sum_trivialColSubgroup_inf_zero`,
  `Papers.arxiv_2201_07071.sum_qSubgroup_last`: boundary sum simplifications
  (Eq. (3.8)).
* `Papers.arxiv_2201_07071.numIrredChar_case2_eq_s4`: simplified `t = 2` character-degree
  reduction identity for `n ≥ 5` (Eq. (3.9)).

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`, Section 3 (lines 397–426):
  - Boundary subgroup reductions (`trivialColSubgroupLastEquiv`,
    `trivialColSubgroupInfLastEquiv`, `qSubgroupLastEquiv`,
    `sum_trivialColSubgroup_inf_last`, `sum_trivialColSubgroup_inf_zero`), Eq. (3.8)
    (`sum_qSubgroup_last`), and Eq. (3.9) (`numIrredChar_case2_eq_s4`).
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup
open scoped Papers.arxiv_2201_07071

open Matrix

section CaseTwoSplit

private def mkLastZeroLiftMatrix {m : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin m) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j ↦
    Fin.lastCases (if i = Fin.last m then 1 else 0)
      (fun j' ↦ Fin.lastCases 0 (fun i' ↦ ((A : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i' j')
        i) j

private lemma isUpperUnitriangular_mkLastZeroLiftMatrix {m : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin m) F) :
    (mkLastZeroLiftMatrix A).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j' h ↦ ?_) j hji
    · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _))
        (fun i' _ ↦ by simp [mkLastZeroLiftMatrix]) i
    · refine Fin.lastCases (fun _ ↦ by simp [mkLastZeroLiftMatrix]) (fun i' h ↦ ?_) i h
      simp only [mkLastZeroLiftMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
      exact isUpperTriangular A (Fin.castSucc_lt_castSucc_iff.mp h)
  · refine Fin.lastCases (by simp [mkLastZeroLiftMatrix])
      (fun i' ↦ by simp [mkLastZeroLiftMatrix]) i

private noncomputable def mkLastZeroLift {m : ℕ} (F : Type*) [Ring F]
    (A : upperUnitriangularGroup (Fin m) F) : upperUnitriangularGroup (Fin (m + 1)) F :=
  let hM := isUpperUnitriangular_mkLastZeroLiftMatrix A
  ⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩

private lemma mkLastZeroLift_castSucc_castSucc {m : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin m) F) (i j : Fin m) :
    ((mkLastZeroLift F A : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      i.castSucc j.castSucc = ((A : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j := by
  have hcoe : ((mkLastZeroLift F A : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      mkLastZeroLiftMatrix A :=
    (isUpperUnitriangular_mkLastZeroLiftMatrix A).coe_toGL
  rw [hcoe]
  simp [mkLastZeroLiftMatrix]

private lemma mkLastZeroLift_castSucc_last {m : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin m) F) (i : Fin m) :
    ((mkLastZeroLift F A : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
      i.castSucc (Fin.last m) = 0 := by
  have hcoe : ((mkLastZeroLift F A : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      mkLastZeroLiftMatrix A :=
    (isUpperUnitriangular_mkLastZeroLiftMatrix A).coe_toGL
  rw [hcoe]
  simp [mkLastZeroLiftMatrix, (Fin.castSucc_lt_last i).ne]

private noncomputable def restrictLastBlock {m : ℕ} {P₁ : Finset (Fin (m + 1) × Fin (m + 1))}
    {P₂ : Finset (Fin m × Fin m)} (hP₁ : IsClosedPattern P₁) (hP₂ : IsClosedPattern P₂)
    (hmem : ∀ p : Fin m × Fin m, p.1 < p.2 → (p.1, p.2) ∉ P₂ →
      (p.1.castSucc, p.2.castSucc) ∉ P₁) (F : Type*) [Ring F] :
    patternSubgroup (F := F) P₁ hP₁ →* patternSubgroup (F := F) P₂ hP₂ where
  toFun A :=
    let hM := (isUpperUnitriangular A.1).submatrix Fin.strictMono_castSucc
    ⟨⟨hM.toGL, toGL_mem_upperUnitriangularGroup hM⟩, by
      rw [mem_patternSubgroup_iff]
      intro i j hij hnot
      change (hM.toGL : Matrix (Fin m) (Fin m) F) i j = 0
      rw [hM.coe_toGL, Matrix.submatrix_apply]
      exact (mem_patternSubgroup_iff.mp A.2) i.castSucc j.castSucc hij (hmem (i, j) hij hnot)⟩
  map_one' := by
    apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro i j hij
    let hM := (isUpperUnitriangular (1 : upperUnitriangularGroup (Fin (m + 1)) F)).submatrix
      Fin.strictMono_castSucc
    change (hM.toGL : Matrix (Fin m) (Fin m) F) i j = _
    rw [hM.coe_toGL, Matrix.submatrix_apply]
    simp [hij.ne]
  map_mul' A B := by
    apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro i j _
    let hM := (isUpperUnitriangular (A.1 * B.1)).submatrix Fin.strictMono_castSucc
    let hA := (isUpperUnitriangular A.1).submatrix Fin.strictMono_castSucc
    let hB := (isUpperUnitriangular B.1).submatrix Fin.strictMono_castSucc
    change (hM.toGL : Matrix (Fin m) (Fin m) F) i j =
      ((hA.toGL : Matrix (Fin m) (Fin m) F) * (hB.toGL : Matrix (Fin m) (Fin m) F)) i j
    rw [hM.coe_toGL, hA.coe_toGL, hB.coe_toGL, Matrix.submatrix_apply, Matrix.mul_apply,
      Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast :
        ((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            i.castSucc (Fin.last m) *
          ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            (Fin.last m) j.castSucc = 0 := by
      have h0 : ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
          (Fin.last m) j.castSucc = 0 := isUpperTriangular B.1 (Fin.castSucc_lt_last j)
      rw [h0, mul_zero]
    rw [hlast, add_zero]
    rfl

private lemma restrictLastBlock_apply {m : ℕ} {P₁ : Finset (Fin (m + 1) × Fin (m + 1))}
    {P₂ : Finset (Fin m × Fin m)} {hP₁ : IsClosedPattern P₁} {hP₂ : IsClosedPattern P₂}
    {hmem : ∀ p : Fin m × Fin m, p.1 < p.2 → (p.1, p.2) ∉ P₂ →
      (p.1.castSucc, p.2.castSucc) ∉ P₁}
    (F : Type*) [Ring F] (A : patternSubgroup (F := F) P₁ hP₁) (i j : Fin m) :
    ((restrictLastBlock hP₁ hP₂ hmem F A).1 : GL (Fin m) F) i j =
      ((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
        i.castSucc j.castSucc := by
  let hM := (isUpperUnitriangular A.1).submatrix Fin.strictMono_castSucc
  change (hM.toGL : Matrix (Fin m) (Fin m) F) i j = _
  rw [hM.coe_toGL, Matrix.submatrix_apply]

private lemma mkLastZeroLift_mem_patternSubgroup {m : ℕ}
    {P₁ : Finset (Fin (m + 1) × Fin (m + 1))} {P₂ : Finset (Fin m × Fin m)}
    {hP₁ : IsClosedPattern P₁} {hP₂ : IsClosedPattern P₂}
    (hcast : ∀ i j : Fin m, i < j → (i.castSucc, j.castSucc) ∉ P₁ → (i, j) ∉ P₂)
    {F : Type*} [Ring F] (B : patternSubgroup (F := F) P₂ hP₂) :
    mkLastZeroLift F B.1 ∈ patternSubgroup (F := F) P₁ hP₁ := by
  rw [mem_patternSubgroup_iff]
  intro i j hij hnot
  refine Fin.lastCases (fun hij hnot ↦ ?_) (fun j' hij hnot ↦ ?_) j hij hnot
  · refine Fin.lastCases (fun h _ ↦ absurd h (lt_irrefl _)) (fun i' _ _ ↦ ?_) i hij hnot
    exact mkLastZeroLift_castSucc_last B.1 i'
  · refine Fin.lastCases (fun h _ ↦ absurd h (not_lt_of_gt (Fin.castSucc_lt_last j')))
      (fun i' hij hnot ↦ ?_) i hij hnot
    rw [mkLastZeroLift_castSucc_castSucc]
    exact (mem_patternSubgroup_iff.mp B.2) i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)
      (hcast i' j' (Fin.castSucc_lt_castSucc_iff.mp hij) hnot)

private noncomputable def patternLastEquiv {m : ℕ} {P₁ : Finset (Fin (m + 1) × Fin (m + 1))}
    {P₂ : Finset (Fin m × Fin m)} (hP₁ : IsClosedPattern P₁) (hP₂ : IsClosedPattern P₂)
    (hmem : ∀ p : Fin m × Fin m, p.1 < p.2 → (p.1, p.2) ∉ P₂ →
      (p.1.castSucc, p.2.castSucc) ∉ P₁)
    (hcast : ∀ i j : Fin m, i < j → (i.castSucc, j.castSucc) ∉ P₁ → (i, j) ∉ P₂)
    (hlast : ∀ i : Fin m, (i.castSucc, Fin.last m) ∈ P₁ → False) (F : Type*) [Ring F] :
    patternSubgroup (F := F) P₁ hP₁ ≃* patternSubgroup (F := F) P₂ hP₂ := by
  let φ := restrictLastBlock hP₁ hP₂ hmem F
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro A₁ A₂ h
    apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro i j hij
    refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
    · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i hij
      have hi' : (i'.castSucc, Fin.last m) ∉ P₁ := hlast i'
      rw [(mem_patternSubgroup_iff.mp A₁.2) i'.castSucc (Fin.last m)
          (Fin.castSucc_lt_last i') hi',
        (mem_patternSubgroup_iff.mp A₂.2) i'.castSucc (Fin.last m)
          (Fin.castSucc_lt_last i') hi']
    · refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_gt (Fin.castSucc_lt_last j')))
        (fun i' _ ↦ ?_) i hij
      have h' := congrArg (fun X ↦
        ((X.1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i' j') h
      rwa [restrictLastBlock_apply, restrictLastBlock_apply] at h'
  · intro B
    refine ⟨⟨mkLastZeroLift F B.1, mkLastZeroLift_mem_patternSubgroup hcast B⟩, ?_⟩
    apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro i j _
    rw [restrictLastBlock_apply, mkLastZeroLift_castSucc_castSucc]

/-- For `m : ℕ`, `P_{m + 1, last} ≃* U_m(F)`. -/
noncomputable def trivialColSubgroupLastEquiv (m : ℕ) (F : Type*) [Ring F] :
    trivialColSubgroup (m + 1) (Fin.last m) F ≃* upperUnitriangularGroup (Fin m) F := by
  let e₁ := MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup (m + 1) (Fin.last m) F)
  let e₂ := (MulEquiv.subgroupCongr (patternSubgroup_strictUpperPairs_eq_top (F := F) m)).trans
    Subgroup.topEquiv
  let eMid := patternLastEquiv
    (isClosedPattern_trivialColPattern (m + 1) (Fin.last m)) (isClosedPattern_strictUpperPairs m)
    (fun _ hp hnot ↦ absurd (mem_strictUpperPairs_iff.mpr hp) hnot)
    (fun _ _ hij hnot ↦ absurd (mem_trivialColPattern_iff.mpr
      ⟨Fin.castSucc_lt_castSucc_iff.mpr hij, (Fin.castSucc_lt_last _).ne⟩) hnot)
    (fun _ hi ↦ (mem_trivialColPattern_iff.mp hi).2 rfl) F
  exact e₁.trans (eMid.trans e₂)

/-- For `m : ℕ` and `i : Fin m`, `P_{m + 1, i.castSucc} ⊓ P_{m + 1, last} ≃* P_{m, i}`. -/
noncomputable def trivialColSubgroupInfLastEquiv (m : ℕ) (i : Fin m) (F : Type*) [Ring F] :
    ((trivialColSubgroup (m + 1) i.castSucc F ⊓
        trivialColSubgroup (m + 1) (Fin.last m) F : Subgroup _) : Type _) ≃*
      trivialColSubgroup m i F := by
  let hinf := trivialColSubgroup_inf_eq_patternSubgroup (s := m + 1)
    (i₁ := i.castSucc) (i₂ := Fin.last m) (F := F)
  let e₁ := MulEquiv.subgroupCongr hinf
  let e₂ := (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup m i F)).symm
  let hP₁ : IsClosedPattern
      (trivialColPattern (m + 1) i.castSucc ∩ trivialColPattern (m + 1) (Fin.last m)) :=
    (isClosedPattern_def _).mpr
      ⟨fun _ hp ↦ (isClosedPattern_trivialColPattern (m + 1) i.castSucc).lt_of_mem
          (Finset.mem_inter.mp hp).1,
        fun _ _ _ hij hjk ↦ Finset.mem_inter.mpr
          ⟨(isClosedPattern_trivialColPattern (m + 1) i.castSucc).trans
              (Finset.mem_inter.mp hij).1 (Finset.mem_inter.mp hjk).1,
            (isClosedPattern_trivialColPattern (m + 1) (Fin.last m)).trans
              (Finset.mem_inter.mp hij).2 (Finset.mem_inter.mp hjk).2⟩⟩
  let eMid := patternLastEquiv hP₁ (isClosedPattern_trivialColPattern m i)
    (fun _ hp hnot hmem ↦ hnot (mem_trivialColPattern_iff.mpr
      ⟨hp, fun hc ↦ (mem_trivialColPattern_iff.mp (Finset.mem_inter.mp hmem).1).2
        (congrArg Fin.castSucc hc)⟩))
    (fun _ b hab hnot hmem ↦ hnot (Finset.mem_inter.mpr
      ⟨mem_trivialColPattern_iff.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr hab,
        fun hc ↦ (mem_trivialColPattern_iff.mp hmem).2 (Fin.castSucc_injective m hc)⟩,
        mem_trivialColPattern_iff.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr hab,
          fun hc ↦ (Fin.castSucc_lt_last b).ne hc⟩⟩))
    (fun _ ha ↦ (mem_trivialColPattern_iff.mp (Finset.mem_inter.mp ha).2).2 rfl) F
  exact e₁.trans (eMid.trans e₂)

/-- For `m : ℕ` and `i : Fin m`, `Q_{m + 1, i.castSucc, last} ≃* P_{m, i} × Multiplicative F`. -/
noncomputable def qSubgroupLastEquiv (m : ℕ) (i : Fin m) (F : Type*) [Ring F] :
    qSubgroup (m + 1) i.castSucc (Fin.last m) (Fin.castSucc_lt_last i) F ≃*
      (trivialColSubgroup m i F × Multiplicative F) := by
  let e₁ := MulEquiv.subgroupCongr
    (qSubgroup_eq_patternSubgroup (m + 1) i.castSucc (Fin.last m) (Fin.castSucc_lt_last i) F)
  let e₂ := (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup m i F)).symm
  let P₁ := qPattern (m + 1) i.castSucc (Fin.last m)
  let P₂ := trivialColPattern m i
  let hP₁ := isClosedPattern_qPattern (m + 1) i.castSucc (Fin.last m)
  let hP₂ := isClosedPattern_trivialColPattern m i
  let hcast : ∀ a b : Fin m, a < b → (a.castSucc, b.castSucc) ∉ P₁ → (a, b) ∉ P₂ :=
    fun a b hab hnot hmem ↦ hnot (mem_qPattern_iff.mpr
      ⟨Fin.castSucc_lt_castSucc_iff.mpr hab,
        fun hc ↦ (mem_trivialColPattern_iff.mp hmem).2 (Fin.castSucc_injective m hc),
        fun hc ↦ absurd hc (Fin.castSucc_lt_last b).ne⟩)
  let res := restrictLastBlock hP₁ hP₂
    (fun p hp hnot hmem ↦ hnot (mem_trivialColPattern_iff.mpr
      ⟨hp, fun hc ↦ (mem_qPattern_iff.mp hmem).2.1 (congrArg Fin.castSucc hc)⟩)) F
  let φ : patternSubgroup (F := F) P₁ hP₁ →* patternSubgroup (F := F) P₂ hP₂ × Multiplicative F :=
    { toFun A := (res A, Multiplicative.ofAdd
        (((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
          i.castSucc (Fin.last m)))
      map_one' := by
        refine Prod.ext (map_one res) (Multiplicative.toAdd.injective ?_)
        simp [Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
      map_mul' A B := by
        refine Prod.ext (map_mul res A B) ?_
        dsimp only [Prod.snd_mul]
        rw [← ofAdd_add]
        congr 1
        change (((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F))
            i.castSucc (Fin.last m) = _
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, apply_diag B.1 (Fin.last m), mul_one]
        have hsum :
            (∑ k : Fin m,
              ((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
                i.castSucc k.castSucc *
              ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
                k.castSucc (Fin.last m)) =
            ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
              i.castSucc (Fin.last m) := by
          rw [Finset.sum_eq_single i]
          · rw [apply_diag A.1 i.castSucc, one_mul]
          · intro k _ hki
            have hBk : ((B.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
                k.castSucc (Fin.last m) = 0 := by
              refine (mem_patternSubgroup_iff.mp B.2) k.castSucc (Fin.last m)
                (Fin.castSucc_lt_last k) ?_
              intro hk
              exact hki (Fin.castSucc_injective m ((mem_qPattern_iff.mp hk).2.2 rfl))
            rw [hBk, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum, add_comm] }
  have hbij : Function.Bijective φ := by
    refine ⟨fun A₁ A₂ h ↦ ?_, fun ⟨B, c⟩ ↦ ?_⟩
    · have hres : res A₁ = res A₂ := congrArg Prod.fst h
      have hlast : ((A₁.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            i.castSucc (Fin.last m) =
          ((A₂.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            i.castSucc (Fin.last m) :=
        Multiplicative.ofAdd.injective (congrArg Prod.snd h)
      apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro a b hab
      refine Fin.lastCases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b hab
      · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun a' _ ↦ ?_) a hab
        by_cases ha : a' = i
        · subst ha; exact hlast
        · have hnot : (a'.castSucc, Fin.last m) ∉ P₁ := fun hp ↦
            ha (Fin.castSucc_injective m ((mem_qPattern_iff.mp hp).2.2 rfl))
          rw [(mem_patternSubgroup_iff.mp A₁.2) a'.castSucc (Fin.last m)
              (Fin.castSucc_lt_last a') hnot,
            (mem_patternSubgroup_iff.mp A₂.2) a'.castSucc (Fin.last m)
              (Fin.castSucc_lt_last a') hnot]
      · refine Fin.lastCases (fun h ↦ absurd h (not_lt_of_gt (Fin.castSucc_lt_last b')))
          (fun a' _ ↦ ?_) a hab
        have h' := congrArg (fun X ↦
          ((X.1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a' b') hres
        rwa [restrictLastBlock_apply, restrictLastBlock_apply] at h'
    · let u := upperTransvection (Fin.castSucc_lt_last i) (Multiplicative.toAdd c)
      let M := mkLastZeroLift F B.1 * u
      have huP : u ∈ patternSubgroup (F := F) P₁ hP₁ :=
        upperTransvection_mem_patternSubgroup (Fin.castSucc_lt_last i)
          (mem_qPattern_iff.mpr
            ⟨Fin.castSucc_lt_last i, (Fin.castSucc_lt_last i).ne', fun _ ↦ rfl⟩) _
      have hBLift : mkLastZeroLift F B.1 ∈ patternSubgroup (F := F) P₁ hP₁ :=
        mkLastZeroLift_mem_patternSubgroup hcast B
      let A : patternSubgroup (F := F) P₁ hP₁ := ⟨M, (patternSubgroup P₁ hP₁).mul_mem hBLift huP⟩
      refine ⟨A, Prod.ext ?_ ?_⟩
      · apply Subtype.ext; apply UpperUnitriangularGroup.ext; intro a b _
        change (((restrictLastBlock hP₁ hP₂ _ F A).1 : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F) a b = _
        rw [restrictLastBlock_apply]
        change (((mkLastZeroLift F B.1 : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F))
            a.castSucc b.castSucc = _
        have hbu : ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            (Fin.last m) b.castSucc = 0 := isUpperTriangular u (Fin.castSucc_lt_last b)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hbu, mul_zero, add_zero]
        rw [Finset.sum_eq_single b]
        · rw [mkLastZeroLift_castSucc_castSucc, apply_diag u b.castSucc, mul_one]
        · intro k _ hkb
          have huk : ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
              k.castSucc b.castSucc = 0 := by
            rw [upperTransvection_apply]
            exact upperTransvectionMatrix_apply_of_ne (by simpa [Fin.castSucc_inj] using hkb)
              (fun hc ↦ (Fin.castSucc_lt_last b).ne hc.2.symm) _
          rw [huk, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd (Multiplicative.ofAdd
            (((A.1 : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
              i.castSucc (Fin.last m))) = Multiplicative.toAdd c
        rw [toAdd_ofAdd]
        change (((mkLastZeroLift F B.1 : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F))
            i.castSucc (Fin.last m) = Multiplicative.toAdd c
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, mkLastZeroLift_castSucc_last, zero_mul,
          add_zero, Finset.sum_eq_single i]
        · rw [mkLastZeroLift_castSucc_castSucc, apply_diag B.1 i, one_mul,
            upperTransvection_apply_same]
        · intro k _ hki
          have huk : ((u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
              k.castSucc (Fin.last m) = 0 := by
            rw [upperTransvection_apply]
            exact upperTransvectionMatrix_apply_of_ne (Fin.castSucc_lt_last k).ne
              (fun hc ↦ hki (Fin.castSucc_injective m hc.1.symm)) _
          rw [huk, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  exact e₁.trans ((MulEquiv.ofBijective φ hbij).trans (MulEquiv.prodCongr e₂ (MulEquiv.refl _)))

private lemma sum_trivialColSubgroup_inf_last_add {F : Type*} [Field F] [Fintype F]
    (m k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i : Fin (m + 2),
          (numIrredCharDiv
            (trivialColSubgroup (m + 3) (Fin.last (m + 2)) F ⊓
              trivialColSubgroup (m + 3) i.castSucc F : Subgroup _)
            k (Fintype.card F ^ (m + 2 + i.val + 1)) : ℤ) =
      ((Fintype.card F : ℤ) - 1) *
        ((numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
            (Fintype.card F ^ (m + 3)) : ℤ) -
          (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
            (Fintype.card F ^ (m + 3)) : ℤ)) := by
  have hsum :
      (Fintype.card F - 1) * ∑ i : Fin (m + 2),
          numIrredCharDiv
            (trivialColSubgroup (m + 3) (Fin.last (m + 2)) F ⊓
              trivialColSubgroup (m + 3) i.castSucc F : Subgroup _)
            k (Fintype.card F ^ (m + 2 + i.val + 1)) +
        numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k (Fintype.card F ^ (m + 3)) =
      numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F ^ (m + 3)) := by
    have h1 := numIrredCharDiv_case1 (F := F) (m + 2) k (Fintype.card F ^ (m + 3))
    refine Eq.trans ?_ h1.symm
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : m + 2 + i.val + 1 = (m + 3) + i.val := by omega
    rw [hexp, pow_add]
    have heqv := (MulEquiv.subgroupCongr (inf_comm (trivialColSubgroup (m + 3) (Fin.last (m + 2)) F)
      (trivialColSubgroup (m + 3) i.castSucc F))).trans
      (trivialColSubgroupInfLastEquiv (m + 2) i F)
    exact numIrredCharDiv_congr heqv k _
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast [hcast] at hz
  have hmul := congrArg (fun x : ℤ ↦ ((Fintype.card F : ℤ) - 1) * x) hz
  linarith

/-- First sum simplification for `n ≥ 5`: summing over `(i, n - 3)` in
`P_{n - 2, n - 2} ⊓ P_{n - 2, i}` reduces to
`(q - 1) * (N_{k / q^{n - 2}}(U_{n - 2}) - N_{k / q^{n - 2}}(U_{n - 3}))`. -/
theorem sum_trivialColSubgroup_inf_last {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 5 ≤ n)
    (k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i : Fin (n - 3),
          (numIrredCharDiv
            (trivialColSubgroup (n - 2) ⟨n - 3, by omega⟩ F ⊓
              trivialColSubgroup (n - 2) ⟨i.val, by omega⟩ F : Subgroup _)
            k (Fintype.card F ^ ((n - 3) + i.val + 1)) : ℤ) =
      ((Fintype.card F : ℤ) - 1) *
        ((numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k
            (Fintype.card F ^ (n - 2)) : ℤ) -
          (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F) k
            (Fintype.card F ^ (n - 2)) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sum_trivialColSubgroup_inf_last_add m k

private lemma sum_trivialColSubgroup_inf_zero_add {F : Type*} [Field F] [Fintype F]
    (m k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3),
          (numIrredCharDiv
            (trivialColSubgroup (m + 3) i F ⊓ trivialColSubgroup (m + 3) 0 F : Subgroup _)
            k (Fintype.card F ^ (i.val + 1)) : ℤ) =
      ((Fintype.card F : ℤ) - 1) * (
        (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 4)) F) k (Fintype.card F) : ℤ) -
        (Fintype.card F : ℤ) *
          (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F) : ℤ) -
        ((Fintype.card F : ℤ) - 1) *
          (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
            (Fintype.card F ^ (m + 3)) : ℤ)) := by
  let S := (Finset.univ : Finset (Fin (m + 3))).filter (0 < ·.val)
  let ilast : Fin (m + 3) := Fin.last (m + 2)
  have hilast_mem : ilast ∈ S := by
    simp only [S, ilast, Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and]
    omega
  have herase : S.erase ilast =
      (Finset.univ : Finset (Fin (m + 3))).filter (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3) := by
    ext i
    simp only [S, ilast, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, Fin.val_last]
    omega
  have hsplit := (Finset.add_sum_erase S
    (fun i : Fin (m + 3) ↦
      numIrredCharDiv (trivialColSubgroup (m + 3) i F) k (Fintype.card F ^ (i.val + 1)))
    hilast_mem).symm
  rw [herase] at hsplit
  have hlast_term :
      numIrredCharDiv (trivialColSubgroup (m + 3) ilast F) k (Fintype.card F ^ (ilast.val + 1)) =
        numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
          (Fintype.card F ^ (m + 3)) := by
    simp only [ilast, Fin.val_last]
    exact numIrredCharDiv_congr (trivialColSubgroupLastEquiv (m + 2) F) k _
  have hinf_eq :
      (∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3),
        numIrredCharDiv
          (trivialColSubgroup (m + 3) i F ⊓ trivialColSubgroup (m + 3) 0 F : Subgroup _)
          k (Fintype.card F ^ (i.val + 1))) =
      ∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3),
        numIrredCharDiv (trivialColSubgroup (m + 3) i F) k (Fintype.card F ^ (i.val + 1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ numIrredCharDiv_congr ?_ k _
    have hz : (0 : Fin (m + 3)) = ⟨0, by omega⟩ := rfl
    rw [hz, trivialColSubgroup_zero_eq_top (by omega), inf_top_eq]
    exact MulEquiv.refl _
  have hcase1 := numIrredCharDiv_case1_split (F := F) (n := m + 4) (by omega) k (Fintype.card F)
  have hm3' : m + 4 - 1 = m + 3 := by omega
  rw [hm3'] at hcase1
  have hpow : ∀ i : Fin (m + 3),
      Fintype.card F * Fintype.card F ^ i.val = Fintype.card F ^ (i.val + 1) :=
    fun i ↦ by rw [pow_succ']
  have hcase1_sum :
      (∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter (0 < ·.val),
        numIrredCharDiv (trivialColSubgroup (m + 3) i F) k
          (Fintype.card F * Fintype.card F ^ i.val)) =
      ∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter (0 < ·.val),
        numIrredCharDiv (trivialColSubgroup (m + 3) i F) k (Fintype.card F ^ (i.val + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hpow i]
  rw [hcase1_sum] at hcase1
  have hnat :
      (Fintype.card F - 1) *
          (∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter
              (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3),
            numIrredCharDiv
              (trivialColSubgroup (m + 3) i F ⊓ trivialColSubgroup (m + 3) 0 F : Subgroup _)
              k (Fintype.card F ^ (i.val + 1))) +
        (Fintype.card F - 1) * numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
          (Fintype.card F ^ (m + 3)) +
        Fintype.card F * numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
          (Fintype.card F) =
      numIrredCharDiv (upperUnitriangularGroup (Fin (m + 4)) F) k (Fintype.card F) := by
    rw [hinf_eq, ← mul_add, ← hlast_term,
      add_comm (∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter
        (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3),
          numIrredCharDiv (trivialColSubgroup (m + 3) i F) k (Fintype.card F ^ (i.val + 1))),
      ← hsplit]
    dsimp only [S]
    linarith [hcase1]
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast [hcast] at hz
  have hmul := congrArg (fun x : ℤ ↦ ((Fintype.card F : ℤ) - 1) * x) hz
  linarith

/-- Second sum simplification for `n ≥ 5`: summing over `(i, 0)` with `1 ≤ i ≤ n - 4` in
`P_{n - 2, i} ⊓ P_{n - 2, 0}` reduces to
`(q - 1) * (N_{k / q}(U_{n - 1}) - q N_{k / q}(U_{n - 2}) - (q - 1) N_{k / q^{n - 2}}(U_{n - 3}))`.
-/
theorem sum_trivialColSubgroup_inf_zero {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 5 ≤ n)
    (k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i ∈ (Finset.univ : Finset (Fin (n - 2))).filter (fun i ↦ 0 < i.val ∧ i.val + 1 < n - 2),
          (numIrredCharDiv
            (trivialColSubgroup (n - 2) i F ⊓
              trivialColSubgroup (n - 2) ⟨0, by omega⟩ F : Subgroup _)
            k (Fintype.card F ^ (i.val + 1)) : ℤ) =
      ((Fintype.card F : ℤ) - 1) * (
        (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 1)) F) k (Fintype.card F) : ℤ) -
        (Fintype.card F : ℤ) *
          (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k (Fintype.card F) : ℤ) -
        ((Fintype.card F : ℤ) - 1) *
          (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F) k
            (Fintype.card F ^ (n - 2)) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact sum_trivialColSubgroup_inf_zero_add m k

private lemma sum_qSubgroup_last_add {F : Type*} [Field F] [Fintype F] (m k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i : Fin (m + 2),
          (numIrredCharDiv
            (qSubgroup (m + 3) i.castSucc (Fin.last (m + 2)) (Fin.castSucc_lt_last i) F) k
            (Fintype.card F ^ (i.val + (m + 2))) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
        ((numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
            (Fintype.card F ^ (m + 2)) : ℤ) -
          (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
            (Fintype.card F ^ (m + 2)) : ℤ)) := by
  have hsum :
      (Fintype.card F - 1) * ∑ i : Fin (m + 2),
          numIrredCharDiv
            (qSubgroup (m + 3) i.castSucc (Fin.last (m + 2)) (Fin.castSucc_lt_last i) F) k
            (Fintype.card F ^ (i.val + (m + 2))) +
        Fintype.card F * numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
          (Fintype.card F ^ (m + 2)) =
      Fintype.card F * numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
        (Fintype.card F ^ (m + 2)) := by
    have h1 := numIrredCharDiv_case1 (F := F) (m + 2) k (Fintype.card F ^ (m + 2))
    have h1q := congrArg (Fintype.card F * ·) h1
    rw [mul_add, ← mul_assoc, mul_comm (Fintype.card F) (Fintype.card F - 1), mul_assoc,
      Finset.mul_sum] at h1q
    refine Eq.trans ?_ h1q.symm
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heqv := qSubgroupLastEquiv (m + 2) i F
    have hcongr :
        numIrredCharDiv
            (qSubgroup (m + 3) i.castSucc (Fin.last (m + 2)) (Fin.castSucc_lt_last i) F) k
            (Fintype.card F ^ (i.val + (m + 2))) =
          Fintype.card F *
            numIrredCharDiv (trivialColSubgroup (m + 2) i F) k
              (Fintype.card F ^ (i.val + (m + 2))) := by
      have hcard : Nat.card (Multiplicative F) = Fintype.card F := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
      rw [numIrredCharDiv_congr heqv k _, numIrredCharDiv_prod_of_isMulCommutative, hcard]
    rw [hcongr, add_comm i.val (m + 2), pow_add]
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hz := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast [hcast] at hz
  have hmul := congrArg (fun x : ℤ ↦ ((Fintype.card F : ℤ) - 1) * x) hz
  linarith

private lemma sum_qSubgroup_last_reidx {F : Type*} [Field F] [Fintype F]
    (a c d b : ℕ) (ha : a = b + 3) (hc : c = b + 2) (hd : d = b + 2) (k : ℕ) :
    (∑ i : Fin d,
      (numIrredCharDiv
        (qSubgroup a ⟨i.val, by omega⟩ ⟨c, by omega⟩
          (by change i.val < c; omega) F) k
        (Fintype.card F ^ (i.val + c)) : ℤ)) =
      ∑ i : Fin (b + 2),
        (numIrredCharDiv
          (qSubgroup (b + 3) i.castSucc (Fin.last (b + 2)) (Fin.castSucc_lt_last i) F) k
          (Fintype.card F ^ (i.val + (b + 2))) : ℤ) := by
  subst ha hc hd
  rfl

/-- Third sum simplification (Eq. (3.8)) for `n ≥ 5`: summing over `(i, n - 2)` in
`Q_{n - 2, i, n - 2}` reduces to
`q * (q - 1) * (N_{k / q^{n - 3}}(U_{n - 2}) - N_{k / q^{n - 3}}(U_{n - 3}))`. -/
theorem sum_qSubgroup_last {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 5 ≤ n) (k : ℕ) :
    ((Fintype.card F : ℤ) - 1) ^ 2 *
        ∑ i : Fin (n - 3),
          (numIrredCharDiv
            (qSubgroup (n - 2) ⟨i.val, by omega⟩ ⟨n - 3, by omega⟩
              (by change i.val < n - 3; omega) F) k
            (Fintype.card F ^ (i.val + (n - 3))) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
        ((numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k
            (Fintype.card F ^ (n - 3)) : ℤ) -
          (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F) k
            (Fintype.card F ^ (n - 3)) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hreidx := sum_qSubgroup_last_reidx (F := F) (m + 5 - 2) (m + 5 - 3) (m + 5 - 3) m
    (by omega) (by omega) (by omega) k
  have hm2 : m + 5 - 2 = m + 3 := by omega
  have hm3 : m + 5 - 3 = m + 2 := by omega
  rw [hreidx, sum_qSubgroup_last_add (F := F) m k, hm2, hm3]

private lemma sum_gt_split {m : ℕ} (f : Fin (m + 3) × Fin (m + 3) → ℤ) :
    (∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter (fun p ↦ p.2 < p.1), f p) =
      (∑ i : Fin (m + 2), f (Fin.last (m + 2), i.castSucc)) +
        (∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter
          (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3), f (i, 0)) +
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
          (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < m + 3), f p := by
  let Sgt := (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter (fun p ↦ p.2 < p.1)
  let SgtLast := Sgt.filter (fun p ↦ p.1.val = m + 2)
  let SgtRest := Sgt.filter (fun p ↦ p.1.val + 1 < m + 3)
  let SgtZero := SgtRest.filter (fun p ↦ p.2.val = 0)
  let SgtInt := SgtRest.filter (fun p ↦ 0 < p.2.val)
  have hpart : Sgt = SgtLast ∪ SgtRest := by
    ext p; simp only [Sgt, SgtLast, SgtRest, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; constructor
    · intro hp; have hp1 : p.1.val ≤ m + 2 := Nat.le_of_lt_succ p.1.isLt
      rcases eq_or_lt_of_le hp1 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint SgtLast SgtRest := by
    rw [Finset.disjoint_left]; intro p hL hR
    have h1 := (Finset.mem_filter.mp hL).2; have h2 := (Finset.mem_filter.mp hR).2; omega
  have hpart2 : SgtRest = SgtZero ∪ SgtInt := by
    ext p; simp only [SgtRest, SgtZero, SgtInt, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; rcases Nat.eq_zero_or_pos p.2.val with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj2 : Disjoint SgtZero SgtInt := by
    rw [Finset.disjoint_left]; intro p hZ hI
    have h1 := (Finset.mem_filter.mp hZ).2; have h2 := (Finset.mem_filter.mp hI).2; omega
  have hLast : (∑ p ∈ SgtLast, f p) = ∑ i : Fin (m + 2), f (Fin.last (m + 2), i.castSucc) := by
    refine Finset.sum_nbij'
      (fun p ↦ if h : p.2.val < m + 2 then ⟨p.2.val, h⟩ else 0)
      (fun i ↦ (Fin.last (m + 2), i.castSucc)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i _
      simp only [SgtLast, Sgt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      exact ⟨Fin.castSucc_lt_last i, trivial⟩
    · intro p hp
      have hp1 : p.1.val = m + 2 := (Finset.mem_filter.mp hp).2
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlt' : p.2.val < m + 2 := by omega
      simp only [hlt', ↓reduceDIte]
      exact Prod.ext (Fin.ext hp1.symm) (Fin.ext rfl)
    · intro i _; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    · intro p hp
      have hp1 : p.1.val = m + 2 := (Finset.mem_filter.mp hp).2
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlt' : p.2.val < m + 2 := by omega
      simp only [hlt', ↓reduceDIte]
      exact congrArg f (Prod.ext (Fin.ext hp1) (Fin.ext rfl))
  have hZero :
      (∑ p ∈ SgtZero, f p) =
        ∑ i ∈ (Finset.univ : Finset (Fin (m + 3))).filter
          (fun i ↦ 0 < i.val ∧ i.val + 1 < m + 3), f (i, 0) := by
    refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
    · intro p hp
      simp only [SgtZero, SgtRest, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hlt : p.2.val < p.1.val := hp.1.1
      exact ⟨by omega, hp.1.2⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      exact Prod.ext hfst (Fin.ext ((Finset.mem_filter.mp hp₁).2.trans
        (Finset.mem_filter.mp hp₂).2.symm))
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine ⟨(i, 0), ?_, rfl⟩
      rw [Finset.mem_coe]
      simp only [SgtZero, SgtRest, Sgt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
      exact ⟨⟨hi'.1, hi'.2⟩, trivial⟩
    · intro p hp
      exact congrArg f (Prod.ext rfl (Fin.ext (Finset.mem_filter.mp hp).2))
  have hInt : SgtInt = (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
      (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < m + 3) := by
    ext p; simp only [SgtInt, SgtRest, Sgt, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  change (∑ p ∈ Sgt, f p) = _
  rw [hpart, Finset.sum_union hdisj, hpart2, Finset.sum_union hdisj2, hLast, hZero, hInt,
    add_assoc]

private lemma sum_lt_split {m : ℕ} (f : Fin (m + 3) × Fin (m + 3) → ℤ) :
    (∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter (fun p ↦ p.1 < p.2), f p) =
      (∑ i : Fin (m + 2), f (i.castSucc, Fin.last (m + 2))) +
        f (⟨0, by omega⟩, ⟨1, by omega⟩) +
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
          (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < m + 3 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)), f p := by
  let Slt := (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter (fun p ↦ p.1 < p.2)
  let SltLast := Slt.filter (fun p ↦ p.2.val = m + 2)
  let SltRest := Slt.filter (fun p ↦ p.2.val + 1 < m + 3)
  let p01 : Fin (m + 3) × Fin (m + 3) := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hp01 : p01 ∈ SltRest := by
    simp only [SltRest, Slt, Finset.mem_filter, Finset.mem_univ, true_and, p01]
    exact ⟨by change (0 : ℕ) < 1; omega, by omega⟩
  have hpart : Slt = SltLast ∪ SltRest := by
    ext p; simp only [Slt, SltLast, SltRest, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; constructor
    · intro hp; have hp2 : p.2.val ≤ m + 2 := Nat.le_of_lt_succ p.2.isLt
      rcases eq_or_lt_of_le hp2 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint SltLast SltRest := by
    rw [Finset.disjoint_left]; intro p hL hR
    have h1 := (Finset.mem_filter.mp hL).2; have h2 := (Finset.mem_filter.mp hR).2; omega
  have hLast : (∑ p ∈ SltLast, f p) = ∑ i : Fin (m + 2), f (i.castSucc, Fin.last (m + 2)) := by
    refine Finset.sum_nbij'
      (fun p ↦ if h : p.1.val < m + 2 then ⟨p.1.val, h⟩ else 0)
      (fun i ↦ (i.castSucc, Fin.last (m + 2))) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i _
      simp only [SltLast, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
      exact ⟨Fin.castSucc_lt_last i, trivial⟩
    · intro p hp
      have hp2 : p.2.val = m + 2 := (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlt' : p.1.val < m + 2 := by omega
      simp only [hlt', ↓reduceDIte]
      exact Prod.ext (Fin.ext rfl) (Fin.ext hp2.symm)
    · intro i _; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    · intro p hp
      have hp2 : p.2.val = m + 2 := (Finset.mem_filter.mp hp).2
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hlt' : p.1.val < m + 2 := by omega
      simp only [hlt', ↓reduceDIte]
      exact congrArg f (Prod.ext (Fin.ext rfl) (Fin.ext hp2))
  have herase : SltRest.erase p01 =
      (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
        (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < m + 3 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)) := by
    ext p; simp only [SltRest, Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, Prod.ext_iff, Fin.ext_iff, p01]; tauto
  change (∑ p ∈ Slt, f p) = _
  rw [hpart, Finset.sum_union hdisj, hLast, ← Finset.add_sum_erase SltRest f hp01, herase,
    add_assoc]

private lemma numIrredChar_case2_eq_s4_add {F : Type*} [Field F] [Fintype F] (m k : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 5)) F) k : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 4)) F) k +
        (Fintype.card F : ℤ) *
          numIrredCharDiv (upperUnitriangularGroup (Fin (m + 4)) F) k (Fintype.card F) -
        (Fintype.card F : ℤ) *
          numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F) +
        ((Fintype.card F : ℤ) - 1) * (
          (numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
              (Fintype.card F ^ (m + 3)) : ℤ) -
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
              (Fintype.card F ^ (m + 3)) +
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k
              (Fintype.card F ^ (m + 2)) -
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k
              (Fintype.card F ^ (m + 2))) +
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
              (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < m + 3),
            (numIrredCharDiv
              (trivialColSubgroup (m + 3) p.1 F ⊓
                trivialColSubgroup (m + 3) p.2 F : Subgroup _)
              k (Fintype.card F ^ (p.1.val + p.2.val + 1)) : ℤ) +
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter
              (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < m + 3 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)),
            (if h : p.1 < p.2 then
              (numIrredCharDiv (qSubgroup (m + 3) p.1 p.2 h F) k
                (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
            else 0) := by
  have hs3 := numIrredChar_case2_eq_s3 (F := F) (by omega : 4 ≤ m + 5) k
  have hm1 : m + 5 - 1 = m + 4 := by omega
  have hm2 : m + 5 - 2 = m + 3 := by omega
  rw [hm1, hm2] at hs3
  have h1 := sum_trivialColSubgroup_inf_last_add (F := F) m k
  have h2 := sum_trivialColSubgroup_inf_zero_add (F := F) m k
  have h3 := sum_qSubgroup_last_add (F := F) m k
  let fGt : Fin (m + 3) × Fin (m + 3) → ℤ := fun p ↦
    (numIrredCharDiv
      (trivialColSubgroup (m + 3) p.1 F ⊓ trivialColSubgroup (m + 3) p.2 F : Subgroup _)
      k (Fintype.card F ^ (p.1.val + p.2.val + 1)) : ℤ)
  let fLt : Fin (m + 3) × Fin (m + 3) → ℤ := fun p ↦
    if h : p.1 < p.2 then
      (numIrredCharDiv (qSubgroup (m + 3) p.1 p.2 h F) k
        (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
    else 0
  have hgt_split := sum_gt_split fGt
  have hlt_split := sum_lt_split fLt
  have hp01_val : fLt (⟨0, by omega⟩, ⟨1, by omega⟩) =
      numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F) := by
    have hlt01 : (⟨0, by omega⟩ : Fin (m + 3)) < ⟨1, by omega⟩ := by
      change (0 : ℕ) < 1; omega
    simp only [fLt, hlt01, ↓reduceDIte, zero_add, pow_one]
    exact congrArg (Nat.cast : ℕ → ℤ) (numIrredCharDiv_congr
      ((MulEquiv.subgroupCongr (qSubgroup_zero_one_eq_top (n := m + 3) (by omega) F)).trans
        Subgroup.topEquiv) k (Fintype.card F))
  have hlt_last :
      (∑ i : Fin (m + 2), fLt (i.castSucc, Fin.last (m + 2))) =
        ∑ i : Fin (m + 2),
          (numIrredCharDiv
            (qSubgroup (m + 3) i.castSucc (Fin.last (m + 2)) (Fin.castSucc_lt_last i) F) k
            (Fintype.card F ^ (i.val + (m + 2))) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fLt, Fin.castSucc_lt_last i, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
  change _ = _ + _ - _ + ((Fintype.card F : ℤ) - 1) ^ 2 * (∑ p ∈ _, fGt p) +
      ((Fintype.card F : ℤ) - 1) ^ 2 * (∑ p ∈ _, fLt p) at hs3
  rw [hgt_split, hlt_split, hp01_val, hlt_last, mul_add, mul_add, mul_add, mul_add] at hs3
  dsimp only [fGt] at hs3
  simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, add_zero] at hs3
  dsimp only [fGt, fLt] at hs3 ⊢
  linarith [hs3, h1, h2, h3]

/-- **Simplified Case 2 character-degree reduction** (Eq. (3.9)): for every finite field `F`,
`n ≥ 5`, and `k : ℕ`, with `q = Fintype.card F`, `N_k(U_n(F))` expands in terms of
`U_{n - 1}, U_{n - 2}, U_{n - 3}` plus the interior `P_{n - 2, i₁} ⊓ P_{n - 2, i₂}`
(`0 < i₂ < i₁ < n - 3`) and `Q_{n - 2, i₁, i₂}` (`i₁ < i₂ < n - 3`, `(i₁, i₂) ≠ (0, 1)`)
contributions. -/
theorem numIrredChar_case2_eq_s4 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 5 ≤ n)
    (k : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) k +
        (Fintype.card F : ℤ) *
          numIrredCharDiv (upperUnitriangularGroup (Fin (n - 1)) F) k (Fintype.card F) -
        (Fintype.card F : ℤ) *
          numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k (Fintype.card F) +
        ((Fintype.card F : ℤ) - 1) * (
          (numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k
              (Fintype.card F ^ (n - 2)) : ℤ) -
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F) k
              (Fintype.card F ^ (n - 2)) +
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k
              (Fintype.card F ^ (n - 3)) -
          (Fintype.card F : ℤ) *
            numIrredCharDiv (upperUnitriangularGroup (Fin (n - 3)) F) k
              (Fintype.card F ^ (n - 3))) +
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
              (fun p ↦ 0 < p.2.val ∧ p.2 < p.1 ∧ p.1.val + 1 < n - 2),
            (numIrredCharDiv
              (trivialColSubgroup (n - 2) p.1 F ⊓
                trivialColSubgroup (n - 2) p.2 F : Subgroup _)
              k (Fintype.card F ^ (p.1.val + p.2.val + 1)) : ℤ) +
        ((Fintype.card F : ℤ) - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter
              (fun p ↦ p.1 < p.2 ∧ p.2.val + 1 < n - 2 ∧ ¬ (p.1.val = 0 ∧ p.2.val = 1)),
            (if h : p.1 < p.2 then
              (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) k
                (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
            else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact numIrredChar_case2_eq_s4_add m k

end CaseTwoSplit

end Papers.arxiv_2201_07071
