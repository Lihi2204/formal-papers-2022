module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.StabilizerCleaning
public import Papers.arxiv_2211_02756.StabilizerDichotomy
public import Papers.arxiv_2211_02756.ConcreteCodes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal Printed Stabilizer Errata in Cao–Lackey (`arXiv:2211.02756`)

Concrete code witnesses (`sCNOT211`, `negZ422`, `s311YYI`) and `0`-`sorry` standard-Lean-axioms
disproofs of all eight literal printed stabilizer errata in Cao and Lackey, *Quantum weight
enumerators and tensor networks* (`arXiv:2211.02756`, `enumerators_journal.tex`): E1 (Ex. 3.1,
l. 247), E2 (Thm. 3.5, l. 270), E3 (Ex. 4.1, ll. 389/393/402), E4 (Lem. 4.5, l. 409), E5 (Thm.
4.6, ll. 429–430), E6 (Prop. 5.7, ll. 650–651), E7 (Prop. 5.8, ll. 660–661), and E8 (Ex. 7.1,
ll. 1007–1008).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### 1. Private symplectic generator-basis and trace helpers -/

private abbrev Symp (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private abbrev zero2 : Fin 2 × Fin 2 := ((0 : Fin 2), (0 : Fin 2))

private def pauliGens {n r : ℕ} (s : Fin r → Symp n) : Fin r → Matrix.pauliGroup (Fin n) :=
  fun i ↦ pauliHermOpPauli (s i).1 (s i).2

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := Equiv.sum_comp e fun x ↦ M x x

private lemma pauliHermOp_mulVec_single {n : ℕ} (a b x₀ : Fin n → ZMod 2) :
    Matrix.pauliHermOp a b *ᵥ (fun y : Fin n → ZMod 2 ↦ if y = x₀ then (1 : ℂ) else 0) =
      fun y ↦ if y = x₀ + a then
        Complex.I ^ (∑ i, (a i * b i).val) * (-1 : ℂ) ^ (b ⬝ᵥ x₀).val else 0 := by
  ext y; rw [Matrix.mulVec, dotProduct, Matrix.pauliHermOp_eq_smul_pauliOp]
  simp only [Matrix.smul_apply, Matrix.pauliOp_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x₀ (fun _ _ hx ↦ by simp [hx]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  by_cases hy : y = x₀ + a <;> simp [hy]

private lemma comm_of_sympRepr {n r : ℕ} {g : Fin r → Matrix.pauliGroup (Fin n)}
    {s : Fin r → Symp n} (hrepr : ∀ i, Matrix.pauliSymplecticRepr (g i) = s i)
    (ho : ∀ i j, symplecticPairing (s i).1 (s i).2 (s j).1 (s j).2 = 0) (i j : Fin r) :
    Commute (g i) (g j) :=
  (Matrix.mem_pauliGroup_comm_iff (g i) (g j)).mpr (by simpa [hrepr] using ho i j)

private lemma li_of_sympRepr {n r : ℕ} {g : Fin r → Matrix.pauliGroup (Fin n)}
    {s : Fin r → Symp n} (hrepr : ∀ i, Matrix.pauliSymplecticRepr (g i) = s i)
    (hl : ∀ c : Fin r → ZMod 2, (∑ i, c i • s i) = 0 → c = 0) (c : Fin r → ZMod 2)
    (hc : (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0) : c = 0 :=
  hl c (by simpa [hrepr] using hc)

private def sympSpanCount {n r : ℕ} (s : Fin r → Symp n) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r → ZMod 2)).filter fun c ↦
    let ab := ∑ i, c i • s i; pauliSymplecticWeight ab.1 ab.2 = d).card

private lemma closure_stab_stats {n r : ℕ} {g : Fin r → Matrix.pauliGroup (Fin n)}
    {s : Fin r → Symp n} (hrepr : ∀ i, Matrix.pauliSymplecticRepr (g i) = s i)
    (hsq : ∀ i, (g i).1.1 ^ 2 = 1)
    (ho : ∀ i j, symplecticPairing (s i).1 (s i).2 (s j).1 (s j).2 = 0)
    (hl : ∀ c : Fin r → ZMod 2, (∑ i, c i • s i) = 0 → c = 0) :
    let S := Subgroup.closure (Set.range fun i ↦ (g i).1)
    IsStabilizerSubgroup S ∧ Nat.card S = 2 ^ r ∧
      Module.finrank ℂ (stabilizerCodespace S) = 2 ^ (n - r) :=
  have hc := comm_of_sympRepr hrepr ho; have hl' := li_of_sympRepr hrepr hl
  ⟨isStabilizerSubgroup_closure_of_linIndep hc hsq hl', natCard_closure_of_linIndep hc hsq hl',
   by simpa [Fintype.card_fin] using finrank_stabilizerCodespace_closure_of_linIndep hc hsq hl'⟩

/-! ### 2. Concrete witnesses and public non-vacuity theorems -/

private def sCNOTSymp : Fin 1 → Symp 2 := ![(0, ![1, 1])]
private def lCNOTSymp : Fin 3 → Symp 2 := ![(0, ![1, 1]), (![1, 1], 0), (0, ![0, 1])]
private def cnotGens : Fin 1 → Matrix.pauliGroup (Fin 2) := pauliGens sCNOTSymp

/-- Stabilizer subgroup `⟨Z ⊗ Z⟩` of the `[[2,1,1]]` CNOT code on `Fin 2`. -/
def sCNOT211 : Subgroup (Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) :=
  Subgroup.closure {(pauliHermOpPauli (0 : Fin 2 → ZMod 2) ![1, 1]).1}

/-- Definitional expansion of `sCNOT211`. -/
theorem sCNOT211_def :
    sCNOT211 = Subgroup.closure {(pauliHermOpPauli (0 : Fin 2 → ZMod 2) ![1, 1]).1} := by rfl

/-- Logical `Xbar = X ⊗ X` operator for `sCNOT211`. -/
def xbarCNOT211 : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ := pauliHermOpUnitary ![1, 1] 0

/-- Definitional expansion of `xbarCNOT211`. -/
theorem xbarCNOT211_def : xbarCNOT211 = pauliHermOpUnitary ![1, 1] 0 := by rfl

/-- Logical `Zbar = I ⊗ Z` operator for `sCNOT211`. -/
def zbarCNOT211 : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ := pauliHermOpUnitary 0 ![0, 1]

/-- Definitional expansion of `zbarCNOT211`. -/
theorem zbarCNOT211_def : zbarCNOT211 = pauliHermOpUnitary 0 ![0, 1] := by rfl

/-- CNOT encoding unitary `|b⟩ ⊗ |a⟩ ↦ |b, b + a⟩` on `Fin 2`. -/
def cnotUnitary : Matrix (Fin 2 → ZMod 2) (Unit ⊕ Unit → ZMod 2) ℂ :=
  Matrix.of fun y x ↦ if y 0 = x (.inl ()) ∧ y 1 = x (.inl ()) + x (.inr ()) then 1 else 0

/-- Definitional expansion of `cnotUnitary`. -/
theorem cnotUnitary_def :
    cnotUnitary = Matrix.of fun (y : Fin 2 → ZMod 2) (x : Unit ⊕ Unit → ZMod 2) ↦
      if y 0 = x (.inl ()) ∧ y 1 = x (.inl ()) + x (.inr ()) then 1 else 0 := by rfl

/-- Entry evaluation lemma for `cnotUnitary`. -/
@[simp] theorem cnotUnitary_apply (y : Fin 2 → ZMod 2) (x : Unit ⊕ Unit → ZMod 2) :
    cnotUnitary y x =
      if y 0 = x (.inl ()) ∧ y 1 = x (.inl ()) + x (.inr ()) then 1 else 0 := by rfl

private lemma sCNOT211_eq_closure :
    sCNOT211 = Subgroup.closure (Set.range fun i ↦ (cnotGens i).1) := by
  rw [sCNOT211_def]; congr 1; ext U; simp [cnotGens, pauliGens, sCNOTSymp]

private lemma cnotGens_repr (i : Fin 1) : Matrix.pauliSymplecticRepr (cnotGens i) = sCNOTSymp i :=
  pauliSymplecticRepr_pauliHermOpPauli _ _

private lemma cnotGens_sq (i : Fin 1) : (cnotGens i).1.1 ^ 2 = 1 := pauliHermOpPauli_sq _ _

private lemma cnot211_stats :
    IsStabilizerSubgroup sCNOT211 ∧ Module.finrank ℂ (stabilizerCodespace sCNOT211) = 2 := by
  have h := closure_stab_stats cnotGens_repr cnotGens_sq (by decide) (by decide)
  rw [← sCNOT211_eq_closure] at h; exact ⟨h.1, h.2.2⟩

private lemma cnot211_weightA (d : ℕ) : scalarWeightA qubitPauliMat zero2 d
    (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) =
    4 * (sympSpanCount sCNOTSymp d : ℂ) := by
  rw [scalarWeightA_stabilizerProjFin2 cnot211_stats.1 d, cnot211_stats.2, sCNOT211_eq_closure,
    card_filter_signedPauliFinset_closure (comm_of_sympRepr cnotGens_repr (by decide)) cnotGens_sq
      (li_of_sympRepr cnotGens_repr (by decide)) d]
  simp [sympSpanCount, cnotGens_repr]; norm_num

private lemma cnot211_weightB (d : ℕ) : scalarWeightB qubitPauliMat zero2 d
    (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) =
    2 * (sympSpanCount lCNOTSymp d : ℂ) := by
  have ho : ∀ (j : Fin 3) (i : Fin 1),
      symplecticPairing (lCNOTSymp j).1 (lCNOTSymp j).2 (sCNOTSymp i).1 (sCNOTSymp i).2 = 0 := by
    decide
  rw [scalarWeightB_stabilizerProjFin2 cnot211_stats.1 d, cnot211_stats.2, sCNOT211_eq_closure,
    card_filter_normalizerSympFinset_closure (comm_of_sympRepr cnotGens_repr (by decide))
      cnotGens_sq (li_of_sympRepr cnotGens_repr (by decide)) (L := pauliGens lCNOTSymp)
      (fun j i ↦ by simpa [pauliGens, cnotGens_repr] using ho j i)
      (li_of_sympRepr (fun _ ↦ pauliSymplecticRepr_pauliHermOpPauli _ _) (by decide))
      (by simp) d]
  simp [sympSpanCount, pauliGens]

/-- Non-vacuity witness for the `[[2,1,1]]` CNOT stabilizer code and `cnotUnitary`. -/
theorem cnot211_hyps :
    IsStabilizerSubgroup sCNOT211 ∧ Module.finrank ℂ (stabilizerCodespace sCNOT211) = 2 ∧
      stabilizerMinDist sCNOT211 = 1 ∧ cnotUnitaryᴴ * cnotUnitary = 1 ∧
      xbarCNOT211 ∈ Matrix.pauliGroup (Fin 2) ∧ zbarCNOT211 ∈ Matrix.pauliGroup (Fin 2) ∧
      xbarCNOT211.1.IsHermitian ∧ zbarCNOT211.1.IsHermitian ∧
      (∀ U ∈ sCNOT211, xbarCNOT211 * U = U * xbarCNOT211) ∧
      (∀ U ∈ sCNOT211, zbarCNOT211 * U = U * zbarCNOT211) ∧
      xbarCNOT211.1 * zbarCNOT211.1 = -(zbarCNOT211.1 * xbarCNOT211.1) ∧
      (∀ b : ZMod 2, (cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) 1) ∈
        stabilizerCodespace sCNOT211) ∧
      (∀ b : ZMod 2, xbarCNOT211.1 *ᵥ
        (cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) 1) =
        cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) 1) ∧
      (∀ b : ZMod 2, zbarCNOT211.1 *ᵥ
        (cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) 1) = ((-1 : ℂ) ^ b.val) •
          (cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) 1)) := by
  obtain ⟨hS, hk⟩ := cnot211_stats
  have hdist : stabilizerMinDist sCNOT211 = 1 := by
    rw [stabilizerMinDist_eq_sInf_weight_ne hS]
    have hmem (d : ℕ) : (Module.finrank ℂ (stabilizerCodespace sCNOT211) : ℂ)⁻¹ *
        scalarWeightB qubitPauliMat zero2 d (stabilizerProjFin2 sCNOT211)
          (stabilizerProjFin2 sCNOT211) ≠ ((Module.finrank ℂ
        (stabilizerCodespace sCNOT211) : ℂ) ^ 2)⁻¹ * scalarWeightA qubitPauliMat zero2 d
        (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) ↔
        sympSpanCount sCNOTSymp d ≠ sympSpanCount lCNOTSymp d := by
      rw [cnot211_weightA, cnot211_weightB, hk, ← mul_assoc, ← mul_assoc]
      norm_num; exact not_congr eq_comm
    refine le_antisymm (Nat.sInf_le ((hmem 1).mpr (by decide)))
      (le_csInf ⟨1, (hmem 1).mpr (by decide)⟩ fun d hd ↦ ?_)
    by_contra! hlt; have hd0 : d = 0 := by omega
    subst hd0; exact (hmem 0).mp hd (by decide)
  have hiso : cnotUnitaryᴴ * cnotUnitary = 1 := by
    ext x₁ x₂
    let y₀ : Fin 2 → ZMod 2 := ![x₁ (.inl ()), x₁ (.inl ()) + x₁ (.inr ())]
    have hy₀ (y) : (y 0 = x₁ (.inl ()) ∧ y 1 = x₁ (.inl ()) + x₁ (.inr ())) ↔ y = y₀ :=
      ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2], fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single y₀
      (fun y _ hy ↦ by simp [Matrix.conjTranspose_apply, (hy₀ y).not.mpr hy])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [Matrix.conjTranspose_apply, cnotUnitary_apply, Matrix.one_apply]
    have hx : (x₁ (.inl ()) = x₂ (.inl ()) ∧
        x₁ (.inl ()) + x₁ (.inr ()) = x₂ (.inl ()) + x₂ (.inr ())) ↔ x₁ = x₂ :=
      ⟨fun ⟨hl, hr⟩ ↦ funext fun s ↦ by
        rw [hl] at hr; have := add_left_cancel hr; rcases s with ⟨⟩ | ⟨⟩ <;> assumption,
       fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    by_cases hx12 : x₁ = x₂
    · subst hx12; simp [y₀]
    · simp [y₀, hx.not.mpr hx12, hx12]
  have hcomm (a b : Fin 2 → ZMod 2) (hp : symplecticPairing a b 0 ![1, 1] = 0)
      (U : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) (hU : U ∈ sCNOT211) :
      pauliHermOpUnitary a b * U = U * pauliHermOpUnitary a b := by
    rw [sCNOT211_eq_closure] at hU
    have hm := (normalizerSympMem_closure_iff (comm_of_sympRepr cnotGens_repr (by decide))
      cnotGens_sq a b).mpr fun i ↦ by simpa [cnotGens_repr, sCNOTSymp, Fin.eq_zero i] using hp
    exact Subtype.ext <| by
      simpa [coe_pauliHermOpUnitary] using (normalizerSympMem_def _ a b).mp hm U hU
  have hac : xbarCNOT211.1 * zbarCNOT211.1 = -(zbarCNOT211.1 * xbarCNOT211.1) := by
    have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli ![1, 1] 0) (pauliHermOpPauli 0 ![0, 1])
    rw [pauliSymplecticRepr_pauliHermOpPauli, pauliSymplecticRepr_pauliHermOpPauli,
      show symplecticPairing (![1, 1] : Fin 2 → ZMod 2) 0 0 ![0, 1] = 1 by decide,
      show (1 : ZMod 2).val = 1 from rfl] at hc
    simpa [xbarCNOT211_def, zbarCNOT211_def, pauliHermOpPauli_def] using hc
  let ket (b : ZMod 2) := cnotUnitary *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)
  have hvec (b : ZMod 2) : ket b = fun y ↦ if y = ![b, b] then 1 else 0 := by
    ext y; dsimp only [ket]
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0))
      (fun x _ hx ↦ by simp [hx]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [show (y 0 = b ∧ y 1 = b) ↔ y = ![b, b] from
      ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2], fun h ↦ h ▸ ⟨rfl, rfl⟩⟩]
  have hcode (b : ZMod 2) : ket b ∈ stabilizerCodespace sCNOT211 := by
    rw [mem_stabilizerCodespace_iff]
    refine fun U hU ↦ Subgroup.closure_induction (p := fun V _ ↦ V.1 *ᵥ _ = _) (fun V hV ↦ ?_)
      (by simp) (fun A B _ _ hA hB ↦ by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hB, hA])
      (fun A _ hA ↦ by simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using
        (congrArg (A⁻¹.1 *ᵥ ·) hA).symm) hU
    rw [Set.mem_singleton_iff] at hV; subst hV
    simp_rw [hvec, coe_pauliHermOpPauli, pauliHermOp_mulVec_single]
    have h0 : (![1, 1] : Fin 2 → ZMod 2) ⬝ᵥ ![b, b] = 0 := by
      rcases zmod2_cases b with rfl | rfl <;> decide
    ext y; simp [h0]
  have hX_act (b : ZMod 2) : xbarCNOT211.1 *ᵥ ket b = ket (b + 1) := by
    simp_rw [hvec, xbarCNOT211_def, coe_pauliHermOpUnitary, pauliHermOp_mulVec_single]
    ext y; simp [show ![b, b] + ![1, 1] = ![b + 1, b + 1] from
      funext fun i ↦ by fin_cases i <;> simp]
  have hZ_act (b : ZMod 2) : zbarCNOT211.1 *ᵥ ket b = ((-1 : ℂ) ^ b.val) • ket b := by
    simp_rw [hvec, zbarCNOT211_def, coe_pauliHermOpUnitary, pauliHermOp_mulVec_single]
    have hdot : (![0, 1] : Fin 2 → ZMod 2) ⬝ᵥ ![b, b] = b := by
      rcases zmod2_cases b with rfl | rfl <;> decide
    ext y; by_cases hy : y = ![b, b] <;> simp [hy, hdot]
  exact ⟨hS, hk, hdist, hiso, pauliHermOpUnitary_mem_pauliGroup _ _,
    pauliHermOpUnitary_mem_pauliGroup _ _,
    by rw [xbarCNOT211_def, coe_pauliHermOpUnitary]; exact isHermitian_pauliHermOp _ _,
    by rw [zbarCNOT211_def, coe_pauliHermOpUnitary]; exact isHermitian_pauliHermOp _ _,
    hcomm ![1, 1] 0 (by decide), hcomm 0 ![0, 1] (by decide), hac, hcode, hX_act, hZ_act⟩

private def negZ422Symp : Fin 3 → Symp 5 :=
  ![(0, ![1, 0, 0, 0, 0]), (![0, 1, 1, 1, 1], 0), (0, ![0, 1, 1, 1, 1])]

private def negZ422Gens : Fin 3 → Matrix.pauliGroup (Fin 5) :=
  ![⟨negOneUnitary (Fin 5) * pauliHermOpUnitary 0 ![1, 0, 0, 0, 0],
      mul_mem (negOneUnitary_mem_pauliGroup (Fin 5)) (pauliHermOpUnitary_mem_pauliGroup _ _)⟩,
    pauliHermOpPauli ![0, 1, 1, 1, 1] 0, pauliHermOpPauli 0 ![0, 1, 1, 1, 1]]

/-- Signed distance-2 stabilizer code `⟨-Z ⊗ I⁴, I ⊗ XXXX, I ⊗ ZZZZ⟩` on `Fin 5`. -/
def negZ422 : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) :=
  Subgroup.closure {negOneUnitary (Fin 5) * pauliHermOpUnitary 0 ![1, 0, 0, 0, 0],
    pauliHermOpUnitary ![0, 1, 1, 1, 1] 0, pauliHermOpUnitary 0 ![0, 1, 1, 1, 1]}

/-- Definitional expansion of `negZ422`. -/
theorem negZ422_def :
    negZ422 = Subgroup.closure {negOneUnitary (Fin 5) * pauliHermOpUnitary 0 ![1, 0, 0, 0, 0],
      pauliHermOpUnitary ![0, 1, 1, 1, 1] 0, pauliHermOpUnitary 0 ![0, 1, 1, 1, 1]} := by rfl

private lemma negZ422_eq_closure :
    negZ422 = Subgroup.closure (Set.range fun i ↦ (negZ422Gens i).1) := by
  rw [negZ422_def]; congr 1; ext U
  simp [Fin.exists_fin_succ, negZ422Gens, pauliHermOpPauli_def, eq_comm]

private lemma negZ422Gens_repr (i : Fin 3) :
    Matrix.pauliSymplecticRepr (negZ422Gens i) = negZ422Symp i := by
  fin_cases i <;> dsimp
  · have h0 : negZ422Gens 0 = ⟨negOneUnitary (Fin 5), negOneUnitary_mem_pauliGroup (Fin 5)⟩ *
        pauliHermOpPauli 0 ![1, 0, 0, 0, 0] :=
      Subtype.ext <| Subtype.ext <| by simp [negZ422Gens, pauliHermOpPauli_def]
    rw [h0, Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary,
      pauliSymplecticRepr_pauliHermOpPauli]; exact Prod.ext (zero_add _) (zero_add _)
  · exact pauliSymplecticRepr_pauliHermOpPauli _ _
  · exact pauliSymplecticRepr_pauliHermOpPauli _ _

private lemma negZ422Gens_sq (i : Fin 3) : (negZ422Gens i).1.1 ^ 2 = 1 := by
  fin_cases i
  · simp [negZ422Gens, sq, coe_negOneUnitary, Matrix.pauliHermOp_mul_self]
  · exact pauliHermOpPauli_sq _ _
  · exact pauliHermOpPauli_sq _ _

private lemma negZ422_wt1_solve (k : Fin 5) (ak bk : ZMod 2) (hne : ak ≠ 0 ∨ bk ≠ 0)
    (h : ∀ i : Fin 3, symplecticPairing (Pi.single k ak) (Pi.single k bk)
      (negZ422Symp i).1 (negZ422Symp i).2 = 0) : ak = 0 ∧ bk = 1 ∧ k = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rcases zmod2_cases ak with rfl | rfl <;> rcases zmod2_cases bk with rfl | rfl <;>
    fin_cases k <;> dsimp at h0 h1 h2 hne ⊢ <;>
    simp_all [negZ422Symp, symplecticPairing_def, dotProduct, Fin.sum_univ_five]

/-- Non-vacuity witness for `negZ422` (`Nat.card = 8`, `finrank = 4`, `stabilizerMinDist = 2`). -/
theorem negZ422_hyps :
    IsStabilizerSubgroup negZ422 ∧ Nat.card negZ422 = 8 ∧
      Module.finrank ℂ (stabilizerCodespace negZ422) = 4 ∧ stabilizerMinDist negZ422 = 2 := by
  have hcomm := comm_of_sympRepr negZ422Gens_repr (by decide)
  have hli := li_of_sympRepr negZ422Gens_repr (by decide)
  obtain ⟨hS, hcard, hdim⟩ := closure_stab_stats negZ422Gens_repr negZ422Gens_sq (by decide)
    (by decide)
  rw [← negZ422_eq_closure] at hS hcard hdim
  have hU2 : pauliHermOpPauli (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) 0 ∈ Subgroup.normalizer
      (negZ422.subgroupOf (Matrix.pauliGroup (Fin 5)) : Set (Matrix.pauliGroup (Fin 5))) := by
    rw [← normalizerSympMem_iff_mem_normalizer hS, negZ422_eq_closure,
      normalizerSympMem_closure_iff hcomm negZ422Gens_sq]
    intro i; rw [negZ422Gens_repr]; fin_cases i <;> decide
  have hU2_not : pauliHermOpPauli (![0, 1, 1, 0, 0] : Fin 5 → ZMod 2) 0 ∉
      Subgroup.center (Matrix.pauliGroup (Fin 5)) ⊔
        negZ422.subgroupOf (Matrix.pauliGroup (Fin 5)) := by
    rw [← isSignedPauliMem_iff_mem_center_sup hS, negZ422_eq_closure,
      isSignedPauliMem_closure_iff hcomm negZ422Gens_sq hli]
    simp_rw [negZ422Gens_repr]; decide
  have hle : stabilizerMinDist negZ422 ≤ 2 := (stabilizerMinDist_le hU2 hU2_not).trans_eq
    (by rw [pauliWeight_def, pauliSymplecticRepr_pauliHermOpPauli]; decide)
  have hge : 2 ≤ stabilizerMinDist negZ422 := by
    rw [le_stabilizerMinDist_iff ⟨_, hU2, hU2_not⟩]; intro U hnorm hnot; by_contra! hlt
    have hwt1 : pauliWeight U = 1 := by
      have h0 : pauliWeight U ≠ 0 :=
        fun h ↦ hnot (Subgroup.mem_sup_left ((pauliWeight_eq_zero_iff U).mp h))
      omega
    rw [pauliWeight_def, pauliSymplecticWeight_def, Finset.card_eq_one] at hwt1
    obtain ⟨k, hk⟩ := hwt1
    set a := (Matrix.pauliSymplecticRepr U).1; set b := (Matrix.pauliSymplecticRepr U).2
    have hk_mem : k ∈ Finset.univ.filter fun i : Fin 5 ↦ a i ≠ 0 ∨ b i ≠ 0 := by
      rw [hk]; exact Finset.mem_singleton_self k
    have hab_off (s : Fin 5) (hs : s ≠ k) : a s = 0 ∧ b s = 0 := by
      simpa using show s ∉ Finset.univ.filter fun i : Fin 5 ↦ a i ≠ 0 ∨ b i ≠ 0 by
        rw [hk]; simp [hs]
    have ha_eq : a = Pi.single k (a k) := funext fun s ↦
      if hs : s = k then hs ▸ by simp else by simp [hs, (hab_off s hs).1]
    have hb_eq : b = Pi.single k (b k) := funext fun s ↦
      if hs : s = k then hs ▸ by simp else by simp [hs, (hab_off s hs).2]
    have hsp (i : Fin 3) : symplecticPairing (Pi.single k (a k)) (Pi.single k (b k))
        (negZ422Symp i).1 (negZ422Symp i).2 = 0 := by
      have hpair := (Matrix.mem_pauliGroup_comm_iff U (negZ422Gens i)).mp
        (Subtype.ext (hS.mem_normalizer_iff_commute.mp hnorm _
          (negZ422_eq_closure ▸ Subgroup.subset_closure ⟨i, rfl⟩)))
      rw [negZ422Gens_repr] at hpair
      change symplecticPairing a b (negZ422Symp i).1 (negZ422Symp i).2 = 0 at hpair
      rwa [ha_eq, hb_eq] at hpair
    obtain ⟨hak0, hbk1, hk0⟩ := negZ422_wt1_solve k (a k) (b k) (Finset.mem_filter.mp hk_mem).2 hsp
    have hZ : U * negZ422Gens 0 ∈ Subgroup.center (Matrix.pauliGroup (Fin 5)) := by
      rw [Matrix.mem_center_pauliGroup_iff, Matrix.pauliSymplecticRepr_mul, negZ422Gens_repr]
      change (a, b) + negZ422Symp 0 = (0, 0); rw [ha_eq, hb_eq, hak0, hbk1, hk0]; decide
    have hinv : (negZ422Gens 0)⁻¹ ∈ negZ422.subgroupOf (Matrix.pauliGroup (Fin 5)) := by
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_inv]
      exact negZ422.inv_mem (negZ422_eq_closure ▸ Subgroup.subset_closure ⟨0, rfl⟩)
    have hmul : U * negZ422Gens 0 * (negZ422Gens 0)⁻¹ ∈
        Subgroup.center (Matrix.pauliGroup (Fin 5)) ⊔
          negZ422.subgroupOf (Matrix.pauliGroup (Fin 5)) :=
      mul_mem (Subgroup.mem_sup_left hZ) (Subgroup.mem_sup_right hinv)
    rw [mul_inv_cancel_right] at hmul; exact hnot hmul
  norm_num at hcard hdim; exact ⟨hS, hcard, hdim, le_antisymm hle hge⟩

private def s311YYISymp : Fin 2 → Symp 3 := ![(![1, 1, 0], ![1, 1, 0]), (0, ![1, 1, 1])]
private def s311YYIGens : Fin 2 → Matrix.pauliGroup (Fin 3) := pauliGens s311YYISymp

/-- Three-qubit stabilizer code `⟨Y ⊗ Y ⊗ I, Z ⊗ Z ⊗ Z⟩` on `Fin 3`. -/
def s311YYI : Subgroup (Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ) :=
  Subgroup.closure {(pauliHermOpPauli (![1, 1, 0] : Fin 3 → ZMod 2) ![1, 1, 0]).1,
    (pauliHermOpPauli (0 : Fin 3 → ZMod 2) ![1, 1, 1]).1}

/-- Definitional expansion of `s311YYI`. -/
theorem s311YYI_def :
    s311YYI = Subgroup.closure {(pauliHermOpPauli (![1, 1, 0] : Fin 3 → ZMod 2) ![1, 1, 0]).1,
      (pauliHermOpPauli (0 : Fin 3 → ZMod 2) ![1, 1, 1]).1} := by rfl

private lemma s311YYI_eq_closure :
    s311YYI = Subgroup.closure (Set.range fun i ↦ (s311YYIGens i).1) := by
  rw [s311YYI_def]; congr 1; ext U
  simp [Fin.exists_fin_succ, s311YYIGens, pauliGens, s311YYISymp, eq_comm]

private lemma s311YYIGens_repr (i : Fin 2) :
    Matrix.pauliSymplecticRepr (s311YYIGens i) = s311YYISymp i :=
  pauliSymplecticRepr_pauliHermOpPauli _ _

private lemma s311YYIGens_sq (i : Fin 2) : (s311YYIGens i).1.1 ^ 2 = 1 := pauliHermOpPauli_sq _ _

/-- Non-vacuity witness for `s311YYI` (`Nat.card = 4`, `finrank = 2`). -/
theorem s311YYI_hyps :
    IsStabilizerSubgroup s311YYI ∧ Nat.card s311YYI = 4 ∧
      Module.finrank ℂ (stabilizerCodespace s311YYI) = 2 := by
  have h := closure_stab_stats s311YYIGens_repr s311YYIGens_sq (by decide) (by decide)
  rw [← s311YYI_eq_closure] at h; simpa using h

/-! ### 3. Disproofs of all eight literal printed stabilizer errata (E1–E8) -/

/-- **E1 (Example 3.1, line 247)**: refutes `d(S) = inf {d | A_d ≠ B_d}` on `stabilizer513`. -/
theorem not_stabilizerMinDist_eq_sInf_unnormalized :
    ∃ S : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ),
      IsStabilizerSubgroup S ∧ stabilizerMinDist S ≠
        sInf {d : ℕ | scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d
          (stabilizerProjFin2 S) (stabilizerProjFin2 S) ≠ scalarWeightB qubitPauliMat
          ((0 : Fin 2), (0 : Fin 2)) d (stabilizerProjFin2 S) (stabilizerProjFin2 S)} := by
  refine ⟨stabilizer513, isStabilizerSubgroup_stabilizer513, ?_⟩
  have hA0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) scalarEnumA_stabilizer513
  have hB0 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) scalarEnumB_stabilizer513
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_scalarEnumA, coeff_scalarEnumB,
    Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X_pow] at hA0 hB0
  norm_num at hA0 hB0
  intro heq
  have hle0 := Nat.sInf_le (s := {d : ℕ | scalarWeightA qubitPauliMat zero2 d
      (stabilizerProjFin2 stabilizer513) (stabilizerProjFin2 stabilizer513) ≠
      scalarWeightB qubitPauliMat zero2 d (stabilizerProjFin2 stabilizer513)
        (stabilizerProjFin2 stabilizer513)}) fun h ↦ by
    rw [show scalarWeightA qubitPauliMat zero2 0 (stabilizerProjFin2 stabilizer513)
        (stabilizerProjFin2 stabilizer513) = 4 by linear_combination (4 : ℂ) * hA0,
      show scalarWeightB qubitPauliMat zero2 0 (stabilizerProjFin2 stabilizer513)
        (stabilizerProjFin2 stabilizer513) = 2 by linear_combination (2 : ℂ) * hB0] at h
    norm_num at h
  rw [stabilizerMinDist_stabilizer513] at heq; rw [← heq] at hle0; norm_num at hle0

/-- **E2 (Theorem 3.5, line 270)**: refutes the unscaled `|T_C⟩⟨T_C|` weight recurrence at
`d = 2` on `sCNOT211` and `cnotUnitary` (`12 ≠ 3`). -/
theorem not_scalarWeightA_ketBra_encodingStabilizer_unscaled :
    let M := (ketBra (choiEncodingStateOption cnotUnitary)).submatrix
      (sitePiEquiv (Option (Fin 2))) (sitePiEquiv (Option (Fin 2)))
    scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 2 M M ≠
      (4 : ℂ)⁻¹ * scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 2
          (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) +
        (2 : ℂ)⁻¹ * scalarWeightB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 1
          (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) -
        (4 : ℂ)⁻¹ * scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 1
          (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) := by
  intro M
  rcases cnot211_hyps with ⟨hS, hk, _, hiso, hXm, hZm, hXh, hZh, hXc, hZc, hXZ, hcode, hX, hZ⟩
  have hsucc := scalarWeightA_ketBra_encodingStabilizer_succ hS hk hXm hZm hXh hZh hXc hZc hXZ
    hiso hcode hX hZ 1
  change scalarWeightA qubitPauliMat zero2 2 M M = _ at hsucc
  rw [hsucc, cnot211_weightA 2, cnot211_weightB 1, cnot211_weightA 1,
    show sympSpanCount sCNOTSymp 2 = 1 by decide, show sympSpanCount lCNOTSymp 1 = 2 by decide,
    show sympSpanCount sCNOTSymp 1 = 0 by decide]; norm_num

private lemma trace_encodingProj_cnot :
    (stabilizerProjector (encodingStabilizer sCNOT211 xbarCNOT211 zbarCNOT211)).trace = 1 ∧
      (ketBra (choiEncodingStateOption cnotUnitary)).trace = 2 := by
  rcases cnot211_hyps with ⟨hS, hk, _, hiso, hXm, hZm, hXh, hZh, hXc, hZc, hXZ, hcode, hX, hZ⟩
  have htr : (stabilizerProjector (encodingStabilizer sCNOT211 xbarCNOT211 zbarCNOT211)).trace =
      1 := by
    rw [trace_stabilizerProjector_eq_finrank
        (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ),
      finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ]; norm_num
  have htr2 := congrArg Matrix.trace (stabilizerProjector_encodingStabilizer_eq_ketBra hS hk hXm hZm
    hXh hZh hXc hZc hXZ hiso hcode hX hZ)
  rw [htr, Matrix.trace_smul, smul_eq_mul] at htr2; exact ⟨htr, by linear_combination -2 * htr2⟩

/-- **E3 (Example 4.1, line 389)**: `|T_C⟩⟨T_C|` has trace `2 ≠ 1` and cannot equal the
trace-1 encoding stabilizer projector. -/
theorem not_ketBra_choiEncodingState_eq_stabilizerProjFin2 :
    ketBra (choiEncodingStateOption cnotUnitary) ≠
      stabilizerProjector (encodingStabilizer sCNOT211 xbarCNOT211 zbarCNOT211) := by
  intro heq; have htr := congrArg Matrix.trace heq
  rw [trace_encodingProj_cnot.1, trace_encodingProj_cnot.2] at htr; norm_num at htr

/-- **E3 (Example 4.1, line 393)**: `Tr((I ⊗ I) |T_C⟩⟨T_C|) = 2 ≠ ±1` on `sCNOT211`. -/
theorem not_tr_choiEncodingState_eq_pm_one :
    let M := (ketBra (choiEncodingStateOption cnotUnitary)).submatrix
      (sitePiEquiv (Option (Fin 2))) (sitePiEquiv (Option (Fin 2)))
    (1 * M).trace ≠ 1 ∧ (1 * M).trace ≠ -1 := by
  intro M
  rw [one_mul, trace_submatrix_equiv (sitePiEquiv (Option (Fin 2))), trace_encodingProj_cnot.2]
  norm_num

/-- **E3 (Example 4.1, line 402)**: `∑_P A^{(none)}(P, P; |T_C⟩⟨T_C|) ≠ B(sCNOT211)` (`4 ≠ 2`). -/
theorem not_sum_vectorEnumA_ketBra_eq_scalarEnumB :
    let M := (ketBra (choiEncodingStateOption cnotUnitary)).submatrix
      (sitePiEquiv (Option (Fin 2))) (sitePiEquiv (Option (Fin 2)))
    ∑ p : Fin 2 × Fin 2, vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) none M M p p ≠
      scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) := by
  intro M heq
  rcases cnot211_hyps with ⟨hS, hk, _, hiso, hXm, hZm, hXh, hZh, hXc, hZc, hXZ, hcode, hX, hZ⟩
  have hsum := sum_vectorEnumA_ketBra_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ
    hiso hcode hX hZ
  change _ = (2 : ℂ) • _ at hsum
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) (hsum.symm.trans heq)
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_scalarEnumB] at hc
  rw [cnot211_weightB 0, show sympSpanCount lCNOTSymp 0 = 1 by decide] at hc; norm_num at hc

/-- **E4 (Lemma 4.5, line 409)**: on `S = ⟨X⟩` over `Fin 1`, `p = Y` and `p' = Z` satisfy
`p ≠ p'` and `Y Z = i X ∈ ±S`, yet `A^{(0)}(Y, Z) = 0`. -/
theorem not_lemma45_offdiag_iff_prod_mem :
    ∃ (S : Subgroup (Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ)) (j : Fin 1) (p p' : Fin 2 × Fin 2),
      IsStabilizerSubgroup S ∧ p ≠ p' ∧
        isSignedPauliMem S (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) ∧
        vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0 := by
  let symp : Fin 1 → Symp 1 := ![(![1], 0)]
  let gens : Fin 1 → Matrix.pauliGroup (Fin 1) := pauliGens symp
  let S : Subgroup (Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ) :=
    Subgroup.closure (Set.range fun i ↦ (gens i).1)
  have hrepr : ∀ i, Matrix.pauliSymplecticRepr (gens i) = symp i := fun _ ↦
    pauliSymplecticRepr_pauliHermOpPauli _ _
  have hS : IsStabilizerSubgroup S := isStabilizerSubgroup_closure_of_linIndep
    (comm_of_sympRepr hrepr (by decide)) (fun _ ↦ pauliHermOpPauli_sq _ _)
    (li_of_sympRepr hrepr (by decide))
  refine ⟨S, 0, (1, 1), (0, 1), hS, by decide, ?_, ?_⟩
  · refine (isSignedPauliMem_def _ _ _).mpr ⟨true, (gens 0).1, Subgroup.subset_closure ⟨0, rfl⟩, ?_⟩
    simp only [↓reduceIte, one_smul, gens, pauliGens, coe_pauliHermOpPauli, symp]
    congr 1 <;> ext i <;> fin_cases i <;> decide
  · by_contra hne
    obtain ⟨hp0, _⟩ := (vectorEnumA_stabilizerProjFin2_ne_zero_iff hS 0 (by decide)).mp hne
    exact (by decide : ¬(((1, 1) : Fin 2 × Fin 2) = (0, 0) ∨ ((0, 1) : Fin 2 × Fin 2) = (0, 0)))
      hp0

/-- **E5 (Theorem 4.6, lines 429–430)**: `negZ422` has `d = 2` and `-Z ⊗ I⁴ ∈ negZ422`,
producing `-16` (`-4`) signs at `((0, 0), (0, 1))` that falsify the unsigned `(I, P)` formula. -/
theorem not_theorem46_unsigned_offdiag (P : Fin 2 × Fin 2) (fA fB : Polynomial ℂ) :
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 0
        (stabilizerProjFin2 negZ422) (stabilizerProjFin2 negZ422) ≠
      Matrix.of (fun a b ↦ if (a = (0, 0) ∨ a = P) ∧ (b = (0, 0) ∨ b = P) then fA else 0) ∧
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 0
        (stabilizerProjFin2 negZ422) (stabilizerProjFin2 negZ422) ≠
      Matrix.of (fun a b ↦ if (a = (0, 0) ∨ a = P) ∧ (b = (0, 0) ∨ b = P) then fB else 0) := by
  rcases negZ422_hyps with ⟨hS, _, hdim, _⟩
  let f₀ : {s : Fin 5 // s ≠ 0} → Fin 2 × Fin 2 := fun _ ↦ (0, 0)
  let u₀ : Fin 5 → Fin 2 × Fin 2 := legInsert 0 (0, 0) f₀
  let u₁ : Fin 5 → Fin 2 × Fin 2 := legInsert 0 (0, 1) f₀
  have hidx₀ : pauliIdxEquiv (Fin 5) u₀ = (0, 0) := by ext i <;> fin_cases i <;> simp [u₀, f₀]
  have hidx₁ : pauliIdxEquiv (Fin 5) u₁ = (0, ![1, 0, 0, 0, 0]) := by
    ext i <;> fin_cases i <;> simp [u₁, f₀, finTwoEquivZModTwo_apply]
  have hu₀ : multiOp qubitPauliMat u₀ = 1 := by
    rw [← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, hidx₀,
      show Matrix.pauliHermOp (0 : Fin 5 → ZMod 2) 0 = 1 by simp [Matrix.pauliHermOp_def]]
    ext y x; simp [Matrix.one_apply]
  have hP_tr : (stabilizerProjFin2 negZ422).trace = 4 := by
    rw [stabilizerProjFin2_def, trace_submatrix_equiv (sitePiEquiv (Fin 5)),
      trace_stabilizerProjector_eq_finrank hS, hdim]; norm_num
  have hP2 : stabilizerProjFin2 negZ422 * stabilizerProjFin2 negZ422 =
      stabilizerProjFin2 negZ422 := by
    rw [stabilizerProjFin2_def, Matrix.submatrix_mul_equiv,
      stabilizerProjector_mul_self (stabilizer_set_finite hS)]
  have hU0_mem : (negZ422Gens 0).1 ∈ negZ422 :=
    negZ422_eq_closure ▸ Subgroup.subset_closure ⟨0, rfl⟩
  have hU0_mat : (negZ422Gens 0).1.1 =
      (if false then (1 : ℂ) else -1) • Matrix.pauliHermOp 0 ![1, 0, 0, 0, 0] := by
    simp [negZ422Gens, coe_negOneUnitary]
  have hnot_shape (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Polynomial ℂ)) (f : Polynomial ℂ)
      (c : ℂ) (hc : c ≠ 0) (h00 : (M (0, 0) (0, 0)).coeff 0 = c)
      (h01 : (M (0, 0) (0, 1)).coeff 0 = -c) : M ≠ Matrix.of (fun a b ↦
        if (a = (0, 0) ∨ a = P) ∧ (b = (0, 0) ∨ b = P) then f else 0) := by
    intro heq
    have q00 := congrArg (fun N : Matrix _ _ (Polynomial ℂ) ↦ (N (0, 0) (0, 0)).coeff 0) heq
    have q01 := congrArg (fun N : Matrix _ _ (Polynomial ℂ) ↦ (N (0, 0) (0, 1)).coeff 0) heq
    rw [h00] at q00; rw [h01] at q01
    by_cases hP : P = (0, 1)
    · simp only [Matrix.of_apply, true_or, hP, or_true, and_self, ↓reduceIte] at q00 q01
      apply hc; linear_combination (q00 - q01) / 2
    · have hf : ¬(((0, 1) : Fin 2 × Fin 2) = (0, 0) ∨ ((0, 1) : Fin 2 × Fin 2) = P) := by
        simp [Ne.symm hP]
      simp only [Matrix.of_apply, hf, and_false, ↓reduceIte, Polynomial.coeff_zero,
        neg_eq_zero] at q01; exact hc q01
  refine ⟨hnot_shape _ fA 16 (by norm_num) ?_ ?_, hnot_shape _ fB 4 (by norm_num) ?_ ?_⟩
  · rw [coeff_vectorEnumA_apply, vectorWeightA_def, weightShell_zero, Finset.sum_singleton]
    change ((multiOp qubitPauliMat u₀)ᴴ * stabilizerProjFin2 negZ422).trace *
      (multiOp qubitPauliMat u₀ * stabilizerProjFin2 negZ422).trace = 16
    rw [hu₀, Matrix.conjTranspose_one, Matrix.one_mul, hP_tr]; norm_num
  · simp only [coeff_vectorEnumA_apply, vectorWeightA_def, weightShell_zero, Finset.sum_singleton]
    change ((multiOp qubitPauliMat u₀)ᴴ * stabilizerProjFin2 negZ422).trace *
      (multiOp qubitPauliMat u₁ * stabilizerProjFin2 negZ422).trace = -16
    rw [hu₀, Matrix.conjTranspose_one, Matrix.one_mul, hP_tr, stabilizerProjFin2_def,
      ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.submatrix_mul_equiv,
      trace_submatrix_equiv (sitePiEquiv (Fin 5)), hidx₁,
      trace_pauliHermOp_mul_stabilizerProjector_of_mem hS hU0_mem hU0_mat, hdim]; norm_num
  · rw [coeff_vectorEnumB_apply, vectorWeightB_def, weightShell_zero, Finset.sum_singleton]
    change ((multiOp qubitPauliMat u₀)ᴴ * stabilizerProjFin2 negZ422 *
      multiOp qubitPauliMat u₀ * stabilizerProjFin2 negZ422).trace = 4
    rw [hu₀, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hP2, hP_tr]
  · simp only [coeff_vectorEnumB_apply, vectorWeightB_def, weightShell_zero, Finset.sum_singleton]
    change ((multiOp qubitPauliMat u₀)ᴴ * stabilizerProjFin2 negZ422 *
      multiOp qubitPauliMat u₁ * stabilizerProjFin2 negZ422).trace = -4
    rw [hu₀, Matrix.conjTranspose_one, Matrix.one_mul, stabilizerProjFin2_def,
      ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, trace_submatrix_equiv (sitePiEquiv (Fin 5)), hidx₁,
      show Matrix.pauliHermOp (0 : Fin 5 → ZMod 2) ![1, 0, 0, 0, 0] = (-1 : ℂ) • (negZ422Gens 0).1.1
        from by rw [hU0_mat]; simp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_stabilizerProjector_eq_self (stabilizer_set_finite hS) hU0_mem,
      stabilizerProjector_mul_self (stabilizer_set_finite hS), Matrix.trace_smul, smul_eq_mul,
      trace_stabilizerProjector_eq_finrank hS, hdim]; norm_num

/-- **E6 (Proposition 5.7, lines 650–651)**: on `s311YYI` (`Fin 3`, `⟨YYI, ZZZ⟩`) and
`J = {0, 1}`, `e = X⊗Z ≠ Z⊗X = e'` satisfy `e e' ⊗_J I = YYI ∈ s311YYI`, yet
`A^{(J)}(e, e') = 0` while `B^{(J)}(e, e') ≠ 0`, refuting both parts of Proposition 5.7. -/
theorem not_prop57_offdiag_iff_prod_mem :
    let J : Finset (Fin 3) := {0, 1}
    let e : J → Fin 2 × Fin 2 := fun s ↦ if s.1 = 0 then (1, 0) else (0, 1)
    let e' : J → Fin 2 × Fin 2 := fun s ↦ if s.1 = 0 then (0, 1) else (1, 0)
    e ≠ e' ∧
      isSignedPauliMem s311YYI
        (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).1 +
          finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0)
        (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).2 +
          finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) ∧
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J
        (stabilizerProjFin2 s311YYI) (stabilizerProjFin2 s311YYI) e e' = 0 ∧
      tensorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J
        (stabilizerProjFin2 s311YYI) (stabilizerProjFin2 s311YYI) e e' ≠ 0 := by
  intro J e e'
  have hS := s311YYI_hyps.1
  have hcomm := comm_of_sympRepr s311YYIGens_repr (by decide)
  have hli := li_of_sympRepr s311YYIGens_repr (by decide)
  have hmem : isSignedPauliMem s311YYI
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).1 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0)
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).2 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) := by
    rw [s311YYI_eq_closure, isSignedPauliMem_closure_iff hcomm s311YYIGens_sq hli]
    simp_rw [s311YYIGens_repr]
    refine ⟨![1, 0], Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)⟩ <;> fin_cases s <;> decide
  have h0J : (0 : Fin 3) ∈ J := by simp [J]
  have h1J : (1 : Fin 3) ∈ J := by simp [J]
  have h2J : (2 : Fin 3) ∉ J := by simp [J]
  refine ⟨fun h ↦ (by decide : ((1, 0) : Fin 2 × Fin 2) ≠ (0, 1)) (congrArg (· ⟨0, h0J⟩) h),
    hmem, ?_, ?_⟩
  · by_contra hne
    obtain ⟨f, hf1, _⟩ := (tensorEnumA_stabilizerProjFin2_ne_zero_iff hS J e e').mp hne
    rw [s311YYI_eq_closure, isSignedPauliMem_closure_iff hcomm s311YYIGens_sq hli] at hf1
    simp_rw [s311YYIGens_repr] at hf1; obtain ⟨c, hc⟩ := hf1
    have h0 := congrFun (congrArg Prod.fst hc) 0; have h1 := congrFun (congrArg Prod.fst hc) 1
    simp only [pauliIdxEquiv_apply, legsInsert_of_mem h0J, legsInsert_of_mem h1J, s311YYISymp,
      Fin.isValue, e, finTwoEquivZModTwo_apply] at h0 h1
    have h0' : c 0 = 1 := by simpa using h0
    have h1' : c 0 = 0 := by simpa using h1
    rw [h0'] at h1'; exact (by decide : (1 : ZMod 2) ≠ 0) h1'
  · rw [tensorEnumB_stabilizerProjFin2_ne_zero_iff hS J e e']
    refine ⟨⟨fun _ ↦ (1, 0), ?_, ?_⟩, hmem⟩ <;>
    · rw [s311YYI_eq_closure, normalizerSympMem_closure_iff hcomm s311YYIGens_sq]; intro i
      simp only [s311YYIGens_repr, pauliIdxEquiv_apply, symplecticPairing_def, dotProduct,
        Fin.sum_univ_three, legsInsert_of_mem h0J, legsInsert_of_mem h1J, legsInsert_of_notMem h2J]
      fin_cases i <;> (norm_num [s311YYISymp, e, e', finTwoEquivZModTwo_apply]; decide)

/-- **E7 (Proposition 5.8, lines 660–661)**: on `sCNOT211` and `cnotUnitary`, the unscaled Choi
outer product `|T_C⟩⟨T_C|` fails both `A(C) = 4^k A^{(L)}(I, I)` (`16 ≠ 4`) and
`B(C) = 2^k ∑_P A^{(L)}(P, P)` (`8 ≠ 2`). -/
theorem not_prop58_ketBra_scaling :
    let L : Finset (Fin 2 ⊕ Unit) := Finset.univ.image Sum.inr
    let M := (ketBra (choiEncodingState cnotUnitary)).submatrix
      (sitePiEquiv (Fin 2 ⊕ Unit)) (sitePiEquiv (Fin 2 ⊕ Unit))
    (4 : ℂ) ^ 1 • tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) L M M
        (fun _ ↦ ((0 : Fin 2), (0 : Fin 2))) (fun _ ↦ ((0 : Fin 2), (0 : Fin 2))) ≠
      scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) ∧
    (2 : ℂ) ^ 1 • ∑ P : L → Fin 2 × Fin 2,
        tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) L M M P P ≠
      scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 sCNOT211) (stabilizerProjFin2 sCNOT211) := by
  intro L M
  rcases cnot211_hyps with ⟨hS, hk, _, hiso, hXm, hZm, hXh, hZh, hXc, hZc, hXZ, hcode, hX, hZ⟩
  let eSite := optionEquivSumUnit (Fin 2)
  let M_opt := (ketBra (choiEncodingStateOption cnotUnitary)).submatrix
    (sitePiEquiv (Option (Fin 2))) (sitePiEquiv (Option (Fin 2)))
  let fSite : (Option (Fin 2) → Fin 2) ≃ (Fin 2 ⊕ Unit → Fin 2) :=
    ⟨(· ∘ eSite.symm), (· ∘ eSite), fun x ↦ funext fun o ↦ congrArg x (eSite.symm_apply_apply o),
     fun y ↦ funext fun s ↦ congrArg y (eSite.apply_symm_apply s)⟩
  have hM : M_opt = M.submatrix fSite fSite := by
    ext y x
    simp [M_opt, M, Matrix.submatrix_apply, ketBra_apply, choiEncodingStateOption_def, fSite, eSite]
  have hmulti (v : Fin 2 ⊕ Unit → Fin 2 × Fin 2) :
      (multiOp qubitPauliMat v).submatrix fSite fSite = multiOp qubitPauliMat (v ∘ eSite) := by
    ext y x; simp only [Matrix.submatrix_apply, multiOp_apply, fSite, Equiv.coe_fn_mk,
      Function.comp_apply]; exact (Fintype.prod_equiv eSite _ _ fun o ↦ by simp).symm
  let eOff : {o : Option (Fin 2) // o ≠ none} ≃ {s : Fin 2 ⊕ Unit // s ∉ L} :=
    ⟨fun ⟨o, ho⟩ ↦ ⟨eSite o, match o, ho with | some _, _ => by simp [L, eSite]⟩,
     fun ⟨s, hs⟩ ↦ ⟨eSite.symm s, match s, hs with
       | .inl _, _ => by simp [eSite] | .inr (), hs => absurd (by simp [L] : Sum.inr () ∈ L) hs⟩,
     fun o ↦ Subtype.ext (eSite.symm_apply_apply o.1),
     fun s ↦ Subtype.ext (eSite.apply_symm_apply s.1)⟩
  let eFun : ({o : Option (Fin 2) // o ≠ none} → Fin 2 × Fin 2) ≃
      ({s : Fin 2 ⊕ Unit // s ∉ L} → Fin 2 × Fin 2) :=
    ⟨(· ∘ eOff.symm), (· ∘ eOff), fun g ↦ funext fun o ↦ congrArg g (eOff.symm_apply_apply o),
     fun g ↦ funext fun s ↦ congrArg g (eOff.apply_symm_apply s)⟩
  have hbridge (p : Fin 2 × Fin 2) :
      tensorEnumA qubitPauliMat zero2 L M M (fun _ ↦ p) (fun _ ↦ p) =
        vectorEnumA qubitPauliMat zero2 none M_opt M_opt p p := by
    rw [tensorEnumA_apply, vectorEnumA_apply]
    refine (Fintype.sum_equiv eFun _ _ fun g ↦ ?_).symm
    have hleg : legsInsert L (fun _ ↦ p) (g ∘ eOff.symm) ∘ eSite = legInsert none p g := by
      funext o; cases o with
      | none => rw [Function.comp_apply, legsInsert_of_mem (by simp [L, eSite]), legInsert_self]
      | some i =>
        rw [Function.comp_apply, legsInsert_of_notMem (by simp [L, eSite]),
          legInsert_of_ne (Option.some_ne_none i)]
        exact congrArg g (Subtype.ext (eSite.symm_apply_apply (some i)))
    have htr1 : ((multiOp qubitPauliMat (legInsert none p g))ᴴ * M_opt).trace =
        ((multiOp qubitPauliMat (legsInsert L (fun _ ↦ p) (g ∘ eOff.symm)))ᴴ * M).trace := by
      rw [← hleg, ← hmulti, hM, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        trace_submatrix_equiv fSite]
    have htr2 : (multiOp qubitPauliMat (legInsert none p g) * M_opt).trace =
        (multiOp qubitPauliMat (legsInsert L (fun _ ↦ p) (g ∘ eOff.symm)) * M).trace := by
      rw [← hleg, ← hmulti, hM, Matrix.submatrix_mul_equiv, trace_submatrix_equiv fSite]
    dsimp only [eFun, Equiv.coe_fn_mk]; rw [htr1, htr2, opWeight_comp_equiv zero2 eOff.symm g]
  constructor <;> intro heq
  · rw [hbridge (0, 0), vectorEnumA_ketBra_encodingStabilizer_zero_zero hS hk hXm hZm hXh hZh
      hXc hZc hXZ hiso hcode hX hZ] at heq
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff 0) heq
    simp only [pow_one, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_scalarEnumA] at hc
    rw [cnot211_weightA 0, show sympSpanCount sCNOTSymp 0 = 1 by decide] at hc; norm_num at hc
  · let eL : (L → Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2) :=
      ⟨fun P ↦ P ⟨Sum.inr (), by simp [L]⟩, fun p _ ↦ p,
       fun P ↦ funext fun ⟨s, hs⟩ ↦ by obtain ⟨⟨⟩, _, rfl⟩ := Finset.mem_image.mp hs; rfl,
       fun _ ↦ rfl⟩
    have hsumL : (∑ P : L → Fin 2 × Fin 2, tensorEnumA qubitPauliMat zero2 L M M P P) =
        ∑ p : Fin 2 × Fin 2, vectorEnumA qubitPauliMat zero2 none M_opt M_opt p p := by
      refine Fintype.sum_equiv eL _ _ fun P ↦ ?_
      have hP : P = fun _ ↦ P ⟨Sum.inr (), by simp [L]⟩ := (eL.symm_apply_apply P).symm
      conv_lhs => rw [hP]
      exact hbridge _
    rw [hsumL, sum_vectorEnumA_ketBra_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ
      hiso hcode hX hZ] at heq
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff 0) heq
    simp only [pow_one, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_scalarEnumB] at hc
    rw [cnot211_weightB 0, show sympSpanCount lCNOTSymp 0 = 1 by decide] at hc; norm_num at hc

/-- **E8 (Example 7.1, lines 1007–1008)**: refutes the unnormalized 8-term expression for
`𝐀^{(3,4)}_{[[4,1,2]]}` on `stabilizer412Y` (at `(I⊗I, I⊗I)` constant coefficient `4 ≠ 1`). -/
theorem not_tensorEnumA_stabilizer412Y_unscaled :
    tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J23
        (stabilizerProjFin2 stabilizer412Y) (stabilizerProjFin2 stabilizer412Y) ≠
      Matrix.single (legPair23 (0, 0) (0, 0)) (legPair23 (0, 0) (0, 0)) 1 +
      Matrix.single (legPair23 (0, 0) (1, 0)) (legPair23 (0, 0) (1, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (1, 0) (0, 0)) (legPair23 (1, 0) (0, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (1, 0) (1, 0)) (legPair23 (1, 0) (1, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (0, 1) (0, 1)) (legPair23 (0, 1) (0, 1)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (0, 1) (1, 1)) (legPair23 (0, 1) (1, 1)) Polynomial.X +
      Matrix.single (legPair23 (1, 1) (0, 1)) (legPair23 (1, 1) (0, 1)) Polynomial.X +
      Matrix.single (legPair23 (1, 1) (1, 1)) (legPair23 (1, 1) (1, 1)) (Polynomial.X ^ 2) := by
  intro heq
  have hdiag := congrArg ((4 : ℂ) • ·) tensorEnumA_stabilizer412Y_diag
  rw [smul_smul, show (4 : ℂ) * (4 : ℂ)⁻¹ = 1 by norm_num, one_smul, heq] at hdiag
  have hlp (p q : Fin 2 × Fin 2) :
      legPair23 p q = legPair23 (0, 0) (0, 0) ↔ p = (0, 0) ∧ q = (0, 0) :=
    ⟨fun h ↦ ⟨by rw [← legPair23_two p q, h, legPair23_two],
      by rw [← legPair23_three p q, h, legPair23_three]⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  have heval := congrArg (fun M : Matrix (J23 → Fin 2 × Fin 2) _ (Polynomial ℂ) ↦
    (M (legPair23 (0, 0) (0, 0)) (legPair23 (0, 0) (0, 0))).coeff 0) hdiag
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, hlp, and_self,
    ↓reduceIte] at heval; norm_num at heval

end Papers.arxiv_2211_02756
