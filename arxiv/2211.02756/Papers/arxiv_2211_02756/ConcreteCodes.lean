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

public import Papers.arxiv_2211_02756.StabilizerEncoding
public import Papers.arxiv_2211_02756.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Stabilizer Codes, Encoding Tensors, and Tensor Network Examples

Formalizes Section 3 (`\label{section:scalar}`, lines 286–298, 314–318) and Section 7
(`\label{section:networks}`, Examples 7.1–7.2, lines 1004–1022, Figures 1–2) of Cao and Lackey,
*Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`), under standard Lean axioms,
including `card_four_leg_pauli_terms` for the four-leg diagonal Pauli cut count (`4^4 = 256`).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### 1. Pure-state distance and `[[n, 0]]` distance collapse -/

/-- Pure-state stabilizer distance: minimum Pauli weight of a non-identity element of `S`. -/
def pureStabilizerDist {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : ℕ :=
  sInf {d : ℕ | ∃ U : Matrix.pauliGroup σ, U.1 ∈ S ∧ U.1 ≠ 1 ∧ pauliWeight U = d}

/-- Definitional expansion of `pureStabilizerDist`. -/
theorem pureStabilizerDist_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : pureStabilizerDist S =
      sInf {d : ℕ | ∃ U : Matrix.pauliGroup σ, U.1 ∈ S ∧ U.1 ≠ 1 ∧ pauliWeight U = d} := by rfl

/-- Characterization of `pureStabilizerDist` via nonzero weights in `signedPauliFinset S`. -/
theorem pureStabilizerDist_eq_sInf_signedPauliFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    pureStabilizerDist S = sInf {d : ℕ | d ≠ 0 ∧
      ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).Nonempty} := by
  rw [pureStabilizerDist_def]; congr 1; ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨U, hU, hne, rfl⟩
    exact ⟨mt (pauliWeight_eq_zero_iff U).mp fun hc ↦ hne (hS.eq_one_of_mem_center hU hc), _,
      Finset.mem_filter.mpr ⟨mem_signedPauliFinset.mpr ((isSignedPauliMem_iff_hasSympReprIn hS _
        _).mpr ((hasSympReprIn_def S hS _ _).mpr ⟨U.1, hU, rfl⟩)), rfl⟩⟩
  · rintro ⟨hd0, ⟨a, b⟩, hab⟩
    simp only [Finset.mem_filter, mem_signedPauliFinset,
      isSignedPauliMem_iff_hasSympReprIn hS, hasSympReprIn_def] at hab
    obtain ⟨⟨U, hU, hr⟩, hw⟩ := hab
    refine ⟨⟨U, hS.1 hU⟩, hU, fun h1 ↦ hd0 ?_, by simp only [pauliWeight_def, hr, hw]⟩
    have h0 : a = 0 ∧ b = 0 := Prod.ext_iff.mp (hr.symm.trans ((Subtype.ext h1 :
      (⟨U, hS.1 hU⟩ : Matrix.pauliGroup σ) = 1) ▸ Matrix.pauliSymplecticRepr_one))
    rw [← hw, h0.1, h0.2]; simp

/-- For a `[[n, 0]]` stabilizer state (`dim C(S) = 1`), `stabilizerMinDist S = 0`. -/
theorem stabilizerMinDist_eq_zero_of_finrank_eq_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 1) : stabilizerMinDist S = 0 := by
  rw [stabilizerMinDist_eq_sInf_weight_ne hS, ← Nat.sInf_empty]; congr 1; ext d
  simp [scalarWeightB_stabilizerProjFin2 hS d, scalarWeightA_stabilizerProjFin2 hS d, hk,
    signedPauliFinset_eq_normalizerSympFinset_of_finrank_eq_one hS hk]

/-! ### 2. Private symplectic generator-basis, encoding, and tensor helpers -/

private abbrev Symp (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)
private abbrev StabGrp (n : ℕ) := Subgroup (Matrix.unitaryGroup (Fin n → ZMod 2) ℂ)
private abbrev zero2 : Fin 2 × Fin 2 := ((0 : Fin 2), (0 : Fin 2))
private abbrev x5 : Fin 5 → ZMod 2 := ![1, 1, 1, 1, 1]
private abbrev SOrtho {n r : ℕ} (s : Fin r → Symp n) : Prop :=
  ∀ i j, symplecticPairing (s i).1 (s i).2 (s j).1 (s j).2 = 0
private abbrev SLIndep {n r : ℕ} (s : Fin r → Symp n) : Prop :=
  ∀ c : Fin r → ZMod 2, (∑ i, c i • s i) = 0 → c = 0
private abbrev SNormO {n r m : ℕ} (s : Fin r → Symp n) (L : Fin m → Symp n) : Prop :=
  ∀ (j : Fin m) (i : Fin r), symplecticPairing (L j).1 (L j).2 (s i).1 (s i).2 = 0
private abbrev SZeroOn {n r : ℕ} (s : Fin r → Symp n) (P : Fin n → Prop) : Prop :=
  ∀ c : Fin r → ZMod 2, (∀ x, P x → (∑ i, c i • s i).1 x = 0 ∧ (∑ i, c i • s i).2 x = 0) → c = 0
private abbrev CodeProps {n : ℕ} (S : StabGrp n) (c d : ℕ) : Prop :=
  IsStabilizerSubgroup S ∧ Nat.card S = c ∧ Module.finrank ℂ (stabilizerCodespace S) = d
private def pauliGens {n r : ℕ} (s : Fin r → Symp n) : Fin r → Matrix.pauliGroup (Fin n) :=
  fun i ↦ pauliHermOpPauli (s i).1 (s i).2
private abbrev SClosure {n r : ℕ} (s : Fin r → Symp n) : StabGrp n :=
  Subgroup.closure (Set.range fun i ↦ (pauliGens s i).1)
private lemma pauliGens_comm {n r : ℕ} {s : Fin r → Symp n} (h : SOrtho s) (i j : Fin r) :
    Commute (pauliGens s i) (pauliGens s j) := (commute_pauliHermOpPauli_iff _ _ _ _).mpr (h i j)
private lemma pauliGens_sq {n r : ℕ} (s : Fin r → Symp n) (i : Fin r) :
    (pauliGens s i).1.1 ^ 2 = 1 := pauliHermOpPauli_sq (s i).1 (s i).2
private lemma pauliGens_li {n r : ℕ} {s : Fin r → Symp n} (h : SLIndep s) (c : Fin r → ZMod 2)
    (hc : (∑ i, c i • Matrix.pauliSymplecticRepr (pauliGens s i)) = 0) : c = 0 :=
  h c (by simpa [pauliGens] using hc)
private lemma isStab_closure {n r : ℕ} {s : Fin r → Symp n} (ho : SOrtho s) (hl : SLIndep s) :
    IsStabilizerSubgroup (SClosure s) :=
  isStabilizerSubgroup_closure_of_linIndep (pauliGens_comm ho) (pauliGens_sq s) (pauliGens_li hl)
private lemma codeProps {n r : ℕ} (s : Fin r → Symp n) {cardS dimC : ℕ}
    (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hc : 2 ^ r = cardS := by norm_num) (hd : 2 ^ (n - r) = dimC := by norm_num) :
    CodeProps (SClosure s) cardS dimC := by
  refine ⟨isStab_closure ho hl, (natCard_closure_of_linIndep (pauliGens_comm ho)
    (pauliGens_sq s) (pauliGens_li hl)).trans hc, ?_⟩
  simpa [Fintype.card_fin, hd] using finrank_stabilizerCodespace_closure_of_linIndep
    (pauliGens_comm ho) (pauliGens_sq s) (pauliGens_li hl)
private def sympSpanCount {n r : ℕ} (s : Fin r → Symp n) (d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin r → ZMod 2)).filter fun c ↦
    let ab := ∑ i, c i • s i; pauliSymplecticWeight ab.1 ab.2 = d).card
private lemma card_filter_signed_pauliGens {n r : ℕ} {s : Fin r → Symp n}
    (ho : SOrtho s) (hl : SLIndep s) (d : ℕ) :
    ((signedPauliFinset (SClosure s)).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card =
      sympSpanCount s d := by
  rw [card_filter_signedPauliFinset_closure (pauliGens_comm ho) (pauliGens_sq s)
    (pauliGens_li hl) d]; simp [sympSpanCount, pauliGens]
private lemma card_filter_normalizer_pauliGens {n r m : ℕ} {s : Fin r → Symp n} {L : Fin m → Symp n}
    (ho : SOrtho s) (hl : SLIndep s) (hLo : SNormO s L) (hLl : SLIndep L) (hm : m + r = 2 * n)
    (d : ℕ) :
    ((normalizerSympFinset (SClosure s)).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card =
      sympSpanCount L d := by
  rw [card_filter_normalizerSympFinset_closure (pauliGens_comm ho) (pauliGens_sq s)
    (pauliGens_li hl) (L := pauliGens L) (fun j i ↦ by simpa [pauliGens] using hLo j i)
    (pauliGens_li hLl) (by simpa [Fintype.card_fin] using hm) d]; simp [sympSpanCount, pauliGens]
private lemma sum_Icc_zero_eq_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ d ∈ Finset.Icc 0 n, f d = ∑ d : Fin (n + 1), f d.1 := by
  rw [show Finset.Icc 0 n = Finset.range (n + 1) from by ext k; simp, ← Fin.sum_univ_eq_sum_range]
private lemma priv_scalarEnumA_eq {n r dimC : ℕ} (S : StabGrp n) {s : Fin r → Symp n}
    (hS_eq : S = SClosure s) (hk : Module.finrank ℂ (stabilizerCodespace S) = dimC) (c : ℂ)
    (f : Fin (n + 1) → ℕ) (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hc : ((dimC : ℂ) ^ 2)⁻¹ = c := by norm_num)
    (hf : ∀ d : Fin (n + 1), sympSpanCount s d.1 = f d := by decide) :
    c • scalarEnumA qubitPauliMat zero2 (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      ∑ d : Fin (n + 1), Polynomial.C (f d : ℂ) * Polynomial.X ^ d.1 := by
  subst hS_eq; rw [← hc, ← hk, scalarEnumA_stabilizerProjFin2 (isStab_closure ho hl),
    Fintype.card_fin, sum_Icc_zero_eq_fin]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [card_filter_signed_pauliGens ho hl d.1, hf d]
private lemma priv_scalarEnumB_eq {n r m dimC : ℕ} (S : StabGrp n) {s : Fin r → Symp n}
    (L : Fin m → Symp n) (hS_eq : S = SClosure s)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = dimC) (c : ℂ) (f : Fin (n + 1) → ℕ)
    (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hLo : SNormO s L := by decide) (hLl : SLIndep L := by decide)
    (hm : m + r = 2 * n := by rfl) (hc : (dimC : ℂ)⁻¹ = c := by norm_num)
    (hf : ∀ d : Fin (n + 1), sympSpanCount L d.1 = f d := by decide) :
    c • scalarEnumB qubitPauliMat zero2 (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      ∑ d : Fin (n + 1), Polynomial.C (f d : ℂ) * Polynomial.X ^ d.1 := by
  subst hS_eq; rw [← hc, ← hk, scalarEnumB_stabilizerProjFin2 (isStab_closure ho hl),
    Fintype.card_fin, sum_Icc_zero_eq_fin]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [card_filter_normalizer_pauliGens ho hl hLo hLl hm d.1, hf d]
private lemma priv_stabilizerMinDist_eq {n r m : ℕ} (s : Fin r → Symp n) (L : Fin m → Symp n)
    (d₀ : ℕ) (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hLo : SNormO s L := by decide) (hLl : SLIndep L := by decide) (hm : m + r = 2 * n := by rfl)
    (hlt : ∀ d : Fin d₀, sympSpanCount s d.1 = sympSpanCount L d.1 := by decide)
    (hne : sympSpanCount s d₀ ≠ sympSpanCount L d₀ := by decide) :
    stabilizerMinDist (SClosure s) = d₀ := by
  have hS := isStab_closure ho hl
  have hk : (Module.finrank ℂ (stabilizerCodespace (SClosure s)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'
  let P := stabilizerProjFin2 (SClosure s)
  have hmem d : (Module.finrank ℂ (stabilizerCodespace (SClosure s)) : ℂ)⁻¹ *
      scalarWeightB qubitPauliMat zero2 d P P ≠
      ((Module.finrank ℂ (stabilizerCodespace (SClosure s)) : ℂ) ^ 2)⁻¹ *
        scalarWeightA qubitPauliMat zero2 d P P ↔ sympSpanCount s d ≠ sympSpanCount L d := by
    rw [scalarWeightB_stabilizerProjFin2 hS d, scalarWeightA_stabilizerProjFin2 hS d,
      inv_mul_cancel_left₀ hk, inv_mul_cancel_left₀ (pow_ne_zero 2 hk),
      card_filter_signed_pauliGens ho hl d, card_filter_normalizer_pauliGens ho hl hLo hLl hm d,
      ne_eq, ne_eq, Nat.cast_inj, eq_comm]
  rw [stabilizerMinDist_eq_sInf_weight_ne hS]
  exact le_antisymm (Nat.sInf_le ((hmem d₀).mpr hne)) (le_csInf ⟨d₀, (hmem d₀).mpr hne⟩ fun d hd ↦
    by by_contra! hlt_d; exact ((hmem d).mp hd) (hlt ⟨d, hlt_d⟩))
private lemma priv_pureStabilizerDist_eq {n r : ℕ} (s : Fin r → Symp n) (d₀ : ℕ)
    (ho : SOrtho s := by decide) (hl : SLIndep s := by decide) (hd₀ : d₀ ≠ 0 := by decide)
    (hlt : ∀ d : Fin d₀, d.1 ≠ 0 → sympSpanCount s d.1 = 0 := by decide)
    (hne : sympSpanCount s d₀ ≠ 0 := by decide) : pureStabilizerDist (SClosure s) = d₀ := by
  have hS := isStab_closure ho hl; rw [pureStabilizerDist_eq_sInf_signedPauliFinset hS]
  simp_rw [← Finset.card_pos, card_filter_signed_pauliGens ho hl, Nat.pos_iff_ne_zero]
  exact le_antisymm (Nat.sInf_le ⟨hd₀, hne⟩) (le_csInf ⟨d₀, hd₀, hne⟩ fun d ⟨hd1, hd2⟩ ↦ by
    by_contra! hlt_d; exact hd2 (hlt ⟨d, hlt_d⟩ hd1))
private structure EncHyps (S : StabGrp 5) (X Z : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) : Prop
    where
  (hx : X ∈ Matrix.pauliGroup (Fin 5)) (hz : Z ∈ Matrix.pauliGroup (Fin 5))
  (hxH : X.1.IsHermitian) (hzH : Z.1.IsHermitian)
  (hcX : ∀ U ∈ S, X * U = U * X) (hcZ : ∀ U ∈ S, Z * U = U * Z) (hac : X.1 * Z.1 = -(Z.1 * X.1))
private lemma enc5_hyps (S : StabGrp 5) {s : Fin 4 → Symp 5} (hS_eq : S = SClosure s)
    {X Z : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ} (hx_eq : X = pauliHermOpUnitary x5 0)
    (hz_eq : Z = pauliHermOpUnitary 0 x5) (ho : SOrtho s := by decide)
    (hx : ∀ i, symplecticPairing x5 0 (s i).1 (s i).2 = 0 := by decide)
    (hz : ∀ i, symplecticPairing 0 x5 (s i).1 (s i).2 = 0 := by decide) : EncHyps S X Z := by
  subst hS_eq hx_eq hz_eq
  have comm a b (hp : ∀ i, symplecticPairing a b (s i).1 (s i).2 = 0) U (hU : U ∈ SClosure s) :
      pauliHermOpUnitary a b * U = U * pauliHermOpUnitary a b := Subtype.ext <| by
    simpa [coe_pauliHermOpUnitary] using (normalizerSympMem_def (SClosure s) a b).mp
      ((normalizerSympMem_closure_iff (pauliGens_comm ho) (pauliGens_sq s) a b).mpr fun i ↦
        by simpa [pauliGens] using hp i) U hU
  refine ⟨pauliHermOpUnitary_mem_pauliGroup _ _, pauliHermOpUnitary_mem_pauliGroup _ _,
    by simpa using isHermitian_pauliHermOp x5 0, by simpa using isHermitian_pauliHermOp 0 x5,
    comm _ _ hx, comm _ _ hz, ?_⟩
  have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli x5 0) (pauliHermOpPauli 0 x5)
  rw [pauliSymplecticRepr_pauliHermOpPauli, pauliSymplecticRepr_pauliHermOpPauli,
    show symplecticPairing x5 0 0 x5 = 1 by decide, show (1 : ZMod 2).val = 1 from rfl] at hc
  simpa [pauliHermOpPauli_def] using hc
private lemma enc5_weight (S : StabGrp 5) {s : Fin 4 → Symp 5} (l : Fin 6 → Symp 5)
    (hS_eq : S = SClosure s) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {X Z : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ} (hE : EncHyps S X Z) (w : Fin 7 → ℕ)
    (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hLo : SNormO s l := by decide) (hLl : SLIndep l := by decide)
    (hw : ∀ d : Fin 7, sympSpanCount s d.1 +
      (if d.1 = 0 then 0 else sympSpanCount l (d.1 - 1)) =
      w d + (if d.1 = 0 then 0 else sympSpanCount s (d.1 - 1)) := by decide) (d : Fin 7) :
    scalarWeightA qubitPauliMat zero2 d.1 (stabilizerProjFin2 (encodingStabilizer S X Z))
      (stabilizerProjFin2 (encodingStabilizer S X Z)) = (w d : ℂ) := by
  subst hS_eq; have hS := isStab_closure ho hl
  have hwd := congrArg (Nat.cast (R := ℂ)) (hw d); push_cast at hwd
  rcases d with ⟨_ | k, _⟩
  · simp only [↓reduceIte, add_zero] at hwd
    rw [scalarWeightA_encodingStabilizer_zero hS hk hE.hx hE.hz hE.hxH hE.hzH hE.hcX hE.hcZ
      hE.hac, scalarWeightA_stabilizerProjFin2 hS 0, hk, card_filter_signed_pauliGens ho hl,
      ← hwd]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hwd
    rw [scalarWeightA_encodingStabilizer_succ hS hk hE.hx hE.hz hE.hxH hE.hzH hE.hcX hE.hcZ
      hE.hac, scalarWeightA_stabilizerProjFin2 hS (k + 1), scalarWeightB_stabilizerProjFin2 hS k,
      scalarWeightA_stabilizerProjFin2 hS k, hk, card_filter_signed_pauliGens ho hl,
      card_filter_signed_pauliGens ho hl, card_filter_normalizer_pauliGens ho hl hLo hLl rfl,
      eq_sub_of_add_eq hwd.symm]; ring
private def sympSiteRepr {n r : ℕ} (s : Fin r → Symp n) (c : Fin r → ZMod 2) :
    Fin n → Fin 2 × Fin 2 := (pauliIdxEquiv (Fin n)).symm (∑ i, c i • s i)
private def sympLegE {n r : ℕ} (s : Fin r → Symp n) (J : Finset (Fin n)) (c : Fin r → ZMod 2) :
    J → Fin 2 × Fin 2 := fun x ↦ sympSiteRepr s c x.1
private def sympLegF {n r : ℕ} (s : Fin r → Symp n) (J : Finset (Fin n)) (c : Fin r → ZMod 2) :
    {x : Fin n // x ∉ J} → Fin 2 × Fin 2 := fun x ↦ sympSiteRepr s c x.1
private lemma sympLeg_inj {n r : ℕ} {s : Fin r → Symp n} {P : Fin n → Prop} (hP : SZeroOn s P) :
    Function.Injective (fun c (x : {x : Fin n // P x}) ↦ sympSiteRepr s c x.1) := fun c₁ c₂ h ↦
  funext fun i ↦ (add_eq_zero_iff_eq_neg.mp (congrFun (hP (c₁ + c₂) fun x hx ↦ by
    rw [show ∑ i, (c₁ + c₂) i • s i = pauliIdxEquiv (Fin n) (sympSiteRepr s c₁) +
      pauliIdxEquiv (Fin n) (sympSiteRepr s c₂) by simp [add_smul, Finset.sum_add_distrib,
      sympSiteRepr]]; simp [congrFun h ⟨x, hx⟩, CharTwo.add_self_eq_zero]) i)).trans
    (ZMod.neg_eq_self_mod_two _)
private lemma mem_signedPauliFinset_legsInsert_iff {n r : ℕ} {s : Fin r → Symp n}
    (ho : SOrtho s) (hl : SLIndep s) (J : Finset (Fin n)) (e : J → Fin 2 × Fin 2)
    (f : {x : Fin n // x ∉ J} → Fin 2 × Fin 2) :
    pauliIdxEquiv (Fin n) (legsInsert J e f) ∈ signedPauliFinset (SClosure s) ↔
      ∃ c : Fin r → ZMod 2, e = sympLegE s J c ∧ f = sympLegF s J c := by
  rw [mem_signedPauliFinset, isSignedPauliMem_closure_iff (pauliGens_comm ho)
    (pauliGens_sq s) (pauliGens_li hl)]
  simp only [pauliGens, pauliSymplecticRepr_pauliHermOpPauli]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hv := (pauliIdxEquiv (Fin n)).symm_apply_eq.mpr hc
    exact ⟨c, funext fun x ↦ by simpa [sympLegE, sympSiteRepr, x.2] using (congrFun hv x.1).symm,
      funext fun x ↦ by simpa [sympLegF, sympSiteRepr, x.2] using (congrFun hv x.1).symm⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨c, by simp [show legsInsert J (sympLegE s J c) (sympLegF s J c) = sympSiteRepr s c from
      funext fun x ↦ by by_cases hx : x ∈ J <;> simp [hx, sympLegE, sympLegF], sympSiteRepr]⟩
private lemma tensorEnumA_pauliGens_eq_sum_single {n r dimC : ℕ} (S : StabGrp n)
    {s : Fin r → Symp n} (hS_eq : S = SClosure s) (J : Finset (Fin n))
    (hk_eq : Module.finrank ℂ (stabilizerCodespace S) = dimC) (c : ℂ) (hinj : SZeroOn s (· ∈ J))
    (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hsupp : SZeroOn s (· ∉ J) := by decide) (hc : ((dimC : ℂ) ^ 2)⁻¹ = c := by norm_num) :
    c • tensorEnumA qubitPauliMat zero2 J (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      ∑ c' : Fin r → ZMod 2, Matrix.single (sympLegE s J c') (sympLegE s J c')
        (Polynomial.X ^ opWeight zero2 (sympLegF s J c')) := by
  subst hS_eq; subst hc; subst hk_eq; have hS := isStab_closure ho hl
  have hk : ((Module.finrank ℂ (stabilizerCodespace (SClosure s)) : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne')
  have htr (A : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) :
      (A.submatrix (sitePiEquiv (Fin n)) (sitePiEquiv (Fin n))).trace = A.trace :=
    (sitePiEquiv (Fin n)).sum_comp fun x ↦ A x x
  have hEi : Function.Injective (sympLegE s J) := sympLeg_inj hinj
  have hFi : Function.Injective (sympLegF s J) := sympLeg_inj hsupp
  funext e e'; rw [Matrix.smul_apply, tensorEnumA_apply, Matrix.sum_apply]
  simp only [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, htr, Matrix.single_apply]
  by_cases hee' : e = e'
  · subst hee'; simp_rw [trace_pauliHermOp_mul_stabilizerProjector_mul_self hS,
      mem_signedPauliFinset_legsInsert_iff ho hl J, apply_ite Polynomial.C, map_zero, ite_mul,
      zero_mul]
    rcases em (∃ c : Fin r → ZMod 2, e = sympLegE s J c) with ⟨c₀, rfl⟩ | he
    · simp only [hEi.eq_iff, exists_eq_left', and_self, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk,
        map_one, one_mul]
    · simp [show ∀ c, e ≠ sympLegE s J c from fun c h ↦ he ⟨c, h⟩,
        show ∀ c, sympLegE s J c ≠ e from fun c h ↦ he ⟨c, h.symm⟩]
  · rw [Finset.sum_eq_zero fun c _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hee' (h.1.symm.trans h.2))]
    refine smul_eq_zero.mpr (.inr (Finset.sum_eq_zero fun f _ ↦ ?_))
    have hm (g : J → Fin 2 × Fin 2) := mem_signedPauliFinset_legsInsert_iff ho hl J g f
    by_cases h1 : isSignedPauliMem (SClosure s) (pauliIdxEquiv (Fin n) (legsInsert J e f)).1
        (pauliIdxEquiv (Fin n) (legsInsert J e f)).2
    · rw [trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS fun h2 ↦ by
        obtain ⟨c₁, hE₁, hF₁⟩ := (hm e).mp (mem_signedPauliFinset.mpr h1)
        obtain ⟨c₂, hE₂, hF₂⟩ := (hm e').mp (mem_signedPauliFinset.mpr h2)
        exact hee' (hE₁.trans ((congrArg (sympLegE s J) (hFi (hF₁.symm.trans hF₂))).trans
          hE₂.symm)), mul_zero, map_zero, zero_mul]
    · rw [(isHermitian_pauliHermOp _ _).eq,
        trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS h1, zero_mul, map_zero, zero_mul]
private lemma priv_tensorEnumA_offdiag {n r : ℕ} (s : Fin r → Symp n) (J : Finset (Fin n))
    (hinj : SZeroOn s (· ∈ J)) (ho : SOrtho s := by decide) (hl : SLIndep s := by decide)
    (hsupp : SZeroOn s (· ∉ J) := by decide) (e e' : J → Fin 2 × Fin 2) (hne : e ≠ e') :
    tensorEnumA qubitPauliMat zero2 J (stabilizerProjFin2 (SClosure s))
      (stabilizerProjFin2 (SClosure s)) e e' = 0 := by
  rw [← smul_inv_smul₀ (pow_ne_zero 2 ((Nat.cast_ne_zero (R := ℂ)).mpr
    (finrank_stabilizerCodespace_pos (isStab_closure ho hl)).ne')) (tensorEnumA _ _ _ _ _ e e'),
    ← Matrix.smul_apply, tensorEnumA_pauliGens_eq_sum_single (SClosure s) rfl J rfl _ hinj ho hl
    hsupp rfl, Matrix.sum_apply, Finset.sum_eq_zero (fun c _ ↦ by
      simp only [Matrix.single_apply, ite_eq_right_iff]
      exact fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hne), smul_zero]
private lemma finTwoEquivZModTwo_symm_eq (z : ZMod 2) :
    finTwoEquivZModTwo.symm z = if z = 0 then 0 else 1 := by
  match z with
  | ⟨0, _⟩ => exact finTwoEquivZModTwo_symm_zero | ⟨1, _⟩ => exact finTwoEquivZModTwo_symm_one
private lemma opWeight_sympLegF {n r : ℕ} (s : Fin r → Symp n) (J : Finset (Fin n))
    (c : Fin r → ZMod 2) : opWeight zero2 (sympLegF s J c) =
    ((Finset.univ : Finset (Fin n)).filter fun x ↦
      x ∉ J ∧ ((∑ i, c i • s i).1 x ≠ 0 ∨ (∑ i, c i • s i).2 x ≠ 0)).card := by
  have hm (x : {x : Fin n // x ∉ J}) : x ∈ opSupport zero2 (sympLegF s J c) ↔
      (∑ i, c i • s i).1 x.1 ≠ 0 ∨ (∑ i, c i • s i).2 x.1 ≠ 0 := by
    simp only [opSupport_def, Finset.mem_filter, Finset.mem_univ, true_and, sympLegF,
      sympSiteRepr, pauliIdxEquiv_symm_apply, ne_eq, Prod.ext_iff, not_and_or,
      ← finTwoEquivZModTwo_symm_zero, Equiv.apply_eq_iff_eq]
  rw [opWeight_def]; exact Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, x.2, (hm x).mp hx⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
    ⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (hm _).mpr (Finset.mem_filter.mp hx).2.2, rfl⟩
private lemma sum_fin3_zmod2 {α : Type*} [AddCommMonoid α] (f : (Fin 3 → ZMod 2) → α) :
    ∑ c : Fin 3 → ZMod 2, f c = f ![0, 0, 0] + f ![1, 0, 0] + f ![0, 1, 0] + f ![1, 1, 0] +
      f ![0, 0, 1] + f ![1, 0, 1] + f ![0, 1, 1] + f ![1, 1, 1] := by
  let e : ZMod 2 × ZMod 2 × ZMod 2 ≃ (Fin 3 → ZMod 2) := ⟨fun p ↦ ![p.1, p.2.1, p.2.2],
    fun c ↦ (c 0, c 1, c 2), fun _ ↦ rfl, fun c ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  have he (p : ZMod 2 × ZMod 2 × ZMod 2) : e p = ![p.1, p.2.1, p.2.2] := rfl
  rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type, ← Equiv.sum_comp finTwoEquivZModTwo,
    Fin.sum_univ_two, finTwoEquivZModTwo_zero, finTwoEquivZModTwo_one, he]; abel

/-! ### 3. `[[5,1,3]]` perfect code and `[[6,0,4]]` encoding tensor (lines 286–291) -/

private def s513 : Fin 4 → Symp 5 :=
  ![(![1, 0, 0, 1, 0], ![0, 1, 1, 0, 0]), (![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0]),
    (![1, 0, 1, 0, 0], ![0, 0, 0, 1, 1]), (![0, 1, 0, 1, 0], ![1, 0, 0, 0, 1])]
private def l513 : Fin 6 → Symp 5 :=
  ![(![1, 0, 0, 1, 0], ![0, 1, 1, 0, 0]), (![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0]),
    (![1, 0, 1, 0, 0], ![0, 0, 0, 1, 1]), (![0, 1, 0, 1, 0], ![1, 0, 0, 0, 1]), (x5, 0), (0, x5)]
/-- Four cyclic Pauli generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` of the `[[5,1,3]]` code. -/
def gens513 : Fin 4 → Matrix.pauliGroup (Fin 5) := pauliGens s513
/-- Definitional expansion of `gens513`. -/
theorem gens513_def : gens513 = ![pauliHermOpPauli ![1, 0, 0, 1, 0] ![0, 1, 1, 0, 0],
    pauliHermOpPauli ![0, 1, 0, 0, 1] ![0, 0, 1, 1, 0], pauliHermOpPauli ![1, 0, 1, 0, 0]
    ![0, 0, 0, 1, 1], pauliHermOpPauli ![0, 1, 0, 1, 0] ![1, 0, 0, 0, 1]] := by
  funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the `[[5,1,3]]` five-qubit code. -/
def stabilizer513 : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) := SClosure s513
/-- Definitional expansion of `stabilizer513`. -/
theorem stabilizer513_def :
    stabilizer513 = Subgroup.closure (Set.range fun i ↦ (gens513 i).1) := by rfl
/-- Logical `Xbar = XXXXX` operator for `stabilizer513`. -/
def xbar513 : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ := pauliHermOpUnitary ![1, 1, 1, 1, 1] 0
/-- Definitional expansion of `xbar513`. -/
theorem xbar513_def : xbar513 = pauliHermOpUnitary ![1, 1, 1, 1, 1] 0 := by rfl
/-- Logical `Zbar = ZZZZZ` operator for `stabilizer513`. -/
def zbar513 : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ := pauliHermOpUnitary 0 ![1, 1, 1, 1, 1]
/-- Definitional expansion of `zbar513`. -/
theorem zbar513_def : zbar513 = pauliHermOpUnitary 0 ![1, 1, 1, 1, 1] := by rfl
private lemma s513p : CodeProps stabilizer513 16 2 := codeProps s513
/-- `stabilizer513` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer513 : IsStabilizerSubgroup stabilizer513 := s513p.1
/-- Cardinality of `stabilizer513` is `16`. -/
theorem natCard_stabilizer513 : Nat.card stabilizer513 = 16 := s513p.2.1
/-- Codespace dimension of `stabilizer513` is `2`. -/
theorem finrank_stabilizerCodespace_stabilizer513 :
    Module.finrank ℂ (stabilizerCodespace stabilizer513) = 2 := s513p.2.2
/-- Minimum distance of `stabilizer513` is `3`. -/
theorem stabilizerMinDist_stabilizer513 : stabilizerMinDist stabilizer513 = 3 :=
  priv_stabilizerMinDist_eq s513 l513 3
/-- Normalized scalar `A`-enumerator of `stabilizer513`: `¼ A(z) = 1 + 15 z^4` (line 288). -/
theorem scalarEnumA_stabilizer513 :
    (4 : ℂ)⁻¹ • scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 stabilizer513) (stabilizerProjFin2 stabilizer513) =
      1 + 15 * Polynomial.X ^ 4 := by
  rw [priv_scalarEnumA_eq stabilizer513 rfl s513p.2.2 (4 : ℂ)⁻¹ ![1, 0, 0, 0, 15, 0],
    Fin.sum_univ_six]; norm_num; simp only [map_ofNat]
/-- Normalized `B`-enumerator of `stabilizer513`: `½ B(z) = 1 + 30 z^3 + 15 z^4 + 18 z^5`. -/
theorem scalarEnumB_stabilizer513 :
    (2 : ℂ)⁻¹ • scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 stabilizer513) (stabilizerProjFin2 stabilizer513) =
      1 + 30 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 5 := by
  rw [priv_scalarEnumB_eq stabilizer513 l513 rfl s513p.2.2 (2 : ℂ)⁻¹ ![1, 0, 0, 30, 15, 18],
    Fin.sum_univ_six]; norm_num; simp only [map_ofNat]
/-- Scalar `A`-enumerator of the `[[6,0,4]]` encoding tensor of `[[5,1,3]]` (line 290). -/
theorem scalarEnumA_encodingStabilizer513 :
    scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 (encodingStabilizer stabilizer513 xbar513 zbar513))
        (stabilizerProjFin2 (encodingStabilizer stabilizer513 xbar513 zbar513)) =
      1 + 45 * Polynomial.X ^ 4 + 18 * Polynomial.X ^ 6 := by
  have hw := enc5_weight stabilizer513 l513 rfl s513p.2.2
    (enc5_hyps stabilizer513 rfl xbar513_def zbar513_def) ![1, 0, 0, 0, 45, 0, 18]
  rw [scalarEnumA_eq_sum_weightShell, Fintype.card_option, Fintype.card_fin, sum_Icc_zero_eq_fin]
  simp_rw [hw]; rw [Fin.sum_univ_seven]; norm_num; simp only [map_ofNat]

/-! ### 4. `[[4,2,2]]` Bacon–Shor code and `[[6,0,3]]` encoding tensor (lines 294–298) -/

private def s422 : Fin 2 → Symp 4 := ![(![1, 1, 1, 1], 0), (0, ![1, 1, 1, 1])]
private def l422 : Fin 6 → Symp 4 :=
  ![(![1, 1, 1, 1], 0), (0, ![1, 1, 1, 1]), (![1, 1, 0, 0], 0), (![1, 0, 1, 0], 0),
    (0, ![1, 1, 0, 0]), (0, ![1, 0, 1, 0])]
/-- Two stabilizer generators `XXXX, ZZZZ` of the `[[4,2,2]]` Bacon–Shor code. -/
def gens422 : Fin 2 → Matrix.pauliGroup (Fin 4) := pauliGens s422
/-- Definitional expansion of `gens422`. -/
theorem gens422_def : gens422 = ![pauliHermOpPauli ![1, 1, 1, 1] 0,
    pauliHermOpPauli 0 ![1, 1, 1, 1]] := by funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the `[[4,2,2]]` Bacon–Shor code. -/
def stabilizer422 : Subgroup (Matrix.unitaryGroup (Fin 4 → ZMod 2) ℂ) := SClosure s422
/-- Definitional expansion of `stabilizer422`. -/
theorem stabilizer422_def :
    stabilizer422 = Subgroup.closure (Set.range fun i ↦ (gens422 i).1) := by rfl
private lemma s422p : CodeProps stabilizer422 4 4 := codeProps s422
/-- `stabilizer422` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer422 : IsStabilizerSubgroup stabilizer422 := s422p.1
/-- Cardinality of `stabilizer422` is `4`. -/
theorem natCard_stabilizer422 : Nat.card stabilizer422 = 4 := s422p.2.1
/-- Codespace dimension of `stabilizer422` is `4`. -/
theorem finrank_stabilizerCodespace_stabilizer422 :
    Module.finrank ℂ (stabilizerCodespace stabilizer422) = 4 := s422p.2.2
/-- Minimum distance of `stabilizer422` is `2`. -/
theorem stabilizerMinDist_stabilizer422 : stabilizerMinDist stabilizer422 = 2 :=
  priv_stabilizerMinDist_eq s422 l422 2
/-- Normalized scalar `A`-enumerator of `stabilizer422`: `1/16 A(z) = 1 + 3 z^4` (line 295). -/
theorem scalarEnumA_stabilizer422 :
    (16 : ℂ)⁻¹ • scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 stabilizer422) (stabilizerProjFin2 stabilizer422) =
      1 + 3 * Polynomial.X ^ 4 := by
  rw [priv_scalarEnumA_eq stabilizer422 rfl s422p.2.2 (16 : ℂ)⁻¹ ![1, 0, 0, 0, 3],
    Fin.sum_univ_five]; norm_num; simp only [map_ofNat]
/-- Normalized `B`-enumerator of `stabilizer422`: `¼ B(z) = 1 + 18 z^2 + 24 z^3 + 21 z^4`. -/
theorem scalarEnumB_stabilizer422 :
    (4 : ℂ)⁻¹ • scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 stabilizer422) (stabilizerProjFin2 stabilizer422) =
      1 + 18 * Polynomial.X ^ 2 + 24 * Polynomial.X ^ 3 + 21 * Polynomial.X ^ 4 := by
  rw [priv_scalarEnumB_eq stabilizer422 l422 rfl s422p.2.2 (4 : ℂ)⁻¹ ![1, 0, 18, 24, 21],
    Fin.sum_univ_five]; norm_num; simp only [map_ofNat]
private def s603 : Fin 6 → Symp 6 :=
  ![(![1, 1, 1, 1, 0, 0], 0), (0, ![1, 1, 1, 1, 0, 0]), (![1, 1, 0, 0, 1, 0], 0),
    (0, ![1, 0, 1, 0, 1, 0]), (![1, 0, 1, 0, 0, 1], 0), (0, ![1, 1, 0, 0, 0, 1])]
/-- Six stabilizer generators of the `[[6,0,3]]` encoding tensor of `[[4,2,2]]`. -/
def gens603 : Fin 6 → Matrix.pauliGroup (Fin 6) := pauliGens s603
/-- Definitional expansion of `gens603`. -/
theorem gens603_def : gens603 = ![pauliHermOpPauli ![1, 1, 1, 1, 0, 0] 0,
    pauliHermOpPauli 0 ![1, 1, 1, 1, 0, 0], pauliHermOpPauli ![1, 1, 0, 0, 1, 0] 0,
    pauliHermOpPauli 0 ![1, 0, 1, 0, 1, 0], pauliHermOpPauli ![1, 0, 1, 0, 0, 1] 0,
    pauliHermOpPauli 0 ![1, 1, 0, 0, 0, 1]] := by funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the `[[6,0,3]]` encoding tensor of `[[4,2,2]]`. -/
def stabilizer603 : Subgroup (Matrix.unitaryGroup (Fin 6 → ZMod 2) ℂ) := SClosure s603
/-- Definitional expansion of `stabilizer603`. -/
theorem stabilizer603_def :
    stabilizer603 = Subgroup.closure (Set.range fun i ↦ (gens603 i).1) := by rfl
private lemma s603p : CodeProps stabilizer603 64 1 := codeProps s603
/-- `stabilizer603` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer603 : IsStabilizerSubgroup stabilizer603 := s603p.1
/-- Cardinality of `stabilizer603` is `64`. -/
theorem natCard_stabilizer603 : Nat.card stabilizer603 = 64 := s603p.2.1
/-- Codespace dimension of `stabilizer603` is `1`. -/
theorem finrank_stabilizerCodespace_stabilizer603 :
    Module.finrank ℂ (stabilizerCodespace stabilizer603) = 1 := s603p.2.2
/-- For the `k = 0` stabilizer state `stabilizer603`, `stabilizerMinDist = 0`. -/
theorem stabilizerMinDist_stabilizer603 : stabilizerMinDist stabilizer603 = 0 :=
  stabilizerMinDist_eq_zero_of_finrank_eq_one s603p.1 s603p.2.2
/-- Pure-state distance of `stabilizer603` is `3`. -/
theorem pureStabilizerDist_stabilizer603 : pureStabilizerDist stabilizer603 = 3 :=
  priv_pureStabilizerDist_eq s603 3
/-- Scalar `A`-enumerator of `stabilizer603` (line 297). -/
theorem scalarEnumA_stabilizer603 :
    scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 stabilizer603) (stabilizerProjFin2 stabilizer603) =
      1 + 8 * Polynomial.X ^ 3 + 21 * Polynomial.X ^ 4 +
        24 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 6 := by
  have h := priv_scalarEnumA_eq stabilizer603 rfl s603p.2.2 1 ![1, 0, 0, 8, 21, 24, 10]
  rw [one_smul, Fin.sum_univ_seven] at h; rw [h]; norm_num; simp only [map_ofNat]

/-! ### 5. `[[5,1]]` even-encoding tensor and `D_6` invariant ring (lines 314–318) -/

private def sEven5 : Fin 4 → Symp 5 :=
  ![(![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]), (![1, 0, 1, 0, 0], ![1, 0, 1, 0, 0]),
    (![1, 0, 0, 1, 0], ![1, 0, 0, 1, 0]), (![1, 0, 0, 0, 1], ![1, 0, 0, 0, 1])]
private def lEven5 : Fin 6 → Symp 5 :=
  ![(![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]), (![1, 0, 1, 0, 0], ![1, 0, 1, 0, 0]),
    (![1, 0, 0, 1, 0], ![1, 0, 0, 1, 0]), (![1, 0, 0, 0, 1], ![1, 0, 0, 0, 1]), (x5, 0), (0, x5)]
/-- Stabilizer generators `YYIII, YIYII, YIIYI, YIIIY` of the `[[5,1]]` even-encoding code. -/
def gensEven5 : Fin 4 → Matrix.pauliGroup (Fin 5) := pauliGens sEven5
/-- Definitional expansion of `gensEven5`. -/
theorem gensEven5_def : gensEven5 = ![pauliHermOpPauli ![1, 1, 0, 0, 0] ![1, 1, 0, 0, 0],
    pauliHermOpPauli ![1, 0, 1, 0, 0] ![1, 0, 1, 0, 0], pauliHermOpPauli ![1, 0, 0, 1, 0]
    ![1, 0, 0, 1, 0], pauliHermOpPauli ![1, 0, 0, 0, 1] ![1, 0, 0, 0, 1]] := by
  funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup generated by `YYIII, YIYII, YIIYI, YIIIY`. -/
def stabilizerEven5 : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) := SClosure sEven5
/-- Definitional expansion of `stabilizerEven5`. -/
theorem stabilizerEven5_def :
    stabilizerEven5 = Subgroup.closure (Set.range fun i ↦ (gensEven5 i).1) := by rfl
/-- Logical `Xbar = XXXXX` operator for `stabilizerEven5`. -/
def xbarEven5 : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ := pauliHermOpUnitary ![1, 1, 1, 1, 1] 0
/-- Definitional expansion of `xbarEven5`. -/
theorem xbarEven5_def : xbarEven5 = pauliHermOpUnitary ![1, 1, 1, 1, 1] 0 := by rfl
/-- Logical `Zbar = ZZZZZ` operator for `stabilizerEven5`. -/
def zbarEven5 : Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ := pauliHermOpUnitary 0 ![1, 1, 1, 1, 1]
/-- Definitional expansion of `zbarEven5`. -/
theorem zbarEven5_def : zbarEven5 = pauliHermOpUnitary 0 ![1, 1, 1, 1, 1] := by rfl
private lemma sEv5p : CodeProps stabilizerEven5 16 2 := codeProps sEven5
/-- `stabilizerEven5` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizerEven5 : IsStabilizerSubgroup stabilizerEven5 := sEv5p.1
/-- Cardinality of `stabilizerEven5` is `16`. -/
theorem natCard_stabilizerEven5 : Nat.card stabilizerEven5 = 16 := sEv5p.2.1
/-- Codespace dimension of `stabilizerEven5` is `2`. -/
theorem finrank_stabilizerCodespace_stabilizerEven5 :
    Module.finrank ℂ (stabilizerCodespace stabilizerEven5) = 2 := sEv5p.2.2
private abbrev encEv5 := encodingStabilizer stabilizerEven5 xbarEven5 zbarEven5
private lemma ev5_enc : EncHyps stabilizerEven5 xbarEven5 zbarEven5 :=
  enc5_hyps stabilizerEven5 rfl xbarEven5_def zbarEven5_def
/-- The encoding tensor stabilizer of `stabilizerEven5` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_encodingStabilizerEven5 :
    IsStabilizerSubgroup (encodingStabilizer stabilizerEven5 xbarEven5 zbarEven5) :=
  isStabilizerSubgroup_encodingStabilizer sEv5p.1 ev5_enc.hx ev5_enc.hz ev5_enc.hxH ev5_enc.hzH
    ev5_enc.hcX ev5_enc.hcZ ev5_enc.hac
private lemma ev5_w : ∀ d : Fin 7, scalarWeightA qubitPauliMat zero2 d.1
    (stabilizerProjFin2 encEv5) (stabilizerProjFin2 encEv5) =
    ((![1, 0, 15, 0, 15, 0, 33] : Fin 7 → ℕ) d : ℂ) :=
  enc5_weight stabilizerEven5 lEven5 rfl sEv5p.2.2 ev5_enc ![1, 0, 15, 0, 15, 0, 33]
/-- Every stabilizer element of the encoding tensor of `stabilizerEven5` has even Pauli weight. -/
theorem even_encodingStabilizerEven5 :
    ∀ (U : Matrix.unitaryGroup (Option (Fin 5) → ZMod 2) ℂ)
      (hU : U ∈ encodingStabilizer stabilizerEven5 xbarEven5 zbarEven5),
      Even (pauliWeight ⟨U, isStabilizerSubgroup_encodingStabilizerEven5.1 hU⟩) := by
  intro U hU; have hTe := isStabilizerSubgroup_encodingStabilizerEven5
  set d := pauliWeight ⟨U, hTe.1 hU⟩
  have hd6 : d ≤ 6 := by
    rw [show d = pauliSymplecticWeight _ _ from pauliWeight_def _, pauliSymplecticWeight_def]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  have hsw : scalarWeightA qubitPauliMat zero2 d (stabilizerProjFin2 encEv5)
      (stabilizerProjFin2 encEv5) ≠ 0 := by
    rw [scalarWeightA_stabilizerProjFin2 hTe d]
    exact mul_ne_zero (pow_ne_zero 2
      (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hTe).ne')) (Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_signedPauliFinset.mpr
          ((isSignedPauliMem_iff_hasSympReprIn hTe _ _).mpr
            ((hasSympReprIn_def _ hTe _ _).mpr ⟨U, hU, rfl⟩)),
          (pauliWeight_def _).symm⟩⟩).ne')
  by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
  rcases (by obtain ⟨k, hk⟩ := hodd; omega : d = 1 ∨ d = 3 ∨ d = 5) with h | h | h <;>
    exact hsw (by rw [h]; first | simpa using ev5_w 1 | simpa using ev5_w 3 | simpa using ev5_w 5)
/-- Homogeneous `A`-enumerator of the `[[5,1]]` even-encoding tensor (lines 315–318). -/
theorem homScalarEnumA_encodingStabilizerEven5 :
    homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 (encodingStabilizer stabilizerEven5 xbarEven5 zbarEven5))
        (stabilizerProjFin2 (encodingStabilizer stabilizerEven5 xbarEven5 zbarEven5)) =
      MvPolynomial.map Complex.ofRealHom (evenTensorGen₂ ℝ) := by
  rw [homScalarEnumA_eq_sum_weightShell, Fintype.card_option, Fintype.card_fin,
    sum_Icc_zero_eq_fin]
  simp_rw [ev5_w]; rw [Fin.sum_univ_seven, evenTensorGen₂_def]
  simp [MvPolynomial.map_X, map_ofNat]; ring
/-- Homogeneous `A`-enumerator `evenTensorGen₂ ℝ` lies in `ℝ[gen₁, gen₂]` via `D_6` invariance. -/
theorem homScalarEnumA_encodingStabilizerEven5_mem_adjoin :
    evenTensorGen₂ ℝ ∈ Algebra.adjoin ℝ {evenTensorGen₁ ℝ, evenTensorGen₂ ℝ} :=
  homScalarEnumA_evenStabilizer_mem_adjoin isStabilizerSubgroup_encodingStabilizerEven5
    (finrank_stabilizerCodespace_encodingStabilizer sEv5p.1 sEv5p.2.2 ev5_enc.hx ev5_enc.hz
      ev5_enc.hxH ev5_enc.hzH ev5_enc.hcX ev5_enc.hcZ ev5_enc.hac)
    even_encodingStabilizerEven5 homScalarEnumA_encodingStabilizerEven5.symm

/-! ### 6. Example 7.1: `[[4,1,2]]` Y-gauge Bacon–Shor and Figure 1 `[[6,0,4]]` (lines 1004–1013) -/

private def s412Y : Fin 3 → Symp 4 :=
  ![(![1, 1, 1, 1], 0), (0, ![1, 1, 1, 1]), (![1, 0, 0, 1], ![0, 0, 1, 1])]
private def l412Y : Fin 5 → Symp 4 :=
  ![(![1, 1, 1, 1], 0), (0, ![1, 1, 1, 1]), (![1, 0, 0, 1], ![0, 0, 1, 1]),
    (![1, 1, 0, 0], 0), (0, ![1, 0, 0, 1])]
/-- Stabilizer generators `XXXX, ZZZZ, XIZY` of the `[[4,1,2]]` Y-gauge Bacon–Shor code. -/
def gens412Y : Fin 3 → Matrix.pauliGroup (Fin 4) := pauliGens s412Y
/-- Definitional expansion of `gens412Y`. -/
theorem gens412Y_def : gens412Y = ![pauliHermOpPauli ![1, 1, 1, 1] 0,
    pauliHermOpPauli 0 ![1, 1, 1, 1], pauliHermOpPauli ![1, 0, 0, 1] ![0, 0, 1, 1]] := by
  funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the `[[4,1,2]]` Y-gauge Bacon–Shor code. -/
def stabilizer412Y : Subgroup (Matrix.unitaryGroup (Fin 4 → ZMod 2) ℂ) := SClosure s412Y
/-- Definitional expansion of `stabilizer412Y`. -/
theorem stabilizer412Y_def :
    stabilizer412Y = Subgroup.closure (Set.range fun i ↦ (gens412Y i).1) := by rfl
private lemma s412p : CodeProps stabilizer412Y 8 2 := codeProps s412Y
/-- `stabilizer412Y` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer412Y : IsStabilizerSubgroup stabilizer412Y := s412p.1
/-- Cardinality of `stabilizer412Y` is `8`. -/
theorem natCard_stabilizer412Y : Nat.card stabilizer412Y = 8 := s412p.2.1
/-- Codespace dimension of `stabilizer412Y` is `2`. -/
theorem finrank_stabilizerCodespace_stabilizer412Y :
    Module.finrank ℂ (stabilizerCodespace stabilizer412Y) = 2 := s412p.2.2
/-- Minimum distance of `stabilizer412Y` is `2`. -/
theorem stabilizerMinDist_stabilizer412Y : stabilizerMinDist stabilizer412Y = 2 :=
  priv_stabilizerMinDist_eq s412Y l412Y 2
/-- Two-leg cut subset `{2, 3} ⊆ Fin 4` (legs 3 and 4 in 1-based numbering). -/
def J23 : Finset (Fin 4) := {2, 3}
/-- Definitional expansion of `J23`. -/
theorem J23_def : J23 = ({2, 3} : Finset (Fin 4)) := by rfl
/-- Explicit pair builder `J23 → Fin 2 × Fin 2` placing `p` on site `2` and `q` on site `3`. -/
def legPair23 (p q : Fin 2 × Fin 2) : J23 → Fin 2 × Fin 2 := fun s ↦ if s.1 = 2 then p else q
/-- Definitional expansion of `legPair23`. -/
theorem legPair23_def (p q : Fin 2 × Fin 2) :
    legPair23 p q = fun s : J23 ↦ if s.1 = 2 then p else q := by rfl
/-- Evaluating `legPair23 p q` at site `2` returns `p`. -/
@[simp] theorem legPair23_two (p q : Fin 2 × Fin 2) :
    legPair23 p q ⟨2, by simp [J23_def]⟩ = p := by simp [legPair23_def]
/-- Evaluating `legPair23 p q` at site `3` returns `q`. -/
@[simp] theorem legPair23_three (p q : Fin 2 × Fin 2) :
    legPair23 p q ⟨3, by simp [J23_def]⟩ = q := by simp [legPair23_def]
private lemma s412Y_inj_J23 : ∀ c : Fin 3 → ZMod 2,
    (∀ x : Fin 4, x ∈ J23 → (∑ i, c i • s412Y i).1 x = 0 ∧ (∑ i, c i • s412Y i).2 x = 0) →
    c = 0 := by decide
private lemma legPair23_eq_iff (e : J23 → Fin 2 × Fin 2) (p q : Fin 2 × Fin 2) :
    e = legPair23 p q ↔ e ⟨2, by simp [J23_def]⟩ = p ∧ e ⟨3, by simp [J23_def]⟩ = q := by
  refine ⟨by rintro rfl; exact ⟨legPair23_two p q, legPair23_three p q⟩, fun ⟨h2, h3⟩ ↦ ?_⟩
  funext ⟨x, hx⟩
  rcases (by simpa [J23_def] using hx : x = 2 ∨ x = 3) with rfl | rfl <;> assumption
/-- All off-diagonal entries of `𝐀^{(3,4)}_{[[4,1,2]]}` vanish (Example 7.1). -/
theorem tensorEnumA_stabilizer412Y_offdiag :
    ∀ e e' : J23 → Fin 2 × Fin 2, e ≠ e' →
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J23
        (stabilizerProjFin2 stabilizer412Y) (stabilizerProjFin2 stabilizer412Y) e e' = 0 :=
  priv_tensorEnumA_offdiag s412Y J23 s412Y_inj_J23
/-- Exact 8-term tensor enumerator `¼ 𝐀^{(3,4)}_{[[4,1,2]]}` (Example 7.1, lines 1007–1008). -/
theorem tensorEnumA_stabilizer412Y_diag :
    (4 : ℂ)⁻¹ • tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J23
        (stabilizerProjFin2 stabilizer412Y) (stabilizerProjFin2 stabilizer412Y) =
      Matrix.single (legPair23 (0, 0) (0, 0)) (legPair23 (0, 0) (0, 0)) 1 +
      Matrix.single (legPair23 (0, 0) (1, 0)) (legPair23 (0, 0) (1, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (1, 0) (0, 0)) (legPair23 (1, 0) (0, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (1, 0) (1, 0)) (legPair23 (1, 0) (1, 0)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (0, 1) (0, 1)) (legPair23 (0, 1) (0, 1)) (Polynomial.X ^ 2) +
      Matrix.single (legPair23 (0, 1) (1, 1)) (legPair23 (0, 1) (1, 1)) Polynomial.X +
      Matrix.single (legPair23 (1, 1) (0, 1)) (legPair23 (1, 1) (0, 1)) Polynomial.X +
      Matrix.single (legPair23 (1, 1) (1, 1)) (legPair23 (1, 1) (1, 1)) (Polynomial.X ^ 2) := by
  let E := sympLegE s412Y J23; let W c := opWeight zero2 (sympLegF s412Y J23 c)
  have h8 : (E ![0, 0, 0] = legPair23 (0, 0) (0, 0) ∧ W ![0, 0, 0] = 0) ∧
      (E ![1, 0, 0] = legPair23 (1, 0) (1, 0) ∧ W ![1, 0, 0] = 2) ∧
      (E ![0, 1, 0] = legPair23 (0, 1) (0, 1) ∧ W ![0, 1, 0] = 2) ∧
      (E ![1, 1, 0] = legPair23 (1, 1) (1, 1) ∧ W ![1, 1, 0] = 2) ∧
      (E ![0, 0, 1] = legPair23 (0, 1) (1, 1) ∧ W ![0, 0, 1] = 1) ∧
      (E ![1, 0, 1] = legPair23 (1, 1) (0, 1) ∧ W ![1, 0, 1] = 1) ∧
      (E ![0, 1, 1] = legPair23 (0, 0) (1, 0) ∧ W ![0, 1, 1] = 2) ∧
      (E ![1, 1, 1] = legPair23 (1, 0) (0, 0) ∧ W ![1, 1, 1] = 2) := by
    simp only [E, W, legPair23_eq_iff, sympLegE, sympSiteRepr, pauliIdxEquiv_symm_apply,
      finTwoEquivZModTwo_symm_eq, opWeight_sympLegF]; decide
  have hsum := tensorEnumA_pauliGens_eq_sum_single stabilizer412Y rfl J23 s412p.2.2
    (4 : ℂ)⁻¹ s412Y_inj_J23
  dsimp only [E, W] at h8; rw [hsum, sum_fin3_zmod2]; simp only [h8, pow_zero, pow_one]; abel
/-- Total matrix entry count `(4^2)^2 = 256` for a two-leg qubit tensor enumerator. -/
theorem card_two_leg_matrix_entries :
    Fintype.card ((J23 → Fin 2 × Fin 2) × (J23 → Fin 2 × Fin 2)) = 256 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, J23_def,
    Finset.card_pair (by decide : (2 : Fin 4) ≠ 3), Fintype.card_prod, Fintype.card_fin]; norm_num
private def s604 : Fin 6 → Symp 6 :=
  ![(![1, 0, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0]), (![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]),
    (![1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0]), (![0, 1, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0]),
    (![1, 1, 1, 1, 1, 1], 0), (0, ![1, 1, 1, 1, 1, 1])]
/-- Six stabilizer generators of the Figure 1 perfect `[[6,0,4]]` tensor. -/
def gens604 : Fin 6 → Matrix.pauliGroup (Fin 6) := pauliGens s604
/-- Definitional expansion of `gens604`. -/
theorem gens604_def : gens604 = ![pauliHermOpPauli ![1, 0, 0, 1, 0, 0] ![0, 1, 1, 0, 0, 0],
    pauliHermOpPauli ![0, 1, 0, 0, 1, 0] ![0, 0, 1, 1, 0, 0], pauliHermOpPauli ![1, 0, 1, 0, 0, 0]
    ![0, 0, 0, 1, 1, 0], pauliHermOpPauli ![0, 1, 0, 1, 0, 0] ![1, 0, 0, 0, 1, 0],
    pauliHermOpPauli ![1, 1, 1, 1, 1, 1] 0, pauliHermOpPauli 0 ![1, 1, 1, 1, 1, 1]] := by
  funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the Figure 1 perfect `[[6,0,4]]` tensor. -/
def stabilizer604 : Subgroup (Matrix.unitaryGroup (Fin 6 → ZMod 2) ℂ) := SClosure s604
/-- Definitional expansion of `stabilizer604`. -/
theorem stabilizer604_def :
    stabilizer604 = Subgroup.closure (Set.range fun i ↦ (gens604 i).1) := by rfl
private lemma s604p : CodeProps stabilizer604 64 1 := codeProps s604
/-- `stabilizer604` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer604 : IsStabilizerSubgroup stabilizer604 := s604p.1
/-- Cardinality of `stabilizer604` is `64`. -/
theorem natCard_stabilizer604 : Nat.card stabilizer604 = 64 := s604p.2.1
/-- Codespace dimension of `stabilizer604` is `1`. -/
theorem finrank_stabilizerCodespace_stabilizer604 :
    Module.finrank ℂ (stabilizerCodespace stabilizer604) = 1 := s604p.2.2
/-- For the `k = 0` stabilizer state `stabilizer604`, `stabilizerMinDist = 0`. -/
theorem stabilizerMinDist_stabilizer604 : stabilizerMinDist stabilizer604 = 0 :=
  stabilizerMinDist_eq_zero_of_finrank_eq_one s604p.1 s604p.2.2
/-- Pure-state distance of `stabilizer604` is `4`. -/
theorem pureStabilizerDist_stabilizer604 : pureStabilizerDist stabilizer604 = 4 :=
  priv_pureStabilizerDist_eq s604 4
/-- Three-leg cut subset `{3, 4, 5} ⊆ Fin 6` (legs 4, 5, and 6 in 1-based numbering). -/
def J345 : Finset (Fin 6) := {3, 4, 5}
/-- Definitional expansion of `J345`. -/
theorem J345_def : J345 = ({3, 4, 5} : Finset (Fin 6)) := by rfl
private lemma s604_inj_J345 : ∀ c : Fin 6 → ZMod 2,
    (∀ x : Fin 6, x ∈ J345 → (∑ i, c i • s604 i).1 x = 0 ∧ (∑ i, c i • s604 i).2 x = 0) →
    c = 0 := by decide
private lemma card_J345_fun : Fintype.card (J345 → Fin 2 × Fin 2) = 64 := by
  rw [Fintype.card_fun, Fintype.card_coe, J345_def, show ({3, 4, 5} : Finset (Fin 6)).card = 3 by
    decide, Fintype.card_prod, Fintype.card_fin]; norm_num
/-- All off-diagonal entries of `𝐀^{(4,5,6)}` for `stabilizer604` vanish (Example 7.1). -/
theorem tensorEnumA_stabilizer604_offdiag :
    ∀ e e' : J345 → Fin 2 × Fin 2, e ≠ e' →
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J345
        (stabilizerProjFin2 stabilizer604) (stabilizerProjFin2 stabilizer604) e e' = 0 :=
  priv_tensorEnumA_offdiag s604 J345 s604_inj_J345
/-- Diagonal entries of `𝐀^{(4,5,6)}` for `stabilizer604` are monomials `z^{wt f}`. -/
theorem tensorEnumA_stabilizer604_diag (e : J345 → Fin 2 × Fin 2) :
    ∃! f : {s : Fin 6 // s ∉ J345} → Fin 2 × Fin 2,
      pauliIdxEquiv (Fin 6) (legsInsert J345 e f) ∈ signedPauliFinset stabilizer604 ∧
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J345
        (stabilizerProjFin2 stabilizer604) (stabilizerProjFin2 stabilizer604) e e =
          Polynomial.X ^ opWeight ((0 : Fin 2), (0 : Fin 2)) f := by
  have hEi : Function.Injective (sympLegE s604 J345) := sympLeg_inj s604_inj_J345
  obtain ⟨c, rfl⟩ := ((Fintype.bijective_iff_injective_and_card (sympLegE s604 J345)).mpr
    ⟨hEi, by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, card_J345_fun]; norm_num⟩).2 e
  refine ⟨sympLegF s604 J345 c, ⟨(mem_signedPauliFinset_legsInsert_iff (by decide) (by decide)
    J345 _ _).mpr ⟨c, rfl, rfl⟩, ?_⟩, fun f' ⟨hf', _⟩ ↦ ?_⟩
  · have hsum := tensorEnumA_pauliGens_eq_sum_single stabilizer604 rfl J345 s604p.2.2 1
      s604_inj_J345
    rw [one_smul] at hsum; rw [hsum, Matrix.sum_apply]; simp_rw [Matrix.single_apply, hEi.eq_iff]
    simp
  · obtain ⟨c', hcE, hcF⟩ := (mem_signedPauliFinset_legsInsert_iff (by decide) (by decide) J345
      _ _).mp hf'; exact hcF.trans (congrArg _ (hEi hcE).symm)
/-- Four-leg diagonal Pauli cut dimension count `4^4 = 256` (Example 7.1, line 1012). -/
theorem card_four_leg_pauli_terms : Fintype.card (Fin 4 → Fin 2 × Fin 2) = 256 := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; norm_num
/-- `¼ 𝐀^{(3,4)}_{[[4,1,2]]}` has exactly `8` nonzero entries out of `256` (line 1012). -/
theorem card_nonzero_tensorEnumA_stabilizer412Y [DecidableEq (Polynomial ℂ)] :
    ((Finset.univ : Finset ((J23 → Fin 2 × Fin 2) × (J23 → Fin 2 × Fin 2))).filter fun ee ↦
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J23 (stabilizerProjFin2
        stabilizer412Y) (stabilizerProjFin2 stabilizer412Y) ee.1 ee.2 ≠ 0).card = 8 := by
  have hEi : Function.Injective (sympLegE s412Y J23) := sympLeg_inj s412Y_inj_J23
  have hsum := tensorEnumA_pauliGens_eq_sum_single stabilizer412Y rfl J23 s412p.2.2
    (4 : ℂ)⁻¹ s412Y_inj_J23
  rw [show (Finset.univ.filter fun ee : (J23 → Fin 2 × Fin 2) × (J23 → Fin 2 × Fin 2) ↦
      tensorEnumA qubitPauliMat zero2 J23 (stabilizerProjFin2 stabilizer412Y)
        (stabilizerProjFin2 stabilizer412Y) ee.1 ee.2 ≠ 0) = Finset.univ.image fun c ↦
        (sympLegE s412Y J23 c, sympLegE s412Y J23 c) from by
    ext ⟨e₁, e₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ne_eq]
    rw [← smul_eq_zero_iff_right (by norm_num : (4 : ℂ)⁻¹ ≠ 0), ← Matrix.smul_apply,
      hsum, Matrix.sum_apply]
    refine ⟨fun hne ↦ Classical.byContradiction fun hno ↦ hne (Finset.sum_eq_zero fun c _ ↦ by
      simp only [Matrix.single_apply, ite_eq_right_iff]
      exact fun ⟨h1, h2⟩ ↦ False.elim (hno ⟨c, Prod.ext h1 h2⟩)), fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hc
    rw [Finset.sum_eq_single c (fun c' _ hne ↦ by simp [hEi.eq_iff, hne])
      (fun hn ↦ absurd (Finset.mem_univ c) hn)]; simp [pow_ne_zero _ Polynomial.X_ne_zero],
    Finset.card_image_of_injective _ fun c₁ c₂ h ↦ hEi (congrArg Prod.fst h), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
/-- `𝐀^{(4,5,6)}` for `stabilizer604` has `64` nonzero diagonal entries (line 1010). -/
theorem card_nonzero_tensorEnumA_stabilizer604 [DecidableEq (Polynomial ℂ)] :
    ((Finset.univ : Finset (J345 → Fin 2 × Fin 2)).filter fun e ↦
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) J345 (stabilizerProjFin2
        stabilizer604) (stabilizerProjFin2 stabilizer604) e e ≠ 0).card = 64 := by
  rw [Finset.filter_true_of_mem fun e _ ↦ by
    obtain ⟨f, ⟨_, hm⟩, _⟩ := tensorEnumA_stabilizer604_diag e
    rw [hm]; exact pow_ne_zero _ Polynomial.X_ne_zero, Finset.card_univ, card_J345_fun]

/-! ### 7. Example 7.2: `[[5,1,2]]` lego and `748`-qubit cardinality (lines 1016–1022) -/

private def s512 : Fin 4 → Symp 5 :=
  ![(0, ![1, 1, 0, 0, 0]), (0, ![0, 1, 1, 0, 0]), (0, ![0, 0, 0, 1, 1]), (x5, 0)]
private def l512 : Fin 6 → Symp 5 :=
  ![(0, ![1, 1, 0, 0, 0]), (0, ![0, 1, 1, 0, 0]), (0, ![0, 0, 0, 1, 1]), (x5, 0),
    (![1, 1, 1, 0, 0], 0), (0, ![1, 0, 0, 1, 0])]
/-- Four stabilizer generators `ZZIII, IZZII, IIIZZ, XXXXX` of the `[[5,1,2]]` lego code. -/
def gens512 : Fin 4 → Matrix.pauliGroup (Fin 5) := pauliGens s512
/-- Definitional expansion of `gens512`. -/
theorem gens512_def : gens512 = ![pauliHermOpPauli 0 ![1, 1, 0, 0, 0],
    pauliHermOpPauli 0 ![0, 1, 1, 0, 0], pauliHermOpPauli 0 ![0, 0, 0, 1, 1],
    pauliHermOpPauli ![1, 1, 1, 1, 1] 0] := by funext i; fin_cases i <;> rfl
/-- Stabilizer subgroup of the `[[5,1,2]]` surface-code lego. -/
def stabilizer512 : Subgroup (Matrix.unitaryGroup (Fin 5 → ZMod 2) ℂ) := SClosure s512
/-- Definitional expansion of `stabilizer512`. -/
theorem stabilizer512_def :
    stabilizer512 = Subgroup.closure (Set.range fun i ↦ (gens512 i).1) := by rfl
private lemma s512p : CodeProps stabilizer512 16 2 := codeProps s512
/-- `stabilizer512` is a stabilizer subgroup. -/
theorem isStabilizerSubgroup_stabilizer512 : IsStabilizerSubgroup stabilizer512 := s512p.1
/-- Cardinality of `stabilizer512` is `16`. -/
theorem natCard_stabilizer512 : Nat.card stabilizer512 = 16 := s512p.2.1
/-- Codespace dimension of `stabilizer512` is `2`. -/
theorem finrank_stabilizerCodespace_stabilizer512 :
    Module.finrank ℂ (stabilizerCodespace stabilizer512) = 2 := s512p.2.2
/-- Minimum distance of `stabilizer512` is `2`. -/
theorem stabilizerMinDist_stabilizer512 : stabilizerMinDist stabilizer512 = 2 :=
  priv_stabilizerMinDist_eq s512 l512 2
/-- Any `[[748, 1]]` stabilizer code has stabilizer cardinality `2 ^ 747` (line 1021). -/
theorem natCard_surface_strip_748 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hcard : Fintype.card σ = 748) {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2) :
    Nat.card S = 2 ^ 747 := by
  have h := natCard_mul_finrank_stabilizerCodespace hS
  rw [hcard, hk, pow_succ] at h; exact Nat.mul_right_cancel (by decide : 0 < 2) h

end Papers.arxiv_2211_02756
