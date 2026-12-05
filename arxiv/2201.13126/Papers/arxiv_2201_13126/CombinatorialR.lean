module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.SetTheoretic

/-!
# Kirillov--Reshetikhin Crystals and the Combinatorial $R$-Matrix for the Box-Ball System

This module formalizes the type $A_1^{(1)}$ Kirillov--Reshetikhin crystals $B_l$, their
affinizations $\mathrm{Aff}(B_l)$, the combinatorial $R$-matrix $R_{l,m}$ and energy function
$H(\alpha \otimes \beta)$, inversion, energy symmetry, the homogeneous Yang--Baxter / QYBE /
unitary bridge, the full heterogeneous affine Yang--Baxter equation for all capacities
$k, l, m \in \mathbb{N}$, and the $m = 1$ vertex carrier transfer rule for the box-ball system.

## Main declarations

- `BoxBallSystem.CrystalElem`, `BoxBallSystem.CrystalElem.equivFin`,
  `BoxBallSystem.CrystalElem.boolEquiv`, `BoxBallSystem.CrystalElem.finTwoEquiv`,
  `BoxBallSystem.CrystalElem.flip`, `BoxBallSystem.CrystalElem.nontrivial_of_one_le`,
  `BoxBallSystem.CrystalElem.card`: Kirillov--Reshetikhin crystals $B_l$, cardinality $l + 1$,
  involution flip, and $l = 1$ identifications with `Bool` and `Fin 2`.
- `BoxBallSystem.AffCrystal`, `BoxBallSystem.AffCrystal.equivProd`: affine crystals
  $\mathrm{Aff}(B_l) = B_l \times \zeta^{\mathbb{Z}}$.
- `BoxBallSystem.energyH`, `BoxBallSystem.combR`, `BoxBallSystem.affCombR`: energy function
  $H(\alpha \otimes \beta) = \min(\alpha_0, \beta_1)$ and the classical and affine combinatorial
  $R$-matrices.
- `BoxBallSystem.combR_combR`, `BoxBallSystem.affCombR_affCombR`, `BoxBallSystem.energyH_combR`:
  inversion $R_{m,l} \circ R_{l,m} = \mathrm{id}$ and energy symmetry
  $H(\tilde{\beta} \otimes \tilde{\alpha}) = H(\alpha \otimes \beta)$.
- `BoxBallSystem.combR_yangBaxter`, `BoxBallSystem.affCombR_yangBaxter`,
  `BoxBallSystem.isYBESolution_combR`, `BoxBallSystem.isYBESolution_affCombR`,
  `BoxBallSystem.isQYBESolution_swap_comp_combR`, `BoxBallSystem.isUnitary_swap_comp_combR`:
  heterogeneous affine Yang--Baxter equation for all $k, l, m \in \mathbb{N}$ and homogeneous
  set-theoretic YBE / QYBE / unitarity bridges.
- `BoxBallSystem.carrierStep`, `BoxBallSystem.combR_one_eq_carrierStep`,
  `BoxBallSystem.carrierStep_charge_conservation`, `BoxBallSystem.carrierStep_involution`,
  `BoxBallSystem.carrierStep_monotone_in_load`: single-site ($m = 1$) carrier transfer rule,
  identification with $R_{l,1}$, charge conservation, involutivity, and load monotonicity.

## Source correspondence

Formalized from `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Section 2.4: local energy observable
  $\hat{\eta}^{(l)}_i = \min(u'_0, u_1) = H(u' \otimes u)$ (`BoxBallSystem.energyH`).
- Appendix B: single-site
  carrier transfer vertices, charge conservation $n_N + n_W = n_S + n_E$, and $(l+1) \times 2$
  vertex involution (`BoxBallSystem.carrierStep`, `BoxBallSystem.carrierStep_charge_conservation`,
  `BoxBallSystem.carrierStep_involution`, `BoxBallSystem.carrierStep_monotone_in_load`).
- Appendix D (, --): crystal elements $B_l$,
  affine crystals $\mathrm{Aff}(B_l)$, combinatorial $R_{l,m}$, energy function $H$, inversion
  $R_{m,l} R_{l,m} = \mathrm{Id}$, affine Yang--Baxter equation, energy symmetry, and $m = 1$
  identification (`BoxBallSystem.CrystalElem`, `BoxBallSystem.AffCrystal`, `BoxBallSystem.combR`,
  `BoxBallSystem.affCombR`, `BoxBallSystem.combR_combR`, `BoxBallSystem.affCombR_affCombR`,
  `BoxBallSystem.energyH_combR`, `BoxBallSystem.combR_yangBaxter`,
  `BoxBallSystem.affCombR_yangBaxter`, `BoxBallSystem.combR_one_eq_carrierStep`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

/-! ### 1. Kirillov--Reshetikhin Crystals $B_l$ and Affine Crystals $\mathrm{Aff}(B_l)$ -/

/-- Element of the type $A_1^{(1)}$ Kirillov--Reshetikhin crystal
$B_l = \{(\alpha_0, \alpha_1) \in \mathbb{N}^2 \mid \alpha_0 + \alpha_1 = l\}$,
representing a capacity-$l$ carrier with $\alpha_0$ empty slots and $\alpha_1$ balls. -/
@[ext]
structure CrystalElem (l : ℕ) : Type where
  /-- Number of empty slots $\alpha_0$. -/
  val₀ : ℕ
  /-- Number of balls $\alpha_1$. -/
  val₁ : ℕ
  /-- Capacity sum constraint $\alpha_0 + \alpha_1 = l$. -/
  sum_eq : val₀ + val₁ = l
  deriving DecidableEq, Repr

namespace CrystalElem

/-- Upper bound $\alpha_0 \le l$ on the empty-slot count of $\alpha \in B_l$. -/
theorem val₀_le {l : ℕ} (α : CrystalElem l) : α.val₀ ≤ l := by have := α.sum_eq; omega
/-- Upper bound $\alpha_1 \le l$ on the ball count of $\alpha \in B_l$. -/
theorem val₁_le {l : ℕ} (α : CrystalElem l) : α.val₁ ≤ l := by have := α.sum_eq; omega
/-- Expression $\alpha_0 = l - \alpha_1$ for the empty-slot count in $B_l$. -/
theorem val₀_eq {l : ℕ} (α : CrystalElem l) : α.val₀ = l - α.val₁ := by have := α.sum_eq; omega
/-- Expression $\alpha_1 = l - \alpha_0$ for the ball count in $B_l$. -/
theorem val₁_eq {l : ℕ} (α : CrystalElem l) : α.val₁ = l - α.val₀ := by have := α.sum_eq; omega
/-- Extensionality on `BoxBallSystem.CrystalElem` via the ball count $\alpha_1$. -/
theorem ext_val₁ {l : ℕ} {α β : CrystalElem l} (h : α.val₁ = β.val₁) : α = β :=
  CrystalElem.ext (by rw [α.val₀_eq, β.val₀_eq, h]) h
/-- Extensionality on `BoxBallSystem.CrystalElem` via the empty-slot count $\alpha_0$. -/
theorem ext_val₀ {l : ℕ} {α β : CrystalElem l} (h : α.val₀ = β.val₀) : α = β :=
  CrystalElem.ext h (by rw [α.val₁_eq, β.val₁_eq, h])
/-- Default empty-carrier inhabitant $(l, 0) \in B_l$. -/
instance instInhabited (l : ℕ) : Inhabited (CrystalElem l) := ⟨⟨l, 0, Nat.add_zero l⟩⟩

/-- Canonical bijection $B_l \simeq \mathrm{Fin}\,(l + 1)$ sending $\alpha \mapsto \alpha_1$. -/
def equivFin (l : ℕ) : CrystalElem l ≃ Fin (l + 1) where
  toFun α := ⟨α.val₁, Nat.lt_succ_of_le α.val₁_le⟩
  invFun c := ⟨l - c.val, c.val, Nat.sub_add_cancel (Nat.le_of_lt_succ c.isLt)⟩
  left_inv _ := ext_val₁ rfl
  right_inv _ := Fin.ext rfl

/-- Definitional equality for `BoxBallSystem.CrystalElem.equivFin`. -/
lemma equivFin_def (l : ℕ) :
    ⇑(equivFin l) = fun α ↦ ⟨α.val₁, Nat.lt_succ_of_le α.val₁_le⟩ := rfl
@[simp, grind =] lemma equivFin_apply (l : ℕ) (α : CrystalElem l) :
    equivFin l α = ⟨α.val₁, Nat.lt_succ_of_le α.val₁_le⟩ := rfl
@[simp, grind =] lemma equivFin_symm_apply (l : ℕ) (c : Fin (l + 1)) :
    (equivFin l).symm c =
      ⟨l - c.val, c.val, Nat.sub_add_cancel (Nat.le_of_lt_succ c.isLt)⟩ := rfl
/-- Natural-number value of `CrystalElem.equivFin l α`. -/
lemma equivFin_apply_val (l : ℕ) (α : CrystalElem l) : (equivFin l α).val = α.val₁ := rfl
/-- Fintype instance on `BoxBallSystem.CrystalElem l` transported from `Fin (l + 1)`. -/
instance instFintype (l : ℕ) : Fintype (CrystalElem l) :=
  Fintype.ofEquiv (Fin (l + 1)) (equivFin l).symm
/-- Cardinality $|B_l| = l + 1$. -/
@[simp, grind =] theorem card (l : ℕ) : Fintype.card (CrystalElem l) = l + 1 :=
  (Fintype.card_congr (equivFin l)).trans (Fintype.card_fin (l + 1))
/-- Nontriviality of $B_l$ whenever $l \ne 0$. -/
instance instNontrivial {l : ℕ} [NeZero l] : Nontrivial (CrystalElem l) :=
  ⟨⟨⟨l, 0, Nat.add_zero l⟩, ⟨l - 1, 1, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne l))⟩,
    fun h ↦ by have hv := congr_arg val₁ h; cases hv⟩⟩
/-- Nontriviality of $B_l$ for any $1 \le l$. -/
theorem nontrivial_of_one_le {l : ℕ} (hl : 1 ≤ l) : Nontrivial (CrystalElem l) :=
  have : NeZero l := ⟨by omega⟩; inferInstance
/-- Characterization of nontriviality of $B_l$: `Nontrivial (CrystalElem l) ↔ 1 ≤ l`. -/
theorem nontrivial_iff {l : ℕ} : Nontrivial (CrystalElem l) ↔ 1 ≤ l := by
  refine ⟨fun h ↦ ?_, nontrivial_of_one_le⟩
  by_contra hl
  have hl0 : l = 0 := by omega
  subst hl0
  obtain ⟨α, β, hab⟩ := @exists_pair_ne (CrystalElem 0) h
  exact hab (CrystalElem.ext (by have := α.sum_eq; have := β.sum_eq; omega)
    (by have := α.sum_eq; have := β.sum_eq; omega))
/-- Spin-flip involution $(\alpha_0, \alpha_1) \mapsto (\alpha_1, \alpha_0)$ on $B_l$. -/
def flip {l : ℕ} (α : CrystalElem l) : CrystalElem l :=
  ⟨α.val₁, α.val₀, (Nat.add_comm α.val₁ α.val₀).trans α.sum_eq⟩
/-- Definitional equality for `BoxBallSystem.CrystalElem.flip`. -/
lemma flip_def {l : ℕ} (α : CrystalElem l) :
    α.flip = ⟨α.val₁, α.val₀, (Nat.add_comm α.val₁ α.val₀).trans α.sum_eq⟩ := rfl
@[simp, grind =] lemma flip_val₀ {l : ℕ} (α : CrystalElem l) : α.flip.val₀ = α.val₁ := rfl
@[simp, grind =] lemma flip_val₁ {l : ℕ} (α : CrystalElem l) : α.flip.val₁ = α.val₀ := rfl
@[simp, grind =] lemma flip_flip {l : ℕ} (α : CrystalElem l) : α.flip.flip = α := rfl

/-- Identification $B_1 \simeq \mathrm{Fin}\,2$ sending $(1, 0) \mapsto 0$ and
$(0, 1) \mapsto 1$. -/
def finTwoEquiv : CrystalElem 1 ≃ Fin 2 := equivFin 1

/-- Definitional equality for `BoxBallSystem.CrystalElem.finTwoEquiv`. -/
lemma finTwoEquiv_def : finTwoEquiv = equivFin 1 := rfl
@[simp, grind =] lemma finTwoEquiv_apply (α : CrystalElem 1) :
    finTwoEquiv α = ⟨α.val₁, Nat.lt_succ_of_le α.val₁_le⟩ := rfl
@[simp, grind =] lemma finTwoEquiv_symm_apply (i : Fin 2) :
    finTwoEquiv.symm i =
      ⟨1 - i.val, i.val, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)⟩ := rfl

/-- Identification $B_1 \simeq \mathrm{Bool}$ sending $(1, 0) \mapsto \mathrm{false}$ and
$(0, 1) \mapsto \mathrm{true}$. -/
def boolEquiv : CrystalElem 1 ≃ Bool where
  toFun α := decide (α.val₁ = 1)
  invFun b := if b then ⟨0, 1, rfl⟩ else ⟨1, 0, rfl⟩
  left_inv α := by
    rcases α with ⟨a, b, h⟩
    have h01 : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  right_inv b := by cases b <;> rfl

/-- Definitional equality for `BoxBallSystem.CrystalElem.boolEquiv`. -/
lemma boolEquiv_def : ⇑boolEquiv = fun α ↦ decide (α.val₁ = 1) := rfl
@[simp, grind =] lemma boolEquiv_apply (α : CrystalElem 1) :
    boolEquiv α = decide (α.val₁ = 1) := rfl
@[simp, grind =] lemma boolEquiv_symm_apply (b : Bool) :
    boolEquiv.symm b = if b then ⟨0, 1, rfl⟩ else ⟨1, 0, rfl⟩ := rfl
/-- Preimage of `false` under `CrystalElem.boolEquiv`. -/
lemma boolEquiv_symm_false : boolEquiv.symm false = ⟨1, 0, rfl⟩ := rfl
/-- Preimage of `true` under `CrystalElem.boolEquiv`. -/
lemma boolEquiv_symm_true : boolEquiv.symm true = ⟨0, 1, rfl⟩ := rfl
/-- Characterization of `CrystalElem.boolEquiv α = true` as `α.val₁ = 1`. -/
lemma boolEquiv_eq_true_iff (α : CrystalElem 1) : boolEquiv α = true ↔ α.val₁ = 1 := by simp
/-- Characterization of `CrystalElem.boolEquiv α = false` as `α.val₁ = 0`. -/
lemma boolEquiv_eq_false_iff (α : CrystalElem 1) : boolEquiv α = false ↔ α.val₁ = 0 := by
  have := α.sum_eq; simp only [boolEquiv_apply, decide_eq_false_iff_not]; omega
/-- Numerical ball count of a `CrystalElem 1` equals `(boolEquiv α).toNat`. -/
lemma boolEquiv_toNat_eq_val₁ (α : CrystalElem 1) : (boolEquiv α).toNat = α.val₁ := by
  have := α.sum_eq
  cases h : boolEquiv α
  · rw [boolEquiv_eq_false_iff] at h; simp [h]
  · rw [boolEquiv_eq_true_iff] at h; simp [h]

end CrystalElem

/-- Element $\alpha \zeta^n$ of the affine crystal
$\mathrm{Aff}(B_l) = B_l \times \zeta^{\mathbb{Z}}$. -/
@[ext]
structure AffCrystal (l : ℕ) : Type where
  /-- Classical crystal component $\alpha \in B_l$. -/
  elem : CrystalElem l
  /-- Integer spectral exponent $n \in \mathbb{Z}$. -/
  exp : ℤ
  deriving DecidableEq, Repr

namespace AffCrystal

/-- Default inhabitant `(default, 0)` of `BoxBallSystem.AffCrystal l`. -/
instance instInhabited (l : ℕ) : Inhabited (AffCrystal l) := ⟨⟨default, 0⟩⟩

/-- Every affine crystal `BoxBallSystem.AffCrystal l` is nontrivial due to $\mathbb{Z}$-grading. -/
instance instNontrivial (l : ℕ) : Nontrivial (AffCrystal l) :=
  ⟨⟨⟨default, 0⟩, ⟨default, 1⟩, fun h ↦ by have he := congr_arg exp h; cases he⟩⟩

/-- Canonical bijection $\mathrm{Aff}(B_l) \simeq B_l \times \mathbb{Z}$. -/
def equivProd (l : ℕ) : AffCrystal l ≃ CrystalElem l × ℤ where
  toFun x := (x.elem, x.exp)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equality for `BoxBallSystem.AffCrystal.equivProd`. -/
lemma equivProd_def (l : ℕ) : ⇑(equivProd l) = fun x ↦ (x.elem, x.exp) := rfl
@[simp, grind =] lemma equivProd_apply (l : ℕ) (x : AffCrystal l) :
    equivProd l x = (x.elem, x.exp) := rfl
@[simp, grind =] lemma equivProd_symm_apply (l : ℕ) (p : CrystalElem l × ℤ) :
    (equivProd l).symm p = ⟨p.1, p.2⟩ := rfl

end AffCrystal

/-! ### 2. Combinatorial $R$-Matrix and Energy Function -/

/-- Local energy function $H(\alpha \otimes \beta) = \min(\alpha_0, \beta_1)$ for
$\alpha \in B_l$ and $\beta \in B_m$. -/
def energyH {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) : ℕ := min α.val₀ β.val₁
/-- Definitional equality for `BoxBallSystem.energyH`. -/
lemma energyH_def {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    energyH α β = min α.val₀ β.val₁ := rfl
/-- Upper bound $H(\alpha \otimes \beta) \le \alpha_0$. -/
theorem energyH_le_left {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    energyH α β ≤ α.val₀ := min_le_left α.val₀ β.val₁
/-- Upper bound $H(\alpha \otimes \beta) \le \beta_1$. -/
theorem energyH_le_right {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    energyH α β ≤ β.val₁ := min_le_right α.val₀ β.val₁
/-- Flip-swap invariance of the energy function: $H(\beta^{\mathrm{flip}} \otimes
\alpha^{\mathrm{flip}}) = H(\alpha \otimes \beta)$. -/
@[simp, grind =] theorem energyH_flip {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    energyH β.flip α.flip = energyH α β := min_comm β.val₁ α.val₀
/-- Non-truncation bound for $\tilde{\alpha}_0$: $\min(\alpha_0, \beta_1) \le
\alpha_0 + \min(\alpha_1, \beta_0)$. -/
theorem min_val₀_val₁_le_add {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    min α.val₀ β.val₁ ≤ α.val₀ + min α.val₁ β.val₀ :=
  le_trans (min_le_left _ _) (Nat.le_add_right _ _)
/-- Non-truncation bound for $\tilde{\alpha}_1$: $\min(\alpha_1, \beta_0) \le
\alpha_1 + \min(\alpha_0, \beta_1)$. -/
theorem min_val₁_val₀_le_add {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    min α.val₁ β.val₀ ≤ α.val₁ + min α.val₀ β.val₁ :=
  le_trans (min_le_left _ _) (Nat.le_add_right _ _)

/-- Classical combinatorial $R$-matrix $R_{l,m} : B_l \times B_m \to B_m \times B_l$ sending
$(\alpha, \beta) \mapsto (\tilde{\beta}, \tilde{\alpha})$. -/
def combR {l m : ℕ} (p : CrystalElem l × CrystalElem m) : CrystalElem m × CrystalElem l :=
  let α := p.1; let β := p.2
  let u := min α.val₁ β.val₀; let v := min α.val₀ β.val₁
  ( ⟨β.val₀ - u + v, β.val₁ - v + u, by
      have hu : u ≤ β.val₀ := min_le_right _ _; have hv : v ≤ β.val₁ := min_le_right _ _
      have hsum := β.sum_eq; omega⟩
  , ⟨α.val₀ + u - v, α.val₁ + v - u, by
      have hu : u ≤ α.val₁ := min_le_left _ _; have hv : v ≤ α.val₀ := min_le_left _ _
      have hsum := α.sum_eq; omega⟩ )

/-- Definitional equality for `BoxBallSystem.combR`. -/
lemma combR_def {l m : ℕ} (p : CrystalElem l × CrystalElem m) :
    combR p =
      ( ⟨p.2.val₀ - min p.1.val₁ p.2.val₀ + min p.1.val₀ p.2.val₁,
          p.2.val₁ - min p.1.val₀ p.2.val₁ + min p.1.val₁ p.2.val₀, (combR p).1.sum_eq⟩
      , ⟨p.1.val₀ + min p.1.val₁ p.2.val₀ - min p.1.val₀ p.2.val₁,
          p.1.val₁ + min p.1.val₀ p.2.val₁ - min p.1.val₁ p.2.val₀, (combR p).2.sum_eq⟩ ) := rfl
@[simp, grind =] lemma combR_fst_val₀ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₀ = β.val₀ - min α.val₁ β.val₀ + min α.val₀ β.val₁ := rfl
@[simp, grind =] lemma combR_fst_val₁ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₁ = β.val₁ - min α.val₀ β.val₁ + min α.val₁ β.val₀ := rfl
@[simp, grind =] lemma combR_snd_val₀ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).2.val₀ = α.val₀ + min α.val₁ β.val₀ - min α.val₀ β.val₁ := rfl
@[simp, grind =] lemma combR_snd_val₁ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).2.val₁ = α.val₁ + min α.val₀ β.val₁ - min α.val₁ β.val₀ := rfl

/-- Subtraction-free form of $\tilde{\beta}_0$:
$\tilde{\beta}_0 + \min(\alpha_1, \beta_0) = \beta_0 + \min(\alpha_0, \beta_1)$. -/
theorem combR_fst_val₀_add_min {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₀ + min α.val₁ β.val₀ = β.val₀ + min α.val₀ β.val₁ := by
  have hu : min α.val₁ β.val₀ ≤ β.val₀ := min_le_right _ _; simp only [combR_fst_val₀]; omega
/-- Subtraction-free form of $\tilde{\beta}_1$:
$\tilde{\beta}_1 + \min(\alpha_0, \beta_1) = \beta_1 + \min(\alpha_1, \beta_0)$. -/
theorem combR_fst_val₁_add_min {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₁ + min α.val₀ β.val₁ = β.val₁ + min α.val₁ β.val₀ := by
  have hv : min α.val₀ β.val₁ ≤ β.val₁ := min_le_right _ _; simp only [combR_fst_val₁]; omega
/-- Subtraction-free form of $\tilde{\alpha}_0$:
$\tilde{\alpha}_0 + \min(\alpha_0, \beta_1) = \alpha_0 + \min(\alpha_1, \beta_0)$. -/
theorem combR_snd_val₀_add_min {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).2.val₀ + min α.val₀ β.val₁ = α.val₀ + min α.val₁ β.val₀ := by
  have hv : min α.val₀ β.val₁ ≤ α.val₀ := min_le_left _ _; simp only [combR_snd_val₀]; omega
/-- Subtraction-free form of $\tilde{\alpha}_1$:
$\tilde{\alpha}_1 + \min(\alpha_1, \beta_0) = \alpha_1 + \min(\alpha_0, \beta_1)$. -/
theorem combR_snd_val₁_add_min {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).2.val₁ + min α.val₁ β.val₀ = α.val₁ + min α.val₀ β.val₁ := by
  have hu : min α.val₁ β.val₀ ≤ α.val₁ := min_le_left _ _; simp only [combR_snd_val₁]; omega
/-- Conservation of total ball count under `BoxBallSystem.combR`. -/
theorem combR_val₁_add {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₁ + (combR (α, β)).2.val₁ = α.val₁ + β.val₁ := by
  have h1 := combR_fst_val₁_add_min α β; have h2 := combR_snd_val₁_add_min α β; omega
/-- Conservation of total empty-slot count under `BoxBallSystem.combR`. -/
theorem combR_val₀_add {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (α, β)).1.val₀ + (combR (α, β)).2.val₀ = α.val₀ + β.val₀ := by
  have h1 := combR_fst_val₀_add_min α β; have h2 := combR_snd_val₀_add_min α β; omega

/-- Swap equivariance of `BoxBallSystem.combR`: $R_{m,l} \circ \tau = \tau \circ R_{l,m}$. -/
theorem combR_swap {l m : ℕ} (p : CrystalElem l × CrystalElem m) :
    combR (Prod.swap p) = Prod.swap (combR p) := by
  rcases p with ⟨α, β⟩
  have h1 : min β.val₁ α.val₀ = min α.val₀ β.val₁ := min_comm _ _
  have h2 : min β.val₀ α.val₁ = min α.val₁ β.val₀ := min_comm _ _
  have hu : min α.val₁ β.val₀ ≤ α.val₁ := min_le_left _ _
  have hv : min α.val₀ β.val₁ ≤ β.val₁ := min_le_right _ _
  refine Prod.ext (CrystalElem.ext_val₁ ?_) (CrystalElem.ext_val₁ ?_)
  · simp only [Prod.swap_prod_mk, Prod.fst_swap, combR_fst_val₁, combR_snd_val₁, h1, h2]
    omega
  · simp only [Prod.swap_prod_mk, Prod.snd_swap, combR_snd_val₁, combR_fst_val₁, h1, h2]
    omega

private lemma combR_swap_fst {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (β, α)).1 = (combR (α, β)).2 := by
  simpa only [Prod.swap_prod_mk, Prod.fst_swap] using congr_arg Prod.fst (combR_swap (α, β))

private lemma combR_swap_snd {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (β, α)).2 = (combR (α, β)).1 := by
  simpa only [Prod.swap_prod_mk, Prod.snd_swap] using congr_arg Prod.snd (combR_swap (α, β))

/-- Spin-flip equivariance of `BoxBallSystem.combR`. -/
theorem combR_flip {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    combR (α.flip, β.flip) = ((combR (α, β)).1.flip, (combR (α, β)).2.flip) :=
  Prod.ext (CrystalElem.ext_val₁ (by simp)) (CrystalElem.ext_val₁ (by simp))

private lemma combR_flip_swap_fst {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (β.flip, α.flip)).1 = (combR (α, β)).2.flip := by
  rw [combR_swap_fst, combR_flip]

private lemma combR_flip_swap_snd {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    (combR (β.flip, α.flip)).2 = (combR (α, β)).1.flip := by
  rw [combR_swap_snd, combR_flip]

/-- Affine combinatorial $R$-matrix $R_{l,m} : \mathrm{Aff}(B_l) \times \mathrm{Aff}(B_m) \to
\mathrm{Aff}(B_m) \times \mathrm{Aff}(B_l)$, mapping $(\alpha \zeta^a, \beta \zeta^b) \mapsto
(\tilde{\beta}\zeta^{b + H(\alpha \otimes \beta)},
\tilde{\alpha}\zeta^{a - H(\alpha \otimes \beta)})$. -/
def affCombR {l m : ℕ} (p : AffCrystal l × AffCrystal m) : AffCrystal m × AffCrystal l :=
  let r := combR (p.1.elem, p.2.elem)
  let h : ℤ := energyH p.1.elem p.2.elem
  (⟨r.1, p.2.exp + h⟩, ⟨r.2, p.1.exp - h⟩)

/-- Definitional equality for `BoxBallSystem.affCombR`. -/
lemma affCombR_def {l m : ℕ} (p : AffCrystal l × AffCrystal m) :
    affCombR p =
      (⟨(combR (p.1.elem, p.2.elem)).1, p.2.exp + (energyH p.1.elem p.2.elem : ℤ)⟩,
        ⟨(combR (p.1.elem, p.2.elem)).2, p.1.exp - (energyH p.1.elem p.2.elem : ℤ)⟩) := rfl

@[simp, grind =] lemma affCombR_fst_elem {l m : ℕ} (x : AffCrystal l) (y : AffCrystal m) :
    (affCombR (x, y)).1.elem = (combR (x.elem, y.elem)).1 := rfl
@[simp, grind =] lemma affCombR_snd_elem {l m : ℕ} (x : AffCrystal l) (y : AffCrystal m) :
    (affCombR (x, y)).2.elem = (combR (x.elem, y.elem)).2 := rfl
@[simp, grind =] lemma affCombR_fst_exp {l m : ℕ} (x : AffCrystal l) (y : AffCrystal m) :
    (affCombR (x, y)).1.exp = y.exp + (energyH x.elem y.elem : ℤ) := rfl
@[simp, grind =] lemma affCombR_snd_exp {l m : ℕ} (x : AffCrystal l) (y : AffCrystal m) :
    (affCombR (x, y)).2.exp = x.exp - (energyH x.elem y.elem : ℤ) := rfl

/-- Conservation of total spectral-parameter exponent under `BoxBallSystem.affCombR`. -/
theorem affCombR_exp_add {l m : ℕ} (x : AffCrystal l) (y : AffCrystal m) :
    (affCombR (x, y)).1.exp + (affCombR (x, y)).2.exp = x.exp + y.exp := by
  simp only [affCombR_fst_exp, affCombR_snd_exp]; omega

/-! ### 3. Inversion, Energy Symmetry, and Yang--Baxter Relations -/

private lemma min_combR_snd_val₀_fst_val₁ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    min (combR (α, β)).2.val₀ (combR (α, β)).1.val₁ = min α.val₁ β.val₀ := by
  have h1 := combR_snd_val₀_add_min α β
  have h2 := combR_fst_val₁_add_min α β
  rcases le_total α.val₀ β.val₁ with h | h <;>
    simp only [min_eq_left, min_eq_right, h] at h1 h2 <;> omega

private lemma min_combR_fst_val₀_snd_val₁ {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    min (combR (α, β)).1.val₀ (combR (α, β)).2.val₁ = min α.val₀ β.val₁ := by
  have h1 := combR_fst_val₀_add_min α β
  have h2 := combR_snd_val₁_add_min α β
  rcases le_total α.val₁ β.val₀ with h | h <;>
    simp only [min_eq_left, min_eq_right, h] at h1 h2 <;> omega

/-- Energy symmetry under combinatorial $R$: $H(\tilde{\beta} \otimes \tilde{\alpha}) =
H(\alpha \otimes \beta)$. -/
@[simp, grind =] theorem energyH_combR {l m : ℕ} (α : CrystalElem l) (β : CrystalElem m) :
    energyH (combR (α, β)).1 (combR (α, β)).2 = energyH α β :=
  min_combR_fst_val₀_snd_val₁ α β

/-- Inversion relation $R_{m,l}(R_{l,m}(\alpha, \beta)) = (\alpha, \beta)$ for the classical
combinatorial $R$-matrix. -/
@[simp, grind =] theorem combR_combR {l m : ℕ} (p : CrystalElem l × CrystalElem m) :
    combR (combR p) = p := by
  rcases p with ⟨α, β⟩
  have hm1 : min (combR (α, β)).1.val₁ (combR (α, β)).2.val₀ = min α.val₁ β.val₀ :=
    (min_comm _ _).trans (min_combR_snd_val₀_fst_val₁ α β)
  have hm2 : min (combR (α, β)).1.val₀ (combR (α, β)).2.val₁ = min α.val₀ β.val₁ :=
    min_combR_fst_val₀_snd_val₁ α β
  have hf1 := combR_fst_val₁_add_min α β
  have hs1 := combR_snd_val₁_add_min α β
  refine Prod.ext (CrystalElem.ext_val₁ ?_) (CrystalElem.ext_val₁ ?_)
  · dsimp only
    rw [← Prod.mk.eta (p := combR (α, β)), combR_fst_val₁, hm1, hm2]
    have hsub : min α.val₀ β.val₁ ≤ (combR (α, β)).2.val₁ := hm2 ▸ min_le_right _ _
    omega
  · dsimp only
    rw [← Prod.mk.eta (p := combR (α, β)), combR_snd_val₁, hm1, hm2]
    have hsub : min α.val₁ β.val₀ ≤ (combR (α, β)).1.val₁ := hm1 ▸ min_le_left _ _
    omega

/-- Inversion relation $R_{m,l} \circ R_{l,m} = \mathrm{id}$ as a function equality on
$B_l \times B_m$. -/
theorem combR_comp_combR (l m : ℕ) :
    (combR (l := m) (m := l)) ∘ (combR (l := l) (m := m)) = id := funext combR_combR

/-- Inversion relation $R_{m,l}(R_{l,m}(x, y)) = (x, y)$ for the affine combinatorial
$R$-matrix. -/
@[simp, grind =] theorem affCombR_affCombR {l m : ℕ} (p : AffCrystal l × AffCrystal m) :
    affCombR (affCombR p) = p := by
  rcases p with ⟨x, y⟩
  have hcomb : combR (combR (x.elem, y.elem)) = (x.elem, y.elem) := combR_combR (x.elem, y.elem)
  refine Prod.ext (AffCrystal.ext ?_ ?_) (AffCrystal.ext ?_ ?_)
  · exact congr_arg Prod.fst hcomb
  · rw [← Prod.mk.eta (p := affCombR (x, y)), affCombR_fst_exp]
    simp only [affCombR_snd_exp, affCombR_fst_elem, affCombR_snd_elem, energyH_combR]; omega
  · exact congr_arg Prod.snd hcomb
  · rw [← Prod.mk.eta (p := affCombR (x, y)), affCombR_snd_exp]
    simp only [affCombR_fst_exp, affCombR_fst_elem, affCombR_snd_elem, energyH_combR]; omega

/-- Inversion relation $R_{m,l} \circ R_{l,m} = \mathrm{id}$ on
$\mathrm{Aff}(B_l) \times \mathrm{Aff}(B_m)$. -/
theorem affCombR_comp_affCombR (l m : ℕ) :
    (affCombR (l := m) (m := l)) ∘ (affCombR (l := l) (m := m)) = id := funext affCombR_affCombR

/-- Lift a binary map $f : A \times B \to A' \times B'$ to act on the first two components of a
right-associated triple $A \times B \times C$. -/
def map12 {A B C A' B' : Type*} (f : A × B → A' × B') (t : A × B × C) : A' × B' × C :=
  ((f (t.1, t.2.1)).1, (f (t.1, t.2.1)).2, t.2.2)

/-- Definitional equality for `BoxBallSystem.map12`. -/
lemma map12_def {A B C A' B' : Type*} (f : A × B → A' × B') (t : A × B × C) :
    map12 f t = ((f (t.1, t.2.1)).1, (f (t.1, t.2.1)).2, t.2.2) := rfl

@[simp, grind =] lemma map12_apply {A B C A' B' : Type*} (f : A × B → A' × B')
    (x : A) (y : B) (z : C) : map12 f (x, y, z) = ((f (x, y)).1, (f (x, y)).2, z) := rfl

/-- Relation between `BoxBallSystem.map12` and `Prod.map f id` via `Equiv.prodAssoc`. -/
theorem map12_eq_prodAssoc {A B C A' B' : Type*} (f : A × B → A' × B') :
    map12 (C := C) f = Equiv.prodAssoc A' B' C ∘ Prod.map f id ∘ (Equiv.prodAssoc A B C).symm :=
  funext fun ⟨_, _, _⟩ ↦ rfl

section TropicalYBE

private def rFst (k l x y : ℤ) : ℤ := x + min (x + y) l - min (x + y) k
private def rSnd (k l x y : ℤ) : ℤ := y + min (x + y) k - min (x + y) l
private def hInt (k x y : ℤ) : ℤ := min (x + y) k - x

private lemma combR_fst_val₁_int {k l : ℕ} (α : CrystalElem k) (β : CrystalElem l) :
    ((combR (α, β)).1.val₁ : ℤ) = rFst k l α.val₁ β.val₁ := by
  have h1 := combR_fst_val₁_add_min α β
  have ha := α.sum_eq
  have hb := β.sum_eq
  unfold rFst; omega

private lemma combR_snd_val₁_int {k l : ℕ} (α : CrystalElem k) (β : CrystalElem l) :
    ((combR (α, β)).2.val₁ : ℤ) = rSnd k l α.val₁ β.val₁ := by
  have h1 := combR_snd_val₁_add_min α β
  have ha := α.sum_eq
  have hb := β.sum_eq
  unfold rSnd; omega

private lemma energyH_int {k l : ℕ} (α : CrystalElem k) (β : CrystalElem l) :
    (energyH α β : ℤ) = hInt k α.val₁ β.val₁ := by
  have ha := α.sum_eq
  unfold energyH hInt; omega

private lemma min_four_swap (a b c d : ℤ) :
    min (min a b) (min c d) = min (min a c) (min b d) := by
  simp only [min_assoc]; rw [min_left_comm b c d]

private lemma rFst_add_rSnd (k l x y : ℤ) : rFst k l x y + rSnd k l x y = x + y := by
  unfold rFst rSnd; ring

private lemma min_add_rFst (k l x y : ℤ) : min (x + y) k + rFst k l x y = x + min (x + y) l := by
  unfold rFst; ring

private lemma hz'_aux (k l m x y z : ℤ) :
    min (rSnd k l x y + z) k + (rFst k l x y + rFst k m (rSnd k l x y) z) =
      x + y + min (rSnd k l x y + z) m := by
  calc min (rSnd k l x y + z) k + (rFst k l x y + rFst k m (rSnd k l x y) z)
      = rFst k l x y + (min (rSnd k l x y + z) k + rFst k m (rSnd k l x y) z) := by ring
    _ = rFst k l x y + (rSnd k l x y + min (rSnd k l x y + z) m) := by rw [min_add_rFst]
    _ = x + y + min (rSnd k l x y + z) m := by rw [← add_assoc, rFst_add_rSnd]

private lemma min_lhs_sum (k l m x y z : ℤ) :
    min (y + z) l + min (x + rFst l m y z) k =
      min (min (x + 2 * y + z) (x + y + m)) (min (k + y + z) (k + l)) := by
  calc min (y + z) l + min (x + rFst l m y z) k
      = min (x + (min (y + z) l + rFst l m y z)) (k + min (y + z) l) := by
        rw [add_min]; congr 1 <;> ring
    _ = min (x + (y + min (y + z) m)) (k + min (y + z) l) := by rw [min_add_rFst]
    _ = min (min (x + y + (y + z)) (x + y + m)) (min (k + (y + z)) (k + l)) := by
        rw [add_min, add_min, add_min]; congr 1; congr 1 <;> ring
    _ = min (min (x + 2 * y + z) (x + y + m)) (min (k + y + z) (k + l)) := by
        congr 1 <;> congr 1 <;> ring

private lemma min_rhs_sum (k l m x y z : ℤ) :
    min (rSnd k l x y + z) k + min (rFst k l x y + rFst k m (rSnd k l x y) z) l =
      min (min (x + 2 * y + z) (x + y + m)) (min (k + y + z) (k + l)) := by
  let x' := rSnd k l x y
  let y' := rFst k l x y
  let z' := rFst k m x' z
  have hx' : x' + z = y + z + min (x + y) k - min (x + y) l := by unfold x' rSnd; ring
  calc min (x' + z) k + min (y' + z') l
      = min (min (x' + z) k + (y' + z')) (min (x' + z) k + l) := add_min _ _ _
    _ = min (x + y + min (x' + z) m) (l + min (x' + z) k) := by
        rw [hz'_aux]; congr 1; ring
    _ = min (min (x + y + (x' + z)) (x + y + m)) (min (l + (x' + z)) (l + k)) := by
        rw [add_min, add_min]
    _ = min (min (x + y + (x' + z)) (l + (x' + z))) (min (x + y + m) (k + l)) := by
        rw [add_comm l k]; exact min_four_swap _ _ _ _
    _ = min (min (x + y) l + (x' + z)) (min (x + y + m) (k + l)) := by rw [min_add]
    _ = min (y + z + min (x + y) k) (min (x + y + m) (k + l)) := by rw [hx']; congr 1; ring
    _ = min (min (y + z + (x + y)) (y + z + k)) (min (x + y + m) (k + l)) := by rw [add_min]
    _ = min (min (x + 2 * y + z) (k + y + z)) (min (x + y + m) (k + l)) := by
        congr 1; congr 1 <;> ring
    _ = min (min (x + 2 * y + z) (x + y + m)) (min (k + y + z) (k + l)) := min_four_swap _ _ _ _

private lemma min_rhs_fst_aux (k l m x y z : ℤ) :
    (min (x + y) l - min (x + y) k) +
        (min (rSnd k l x y + z) k + min (rFst k l x y + rFst k m (rSnd k l x y) z) m) =
      min (min (x + 2 * y + z) (x + y + m)) (min (m + y + z) (m + l)) := by
  let x' := rSnd k l x y
  let y' := rFst k l x y
  let z' := rFst k m x' z
  let d := min (x + y) l - min (x + y) k
  have hstep :
      min (x' + z) k + min (y' + z') m =
        min (min (x + y + (x' + z)) (x + y + m)) (min (m + (x' + z)) (m + k)) := by
    calc min (x' + z) k + min (y' + z') m
        = min (min (x' + z) k + (y' + z')) (min (x' + z) k + m) := add_min _ _ _
      _ = min (x + y + min (x' + z) m) (m + min (x' + z) k) := by rw [hz'_aux]; congr 1; ring
      _ = min (min (x + y + (x' + z)) (x + y + m)) (min (m + (x' + z)) (m + k)) := by
          rw [add_min, add_min]
  have h1 : d + (x + y + (x' + z)) = x + 2 * y + z := by unfold d x' rSnd; ring
  have h2 : d + (x + y + m) = d + m + (x + y) := by ring
  have h3 : d + (m + (x' + z)) = m + y + z := by unfold d x' rSnd; ring
  have h4 : d + m + min (x + y) k = m + min (x + y) l := by unfold d; ring
  calc d + (min (x' + z) k + min (y' + z') m)
      = d + min (min (x + y + (x' + z)) (x + y + m)) (min (m + (x' + z)) (m + k)) := by
          rw [hstep]
    _ = min (min (x + 2 * y + z) (d + m + (x + y))) (min (m + y + z) (d + m + k)) := by
          rw [add_min, add_min, add_min, h1, h2, h3]; congr 1; congr 1; ring
    _ = min (min (x + 2 * y + z) (m + y + z)) (min (d + m + (x + y)) (d + m + k)) :=
          min_four_swap _ _ _ _
    _ = min (min (x + 2 * y + z) (m + y + z)) (d + m + min (x + y) k) := by rw [add_min]
    _ = min (min (x + 2 * y + z) (m + y + z)) (min (x + y + m) (m + l)) := by
          rw [h4, add_min]; congr 1; congr 1; ring
    _ = min (min (x + 2 * y + z) (x + y + m)) (min (m + y + z) (m + l)) := min_four_swap _ _ _ _

private lemma tropical_ybe_fst (k l m x y z : ℤ) :
    rFst k m x (rFst l m y z) =
      rFst l m (rFst k l x y) (rFst k m (rSnd k l x y) z) := by
  have hl1 := min_lhs_sum k l m x y z
  have hl2 := min_lhs_sum m l m x y z
  have hr1 := min_rhs_sum k l m x y z
  have hr2 := min_rhs_fst_aux k l m x y z
  unfold rFst at hl1 hl2 hr1 hr2 ⊢
  omega

private lemma tropical_ybe_exp_fst (k l m x y z : ℤ) :
    hInt l y z + hInt k x (rFst l m y z) =
      hInt k (rSnd k l x y) z + hInt l (rFst k l x y) (rFst k m (rSnd k l x y) z) := by
  have hl := min_lhs_sum k l m x y z
  have hr := min_rhs_sum k l m x y z
  have hxy : rFst k l x y + rSnd k l x y = x + y := by unfold rFst rSnd; ring
  unfold hInt
  omega

end TropicalYBE

private lemma combR_yb_fst_and_exp_fst {k l m : ℕ}
    (α : CrystalElem k) (β : CrystalElem l) (γ : CrystalElem m) :
    (combR (α, (combR (β, γ)).1)).1 =
        (combR ((combR (α, β)).1, (combR ((combR (α, β)).2, γ)).1)).1 ∧
      energyH β γ + energyH α (combR (β, γ)).1 =
        energyH (combR (α, β)).2 γ +
          energyH (combR (α, β)).1 (combR ((combR (α, β)).2, γ)).1 := by
  have hf := tropical_ybe_fst k l m α.val₁ β.val₁ γ.val₁
  have he := tropical_ybe_exp_fst k l m α.val₁ β.val₁ γ.val₁
  have hfst : ((combR (α, (combR (β, γ)).1)).1.val₁ : ℤ) =
      ((combR ((combR (α, β)).1, (combR ((combR (α, β)).2, γ)).1)).1.val₁ : ℤ) := by
    simp only [combR_fst_val₁_int, combR_snd_val₁_int]; exact hf
  refine ⟨CrystalElem.ext_val₁ (Int.natCast_inj.mp hfst), Int.natCast_inj.mp ?_⟩
  simp only [Nat.cast_add, energyH_int, combR_fst_val₁_int, combR_snd_val₁_int]
  exact he

/-- Pointwise heterogeneous Yang--Baxter equation for the classical combinatorial $R$-matrix
for all capacities $k, l, m \in \mathbb{N}$. -/
theorem combR_yangBaxter_apply {k l m : ℕ}
    (α : CrystalElem k) (β : CrystalElem l) (γ : CrystalElem m) :
    Prod.map id combR (map12 combR (Prod.map id combR (α, β, γ))) =
      map12 combR (Prod.map id combR (map12 combR (α, β, γ))) := by
  have h1 := (combR_yb_fst_and_exp_fst α β γ).1
  have h3_raw := (combR_yb_fst_and_exp_fst γ β α).1
  have hlhs : (combR (γ, (combR (β, α)).1)).1 = (combR ((combR (α, β)).2, γ)).2 := by
    rw [combR_swap_fst α β, combR_swap_fst ((combR (α, β)).2) γ]
  have hrhs : (combR ((combR (γ, β)).1, (combR ((combR (γ, β)).2, α)).1)).1 =
      (combR ((combR (α, (combR (β, γ)).1)).2, (combR (β, γ)).2)).2 := by
    rw [combR_swap_fst β γ, combR_swap_snd β γ, combR_swap_fst α (combR (β, γ)).1,
      combR_swap_fst (combR (α, (combR (β, γ)).1)).2 (combR (β, γ)).2]
  have h3 : (combR ((combR (α, (combR (β, γ)).1)).2, (combR (β, γ)).2)).2 =
      (combR ((combR (α, β)).2, γ)).2 := hrhs.symm.trans (h3_raw.symm.trans hlhs)
  have hsumL : (combR (α, (combR (β, γ)).1)).1.val₁ +
      (combR ((combR (α, (combR (β, γ)).1)).2, (combR (β, γ)).2)).1.val₁ +
      (combR ((combR (α, (combR (β, γ)).1)).2, (combR (β, γ)).2)).2.val₁ =
      α.val₁ + β.val₁ + γ.val₁ := by
    have c1 := combR_val₁_add β γ; have c2 := combR_val₁_add α (combR (β, γ)).1
    have c3 := combR_val₁_add (combR (α, (combR (β, γ)).1)).2 (combR (β, γ)).2; omega
  have hsumR :
      (combR ((combR (α, β)).1, (combR ((combR (α, β)).2, γ)).1)).1.val₁ +
      (combR ((combR (α, β)).1, (combR ((combR (α, β)).2, γ)).1)).2.val₁ +
      (combR ((combR (α, β)).2, γ)).2.val₁ =
      α.val₁ + β.val₁ + γ.val₁ := by
    have c1 := combR_val₁_add α β; have c2 := combR_val₁_add (combR (α, β)).2 γ
    have c3 := combR_val₁_add (combR (α, β)).1 (combR ((combR (α, β)).2, γ)).1; omega
  simp only [Prod.map_apply, id_eq, map12_def]
  refine Prod.ext h1 (Prod.ext (CrystalElem.ext_val₁ ?_) h3)
  dsimp only; have h1v := congr_arg CrystalElem.val₁ h1; have h3v := congr_arg CrystalElem.val₁ h3
  omega

/-- Full heterogeneous Yang--Baxter equation for the classical combinatorial $R$-matrix for all
capacities $k, l, m \in \mathbb{N}$:
$(1 \otimes R_{k,l})(R_{k,m} \otimes 1)(1 \otimes R_{l,m}) =
(R_{l,m} \otimes 1)(1 \otimes R_{k,m})(R_{k,l} \otimes 1)$. -/
theorem combR_yangBaxter (k l m : ℕ) :
    (Prod.map id (combR (l := k) (m := l)) ∘
      map12 (combR (l := k) (m := m)) ∘
      Prod.map id (combR (l := l) (m := m))) =
    (map12 (combR (l := l) (m := m)) ∘
      Prod.map id (combR (l := k) (m := m)) ∘
      map12 (combR (l := k) (m := l))) :=
  funext fun ⟨α, β, γ⟩ ↦ combR_yangBaxter_apply α β γ

/-- Pointwise full heterogeneous affine Yang--Baxter equation (matching both crystal components
and all three spectral-parameter $\zeta$-exponents) for all capacities $k, l, m \in \mathbb{N}$. -/
theorem affCombR_yangBaxter_apply {k l m : ℕ}
    (x : AffCrystal k) (y : AffCrystal l) (z : AffCrystal m) :
    Prod.map id affCombR (map12 affCombR (Prod.map id affCombR (x, y, z))) =
      map12 affCombR (Prod.map id affCombR (map12 affCombR (x, y, z))) := by
  have hyb := combR_yangBaxter_apply x.elem y.elem z.elem
  have he1 := (combR_yb_fst_and_exp_fst x.elem y.elem z.elem).2
  have he2_raw := (combR_yb_fst_and_exp_fst z.elem.flip y.elem.flip x.elem.flip).2
  have hfl : energyH y.elem.flip x.elem.flip +
        energyH z.elem.flip (combR (y.elem.flip, x.elem.flip)).1 =
      energyH x.elem y.elem + energyH (combR (x.elem, y.elem)).2 z.elem := by
    rw [combR_flip_swap_fst x.elem y.elem]; simp only [energyH_flip]
  have hfr : energyH (combR (z.elem.flip, y.elem.flip)).2 x.elem.flip +
      energyH (combR (z.elem.flip, y.elem.flip)).1
        (combR ((combR (z.elem.flip, y.elem.flip)).2, x.elem.flip)).1 =
      energyH x.elem (combR (y.elem, z.elem)).1 +
        energyH (combR (x.elem, (combR (y.elem, z.elem)).1)).2 (combR (y.elem, z.elem)).2 := by
    rw [combR_flip_swap_fst y.elem z.elem, combR_flip_swap_snd y.elem z.elem,
      combR_flip_swap_fst x.elem (combR (y.elem, z.elem)).1]
    simp only [energyH_flip]
  have he2 : energyH (combR (x.elem, (combR (y.elem, z.elem)).1)).2 (combR (y.elem, z.elem)).2 +
      energyH x.elem (combR (y.elem, z.elem)).1 =
      energyH x.elem y.elem + energyH (combR (x.elem, y.elem)).2 z.elem := by omega
  simp only [Prod.map_apply, id_eq, map12_def] at hyb ⊢
  refine Prod.ext (AffCrystal.ext (congr_arg Prod.fst hyb) ?_)
    (Prod.ext (AffCrystal.ext (congr_arg (fun t ↦ t.2.1) hyb) ?_)
      (AffCrystal.ext (congr_arg (fun t ↦ t.2.2) hyb) ?_))
  · simp only [affCombR_def]; omega
  · simp only [affCombR_def]; omega
  · simp only [affCombR_def]; omega

/-- Full heterogeneous affine Yang--Baxter equation on
$\mathrm{Aff}(B_k) \times \mathrm{Aff}(B_l) \times \mathrm{Aff}(B_m)$ for all capacities
$k, l, m \in \mathbb{N}$:
$(1 \otimes R_{k,l})(R_{k,m} \otimes 1)(1 \otimes R_{l,m}) =
(R_{l,m} \otimes 1)(1 \otimes R_{k,m})(R_{k,l} \otimes 1)$. -/
theorem affCombR_yangBaxter (k l m : ℕ) :
    (Prod.map id (affCombR (l := k) (m := l)) ∘
      map12 (affCombR (l := k) (m := m)) ∘
      Prod.map id (affCombR (l := l) (m := m))) =
    (map12 (affCombR (l := l) (m := m)) ∘
      Prod.map id (affCombR (l := k) (m := m)) ∘
      map12 (affCombR (l := k) (m := l))) :=
  funext fun ⟨x, y, z⟩ ↦ affCombR_yangBaxter_apply x y z

/-- For homogeneous capacity $l = m$, `BoxBallSystem.combR` satisfies the set-theoretic braid
equation `YangBaxter.IsYBESolution`. -/
theorem isYBESolution_combR (l : ℕ) : YangBaxter.IsYBESolution (combR (l := l) (m := l)) := by
  rw [YangBaxter.isYBESolution_iff_forall]; intro α β γ
  have h := (combR_yangBaxter_apply α β γ).symm
  simpa only [YangBaxter.map12_apply, YangBaxter.map23_apply, map12_def, Prod.map_apply,
    id_eq] using h
/-- For homogeneous capacity $l = m$, `BoxBallSystem.combR` is an involutive set-theoretic
Yang--Baxter solution `YangBaxter.IsInvolutiveYBESolution`. -/
theorem isInvolutiveYBESolution_combR (l : ℕ) :
    YangBaxter.IsInvolutiveYBESolution (combR (l := l) (m := l)) :=
  (YangBaxter.isInvolutiveYBESolution_iff _).mpr ⟨isYBESolution_combR l, combR_combR⟩
/-- For homogeneous capacity $l = m$, `Prod.swap ∘ combR` is a set-theoretic solution of the
quantum Yang--Baxter equation `YangBaxter.IsQYBESolution`. -/
theorem isQYBESolution_swap_comp_combR (l : ℕ) :
    YangBaxter.IsQYBESolution (Prod.swap ∘ combR (l := l) (m := l)) :=
  (YangBaxter.isYBESolution_iff_isQYBESolution_swap_comp _).mp (isYBESolution_combR l)
/-- For homogeneous capacity $l = m$, `Prod.swap ∘ combR` is unitary in the sense of
`YangBaxter.IsUnitary`. -/
theorem isUnitary_swap_comp_combR (l : ℕ) :
    YangBaxter.IsUnitary (Prod.swap ∘ combR (l := l) (m := l)) :=
  (YangBaxter.isUnitary_swap_comp_iff_involutive _).mpr combR_combR
/-- For homogeneous capacity $l = m$, `BoxBallSystem.affCombR` satisfies the set-theoretic braid
equation `YangBaxter.IsYBESolution`. -/
theorem isYBESolution_affCombR (l : ℕ) :
    YangBaxter.IsYBESolution (affCombR (l := l) (m := l)) := by
  rw [YangBaxter.isYBESolution_iff_forall]; intro x y z
  have h := (affCombR_yangBaxter_apply x y z).symm
  simpa only [YangBaxter.map12_apply, YangBaxter.map23_apply, map12_def, Prod.map_apply,
    id_eq] using h
/-- For homogeneous capacity $l = m$, `BoxBallSystem.affCombR` is an involutive set-theoretic
Yang--Baxter solution `YangBaxter.IsInvolutiveYBESolution`. -/
theorem isInvolutiveYBESolution_affCombR (l : ℕ) :
    YangBaxter.IsInvolutiveYBESolution (affCombR (l := l) (m := l)) :=
  (YangBaxter.isInvolutiveYBESolution_iff _).mpr ⟨isYBESolution_affCombR l, affCombR_affCombR⟩
/-- For homogeneous capacity $l = m$, `Prod.swap ∘ affCombR` is a set-theoretic solution of the
quantum Yang--Baxter equation `YangBaxter.IsQYBESolution`. -/
theorem isQYBESolution_swap_comp_affCombR (l : ℕ) :
    YangBaxter.IsQYBESolution (Prod.swap ∘ affCombR (l := l) (m := l)) :=
  (YangBaxter.isYBESolution_iff_isQYBESolution_swap_comp _).mp (isYBESolution_affCombR l)
/-- For homogeneous capacity $l = m$, `Prod.swap ∘ affCombR` is unitary in the sense of
`YangBaxter.IsUnitary`. -/
theorem isUnitary_swap_comp_affCombR (l : ℕ) :
    YangBaxter.IsUnitary (Prod.swap ∘ affCombR (l := l) (m := l)) :=
  (YangBaxter.isUnitary_swap_comp_iff_involutive _).mpr affCombR_affCombR

/-! ### 4. Single-Site ($m = 1$) Vertex Carrier Transfer Rule -/

/-- Single-site carrier vertex update rule for a capacity-$l$ carrier: given west carrier load
$c \in \mathrm{Fin}\,(l + 1)$ and north vertical occupancy $b \in \mathrm{Bool}$, returns the
east carrier load and south vertical occupancy $(c', b')$:
- empty site (`false`) and loaded carrier (`0 < c`): unloads one ball $(c - 1, \mathrm{true})$;
- empty site (`false`) and empty carrier (`c = 0`): passes unchanged $(0, \mathrm{false})$;
- occupied site (`true`) and non-full carrier (`c < l`):
  picks up one ball $(c + 1, \mathrm{false})$;
- occupied site (`true`) and full carrier (`c = l`): passes unchanged $(l, \mathrm{true})$. -/
def carrierStep (l : ℕ) (c : Fin (l + 1)) (b : Bool) : Fin (l + 1) × Bool :=
  if b then
    if h : c.val < l then (⟨c.val + 1, Nat.succ_lt_succ h⟩, false)
    else (c, true)
  else
    if _h : 0 < c.val then (⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le c.val 1) c.isLt⟩, true)
    else (c, false)

/-- Definitional equality for `BoxBallSystem.carrierStep`. -/
lemma carrierStep_def (l : ℕ) (c : Fin (l + 1)) (b : Bool) :
    carrierStep l c b =
      if b then (if h : c.val < l then (⟨c.val + 1, Nat.succ_lt_succ h⟩, false) else (c, true))
      else (if _h : 0 < c.val then
        (⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le c.val 1) c.isLt⟩, true) else (c, false)) := rfl
/-- Vertex rule for an empty north link (`false`) and a loaded carrier (`0 < c.val`). -/
theorem carrierStep_false_of_pos {l : ℕ} {c : Fin (l + 1)} (hc : 0 < c.val) :
    carrierStep l c false =
      (⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le c.val 1) c.isLt⟩, true) := by
  simp [carrierStep_def, hc]
/-- Vertex rule for an empty north link (`false`) and an empty carrier (`c = 0`). -/
@[simp, grind =] theorem carrierStep_false_zero (l : ℕ) :
    carrierStep l 0 false = (0, false) := by simp [carrierStep_def]
/-- Vertex rule for an occupied north link (`true`) and a non-full carrier (`c.val < l`). -/
theorem carrierStep_true_of_lt {l : ℕ} {c : Fin (l + 1)} (hc : c.val < l) :
    carrierStep l c true = (⟨c.val + 1, Nat.succ_lt_succ hc⟩, false) := by
  simp [carrierStep_def, hc]
/-- Vertex rule for an occupied north link (`true`) and a full carrier (`c = Fin.last l`). -/
@[simp, grind =] theorem carrierStep_true_last (l : ℕ) :
    carrierStep l (Fin.last l) true = (Fin.last l, true) := by simp [carrierStep_def]

/-- Exact identification of the $m = 1$ combinatorial $R$-matrix $R_{l,1}$ with
`BoxBallSystem.carrierStep`. -/
theorem combR_one_eq_carrierStep {l : ℕ} (α : CrystalElem l) (β : CrystalElem 1) :
    (CrystalElem.equivFin l (combR (α, β)).2, CrystalElem.boolEquiv (combR (α, β)).1) =
      carrierStep l (CrystalElem.equivFin l α) (CrystalElem.boolEquiv β) := by
  have ha := α.sum_eq; have hb := β.sum_eq
  rcases hβ : CrystalElem.boolEquiv β with _ | _
  · have hb1 : β.val₁ = 0 := (CrystalElem.boolEquiv_eq_false_iff β).mp hβ
    have hb0 : β.val₀ = 1 := by omega
    by_cases hc : 0 < α.val₁
    · have hmin1 : min α.val₁ β.val₀ = 1 := by omega
      have hmin0 : min α.val₀ β.val₁ = 0 := by omega
      rw [carrierStep_false_of_pos (c := CrystalElem.equivFin l α) hc]
      refine Prod.ext (Fin.ext (by simp [hmin1, hmin0])) (by simp [hb1, hmin1])
    · have ha1 : α.val₁ = 0 := by omega
      have hα0 : CrystalElem.equivFin l α = 0 := Fin.ext ha1
      have hmin1 : min α.val₁ β.val₀ = 0 := by omega
      have hmin0 : min α.val₀ β.val₁ = 0 := by omega
      rw [hα0, carrierStep_false_zero]
      refine Prod.ext (Fin.ext (by simp [ha1, hmin0])) (by simp [hb1, hmin1])
  · have hb1 : β.val₁ = 1 := (CrystalElem.boolEquiv_eq_true_iff β).mp hβ
    have hb0 : β.val₀ = 0 := by omega
    by_cases hc : α.val₁ < l
    · have hmin1 : min α.val₁ β.val₀ = 0 := by omega
      have hmin0 : min α.val₀ β.val₁ = 1 := by omega
      rw [carrierStep_true_of_lt (c := CrystalElem.equivFin l α) hc]
      refine Prod.ext (Fin.ext (by simp [hmin1, hmin0]))
        (by simp [hb1, hmin1, (by omega : min α.val₀ 1 = 1)])
    · have ha1 : α.val₁ = l := by omega
      have ha0 : α.val₀ = 0 := by omega
      have hαl : CrystalElem.equivFin l α = Fin.last l := Fin.ext ha1
      have hmin1 : min α.val₁ β.val₀ = 0 := by omega
      rw [hαl, carrierStep_true_last]
      refine Prod.ext (Fin.ext (by simp [ha0, ha1, (by omega : min l β.val₀ = 0)]))
        (by simp [hb1, hmin1, ha0])

/-- Coordinatewise form of `BoxBallSystem.combR_one_eq_carrierStep` starting from
`(c, b) : Fin (l + 1) × Bool`. -/
theorem carrierStep_eq_combR_one (l : ℕ) (c : Fin (l + 1)) (b : Bool) :
    carrierStep l c b =
      let r := combR ((CrystalElem.equivFin l).symm c, CrystalElem.boolEquiv.symm b)
      (CrystalElem.equivFin l r.2, CrystalElem.boolEquiv r.1) := by
  have h := combR_one_eq_carrierStep ((CrystalElem.equivFin l).symm c)
    (CrystalElem.boolEquiv.symm b)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- Charge (ball) conservation at a single vertex: $n^c_E + n^b_S = n^c_W + n^b_N$. -/
theorem carrierStep_charge_conservation (l : ℕ) (c : Fin (l + 1)) (b : Bool) :
    (carrierStep l c b).1.val + (carrierStep l c b).2.toNat = c.val + b.toNat := by
  cases b
  · by_cases hc : 0 < c.val
    · simp only [carrierStep_false_of_pos hc, Bool.toNat_true, Bool.toNat_false]; omega
    · have hc0 : c = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hc0; simp
  · by_cases hc : c.val < l
    · simp only [carrierStep_true_of_lt hc, Bool.toNat_true, Bool.toNat_false]
    · have hcl : c = Fin.last l := Fin.ext (by simp; have := c.isLt; omega); subst hcl; simp

/-- The single-site vertex transfer map `(c, b) ↦ carrierStep l c b` is an involution on
`Fin (l + 1) × Bool`. -/
theorem carrierStep_involution (l : ℕ) :
    Function.Involutive (fun p : Fin (l + 1) × Bool ↦ carrierStep l p.1 p.2) := by
  rintro ⟨c, b⟩; dsimp only
  cases b
  · by_cases hc : 0 < c.val
    · have hlt : c.val - 1 < l := by have := c.isLt; omega
      rw [carrierStep_false_of_pos hc,
        carrierStep_true_of_lt (c := ⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le c.val 1) c.isLt⟩) hlt]
      exact Prod.ext (Fin.ext (by simp; omega)) rfl
    · have hc0 : c = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hc0; simp
  · by_cases hc : c.val < l
    · have hpos : 0 < c.val + 1 := Nat.succ_pos c.val
      rw [carrierStep_true_of_lt hc,
        carrierStep_false_of_pos (c := ⟨c.val + 1, Nat.succ_lt_succ hc⟩) hpos]
      exact Prod.ext (Fin.ext (by simp)) rfl
    · have hcl : c = Fin.last l := Fin.ext (by simp; have := c.isLt; omega); subst hcl; simp

/-- Explicit formula for the east carrier load `(carrierStep l c false).1.val = c.val - 1`. -/
theorem carrierStep_false_fst_val (l : ℕ) (c : Fin (l + 1)) :
    (carrierStep l c false).1.val = c.val - 1 := by
  by_cases hc : 0 < c.val
  · simp [carrierStep_false_of_pos hc]
  · have hc0 : c = 0 := Fin.ext (by rw [Fin.val_zero]; omega); subst hc0; simp

/-- Explicit formula for the east carrier load
`(carrierStep l c true).1.val = min l (c.val + 1)`. -/
theorem carrierStep_true_fst_val (l : ℕ) (c : Fin (l + 1)) :
    (carrierStep l c true).1.val = min l (c.val + 1) := by
  by_cases hc : c.val < l
  · simp only [carrierStep_true_of_lt hc]; omega
  · have hcl : c = Fin.last l := Fin.ext (by simp; have := c.isLt; omega); subst hcl; simp

/-- Monotonicity of the east carrier load with respect to the west carrier load for fixed input
site occupancy $b \in \mathrm{Bool}$. -/
theorem carrierStep_monotone_in_load {l : ℕ} {c₁ c₂ : Fin (l + 1)} (b : Bool) (h : c₁ ≤ c₂) :
    (carrierStep l c₁ b).1 ≤ (carrierStep l c₂ b).1 := by
  change (carrierStep l c₁ b).1.val ≤ (carrierStep l c₂ b).1.val
  have hv : c₁.val ≤ c₂.val := h
  cases b
  · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]; omega
  · rw [carrierStep_true_fst_val, carrierStep_true_fst_val]; omega

end BoxBallSystem

end Papers.arxiv_2201_13126
