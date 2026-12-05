module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.BoundaryParams
public import Papers.arxiv_2211_02844.Operators

/-!
# Ordered Shock Configurations, Bernoulli Shock Measures, and Shock Jump Rates

Finite-lattice ordered shock configurations `ShockConfig L N`, nearest-neighbor exclusion shifts,
Bernoulli shock product measures (`Def:shockmeas`), steady-state bulk currents, shock jump rates
`d_i^ℓ`, `d_i^r` (`Cor:shockjumprates` `\eref{vi}`–`\eref{wi}`), drift velocities `v_i`, diffusion
coefficients `D_i`, and microscopic shock stability (`arXiv:2211.02844v1`, Sections 2.4–2.5).

## Main declarations

- **Ordered shock configurations**: `Papers.arxiv_2211_02844.ShockConfig`,
  `Papers.arxiv_2211_02844.shockConfigSubtypeEquiv`,
  `Papers.arxiv_2211_02844.shockConfig_strictMono`,
  `Papers.arxiv_2211_02844.shockConfig_injective`,
  `Papers.arxiv_2211_02844.shockConfig_val_bounds`,
  `Papers.arxiv_2211_02844.nonempty_shockConfig_iff`,
  `Papers.arxiv_2211_02844.nontrivial_shockConfig_of_lt`,
  `Papers.arxiv_2211_02844.shockConfigOneEquiv`,
  `Papers.arxiv_2211_02844.CanHopLeft`, `Papers.arxiv_2211_02844.CanHopRight`,
  `Papers.arxiv_2211_02844.hopLeft`, `Papers.arxiv_2211_02844.hopRight`,
  `Papers.arxiv_2211_02844.hopRight_hopLeft`, `Papers.arxiv_2211_02844.hopLeft_hopRight`.
- **Bernoulli shock measures**: `Papers.arxiv_2211_02844.bernoulliMarginal`,
  `Papers.arxiv_2211_02844.isProbDist_bernoulliMarginal`,
  `Papers.arxiv_2211_02844.shockGapIndex`,
  `Papers.arxiv_2211_02844.shockGapIndex_at_shock`,
  `Papers.arxiv_2211_02844.shockGapIndex_lt_first`,
  `Papers.arxiv_2211_02844.shockGapIndex_between`,
  `Papers.arxiv_2211_02844.shockGapIndex_gt_last`,
  `Papers.arxiv_2211_02844.shockSiteDensity`,
  `Papers.arxiv_2211_02844.shockSiteDensity_at_shock`,
  `Papers.arxiv_2211_02844.shockSiteDensity_of_forall_ne`,
  `Papers.arxiv_2211_02844.shockSiteDensity_lt_first`,
  `Papers.arxiv_2211_02844.shockSiteDensity_gt_last`,
  `Papers.arxiv_2211_02844.shockMeasureVec`,
  `Papers.arxiv_2211_02844.isProbDist_shockMeasureVec`,
  `Papers.arxiv_2211_02844.shockSiteDensity_hopLeft`,
  `Papers.arxiv_2211_02844.shockSiteDensity_hopRight`,
  `Papers.arxiv_2211_02844.shockMeasureVec_of_eq_len`.
- **Currents, jump rates, and stability**: `Papers.arxiv_2211_02844.asepCurrent`,
  `Papers.arxiv_2211_02844.sum_ketProd_mul_instCurrBulk`,
  `Papers.arxiv_2211_02844.shockJumpLeft`, `Papers.arxiv_2211_02844.shockJumpRight`,
  `Papers.arxiv_2211_02844.shockVelocity`, `Papers.arxiv_2211_02844.shockDiffCoeff`,
  `Papers.arxiv_2211_02844.shockAsym`, `Papers.arxiv_2211_02844.shockFugacityStar`,
  `Papers.arxiv_2211_02844.shockDensityStar`,
  `Papers.arxiv_2211_02844.fugacity_shockDensityStar`,
  `Papers.arxiv_2211_02844.IsShockStableStep`, `Papers.arxiv_2211_02844.IsShockStable`,
  `Papers.arxiv_2211_02844.isShockStableStep_shockDensityStar`,
  `Papers.arxiv_2211_02844.fugacity_last_of_isShockStable`,
  `Papers.arxiv_2211_02844.shockJumpLeft_eq_ell_ratio`,
  `Papers.arxiv_2211_02844.shockJumpLeft_eq_r_ratio`,
  `Papers.arxiv_2211_02844.shockJumpLeft_eq_linear`,
  `Papers.arxiv_2211_02844.shockJumpLeft_sub_ell`,
  `Papers.arxiv_2211_02844.shockJumpRight_eq_ell_ratio`,
  `Papers.arxiv_2211_02844.shockJumpRight_eq_r_ratio`,
  `Papers.arxiv_2211_02844.shockJumpRight_eq_linear`,
  `Papers.arxiv_2211_02844.shockJumpRight_sub_r`,
  `Papers.arxiv_2211_02844.shockJumpRight_mul_shockJumpLeft`,
  `Papers.arxiv_2211_02844.shockVelocity_eq`,
  `Papers.arxiv_2211_02844.shockVelocity_gt_succ`.

## Source correspondence

`main.tex`:
- `\label{Def:shockmeas}`, `\label{shockmeas}`–`\label{shockmeasvec}` (ll. 1008–1051):
  `Papers.arxiv_2211_02844.ShockConfig`, `Papers.arxiv_2211_02844.bernoulliMarginal`,
  `Papers.arxiv_2211_02844.shockGapIndex`, `Papers.arxiv_2211_02844.shockSiteDensity`,
  `Papers.arxiv_2211_02844.shockMeasureVec`.
- `\label{ASEPcurrent}`–`\label{Nshockcond}` (ll. 1059–1132):
  `Papers.arxiv_2211_02844.asepCurrent`,
  `Papers.arxiv_2211_02844.sum_ketProd_mul_instCurrBulk`,
  `Papers.arxiv_2211_02844.shockJumpLeft`, `Papers.arxiv_2211_02844.shockJumpRight`,
  `Papers.arxiv_2211_02844.shockVelocity`, `Papers.arxiv_2211_02844.shockDiffCoeff`,
  `Papers.arxiv_2211_02844.IsShockStableStep`, `Papers.arxiv_2211_02844.IsShockStable`,
  `Papers.arxiv_2211_02844.fugacity_last_of_isShockStable`,
  `Papers.arxiv_2211_02844.shockVelocity_gt_succ`.
- `\label{wil}`–`\label{wir}` (ll. 1181–1198): `Papers.arxiv_2211_02844.CanHopLeft`,
  `Papers.arxiv_2211_02844.CanHopRight`, `Papers.arxiv_2211_02844.hopLeft`,
  `Papers.arxiv_2211_02844.hopRight`.
- `\label{1shockcond}` (l. 1410): `Papers.arxiv_2211_02844.shockFugacityStar`,
  `Papers.arxiv_2211_02844.shockDensityStar`.
- `\label{Cor:shockjumprates}`, `\label{vi}`–`\label{wi}` (ll. 1887–1915):
  `Papers.arxiv_2211_02844.shockJumpLeft_eq_*`,
  `Papers.arxiv_2211_02844.shockJumpRight_eq_*`,
  `Papers.arxiv_2211_02844.shockJumpRight_mul_shockJumpLeft`.

## Formalization notes

None (see `Papers/arxiv_2211_02844/ShockProjection.lean` and `Papers/arxiv_2211_02844/README.md`
`## Formalization Notes` for `\label{epspi}`–`\label{epsmi}`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Finset Matrix ProbabilityTheory

/-! ### 1. Ordered shock configurations and nearest-neighbor shock hops -/

section ShockConfigurations

/-- Ordered `N`-shock configuration `0 ≤ x 0 < x 1 < ... < x (N - 1) < L` on a lattice of `L`
sites (`Def:shockmeas`). -/
@[ext]
structure ShockConfig (L N : ℕ) : Type where
  /-- Lattice site index of each shock particle `i : Fin N`. -/
  pos : Fin N → Fin L
  /-- Strict monotonicity (single-file exclusion) of shock positions. -/
  strictMono : StrictMono pos

/-- Equivalence between `Papers.arxiv_2211_02844.ShockConfig L N` and strictly monotone functions
`Fin N → Fin L`. -/
def shockConfigSubtypeEquiv (L N : ℕ) :
    ShockConfig L N ≃ { f : Fin N → Fin L // StrictMono f } where
  toFun x := ⟨x.pos, x.strictMono⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `Papers.arxiv_2211_02844.shockConfigSubtypeEquiv`. -/
@[simp] lemma shockConfigSubtypeEquiv_apply (L N : ℕ) (x : ShockConfig L N) :
    (shockConfigSubtypeEquiv L N x).1 = x.pos := rfl

/-- Inverse evaluation of `Papers.arxiv_2211_02844.shockConfigSubtypeEquiv`. -/
@[simp] lemma shockConfigSubtypeEquiv_symm_apply (L N : ℕ)
    (p : { f : Fin N → Fin L // StrictMono f }) :
    ((shockConfigSubtypeEquiv L N).symm p).pos = p.1 := rfl

/-- Decidable equality on `Papers.arxiv_2211_02844.ShockConfig L N`. -/
instance instDecidableEqShockConfig (L N : ℕ) : DecidableEq (ShockConfig L N) :=
  fun x y ↦ decidable_of_iff (x.pos = y.pos)
    (by constructor <;> intro h <;> [ext i; subst h] <;> simp_all)

/-- Finite cardinality structure on `Papers.arxiv_2211_02844.ShockConfig L N`. -/
noncomputable instance instFintypeShockConfig (L N : ℕ) : Fintype (ShockConfig L N) :=
  Fintype.ofEquiv { f : Fin N → Fin L // StrictMono f } (shockConfigSubtypeEquiv L N).symm

/-- Strict monotonicity of `x.pos` for any `x : Papers.arxiv_2211_02844.ShockConfig L N`. -/
theorem shockConfig_strictMono {L N : ℕ} (x : ShockConfig L N) : StrictMono x.pos :=
  x.strictMono

/-- Injectivity of `x.pos` for any `x : Papers.arxiv_2211_02844.ShockConfig L N`. -/
theorem shockConfig_injective {L N : ℕ} (x : ShockConfig L N) : Function.Injective x.pos :=
  x.strictMono.injective

/-- Lower-and-upper index bound `(x.pos i).val` relative to `i.val` and `N`, `L`. -/
theorem shockConfig_val_bounds {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    i.val ≤ (x.pos i).val ∧ (x.pos i).val + (N - 1 - i.val) < L := by
  have hstep : ∀ d : ℕ, ∀ a : Fin N, ∀ ha : a.val + d < N,
      (x.pos a).val + d ≤ (x.pos ⟨a.val + d, ha⟩).val := by
    intro d; induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have hlt : (x.pos ⟨a.val + d, by omega⟩).val < (x.pos ⟨a.val + (d + 1), ha⟩).val :=
        x.strictMono (show (⟨a.val + d, by omega⟩ : Fin N) < ⟨a.val + (d + 1), ha⟩ from
          by simp [Fin.lt_def])
      have := ih a (by omega); omega
  have hlow : ∀ n : ℕ, ∀ hn : n < N, n ≤ (x.pos ⟨n, hn⟩).val := by
    intro n; induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : (x.pos ⟨m, by omega⟩).val < (x.pos ⟨m + 1, hm⟩).val :=
        x.strictMono (Nat.lt_succ_self m)
      have := ih (by omega); omega
  have htop := hstep (N - 1 - i.val) i (by omega)
  have hltL : (x.pos ⟨i.val + (N - 1 - i.val), by omega⟩).val < L := (x.pos _).isLt
  exact ⟨hlow i.val i.isLt, by omega⟩

/-- Nonemptiness characterization `Nonempty (ShockConfig L N) ↔ N ≤ L`. -/
theorem nonempty_shockConfig_iff (L N : ℕ) : Nonempty (ShockConfig L N) ↔ N ≤ L := by
  constructor
  · rintro ⟨x⟩; rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact Nat.zero_le L
    · have hb := (shockConfig_val_bounds x ⟨N - 1, by omega⟩).1
      have hlt : (x.pos ⟨N - 1, by omega⟩).val < L := (x.pos _).isLt
      dsimp at hb; omega
  · exact fun hNL ↦ ⟨⟨Fin.castLE hNL, fun _ _ hab ↦ hab⟩⟩

/-- Unique empty configuration when `N = 0`. -/
instance instUniqueShockConfigZero (L : ℕ) : Unique (ShockConfig L 0) where
  default := ⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a⟩
  uniq x := by ext i; exact Fin.elim0 i

/-- When `N = L`, `ShockConfig L L` has a unique configuration `i ↦ i`. -/
instance instUniqueShockConfigSelf (L : ℕ) : Unique (ShockConfig L L) where
  default := ⟨id, fun _ _ h ↦ h⟩
  uniq x := by
    ext i; have h1 := (shockConfig_val_bounds x i).1; have h2 := (shockConfig_val_bounds x i).2
    dsimp at h1 h2 ⊢; omega

/-- Nontriviality of `ShockConfig L N` whenever `1 ≤ N` and `N < L`. -/
theorem nontrivial_shockConfig_of_lt {L N : ℕ} (hN : 1 ≤ N) (hNL : N < L) :
    Nontrivial (ShockConfig L N) := by
  let x₀ : ShockConfig L N := ⟨Fin.castLE hNL.le, fun _ _ hab ↦ hab⟩
  let x₁ : ShockConfig L N :=
    ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun _ _ hab ↦ Nat.add_lt_add_right hab 1⟩
  refine ⟨⟨x₀, x₁, fun h ↦ ?_⟩⟩
  have hv := congrArg Fin.val (congr_fun (congrArg ShockConfig.pos h) ⟨0, hN⟩)
  dsimp [x₀, x₁] at hv; omega

/-- Equivalence `ShockConfig L 1 ≃ Fin L` for a single shock. -/
def shockConfigOneEquiv (L : ℕ) : ShockConfig L 1 ≃ Fin L where
  toFun x := x.pos 0
  invFun k := ⟨fun _ ↦ k, fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _)⟩
  left_inv x := by ext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- Evaluation of `Papers.arxiv_2211_02844.shockConfigOneEquiv`. -/
@[simp] lemma shockConfigOneEquiv_apply (L : ℕ) (x : ShockConfig L 1) :
    shockConfigOneEquiv L x = x.pos 0 := rfl

/-- Inverse evaluation of `Papers.arxiv_2211_02844.shockConfigOneEquiv`. -/
@[simp] lemma shockConfigOneEquiv_symm_apply (L : ℕ) (k : Fin L) (i : Fin 1) :
    ((shockConfigOneEquiv L).symm k).pos i = k := rfl

/-- Left-hop admissibility for shock `i` in `x : ShockConfig L N` (`\eref{wil}`). -/
def CanHopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N) : Prop :=
  0 < (x.pos i).val ∧ ∀ h : 0 < i.val, (x.pos ⟨i.val - 1, by omega⟩).val + 1 < (x.pos i).val

/-- Decidability of `Papers.arxiv_2211_02844.CanHopLeft`. -/
instance instDecidableCanHopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    Decidable (CanHopLeft x i) :=
  inferInstanceAs (Decidable (0 < (x.pos i).val ∧
    ∀ h : 0 < i.val, (x.pos ⟨i.val - 1, by omega⟩).val + 1 < (x.pos i).val))

/-- Right-hop admissibility for shock `i` in `x : ShockConfig L N` (`\eref{wir}`). -/
def CanHopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N) : Prop :=
  (x.pos i).val + 1 < L ∧ ∀ h : i.val + 1 < N, (x.pos i).val + 1 < (x.pos ⟨i.val + 1, h⟩).val

/-- Decidability of `Papers.arxiv_2211_02844.CanHopRight`. -/
instance instDecidableCanHopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    Decidable (CanHopRight x i) :=
  inferInstanceAs (Decidable ((x.pos i).val + 1 < L ∧
    ∀ h : i.val + 1 < N, (x.pos i).val + 1 < (x.pos ⟨i.val + 1, h⟩).val))

/-- Shifted shock configuration `x^{i-}` obtained by moving shock `i` one site left. -/
def hopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopLeft x i) :
    ShockConfig L N where
  pos j := if j = i then ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ else x.pos j
  strictMono a b hab := by
    dsimp; split_ifs with ha hb1 hb2
    · subst ha; exact absurd hb1.symm hab.ne
    · subst ha; have hlt : (x.pos a).val < (x.pos b).val := x.strictMono hab
      change (x.pos a).val - 1 < (x.pos b).val; omega
    · subst hb2
      have hprev := h.2 (by have : a.val < b.val := hab; omega)
      have hxle := x.strictMono.monotone (show a ≤ ⟨b.val - 1, by omega⟩ from
        by change a.val ≤ b.val - 1; have : a.val < b.val := hab; omega)
      change (x.pos a).val < (x.pos b).val - 1; omega
    · exact x.strictMono hab

/-- Shifted shock configuration `x^{i+}` obtained by moving shock `i` one site right. -/
def hopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopRight x i) :
    ShockConfig L N where
  pos j := if j = i then ⟨(x.pos i).val + 1, h.1⟩ else x.pos j
  strictMono a b hab := by
    dsimp; split_ifs with ha hb1 hb2
    · subst ha; exact absurd hb1.symm hab.ne
    · subst ha
      have hiN : a.val + 1 < N := by have : a.val < b.val := hab; omega
      have hnext := h.2 hiN
      have hxle := x.strictMono.monotone (show ⟨a.val + 1, hiN⟩ ≤ b from
        by change a.val + 1 ≤ b.val; have : a.val < b.val := hab; omega)
      change (x.pos a).val + 1 < (x.pos b).val; omega
    · subst hb2; have hlt : (x.pos a).val < (x.pos b).val := x.strictMono hab
      change (x.pos a).val < (x.pos b).val + 1; omega
    · exact x.strictMono hab

/-- Position of the hopping shock `i` under `Papers.arxiv_2211_02844.hopLeft`. -/
@[simp] lemma hopLeft_pos_self {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopLeft x i) :
    (hopLeft x i h).pos i = ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ := by
  simp [hopLeft]

/-- Unmoved shock positions `j ≠ i` under `Papers.arxiv_2211_02844.hopLeft`. -/
@[simp] lemma hopLeft_pos_ne {L N : ℕ} (x : ShockConfig L N) {i j : Fin N} (h : CanHopLeft x i)
    (hji : j ≠ i) : (hopLeft x i h).pos j = x.pos j := by simp [hopLeft, hji]

/-- Position of the hopping shock `i` under `Papers.arxiv_2211_02844.hopRight`. -/
@[simp] lemma hopRight_pos_self {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopRight x i) :
    (hopRight x i h).pos i = ⟨(x.pos i).val + 1, h.1⟩ := by simp [hopRight]

/-- Unmoved shock positions `j ≠ i` under `Papers.arxiv_2211_02844.hopRight`. -/
@[simp] lemma hopRight_pos_ne {L N : ℕ} (x : ShockConfig L N) {i j : Fin N} (h : CanHopRight x i)
    (hji : j ≠ i) : (hopRight x i h).pos j = x.pos j := by simp [hopRight, hji]

/-- Any valid left hop produces a configuration strictly different from `x`. -/
theorem hopLeft_ne_self {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopLeft x i) :
    hopLeft x i h ≠ x := by
  intro heq; have hv := congrArg Fin.val (congr_fun (congrArg ShockConfig.pos heq) i)
  rw [hopLeft_pos_self] at hv; have := h.1; dsimp at hv; omega

/-- Any valid right hop produces a configuration strictly different from `x`. -/
theorem hopRight_ne_self {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopRight x i) :
    hopRight x i h ≠ x := by
  intro heq; have hv := congrArg Fin.val (congr_fun (congrArg ShockConfig.pos heq) i)
  rw [hopRight_pos_self] at hv; dsimp at hv; omega

/-- After a left hop by shock `i`, a right hop by shock `i` is admissible. -/
theorem canHopRight_hopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopLeft x i) :
    CanHopRight (hopLeft x i h) i := by
  refine ⟨?_, fun hiN ↦ ?_⟩
  · rw [hopLeft_pos_self]; dsimp; have := h.1; have := (x.pos i).isLt; omega
  · rw [hopLeft_pos_self, hopLeft_pos_ne x h (Fin.ext_iff.ne.mpr (by dsimp; omega))]
    have hlt := x.strictMono (show i < ⟨i.val + 1, hiN⟩ from by simp [Fin.lt_def])
    have := h.1; dsimp; omega

/-- After a right hop by shock `i`, a left hop by shock `i` is admissible. -/
theorem canHopLeft_hopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopRight x i) :
    CanHopLeft (hopRight x i h) i := by
  refine ⟨?_, fun hi0 ↦ ?_⟩
  · rw [hopRight_pos_self]; dsimp; omega
  · rw [hopRight_pos_self, hopRight_pos_ne x h (Fin.ext_iff.ne.mpr (by dsimp; omega))]
    have hlt := x.strictMono (show (⟨i.val - 1, by omega⟩ : Fin N) < i from
      by simp [Fin.lt_def]; omega)
    dsimp; omega

/-- Inverse property `hopRight (hopLeft x i h) i = x`. -/
@[simp] theorem hopRight_hopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopLeft x i) :
    hopRight (hopLeft x i h) i (canHopRight_hopLeft x i h) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp only [hopRight_pos_self, hopLeft_pos_self]
    have := h.1; exact (by omega : (x.pos j).val - 1 + 1 = (x.pos j).val)
  · rw [hopRight_pos_ne _ _ hj, hopLeft_pos_ne _ _ hj]

/-- Inverse property `hopLeft (hopRight x i h) i = x`. -/
@[simp] theorem hopLeft_hopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N) (h : CanHopRight x i) :
    hopLeft (hopRight x i h) i (canHopLeft_hopRight x i h) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp only [hopLeft_pos_self, hopRight_pos_self]
    exact (by omega : (x.pos j).val + 1 - 1 = (x.pos j).val)
  · rw [hopLeft_pos_ne _ _ hj, hopRight_pos_ne _ _ hj]

end ShockConfigurations

/-! ### 2. Bernoulli shock product measures (`Def:shockmeas`) -/

section BernoulliShockMeasures

/-- Two-dimensional Bernoulli marginal vector `|ρ⟩ = (1 - ρ, ρ)` on `Bool`
(`false ↦ 1 - ρ`, `true ↦ ρ`). -/
def bernoulliMarginal (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

/-- Definitional expansion of `Papers.arxiv_2211_02844.bernoulliMarginal`. -/
lemma bernoulliMarginal_def (ρ : ℝ) (b : Bool) :
    bernoulliMarginal ρ b = if b then ρ else 1 - ρ := rfl

/-- Evaluation of `Papers.arxiv_2211_02844.bernoulliMarginal` at `false` (`1 - ρ`). -/
@[simp] lemma bernoulliMarginal_false (ρ : ℝ) : bernoulliMarginal ρ false = 1 - ρ := rfl

/-- Evaluation of `Papers.arxiv_2211_02844.bernoulliMarginal` at `true` (`ρ`). -/
@[simp] lemma bernoulliMarginal_true (ρ : ℝ) : bernoulliMarginal ρ true = ρ := rfl

/-- Indicator expansion `bernoulliMarginal ρ b = (1 - ρ) * vacInd b + ρ * occInd b`. -/
theorem bernoulliMarginal_eq_vacInd_add_occInd (ρ : ℝ) (b : Bool) :
    bernoulliMarginal ρ b = (1 - ρ) * vacInd b + ρ * occInd b := by cases b <;> simp

/-- Marginal sum `bernoulliMarginal ρ false + bernoulliMarginal ρ true = 1`. -/
theorem bernoulliMarginal_false_add_true (ρ : ℝ) :
    bernoulliMarginal ρ false + bernoulliMarginal ρ true = 1 := by
  simp only [bernoulliMarginal_false, bernoulliMarginal_true]; ring

/-- Every `bernoulliMarginal ρ` with `ρ ∈ [0, 1]` is a probability distribution on `Bool`. -/
theorem isProbDist_bernoulliMarginal {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    IsProbDist (bernoulliMarginal ρ) :=
  isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> dsimp [bernoulliMarginal] <;> linarith, by simp⟩

/-- Number of shock positions strictly to the left of site `k : Fin L`, viewed in `Fin (N + 1)`. -/
def shockGapIndex {L N : ℕ} (x : ShockConfig L N) (k : Fin L) : Fin (N + 1) :=
  ⟨(Finset.univ.filter fun i : Fin N ↦ x.pos i < k).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _ |>.trans (by simp))⟩

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockGapIndex`. -/
lemma shockGapIndex_def {L N : ℕ} (x : ShockConfig L N) (k : Fin L) :
    (shockGapIndex x k).val = (Finset.univ.filter fun i : Fin N ↦ x.pos i < k).card := rfl

private lemma card_filter_lt_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ j < i).card = i.val := by
  rw [show (Finset.univ.filter fun j : Fin N ↦ j < i) =
      Finset.image (fun m : Fin i.val ↦ ⟨m.val, lt_trans m.isLt i.isLt⟩) Finset.univ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
    exact ⟨fun hji ↦ ⟨⟨j.val, hji⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.card_fin]

private lemma card_filter_le_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ j ≤ i).card = i.val + 1 := by
  rw [show (Finset.univ.filter fun j : Fin N ↦ j ≤ i) =
      Finset.image (fun m : Fin (i.val + 1) ↦ ⟨m.val, by omega⟩) Finset.univ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.le_def]
    exact ⟨fun hji ↦ ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩, fun ⟨m, hm⟩ ↦ by subst hm; dsimp; omega⟩,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.card_fin]

/-- At a shock site `x.pos i`, the gap index equals `i.val`. -/
theorem shockGapIndex_at_shock {L N : ℕ} (x : ShockConfig L N) (i : Fin N) :
    (shockGapIndex x (x.pos i)).val = i.val := by
  dsimp [shockGapIndex]
  rw [show (Finset.univ.filter fun j : Fin N ↦ x.pos j < x.pos i) =
    Finset.univ.filter fun j : Fin N ↦ j < i by ext j; simp [x.strictMono.lt_iff_lt],
    card_filter_lt_fin]

/-- Site `k` strictly before the first shock has gap index `0`. -/
theorem shockGapIndex_lt_first {L N : ℕ} (hN : 0 < N) (x : ShockConfig L N) {k : Fin L}
    (hk : k < x.pos ⟨0, hN⟩) : shockGapIndex x k = 0 := by
  ext; dsimp [shockGapIndex]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ ↦ not_lt_of_ge (le_trans hk.le (x.strictMono.monotone (Nat.zero_le _)))

/-- Site `k` strictly between `x.pos i` and `x.pos ⟨i.val + 1, hi⟩` has gap index `i.succ`. -/
theorem shockGapIndex_between {L N : ℕ} (x : ShockConfig L N) {i : Fin N} (hi : i.val + 1 < N)
    {k : Fin L} (hk1 : x.pos i < k) (hk2 : k < x.pos ⟨i.val + 1, hi⟩) :
    shockGapIndex x k = i.succ := by
  ext; dsimp [shockGapIndex]
  rw [show (Finset.univ.filter fun j : Fin N ↦ x.pos j < k) =
      Finset.univ.filter fun j : Fin N ↦ j ≤ i by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ by
      by_contra hnot; have hgt : i < j := lt_of_not_ge hnot
      exact not_lt_of_ge (le_trans hk2.le (x.strictMono.monotone (show ⟨i.val + 1, hi⟩ ≤ j from
        by change i.val + 1 ≤ j.val; change i.val < j.val at hgt; omega))) hj,
      fun hj ↦ lt_of_le_of_lt (x.strictMono.monotone hj) hk1⟩, card_filter_le_fin]

/-- Site `k` strictly after the last shock has gap index `Fin.last N`. -/
theorem shockGapIndex_gt_last {L N : ℕ} (hN : 0 < N) (x : ShockConfig L N) {k : Fin L}
    (hk : x.pos ⟨N - 1, by omega⟩ < k) : shockGapIndex x k = Fin.last N := by
  ext; dsimp [shockGapIndex]
  rw [show (Finset.univ.filter fun j : Fin N ↦ x.pos j < k) = Finset.univ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_le_of_lt (x.strictMono.monotone (show j ≤ ⟨N - 1, by omega⟩ from
      by change j.val ≤ N - 1; omega)) hk, Finset.card_fin]

/-- Site-wise marginal density `p_k(x)` of a Bernoulli shock measure (`\eref{shockmarg}`). -/
noncomputable def shockSiteDensity {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (k : Fin L) : ℝ :=
  @dite ℝ (∃ i : Fin N, x.pos i = k) (Classical.propDecidable _)
    (fun h ↦ ρStar h.choose) (fun _ ↦ ρ (shockGapIndex x k))

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockSiteDensity`. -/
lemma shockSiteDensity_def {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (k : Fin L) :
    shockSiteDensity x ρ ρStar k =
      @dite ℝ (∃ i : Fin N, x.pos i = k) (Classical.propDecidable _)
        (fun h ↦ ρStar h.choose) (fun _ ↦ ρ (shockGapIndex x k)) := rfl

/-- At shock site `x.pos i`, `Papers.arxiv_2211_02844.shockSiteDensity` equals `ρStar i`. -/
@[simp] theorem shockSiteDensity_at_shock {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (i : Fin N) :
    shockSiteDensity x ρ ρStar (x.pos i) = ρStar i := by
  have h : ∃ j : Fin N, x.pos j = x.pos i := ⟨i, rfl⟩
  rw [shockSiteDensity_def, dite_eq_left h]
  exact congrArg ρStar (x.strictMono.injective h.choose_spec)

/-- Away from all shock sites, `Papers.arxiv_2211_02844.shockSiteDensity` equals
`ρ (shockGapIndex x k)`. -/
theorem shockSiteDensity_of_forall_ne {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {k : Fin L} (hk : ∀ i : Fin N, x.pos i ≠ k) :
    shockSiteDensity x ρ ρStar k = ρ (shockGapIndex x k) := by
  rw [shockSiteDensity_def, dite_eq_right (fun ⟨i, hi⟩ ↦ hk i hi)]

/-- At site `k` before the first shock, `Papers.arxiv_2211_02844.shockSiteDensity` equals
`ρ 0`. -/
theorem shockSiteDensity_lt_first {L N : ℕ} (hN : 0 < N) (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {k : Fin L} (hk : k < x.pos ⟨0, hN⟩) :
    shockSiteDensity x ρ ρStar k = ρ 0 := by
  rw [shockSiteDensity_of_forall_ne, shockGapIndex_lt_first hN x hk]
  exact fun i hi ↦ (ne_of_lt (lt_of_lt_of_le hk (x.strictMono.monotone (Nat.zero_le _)))) hi.symm

/-- Between shock `i` and shock `i + 1`, `Papers.arxiv_2211_02844.shockSiteDensity` equals
`ρ i.succ`. -/
theorem shockSiteDensity_between {L N : ℕ} (x : ShockConfig L N) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) {i : Fin N} (hi : i.val + 1 < N) {k : Fin L}
    (hk1 : x.pos i < k) (hk2 : k < x.pos ⟨i.val + 1, hi⟩) :
    shockSiteDensity x ρ ρStar k = ρ i.succ := by
  rw [shockSiteDensity_of_forall_ne, shockGapIndex_between x hi hk1 hk2]
  intro j hj; subst hj
  rcases le_or_gt j i with hle | hgt
  · exact absurd (lt_of_lt_of_le hk1 (x.strictMono.monotone hle)) (lt_irrefl _)
  · exact absurd (lt_of_le_of_lt (x.strictMono.monotone (show ⟨i.val + 1, hi⟩ ≤ j from
      by change i.val + 1 ≤ j.val; change i.val < j.val at hgt; omega)) hk2) (lt_irrefl _)

/-- At site `k` after the last shock, `Papers.arxiv_2211_02844.shockSiteDensity` equals
`ρ (Fin.last N)`. -/
theorem shockSiteDensity_gt_last {L N : ℕ} (hN : 0 < N) (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {k : Fin L}
    (hk : x.pos ⟨N - 1, by omega⟩ < k) :
    shockSiteDensity x ρ ρStar k = ρ (Fin.last N) := by
  rw [shockSiteDensity_of_forall_ne, shockGapIndex_gt_last hN x hk]
  intro i hi; subst hi
  exact absurd (lt_of_lt_of_le hk (x.strictMono.monotone (show i ≤ ⟨N - 1, by omega⟩ from
    by change i.val ≤ N - 1; omega))) (lt_irrefl _)

/-- Bernoulli shock measure vector `|μ^x⟩` (`\eref{shockmeas}`–`\eref{shockmeasvec}`). -/
noncomputable def shockMeasureVec {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) : SpinConfig L → ℝ :=
  ketProd fun k ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar k)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockMeasureVec`. -/
lemma shockMeasureVec_def {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) :
    shockMeasureVec x ρ ρStar = ketProd fun k ↦ bernoulliMarginal (shockSiteDensity x ρ ρStar k) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockMeasureVec`. -/
@[simp] theorem shockMeasureVec_apply {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (η : SpinConfig L) :
    shockMeasureVec x ρ ρStar η =
      ∏ k : Fin L, bernoulliMarginal (shockSiteDensity x ρ ρStar k) (η k) := rfl

/-- Total mass of `Papers.arxiv_2211_02844.shockMeasureVec` equals `1`. -/
theorem sum_shockMeasureVec {L N : ℕ} (x : ShockConfig L N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) :
    ∑ η : SpinConfig L, shockMeasureVec x ρ ρStar η = 1 := by
  rw [shockMeasureVec_def, sum_ketProd]; simp

/-- Pointwise nonnegativity of `shockMeasureVec` when all bulk and shock densities lie in
`[0, 1]`. -/
theorem shockMeasureVec_nonneg {L N : ℕ} (x : ShockConfig L N)
    {ρ : Fin (N + 1) → ℝ} {ρStar : Fin N → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hs0 : ∀ i, 0 ≤ ρStar i) (hs1 : ∀ i, ρStar i ≤ 1) (η : SpinConfig L) :
    0 ≤ shockMeasureVec x ρ ρStar η := by
  rw [shockMeasureVec_apply]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  have hd : 0 ≤ shockSiteDensity x ρ ρStar k ∧ shockSiteDensity x ρ ρStar k ≤ 1 := by
    by_cases h : ∃ i : Fin N, x.pos i = k
    · obtain ⟨i, rfl⟩ := h; rw [shockSiteDensity_at_shock]; exact ⟨hs0 i, hs1 i⟩
    · rw [shockSiteDensity_of_forall_ne x ρ ρStar (fun i hi ↦ h ⟨i, hi⟩)]; exact ⟨hρ0 _, hρ1 _⟩
  exact (isProbDist_bernoulliMarginal hd.1 hd.2).nonneg (η k)

/-- Every `shockMeasureVec` with bulk and shock densities in `[0, 1]` is a probability
distribution on `SpinConfig L`. -/
theorem isProbDist_shockMeasureVec {L N : ℕ} (x : ShockConfig L N)
    {ρ : Fin (N + 1) → ℝ} {ρStar : Fin N → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∀ i, ρ i ≤ 1)
    (hs0 : ∀ i, 0 ≤ ρStar i) (hs1 : ∀ i, ρStar i ≤ 1) :
    IsProbDist (shockMeasureVec x ρ ρStar) :=
  isProbDist_iff.mpr ⟨shockMeasureVec_nonneg x hρ0 hρ1 hs0 hs1, sum_shockMeasureVec x ρ ρStar⟩

private lemma shockGapIndex_hopLeft_target {L N : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopLeft x i) : shockGapIndex (hopLeft x i h) (x.pos i) = i.succ := by
  ext; dsimp [shockGapIndex]
  rw [show (Finset.univ.filter fun j : Fin N ↦ (hopLeft x i h).pos j < x.pos i) =
      Finset.univ.filter fun j : Fin N ↦ j ≤ i by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj; simp only [hopLeft_pos_self, Fin.lt_def, le_refl, iff_true]; have := h.1; omega
    · rw [hopLeft_pos_ne x h hj, x.strictMono.lt_iff_lt]
      exact ⟨fun hlt ↦ hlt.le, fun hle ↦ lt_of_le_of_ne hle hj⟩, card_filter_le_fin]

private lemma shockGapIndex_hopRight_target {L N : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopRight x i) : shockGapIndex (hopRight x i h) (x.pos i) = i.castSucc := by
  ext; dsimp [shockGapIndex]
  rw [show (Finset.univ.filter fun j : Fin N ↦ (hopRight x i h).pos j < x.pos i) =
      Finset.univ.filter fun j : Fin N ↦ j < i by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j = i
    · subst hj; simp only [hopRight_pos_self, Fin.lt_def, lt_irrefl, iff_false]; omega
    · rw [hopRight_pos_ne x h hj, x.strictMono.lt_iff_lt], card_filter_lt_fin]

private lemma shockSiteDensity_hop_other {L N : ℕ} (x x' : ShockConfig L N) (i : Fin N)
    (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) {k : Fin L}
    (hne_pos : ∀ j : Fin N, j ≠ i → x'.pos j = x.pos j)
    (hki : k ≠ x.pos i) (hki' : k ≠ x'.pos i) (hdiff : (x'.pos i < k) ↔ (x.pos i < k)) :
    shockSiteDensity x' ρ ρStar k = shockSiteDensity x ρ ρStar k := by
  by_cases hsh : ∃ j : Fin N, x.pos j = k
  · obtain ⟨j, rfl⟩ := hsh
    rw [shockSiteDensity_at_shock, ← hne_pos j (fun he ↦ hki (congrArg x.pos he)),
      shockSiteDensity_at_shock]
  · have hk_no : ∀ j : Fin N, x.pos j ≠ k := fun j hj ↦ hsh ⟨j, hj⟩
    have hk'_no : ∀ j : Fin N, x'.pos j ≠ k := fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact hki' hj.symm
      · rw [hne_pos j hji] at hj; exact hk_no j hj
    rw [shockSiteDensity_of_forall_ne x' _ _ hk'_no, shockSiteDensity_of_forall_ne x _ _ hk_no]
    congr 1; ext; dsimp [shockGapIndex]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji; exact hdiff
    · rw [hne_pos j hji]

/-- Exact site-density update under `hopLeft`: only sites `x.pos i - 1` and `x.pos i` change. -/
theorem shockSiteDensity_hopLeft {L N : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopLeft x i) (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (k : Fin L) :
    shockSiteDensity (hopLeft x i h) ρ ρStar k =
      if k = ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩ then ρStar i
      else if k = x.pos i then ρ i.succ
      else shockSiteDensity x ρ ρStar k := by
  let tgt : Fin L := ⟨(x.pos i).val - 1, by have := (x.pos i).isLt; omega⟩
  have hpos := h.1; have htgt_ne : tgt ≠ x.pos i := Fin.ext_iff.ne.mpr (by dsimp [tgt]; omega)
  split_ifs with hk1 hk2
  · rw [hk1.trans (hopLeft_pos_self x i h).symm, shockSiteDensity_at_shock]
  · subst hk2; rw [shockSiteDensity_of_forall_ne, shockGapIndex_hopLeft_target]
    intro j hj; by_cases hji : j = i
    · subst hji; rw [hopLeft_pos_self] at hj; exact htgt_ne hj
    · rw [hopLeft_pos_ne x h hji] at hj; exact hji (x.strictMono.injective hj)
  · refine shockSiteDensity_hop_other x (hopLeft x i h) i ρ ρStar
      (fun j hj ↦ hopLeft_pos_ne x h hj) hk2 (by rw [hopLeft_pos_self]; exact hk1) ?_
    rw [hopLeft_pos_self, Fin.lt_def, Fin.lt_def]; dsimp
    have hk_ne_val : k.val ≠ (x.pos i).val := fun hv ↦ hk2 (Fin.ext hv)
    have htgt_ne_val : k.val ≠ (x.pos i).val - 1 :=
      fun hv ↦ hk1 (Fin.ext (by dsimp [tgt]; exact hv))
    omega

/-- Exact site-density update under `hopRight`: only sites `x.pos i` and `x.pos i + 1` change. -/
theorem shockSiteDensity_hopRight {L N : ℕ} (x : ShockConfig L N) (i : Fin N)
    (h : CanHopRight x i) (ρ : Fin (N + 1) → ℝ) (ρStar : Fin N → ℝ) (k : Fin L) :
    shockSiteDensity (hopRight x i h) ρ ρStar k =
      if k = ⟨(x.pos i).val + 1, h.1⟩ then ρStar i
      else if k = x.pos i then ρ i.castSucc
      else shockSiteDensity x ρ ρStar k := by
  let tgt : Fin L := ⟨(x.pos i).val + 1, h.1⟩
  have htgt_ne : tgt ≠ x.pos i := Fin.ext_iff.ne.mpr (by dsimp [tgt]; omega)
  split_ifs with hk1 hk2
  · rw [hk1.trans (hopRight_pos_self x i h).symm, shockSiteDensity_at_shock]
  · subst hk2; rw [shockSiteDensity_of_forall_ne, shockGapIndex_hopRight_target]
    intro j hj; by_cases hji : j = i
    · subst hji; rw [hopRight_pos_self] at hj; exact htgt_ne hj
    · rw [hopRight_pos_ne x h hji] at hj; exact hji (x.strictMono.injective hj)
  · refine shockSiteDensity_hop_other x (hopRight x i h) i ρ ρStar
      (fun j hj ↦ hopRight_pos_ne x h hj) hk2 (by rw [hopRight_pos_self]; exact hk1) ?_
    rw [hopRight_pos_self, Fin.lt_def, Fin.lt_def]; dsimp
    have hk_ne_val : k.val ≠ (x.pos i).val := fun hv ↦ hk2 (Fin.ext hv)
    have htgt_ne_val : k.val ≠ (x.pos i).val + 1 :=
      fun hv ↦ hk1 (Fin.ext (by dsimp [tgt]; exact hv))
    omega

/-- Blocking-measure form at `N = L`: every site `k` is a shock site with density `ρStar k`. -/
theorem shockMeasureVec_of_eq_len {L : ℕ} (x : ShockConfig L L)
    (ρ : Fin (L + 1) → ℝ) (ρStar : Fin L → ℝ) :
    shockMeasureVec x ρ ρStar = ketProd fun k ↦ bernoulliMarginal (ρStar k) := by
  have hxid : x = default := Subsingleton.elim x default; subst hxid
  ext η; simp only [shockMeasureVec_apply, ketProd_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simpa [show (default : ShockConfig L L).pos k = k from rfl] using
    congrArg (fun d ↦ bernoulliMarginal d (η k))
      (shockSiteDensity_at_shock (default : ShockConfig L L) ρ ρStar k)

end BernoulliShockMeasures

/-! ### 3. Particle currents, shock jump rates, and microscopic stability -/

section ShockJumpRates

/-- Steady-state bulk ASEP current `j(ρ) = (r - ℓ) ρ (1 - ρ)` (`\eref{ASEPcurrent}`). -/
def asepCurrent (r ℓ ρ : ℝ) : ℝ :=
  (r - ℓ) * ρ * (1 - ρ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.asepCurrent`. -/
lemma asepCurrent_def (r ℓ ρ : ℝ) : asepCurrent r ℓ ρ = (r - ℓ) * ρ * (1 - ρ) := rfl

/-- Current expressed in terms of fugacity `z = ρ / (1 - ρ)`. -/
theorem asepCurrent_eq_fugacity {r ℓ ρ : ℝ} (hρ : ρ ≠ 1) :
    asepCurrent r ℓ ρ = (r - ℓ) * fugacity ρ / (1 + fugacity ρ) ^ 2 := by
  have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [asepCurrent_def, fugacity_def]
  field_simp
  ring

private lemma sum_ketProd_pair_ind {L : ℕ} (v : Fin L → Bool → ℝ)
    (hv : ∀ j : Fin L, v j false + v j true = 1) (k : Fin L) (hk : k.val + 1 < L)
    (f g : Bool → ℝ) :
    ∑ η : SpinConfig L, ketProd v η * (f (η k) * g (η ⟨k.val + 1, hk⟩)) =
      (v k false * f false + v k true * f true) *
        (v ⟨k.val + 1, hk⟩ false * g false + v ⟨k.val + 1, hk⟩ true * g true) := by
  have hne : k ≠ ⟨k.val + 1, hk⟩ := Fin.ne_of_lt (Nat.lt_succ_self _)
  let u : Fin L → Bool → ℝ := fun j b ↦
    if j = k then v k b * f b
    else if j = ⟨k.val + 1, hk⟩ then v ⟨k.val + 1, hk⟩ b * g b
    else v j b
  have hk1_mem : (⟨k.val + 1, hk⟩ : Fin L) ∈ Finset.univ.erase k :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hu : ∀ η : SpinConfig L,
      ketProd v η * (f (η k) * g (η ⟨k.val + 1, hk⟩)) = ketProd u η := fun η ↦ by
    simp only [ketProd_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ v j (η j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun j ↦ v j (η j)) hk1_mem,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ u j (η j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun j ↦ u j (η j)) hk1_mem]
    have hrest : ∏ j ∈ (Finset.univ.erase k).erase ⟨k.val + 1, hk⟩, u j (η j) =
        ∏ j ∈ (Finset.univ.erase k).erase ⟨k.val + 1, hk⟩, v j (η j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [u, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    rw [hrest, show u k (η k) = v k (η k) * f (η k) by simp [u],
      show u ⟨k.val + 1, hk⟩ (η ⟨k.val + 1, hk⟩) =
        v ⟨k.val + 1, hk⟩ (η ⟨k.val + 1, hk⟩) * g (η ⟨k.val + 1, hk⟩) by simp [u, hne.symm]]
    ring
  rw [Finset.sum_congr rfl fun η _ ↦ hu η, sum_ketProd]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ u j false + u j true) (Finset.mem_univ k),
    ← Finset.mul_prod_erase (Finset.univ.erase k) (fun j ↦ u j false + u j true) hk1_mem]
  have hrest : ∏ j ∈ (Finset.univ.erase k).erase ⟨k.val + 1, hk⟩, (u j false + u j true) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp [u, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1, hv j]
  rw [hrest, mul_one,
    show u k false + u k true = v k false * f false + v k true * f true by simp [u],
    show u ⟨k.val + 1, hk⟩ false + u ⟨k.val + 1, hk⟩ true =
      v ⟨k.val + 1, hk⟩ false * g false + v ⟨k.val + 1, hk⟩ true * g true by simp [u, hne.symm]]

/-- Expectation of `instCurrBulk r ℓ k hk` across a bond inside a constant-density domain of a
product measure equals `asepCurrent r ℓ ρ` (`1060`). -/
theorem sum_ketProd_mul_instCurrBulk {L : ℕ} (r ℓ ρ : ℝ) (v : Fin L → Bool → ℝ)
    (hv : ∀ j : Fin L, v j false + v j true = 1) (k : Fin L) (hk : k.val + 1 < L)
    (hvk : v k = bernoulliMarginal ρ) (hvk1 : v ⟨k.val + 1, hk⟩ = bernoulliMarginal ρ) :
    ∑ η : SpinConfig L, ketProd v η * instCurrBulk r ℓ k hk η = asepCurrent r ℓ ρ := by
  have hsplit : ∀ η : SpinConfig L,
      ketProd v η * instCurrBulk r ℓ k hk η =
        r * (ketProd v η * (occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩))) -
          ℓ * (ketProd v η * (vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩))) := fun η ↦ by
    have hc : instCurrBulk r ℓ k hk η =
        r * occInd (η k) * vacInd (η ⟨k.val + 1, hk⟩) -
          ℓ * vacInd (η k) * occInd (η ⟨k.val + 1, hk⟩) := rfl
    rw [hc]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ketProd_pair_ind v hv k hk occInd vacInd,
    sum_ketProd_pair_ind v hv k hk vacInd occInd, hvk, hvk1]
  simp [asepCurrent_def]
  ring

/-- Left shock jump rate `d_i^ℓ = j(ρ_{i-1}) / (ρ_i - ρ_{i-1})` (`\eref{dildef}`). -/
noncomputable def shockJumpLeft (r ℓ ρPrev ρNext : ℝ) : ℝ := asepCurrent r ℓ ρPrev / (ρNext - ρPrev)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockJumpLeft`. -/
lemma shockJumpLeft_def (r ℓ ρPrev ρNext : ℝ) :
    shockJumpLeft r ℓ ρPrev ρNext = asepCurrent r ℓ ρPrev / (ρNext - ρPrev) := rfl

/-- Right shock jump rate `d_i^r = j(ρ_i) / (ρ_i - ρ_{i-1})` (`\eref{dirdef}`). -/
noncomputable def shockJumpRight (r ℓ ρPrev ρNext : ℝ) : ℝ :=
  asepCurrent r ℓ ρNext / (ρNext - ρPrev)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockJumpRight`. -/
lemma shockJumpRight_def (r ℓ ρPrev ρNext : ℝ) :
    shockJumpRight r ℓ ρPrev ρNext = asepCurrent r ℓ ρNext / (ρNext - ρPrev) := rfl

/-- Shock drift velocity `v_i = d_i^r - d_i^ℓ` (`\eref{shockvel}`). -/
noncomputable def shockVelocity (r ℓ ρPrev ρNext : ℝ) : ℝ :=
  shockJumpRight r ℓ ρPrev ρNext - shockJumpLeft r ℓ ρPrev ρNext

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockVelocity`. -/
lemma shockVelocity_def (r ℓ ρPrev ρNext : ℝ) :
    shockVelocity r ℓ ρPrev ρNext =
      shockJumpRight r ℓ ρPrev ρNext - shockJumpLeft r ℓ ρPrev ρNext := rfl

/-- Shock diffusion coefficient `D_i = (d_i^r + d_i^ℓ) / 2` (`\eref{shockdiff}`). -/
noncomputable def shockDiffCoeff (r ℓ ρPrev ρNext : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (shockJumpRight r ℓ ρPrev ρNext + shockJumpLeft r ℓ ρPrev ρNext)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockDiffCoeff`. -/
lemma shockDiffCoeff_def (r ℓ ρPrev ρNext : ℝ) :
    shockDiffCoeff r ℓ ρPrev ρNext =
      (1 / 2 : ℝ) * (shockJumpRight r ℓ ρPrev ρNext + shockJumpLeft r ℓ ρPrev ρNext) := rfl

/-- Shock asymmetry parameter `d_i = √(d_i^r / d_i^ℓ)` (`l. 1279`). -/
noncomputable def shockAsym (r ℓ ρPrev ρNext : ℝ) : ℝ :=
  Real.sqrt (shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockAsym`. -/
lemma shockAsym_def (r ℓ ρPrev ρNext : ℝ) :
    shockAsym r ℓ ρPrev ρNext =
      Real.sqrt (shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext) := rfl

/-- Shock fugacity `z_i^⋆ = (α / γ) * q ^ (2 * i)` for 0-based `i : ℕ` (`\eref{1shockcond}`). -/
noncomputable def shockFugacityStar (α γ r ℓ : ℝ) (i : ℕ) : ℝ := (α / γ) * asepQ r ℓ ^ (2 * i)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockFugacityStar`. -/
lemma shockFugacityStar_def (α γ r ℓ : ℝ) (i : ℕ) :
    shockFugacityStar α γ r ℓ i = (α / γ) * asepQ r ℓ ^ (2 * i) := rfl

/-- Shock site density `ρ_i^⋆ = z_i^⋆ / (1 + z_i^⋆)` for 0-based `i : ℕ` (`\eref{1shockcond}`). -/
noncomputable def shockDensityStar (α γ r ℓ : ℝ) (i : ℕ) : ℝ :=
  densityOfFugacity (shockFugacityStar α γ r ℓ i)

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockDensityStar`. -/
lemma shockDensityStar_def (α γ r ℓ : ℝ) (i : ℕ) :
    shockDensityStar α γ r ℓ i = densityOfFugacity (shockFugacityStar α γ r ℓ i) := rfl

/-- Base case `z_0^⋆ = α / γ` (`shockFugacityStar` at index `0`). -/
@[simp] theorem shockFugacityStar_zero (α γ r ℓ : ℝ) : shockFugacityStar α γ r ℓ 0 = α / γ := by
  simp [shockFugacityStar_def]

/-- Recurrence `z_{i+1}^⋆ = q^2 z_i^⋆` for `shockFugacityStar`. -/
theorem shockFugacityStar_succ (α γ r ℓ : ℝ) (i : ℕ) :
    shockFugacityStar α γ r ℓ (i + 1) = asepQ r ℓ ^ 2 * shockFugacityStar α γ r ℓ i := by
  rw [shockFugacityStar_def, shockFugacityStar_def, Nat.mul_add, pow_add]; ring

/-- Strict positivity of `Papers.arxiv_2211_02844.shockFugacityStar α γ r ℓ i` when
`0 < α, γ, r, ℓ`. -/
theorem shockFugacityStar_pos {α γ r ℓ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hr : 0 < r) (hℓ : 0 < ℓ) (i : ℕ) : 0 < shockFugacityStar α γ r ℓ i := by
  rw [shockFugacityStar_def]; exact mul_pos (div_pos hα hγ) (pow_pos (asepQ_pos hr hℓ) _)

/-- Strict positivity of `Papers.arxiv_2211_02844.shockDensityStar α γ r ℓ i` when
`0 < α, γ, r, ℓ`. -/
theorem shockDensityStar_pos {α γ r ℓ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hr : 0 < r) (hℓ : 0 < ℓ) (i : ℕ) : 0 < shockDensityStar α γ r ℓ i :=
  densityOfFugacity_pos (shockFugacityStar_pos hα hγ hr hℓ i)

/-- Strict upper bound `shockDensityStar α γ r ℓ i < 1` when `0 < α, γ, r, ℓ`. -/
theorem shockDensityStar_lt_one {α γ r ℓ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hr : 0 < r) (hℓ : 0 < ℓ) (i : ℕ) : shockDensityStar α γ r ℓ i < 1 :=
  densityOfFugacity_lt_one (lt_trans (by norm_num) (shockFugacityStar_pos hα hγ hr hℓ i))

/-- Base-case shock density `shockDensityStar α γ r ℓ 0 = shockDensity1 α γ`. -/
@[simp] theorem shockDensityStar_zero {α γ r ℓ : ℝ} (hγ : γ ≠ 0) (hsum : α + γ ≠ 0) :
    shockDensityStar α γ r ℓ 0 = shockDensity1 α γ := by
  rw [shockDensityStar_def, shockFugacityStar_zero, densityOfFugacity_def, shockDensity1_def]
  have hsum' : γ + α ≠ 0 := by rwa [add_comm]
  field_simp; ring

/-- Fugacity of `Papers.arxiv_2211_02844.shockDensityStar α γ r ℓ i` equals
`shockFugacityStar α γ r ℓ i` when `0 ≤ α` and `0 < γ`. -/
theorem fugacity_shockDensityStar {α γ r ℓ : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) (i : ℕ) :
    fugacity (shockDensityStar α γ r ℓ i) = shockFugacityStar α γ r ℓ i := by
  rw [shockDensityStar_def]
  have hz : 0 ≤ shockFugacityStar α γ r ℓ i := by
    rw [shockFugacityStar_def]
    exact mul_nonneg (div_nonneg hα hγ.le) (pow_nonneg (Real.sqrt_nonneg _) _)
  exact fugacity_densityOfFugacity (by linarith)

/-- Microscopic shock stability across one shock step: `ρPrev, ρNext ∈ (0, 1)` and
`z(ρNext) = q^2 * z(ρPrev)` (`\eref{shockcondi}`). -/
def IsShockStableStep (r ℓ ρPrev ρNext : ℝ) : Prop :=
  0 < ρPrev ∧ ρPrev < 1 ∧ 0 < ρNext ∧ ρNext < 1 ∧
    fugacity ρNext = asepQ r ℓ ^ 2 * fugacity ρPrev

/-- Microscopic shock stability across all `N` shocks in `ρ : Fin (N + 1) → ℝ`
(`\eref{Nshockcond}`). -/
def IsShockStable (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) : Prop :=
  ∀ i : Fin N, IsShockStableStep r ℓ (ρ i.castSucc) (ρ i.succ)

/-- Definitional expansion of `Papers.arxiv_2211_02844.IsShockStableStep`. -/
lemma isShockStableStep_def (r ℓ ρPrev ρNext : ℝ) :
    IsShockStableStep r ℓ ρPrev ρNext ↔
      0 < ρPrev ∧ ρPrev < 1 ∧ 0 < ρNext ∧ ρNext < 1 ∧
        fugacity ρNext = asepQ r ℓ ^ 2 * fugacity ρPrev := Iff.rfl

/-- Definitional expansion of `Papers.arxiv_2211_02844.IsShockStable`. -/
lemma isShockStable_def (r ℓ : ℝ) {N : ℕ} (ρ : Fin (N + 1) → ℝ) :
    IsShockStable r ℓ ρ ↔ ∀ i : Fin N, IsShockStableStep r ℓ (ρ i.castSucc) (ρ i.succ) :=
  Iff.rfl

/-- Consecutive `Papers.arxiv_2211_02844.shockDensityStar` values satisfy
`Papers.arxiv_2211_02844.IsShockStableStep` when `0 < r, 0 < ℓ, 0 < α`, and `0 < γ`. -/
theorem isShockStableStep_shockDensityStar {r ℓ α γ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hα : 0 < α) (hγ : 0 < γ) (i : ℕ) :
    IsShockStableStep r ℓ (shockDensityStar α γ r ℓ i) (shockDensityStar α γ r ℓ (i + 1)) := by
  refine ⟨shockDensityStar_pos hα hγ hr hℓ i, shockDensityStar_lt_one hα hγ hr hℓ i,
    shockDensityStar_pos hα hγ hr hℓ (i + 1), shockDensityStar_lt_one hα hγ hr hℓ (i + 1), ?_⟩
  rw [fugacity_shockDensityStar hα.le hγ (i + 1), fugacity_shockDensityStar hα.le hγ i,
    shockFugacityStar_succ]

/-- Telescoped bulk shock stability `\eref{Nshockcond}`: `z(ρ_N) = q^(2N) * z(ρ_0)`. -/
theorem fugacity_last_of_isShockStable {r ℓ : ℝ} :
    ∀ {N : ℕ} {ρ : Fin (N + 1) → ℝ}, IsShockStable r ℓ ρ →
      fugacity (ρ (Fin.last N)) = asepQ r ℓ ^ (2 * N) * fugacity (ρ 0)
  | 0, _, _ => by simp
  | N + 1, ρ, hs => by
    have hs_init : IsShockStable r ℓ (fun i : Fin (N + 1) ↦ ρ i.castSucc) :=
      fun i ↦ hs i.castSucc
    have ih := fugacity_last_of_isShockStable hs_init
    have hlast := (hs (Fin.last N)).2.2.2.2
    have hsucc : (Fin.last N).succ = Fin.last (N + 1) := Fin.ext rfl
    rw [hsucc] at hlast
    rw [hlast, ih, Fin.castSucc_zero, Nat.mul_add, pow_add]
    ring

/-- Cross-multiplied fugacity relation `ℓ * (1 - ρPrev) * ρNext = r * ρPrev * (1 - ρNext)`
under `IsShockStableStep`. -/
theorem shockStep_ratio_eq {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    ℓ * (1 - ρPrev) * ρNext = r * ρPrev * (1 - ρNext) := by
  rcases hs with ⟨_, h0', _, h1', hz⟩
  have h10 : 1 - ρPrev ≠ 0 := sub_ne_zero.mpr h0'.ne'
  have h11 : 1 - ρNext ≠ 0 := sub_ne_zero.mpr h1'.ne'
  rw [fugacity_def, fugacity_def, asepQ_sq hr.le hℓ.le] at hz; field_simp at hz; linarith

/-- Adjacent bulk densities across a stable shock are distinct whenever `r ≠ ℓ`. -/
theorem shockStep_ne {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hs : IsShockStableStep r ℓ ρPrev ρNext) : ρNext ≠ ρPrev := by
  intro heq
  have hrat := shockStep_ratio_eq hr hℓ hs; rw [heq] at hrat
  have hpos : 0 < ρPrev * (1 - ρPrev) := mul_pos hs.1 (sub_pos.mpr hs.2.1)
  rcases mul_eq_zero.mp (show (r - ℓ) * (ρPrev * (1 - ρPrev)) = 0 by linarith) with hrl | hprod
  · exact hne (sub_eq_zero.mp hrl)
  · exact hpos.ne' hprod

/-- Left shock jump rate identity `\eref{vi}`: `d_i^ℓ = ℓ * (1 - ρ_{i-1}) / (1 - ρ_i)`. -/
theorem shockJumpLeft_eq_ell_ratio {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpLeft r ℓ ρPrev ρNext = ℓ * (1 - ρPrev) / (1 - ρNext) := by
  have hneρ : ρNext - ρPrev ≠ 0 := sub_ne_zero.mpr (shockStep_ne hr hℓ hne hs)
  have h11 : 1 - ρNext ≠ 0 := sub_ne_zero.mpr hs.2.2.2.1.ne'
  have hrat := shockStep_ratio_eq hr hℓ hs
  rw [shockJumpLeft_def, asepCurrent_def]; field_simp; linear_combination -(1 - ρPrev) * hrat

/-- Left shock jump rate identity `\eref{vi}`: `d_i^ℓ = r * ρ_{i-1} / ρ_i`. -/
theorem shockJumpLeft_eq_r_ratio {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpLeft r ℓ ρPrev ρNext = r * ρPrev / ρNext := by
  rw [shockJumpLeft_eq_ell_ratio hr hℓ hne hs]
  have hrat := shockStep_ratio_eq hr hℓ hs
  have h11 : 1 - ρNext ≠ 0 := sub_ne_zero.mpr hs.2.2.2.1.ne'
  have h1p : ρNext ≠ 0 := hs.2.2.1.ne'
  field_simp; linarith

/-- Left shock jump rate identity `\eref{vi}`: `d_i^ℓ = ℓ * (1 - ρ_{i-1}) + r * ρ_{i-1}`. -/
theorem shockJumpLeft_eq_linear {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpLeft r ℓ ρPrev ρNext = ℓ * (1 - ρPrev) + r * ρPrev := by
  rw [shockJumpLeft_eq_ell_ratio hr hℓ hne hs]
  have hrat := shockStep_ratio_eq hr hℓ hs
  have h11 : 1 - ρNext ≠ 0 := sub_ne_zero.mpr hs.2.2.2.1.ne'
  field_simp; linarith

/-- Right shock jump rate identity `\eref{wi}`: `d_i^r = ℓ * ρ_i / ρ_{i-1}`. -/
theorem shockJumpRight_eq_ell_ratio {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpRight r ℓ ρPrev ρNext = ℓ * ρNext / ρPrev := by
  have hneρ : ρNext - ρPrev ≠ 0 := sub_ne_zero.mpr (shockStep_ne hr hℓ hne hs)
  have h0p : ρPrev ≠ 0 := hs.1.ne'
  have hrat := shockStep_ratio_eq hr hℓ hs
  rw [shockJumpRight_def, asepCurrent_def]; field_simp; linear_combination -ρNext * hrat

/-- Right shock jump rate identity `\eref{wi}`: `d_i^r = r * (1 - ρ_i) / (1 - ρ_{i-1})`. -/
theorem shockJumpRight_eq_r_ratio {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpRight r ℓ ρPrev ρNext = r * (1 - ρNext) / (1 - ρPrev) := by
  rw [shockJumpRight_eq_ell_ratio hr hℓ hne hs]
  have hrat := shockStep_ratio_eq hr hℓ hs
  have h0p : ρPrev ≠ 0 := hs.1.ne'
  have h10 : 1 - ρPrev ≠ 0 := sub_ne_zero.mpr hs.2.1.ne'
  field_simp; linarith

/-- Right shock jump rate identity `\eref{wi}`: `d_i^r = r * (1 - ρ_i) + ℓ * ρ_i`. -/
theorem shockJumpRight_eq_linear {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpRight r ℓ ρPrev ρNext = r * (1 - ρNext) + ℓ * ρNext := by
  rw [shockJumpRight_eq_r_ratio hr hℓ hne hs]
  have hrat := shockStep_ratio_eq hr hℓ hs
  have h10 : 1 - ρPrev ≠ 0 := sub_ne_zero.mpr hs.2.1.ne'
  field_simp; linarith

/-- Strict positivity of `d_i^ℓ` under `IsShockStableStep` when `0 < r, 0 < ℓ`, and `r ≠ ℓ`. -/
theorem shockJumpLeft_pos {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    0 < shockJumpLeft r ℓ ρPrev ρNext := by
  rw [shockJumpLeft_eq_r_ratio hr hℓ hne hs]; exact div_pos (mul_pos hr hs.1) hs.2.2.1

/-- Strict positivity of `d_i^r` under `IsShockStableStep` when `0 < r, 0 < ℓ`, and `r ≠ ℓ`. -/
theorem shockJumpRight_pos {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    0 < shockJumpRight r ℓ ρPrev ρNext := by
  rw [shockJumpRight_eq_ell_ratio hr hℓ hne hs]; exact div_pos (mul_pos hℓ hs.2.2.1) hs.1

/-- Strict positivity of `D_i` under `IsShockStableStep` when `0 < r, 0 < ℓ`, and `r ≠ ℓ`. -/
theorem shockDiffCoeff_pos {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    0 < shockDiffCoeff r ℓ ρPrev ρNext := by
  rw [shockDiffCoeff_def]
  exact mul_pos (by norm_num) (add_pos (shockJumpRight_pos hr hℓ hne hs)
    (shockJumpLeft_pos hr hℓ hne hs))

/-- Shock jump-rate product identity `d_i^r * d_i^ℓ = r * ℓ` under `IsShockStableStep`. -/
theorem shockJumpRight_mul_shockJumpLeft {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpRight r ℓ ρPrev ρNext * shockJumpLeft r ℓ ρPrev ρNext = r * ℓ := by
  rw [shockJumpRight_eq_ell_ratio hr hℓ hne hs, shockJumpLeft_eq_r_ratio hr hℓ hne hs]
  have h0p : ρPrev ≠ 0 := hs.1.ne'; have h1p : ρNext ≠ 0 := hs.2.2.1.ne'; field_simp

/-- Strict positivity of `d_i` under `IsShockStableStep` when `0 < r, 0 < ℓ`, and `r ≠ ℓ`. -/
theorem shockAsym_pos {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    0 < shockAsym r ℓ ρPrev ρNext := by
  rw [shockAsym_def]
  exact Real.sqrt_pos.mpr (div_pos (shockJumpRight_pos hr hℓ hne hs)
    (shockJumpLeft_pos hr hℓ hne hs))

/-- Square of `d_i`: `d_i ^ 2 = d_i^r / d_i^ℓ` under `IsShockStableStep`. -/
theorem shockAsym_sq {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockAsym r ℓ ρPrev ρNext ^ 2 =
      shockJumpRight r ℓ ρPrev ρNext / shockJumpLeft r ℓ ρPrev ρNext := by
  rw [shockAsym_def]
  exact Real.sq_sqrt (div_pos (shockJumpRight_pos hr hℓ hne hs)
    (shockJumpLeft_pos hr hℓ hne hs)).le

/-- Explicit shock drift velocity `v_i = (r - ℓ) * (1 - ρPrev - ρNext)` whenever `ρNext ≠ ρPrev`. -/
theorem shockVelocity_eq {r ℓ ρPrev ρNext : ℝ} (hne : ρNext ≠ ρPrev) :
    shockVelocity r ℓ ρPrev ρNext = (r - ℓ) * (1 - ρPrev - ρNext) := by
  have hneρ : ρNext - ρPrev ≠ 0 := sub_ne_zero.mpr hne
  rw [shockVelocity_def, shockJumpRight_def, shockJumpLeft_def, asepCurrent_def, asepCurrent_def]
  field_simp; ring

/-- Convexity of the ASEP current yields `v_i > v_{i+1}` for consecutive stable shocks whenever
`0 < r`, `0 < ℓ`, and `r ≠ ℓ`. -/
theorem shockVelocity_gt_succ {r ℓ ρ0 ρ1 ρ2 : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hs1 : IsShockStableStep r ℓ ρ0 ρ1) (hs2 : IsShockStableStep r ℓ ρ1 ρ2) :
    shockVelocity r ℓ ρ1 ρ2 < shockVelocity r ℓ ρ0 ρ1 := by
  rw [shockVelocity_eq (shockStep_ne hr hℓ hne hs1), shockVelocity_eq (shockStep_ne hr hℓ hne hs2)]
  have hz0 : 0 < fugacity ρ0 := fugacity_pos hs1.1 hs1.2.1
  have hz2 : fugacity ρ2 = (r / ℓ) ^ 2 * fugacity ρ0 := by
    rw [hs2.2.2.2.2, hs1.2.2.2.2, asepQ_sq hr.le hℓ.le]; ring
  rcases lt_or_gt_of_ne hne with hrl | hℓr
  · have hratio : (r / ℓ) ^ 2 < 1 := by
      have : r / ℓ < 1 := (div_lt_one hℓ).mpr hrl; nlinarith [div_pos hr hℓ]
    have hltρ : ρ2 < ρ0 :=
      (fugacity_lt_fugacity_iff hs2.2.2.2.1 hs1.2.1).mp (by rw [hz2]; nlinarith)
    nlinarith
  · have hratio : 1 < (r / ℓ) ^ 2 := by
      have : 1 < r / ℓ := (one_lt_div hℓ).mpr hℓr; nlinarith
    have hltρ : ρ0 < ρ2 :=
      (fugacity_lt_fugacity_iff hs1.2.1 hs2.2.2.2.1).mp (by rw [hz2]; nlinarith)
    nlinarith

/-- Identity `d_i^ℓ - ℓ = (r - ℓ) * ρ_{i-1}` under `IsShockStableStep`. -/
theorem shockJumpLeft_sub_ell {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpLeft r ℓ ρPrev ρNext - ℓ = (r - ℓ) * ρPrev := by
  rw [shockJumpLeft_eq_linear hr hℓ hne hs]; ring

/-- Identity `d_i^r - r = -(r - ℓ) * ρ_i` under `IsShockStableStep`. -/
theorem shockJumpRight_sub_r {r ℓ ρPrev ρNext : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ)
    (hne : r ≠ ℓ) (hs : IsShockStableStep r ℓ ρPrev ρNext) :
    shockJumpRight r ℓ ρPrev ρNext - r = -(r - ℓ) * ρNext := by
  rw [shockJumpRight_eq_linear hr hℓ hne hs]; ring

end ShockJumpRates

end Papers.arxiv_2211_02844
