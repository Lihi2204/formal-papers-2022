module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v2), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GraphEntropy.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Error Coding for Computing and General Characteristic Graph Formula

Sections 2–3 of Charpenay–le Treust–Roumy (`arXiv:2211.03649v2`): $(n, R_n)$-zero-error source
codes (`ZeroErrorCode`) for computing $f(X_t, Y_t)$ with side information $g(Y_t)$ at the
encoder and $Y_t$ at the decoder, achievable rates (`IsAchievableRate`), the optimal rate $R^*$
(`optimalRate`), the $n$-letter characteristic graph $G_{[n]}$ (`charGraph`), and the general
asymptotic characterization $R^* = \lim_{n \to \infty} \frac{1}{n} H_\chi(G_{[n]})$.

## Main declarations

- `Papers.arxiv_2211_03649.inputMarginal`, `Papers.arxiv_2211_03649.nInputPMF`:
  single-letter and $n$-fold i.i.d. encoder observation distributions $P_{X, g(Y)}$ and
  $P_{X, g(Y)}^n$.
- `Papers.arxiv_2211_03649.ZeroErrorCode`, `Papers.arxiv_2211_03649.ZeroErrorCode.rate`,
  `Papers.arxiv_2211_03649.IsAchievableRate`, `Papers.arxiv_2211_03649.optimalRate`.
- `Papers.arxiv_2211_03649.charGraph`: $n$-letter characteristic graph $G_{[n]}$.
- `Papers.arxiv_2211_03649.ZeroErrorCode.chromaticEntropy_le_expectedCodeLength`,
  `Papers.arxiv_2211_03649.exists_zeroErrorCode_of_coloring`,
  `Papers.arxiv_2211_03649.subadditive_chromaticEntropy_charGraph`,
  `Papers.arxiv_2211_03649.tendsto_chromaticEntropy_charGraph_div_optimalRate`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v2`), Sections 2–3:
- `\label{section:nota}`, `\label{eq:zeroerr}`: `ZeroErrorCode`, `ZeroErrorCode.rate`,
  `IsAchievableRate`, `optimalRate`.
- `\label{section:Gen}`, `\label{eq:GnB}`: `nInputPMF`,
  `charGraph`.
- `\label{th:mainGen}`, `\label{eq:proofthmaingenA}`:
  `tendsto_chromaticEntropy_charGraph_div_optimalRate`.

## Formalization Notes

None in Sections 2–3.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function Set InformationTheory SimpleGraph

namespace Papers.arxiv_2211_03649

/-! ### 1. Encoder Observation Distributions -/

section InputDistributions

variable {X Y Z : Type*}

private def prodFunEquiv (n : ℕ) (α β : Type*) : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) where
  toFun h := (fun t ↦ (h t).1, fun t ↦ (h t).2)
  invFun p t := (p.1 t, p.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

private def splitPairEquiv (m n : ℕ) (α β : Type*) :
    ((Fin (m + n) → α) × (Fin (m + n) → β)) ≃
      ((Fin m → α) × (Fin m → β)) × ((Fin n → α) × (Fin n → β)) where
  toFun p := ((fun i ↦ p.1 (Fin.castAdd n i), fun i ↦ p.2 (Fin.castAdd n i)),
    (fun j ↦ p.1 (Fin.natAdd m j), fun j ↦ p.2 (Fin.natAdd m j)))
  invFun q := (Fin.addCases q.1.1 q.2.1, Fin.addCases q.1.2 q.2.2)
  left_inv p := by
    ext k
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv q := by
    rcases q with ⟨⟨x₁, z₁⟩, ⟨x₂, z₂⟩⟩
    ext i <;> simp

/-- Single-letter joint distribution $P_{X, g(Y)}$ on $\mathcal{X} \times \mathcal{Z}$ observed
by the encoder. -/
def inputMarginal (P_XY : PMF (X × Y)) (g : Y → Z) : PMF (X × Z) :=
  P_XY.map fun xy ↦ (xy.1, g xy.2)

/-- Definitional unfolding of `inputMarginal`. -/
lemma inputMarginal_def (P_XY : PMF (X × Y)) (g : Y → Z) :
    inputMarginal P_XY g = P_XY.map fun xy ↦ (xy.1, g xy.2) := rfl

/-- Characterization of `mem_support` for `inputMarginal`. -/
lemma mem_support_inputMarginal_iff {P_XY : PMF (X × Y)} {g : Y → Z} {x : X} {z : Z} :
    (x, z) ∈ (inputMarginal P_XY g).support ↔ ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 := by
  rw [inputMarginal_def, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨x', y'⟩, hxy', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨y', rfl, hxy'⟩
  · rintro ⟨y, rfl, hy⟩
    exact ⟨(x, y), hy, rfl⟩

/-- $n$-fold i.i.d. encoder observation distribution $P_{X, g(Y)}^n$ on
$\mathcal{X}^n \times \mathcal{Z}^n$. -/
def nInputPMF (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ) :
    PMF ((Fin n → X) × (Fin n → Z)) :=
  (PMF.pi fun _ : Fin n ↦ inputMarginal P_XY g).map
    (fun h ↦ (fun t ↦ (h t).1, fun t ↦ (h t).2))

/-- Definitional unfolding of `nInputPMF`. -/
lemma nInputPMF_def (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ) :
    nInputPMF P_XY g n = (PMF.pi fun _ : Fin n ↦ inputMarginal P_XY g).map
      (fun h ↦ (fun t ↦ (h t).1, fun t ↦ (h t).2)) := rfl

/-- Pointwise evaluation of `nInputPMF`. -/
@[simp, grind =] lemma nInputPMF_apply (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ)
    (x : Fin n → X) (z : Fin n → Z) :
    nInputPMF P_XY g n (x, z) = ∏ t : Fin n, inputMarginal P_XY g (x t, z t) := by
  classical
  rw [nInputPMF_def, PMF.map_apply, tsum_eq_single (fun t ↦ (x t, z t))]
  · simp [PMF.pi_apply]
  · intro f hf
    have hne : (x, z) ≠ (fun t ↦ (f t).1, fun t ↦ (f t).2) := fun h ↦ by
      apply hf
      funext t
      ext
      · exact (congrFun (congrArg Prod.fst h) t).symm
      · exact (congrFun (congrArg Prod.snd h) t).symm
    simp [hne]

/-- Support characterization for `nInputPMF`. -/
lemma mem_support_nInputPMF_iff {P_XY : PMF (X × Y)} {g : Y → Z} {n : ℕ}
    {x : Fin n → X} {z : Fin n → Z} :
    (x, z) ∈ (nInputPMF P_XY g n).support ↔
      ∀ t : Fin n, ∃ y : Y, g y = z t ∧ P_XY (x t, y) ≠ 0 := by
  rw [PMF.mem_support_iff, nInputPMF_apply, Finset.prod_ne_zero_iff]
  simp_rw [Finset.mem_univ, true_imp_iff, ← PMF.mem_support_iff, mem_support_inputMarginal_iff,
    PMF.mem_support_iff]

/-- Base-2 Shannon entropy of `nInputPMF P_XY g n` equals $n H_2(P_{X, g(Y)})$. -/
@[simp] theorem pmfEntropyBase_nInputPMF [Fintype X] [Fintype Z] (P_XY : PMF (X × Y))
    (g : Y → Z) (n : ℕ) :
    pmfEntropyBase 2 (nInputPMF P_XY g n) =
      (n : ℝ) * pmfEntropyBase 2 (inputMarginal P_XY g) := by
  have hinj : Function.Injective (fun h : Fin n → X × Z ↦ (fun t ↦ (h t).1, fun t ↦ (h t).2)) :=
    (prodFunEquiv n X Z).injective
  rw [nInputPMF_def, pmfEntropyBase_map_of_injective 2 _ hinj, pmfEntropyBase_pi_const]

/-- Splitting `Fin (m + n)` factors `nInputPMF P_XY g (m + n)` into the product of `m` and `n`
block distributions. -/
private lemma map_splitPairEquiv_nInputPMF (P_XY : PMF (X × Y)) (g : Y → Z) (m n : ℕ) :
    (nInputPMF P_XY g (m + n)).map (splitPairEquiv m n X Z) =
      (nInputPMF P_XY g m).prod (nInputPMF P_XY g n) := by
  classical
  ext ⟨p₁, p₂⟩
  rw [PMF.map_apply, PMF.prod_apply,
    tsum_eq_single ((splitPairEquiv m n X Z).symm (p₁, p₂))]
  · rw [ite_eq_left ((splitPairEquiv m n X Z).apply_symm_apply (p₁, p₂)).symm]
    change nInputPMF P_XY g (m + n)
        (Fin.addCases p₁.1 p₂.1, Fin.addCases p₁.2 p₂.2) =
      nInputPMF P_XY g m p₁ * nInputPMF P_XY g n p₂
    rw [nInputPMF_apply, Fin.prod_univ_add]
    rcases p₁ with ⟨x₁, z₁⟩
    rcases p₂ with ⟨x₂, z₂⟩
    rw [nInputPMF_apply, nInputPMF_apply]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]
  · intro u hu
    have hne : (p₁, p₂) ≠ splitPairEquiv m n X Z u := fun h ↦ by
      apply hu
      exact ((splitPairEquiv m n X Z).symm_apply_eq.mpr h).symm
    simp [hne]

end InputDistributions

/-! ### 2. Zero-Error Source Codes, Achievable Rates, and Optimal Rate -/

section ZeroErrorCodes

variable {X Y Z U : Type*}

/-- An $n$-shot prefix-free zero-error source code for computing $f(X_t, Y_t)$ with encoder side
information $g(Y_t)$ and decoder side information $Y_t$. -/
@[ext]
structure ZeroErrorCode (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ) where
  /-- Prefix-free binary encoder $\phi_e : \mathcal{X}^n \times \mathcal{Z}^n \to \{0, 1\}^*$. -/
  encode : (Fin n → X) × (Fin n → Z) → List Bool
  /-- Decoder $\phi_d : \mathcal{Y}^n \times \{0, 1\}^* \to \mathcal{U}^n$. -/
  decode : (Fin n → Y) × List Bool → (Fin n → U)
  /-- The codeword set $\phi_e(\mathcal{X}^n \times \mathcal{Z}^n)$ is prefix-free. -/
  prefixFree : IsPrefixFree (Set.range encode)
  /-- Zero-error decoding holds on every sequence in $\mathrm{supp}(P_{X, Y}^n)$. -/
  zeroError : ∀ (x : Fin n → X) (y : Fin n → Y),
    (∀ t : Fin n, P_XY (x t, y t) ≠ 0) →
    decode (y, encode (x, fun t ↦ g (y t))) = fun t ↦ f (x t, y t)

/-- Normalized expected codeword length $R_n = \frac{1}{n} \mathbb{E}[|\phi_e(X^n, g(Y)^n)|]$
in bits per source symbol. -/
def ZeroErrorCode.rate [Fintype X] [Fintype Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {n : ℕ} (C : ZeroErrorCode P_XY f g n) : ℝ :=
  expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) / (n : ℝ)

/-- Definitional unfolding of `ZeroErrorCode.rate`. -/
lemma ZeroErrorCode.rate_def [Fintype X] [Fintype Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {n : ℕ} (C : ZeroErrorCode P_XY f g n) :
    C.rate = expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) / (n : ℝ) :=
  rfl

/-- `ZeroErrorCode.rate` is always nonnegative. -/
theorem ZeroErrorCode.rate_nonneg [Fintype X] [Fintype Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {n : ℕ} (C : ZeroErrorCode P_XY f g n) : 0 ≤ C.rate :=
  div_nonneg (expectedCodeLength_nonneg _ _) (Nat.cast_nonneg _)

/-- A rate $R$ is **achievable** if there exists a sequence of $(n, R_n)$-zero-error source codes
for $n \ge 1$ with $\lim_{n \to \infty} R_n = R$. -/
def IsAchievableRate [Fintype X] [Fintype Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) (R : ℝ) : Prop :=
  ∃ code : ∀ n : ℕ, ZeroErrorCode P_XY f g (n + 1),
    Tendsto (fun n : ℕ ↦ (code n).rate) atTop (𝓝 R)

/-- Definitional unfolding of `IsAchievableRate`. -/
lemma isAchievableRate_def [Fintype X] [Fintype Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) (R : ℝ) :
    IsAchievableRate P_XY f g R =
      ∃ code : ∀ n : ℕ, ZeroErrorCode P_XY f g (n + 1),
        Tendsto (fun n : ℕ ↦ (code n).rate) atTop (𝓝 R) := rfl

/-- Unfolding equivalence for `IsAchievableRate`. -/
@[simp, grind =] lemma isAchievableRate_iff [Fintype X] [Fintype Z] (P_XY : PMF (X × Y))
    (f : X × Y → U) (g : Y → Z) (R : ℝ) :
    IsAchievableRate P_XY f g R ↔
      ∃ code : ∀ n : ℕ, ZeroErrorCode P_XY f g (n + 1),
        Tendsto (fun n : ℕ ↦ (code n).rate) atTop (𝓝 R) := Iff.rfl

/-- Every achievable rate is nonnegative. -/
theorem isAchievableRate_nonneg [Fintype X] [Fintype Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {R : ℝ} (hR : IsAchievableRate P_XY f g R) : 0 ≤ R := by
  obtain ⟨code, hlim⟩ := hR
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (code n).rate_nonneg)

/-- The **optimal rate** $R^* = \inf \{ R \ge 0 \mid R \text{ is achievable} \}$. -/
def optimalRate [Fintype X] [Fintype Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ IsAchievableRate P_XY f g R}

/-- Definitional unfolding of `optimalRate`. -/
lemma optimalRate_def [Fintype X] [Fintype Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) :
    optimalRate P_XY f g = sInf {R : ℝ | 0 ≤ R ∧ IsAchievableRate P_XY f g R} := rfl

/-- `optimalRate` is nonnegative. -/
theorem optimalRate_nonneg [Fintype X] [Fintype Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) : 0 ≤ optimalRate P_XY f g := by
  rw [optimalRate_def]
  exact Real.sInf_nonneg fun R hR ↦ hR.1

end ZeroErrorCodes

/-! ### 3. Characteristic Graph $G_{[n]}$ and General Asymptotic Rate Theorem -/

section CharacteristicGraph

variable {X Y Z U α : Type*}

/-- The **$n$-shot characteristic graph** $G_{[n]}$ on $\mathcal{X}^n \times \mathcal{Z}^n$:
$(x^n, z^n)$ and $(x'^n, z'^n)$ are adjacent iff $z^n = z'^n$ and there exists $y^n \in g^{-1}(z^n)$
such that $P_{X, Y}(x_t, y_t) P_{X, Y}(x'_t, y_t) > 0$ for all $t$ and
$f(x_t, y_t) \ne f(x'_t, y_t)$ for some $t$. -/
def charGraph (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ) :
    SimpleGraph ((Fin n → X) × (Fin n → Z)) where
  Adj v w := v.2 = w.2 ∧ ∃ y : Fin n → Y,
    (∀ t : Fin n, g (y t) = v.2 t) ∧
    (∀ t : Fin n, P_XY (v.1 t, y t) ≠ 0 ∧ P_XY (w.1 t, y t) ≠ 0) ∧
    (∃ t : Fin n, f (v.1 t, y t) ≠ f (w.1 t, y t))
  symm := ⟨by
    rintro ⟨x, z⟩ ⟨x', z'⟩ ⟨rfl, y, hy, hp, t, ht⟩
    exact ⟨rfl, y, hy, fun s ↦ ⟨(hp s).2, (hp s).1⟩, t, ht.symm⟩⟩
  loopless := ⟨by
    rintro ⟨x, z⟩ ⟨_, y, _, _, t, ht⟩
    exact ht rfl⟩

/-- Definitional unfolding of `charGraph`. -/
lemma charGraph_def (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ)
    (v w : (Fin n → X) × (Fin n → Z)) :
    (charGraph P_XY f g n).Adj v w = (v.2 = w.2 ∧ ∃ y : Fin n → Y,
      (∀ t : Fin n, g (y t) = v.2 t) ∧
      (∀ t : Fin n, P_XY (v.1 t, y t) ≠ 0 ∧ P_XY (w.1 t, y t) ≠ 0) ∧
      (∃ t : Fin n, f (v.1 t, y t) ≠ f (w.1 t, y t))) := rfl

/-- Adjacency characterization for `charGraph`. -/
@[simp, grind =] theorem charGraph_adj {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ}
    {v w : (Fin n → X) × (Fin n → Z)} :
    (charGraph P_XY f g n).Adj v w ↔ v.2 = w.2 ∧ ∃ y : Fin n → Y,
      (∀ t : Fin n, g (y t) = v.2 t) ∧
      (∀ t : Fin n, P_XY (v.1 t, y t) ≠ 0 ∧ P_XY (w.1 t, y t) ≠ 0) ∧
      (∃ t : Fin n, f (v.1 t, y t) ≠ f (w.1 t, y t)) := Iff.rfl

/-- Every zero-error source code induces a proper coloring of `charGraph P_XY f g n` onto its
finite codeword image. -/
def ZeroErrorCode.coloring [Fintype X] [Fintype Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {n : ℕ} (C : ZeroErrorCode P_XY f g n) :
    (charGraph P_XY f g n).Coloring ↥(Finset.univ.image C.encode) :=
  SimpleGraph.Coloring.mk
    (fun v ↦ ⟨C.encode v, Finset.mem_image_of_mem C.encode (Finset.mem_univ v)⟩)
    fun {v w} hvw heq ↦ by
      rcases v with ⟨x, z⟩
      rcases w with ⟨x', z'⟩
      obtain ⟨hz, y, hy, hp, t, ht⟩ := charGraph_adj.mp hvw
      dsimp only at hz hy hp ht
      subst hz
      have hz_eq : z = fun s ↦ g (y s) := funext fun s ↦ (hy s).symm
      have heq_code : C.encode (x, fun s ↦ g (y s)) = C.encode (x', fun s ↦ g (y s)) := by
        rw [← hz_eq]
        exact congrArg Subtype.val heq
      have h1 := C.zeroError x y fun s ↦ (hp s).1
      have h2 := C.zeroError x' y fun s ↦ (hp s).2
      rw [heq_code, h2] at h1
      exact ht (congrFun h1 t).symm

/-- Converse code-to-chromatic-entropy bound: any zero-error code `C` satisfies
$H_\chi(G_{[n]}) \le \mathbb{E}[|\phi_e(X^n, g(Y)^n)|]$. -/
theorem ZeroErrorCode.chromaticEntropy_le_expectedCodeLength [Fintype X] [Fintype Z]
    {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ} (C : ZeroErrorCode P_XY f g n) :
    chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) ≤
      expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) := by
  classical
  let c := C.coloring
  let q : PMF ↥(Finset.univ.image C.encode) := (nInputPMF P_XY g n).map c
  have hchi_le : chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) ≤
      pmfEntropyBase 2 q := chromaticEntropy_le (nInputPMF P_XY g n) c
  have hpf : IsPrefixFreeCode (Subtype.val : ↥(Finset.univ.image C.encode) → List Bool) := by
    refine ⟨Subtype.val_injective, ?_⟩
    have hrange : Set.range (Subtype.val : ↥(Finset.univ.image C.encode) → List Bool) =
        Set.range C.encode := by
      ext w
      simp only [Set.mem_range, Subtype.exists, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨v, hv⟩, rfl⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨w, ⟨v, hv⟩, rfl⟩⟩
    rw [hrange]
    exact C.prefixFree
  have hshannon : pmfEntropyBase 2 q ≤ expectedCodeLength q (fun w ↦ w.1.length) := by
    simpa [Fintype.card_bool] using hpf.pmfEntropyBase_le_expectedCodeLength (by simp) q
  have hq_toReal : ∀ w : ↥(Finset.univ.image C.encode),
      (q w).toReal = ∑ v : (Fin n → X) × (Fin n → Z),
        if w = c v then (nInputPMF P_XY g n v).toReal else 0 := fun w ↦ by
    have hq_sum : q w = ∑ v : (Fin n → X) × (Fin n → Z),
        if w = c v then nInputPMF P_XY g n v else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : w = c v <;> simp [hv]
    rw [hq_sum, ENNReal.toReal_sum fun v _ ↦ by
      split_ifs <;> simp [(nInputPMF P_XY g n).apply_ne_top _]]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hexp : expectedCodeLength q (fun w ↦ w.1.length) =
      expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) := by
    rw [expectedCodeLength_def, expectedCodeLength_def]
    simp_rw [hq_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single (c v)]
    · rw [ite_eq_left rfl]
      rfl
    · intro w _ hw; simp [hw]
    · intro hmem; exact absurd (Finset.mem_univ (c v)) hmem
  exact hchi_le.trans (hshannon.trans_eq hexp)

/-- Any zero-error code of blocklength $n$ satisfies $\frac{1}{n} H_\chi(G_{[n]}) \le R_n$. -/
theorem ZeroErrorCode.chromaticEntropy_div_le_rate [Fintype X] [Fintype Z]
    {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ}
    (C : ZeroErrorCode P_XY f g n) :
    chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) / (n : ℝ) ≤ C.rate :=
  div_le_div_of_nonneg_right C.chromaticEntropy_le_expectedCodeLength (Nat.cast_nonneg n)

/-- Direct coloring-to-code theorem: every proper finite coloring `c` of `charGraph P_XY f g n`
yields a zero-error prefix-free code whose expected codeword length lies in
$[H_2(c_\# P^n), H_2(c_\# P^n) + 1)$. -/
theorem exists_zeroErrorCode_of_coloring [Fintype X] [Fintype Z] [Fintype α]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ)
    (c : (charGraph P_XY f g n).Coloring α) :
    ∃ C : ZeroErrorCode P_XY f g n,
      pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) ≤
        expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) ∧
      expectedCodeLength (nInputPMF P_XY g n) (fun v ↦ (C.encode v).length) <
        pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) + 1 := by
  classical
  let p := nInputPMF P_XY g n
  let q := p.map c
  obtain ⟨code, hpf, hlo, hhi⟩ := exists_isPrefixFreeCode_support_sum_bounds
    (A := Bool) (by simp) q
  rw [Fintype.card_bool] at hlo hhi
  obtain ⟨v₀, hv₀⟩ := p.support_nonempty
  have hcv₀ : c v₀ ∈ q.support := (PMF.mem_support_map_iff c p (c v₀)).mpr ⟨v₀, hv₀, rfl⟩
  let encode : (Fin n → X) × (Fin n → Z) → List Bool := fun v ↦
    if hv : v ∈ p.support then
      code ⟨c v, (PMF.mem_support_map_iff c p (c v)).mpr ⟨v, hv, rfl⟩⟩
    else code ⟨c v₀, hcv₀⟩
  obtain ⟨xy₀, _⟩ := P_XY.support_nonempty
  let decode : (Fin n → Y) × List Bool → (Fin n → U) := fun (y, w) ↦
    if h : ∃ x : Fin n → X,
        (∀ t : Fin n, P_XY (x t, y t) ≠ 0) ∧ encode (x, fun t ↦ g (y t)) = w then
      fun t ↦ f (h.choose t, y t)
    else fun t ↦ f (xy₀.1, y t)
  have hrange : Set.range encode = Set.range code := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      dsimp only [encode]
      split_ifs with hv
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨k, rfl⟩
      have hk : k.1 ∈ q.support := k.2
      rw [PMF.mem_support_map_iff] at hk
      obtain ⟨v, hv, hcv⟩ := hk
      refine ⟨v, ?_⟩
      dsimp only [encode]
      rw [dite_eq_left hv]
      congr 1
      exact Subtype.ext hcv
  have hzero : ∀ (x : Fin n → X) (y : Fin n → Y),
      (∀ t : Fin n, P_XY (x t, y t) ≠ 0) →
      decode (y, encode (x, fun t ↦ g (y t))) = fun t ↦ f (x t, y t) := fun x y hp ↦ by
    have hex : ∃ x' : Fin n → X,
        (∀ t : Fin n, P_XY (x' t, y t) ≠ 0) ∧
          encode (x', fun t ↦ g (y t)) = encode (x, fun t ↦ g (y t)) :=
      ⟨x, hp, rfl⟩
    dsimp only [decode]
    rw [dite_eq_left hex]
    obtain ⟨hp', henc⟩ := hex.choose_spec
    set x' := hex.choose
    have hmem : (x, fun t ↦ g (y t)) ∈ p.support :=
      mem_support_nInputPMF_iff.mpr fun t ↦ ⟨y t, rfl, hp t⟩
    have hmem' : (x', fun t ↦ g (y t)) ∈ p.support :=
      mem_support_nInputPMF_iff.mpr fun t ↦ ⟨y t, rfl, hp' t⟩
    dsimp only [encode] at henc
    rw [dite_eq_left hmem', dite_eq_left hmem] at henc
    have hc_eq : c (x', fun t ↦ g (y t)) = c (x, fun t ↦ g (y t)) :=
      congrArg Subtype.val (hpf.injective henc)
    have hnot_adj : ¬ (charGraph P_XY f g n).Adj
        (x', fun t ↦ g (y t)) (x, fun t ↦ g (y t)) := fun hadj ↦ c.valid hadj hc_eq
    funext t
    by_contra hne
    exact hnot_adj (charGraph_adj.mpr ⟨rfl, y, fun _ ↦ rfl, fun s ↦ ⟨hp' s, hp s⟩, t, hne⟩)
  let C : ZeroErrorCode P_XY f g n :=
    { encode := encode
      decode := decode
      prefixFree := hrange ▸ hpf.isPrefixFree_range
      zeroError := hzero }
  have hexp_eq : expectedCodeLength p (fun v ↦ (C.encode v).length) =
      ∑ k : α, if hk : q k ≠ 0 then (q k).toReal * ((code ⟨k, hk⟩).length : ℝ) else 0 := by
    rw [expectedCodeLength_def]
    have h1 : (∑ v : (Fin n → X) × (Fin n → Z), (p v).toReal * ((encode v).length : ℝ)) =
        ∑ v : (Fin n → X) × (Fin n → Z), if hv : p v ≠ 0 then
          (p v).toReal * ((code ⟨c v, (PMF.mem_support_map_iff c p (c v)).mpr
            ⟨v, hv, rfl⟩⟩).length : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : p v = 0
      · simp [hv]
      · have hmem : v ∈ p.support := (p.mem_support_iff v).mpr hv
        simp only [hv, ne_eq, not_false_eq_true, ↓reduceDIte, encode, dite_eq_left hmem]
    have h2 : (∑ k : α, if hk : q k ≠ 0 then (q k).toReal * ((code ⟨k, hk⟩).length : ℝ) else 0) =
        ∑ k : α, ∑ v : (Fin n → X) × (Fin n → Z),
          if c v = k then if hv : p v ≠ 0 then
            (p v).toReal * ((code ⟨c v, (PMF.mem_support_map_iff c p (c v)).mpr
              ⟨v, hv, rfl⟩⟩).length : ℝ) else 0 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : q k = 0
      · rw [dite_eq_right (not_not.mpr hk)]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hcv hv
        · exfalso
          have hmem : c v ∈ q.support := (PMF.mem_support_map_iff c p (c v)).mpr ⟨v, hv, rfl⟩
          rw [hcv, PMF.mem_support_iff] at hmem
          exact hmem hk
        · rfl
        · rfl
      · rw [dite_eq_left hk]
        have hq_toReal : (q k).toReal = ∑ v with c v = k, (p v).toReal := by
          have hmap_sum : q k = ∑ v with c v = k, p v := by
            dsimp only [q]
            rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
            exact Finset.sum_congr rfl fun v _ ↦ by
              by_cases hcv : k = c v <;> simp [hcv, eq_comm]
          rw [hmap_sum, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
        rw [hq_toReal, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hcv : c v = k
        · subst hcv
          by_cases hv : p v = 0
          · simp [hv]
          · simp [hv]
        · simp [hcv]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single (c v)]
    · simp
    · intro k _ hkv; simp [hkv.symm]
    · intro hmem; exact absurd (Finset.mem_univ (c v)) hmem
  exact ⟨C, hexp_eq ▸ hlo, hexp_eq ▸ hhi⟩

/-- Subadditivity of $n \mapsto H_\chi(G_{[n]}, P_{X, g(Y)}^n)$ for all $m, n \in \mathbb{N}$. -/
theorem subadditive_chromaticEntropy_charGraph [Fintype X] [Fintype Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) :
    Subadditive (fun n : ℕ ↦ chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n)) := by
  intro m n
  dsimp only
  let e : ((Fin (m + n) → X) × (Fin (m + n) → Z)) ≃
      ((Fin m → X) × (Fin m → Z)) × ((Fin n → X) × (Fin n → Z)) := splitPairEquiv m n X Z
  let hom : charGraph P_XY f g (m + n) →g
      (charGraph P_XY f g m).orProd (charGraph P_XY f g n) :=
    { toFun := e
      map_rel' := by
        rintro ⟨x, z⟩ ⟨x', z'⟩ hadj
        obtain ⟨hz, y, hy, hp, t₀, ht₀⟩ := charGraph_adj.mp hadj
        dsimp only at hz hadj
        subst hz
        simp only [orProd_adj, charGraph_adj]
        refine Fin.addCases (fun i hi ↦ Or.inl ?_) (fun j hj ↦ Or.inr ?_) t₀ ht₀
        · exact ⟨rfl, fun s ↦ y (Fin.castAdd n s), fun s ↦ hy _,
            fun s ↦ ⟨(hp _).1, (hp _).2⟩, i, hi⟩
        · exact ⟨rfl, fun s ↦ y (Fin.natAdd m s), fun s ↦ hy _,
            fun s ↦ ⟨(hp _).1, (hp _).2⟩, j, hj⟩ }
  obtain ⟨c₁, hc₁⟩ := exists_coloring_eq_chromaticEntropy (charGraph P_XY f g m)
    (nInputPMF P_XY g m)
  obtain ⟨c₂, hc₂⟩ := exists_coloring_eq_chromaticEntropy (charGraph P_XY f g n)
    (nInputPMF P_XY g n)
  let c : (charGraph P_XY f g (m + n)).Coloring
      (((Fin m → X) × (Fin m → Z)) × ((Fin n → X) × (Fin n → Z))) :=
    (SimpleGraph.Coloring.orProd c₁ c₂).comp hom
  have hmap : (nInputPMF P_XY g (m + n)).map c =
      ((nInputPMF P_XY g m).map c₁).prod ((nInputPMF P_XY g n).map c₂) := by
    have hcomp : c = (Prod.map c₁ c₂) ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, map_splitPairEquiv_nInputPMF]
    ext ⟨a, b⟩
    rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
      tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hu : a = c₁ u <;> by_cases hv : b = c₂ v <;> simp [hu, hv, PMF.prod_apply]
  calc chromaticEntropy (charGraph P_XY f g (m + n)) (nInputPMF P_XY g (m + n))
      ≤ pmfEntropyBase 2 ((nInputPMF P_XY g (m + n)).map c) := chromaticEntropy_le _ c
    _ = pmfEntropyBase 2 ((nInputPMF P_XY g m).map c₁) +
          pmfEntropyBase 2 ((nInputPMF P_XY g n).map c₂) := by
        rw [hmap, pmfEntropyBase_prod]
    _ = chromaticEntropy (charGraph P_XY f g m) (nInputPMF P_XY g m) +
          chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) := by rw [hc₁, hc₂]

/-- **General optimal-rate theorem**:
$$R^* = \lim_{n \to \infty} \frac{1}{n} H_\chi(G_{[n]}, P_{X, g(Y)}^n).$$ -/
theorem tendsto_chromaticEntropy_charGraph_div_optimalRate [Fintype X] [Fintype Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) :
    Tendsto (fun n : ℕ ↦
        chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) / (n : ℝ))
      atTop (𝓝 (optimalRate P_XY f g)) := by
  obtain ⟨L, hL_mem, hL⟩ := Subadditive.tendsto_div_of_nonneg_of_le
    (subadditive_chromaticEntropy_charGraph P_XY f g) fun n _ ↦ by
      refine ⟨chromaticEntropy_nonneg _ _, ?_⟩
      have hle := chromaticEntropy_le_pmfEntropyBase (charGraph P_XY f g n) (nInputPMF P_XY g n)
      rwa [pmfEntropyBase_nInputPMF, mul_comm] at hle
  have hL_ach : IsAchievableRate P_XY f g L := by
    have hex : ∀ n : ℕ, ∃ C : ZeroErrorCode P_XY f g (n + 1),
        chromaticEntropy (charGraph P_XY f g (n + 1)) (nInputPMF P_XY g (n + 1)) /
            ((n + 1 : ℕ) : ℝ) ≤ C.rate ∧
          C.rate < chromaticEntropy (charGraph P_XY f g (n + 1)) (nInputPMF P_XY g (n + 1)) /
            ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy (charGraph P_XY f g (n + 1))
        (nInputPMF P_XY g (n + 1))
      obtain ⟨C, hlo, hhi⟩ := exists_zeroErrorCode_of_coloring P_XY f g (n + 1) c
      rw [hc] at hlo hhi
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      refine ⟨C, div_le_div_of_nonneg_right hlo hpos.le, ?_⟩
      rw [ZeroErrorCode.rate_def, ← add_div]
      exact div_lt_div_of_pos_right hhi hpos
    choose code hlo hhi using hex
    refine ⟨code, ?_⟩
    have hL_shift : Tendsto (fun n : ℕ ↦
        chromaticEntropy (charGraph P_XY f g (n + 1)) (nInputPMF P_XY g (n + 1)) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hupper : Tendsto (fun n : ℕ ↦
        chromaticEntropy (charGraph P_XY f g (n + 1)) (nInputPMF P_XY g (n + 1)) /
          ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
      simpa using hL_shift.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL_shift hupper hlo fun n ↦ (hhi n).le
  have hopt_le : optimalRate P_XY f g ≤ L :=
    csInf_le ⟨(0 : ℝ), fun _ h ↦ h.1⟩ ⟨hL_mem.1, hL_ach⟩
  have hle_opt : L ≤ optimalRate P_XY f g := by
    refine le_csInf ⟨L, hL_mem.1, hL_ach⟩ fun R ⟨_, code, hR⟩ ↦ ?_
    have hL_shift : Tendsto (fun n : ℕ ↦
        chromaticEntropy (charGraph P_XY f g (n + 1)) (nInputPMF P_XY g (n + 1)) /
          ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
      hL.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hL_shift hR
      (Eventually.of_forall fun n ↦ (code n).chromaticEntropy_div_le_rate)
  exact (le_antisymm hopt_le hle_opt) ▸ hL

end CharacteristicGraph

/-! ### 4. Active Non-Vacuity Witnesses -/

section Witnesses

variable {X Y Z U : Type*}

/-- Non-vacuity witness for `ZeroErrorCode` and `optimalRate`: when $f(x, y) = u_0$ is constant,
the constant empty-word code achieves optimal rate $0$. -/
theorem optimalRate_const_eq_zero [Fintype X] [Fintype Z] (P_XY : PMF (X × Y))
    (g : Y → Z) (u₀ : U) : optimalRate P_XY (fun _ ↦ u₀) g = 0 := by
  let code : ∀ n : ℕ, ZeroErrorCode P_XY (fun _ ↦ u₀) g (n + 1) := fun n ↦
    { encode := fun _ ↦ []
      decode := fun _ _ ↦ u₀
      prefixFree := by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _; rfl
      zeroError := fun _ _ _ ↦ rfl }
  have hr0 : ∀ n : ℕ, (code n).rate = 0 := fun n ↦ by simp [code, ZeroErrorCode.rate_def]
  have hle : optimalRate P_XY (fun _ ↦ u₀) g ≤ 0 := by
    refine csInf_le ⟨(0 : ℝ), fun _ h ↦ h.1⟩ ⟨le_rfl, code, ?_⟩
    simp_rw [hr0]
    exact tendsto_const_nhds
  exact le_antisymm hle (optimalRate_nonneg P_XY (fun _ ↦ u₀) g)

/-- Non-vacuity witness on `Bool × Bool`: when $P_{X, Y}$ is uniform on `Bool × Bool`,
$f(x, y) = x$, and $g(y) = \mathrm{false}$, the 1-bit code `x ↦ [x]` is a genuine
`(1, 1)`-zero-error source code. -/
theorem bool_id_zeroErrorCode_witness :
    let P_XY : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
    ∃ C : ZeroErrorCode P_XY Prod.fst (fun _ : Bool ↦ false) 1, C.rate = 1 := by
  intro P_XY
  let C : ZeroErrorCode P_XY Prod.fst (fun _ : Bool ↦ false) 1 :=
    { encode := fun p ↦ [p.1 0]
      decode := fun (_, w) _ ↦ match w with | [b] => b | _ => false
      prefixFree := by
        rintro _ ⟨⟨x₁, _⟩, rfl⟩ _ ⟨⟨x₂, _⟩, rfl⟩ ⟨t, ht⟩
        cases h1 : x₁ 0 <;> cases h2 : x₂ 0 <;> simp [h1, h2] at ht ⊢
      zeroError := fun x y _ ↦ by
        funext i
        rw [Fin.eq_zero i] }
  refine ⟨C, ?_⟩
  rw [ZeroErrorCode.rate_def, Nat.cast_one, div_one, expectedCodeLength_def]
  have hlen : ∀ v : (Fin 1 → Bool) × (Fin 1 → Bool), ((C.encode v).length : ℝ) = 1 := fun v ↦ by
    simp [C]
  simp_rw [hlen, mul_one, PMF.sum_toReal_eq_one]

end Witnesses

end Papers.arxiv_2211_03649

end
