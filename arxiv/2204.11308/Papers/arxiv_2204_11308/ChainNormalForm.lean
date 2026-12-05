module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11308.AlternatingWords

import Mathlib.Tactic.Group

/-!
# Chain Normal Forms and Pure-Power Classification for Right Distributivity

This module handles the pure-$y$-power branch ($m = 0$) and builds the alternating chain normal-form
machinery used in the $m \ge 1$ right-distributivity analysis of `generalWord ε w`, formalized in
Lean with standard axioms.

Specifically, it provides:
1. The pure-$y$-power classification `right_distrib_of_zero_zpow` showing that right
   self-distributivity on $F(a, b, d, z_1, \dots, z_n)$ for $w = y^q$ forces either
   `coreWord n` or `conjPowerWord n s`.
2. The free-group subgroup embedding $\kappa : \mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n \to
   \mathrm{Fin}\,3 \oplus \mathrm{Fin}\,n$ (`κMap`) avoiding the middle generator $b$, the
   projections `projH`, `projA`, `projD`, and the commutator-separation lemma `rb_mul_lb_ne_one`.
3. The alternating power-decomposition record `AltPowerDecomp` (with concrete instantiations
   `altPowerDecompB0` and `altPowerDecompB`) and the two-chain normal-form theorems
   `exists_chainAlt` and `exists_twoChainAlt`.

## Main declarations

- `Papers.arxiv_2204_11308.right_distrib_of_zero_zpow`: classification of pure $y$-power words
  $w = y^q$ satisfying right self-distributivity.
- `Papers.arxiv_2204_11308.κMap` (`κMap_def`), `Papers.arxiv_2204_11308.aK`,
  `Papers.arxiv_2204_11308.dK`, `Papers.arxiv_2204_11308.embH`,
  `Papers.arxiv_2204_11308.projH`, `Papers.arxiv_2204_11308.projA`,
  `Papers.arxiv_2204_11308.projD`, `Papers.arxiv_2204_11308.midCore`,
  `Papers.arxiv_2204_11308.midPairs`: subgroup maps, projections, and inner alternating core.
- `Papers.arxiv_2204_11308.AltPowerDecomp`, `Papers.arxiv_2204_11308.altPowerDecompB0`,
  `Papers.arxiv_2204_11308.altPowerDecompB`, `Papers.arxiv_2204_11308.chainVal`,
  `Papers.arxiv_2204_11308.exists_twoChainAlt`: alternating chain normal form for products of
  sandwich powers.

## Source correspondence

`main.tex`:
- Section 2, Cases 1 and 2.1 (lines 135--142): pure $y$-power branch (`right_distrib_of_zero_zpow`).
- Section 2, Cases 2.2--5 (lines 144--333): normal-form calculus on free generators
  $a, b, d, z_1, \dots, z_n$ (`AltPowerDecomp`, `exists_twoChainAlt`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_11308

/-! ### Section 1: Pure $y$-Powers ($m = 0$) -/

/-- Normal-form expansion of `generalWord ε (y ^ q)` as $y^{1 - q - \varepsilon} x^\varepsilon
y^q$. -/
theorem generalWord_of_zero_zpow {n : ℕ} (ε q : ℤ) :
    generalWord ε ((FreeGroup.of 0 : FreeGroup (Fin (n + 1))) ^ q) =
      (genY n) ^ (1 - q - ε) * (genX n) ^ ε * (genY n) ^ q := by
  rw [generalWord_def, map_zpow, yzEmbed_of_zero]; group

/-- Right self-distributivity of `generalWord ε (y ^ q)` on
$\mathrm{FreeGroup}(\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,n)$ forces either `coreWord n` or
`conjPowerWord n s`. -/
theorem right_distrib_of_zero_zpow {n : ℕ} (ε q : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hq3 : ∀ x y z : FreeGroup (Fin 3 ⊕ Fin n),
      verbalOpN (generalWord ε (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i)) x y) z =
      verbalOpN (generalWord ε (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i)) x z)
        (verbalOpN (generalWord ε (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i)) y z)) :
    generalWord ε (FreeGroup.of 0 ^ q) = coreWord n ∨
      ∃ s : ℤ, generalWord ε (FreeGroup.of 0 ^ q) = conjPowerWord n s := by
  rcases hε with rfl | rfl
  · exact Or.inr ⟨q, by rw [generalWord_of_zero_zpow, conjPowerWord_def]; group⟩
  · refine Or.inl ?_
    let a : FreeGroup (Fin 3 ⊕ Fin n) := FreeGroup.of (Sum.inl 0)
    let d : FreeGroup (Fin 3 ⊕ Fin n) := FreeGroup.of (Sum.inl 2)
    have hop : ∀ x y : FreeGroup (Fin 3 ⊕ Fin n),
        verbalOpN (generalWord (-1) (FreeGroup.of 0 ^ q)) (fun i ↦ FreeGroup.of (Sum.inr i)) x y =
          y ^ (2 - q) * x⁻¹ * y ^ q := fun x y ↦ by
      rw [generalWord_of_zero_zpow]
      simp only [verbalOpN_mul, verbalOpN_zpow, verbalOpN_genY, verbalOpN_genX]; group
    have heval := hq3 a 1 d
    rw [hop a 1, hop _ d, hop a d, hop 1 d, hop _ _,
      show d ^ (2 - q) * ((1 : FreeGroup (Fin 3 ⊕ Fin n)) ^ (2 - q) * a⁻¹ * 1 ^ q)⁻¹ * d ^ q =
        d ^ (2 - q) * a * d ^ q by group,
      show d ^ (2 - q) * (1 : FreeGroup (Fin 3 ⊕ Fin n))⁻¹ * d ^ q = d ^ (2 : ℤ) by group,
      ← zpow_mul, ← zpow_mul,
      show d ^ (2 * (2 - q)) * (d ^ (2 - q) * a⁻¹ * d ^ q)⁻¹ * d ^ (2 * q) =
        d ^ (4 - 3 * q) * a * d ^ (3 * q - 2) by group] at heval
    have hcomm : d ^ (2 * q - 2) * a = a * d ^ (2 * q - 2) := by
      calc d ^ (2 * q - 2) * a
          = d ^ (3 * q - 4) * (d ^ (2 - q) * a * d ^ q) * d ^ (-q) := by group
        _ = d ^ (3 * q - 4) * (d ^ (4 - 3 * q) * a * d ^ (3 * q - 2)) * d ^ (-q) := by rw [heval]
        _ = a * d ^ (2 * q - 2) := by group
    have hq1 : 2 * q - 2 = 0 := by
      by_contra hk
      let ι₀ : Unit → Fin 3 ⊕ Fin n := fun _ ↦ Sum.inl 0
      have hL : d ^ (2 * q - 2) * a =
          altProd ι₀ (Sum.inl 2) 1 [(2 * q - 2, FreeGroup.of ())] := by
        simp [altProd_cons, altProd_nil, d, a, ι₀]
      have hR : a * d ^ (2 * q - 2) =
          altProd ι₀ (Sum.inl 2) (FreeGroup.of ()) [(2 * q - 2, 1)] := by
        simp [altProd_cons, altProd_nil, d, a, ι₀]
      rw [hL, hR] at hcomm
      exact FreeGroup.one_ne_of () ((altProd_eq_iff (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [ι₀])
        (isAltNormal_singleton hk _) (isAltNormal_singleton hk _)).mp hcomm).1
    have hq : q = 1 := by omega
    subst hq; rw [generalWord_of_zero_zpow, coreWord_def]; group

/-! ### Section 2: Subgroup Embeddings, Projections, and Inner Core -/

/-- Index injection $\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n \hookrightarrow
\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,n$ sending $(0, 1)$ to $(a, d)$ and avoiding the middle
generator $b = \mathrm{inl}\,1$. -/
@[expose] def κMap {n : ℕ} : Fin 2 ⊕ Fin n → Fin 3 ⊕ Fin n :=
  Sum.elim (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inl 2)) Sum.inr

/-- Definitional equality for `κMap`. -/
theorem κMap_def {n : ℕ} :
    κMap (n := n) = Sum.elim (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inl 2)) Sum.inr := rfl

/-- Injectivity of `κMap`. -/
theorem κMap_injective {n : ℕ} : Function.Injective (κMap (n := n)) := by
  rintro (i | i) (j | j)
  · refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro _; rfl
    · simp [κMap]
    · simp [κMap]
    · intro _; exact congrArg (Sum.inl ∘ Fin.succ) (Subsingleton.elim i' j')
  · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [κMap]
  · refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [κMap]
  · intro h; exact congrArg Sum.inr (Sum.inr.inj h)

/-- `κMap` never hits the middle generator `Sum.inl 1`. -/
theorem κMap_ne_b {n : ℕ} (x : Fin 2 ⊕ Fin n) : κMap x ≠ Sum.inl 1 := by
  rcases x with i | i
  · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [κMap]
  · simp [κMap]

/-- First generator $a_K$ in $\mathrm{FreeGroup}(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n)$. -/
@[expose] def aK {n : ℕ} : FreeGroup (Fin 2 ⊕ Fin n) := FreeGroup.of (Sum.inl 0)

/-- Second generator $d_K$ in $\mathrm{FreeGroup}(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n)$. -/
@[expose] def dK {n : ℕ} : FreeGroup (Fin 2 ⊕ Fin n) := FreeGroup.of (Sum.inl 1)

/-- Definitional equality for `dK`. -/
theorem dK_def {n : ℕ} : dK (n := n) = FreeGroup.of (Sum.inl 1) := rfl

/-- Canonical embedding of parameter words into
$\mathrm{FreeGroup}(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n)$. -/
@[expose] def embH {n : ℕ} (u : FreeGroup (Fin n)) : FreeGroup (Fin 2 ⊕ Fin n) :=
  FreeGroup.map Sum.inr u

/-- Definitional equality for `embH`. -/
theorem embH_def {n : ℕ} (u : FreeGroup (Fin n)) : embH u = FreeGroup.map Sum.inr u := rfl

/-- Homomorphic projection forgetting $a_K, d_K$ onto $\mathrm{FreeGroup}(\mathrm{Fin}\,n)$. -/
@[expose] def projH {n : ℕ} : FreeGroup (Fin 2 ⊕ Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)

/-- Exponent-sum projection onto the $a_K$ generator. -/
@[expose] def projA {n : ℕ} : FreeGroup (Fin 2 ⊕ Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (Sum.elim (Fin.cases (Multiplicative.ofAdd 1) (fun _ ↦ 1)) (fun _ ↦ 1))

/-- Exponent-sum projection onto the $d_K$ generator. -/
@[expose] def projD {n : ℕ} : FreeGroup (Fin 2 ⊕ Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift (Sum.elim (Fin.cases 1 (fun _ ↦ Multiplicative.ofAdd 1)) (fun _ ↦ 1))

/-- `projH` kills `aK`. -/
@[simp] theorem projH_aK {n : ℕ} : projH (aK (n := n)) = 1 := FreeGroup.lift_apply_of

/-- `projH` kills `dK`. -/
@[simp] theorem projH_dK {n : ℕ} : projH (dK (n := n)) = 1 := FreeGroup.lift_apply_of

/-- `projH` is left inverse to `embH`. -/
@[simp] theorem projH_embH {n : ℕ} (u : FreeGroup (Fin n)) : projH (embH u) = u :=
  DFunLike.congr_fun (by ext i; simp [projH] : (projH (n := n)).comp _ = MonoidHom.id _) u

/-- `projA` maps `aK` to `1` in `Multiplicative ℤ`. -/
@[simp] theorem projA_aK {n : ℕ} : projA (aK (n := n)) = Multiplicative.ofAdd 1 :=
  FreeGroup.lift_apply_of

/-- `projA` kills `dK`. -/
@[simp] theorem projA_dK {n : ℕ} : projA (dK (n := n)) = 1 := FreeGroup.lift_apply_of

/-- `projA` kills `embH u`. -/
@[simp] theorem projA_embH {n : ℕ} (u : FreeGroup (Fin n)) : projA (embH u) = 1 :=
  DFunLike.congr_fun (by ext i; simp [projA] : (projA (n := n)).comp _ = 1) u

/-- `projD` kills `aK`. -/
@[simp] theorem projD_aK {n : ℕ} : projD (aK (n := n)) = 1 := FreeGroup.lift_apply_of

/-- `projD` maps `dK` to `1` in `Multiplicative ℤ`. -/
@[simp] theorem projD_dK {n : ℕ} : projD (dK (n := n)) = Multiplicative.ofAdd 1 :=
  FreeGroup.lift_apply_of

/-- `projD` kills `embH u`. -/
@[simp] theorem projD_embH {n : ℕ} (u : FreeGroup (Fin n)) : projD (embH u) = 1 :=
  DFunLike.congr_fun (by ext i; simp [projD] : (projD (n := n)).comp _ = 1) u

/-- Inner alternating core word $u_1 d_K^{q_1} \cdots d_K^{q_{m-1}} u_m$ inside
$\mathrm{FreeGroup}(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,n)$. -/
@[expose] def midCore {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) :
    FreeGroup (Fin 2 ⊕ Fin n) :=
  (s_mid.map fun p ↦ embH p.1 * dK ^ p.2).prod * embH u_m

/-- Definitional equality for `midCore`. -/
theorem midCore_def {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) :
    midCore s_mid u_m = (s_mid.map fun p ↦ embH p.1 * dK ^ p.2).prod * embH u_m := rfl

/-- `projA` kills every `midCore`. -/
@[simp] theorem projA_midCore {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u_m : FreeGroup (Fin n)) : projA (midCore s_mid u_m) = 1 := by
  induction s_mid with
  | nil => simp [midCore]
  | cons p tl ih =>
    rw [show midCore (p :: tl) u_m = embH p.1 * dK ^ p.2 * midCore tl u_m by
      simp [midCore, mul_assoc], map_mul, map_mul, projA_embH, map_zpow, projA_dK, ih]; simp

/-- Regroups `(s_mid, u_m)` into a leading $\mathrm{FreeGroup}(\mathrm{Fin}\,n)$ factor and
`altProd`-style `(ℤ × FreeGroup (Fin n))` pairs. -/
@[expose] def midPairs {n : ℕ} :
    List (FreeGroup (Fin n) × ℤ) → FreeGroup (Fin n) →
      FreeGroup (Fin n) × List (ℤ × FreeGroup (Fin n))
  | [], u_m => (u_m, [])
  | (u₁, q₁) :: tl, u_m => let r := midPairs tl u_m; (u₁, (q₁, r.1) :: r.2)

/-- Expresses `midCore s_mid u_m` as an `altProd` with base letter `Sum.inl 1` (`dK`). -/
theorem midCore_eq_altProd {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u_m : FreeGroup (Fin n)) :
    midCore s_mid u_m =
      altProd Sum.inr (Sum.inl 1) (midPairs s_mid u_m).1 (midPairs s_mid u_m).2 := by
  induction s_mid with
  | nil => simp [midCore, midPairs, embH]
  | cons p tl ih =>
    rcases p with ⟨u₁, q₁⟩; simp only [midCore, List.map_cons, List.prod_cons, mul_assoc]
    change embH u₁ * (dK ^ q₁ * midCore tl u_m) = _
    rw [ih, midPairs, altProd_cons, embH, dK, mul_assoc]

/-- Nontriviality and length properties of `midPairs s_mid u_m`. -/
theorem midPairs_props {n : ℕ} {s_mid : List (FreeGroup (Fin n) × ℤ)}
    {u_m : FreeGroup (Fin n)} (hs : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) (hu_m : u_m ≠ 1) :
    (midPairs s_mid u_m).1 ≠ 1 ∧ (midPairs s_mid u_m).2.length = s_mid.length ∧
      ∀ q ∈ (midPairs s_mid u_m).2, q.1 ≠ 0 ∧ q.2 ≠ 1 := by
  induction s_mid with
  | nil => simp [midPairs, hu_m]
  | cons p tl ih =>
    rcases p with ⟨u₁, q₁⟩; obtain ⟨hu₁, hq₁⟩ := hs (u₁, q₁) List.mem_cons_self
    obtain ⟨h1, hlen, hall⟩ := ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    exact ⟨hu₁, by simp [midPairs, hlen], fun q hq ↦
      (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hq₁, h1⟩) (hall q)⟩

private theorem midCore_mul_dK_ne {n : ℕ} {s_mid : List (FreeGroup (Fin n) × ℤ)}
    {u_m : FreeGroup (Fin n)} (hs : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) (hu_m : u_m ≠ 1) :
    midCore s_mid u_m * dK ≠ dK * midCore s_mid u_m := by
  obtain ⟨h1, _, hall⟩ := midPairs_props hs hu_m
  let u₀ := (midPairs s_mid u_m).1; let ps := (midPairs s_mid u_m).2
  have hL : midCore s_mid u_m * dK = altProd Sum.inr (Sum.inl 1) u₀ (ps ++ [(1, 1)]) := by
    rw [midCore_eq_altProd, altProd_def, altProd_def]; simp [dK, u₀, ps, mul_assoc]
  have hR : dK * midCore s_mid u_m = altProd Sum.inr (Sum.inl 1) 1 ((1, u₀) :: ps) := by
    rw [midCore_eq_altProd, altProd_cons]; simp [dK, u₀, ps]
  have hnL : IsAltNormal (ps ++ [(1, 1)]) := ⟨fun q hq ↦ (List.mem_append.mp hq).elim
      (fun h ↦ (hall q h).1) (fun h ↦ by rw [List.mem_singleton.mp h]; simp),
    fun q hq ↦ (hall q (by rwa [List.dropLast_concat] at hq)).2⟩
  have hnR : IsAltNormal ((1, u₀) :: ps) := isAltNormal_cons.mpr ⟨by simp, fun _ ↦ h1,
    ⟨fun q hq ↦ (hall q hq).1, fun q hq ↦ (hall q (List.mem_of_mem_dropLast hq)).2⟩⟩
  intro heq; rw [hL, hR] at heq
  exact h1 ((altProd_eq_iff Sum.inr_injective (fun _ ↦ by simp) hnL hnR).mp heq).1

/-- Seam non-triviality $R_B L_B \ne 1$ for the sandwich conjugate in `altPowerDecompB`. -/
theorem rb_mul_lb_ne_one {n : ℕ} {ε q₀ q_m : ℤ} (hε : ε = 1 ∨ ε = -1)
    {s_mid : List (FreeGroup (Fin n) × ℤ)} {u_m : FreeGroup (Fin n)}
    (hs : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) (hu_m : u_m ≠ 1) :
    (dK ^ q₀ * (midCore s_mid u_m * dK ^ q_m)) *
      (dK * (midCore s_mid u_m * dK ^ q_m)⁻¹ * dK ^ (-q₀ - ε)) ≠ 1 := by
  set R := midCore s_mid u_m * dK ^ q_m; intro heq; rcases hε with rfl | rfl
  · have hcomm : R * dK = dK * R := by
      calc R * dK = dK ^ (-q₀) * ((dK ^ q₀ * R) * (dK * R⁻¹ * dK ^ (-q₀ - 1))) *
              dK ^ (q₀ + 1) * R := by group
        _ = dK ^ (-q₀) * 1 * dK ^ (q₀ + 1) * R := by rw [heq]
        _ = dK * R := by group
    exact midCore_mul_dK_ne hs hu_m <| by
      calc midCore s_mid u_m * dK = (midCore s_mid u_m * dK ^ q_m * dK) * dK ^ (-q_m) := by group
        _ = (dK * (midCore s_mid u_m * dK ^ q_m)) * dK ^ (-q_m) := by rw [hcomm]
        _ = dK * midCore s_mid u_m := by group
  · have hd := congrArg (Multiplicative.toAdd ∘ projD) heq
    simp only [Function.comp_apply, map_one, map_mul, map_inv, map_zpow, projD_dK, toAdd_mul,
      toAdd_zpow, toAdd_inv, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at hd; omega

/-! ### Section 3: Alternating Power Decomposition and Two-Chain Normal Forms -/

/-- Normal-form decomposition of all integer powers $g^e$ ($e \ne 0$) of an element $g$ inside
$\mathrm{FreeGroup}(\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,n)$ relative to $\kappa(\mathrm{Fin}\,2
\oplus \mathrm{Fin}\,n) * \langle b \rangle$. -/
structure AltPowerDecomp {n : ℕ} (g : FreeGroup (Fin 3 ⊕ Fin n))
    (H_left : FreeGroup (Fin n)) where
  /-- Leading $\kappa$-factor and syllable list for `g ^ e` when `e ≠ 0`. -/
  pieces : (e : ℤ) → e ≠ 0 → FreeGroup (Fin 2 ⊕ Fin n) × List (ℤ × FreeGroup (Fin 2 ⊕ Fin n))
  /-- Syllable count of `g ^ e` (`0` at `e = 0`). -/
  len : ℤ → ℕ
  /-- Trailing $\kappa$-factor of `g ^ e`. -/
  lastPiece : ℤ → FreeGroup (Fin 2 ⊕ Fin n)
  /-- `len 0 = 0`. -/
  len_zero : len 0 = 0
  /-- `g ^ e` equals the corresponding `altProd`. -/
  eq_altProd : ∀ e (he : e ≠ 0), g ^ e = altProd κMap (Sum.inl 1) (pieces e he).1 (pieces e he).2
  /-- Nonemptiness of `(pieces e he).2`. -/
  ne_nil : ∀ e (he : e ≠ 0), (pieces e he).2 ≠ []
  /-- Normality of `(pieces e he).2`. -/
  normal : ∀ e (he : e ≠ 0), IsAltNormal (pieces e he).2
  /-- Length matches `len e`. -/
  length_eq : ∀ e (he : e ≠ 0), (pieces e he).2.length = len e
  /-- Trailing $\kappa$-factor matches `lastPiece e`. -/
  last_eq : ∀ e (he : e ≠ 0), ((pieces e he).2.getLast (ne_nil e he)).2 = lastPiece e
  /-- `projH` of the leading factor equals `H_left`. -/
  projH_fst : ∀ e (he : e ≠ 0), projH (pieces e he).1 = H_left
  /-- `projH` of `lastPiece e` equals `H_left⁻¹`. -/
  projH_last : ∀ e (_ : e ≠ 0), projH (lastPiece e) = H_left⁻¹
  /-- `projA` kills the leading factor. -/
  projA_fst : ∀ e (he : e ≠ 0), projA (pieces e he).1 = 1
  /-- `projA` kills `lastPiece e`. -/
  projA_last : ∀ e (_ : e ≠ 0), projA (lastPiece e) = 1

/-- Indicator `0` if `e = 0`, else `1`. -/
@[expose] def nzNat (e : ℤ) : ℕ := if e = 0 then 0 else 1

/-- Definitional equality for `nzNat`. -/
theorem nzNat_def (e : ℤ) : nzNat e = if e = 0 then 0 else 1 := rfl

/-- Lower bound `nzNat x ≤ x.natAbs`. -/
theorem nzNat_le_natAbs (x : ℤ) : nzNat x ≤ x.natAbs := by
  by_cases hx : x = 0; · simp [nzNat, hx]
  simp only [nzNat, hx, ↓reduceIte]; exact Int.natAbs_pos.mpr hx

/-- Canonical `AltPowerDecomp` for the middle generator $b = \mathrm{of}(\mathrm{inl}\,1)$. -/
@[expose] def altPowerDecompB0 {n : ℕ} :
    AltPowerDecomp (FreeGroup.of (Sum.inl 1) : FreeGroup (Fin 3 ⊕ Fin n)) 1 :=
  ⟨fun e _ ↦ (1, [(e, 1)]), nzNat, fun _ ↦ 1, rfl,
    fun _ _ ↦ by simp [altProd_cons, altProd_nil],
    fun _ _ ↦ List.cons_ne_nil _ _, fun _ he ↦ isAltNormal_singleton he 1,
    fun e he ↦ by simp [nzNat, he], fun _ _ ↦ rfl, fun _ _ ↦ map_one _, fun _ _ ↦ by simp,
    fun _ _ ↦ map_one _, fun _ _ ↦ map_one _⟩

/-- `altPowerDecompB0.len` equals `nzNat`. -/
@[simp] theorem altPowerDecompB0_len {n : ℕ} (e : ℤ) :
    (altPowerDecompB0 (n := n)).len e = nzNat e := rfl

/-- `altPowerDecompB0.lastPiece` equals `1`. -/
@[simp] theorem altPowerDecompB0_lastPiece {n : ℕ} (e : ℤ) :
    (altPowerDecompB0 (n := n)).lastPiece e = 1 := rfl

private theorem sandwich_pow_succ {n : ℕ} (L M : FreeGroup (Fin 2 ⊕ Fin n)) (e : ℤ) (k : ℕ) :
    (FreeGroup.map κMap L * FreeGroup.of (Sum.inl 1) ^ e * FreeGroup.map κMap M) ^ (k + 1) =
      altProd κMap (Sum.inl 1) L (List.replicate k (e, M * L) ++ [(e, M)]) := by
  induction k with
  | zero => simp [altProd_cons, altProd_nil, mul_assoc]
  | succ k ih =>
    rw [pow_succ, ih]
    have hmul := altProd_mul_altProd κMap (Sum.inl 1) L
      (s₁ := List.replicate k (e, M * L) ++ [(e, M)]) (by simp) L [(e, M)]
    have hmod : modifyLast (List.replicate k (e, M * L) ++ [(e, M)]) (· * L) =
        List.replicate (k + 1) (e, M * L) := by
      clear * -; induction k with
      | zero => rfl
      | succ m ihm =>
        cases m with | zero => rfl | succ m' => exact congrArg ((e, M * L) :: ·) ihm
    rw [hmod] at hmul; simpa [altProd_cons, altProd_nil, mul_assoc] using hmul

/-- Canonical `AltPowerDecomp` for a sandwich element $\kappa(L_B) b^\varepsilon \kappa(R_B)$
with $R_B L_B \ne 1$. -/
@[expose] def altPowerDecompB {n : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {L_B R_B : FreeGroup (Fin 2 ⊕ Fin n)} (hRL : R_B * L_B ≠ 1)
    {H_R : FreeGroup (Fin n)} (hHL : projH L_B = H_R⁻¹) (hHR : projH R_B = H_R)
    (hAL : projA L_B = 1) (hAR : projA R_B = 1) :
    AltPowerDecomp (FreeGroup.map κMap L_B * FreeGroup.of (Sum.inl 1) ^ ε * FreeGroup.map κMap R_B)
      H_R⁻¹ where
  pieces e _ :=
    if 0 < e then (L_B, List.replicate (e.natAbs - 1) (ε, R_B * L_B) ++ [(ε, R_B)])
    else (R_B⁻¹, List.replicate (e.natAbs - 1) (-ε, L_B⁻¹ * R_B⁻¹) ++ [(-ε, L_B⁻¹)])
  len e := e.natAbs
  lastPiece e := if 0 < e then R_B else L_B⁻¹
  len_zero := rfl
  eq_altProd e he := by
    have := Int.natAbs_pos.mpr he; split_ifs with hpos
    · conv_lhs => rw [show e = (((e.natAbs - 1) + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact sandwich_pow_succ L_B R_B ε (e.natAbs - 1)
    · conv_lhs =>
        rw [show e = -((((e.natAbs - 1) + 1 : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast,
          ← inv_pow, show (FreeGroup.map κMap L_B * FreeGroup.of (Sum.inl 1) ^ ε *
            FreeGroup.map κMap R_B)⁻¹ = FreeGroup.map κMap R_B⁻¹ * FreeGroup.of (Sum.inl 1) ^ (-ε) *
              FreeGroup.map κMap L_B⁻¹ by simp only [mul_inv_rev, ← zpow_neg, ← map_inv, mul_assoc]]
      exact sandwich_pow_succ R_B⁻¹ L_B⁻¹ (-ε) (e.natAbs - 1)
  ne_nil e _ := by split_ifs <;> simp
  normal e _ := by
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
    split_ifs with hpos
    · exact ⟨fun p hp ↦ (List.mem_append.mp hp).elim (fun h ↦ List.eq_of_mem_replicate h ▸ hε0)
        (fun h ↦ (List.mem_singleton.mp h) ▸ hε0),
        fun p hp ↦ List.eq_of_mem_replicate (by rwa [List.dropLast_concat] at hp) ▸ hRL⟩
    · refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h ↦ List.eq_of_mem_replicate h ▸ neg_ne_zero.mpr hε0)
        (fun h ↦ (List.mem_singleton.mp h) ▸ neg_ne_zero.mpr hε0), ?_⟩
      intro p hp
      have hp' := List.eq_of_mem_replicate (by rwa [List.dropLast_concat] at hp)
      rw [hp', ← mul_inv_rev]; exact inv_ne_one.mpr hRL
  length_eq e he := by have := Int.natAbs_pos.mpr he; split_ifs <;> simp <;> omega
  last_eq e _ := by split_ifs <;> simp
  projH_fst e _ := by split_ifs <;> simp [hHL, hHR]
  projH_last e _ := by split_ifs <;> simp [hHL, hHR]
  projA_fst e _ := by split_ifs <;> simp [hAL, hAR]
  projA_last e _ := by split_ifs <;> simp [hAL, hAR]

/-- `altPowerDecompB.len` equals `e.natAbs`. -/
@[simp] theorem altPowerDecompB_len {n : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {L_B R_B : FreeGroup (Fin 2 ⊕ Fin n)} (hRL : R_B * L_B ≠ 1)
    {H_R : FreeGroup (Fin n)} (hHL : projH L_B = H_R⁻¹) (hHR : projH R_B = H_R)
    (hAL : projA L_B = 1) (hAR : projA R_B = 1) (e : ℤ) :
    (altPowerDecompB hε hRL hHL hHR hAL hAR).len e = e.natAbs := rfl

/-- Positive evaluation of `altPowerDecompB.lastPiece`. -/
theorem altPowerDecompB_lastPiece_pos {n : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {L_B R_B : FreeGroup (Fin 2 ⊕ Fin n)} (hRL : R_B * L_B ≠ 1)
    {H_R : FreeGroup (Fin n)} (hHL : projH L_B = H_R⁻¹) (hHR : projH R_B = H_R)
    (hAL : projA L_B = 1) (hAR : projA R_B = 1) {e : ℤ} (he : 0 < e) :
    (altPowerDecompB hε hRL hHL hHR hAL hAR).lastPiece e = R_B := by
  change (if 0 < e then R_B else L_B⁻¹) = R_B
  split_ifs
  rfl

/-- Non-positive evaluation of `altPowerDecompB.lastPiece`. -/
theorem altPowerDecompB_lastPiece_le {n : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {L_B R_B : FreeGroup (Fin 2 ⊕ Fin n)} (hRL : R_B * L_B ≠ 1)
    {H_R : FreeGroup (Fin n)} (hHL : projH L_B = H_R⁻¹) (hHR : projH R_B = H_R)
    (hAL : projA L_B = 1) (hAR : projA R_B = 1) {e : ℤ} (he : e ≤ 0) :
    (altPowerDecompB hε hRL hHL hHR hAL hAR).lastPiece e = L_B⁻¹ := by
  change (if 0 < e then R_B else L_B⁻¹) = L_B⁻¹
  split_ifs with h
  · omega
  · rfl

private def firstParam {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u_m : FreeGroup (Fin n)) : FreeGroup (Fin n) :=
  match s_mid with | [] => u_m | p :: _ => p.1

/-- Tail alternating chain $\bigl(\prod_i u_i g^{q_i}\bigr) u_m g^{\alpha_m}$. -/
@[expose] def tailChainVal {n : ℕ} (g : FreeGroup (Fin 3 ⊕ Fin n))
    (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) (α_m : ℤ) :
    FreeGroup (Fin 3 ⊕ Fin n) :=
  (s_mid.map fun p ↦ FreeGroup.map κMap (embH p.1) * g ^ p.2).prod *
    FreeGroup.map κMap (embH u_m) * g ^ α_m

/-- Definitional equality for `tailChainVal`. -/
theorem tailChainVal_def {n : ℕ} (g : FreeGroup (Fin 3 ⊕ Fin n))
    (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) (α_m : ℤ) :
    tailChainVal g s_mid u_m α_m =
      (s_mid.map fun p ↦ FreeGroup.map κMap (embH p.1) * g ^ p.2).prod *
        FreeGroup.map κMap (embH u_m) * g ^ α_m := rfl

/-- Full alternating chain $g^{\alpha_0} \bigl(\prod_i u_i g^{q_i}\bigr) u_m g^{\alpha_m}$. -/
@[expose] def chainVal {n : ℕ} (g : FreeGroup (Fin 3 ⊕ Fin n)) (α₀ : ℤ)
    (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) (α_m : ℤ) :
    FreeGroup (Fin 3 ⊕ Fin n) :=
  g ^ α₀ * tailChainVal g s_mid u_m α_m

/-- Definitional equality for `chainVal`. -/
theorem chainVal_def {n : ℕ} (g : FreeGroup (Fin 3 ⊕ Fin n)) (α₀ : ℤ)
    (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) (α_m : ℤ) :
    chainVal g α₀ s_mid u_m α_m = g ^ α₀ * tailChainVal g s_mid u_m α_m := rfl

private theorem conj_ne_one_of_ne_one {G : Type*} [Group G] (h u : G) (hu : u ≠ 1) :
    h⁻¹ * (u * h) ≠ 1 := fun heq ↦ hu <| by
  calc u = h * (h⁻¹ * (u * h)) * h⁻¹ := by group
    _ = h * 1 * h⁻¹ := by rw [heq]
    _ = 1 := by group

private theorem exists_tailChainAlt {n : ℕ} {g : FreeGroup (Fin 3 ⊕ Fin n)}
    {H_left : FreeGroup (Fin n)} (P : AltPowerDecomp g H_left)
    {s_mid : List (FreeGroup (Fin n) × ℤ)} {u_m : FreeGroup (Fin n)} (α_m : ℤ)
    (hq_all : ∀ p ∈ s_mid, p.2 ≠ 0) (hu_tail : ∀ p ∈ s_mid.tail, p.1 ≠ 1) (hu_m : u_m ≠ 1)
    (hne_cond : s_mid ≠ [] ∨ α_m ≠ 0) :
    ∃ (m₀ : FreeGroup (Fin 2 ⊕ Fin n)) (s_c : List (ℤ × FreeGroup (Fin 2 ⊕ Fin n)))
      (hs_ne : s_c ≠ []),
      tailChainVal g s_mid u_m α_m = altProd κMap (Sum.inl 1) m₀ s_c ∧ IsAltNormal s_c ∧
      s_c.length = (s_mid.map fun p ↦ P.len p.2).sum + P.len α_m ∧
      projH m₀ = firstParam s_mid u_m * H_left ∧ projA m₀ = 1 ∧ projA (s_c.getLast hs_ne).2 = 1 ∧
      (α_m ≠ 0 → (s_c.getLast hs_ne).2 = P.lastPiece α_m) ∧
      (∀ hs_ne' : s_mid ≠ [], α_m = 0 →
        (s_c.getLast hs_ne).2 = P.lastPiece (s_mid.getLast hs_ne').2 * embH u_m) := by
  induction s_mid with
  | nil =>
    have hα : α_m ≠ 0 := hne_cond.resolve_left (by simp)
    exact ⟨embH u_m * (P.pieces α_m hα).1, (P.pieces α_m hα).2, P.ne_nil α_m hα,
      by simp [tailChainVal, P.eq_altProd α_m hα, map_mul_altProd], P.normal α_m hα,
      by simp [P.length_eq α_m hα], by simp [firstParam, P.projH_fst α_m hα],
      by simp [P.projA_fst α_m hα], by rw [P.last_eq α_m hα, P.projA_last α_m hα],
      fun _ ↦ P.last_eq α_m hα, fun h ↦ absurd rfl h⟩
  | cons p tl ih =>
    rcases p with ⟨u₁, q₁⟩
    have hq₁ : q₁ ≠ 0 := hq_all (u₁, q₁) List.mem_cons_self
    by_cases htl_zero : tl = [] ∧ α_m = 0
    · rcases htl_zero with ⟨rfl, rfl⟩
      let s_c := modifyLast (P.pieces q₁ hq₁).2 (· * embH u_m)
      have hs_ne : s_c ≠ [] := modifyLast_ne_nil (P.ne_nil q₁ hq₁) _
      have hlast : (s_c.getLast hs_ne).2 = P.lastPiece q₁ * embH u_m := by
        rw [getLast_modifyLast (P.ne_nil q₁ hq₁), P.last_eq q₁ hq₁]
      refine ⟨embH u₁ * (P.pieces q₁ hq₁).1, s_c, hs_ne, ?_,
        isAltNormal_modifyLast (P.normal q₁ hq₁) _, by simp [s_c, P.length_eq q₁ hq₁, P.len_zero],
        by simp [firstParam, P.projH_fst q₁ hq₁], by simp [P.projA_fst q₁ hq₁],
        by rw [hlast, map_mul, P.projA_last q₁ hq₁, projA_embH, one_mul],
        fun h ↦ absurd rfl h, fun _ _ ↦ hlast⟩
      simp only [tailChainVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, zpow_zero, P.eq_altProd q₁ hq₁]
      rw [map_mul_altProd, altProd_mul_map _ _ _ (P.ne_nil q₁ hq₁)]
    · obtain ⟨m₀_tl, s_tl, hs_tl_ne, heq_tl, hnorm_tl, hlen_tl, hH_tl, _, hAl_tl,
        hlast_nz, hlast_z⟩ := ih (fun x hx ↦ hq_all x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hu_tail x (List.mem_of_mem_tail hx)) (by tauto)
      let s_left := modifyLast (P.pieces q₁ hq₁).2 (· * m₀_tl)
      let s_c := s_left ++ s_tl
      have hs_left_ne : s_left ≠ [] := modifyLast_ne_nil (P.ne_nil q₁ hq₁) _
      have hs_ne : s_c ≠ [] := List.append_ne_nil_of_right_ne_nil _ hs_tl_ne
      have hseam : (s_left.getLast hs_left_ne).2 ≠ 1 := by
        rw [getLast_modifyLast (P.ne_nil q₁ hq₁), P.last_eq q₁ hq₁]; intro h1
        have hpH := congrArg projH h1
        rw [map_mul, P.projH_last q₁ hq₁, hH_tl, map_one] at hpH
        have hu_next : firstParam tl u_m ≠ 1 := by
          cases tl with
          | nil => exact hu_m
          | cons p₂ tl' => exact hu_tail p₂ List.mem_cons_self
        exact conj_ne_one_of_ne_one H_left _ hu_next hpH
      have hgetLast_eq : s_c.getLast hs_ne = s_tl.getLast hs_tl_ne :=
        List.getLast_append_of_ne_nil _ hs_tl_ne
      refine ⟨embH u₁ * (P.pieces q₁ hq₁).1, s_c, hs_ne, ?_,
        isAltNormal_append_of_seam hs_left_ne hs_tl_ne
          (isAltNormal_modifyLast (P.normal q₁ hq₁) _) hnorm_tl hseam,
        by simp [s_c, s_left, P.length_eq q₁ hq₁, hlen_tl, Nat.add_assoc],
        by simp [firstParam, P.projH_fst q₁ hq₁], by simp [P.projA_fst q₁ hq₁],
        by rw [hgetLast_eq]; exact hAl_tl, fun hα ↦ by rw [hgetLast_eq]; exact hlast_nz hα, ?_⟩
      · rw [show tailChainVal g ((u₁, q₁) :: tl) u_m α_m =
          (FreeGroup.map κMap (embH u₁) * g ^ q₁) * tailChainVal g tl u_m α_m by
            simp [tailChainVal, mul_assoc],
          P.eq_altProd q₁ hq₁, map_mul_altProd, heq_tl,
          altProd_mul_altProd _ _ _ (P.ne_nil q₁ hq₁)]
      · intro _ hα; rw [hgetLast_eq]; cases tl with
        | nil => exact absurd ⟨rfl, hα⟩ htl_zero
        | cons p₂ tl' =>
          simpa [List.getLast_cons (List.cons_ne_nil p₂ tl')] using
            hlast_z (List.cons_ne_nil p₂ tl') hα

/-- Normal-form decomposition of a single alternating chain `chainVal g α₀ s_mid u_m α_m`. -/
theorem exists_chainAlt {n : ℕ} {g : FreeGroup (Fin 3 ⊕ Fin n)}
    {H_left : FreeGroup (Fin n)} (P : AltPowerDecomp g H_left) (α₀ : ℤ)
    {s_mid : List (FreeGroup (Fin n) × ℤ)} {u_m : FreeGroup (Fin n)} (α_m : ℤ)
    (hs_mid : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) (hu_m : u_m ≠ 1)
    (hne_cond : ¬ (s_mid = [] ∧ α₀ = 0 ∧ α_m = 0)) :
    ∃ (m₀ : FreeGroup (Fin 2 ⊕ Fin n)) (s_c : List (ℤ × FreeGroup (Fin 2 ⊕ Fin n)))
      (hs_ne : s_c ≠ []),
      chainVal g α₀ s_mid u_m α_m = altProd κMap (Sum.inl 1) m₀ s_c ∧ IsAltNormal s_c ∧
      s_c.length = P.len α₀ + (s_mid.map fun p ↦ P.len p.2).sum + P.len α_m ∧
      projA m₀ = 1 ∧ projA (s_c.getLast hs_ne).2 = 1 ∧
      (α_m ≠ 0 → (s_c.getLast hs_ne).2 = P.lastPiece α_m) ∧
      (∀ hs_ne' : s_mid ≠ [], α_m = 0 →
        (s_c.getLast hs_ne).2 = P.lastPiece (s_mid.getLast hs_ne').2 * embH u_m) ∧
      (s_mid = [] → α_m = 0 → (s_c.getLast hs_ne).2 = P.lastPiece α₀ * embH u_m) := by
  by_cases h₀ : α₀ = 0
  · subst h₀
    obtain ⟨m₀, s_c, hs_ne, heq, hnorm, hlen, _, hA0, hAl, hlast_nz, hlast_z⟩ :=
      exists_tailChainAlt P α_m (fun p hp ↦ (hs_mid p hp).2)
        (fun p hp ↦ (hs_mid p (List.mem_of_mem_tail hp)).1) hu_m (by tauto)
    exact ⟨m₀, s_c, hs_ne, by simp [chainVal, heq], hnorm, by simp [P.len_zero, hlen],
      hA0, hAl, hlast_nz, hlast_z, fun hs0 hα0 ↦ absurd ⟨hs0, rfl, hα0⟩ hne_cond⟩
  · obtain ⟨m₀, s_c, hs_ne, heq, hnorm, hlen, _, hA0, hAl, hlast_nz, hlast_z⟩ :=
      exists_tailChainAlt (s_mid := (1, α₀) :: s_mid) P α_m
        (fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ h₀) fun h ↦ (hs_mid p h).2)
        (fun p hp ↦ (hs_mid p hp).1) hu_m (Or.inl (List.cons_ne_nil _ _))
    have hc : chainVal g α₀ s_mid u_m α_m = tailChainVal g ((1, α₀) :: s_mid) u_m α_m := by
      simp [chainVal, tailChainVal, embH, mul_assoc]
    exact ⟨m₀, s_c, hs_ne, hc.trans heq, hnorm, by simpa [Nat.add_assoc] using hlen,
      hA0, hAl, hlast_nz,
      fun hs_ne' hα0 ↦ by
        have hz := hlast_z (List.cons_ne_nil _ _) hα0
        simpa [List.getLast_cons hs_ne'] using hz,
      fun hs0 hα0 ↦ by
        subst hs0
        simpa using hlast_z (List.cons_ne_nil _ _) hα0⟩

/-- Normal-form decomposition of the two-chain conjugate product
`(chainVal g α₀₁ s_mid u_m α_m₁)⁻¹ * κ(A_mid) * chainVal g α₀₂ s_mid u_m α_m₂` when
`α₀₁ ≠ α₀₂` and `projA A_mid ≠ 1`. -/
theorem exists_twoChainAlt {n : ℕ} {g : FreeGroup (Fin 3 ⊕ Fin n)}
    {H_left : FreeGroup (Fin n)} (P : AltPowerDecomp g H_left)
    (α₀₁ α_m₁ : ℤ) (A_mid : FreeGroup (Fin 2 ⊕ Fin n)) (α₀₂ α_m₂ : ℤ)
    {s_mid : List (FreeGroup (Fin n) × ℤ)} {u_m : FreeGroup (Fin n)}
    (hs_mid : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) (hu_m : u_m ≠ 1)
    (hα_diff : α₀₁ ≠ α₀₂) (hA_mid : projA A_mid ≠ 1) :
    ∃ (m₀ : FreeGroup (Fin 2 ⊕ Fin n)) (s_t : List (ℤ × FreeGroup (Fin 2 ⊕ Fin n)))
      (hs_ne : s_t ≠ []),
      (chainVal g α₀₁ s_mid u_m α_m₁)⁻¹ * FreeGroup.map κMap A_mid *
        chainVal g α₀₂ s_mid u_m α_m₂ = altProd κMap (Sum.inl 1) m₀ s_t ∧ IsAltNormal s_t ∧
      s_t.length = P.len α₀₁ + P.len α_m₁ + P.len α₀₂ + P.len α_m₂ +
        2 * (s_mid.map fun p ↦ P.len p.2).sum ∧
      ((s_mid = [] ∧ α₀₁ = 0 ∧ α_m₁ = 0) → projA m₀ = projA A_mid) ∧
      (¬ (s_mid = [] ∧ α₀₁ = 0 ∧ α_m₁ = 0) →
        (α_m₁ ≠ 0 → m₀ = (P.lastPiece α_m₁)⁻¹) ∧
        (∀ hs_ne' : s_mid ≠ [], α_m₁ = 0 →
          m₀ = (P.lastPiece (s_mid.getLast hs_ne').2 * embH u_m)⁻¹) ∧
        (s_mid = [] → α_m₁ = 0 → m₀ = (P.lastPiece α₀₁ * embH u_m)⁻¹)) ∧
      ((s_mid = [] ∧ α₀₂ = 0 ∧ α_m₂ = 0) → projA (s_t.getLast hs_ne).2 = projA A_mid) ∧
      (¬ (s_mid = [] ∧ α₀₂ = 0 ∧ α_m₂ = 0) →
        (α_m₂ ≠ 0 → (s_t.getLast hs_ne).2 = P.lastPiece α_m₂) ∧
        (∀ hs_ne' : s_mid ≠ [], α_m₂ = 0 →
          (s_t.getLast hs_ne).2 = P.lastPiece (s_mid.getLast hs_ne').2 * embH u_m) ∧
        (s_mid = [] → α_m₂ = 0 → (s_t.getLast hs_ne).2 = P.lastPiece α₀₂ * embH u_m)) := by
  by_cases h1 : s_mid = [] ∧ α₀₁ = 0 ∧ α_m₁ = 0
  · rcases h1 with ⟨rfl, rfl, rfl⟩
    have h2 : ¬ (([] : List (FreeGroup (Fin n) × ℤ)) = [] ∧ α₀₂ = 0 ∧ α_m₂ = 0) :=
      fun ⟨_, h02, _⟩ ↦ hα_diff h02.symm
    obtain ⟨m₀₂, s₂, hs₂_ne, heq₂, hnorm₂, hlen₂, hA0₂, _, hl_nz₂, hl_z₂, hl_0₂⟩ :=
      exists_chainAlt P α₀₂ α_m₂ hs_mid hu_m h2
    exact ⟨(embH u_m)⁻¹ * A_mid * m₀₂, s₂, hs₂_ne,
      by rw [show chainVal g 0 [] u_m 0 = FreeGroup.map κMap (embH u_m) by
        simp [chainVal, tailChainVal], ← map_inv, ← map_mul, heq₂, map_mul_altProd],
      hnorm₂, by simp [P.len_zero, hlen₂], fun _ ↦ by simp [hA0₂],
      fun h ↦ absurd ⟨rfl, rfl, rfl⟩ h, fun h ↦ absurd h h2, fun _ ↦ ⟨hl_nz₂, hl_z₂, hl_0₂⟩⟩
  · obtain ⟨m₀₁, s₁, hs₁_ne, heq₁, hnorm₁, hlen₁, hA0₁, _, hl_nz₁, hl_z₁, hl_0₁⟩ :=
      exists_chainAlt P α₀₁ α_m₁ hs_mid hu_m h1
    let inv₁ := altInvAux m₀₁ s₁
    have hinv_ne : inv₁.2 ≠ [] := altInvAux_snd_ne_nil m₀₁ hs₁_ne
    have hm₀_eq : inv₁.1 = (s₁.getLast hs₁_ne).2⁻¹ := altInvAux_fst_of_ne_nil m₀₁ hs₁_ne
    have hinv_last : (inv₁.2.getLast hinv_ne).2 = m₀₁⁻¹ := by
      obtain ⟨p₁, tl₁, hcons₁⟩ := List.exists_cons_of_ne_nil hs₁_ne
      simp only [inv₁, hcons₁]; exact congrArg Prod.snd (altInvAux_getLast m₀₁ p₁ tl₁ _)
    by_cases h2 : s_mid = [] ∧ α₀₂ = 0 ∧ α_m₂ = 0
    · rcases h2 with ⟨rfl, rfl, rfl⟩
      let s_t := modifyLast inv₁.2 (· * (A_mid * embH u_m))
      have hs_ne : s_t ≠ [] := modifyLast_ne_nil hinv_ne _
      exact ⟨inv₁.1, s_t, hs_ne,
        by rw [heq₁, altProd_inv, show chainVal g 0 [] u_m 0 = FreeGroup.map κMap (embH u_m) by
          simp [chainVal, tailChainVal], mul_assoc, ← map_mul, altProd_mul_map _ _ _ hinv_ne],
        isAltNormal_modifyLast (isAltNormal_altInvAux m₀₁ hnorm₁) _,
        by simp only [s_t, inv₁, modifyLast_length, altInvAux_snd_length, P.len_zero, hlen₁,
          List.map_nil, List.sum_nil]; omega,
        fun h ↦ absurd h h1,
        fun _ ↦ ⟨fun h ↦ hm₀_eq.trans (congrArg Inv.inv (hl_nz₁ h)),
          fun h _ ↦ absurd rfl h, fun _ h ↦ hm₀_eq.trans (congrArg Inv.inv (hl_0₁ rfl h))⟩,
        fun _ ↦ by rw [getLast_modifyLast hinv_ne, hinv_last]; simp [hA0₁],
        fun h ↦ absurd ⟨rfl, rfl, rfl⟩ h⟩
    · obtain ⟨m₀₂, s₂, hs₂_ne, heq₂, hnorm₂, hlen₂, hA0₂, _, hl_nz₂, hl_z₂, hl_0₂⟩ :=
        exists_chainAlt P α₀₂ α_m₂ hs_mid hu_m h2
      let s_left := modifyLast inv₁.2 (· * (A_mid * m₀₂))
      let s_t := s_left ++ s₂
      have hs_left_ne : s_left ≠ [] := modifyLast_ne_nil hinv_ne _
      have hs_ne : s_t ≠ [] := List.append_ne_nil_of_right_ne_nil _ hs₂_ne
      have hseam : (s_left.getLast hs_left_ne).2 ≠ 1 := by
        rw [getLast_modifyLast hinv_ne, hinv_last]; intro h_one
        have hpA := congrArg projA h_one
        simp only [map_mul, map_inv, hA0₁, hA0₂, inv_one, one_mul, mul_one] at hpA
        exact hA_mid hpA
      have hgetLast_eq : s_t.getLast hs_ne = s₂.getLast hs₂_ne :=
        List.getLast_append_of_ne_nil _ hs₂_ne
      exact ⟨inv₁.1, s_t, hs_ne,
        by rw [heq₁, altProd_inv, heq₂, mul_assoc, map_mul_altProd,
          altProd_mul_altProd _ _ _ hinv_ne],
        isAltNormal_append_of_seam hs_left_ne hs₂_ne
          (isAltNormal_modifyLast (isAltNormal_altInvAux m₀₁ hnorm₁) _) hnorm₂ hseam,
        by simp only [s_t, s_left, inv₁, List.length_append, modifyLast_length,
          altInvAux_snd_length, hlen₁, hlen₂]; omega,
        fun h ↦ absurd h h1,
        fun _ ↦ ⟨fun h ↦ hm₀_eq.trans (congrArg Inv.inv (hl_nz₁ h)),
          fun hs' h ↦ hm₀_eq.trans (congrArg Inv.inv (hl_z₁ hs' h)),
          fun hs0 h ↦ hm₀_eq.trans (congrArg Inv.inv (hl_0₁ hs0 h))⟩,
        fun h ↦ absurd h h2,
        fun _ ↦ ⟨fun h ↦ by rw [hgetLast_eq]; exact hl_nz₂ h,
          fun hs' h ↦ by rw [hgetLast_eq]; exact hl_z₂ hs' h,
          fun hs0 h ↦ by rw [hgetLast_eq]; exact hl_0₂ hs0 h⟩⟩

end Papers.arxiv_2204_11308
