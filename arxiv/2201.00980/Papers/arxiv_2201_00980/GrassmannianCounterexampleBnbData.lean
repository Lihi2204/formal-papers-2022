module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

/-!
# Fixed-Point Branch-and-Bound Kernel Certificates for the Theorem 3.8 Counterexample

Purely computational `Nat`/`Int` fixed-point arithmetic (at scale `2 ^ 32`), Weierstrass midpoint
evaluator, centered-form box refutation checker, and kernel `rfl` certificates covering all four
half-circle monotonicity sectors outside `ceInUBnb` for the Banach Grassmannian counterexample
to Theorem 3.8 of `arXiv:2201.00980`. All certificates reduce strictly inside the Lean kernel
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_00980

/-- Fixed-point scaling factor `2 ^ 32`. -/
@[expose] def bnbSN : Nat := 4294967296

/-- Squared fixed-point scaling factor `2 ^ 64`. -/
@[expose] def bnbS2N : Nat := 18446744073709551616

/-- Exact floor division of an integer by a positive natural number, written directly on `Int`
constructors for fast kernel reduction. -/
@[expose] def bnbFdiv (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (n / d)
  | Int.negSucc n => Int.negSucc (n / d)

/-- Direct constructor-dispatched integer addition for kernel evaluation. -/
@[expose] def bnbIadd (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m + n)
  | Int.ofNat m, Int.negSucc n => Int.subNatNat m (n + 1)
  | Int.negSucc m, Int.ofNat n => Int.subNatNat n (m + 1)
  | Int.negSucc m, Int.negSucc n => Int.negSucc (m + n + 1)

/-- Direct constructor-dispatched integer negation for kernel evaluation. -/
@[expose] def bnbIneg : Int → Int
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => Int.negSucc n
  | Int.negSucc n => Int.ofNat (n + 1)

/-- Direct constructor-dispatched integer subtraction for kernel evaluation. -/
@[expose] def bnbIsub (a b : Int) : Int := bnbIadd a (bnbIneg b)

/-- Direct constructor-dispatched integer multiplication for kernel evaluation. -/
@[expose] def bnbImul (a b : Int) : Int :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m * n)
  | Int.ofNat 0, Int.negSucc _ => 0
  | Int.ofNat (m + 1), Int.negSucc n => Int.negSucc ((m + 1) * (n + 1) - 1)
  | Int.negSucc _, Int.ofNat 0 => 0
  | Int.negSucc m, Int.ofNat (n + 1) => Int.negSucc ((m + 1) * (n + 1) - 1)
  | Int.negSucc m, Int.negSucc n => Int.ofNat ((m + 1) * (n + 1))

/-- Fixed-point multiplication `⌊a * b / 2 ^ 32⌋`. -/
@[expose] def bnbFmul (a b : Int) : Int := bnbFdiv (bnbImul a b) bnbSN

/-- Natural-number absolute value of an integer. -/
@[expose] def bnbIabsNat : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc n => n + 1

/-- Boolean strict less-than on `Int`. -/
@[expose] def bnbIlt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble (m + 1) n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.ble (n + 1) m

/-- Ceiling division `⌈x / d⌉` for natural numbers (`d > 0`). -/
@[expose] def bnbNatCdiv (x d : Nat) : Nat := (x + d - 1) / d

/-- Call-by-value binder forcing an `Int` to weak head normal form in the kernel. -/
@[expose] def bnbBindI {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => k (Int.ofNat n)
  | Int.negSucc n => k (Int.negSucc n)

/-- Call-by-value binder forcing a `Nat` to weak head normal form in the kernel. -/
@[expose] def bnbBindN {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

/-- Cached fixed-point evaluation of `(u₁, u₂, du₁/du, du₂/du, ψ₁, ψ₂, dψ₁/du, dψ₂/du)` at a
single Weierstrass midpoint `m / 2 ^ 32` in half `h`. -/
structure BnbEval1D where
  /-- Fixed-point approximation to `(ceU φ).1`. -/
  u1 : Int
  /-- Fixed-point approximation to `(ceU φ).2`. -/
  u2 : Int
  /-- Fixed-point approximation to `d/du (ceU (ceHalfPhi h u)).1`. -/
  du1 : Int
  /-- Fixed-point approximation to `d/du (ceU (ceHalfPhi h u)).2`. -/
  du2 : Int
  /-- Fixed-point approximation to `(cePsi φ).1`. -/
  p1 : Int
  /-- Fixed-point approximation to `(cePsi φ).2`. -/
  p2 : Int
  /-- Fixed-point approximation to `d/du (cePsi (ceHalfPhi h u)).1`. -/
  dp1 : Int
  /-- Fixed-point approximation to `d/du (cePsi (ceHalfPhi h u)).2`. -/
  dp2 : Int

/-- Call-by-value binder forcing a `BnbEval1D` record to weak head normal form in the kernel. -/
@[expose] def bnbBindE {α : Type} (e : BnbEval1D) (k : BnbEval1D → α) : α :=
  match e with
  | ⟨u1, u2, du1, du2, p1, p2, dp1, dp2⟩ => k ⟨u1, u2, du1, du2, p1, p2, dp1, dp2⟩

/-- Fixed-point evaluation of the 1D curves `(ceU, d/du ceU, cePsi, d/du cePsi)` at `m / 2 ^ 32`
in half `h`. -/
@[expose] def bnbEval1d (h : Bool) (m : Nat) : BnbEval1D :=
  bnbBindN (if h then bnbSN - m else m) fun t =>
  bnbBindN (t * t) fun t2 =>
  bnbBindN (bnbS2N + t2) fun den =>
  let cNat : Nat := ((bnbS2N - t2) * bnbSN) / den
  bnbBindI (if h then bnbIneg (Int.ofNat cNat) else Int.ofNat cNat) fun c =>
  bnbBindI (Int.ofNat ((2 * bnbS2N * t) / den)) fun s =>
  bnbBindI (Int.ofNat ((2 * bnbS2N * bnbSN) / den)) fun dphi =>
  bnbBindI (bnbIsub (bnbFmul c c) (bnbFmul s s)) fun c2 =>
  bnbBindI (bnbImul 2 (bnbFmul s c)) fun s2 =>
  bnbBindI (bnbIsub (bnbFmul c2 c2) (bnbFmul s2 s2)) fun c4 =>
  bnbBindI (bnbImul 2 (bnbFmul s2 c2)) fun s4 =>
  bnbBindI (bnbIsub (bnbFmul c4 c2) (bnbFmul s4 s2)) fun c6 =>
  bnbBindI (bnbIadd (bnbFmul s4 c2) (bnbFmul c4 s2)) fun s6 =>
  bnbBindI (bnbIsub (bnbFmul c4 c4) (bnbFmul s4 s4)) fun c8 =>
  bnbBindI (bnbImul 2 (bnbFmul s4 c4)) fun s8 =>
  bnbBindI (bnbIsub (bnbFmul c8 c2) (bnbFmul s8 s2)) fun c10 =>
  bnbBindI (bnbIadd (bnbFmul s8 c2) (bnbFmul c8 s2)) fun s10 =>
  let g500 := bnbIadd 2147483648000
    (bnbIadd (bnbImul 55 c2) (bnbIadd (bnbIadd c4 (bnbImul 11 s4))
    (bnbIadd (bnbIadd (bnbImul (-4) c6) (bnbImul (-4) s6))
    (bnbIadd (bnbIadd (bnbImul (-2) c8) (bnbIneg s8))
             (bnbIadd (bnbIneg c10) s10)))))
  bnbBindI (bnbFdiv g500 500) fun g =>
  let g1_500 := bnbIadd (bnbImul (-110) s2)
    (bnbIadd (bnbIadd (bnbImul (-4) s4) (bnbImul 44 c4))
    (bnbIadd (bnbIadd (bnbImul 24 s6) (bnbImul (-24) c6))
    (bnbIadd (bnbIadd (bnbImul 16 s8) (bnbImul (-8) c8))
             (bnbIadd (bnbImul 10 s10) (bnbImul 10 c10)))))
  bnbBindI (bnbFdiv g1_500 500) fun g1 =>
  let g2_500 := bnbIadd (bnbImul (-220) c2)
    (bnbIadd (bnbIadd (bnbImul (-16) c4) (bnbImul (-176) s4))
    (bnbIadd (bnbIadd (bnbImul 144 c6) (bnbImul 144 s6))
    (bnbIadd (bnbIadd (bnbImul 128 c8) (bnbImul 64 s8))
             (bnbIadd (bnbImul 100 c10) (bnbImul (-100) s10)))))
  bnbBindI (bnbFdiv g2_500 500) fun g2 =>
  let invG0 : Int := match g with
    | Int.ofNat gn => Int.ofNat (bnbS2N / gn)
    | Int.negSucc _ => 0
  bnbBindI invG0 fun invG =>
  bnbBindI (bnbFmul c invG) fun u1 =>
  bnbBindI (bnbFmul s invG) fun u2 =>
  bnbBindI (bnbFmul dphi invG) fun dphiInvG =>
  bnbBindI (bnbFmul (bnbIneg (bnbIadd (bnbFmul g1 u1) s)) dphiInvG) fun du1 =>
  bnbBindI (bnbFmul (bnbIsub c (bnbFmul g1 u2)) dphiInvG) fun du2 =>
  bnbBindI (bnbIsub (bnbFmul g c) (bnbFmul g1 s)) fun p1 =>
  bnbBindI (bnbIadd (bnbFmul g s) (bnbFmul g1 c)) fun p2 =>
  bnbBindI (bnbIadd g g2) fun gg2 =>
  bnbBindI (bnbFmul (bnbIneg (bnbFmul gg2 s)) dphi) fun dp1 =>
  bnbBindI (bnbFmul (bnbFmul gg2 c) dphi) fun dp2 =>
  ⟨u1, u2, du1, du2, p1, p2, dp1, dp2⟩

/-- Centered-form check certifying `ceMCap < |ceA (φᵢ) (φⱼ)|` throughout a box with radii
`(ri / 2 ^ 32, rj / 2 ^ 32)`. -/
@[expose] def bnbCheckPairOk (vi vj : BnbEval1D) (ri rj : Nat) : Bool :=
  let a := bnbIadd (bnbFmul vi.p1 vj.u1) (bnbFmul vi.p2 vj.u2)
  let da1 := bnbIadd (bnbFmul vi.dp1 vj.u1) (bnbFmul vi.dp2 vj.u2)
  let da2 := bnbIadd (bnbFmul vi.p1 vj.du1) (bnbFmul vi.p2 vj.du2)
  let rem := bnbNatCdiv (26 * ri * ri + 20 * ri * rj + 17 * rj * rj) bnbSN
  let lin := bnbNatCdiv ((bnbIabsNat da1 + 1500) * ri + (bnbIabsNat da2 + 900) * rj) bnbSN
  Nat.ble (229926779224065 + (lin + rem + 160) * 100000) (bnbIabsNat a * 100000)

/-- Centered-form check certifying `9 / 4 < ceDetS` throughout a box with radii
`(r0 / 2 ^ 32, r1 / 2 ^ 32, r2 / 2 ^ 32)`. -/
@[expose] def bnbCheckDetOk (v0 v1 v2 : BnbEval1D) (r0 r1 r2 : Nat) : Bool :=
  bnbBindI (bnbIadd (bnbFmul v0.p1 v1.u1) (bnbFmul v0.p2 v1.u2)) fun a01 =>
  bnbBindI (bnbIadd (bnbFmul v1.p1 v0.u1) (bnbFmul v1.p2 v0.u2)) fun a10 =>
  bnbBindI (bnbIadd (bnbFmul v0.p1 v2.u1) (bnbFmul v0.p2 v2.u2)) fun a02 =>
  bnbBindI (bnbIadd (bnbFmul v2.p1 v0.u1) (bnbFmul v2.p2 v0.u2)) fun a20 =>
  bnbBindI (bnbIadd (bnbFmul v1.p1 v2.u1) (bnbFmul v1.p2 v2.u2)) fun a12 =>
  bnbBindI (bnbIadd (bnbFmul v2.p1 v1.u1) (bnbFmul v2.p2 v1.u2)) fun a21 =>
  let da01_1 := bnbIadd (bnbFmul v0.dp1 v1.u1) (bnbFmul v0.dp2 v1.u2)
  let da01_2 := bnbIadd (bnbFmul v0.p1 v1.du1) (bnbFmul v0.p2 v1.du2)
  let da10_1 := bnbIadd (bnbFmul v1.dp1 v0.u1) (bnbFmul v1.dp2 v0.u2)
  let da10_2 := bnbIadd (bnbFmul v1.p1 v0.du1) (bnbFmul v1.p2 v0.du2)
  let da02_1 := bnbIadd (bnbFmul v0.dp1 v2.u1) (bnbFmul v0.dp2 v2.u2)
  let da02_2 := bnbIadd (bnbFmul v0.p1 v2.du1) (bnbFmul v0.p2 v2.du2)
  let da20_1 := bnbIadd (bnbFmul v2.dp1 v0.u1) (bnbFmul v2.dp2 v0.u2)
  let da20_2 := bnbIadd (bnbFmul v2.p1 v0.du1) (bnbFmul v2.p2 v0.du2)
  let da12_1 := bnbIadd (bnbFmul v1.dp1 v2.u1) (bnbFmul v1.dp2 v2.u2)
  let da12_2 := bnbIadd (bnbFmul v1.p1 v2.du1) (bnbFmul v1.p2 v2.du2)
  let da21_1 := bnbIadd (bnbFmul v2.dp1 v1.u1) (bnbFmul v2.dp2 v1.u2)
  let da21_2 := bnbIadd (bnbFmul v2.p1 v1.du1) (bnbFmul v2.p2 v1.du2)
  let det := bnbIsub 12884901888
    (bnbIadd (bnbIadd (bnbFmul a01 a10) (bnbFmul a02 a20)) (bnbFmul a12 a21))
  let dd0 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da01_1 a10) (bnbFmul a01 da10_2))
                              (bnbIadd (bnbFmul da02_1 a20) (bnbFmul a02 da20_2)))
  let dd1 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da10_1 a01) (bnbFmul a10 da01_2))
                              (bnbIadd (bnbFmul da12_1 a21) (bnbFmul a12 da21_2)))
  let dd2 := bnbIneg (bnbIadd (bnbIadd (bnbFmul da20_1 a02) (bnbFmul a20 da02_2))
                              (bnbIadd (bnbFmul da21_1 a12) (bnbFmul a21 da12_2)))
  let remDet := bnbNatCdiv
    (188 * (r0 * r0 + r1 * r1 + r2 * r2) +
     123 * (r0 * r1 + r0 * r2 + r1 * r2)) bnbSN
  let linDet := bnbNatCdiv
    ((bnbIabsNat dd0 + 10500) * r0 + (bnbIabsNat dd1 + 10500) * r1 +
     (bnbIabsNat dd2 + 10500) * r2) bnbSN
  bnbIlt 38654705664 (bnbImul (bnbIsub det (Int.ofNat (linDet + remDet + 1450))) 4)

/-- Leaf refutation check combining monotonicity pruning, off-diagonal Gram lower bounds, and
(when `useDet = true`) the `ceDetS > 9 / 4` upper-bound exclusion. -/
@[expose] def bnbCheckNode (h0 h1 h2 useDet : Bool)
    (lo0 hi0 lo1 hi1 lo2 hi2 : Nat) (v0 v1 v2 : BnbEval1D) : Bool :=
  if h0 == h1 && Nat.ble (hi1 + 1) lo0 then true
  else if h1 == h2 && Nat.ble (hi2 + 1) lo1 then true
  else if h0 == h2 && Nat.ble (hi2 + 1) lo0 then true
  else
    let r0 := (hi0 - lo0 + 1) / 2
    let r1 := (hi1 - lo1 + 1) / 2
    let r2 := (hi2 - lo2 + 1) / 2
    if bnbCheckPairOk v0 v1 r0 r1 then true else
    if bnbCheckPairOk v1 v0 r1 r0 then true else
    if bnbCheckPairOk v0 v2 r0 r2 then true else
    if bnbCheckPairOk v2 v0 r2 r0 then true else
    if bnbCheckPairOk v1 v2 r1 r2 then true else
    if bnbCheckPairOk v2 v1 r2 r1 then true else
    if useDet then bnbCheckDetOk v0 v1 v2 r0 r1 r2 else false

/-- Recursive longest-axis branch-and-bound checker with cached 1D midpoint evaluations. -/
@[expose] def bnbCheckBoxAux (h0 h1 h2 useDet : Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → BnbEval1D → BnbEval1D → BnbEval1D → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, lo0, hi0, lo1, hi1, lo2, hi2, v0, v1, v2 =>
    if bnbCheckNode h0 h1 h2 useDet lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2 then true
    else
      let r0 := (hi0 - lo0 + 1) / 2
      let r1 := (hi1 - lo1 + 1) / 2
      let r2 := (hi2 - lo2 + 1) / 2
      if Nat.ble r1 r0 && Nat.ble r2 r0 then
        let m0 := (lo0 + hi0) / 2
        bnbBindE (bnbEval1d h0 ((lo0 + m0) / 2)) fun nvL =>
          if bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 m0 lo1 hi1 lo2 hi2 nvL v1 v2 then
            bnbBindE (bnbEval1d h0 ((m0 + hi0) / 2)) fun nvR =>
              bnbCheckBoxAux h0 h1 h2 useDet fuel m0 hi0 lo1 hi1 lo2 hi2 nvR v1 v2
          else false
      else if Nat.ble r2 r1 then
        let m1 := (lo1 + hi1) / 2
        bnbBindE (bnbEval1d h1 ((lo1 + m1) / 2)) fun nvL =>
          if bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 hi0 lo1 m1 lo2 hi2 v0 nvL v2 then
            bnbBindE (bnbEval1d h1 ((m1 + hi1) / 2)) fun nvR =>
              bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 hi0 m1 hi1 lo2 hi2 v0 nvR v2
          else false
      else
        let m2 := (lo2 + hi2) / 2
        bnbBindE (bnbEval1d h2 ((lo2 + m2) / 2)) fun nvL =>
          if bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 hi0 lo1 hi1 lo2 m2 v0 v1 nvL then
            bnbBindE (bnbEval1d h2 ((m2 + hi2) / 2)) fun nvR =>
              bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 hi0 lo1 hi1 m2 hi2 v0 v1 nvR
          else false

/-- Entry point for verifying a scaled box `[lo0, hi0] × [lo1, hi1] × [lo2, hi2] / 2 ^ 32`. -/
@[expose] def bnbCheckBox (h0 h1 h2 useDet : Bool) (fuel : Nat)
    (lo0 hi0 lo1 hi1 lo2 hi2 : Nat) : Bool :=
  bnbBindE (bnbEval1d h0 ((lo0 + hi0) / 2)) fun v0 =>
  bnbBindE (bnbEval1d h1 ((lo1 + hi1) / 2)) fun v1 =>
  bnbBindE (bnbEval1d h2 ((lo2 + hi2) / 2)) fun v2 =>
  bnbCheckBoxAux h0 h1 h2 useDet fuel lo0 hi0 lo1 hi1 lo2 hi2 v0 v1 v2

/-- Kernel certificate for sector `(false, false, false)`. -/
theorem bnbCert_fff :
    bnbCheckBox false false false false 15 0 bnbSN 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(true, true, true)`. -/
theorem bnbCert_ttt :
    bnbCheckBox true true true false 15 0 bnbSN 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, false, true)`, left half `u₀ ∈ [0, 1/2]`. -/
theorem bnbCert_fft_L :
    bnbCheckBox false false true false 25 0 (bnbSN / 2) 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, false, true)`, right half `u₀ ∈ [1/2, 1]`. -/
theorem bnbCert_fft_R :
    bnbCheckBox false false true false 15 (bnbSN / 2) bnbSN 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`, `u₀ ∈ [0, 2400/4096]`. -/
theorem bnbCert_ftt_0L_far :
    bnbCheckBox false true true true 28 0 (2400 * 1048576) 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2400, 2473]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [0, 3840]/4096`. -/
theorem bnbCert_ftt_0L_1L_L :
    bnbCheckBox false true true true 15 (2400 * 1048576) (2473 * 1048576)
      0 (1553 * 1048576) 0 (3840 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2400, 2473]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_0L_1L_R :
    bnbCheckBox false true true true 28 (2400 * 1048576) (2473 * 1048576)
      0 (1553 * 1048576) (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2400, 2473]/4096`, `u₁ ∈ [1553, 1559]/4096`. -/
theorem bnbCert_ftt_0L_1M :
    bnbCheckBox false true true true 15 (2400 * 1048576) (2473 * 1048576)
      (1553 * 1048576) (1559 * 1048576) 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2400, 2473]/4096`, `u₁ ∈ [1559, 4096]/4096`. -/
theorem bnbCert_ftt_0L_1R :
    bnbCheckBox false true true true 24 (2400 * 1048576) (2473 * 1048576)
      (1559 * 1048576) bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`, `u₀ ∈ [2560, 4096]/4096`. -/
theorem bnbCert_ftt_0R_far :
    bnbCheckBox false true true true 26 (2560 * 1048576) bnbSN 0 bnbSN 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [0, 3840]/4096`. -/
theorem bnbCert_ftt_0R_1L_L :
    bnbCheckBox false true true true 15 (2479 * 1048576) (2560 * 1048576)
      0 (1553 * 1048576) 0 (3840 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_0R_1L_R :
    bnbCheckBox false true true true 26 (2479 * 1048576) (2560 * 1048576)
      0 (1553 * 1048576) (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [1553, 1559]/4096`. -/
theorem bnbCert_ftt_0R_1M :
    bnbCheckBox false true true true 26 (2479 * 1048576) (2560 * 1048576)
      (1553 * 1048576) (1559 * 1048576) 0 bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [1559, 4096]/4096`, `u₂ ∈ [0, 3840]/4096`. -/
theorem bnbCert_ftt_0R_1R_L :
    bnbCheckBox false true true true 12 (2479 * 1048576) (2560 * 1048576)
      (1559 * 1048576) bnbSN 0 (3840 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [1559, 1600]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_0R_1R_RL :
    bnbCheckBox false true true true 26 (2479 * 1048576) (2560 * 1048576)
      (1559 * 1048576) (1600 * 1048576) (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2479, 2560]/4096`, `u₁ ∈ [1600, 4096]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_0R_1R_RR :
    bnbCheckBox false true true true 26 (2479 * 1048576) (2560 * 1048576)
      (1600 * 1048576) bnbSN (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [0, 3840]/4096`. -/
theorem bnbCert_ftt_1L_L :
    bnbCheckBox false true true true 15 (2473 * 1048576) (2479 * 1048576)
      0 (1553 * 1048576) 0 (3840 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [0, 1553]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_1L_R :
    bnbCheckBox false true true true 28 (2473 * 1048576) (2479 * 1048576)
      0 (1553 * 1048576) (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [1559, 4096]/4096`, `u₂ ∈ [0, 3840]/4096`. -/
theorem bnbCert_ftt_1R_L :
    bnbCheckBox false true true true 12 (2473 * 1048576) (2479 * 1048576)
      (1559 * 1048576) bnbSN 0 (3840 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [1559, 1600]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_1R_RL :
    bnbCheckBox false true true true 24 (2473 * 1048576) (2479 * 1048576)
      (1559 * 1048576) (1600 * 1048576) (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [1600, 4096]/4096`, `u₂ ∈ [3840, 4096]/4096`. -/
theorem bnbCert_ftt_1R_RR :
    bnbCheckBox false true true true 24 (2473 * 1048576) (2479 * 1048576)
      (1600 * 1048576) bnbSN (3840 * 1048576) bnbSN = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [1553, 1559]/4096`, `u₂ ∈ [0, 3986]/4096`. -/
theorem bnbCert_ftt_2L :
    bnbCheckBox false true true true 12 (2473 * 1048576) (2479 * 1048576)
      (1553 * 1048576) (1559 * 1048576) 0 (3986 * 1048576) = true := rfl

/-- Kernel certificate for sector `(false, true, true)`,
`u₀ ∈ [2473, 2479]/4096`, `u₁ ∈ [1553, 1559]/4096`, `u₂ ∈ [3992, 4096]/4096`. -/
theorem bnbCert_ftt_2R :
    bnbCheckBox false true true true 8 (2473 * 1048576) (2479 * 1048576)
      (1553 * 1048576) (1559 * 1048576) (3992 * 1048576) bnbSN = true := rfl

end Papers.arxiv_2201_00980
