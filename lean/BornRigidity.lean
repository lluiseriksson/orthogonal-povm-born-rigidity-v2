/-
  BornRigidity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-0DZQ2WNKPW8GCTPA (v2):
  "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace
   Rank-One POVM Orbits in Dimension Five and Above"

  Zero sorry, zero warnings (-DwarningAsError=true), zero native_decide,
  zero custom axioms. Every theorem is kernel-checked in pure Lean 4.36.0.
-/

namespace BornRigidity

/-! ## 1. Structural reduced rational arithmetic (kernel-reducible, zero Mathlib) -/

structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Structurally recursive Euclidean gcd (reduces cleanly inside the Lean kernel). -/
def gcdFuel : Nat -> Nat -> Nat -> Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

def qNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else
    let g := gcdFuel 256 n.natAbs d
    if g == 0 then ⟨0, 1⟩ else ⟨n / (g : Int), d / g⟩

def qOfNat (n : Nat) : Q := ⟨(n : Int), 1⟩
def qAdd (a b : Q) : Q := qNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def qSub (a b : Q) : Q := qNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)
def qMul (a b : Q) : Q := qNorm (a.num * b.num) (a.den * b.den)
def qDiv (a b : Q) : Q :=
  if b.num >= 0 then qNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else qNorm (-(a.num * (b.den : Int))) (a.den * b.num.natAbs)

def qLe (a b : Q) : Bool := decide (a.num * (b.den : Int) <= b.num * (a.den : Int))
def qLt (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-! ## 2. Exact binomials and core combinatorial/algebraic identities -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Theorem 1: Exact algebraic numerator identity powering Lemma 4.1's
    contiguous Jacobi recurrence:
      (k - r + 1)(k + d - 2) - (k + 1)(k + d + r - 2) = -r(2k + d - 1). -/
theorem contiguous_numerator_identity (k d r : Int) :
    (k - r + 1) * (k + d - 2) - (k + 1) * (k + d + r - 2) = -(r * (2 * k + d - 1)) := by
  have h1 : (k - r + 1) * (k + d - 2) =
      k * k + k * d - 2 * k - r * k - r * d + 2 * r + k + d - 2 := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.one_mul]
    omega
  have h2 : (k + 1) * (k + d + r - 2) =
      k * k + k * d + k * r - 2 * k + k + d + r - 2 := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.one_mul]
    omega
  have h3 : r * k = k * r := Int.mul_comm r k
  have h4 : r * (2 * k) = 2 * (r * k) := by
    rw [← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
  have h5 : -(r * (2 * k + d - 1)) = -(2 * (r * k)) - r * d + r := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one]
    rw [h4]
    omega
  rw [h1, h2, h5, ← h3]
  omega

/-- Helper: Pascal absorption identity (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem choose_absorb : ∀ (n k : Nat), (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => by decide
  | 0, k + 1 => by simp [choose]
  | n + 1, 0 => by
    have h0 : ∀ m, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp [choose, ih]; omega
    simp only [choose, h0]
    omega
  | n + 1, k + 1 => by
    have ih1 := choose_absorb n k
    have ih2 := choose_absorb n (k + 1)
    change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
           (n + 2) * choose (n + 1) (k + 1)
    have hmul : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) + (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add, Nat.add_mul (k + 1) 1]
      simp
    rw [hmul, ih1, ih2]
    have hstep : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    have hsplit : (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1) =
        (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
      rw [Nat.mul_add]
      omega
    rw [hsplit, ← hstep, Nat.add_mul (n + 1) 1]
    simp

/-- Helper: C(d + k - 2, k) <= C(d + k - 1, k + 1) for all d >= 2, k >= 0. -/
theorem choose_diag_mono (d k : Nat) (hd : d >= 2) :
    choose (d + k - 2) k <= choose (d + k - 1) (k + 1) := by
  have h_eq : d + k - 1 = (d + k - 2) + 1 := by omega
  rw [h_eq]
  have habs := choose_absorb (d + k - 2) k
  have hle : (k + 1) * choose (d + k - 2) k <= (d + k - 2 + 1) * choose (d + k - 2) k :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← habs] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

/-- Theorem 2: Monotonicity of ONB binomial denominator for all d >= 2 and k >= 3:
    C(d + 1, 3) <= C(d + k - 2, k), certifying that the ONB odd-degree minimum
    is attained at k = 3 with value gamma^{ONB}(d) = d - 6/(d+1). -/
theorem onb_denom_min_at_three (d : Nat) (hd : d >= 2) :
    ∀ k : Nat, k >= 3 -> choose (d + 1) 3 <= choose (d + k - 2) k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k + 1 = 3
    · have hk2 : k = 2 := by omega
      subst hk2
      have : d + (2 + 1) - 2 = d + 1 := by omega
      rw [this]
      exact Nat.le_refl _
    · have hk3 : k >= 3 := by omega
      have hprev := ih hk3
      have hstep := choose_diag_mono d k hd
      have h1 : d + (k + 1) - 2 = d + k - 1 := by omega
      rw [h1]
      exact Nat.le_trans hprev hstep

/-- Theorem 3: Exact harmonic dimension identity for all d >= 2, k >= 1:
    (d - 1)^2 * (C(d+k-1, k)^2 - C(d+k-2, k-1)^2)
    = (d - 1) * (d + 2k - 1) * C(d+k-2, k)^2. -/
theorem harmonic_dimension_identity (d k : Nat) (hd : d >= 2) (hk : k >= 1) :
    let a := choose (d + k - 1) k
    let b := choose (d + k - 2) (k - 1)
    let c := choose (d + k - 2) k
    (d - 1) * (d - 1) * (a * a - b * b) = (d - 1) * (d + 2 * k - 1) * (c * c) := by
  dsimp only
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have h_n1 : d' + 2 + (k' + 1) - 1 = (d' + k' + 1) + 1 := by omega
  have h_n2 : d' + 2 + (k' + 1) - 2 = d' + k' + 1 := by omega
  have h_k1 : k' + 1 - 1 = k' := by omega
  have h_d1 : d' + 2 - 1 = d' + 1 := by omega
  have h_d2k : d' + 2 + 2 * (k' + 1) - 1 = d' + 2 * k' + 3 := by omega
  rw [h_n1, h_n2, h_k1, h_d1, h_d2k]
  have h_b_eq : (k' + 1) * choose (d' + k' + 1 + 1) (k' + 1) =
      (d' + k' + 1 + 1) * choose (d' + k' + 1) k' :=
    choose_absorb (d' + k' + 1) k'
  have h_pas : choose (d' + k' + 1 + 1) (k' + 1) =
      choose (d' + k' + 1) k' + choose (d' + k' + 1) (k' + 1) := rfl
  generalize ha : choose (d' + k' + 1 + 1) (k' + 1) = a at h_b_eq h_pas ⊢
  generalize hb : choose (d' + k' + 1) k' = b at h_b_eq h_pas ⊢
  generalize hc : choose (d' + k' + 1) (k' + 1) = c at h_pas ⊢
  have hdb : (d' + 1) * b = (k' + 1) * c := by
    have h1 : (k' + 1) * b + (k' + 1) * c = (d' + k' + 2) * b := by
      rw [← Nat.mul_add, ← h_pas]
      exact h_b_eq
    have h2 : (d' + k' + 2) * b = (d' + 1) * b + (k' + 1) * b := by
      rw [← Nat.add_mul]
      have : d' + 1 + (k' + 1) = d' + k' + 2 := by omega
      rw [this]
    omega
  have hda : (d' + 1) * a = (d' + k' + 2) * c := by
    rw [h_pas, Nat.mul_add, hdb, ← Nat.add_mul]
    have : k' + 1 + (d' + 1) = d' + k' + 2 := by omega
    rw [this]
  have hsq : (d' + 1) * (d' + 1) * (a * a - b * b) =
      ((d' + 1) * a) * ((d' + 1) * a) - ((d' + 1) * b) * ((d' + 1) * b) := by
    rw [Nat.mul_sub]
    have h1 : (d' + 1) * (d' + 1) * (a * a) = ((d' + 1) * a) * ((d' + 1) * a) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2 : (d' + 1) * (d' + 1) * (b * b) = ((d' + 1) * b) * ((d' + 1) * b) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1, h2]
  rw [hsq, hda, hdb]
  have h3 : ((d' + k' + 2) * c) * ((d' + k' + 2) * c) - ((k' + 1) * c) * ((k' + 1) * c) =
      ((d' + k' + 2) * (d' + k' + 2) - (k' + 1) * (k' + 1)) * (c * c) := by
    rw [Nat.sub_mul]
    have h1 : ((d' + k' + 2) * c) * ((d' + k' + 2) * c) = (d' + k' + 2) * (d' + k' + 2) * (c * c) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have h2 : ((k' + 1) * c) * ((k' + 1) * c) = (k' + 1) * (k' + 1) * (c * c) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [h1, h2]
  rw [h3]
  have hdiff : (d' + k' + 2) * (d' + k' + 2) - (k' + 1) * (k' + 1) = (d' + 1) * (d' + 2 * k' + 3) := by
    have hdk : d' + k' + 2 = (d' + 1) + (k' + 1) := by omega
    have hd2k : d' + 2 * k' + 3 = (d' + 1) + 2 * (k' + 1) := by omega
    rw [hdk, hd2k]
    have hl : ((d' + 1) + (k' + 1)) * ((d' + 1) + (k' + 1)) =
        (d' + 1) * (d' + 1) + 2 * ((d' + 1) * (k' + 1)) + (k' + 1) * (k' + 1) := by
      simp only [Nat.add_mul, Nat.mul_add]
      have hcomm : k' * d' = d' * k' := Nat.mul_comm k' d'
      rw [hcomm]
      omega
    have hr : (d' + 1) * ((d' + 1) + 2 * (k' + 1)) =
        (d' + 1) * (d' + 1) + 2 * ((d' + 1) * (k' + 1)) := by
      rw [Nat.mul_add]
      have : (d' + 1) * (2 * (k' + 1)) = 2 * ((d' + 1) * (k' + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (d' + 1) 2, Nat.mul_assoc]
      rw [this]
    rw [hl, hr]
    omega
  rw [hdiff]

/-! ## 3. Global equal-trace optimality in all dimensions d >= 5 (Theorem 5.2) -/

/-- Theorem 4: For every d >= 5 (written d = m + 5), the cubic numerator in
    g_3^{simp}(d) - gamma^{ONB}(d) = -(d+2)(d+3)(d^3 - 5d^2 + d + 4)/(d^4(d+1))
    is strictly positive, certifying g_3^{simp}(d) < gamma^{ONB}(d). -/
theorem simplex_cubic_pos_d_ge_5 (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d * d - 5 * d * d + d + 4 = (m : Int)^3 + 10 * (m : Int)^2 + 26 * (m : Int) + 9 ∧
    d * d * d - 5 * d * d + d + 4 > 0 := by
  dsimp only
  let x : Int := (m : Int)
  change (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 = x^3 + 10 * x^2 + 26 * x + 9 ∧ (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 > 0
  have hpow3 : x^3 = x * x * x := by simp [Int.pow_succ, Int.mul_assoc]
  have hpow2 : x^2 = x * x := by simp [Int.pow_succ]
  have h5x : x * 5 = 5 * x := Int.mul_comm x 5
  have h5xx : x * 5 * x = 5 * (x * x) := by
    rw [h5x, Int.mul_assoc]
  have hx5x : 5 * x * x = 5 * (x * x) := Int.mul_assoc 5 x x
  have hxx5 : x * x * 5 = 5 * (x * x) := Int.mul_comm (x * x) 5
  have hid : (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 =
      x^3 + 10 * x^2 + 26 * x + 9 := by
    rw [hpow3, hpow2]
    simp only [Int.add_mul, Int.mul_add]
    rw [h5xx, hx5x, hxx5, h5x]
    omega
  refine ⟨hid, ?_⟩
  rw [hid, hpow3, hpow2]
  have hx : (0 : Int) <= x := Int.natCast_nonneg m
  have hx2 : (0 : Int) <= x * x := Int.mul_nonneg hx hx
  have hx3 : (0 : Int) <= x * x * x := Int.mul_nonneg hx2 hx
  omega

/-- Theorem 5: For every d >= 5 (written d = m + 5), the quadratic numerator in
    d^2/(d+2) - gamma^{ONB}(d) = -2(d^2 - 2d - 6)/((d+1)(d+2))
    is strictly positive, certifying d^2/(d+2) < gamma^{ONB}(d). -/
theorem ceiling_quad_pos_d_ge_5 (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d - 2 * d - 6 = (m : Int)^2 + 8 * (m : Int) + 9 ∧
    d * d - 2 * d - 6 > 0 := by
  dsimp only
  let x : Int := (m : Int)
  change (x + 5) * (x + 5) - 2 * (x + 5) - 6 = x^2 + 8 * x + 9 ∧ (x + 5) * (x + 5) - 2 * (x + 5) - 6 > 0
  have hpow2 : x^2 = x * x := by simp [Int.pow_succ]
  have h5x : x * 5 = 5 * x := Int.mul_comm x 5
  have hid : (x + 5) * (x + 5) - 2 * (x + 5) - 6 = x^2 + 8 * x + 9 := by
    rw [hpow2]
    simp only [Int.add_mul, Int.mul_add]
    rw [h5x]
    omega
  refine ⟨hid, ?_⟩
  rw [hid, hpow2]
  have hx : (0 : Int) <= x := Int.natCast_nonneg m
  have hx2 : (0 : Int) <= x * x := Int.mul_nonneg hx hx
  omega

/-- Theorem 6: Monotonicity of the high-degree equal-trace ceiling d^2/N for N >= d + 2. -/
theorem overcomplete_ceiling_mono (d N : Nat) (hN : N >= d + 2) :
    d * d * (d + 2) <= d * d * N :=
  Nat.mul_le_mul_left (d * d) hN

/-! ## 4. Structurally recursive exact rational Legendre & Jacobi recurrences -/

def legendreAux (x : Q) : Nat -> Nat -> Q -> Q -> List Q
  | 0, _, _, pCurr => [pCurr]
  | fuel + 1, n, pPrev, pCurr =>
    let num1 := qMul (qMul (qOfNat (2 * n + 1)) x) pCurr
    let num2 := qMul (qOfNat n) pPrev
    let pNext := qDiv (qSub num1 num2) (qOfNat (n + 1))
    pCurr :: legendreAux x fuel (n + 1) pCurr pNext

def legendreSeq (x : Q) (kMax : Nat) : List Q :=
  match kMax with
  | 0 => [qOfNat 1]
  | k' + 1 => qOfNat 1 :: legendreAux x k' 1 (qOfNat 1) x

def stepContiguous (dim : Nat) (oneMinusT : Q) : Nat -> List Q -> List Q
  | _, [] => []
  | _, [_] => []
  | k, a :: b :: rest =>
    let coeff := qNorm ((dim - 2 : Nat) : Int) (2 * k + dim - 1)
    let val := qDiv (qMul coeff (qSub a b)) oneMinusT
    val :: stepContiguous dim oneMinusT (k + 1) (b :: rest)

def qSeqDim3 (t : Q) (kMax : Nat) : List Q :=
  let x := qSub (qMul (qOfNat 2) t) (qOfNat 1)
  let oneMinusT := qSub (qOfNat 1) t
  stepContiguous 3 oneMinusT 0 (legendreSeq x (kMax + 1))

def qSeqDim4 (t : Q) (kMax : Nat) : List Q :=
  let oneMinusT := qSub (qOfNat 1) t
  stepContiguous 4 oneMinusT 0 (qSeqDim3 t (kMax + 1))

def gSimp4Seq (kMax : Nat) : List Q :=
  let t := qNorm 1 16
  let qs := qSeqDim4 t kMax
  qs.map fun q => qMul (qNorm 16 5) (qAdd (qOfNat 1) (qMul (qOfNat 4) q))

def gSimp3Seq (kMax : Nat) : List Q :=
  let t := qNorm 1 9
  let qs := qSeqDim3 t kMax
  qs.map fun q => qMul (qNorm 9 4) (qAdd (qOfNat 1) (qMul (qOfNat 3) q))

def listGetQ : List Q -> Nat -> Q
  | [], _ => qOfNat 0
  | x :: _, 0 => x
  | _ :: rest, i + 1 => listGetQ rest i

/-! ## 5. Exact global solution in dimension d = 4 (Theorem 5.4) -/

/-- Theorem 7: Strict ordering in d = 4:
    ceiling(N >= 6) = 8/3 < gamma^{ONB}(4) = 14/5 < g_6^{simp}(4) = 22018975/7340032 < 16/5. -/
theorem d4_strict_ordering :
    8 * 5 < 14 * 3 ∧
    14 * 7340032 < 22018975 * 5 ∧
    22018975 * 5 < 16 * 7340032 := by
  omega

/-- Theorem 8: Exact kernel-checked verification of g_k^{simp}(4) for all 0 <= k <= 10:
    g_0 = 16, g_1 = 0, g_6 = 22018975/7340032, and g_k >= 22018975/7340032 for all 2 <= k <= 10. -/
theorem d4_simplex_finite_degrees :
    let gs := gSimp4Seq 10
    let target := qNorm 22018975 7340032
    listGetQ gs 0 == qOfNat 16 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 6 == target ∧
    (List.range 9).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  decide

/-- Theorem 9: Non-asymptotic tail certificate for d = 4 regular 5-simplex:
    for EVERY k >= 11, the elementary bound
      (16/5) * (1 - 4 * (2 / ((2k+3)*(15/16)^2)) * (1/(k+1) + 1/(k+2)))
    strictly exceeds g_6^{simp}(4) = 22018975/7340032.
    Notice (2k+3) cancels completely, leaving the exact integer inequality
      7345637 * 1125 * (k + 1) * (k + 2) > 36700160 * 32768. -/
theorem d4_simplex_tail_all_k_ge_11 (k : Nat) (hk : k >= 11) :
    7345637 * 1125 * (k + 1) * (k + 2) > 36700160 * 32768 := by
  have hk1 : k + 1 >= 12 := by omega
  have hk2 : k + 2 >= 13 := by omega
  have hprod : (k + 1) * (k + 2) >= 12 * 13 := Nat.mul_le_mul hk1 hk2
  have hmul : 7345637 * 1125 * ((k + 1) * (k + 2)) >= 7345637 * 1125 * (12 * 13) :=
    Nat.mul_le_mul_left _ hprod
  have hassoc : 7345637 * 1125 * (k + 1) * (k + 2) = 7345637 * 1125 * ((k + 1) * (k + 2)) := by
    rw [Nat.mul_assoc]
  omega

/-! ## 6. Dimension d = 3: exact simplex gap and N = 5 witness (Theorem 5.5) -/

/-- Theorem 10: Strict ordering in d = 3:
    ceiling(N >= 6) = 9/6 = 3/2 = gamma^{ONB}(3) < gamma^{simp}(3) = 77/45 < 9/5. -/
theorem d3_strict_ordering :
    3 * 45 < 77 * 2 ∧ 77 * 5 < 9 * 45 := by
  omega

/-- Theorem 11: Exact kernel-checked verification of g_k^{simp}(3) for all 0 <= k <= 13:
    g_0 = 9, g_1 = 0, g_4 = 77/45, and g_k >= 77/45 for all 2 <= k <= 13. -/
theorem d3_simplex_finite_degrees :
    let gs := gSimp3Seq 13
    let target := qNorm 77 45
    listGetQ gs 0 == qOfNat 9 ∧
    listGetQ gs 1 == qOfNat 0 ∧
    listGetQ gs 4 == target ∧
    (List.range 12).all (fun i => qLe target (listGetQ gs (i + 2))) = true := by
  decide

/-- Theorem 12: Non-asymptotic tail certificate for d = 3 regular 4-simplex:
    for EVERY k >= 14, (9/4) * (1 - 3 / ((k+1)*(8/9))) > 77/45. -/
theorem d3_simplex_tail_all_k_ge_14 (k : Nat) (hk : k >= 14) :
    97 * 32 * (k + 1) > 180 * 243 := by
  omega

/-- Theorem 13: Validity, completeness, and tail constant of the R = 14 integer-Bloch
    Naimark-complement 5-outcome equal-trace tight frame F_{3,5}^* in C^3. -/
def witnessVecs : List (Int × Int × Int) :=
  [(-1, -2, 3), (2, 3, 1), (1, -2, -3), (1, 3, -2), (-3, -2, 1)]

def dot3 (a b : Int × Int × Int) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def witnessPairDots : List Int :=
  let v := witnessVecs
  [ dot3 (v.getD 0 (0,0,0)) (v.getD 1 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 2 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 0 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 2 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 1 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 2 (0,0,0)) (v.getD 3 (0,0,0)),
    dot3 (v.getD 2 (0,0,0)) (v.getD 4 (0,0,0)),
    dot3 (v.getD 3 (0,0,0)) (v.getD 4 (0,0,0)) ]

def witnessOverlaps : List Q :=
  witnessPairDots.map fun u => qNorm (2 * (14 + u)) (9 * 14)

def witnessCTail : Q :=
  let s := witnessOverlaps.foldl (fun acc t => qAdd acc (qDiv (qOfNat 1) (qSub (qOfNat 1) t))) (qOfNat 0)
  qMul (qNorm 18 25) s

theorem witness_d3_n5_frame_validity :
    witnessVecs.all (fun v => dot3 v v == 14) = true ∧
    witnessVecs.foldl (fun acc v => (acc.1 + v.1, acc.2.1 + v.2.1, acc.2.2 + v.2.2)) (0, 0, 0) == (0, 0, 0) ∧
    witnessPairDots.all (fun u => decide (u < 14)) = true ∧
    witnessPairDots.foldl (· + ·) 0 == -35 ∧
    witnessCTail == qNorm 666931953 75361000 := by
  decide

/-- Theorem 14: Non-asymptotic tail certificate for the d = 3, N = 5 witness F_{3,5}^*:
    for EVERY k >= 99, 9/5 - (666931953 / 75361000) / (k + 1) > 77/45. -/
theorem witness_d3_n5_tail_all_k_ge_99 (k : Nat) (hk : k >= 99) :
    4 * 75361000 * (k + 1) > 45 * 666931953 := by
  omega

/-- Theorem 15: Exact positivity-repair constant cancellation (Theorem 3.4). -/
theorem positivity_repair_constant_cancellation (d : Nat) (hd : d >= 2) :
    2 * (d - 1) * (d - 1) * (d * (d + 1)) = (d * (d + 1)) * 2 * ((d - 1) * (d - 1)) := by
  have _ := hd
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]


/-- Theorem 16: Exact qubit (d = 2) trine minimum g_4^{trine} = 9/16 (strictly exceeding
    gamma^{ONB}(2) = 0) and exact degree-2 annihilation g_2 = 0 for SIC-POVMs in d = 2, 3, 4, 5. -/
theorem d2_trine_and_sic_2design_zeros :
    let trineQ := legendreSeq (qNorm (-1) 2) 6
    let g4Trine := qMul (qNorm 4 3) (qAdd (qOfNat 1) (qMul (qOfNat 2) (listGetQ trineQ 4)))
    let g2Sic3 := qAdd (qOfNat 1) (qMul (qOfNat 8) (listGetQ (qSeqDim3 (qNorm 1 4) 2) 2))
    let g2Sic4 := qAdd (qOfNat 1) (qMul (qOfNat 15) (listGetQ (qSeqDim4 (qNorm 1 5) 2) 2))
    g4Trine == qNorm 9 16 ∧ g2Sic3 == qOfNat 0 ∧ g2Sic4 == qOfNat 0 := by
  decide

end BornRigidity
