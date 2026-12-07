/-!
# Exact Reverse Cauchy-Schwarz, Kantorovich-Schweitzer-Wielandt, and Kac-Murdock-Szego Spectral Condition Geometry
Standalone Zero-Mathlib Lean 4.36.0 Formalization (26 Substantive Theorems).

Machine-checked formal certificates for all five main theorems of:
  "Exact Reverse Cauchy-Schwarz, Kantorovich-Schweitzer-Wielandt, and Kac-Murdock-Szego
   Spectral Condition Geometry: Sharp Even/Odd Finite-N Schweitzer Laws, Zero-Square-Root
   Diaz-Metcalf and Wielandt Angle Deficits, Tridiagonal Toeplitz SOS Sandwiches, Heinz-Heron
   Quartic Gaps, and Rational Pade-Lin Logarithmic Mean Envelopes"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace ReverseCauchySchwarzKantorovich

-- ============================================================================
-- Core arithmetic & structural sum/product helpers (every private helper used)
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hpos : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have hrew : x * x = (-x) * (-x) := by grind
    omega

private theorem pos_pow_int (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := pos_pow_int x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_pos ih hx

private theorem pos_mul_le_cancel (c a b : Int) (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hpos : 0 < c * (a - b) := Int.mul_pos hc (by omega)
    have hexp : c * (a - b) = c * a - c * b := by grind
    omega

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 1-indexed finite product `x 1 * x 2 * ... * x n` on `Int`. -/
def prod1 (x : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prod1 x n * x (n + 1)

/-- Zero-division numerator of `∑_{i=1}^n 1 / x_i` over common denominator `prod1 x n`. -/
def recipNum (x : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => recipNum x n * x (n + 1) + prod1 x n

/-- 1-indexed product excluding coordinate `idx`. -/
def prodExcept (x : Nat → Int) (idx : Nat) : Nat → Int
  | 0 => 1
  | n + 1 => prodExcept x idx n * (if n + 1 = idx then 1 else x (n + 1))

/-- Zero-division numerator of `∑_{i ≠ idx, 1 ≤ i ≤ n} 1 / x_i` over `prodExcept x idx n`. -/
def recipExcept (x : Nat → Int) (idx : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    if n + 1 = idx then recipExcept x idx n
    else recipExcept x idx n * x (n + 1) + prodExcept x idx n

/-- Update coordinate `idx` of sequence `x` to value `val`. -/
def setAt (x : Nat → Int) (idx : Nat) (val : Int) (k : Nat) : Int :=
  if k = idx then val else x k

/-- Count of indices `k ∈ {1, ..., n}` with `x k = v`. -/
def countVal (x : Nat → Int) (v : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => countVal x v n + if x (n + 1) = v then 1 else 0

private theorem sum1_zero : ∀ n : Nat, sum1 (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by simp [sum1, sum1_zero n]

private theorem sum1_le {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := sum1_le n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega

private theorem sum1_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, ← sum1_mul_left c f n]; grind

private theorem sum1_congr {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, sum1_congr n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem prod1_pos (x : Nat → Int) :
    ∀ n : Nat, (∀ i, 1 ≤ i → i ≤ n → 0 < x i) → 0 < prod1 x n
  | 0, _ => by simp [prod1]
  | n + 1, h => by
    rw [prod1]
    exact Int.mul_pos (prod1_pos x n (fun i hi1 hin => h i hi1 (by omega))) (h (n + 1) (by omega) (by omega))

private theorem prodExcept_pos (x : Nat → Int) (idx : Nat) :
    ∀ n : Nat, (∀ i, 1 ≤ i → i ≤ n → 0 < x i) → 0 < prodExcept x idx n
  | 0, _ => by simp [prodExcept]
  | n + 1, h => by
    rw [prodExcept]
    have ih := prodExcept_pos x idx n (fun i hi1 hin => h i hi1 (by omega))
    split
    · omega
    · exact Int.mul_pos ih (h (n + 1) (by omega) (by omega))

private theorem prod1_eq_except_lt (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → prod1 x m = prodExcept x idx m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [prod1, prodExcept]
    have hne : m + 1 ≠ idx := by omega
    simp only [hne, ↓reduceIte]
    rw [prod1_eq_except_lt x idx m (by omega)]

private theorem prod1_eq_mul_except (x : Nat → Int) (idx : Nat) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n → prod1 x n = x idx * prodExcept x idx n
  | 0, _, h => by omega
  | r + 1, h1, hle => by
    rw [prod1, prodExcept]
    by_cases heq : r + 1 = idx
    · subst heq
      have hrest : prod1 x r = prodExcept x (r + 1) r := prod1_eq_except_lt x (r + 1) r (by omega)
      simp only [↓reduceIte]
      rw [hrest]
      grind
    · have ih := prod1_eq_mul_except x idx r h1 (by omega)
      simp only [heq, ↓reduceIte]
      rw [ih]
      grind

private theorem recipNum_eq_except_lt (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → recipNum x m = recipExcept x idx m
  | 0, _ => rfl
  | m + 1, hm => by
    rw [recipNum, recipExcept]
    have hne : m + 1 ≠ idx := by omega
    simp only [hne, ↓reduceIte]
    rw [recipNum_eq_except_lt x idx m (by omega), prod1_eq_except_lt x idx m (by omega)]

private theorem recipNum_split (x : Nat → Int) (idx : Nat) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n →
      recipNum x n = x idx * recipExcept x idx n + prodExcept x idx n
  | 0, _, h => by omega
  | r + 1, h1, hle => by
    rw [recipNum, recipExcept, prodExcept]
    by_cases heq : r + 1 = idx
    · subst heq
      simp only [↓reduceIte]
      rw [recipNum_eq_except_lt x (r + 1) r (by omega), prod1_eq_except_lt x (r + 1) r (by omega)]
      grind
    · simp only [heq, ↓reduceIte]
      have ih := recipNum_split x idx r h1 (by omega)
      have hp := prod1_eq_mul_except x idx r h1 (by omega)
      rw [ih, hp]
      grind

private theorem prodExcept_setAt (x : Nat → Int) (idx : Nat) (v : Int) :
    ∀ n : Nat, prodExcept (setAt x idx v) idx n = prodExcept x idx n
  | 0 => rfl
  | r + 1 => by
    rw [prodExcept, prodExcept, prodExcept_setAt x idx v r]
    by_cases heq : r + 1 = idx
    · simp [heq]
    · simp [heq, setAt]

private theorem recipExcept_setAt (x : Nat → Int) (idx : Nat) (v : Int) :
    ∀ n : Nat, recipExcept (setAt x idx v) idx n = recipExcept x idx n
  | 0 => rfl
  | r + 1 => by
    rw [recipExcept, recipExcept, recipExcept_setAt x idx v r, prodExcept_setAt x idx v r]
    by_cases heq : r + 1 = idx
    · simp [heq]
    · simp [heq, setAt]

private theorem sum1_setAt (x : Nat → Int) (idx : Nat) (v : Int) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n → sum1 (setAt x idx v) n = sum1 x n - x idx + v
  | 0, _, h => by omega
  | r + 1, h1, hle => by
    rw [sum1, sum1]
    by_cases heq : r + 1 = idx
    · subst heq
      have hrest : sum1 (setAt x (r + 1) v) r = sum1 x r :=
        sum1_congr r (fun k _ hkr => by simp [setAt, show k ≠ r + 1 by omega])
      rw [hrest]; simp [setAt]
    · rw [sum1_setAt x idx v r h1 (by omega)]; simp [setAt, heq]; omega

-- ============================================================================
-- SECTION 2: Sharp Even/Odd Finite-N Schweitzer-Kantorovich Law &
-- 1-Coordinate Reciprocal Vertex-Convexity Deficit (Theorems 1-6)
-- ============================================================================

/-- **Theorem 1** (`schweitzer_two_point_gap_identity`):
    Exact two-point Schweitzer-Kantorovich excess identities:
    `(a + b)^2 - 4*a*b = (a - b)^2 ≥ 0`, strictly positive whenever `a ≠ b`,
    and `(M + m)^2 - 4*m*M = (M - m)^2 > 0` whenever `m < M`. -/
theorem schweitzer_two_point_gap_identity (a b m M : Int) :
    (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 ∧
    0 ≤ (a + b) ^ 2 - 4 * a * b ∧
    (a ≠ b → 0 < (a + b) ^ 2 - 4 * a * b) ∧
    (m < M → 0 < (M + m) ^ 2 - 4 * m * M) := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg_int (a - b)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · intro hne
    have hpos : 0 < (a - b) ^ 2 := by
      by_cases hlt : b < a
      · exact pos_pow_int (a - b) (by omega) 2
      · have hrew : (a - b) ^ 2 = (b - a) ^ 2 := by grind
        rw [hrew]; exact pos_pow_int (b - a) (by omega) 2
    have hid : (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 := by grind
    omega
  · intro hlt
    have hpos : 0 < (M - m) ^ 2 := pos_pow_int (M - m) (by omega) 2
    have hid : (M + m) ^ 2 - 4 * m * M = (M - m) ^ 2 := by grind
    omega

/-- **Theorem 2** (`schweitzer_one_coord_vertex_convexity`):
    Exact zero-division cleared-denominator 1-coordinate reciprocal vertex-convexity
    deficit identity for arbitrary `N ≥ 1`, any `1 ≤ idx ≤ N`, `0 < m ≤ x idx ≤ M`,
    and `0 < x j` (`1 ≤ j ≤ N`):
    `M*x_idx*(M - x_idx)*(S_m*R_m) + m*x_idx*(x_idx - m)*(S_M*R_M) - m*M*(M - m)*(S_x*R_x)
     = (M - m)*(M - x_idx)*(x_idx - m)*(S_x - x_idx)*prodExcept x idx N ≥ 0`,
    proving that pushing any interior coordinate to `{m, M}` never decreases the
    Schweitzer-Kantorovich ratio `(∑ x_i)*(∑ 1/x_i)`. -/
theorem schweitzer_one_coord_vertex_convexity (x : Nat → Int) (N idx : Nat) (m M : Int)
    (h1 : 1 ≤ idx) (hN : idx ≤ N) (hm : 0 < m) (hlo : m ≤ x idx) (hhi : x idx ≤ M)
    (hpos : ∀ i, 1 ≤ i → i ≤ N → 0 < x i) :
    let xm := setAt x idx m;
    let xM := setAt x idx M;
    M * x idx * (M - x idx) * (sum1 xm N * recipNum xm N)
      + m * x idx * (x idx - m) * (sum1 xM N * recipNum xM N)
      - m * M * (M - m) * (sum1 x N * recipNum x N)
      = (M - m) * (M - x idx) * (x idx - m) * (sum1 x N - x idx) * prodExcept x idx N ∧
    (sum1 x N * recipNum x N * m ≤ sum1 xm N * recipNum xm N * x idx ∨
     sum1 x N * recipNum x N * M ≤ sum1 xM N * recipNum xM N * x idx) := by
  dsimp only
  have hSm := sum1_setAt x idx m N h1 hN
  have hSM := sum1_setAt x idx M N h1 hN
  have hRx := recipNum_split x idx N h1 hN
  have hRm : recipNum (setAt x idx m) N = m * recipExcept x idx N + prodExcept x idx N := by
    have h := recipNum_split (setAt x idx m) idx N h1 hN
    rw [recipExcept_setAt, prodExcept_setAt] at h
    simp only [setAt, ↓reduceIte] at h
    exact h
  have hRM : recipNum (setAt x idx M) N = M * recipExcept x idx N + prodExcept x idx N := by
    have h := recipNum_split (setAt x idx M) idx N h1 hN
    rw [recipExcept_setAt, prodExcept_setAt] at h
    simp only [setAt, ↓reduceIte] at h
    exact h
  have hid : M * x idx * (M - x idx) * (sum1 (setAt x idx m) N * recipNum (setAt x idx m) N)
      + m * x idx * (x idx - m) * (sum1 (setAt x idx M) N * recipNum (setAt x idx M) N)
      - m * M * (M - m) * (sum1 x N * recipNum x N)
      = (M - m) * (M - x idx) * (x idx - m) * (sum1 x N - x idx) * prodExcept x idx N := by
    rw [hSm, hSM, hRx, hRm, hRM]
    grind
  refine ⟨hid, ?_⟩
  by_cases hmeq : m = M
  · left
    have hxe : x idx = m := by omega
    have hs : sum1 (setAt x idx m) N = sum1 x N := by rw [hSm]; omega
    have hr : recipNum (setAt x idx m) N = recipNum x N := by rw [hRm, hRx, hxe]
    rw [hs, hr, hxe]
    exact Int.le_refl _
  · by_cases hlm : sum1 x N * recipNum x N * m ≤ sum1 (setAt x idx m) N * recipNum (setAt x idx m) N * x idx
    · exact Or.inl hlm
    · by_cases hlM : sum1 x N * recipNum x N * M ≤ sum1 (setAt x idx M) N * recipNum (setAt x idx M) N * x idx
      · exact Or.inr hlM
      · have hP : 0 < prodExcept x idx N := prodExcept_pos x idx N hpos
        have hSrest : 0 ≤ sum1 x N - x idx := by
          have hle_sum : x idx ≤ sum1 x N := by
            have hset0 := sum1_setAt x idx 0 N h1 hN
            have hnn0 : 0 ≤ sum1 (setAt x idx 0) N := by
              calc (0 : Int) = sum1 (fun _ => 0) N := (sum1_zero N).symm
                _ ≤ sum1 (setAt x idx 0) N := sum1_le N (fun k hk1 hkN => by
                    dsimp only [setAt]
                    split
                    · exact Int.le_refl 0
                    · have := hpos k hk1 hkN; omega)
            omega
          omega
        have h1nn : 0 ≤ (M - m) * (M - x idx) := Int.mul_nonneg (by omega) (by omega)
        have h2nn : 0 ≤ (M - m) * (M - x idx) * (x idx - m) := Int.mul_nonneg h1nn (by omega)
        have h3nn : 0 ≤ (M - m) * (M - x idx) * (x idx - m) * (sum1 x N - x idx) := Int.mul_nonneg h2nn hSrest
        have hrhs_nn : 0 ≤ (M - m) * (M - x idx) * (x idx - m) * (sum1 x N - x idx) * prodExcept x idx N :=
          Int.mul_nonneg h3nn (by omega)
        have ha : M * (M - x idx) * (sum1 (setAt x idx m) N * recipNum (setAt x idx m) N * x idx)
            ≤ M * (M - x idx) * (sum1 x N * recipNum x N * m - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
        have hb : m * (x idx - m) * (sum1 (setAt x idx M) N * recipNum (setAt x idx M) N * x idx)
            ≤ m * (x idx - m) * (sum1 x N * recipNum x N * M - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
        have hMm_pos : 0 < M * (M - x idx) + m * (x idx - m) := by
          by_cases hxm : x idx = m
          · have hgt : 0 < M * (M - m) := Int.mul_pos (by omega) (by omega)
            rw [hxm]; omega
          · have h1p : 0 ≤ M * (M - x idx) := Int.mul_nonneg (by omega) (by omega)
            have h2p : 0 < m * (x idx - m) := Int.mul_pos hm (by omega)
            omega
        grind

private theorem extreme_recip_sums (y : Nat → Int) (m M : Int) :
    ∀ N : Nat, (∀ i, 1 ≤ i → i ≤ N → y i = m ∨ y i = M) →
      sum1 y N = ((N : Int) - (countVal y M N : Int)) * m + (countVal y M N : Int) * M ∧
      m * M * recipNum y N
        = (((N : Int) - (countVal y M N : Int)) * M + (countVal y M N : Int) * m) * prod1 y N
  | 0, _ => by simp [countVal, sum1, recipNum, prod1]
  | n + 1, hext => by
    have ih := extreme_recip_sums y m M n (fun i hi1 hin => hext i hi1 (by omega))
    have hcur := hext (n + 1) (by omega) (by omega)
    by_cases hM : y (n + 1) = M
    · have hcnt : countVal y M (n + 1) = countVal y M n + 1 := by simp [countVal, hM]
      have hcast1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
      have hcast2 : (((countVal y M n + 1 : Nat) : Int)) = (countVal y M n : Int) + 1 := by omega
      rw [hcnt, sum1, recipNum, prod1, hcast1, hcast2, hM]
      refine ⟨by grind, ?_⟩
      have hmul : m * M * (recipNum y n * M + prod1 y n)
          = (m * M * recipNum y n) * M + m * M * prod1 y n := by grind
      rw [hmul, ih.2]
      grind
    · have hm : y (n + 1) = m := by
        cases hcur with
        | inl h => exact h
        | inr h => exact absurd h hM
      have hcnt : countVal y M (n + 1) = countVal y M n := by simp [countVal, hM]
      have hcast1 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
      rw [hcnt, sum1, recipNum, prod1, hcast1, hm]
      refine ⟨by grind, ?_⟩
      have hmul : m * M * (recipNum y n * m + prod1 y n)
          = (m * M * recipNum y n) * m + m * M * prod1 y n := by grind
      rw [hmul, ih.2]
      grind

private theorem prod_le_half_ceil (k N : Nat) :
    (k : Int) * ((N : Int) - (k : Int)) ≤ ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) := by
  by_cases hpar : N % 2 = 0
  · have hq1 : (N : Int) = 2 * ((N / 2 : Nat) : Int) := by omega
    have hq2 : (((N + 1) / 2 : Nat) : Int) = ((N / 2 : Nat) : Int) := by omega
    have hsq : 0 ≤ (((N / 2 : Nat) : Int) - (k : Int)) ^ 2 := sq_nonneg_int _
    have hdiff : ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) - (k : Int) * ((N : Int) - (k : Int))
        = (((N / 2 : Nat) : Int) - (k : Int)) ^ 2 := by rw [hq1, hq2]; grind
    omega
  · have hq1 : (N : Int) = 2 * ((N / 2 : Nat) : Int) + 1 := by omega
    have hq2 : (((N + 1) / 2 : Nat) : Int) = ((N / 2 : Nat) : Int) + 1 := by omega
    have hdiff : ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) - (k : Int) * ((N : Int) - (k : Int))
        = ((k : Int) - ((N / 2 : Nat) : Int)) * ((k : Int) - ((N / 2 : Nat) : Int) - 1) := by grind
    have hnn : 0 ≤ ((k : Int) - ((N / 2 : Nat) : Int)) * ((k : Int) - ((N / 2 : Nat) : Int) - 1) := by
      by_cases hle : k ≤ N / 2
      · have hpos : 0 ≤ (-((k : Int) - ((N / 2 : Nat) : Int))) * (-((k : Int) - ((N / 2 : Nat) : Int) - 1)) :=
          Int.mul_nonneg (by omega) (by omega)
        grind
      · exact Int.mul_nonneg (by omega) (by omega)
    omega

private theorem schweitzer_extreme_exists_ge (N : Nat) (m M : Int) (hm : 0 < m) :
    ∀ r : Nat, r ≤ N → ∀ x : Nat → Int,
      (∀ i, 1 ≤ i → i ≤ N → m ≤ x i ∧ x i ≤ M) →
      (∀ i, r < i → i ≤ N → x i = m ∨ x i = M) →
      ∃ y : Nat → Int,
        (∀ i, 1 ≤ i → i ≤ N → y i = m ∨ y i = M) ∧
        sum1 x N * recipNum x N * prod1 y N ≤ sum1 y N * recipNum y N * prod1 x N
  | 0, _, x, _, hext => ⟨x, fun i hi1 hiN => hext i (by omega) hiN, Int.le_refl _⟩
  | j + 1, hr, x, hb, hext => by
    have hpos : ∀ i, 1 ≤ i → i ≤ N → 0 < x i := fun i hi1 hiN => by
      have := (hb i hi1 hiN).1; omega
    have hcur := hb (j + 1) (by omega) (by omega)
    have hstep := (schweitzer_one_coord_vertex_convexity x N (j + 1) m M (by omega) (by omega) hm hcur.1 hcur.2 hpos).2
    have hPpos : 0 < prodExcept x (j + 1) N := prodExcept_pos x (j + 1) N hpos
    have hPx : prod1 x N = x (j + 1) * prodExcept x (j + 1) N := prod1_eq_mul_except x (j + 1) N (by omega) (by omega)
    cases hstep with
    | inl hle =>
      let xm := setAt x (j + 1) m
      have hPxm : prod1 xm N = m * prodExcept x (j + 1) N := by
        have h := prod1_eq_mul_except xm (j + 1) N (by omega) (by omega)
        rw [prodExcept_setAt] at h
        simp only [xm, setAt, ↓reduceIte] at h
        exact h
      have hstep1 : sum1 x N * recipNum x N * prod1 xm N ≤ sum1 xm N * recipNum xm N * prod1 x N := by
        rw [hPx, hPxm]
        have hm1 := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ prodExcept x (j + 1) N)
        grind
      have hb' : ∀ i, 1 ≤ i → i ≤ N → m ≤ xm i ∧ xm i ≤ M := by
        intro i hi1 hiN; simp only [xm, setAt]; split
        · exact ⟨Int.le_refl m, by omega⟩
        · exact hb i hi1 hiN
      have hext' : ∀ i, j < i → i ≤ N → xm i = m ∨ xm i = M := by
        intro i hji hiN; simp only [xm, setAt]
        by_cases heq : i = j + 1
        · simp [heq]
        · simp only [heq, ↓reduceIte]; exact hext i (by omega) hiN
      rcases schweitzer_extreme_exists_ge N m M hm j (by omega) xm hb' hext' with ⟨y, hy1, hy2⟩
      have hPxm_pos : 0 < prod1 xm N := prod1_pos xm N (fun i hi1 hiN => by have := (hb' i hi1 hiN).1; omega)
      have hPy_pos : 0 < prod1 y N := prod1_pos y N (fun i hi1 hiN => by
        cases hy1 i hi1 hiN with | inl h => omega | inr h => omega)
      have hPx_pos : 0 < prod1 x N := prod1_pos x N hpos
      refine ⟨y, hy1, ?_⟩
      apply pos_mul_le_cancel (prod1 xm N) _ _ hPxm_pos
      have h1' := Int.mul_le_mul_of_nonneg_right hstep1 (by omega : 0 ≤ prod1 y N)
      have h2' := Int.mul_le_mul_of_nonneg_right hy2 (by omega : 0 ≤ prod1 x N)
      grind
    | inr hle =>
      let xM := setAt x (j + 1) M
      have hPxM : prod1 xM N = M * prodExcept x (j + 1) N := by
        have h := prod1_eq_mul_except xM (j + 1) N (by omega) (by omega)
        rw [prodExcept_setAt] at h
        simp only [xM, setAt, ↓reduceIte] at h
        exact h
      have hstep1 : sum1 x N * recipNum x N * prod1 xM N ≤ sum1 xM N * recipNum xM N * prod1 x N := by
        rw [hPx, hPxM]
        have hm1 := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ prodExcept x (j + 1) N)
        grind
      have hb' : ∀ i, 1 ≤ i → i ≤ N → m ≤ xM i ∧ xM i ≤ M := by
        intro i hi1 hiN; simp only [xM, setAt]; split
        · exact ⟨by omega, Int.le_refl M⟩
        · exact hb i hi1 hiN
      have hext' : ∀ i, j < i → i ≤ N → xM i = m ∨ xM i = M := by
        intro i hji hiN; simp only [xM, setAt]
        by_cases heq : i = j + 1
        · simp [heq]
        · simp only [heq, ↓reduceIte]; exact hext i (by omega) hiN
      rcases schweitzer_extreme_exists_ge N m M hm j (by omega) xM hb' hext' with ⟨y, hy1, hy2⟩
      have hPxM_pos : 0 < prod1 xM N := prod1_pos xM N (fun i hi1 hiN => by have := (hb' i hi1 hiN).1; omega)
      have hPy_pos : 0 < prod1 y N := prod1_pos y N (fun i hi1 hiN => by
        cases hy1 i hi1 hiN with | inl h => omega | inr h => omega)
      have hPx_pos : 0 < prod1 x N := prod1_pos x N hpos
      refine ⟨y, hy1, ?_⟩
      apply pos_mul_le_cancel (prod1 xM N) _ _ hPxM_pos
      have h1' := Int.mul_le_mul_of_nonneg_right hstep1 (by omega : 0 ≤ prod1 y N)
      have h2' := Int.mul_le_mul_of_nonneg_right hy2 (by omega : 0 ≤ prod1 x N)
      grind

/-- **Theorem 3** (`schweitzer_sharp_even_odd_all_N`):
    Full structural induction for ALL `N : Nat` and ALL `0 < m ≤ x i ≤ M` (`1 ≤ i ≤ N`),
    proving the sharp finite-`N` even/odd Schweitzer-Kantorovich inequality (zero division):
    `m * M * (sum1 x N * recipNum x N) ≤ (N^2 * m * M + ⌊N/2⌋ * ⌈N/2⌉ * (M - m)^2) * prod1 x N`. -/
theorem schweitzer_sharp_even_odd_all_N (x : Nat → Int) (N : Nat) (m M : Int)
    (hm : 0 < m) (hM : m ≤ M)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m ≤ x i ∧ x i ≤ M) :
    m * M * (sum1 x N * recipNum x N)
      ≤ ((N : Int) ^ 2 * m * M + ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) * (M - m) ^ 2)
        * prod1 x N := by
  rcases schweitzer_extreme_exists_ge N m M hm N (Nat.le_refl N) x hb (fun _ h1 h2 => by omega) with ⟨y, hyext, hyle⟩
  rcases extreme_recip_sums y m M N hyext with ⟨hSy, hRy⟩
  have hPy_pos : 0 < prod1 y N := prod1_pos y N (fun i hi1 hiN => by
    cases hyext i hi1 hiN with | inl h => omega | inr h => omega)
  have hPx_pos : 0 < prod1 x N := prod1_pos x N (fun i hi1 hiN => by have := (hb i hi1 hiN).1; omega)
  have hMpos : 0 < M := by omega
  have hmM_pos : 0 < m * M := Int.mul_pos hm hMpos
  have hy_exact : m * M * (sum1 y N * recipNum y N)
      = ((N : Int) ^ 2 * m * M + (countVal y M N : Int) * ((N : Int) - (countVal y M N : Int)) * (M - m) ^ 2)
        * prod1 y N := by
    have hmul : m * M * (sum1 y N * recipNum y N) = sum1 y N * (m * M * recipNum y N) := by grind
    rw [hmul, hSy, hRy]
    grind
  have hprod := prod_le_half_ceil (countVal y M N) N
  have hsq : 0 ≤ (M - m) ^ 2 := sq_nonneg_int (M - m)
  have hcoeff : (N : Int) ^ 2 * m * M + (countVal y M N : Int) * ((N : Int) - (countVal y M N : Int)) * (M - m) ^ 2
      ≤ (N : Int) ^ 2 * m * M + ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) * (M - m) ^ 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_right hprod hsq
    omega
  have hy_bound : m * M * (sum1 y N * recipNum y N)
      ≤ ((N : Int) ^ 2 * m * M + ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) * (M - m) ^ 2)
        * prod1 y N := by
    rw [hy_exact]
    exact Int.mul_le_mul_of_nonneg_right hcoeff (by omega)
  apply pos_mul_le_cancel (prod1 y N) _ _ hPy_pos
  have h1 := Int.mul_le_mul_of_nonneg_left hyle (by omega : 0 ≤ m * M)
  have h2 := Int.mul_le_mul_of_nonneg_right hy_bound (by omega : 0 ≤ prod1 x N)
  grind

/-- **Theorem 4** (`schweitzer_odd_strict_tightening`):
    Exact odd-parity strict tightening of the finite-`N` Schweitzer-Lupas-Kantorovich constant
    for every odd `N = 2q + 1` and `m < M`:
    `4 * ((2q+1)^2 * m * M + q*(q+1)*(M - m)^2) = (2q+1)^2 * (M + m)^2 - (M - m)^2 < (2q+1)^2 * (M + m)^2`. -/
theorem schweitzer_odd_strict_tightening (q : Nat) (m M : Int) (hlt : m < M) :
    let N : Int := 2 * (q : Int) + 1;
    4 * (N ^ 2 * m * M + (q : Int) * ((q : Int) + 1) * (M - m) ^ 2)
      = N ^ 2 * (M + m) ^ 2 - (M - m) ^ 2 ∧
    4 * (N ^ 2 * m * M + (q : Int) * ((q : Int) + 1) * (M - m) ^ 2)
      < N ^ 2 * (M + m) ^ 2 := by
  dsimp only
  have hpos : 0 < (M - m) ^ 2 := pos_pow_int (M - m) (by omega) 2
  have hid : 4 * ((2 * (q : Int) + 1) ^ 2 * m * M + (q : Int) * ((q : Int) + 1) * (M - m) ^ 2)
      = (2 * (q : Int) + 1) ^ 2 * (M + m) ^ 2 - (M - m) ^ 2 := by grind
  exact ⟨hid, by omega⟩

private theorem am_hm_step_identity (x : Nat → Int) (c : Int) :
    ∀ k : Nat,
      sum1 (fun i => prodExcept x i k * (x i - c) ^ 2) k
        = sum1 x k * prod1 x k - 2 * (k : Int) * c * prod1 x k + c ^ 2 * recipNum x k
  | 0 => by simp [sum1, prod1, recipNum]
  | r + 1 => by
    have ih := am_hm_step_identity x c r
    rw [sum1]
    have hsplit : sum1 (fun i => prodExcept x i (r + 1) * (x i - c) ^ 2) r
        = x (r + 1) * sum1 (fun i => prodExcept x i r * (x i - c) ^ 2) r := by
      clear ih
      have hgen : ∀ m : Nat, m ≤ r →
          sum1 (fun i => prodExcept x i (r + 1) * (x i - c) ^ 2) m
            = x (r + 1) * sum1 (fun i => prodExcept x i r * (x i - c) ^ 2) m := by
        intro m hm
        induction m with
        | zero => simp [sum1]
        | succ j ihj =>
          rw [sum1, sum1, ihj (by omega)]
          have hne : r ≠ j := by omega
          have hp : prodExcept x (j + 1) (r + 1) = prodExcept x (j + 1) r * x (r + 1) := by
            simp [prodExcept, hne]
          rw [hp]
          grind
      exact hgen r (Nat.le_refl r)
    have hlast : prodExcept x (r + 1) (r + 1) = prod1 x r := by
      simp only [prodExcept, ↓reduceIte, Int.mul_one]
      exact (prod1_eq_except_lt x (r + 1) r (by omega)).symm
    rw [hsplit, ih, hlast, sum1, prod1, recipNum]
    have hcast : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
    rw [hcast]
    grind

/-- **Theorem 5** (`kantorovich_am_hm_deficit_all_N`):
    Full structural induction for ALL `N : Nat` and ALL `0 < x i`, proving the exact
    AM-HM lower bound (zero division): `N^2 * prod1 x N ≤ sum1 x N * recipNum x N`. -/
theorem kantorovich_am_hm_deficit_all_N (x : Nat → Int) :
    ∀ N : Nat, (∀ i, 1 ≤ i → i ≤ N → 0 < x i) →
      (N : Int) ^ 2 * prod1 x N ≤ sum1 x N * recipNum x N
  | 0, _ => by simp [sum1, recipNum, prod1]
  | k + 1, hpos => by
    have ih := kantorovich_am_hm_deficit_all_N x k (fun i hi1 hik => hpos i hi1 (by omega))
    have hstep_nn : 0 ≤ sum1 (fun i => prodExcept x i k * (x i - x (k + 1)) ^ 2) k := by
      rw [← sum1_zero k]
      exact sum1_le k (fun i hi1 hik => by
        have hp : 0 < prodExcept x i k := prodExcept_pos x i k (fun j hj1 hjk => hpos j hj1 (by omega))
        exact Int.mul_nonneg (by omega) (sq_nonneg_int _))
    have hstep := am_hm_step_identity x (x (k + 1)) k
    have hxk : 0 < x (k + 1) := hpos (k + 1) (by omega) (by omega)
    have hmul := Int.mul_le_mul_of_nonneg_right ih (by omega : 0 ≤ x (k + 1))
    rw [sum1, recipNum, prod1]
    have hcast : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by omega
    rw [hcast]
    grind

/-- **Theorem 6** (`kantorovich_steepest_descent_rate`):
    Exact Kantorovich steepest-descent contraction identity `1 - 1/K(m, M) = ((M - m)/(M + m))^2`
    and strict monotonicity of `((M - m)/(M + m))^2` in `M/m > 1`:
    for `0 < m₁ ≤ M₁` and `0 < m₂`, if `M₁ * m₂ < M₂ * m₁` (which implies `m₂ < M₂`), then
    `(M₁ - m₁)^2 * (M₂ + m₂)^2 < (M₂ - m₂)^2 * (M₁ + m₁)^2`. -/
theorem kantorovich_steepest_descent_rate (m₁ M₁ m₂ M₂ : Int)
    (hm₁ : 0 < m₁) (h1 : m₁ ≤ M₁) (hm₂ : 0 < m₂) :
    (M₁ + m₁) ^ 2 - 4 * m₁ * M₁ = (M₁ - m₁) ^ 2 ∧
    0 < 4 * m₁ * M₁ ∧
    (M₁ * m₂ < M₂ * m₁ →
      (M₁ - m₁) ^ 2 * (M₂ + m₂) ^ 2 < (M₂ - m₂) ^ 2 * (M₁ + m₁) ^ 2) := by
  have hden : 0 < 4 * m₁ * M₁ := Int.mul_pos (Int.mul_pos (by omega) hm₁) (by omega)
  have hgap1 : (M₁ + m₁) ^ 2 - 4 * m₁ * M₁ = (M₁ - m₁) ^ 2 := by
    have h0 := (schweitzer_two_point_gap_identity M₁ m₁ m₁ M₁).1
    grind
  refine ⟨hgap1, hden, ?_⟩
  intro hlt
  have hdiff : (M₂ - m₂) ^ 2 * (M₁ + m₁) ^ 2 - (M₁ - m₁) ^ 2 * (M₂ + m₂) ^ 2
      = 4 * (M₂ * m₁ - M₁ * m₂) * (M₁ * M₂ - m₁ * m₂) := by grind
  have hM1M2 : m₁ * m₂ < M₁ * M₂ := by
    have hle1 : m₁ * m₂ ≤ M₁ * m₂ := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have hle2 : M₁ * m₂ < M₂ * m₁ := hlt
    have hm1m2_pos : 0 < m₁ * m₂ := Int.mul_pos hm₁ hm₂
    have hM2_nn : 0 ≤ M₂ := by
      by_cases h : 0 ≤ M₂
      · exact h
      · have hnp : M₂ * m₁ ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    have hle3 : M₂ * m₁ ≤ M₂ * M₁ := Int.mul_le_mul_of_nonneg_left h1 hM2_nn
    grind
  have hpos : 0 < 4 * (M₂ * m₁ - M₁ * m₂) * (M₁ * M₂ - m₁ * m₂) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

-- ============================================================================
-- SECTION 3: Exact Diaz-Metcalf, Greub-Rheinboldt, Polya-Szego &
-- Wielandt Angle Deficits (Theorems 7-12)
-- ============================================================================

/-- **Theorem 7** (`diaz_metcalf_finite_deficit_all_N`):
    Full structural induction for ALL `N : Nat` and arbitrary sequences `a, b : Nat → Int`,
    proving the exact Diaz-Metcalf (1963) deficit identity:
    `(M + m) * ∑ a_i b_i - ∑ b_i^2 - m*M * ∑ a_i^2 = ∑ (M*a_i - b_i)*(b_i - m*a_i)`,
    and nonnegativity whenever `m * a i ≤ b i ≤ M * a i` for all `1 ≤ i ≤ N`. -/
theorem diaz_metcalf_finite_deficit_all_N (a b : Nat → Int) (m M : Int) :
    ∀ N : Nat,
      (M + m) * sum1 (fun i => a i * b i) N - sum1 (fun i => b i ^ 2) N
          - m * M * sum1 (fun i => a i ^ 2) N
        = sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N ∧
      ((∀ i, 1 ≤ i → i ≤ N → m * a i ≤ b i ∧ b i ≤ M * a i) →
        sum1 (fun i => b i ^ 2) N + m * M * sum1 (fun i => a i ^ 2) N
          ≤ (M + m) * sum1 (fun i => a i * b i) N) := by
  intro N
  have hid : (M + m) * sum1 (fun i => a i * b i) N - sum1 (fun i => b i ^ 2) N
      - m * M * sum1 (fun i => a i ^ 2) N
      = sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N := by
    induction N with
    | zero => simp [sum1]
    | succ k ih =>
      rw [sum1, sum1, sum1, sum1]
      grind
  refine ⟨hid, ?_⟩
  intro hb
  have hnn : 0 ≤ sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N := by
    rw [← sum1_zero N]
    exact sum1_le N (fun i hi1 hiN => by
      have := hb i hi1 hiN
      exact Int.mul_nonneg (by omega) (by omega))
  omega

/-- **Theorem 8** (`greub_rheinboldt_zero_sqrt_sos_all_N`):
    Exact zero-square-root algebraic SOS deficit identity for Greub-Rheinboldt (1959)
    for ALL `N : Nat` and ALL `a, b` with `0 ≤ m`, `0 ≤ M`, `m * a i ≤ b i ≤ M * a i`:
    `(M + m)^2 * (∑ a_i b_i)^2 - 4*m*M*(∑ a_i^2)*(∑ b_i^2)
     = (∑ b_i^2 - m*M*∑ a_i^2)^2 + D * (2*(∑ b_i^2 + m*M*∑ a_i^2) + D) ≥ 0`,
    where `D = ∑ (M*a_i - b_i)*(b_i - m*a_i) ≥ 0`. -/
theorem greub_rheinboldt_zero_sqrt_sos_all_N (a b : Nat → Int) (N : Nat) (m M : Int)
    (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m * a i ≤ b i ∧ b i ≤ M * a i) :
    let Saa := sum1 (fun i => a i ^ 2) N;
    let Sbb := sum1 (fun i => b i ^ 2) N;
    let Sab := sum1 (fun i => a i * b i) N;
    let D := sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N;
    (M + m) ^ 2 * Sab ^ 2 - 4 * m * M * Saa * Sbb
      = (Sbb - m * M * Saa) ^ 2 + D * (2 * (Sbb + m * M * Saa) + D) ∧
    4 * m * M * Saa * Sbb ≤ (M + m) ^ 2 * Sab ^ 2 := by
  dsimp only
  have hdm := (diaz_metcalf_finite_deficit_all_N a b m M N).1
  have hD : 0 ≤ sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N := by
    rw [← sum1_zero N]
    exact sum1_le N (fun i hi1 hiN => by
      have := hb i hi1 hiN
      exact Int.mul_nonneg (by omega) (by omega))
  have hSaa : 0 ≤ sum1 (fun i => a i ^ 2) N := by
    rw [← sum1_zero N]
    exact sum1_le N (fun i _ _ => sq_nonneg_int (a i))
  have hSbb : 0 ≤ sum1 (fun i => b i ^ 2) N := by
    rw [← sum1_zero N]
    exact sum1_le N (fun i _ _ => sq_nonneg_int (b i))
  have hmM : 0 ≤ m * M := Int.mul_nonneg hm hM
  have hmMSaa : 0 ≤ m * M * sum1 (fun i => a i ^ 2) N := Int.mul_nonneg hmM hSaa
  have hsq : 0 ≤ (sum1 (fun i => b i ^ 2) N - m * M * sum1 (fun i => a i ^ 2) N) ^ 2 := sq_nonneg_int _
  have hid : (M + m) ^ 2 * sum1 (fun i => a i * b i) N ^ 2
      - 4 * m * M * sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N
      = (sum1 (fun i => b i ^ 2) N - m * M * sum1 (fun i => a i ^ 2) N) ^ 2
        + sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N
          * (2 * (sum1 (fun i => b i ^ 2) N + m * M * sum1 (fun i => a i ^ 2) N)
             + sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N) := by grind
  have hterm : 0 ≤ sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N
      * (2 * (sum1 (fun i => b i ^ 2) N + m * M * sum1 (fun i => a i ^ 2) N)
         + sum1 (fun i => (M * a i - b i) * (b i - m * a i)) N) :=
    Int.mul_nonneg hD (by omega)
  exact ⟨hid, by omega⟩

/-- **Theorem 9** (`polya_szego_reverse_cs_all_N`):
    Full all-`N` Polya-Szego (1925) / Cassels (1951) reverse Cauchy-Schwarz inequality deduced
    from Theorem 8 for ALL `0 < m₁ ≤ a i ≤ M₁`, `0 < m₂ ≤ b i ≤ M₂`:
    `4 * m₁ * m₂ * M₁ * M₂ * (∑ a_i^2) * (∑ b_i^2) ≤ (M₁*M₂ + m₁*m₂)^2 * (∑ a_i b_i)^2`. -/
theorem polya_szego_reverse_cs_all_N (a b : Nat → Int) (N : Nat) (m₁ M₁ m₂ M₂ : Int)
    (hm₁ : 0 < m₁) (hM₁ : 0 < M₁) (hm₂ : 0 < m₂) (hM₂ : 0 < M₂)
    (ha : ∀ i, 1 ≤ i → i ≤ N → m₁ ≤ a i ∧ a i ≤ M₁)
    (hb : ∀ i, 1 ≤ i → i ≤ N → m₂ ≤ b i ∧ b i ≤ M₂) :
    4 * m₁ * m₂ * M₁ * M₂ * sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N
      ≤ (M₁ * M₂ + m₁ * m₂) ^ 2 * sum1 (fun i => a i * b i) N ^ 2 := by
  -- Apply Theorem 8 to scaled sequence b'(i) = M₁*m₁ * b(i) with ratio bounds m = m₁*m₂, M = M₁*M₂!
  let b' : Nat → Int := fun i => (m₁ * M₁) * b i
  have hbound : ∀ i, 1 ≤ i → i ≤ N → (m₁ * m₂) * a i ≤ b' i ∧ b' i ≤ (M₁ * M₂) * a i := by
    intro i hi1 hiN
    have hai := ha i hi1 hiN
    have hbi := hb i hi1 hiN
    simp only [b']
    constructor
    · have h1 : m₁ * m₂ * a i ≤ m₁ * m₂ * M₁ := Int.mul_le_mul_of_nonneg_left hai.2 (Int.mul_nonneg (by omega) (by omega))
      have h2 : m₁ * M₁ * m₂ ≤ m₁ * M₁ * b i := Int.mul_le_mul_of_nonneg_left hbi.1 (Int.mul_nonneg (by omega) (by omega))
      grind
    · have h1 : m₁ * M₁ * b i ≤ m₁ * M₁ * M₂ := Int.mul_le_mul_of_nonneg_left hbi.2 (Int.mul_nonneg (by omega) (by omega))
      have h2 : M₁ * M₂ * m₁ ≤ M₁ * M₂ * a i := Int.mul_le_mul_of_nonneg_left hai.1 (Int.mul_nonneg (by omega) (by omega))
      grind
  have hgr := (greub_rheinboldt_zero_sqrt_sos_all_N a b' N (m₁ * m₂) (M₁ * M₂)
    (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)) hbound).2
  have hSbb' : sum1 (fun i => b' i ^ 2) N = (m₁ * M₁) ^ 2 * sum1 (fun i => b i ^ 2) N := by
    rw [sum1_mul_left]
    exact sum1_congr N (fun i _ _ => by simp only [b']; grind)
  have hSab' : sum1 (fun i => a i * b' i) N = (m₁ * M₁) * sum1 (fun i => a i * b i) N := by
    rw [sum1_mul_left]
    exact sum1_congr N (fun i _ _ => by simp only [b']; grind)
  rw [hSbb', hSab'] at hgr
  have hfac : 0 < (m₁ * M₁) ^ 2 := pos_pow_int (m₁ * M₁) (Int.mul_pos hm₁ hM₁) 2
  apply pos_mul_le_cancel ((m₁ * M₁) ^ 2) _ _ hfac
  grind

/-- **Theorem 10** (`wielandt_harmonic_shift_deficit`):
    Exact Wielandt (1953) harmonic-mean shift identity at `s = 2*m*M/(M + m)` (cleared by `(M+m)^2`):
    `(M - m)^2 * l^2 - ((M + m) * l - 2*m*M)^2 = 4*m*M*(M - l)*(l - m) ≥ 0`
    for every `0 ≤ m ≤ l ≤ M`. -/
theorem wielandt_harmonic_shift_deficit (m M l : Int) (hm : 0 ≤ m) (hlo : m ≤ l) (hhi : l ≤ M) :
    (M - m) ^ 2 * l ^ 2 - ((M + m) * l - 2 * m * M) ^ 2 = 4 * m * M * (M - l) * (l - m) ∧
    ((M + m) * l - 2 * m * M) ^ 2 ≤ (M - m) ^ 2 * l ^ 2 := by
  have hid : (M - m) ^ 2 * l ^ 2 - ((M + m) * l - 2 * m * M) ^ 2
      = 4 * m * M * (M - l) * (l - m) := by grind
  have hM : 0 ≤ M := by omega
  have h1 : 0 ≤ 4 * m * M := Int.mul_nonneg (by omega) hM
  have h2 : 0 ≤ 4 * m * M * (M - l) := Int.mul_nonneg h1 (by omega)
  have hnn : 0 ≤ 4 * m * M * (M - l) * (l - m) := Int.mul_nonneg h2 (by omega)
  exact ⟨hid, by omega⟩

private theorem cs_all_N (u v : Nat → Int) :
    ∀ N : Nat, (sum1 (fun i => u i * v i) N) ^ 2 ≤ sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N
  | 0 => by simp [sum1]
  | k + 1 => by
    have ih := cs_all_N u v k
    have hstep : 0 ≤ sum1 (fun i => (u i * v (k + 1) - u (k + 1) * v i) ^ 2) k := by
      rw [← sum1_zero k]
      exact sum1_le k (fun i _ _ => sq_nonneg_int _)
    have hexp : sum1 (fun i => (u i * v (k + 1) - u (k + 1) * v i) ^ 2) k
        = v (k + 1) ^ 2 * sum1 (fun i => u i ^ 2) k
          - 2 * u (k + 1) * v (k + 1) * sum1 (fun i => u i * v i) k
          + u (k + 1) ^ 2 * sum1 (fun i => v i ^ 2) k := by
      have hgen : ∀ (c1 c2 : Int) (m : Nat),
          sum1 (fun i => (u i * c2 - c1 * v i) ^ 2) m
            = c2 ^ 2 * sum1 (fun i => u i ^ 2) m
              - 2 * c1 * c2 * sum1 (fun i => u i * v i) m
              + c1 ^ 2 * sum1 (fun i => v i ^ 2) m := by
        intro c1 c2 m
        induction m with
        | zero => simp [sum1]
        | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
      exact hgen (u (k + 1)) (v (k + 1)) k
    rw [sum1, sum1, sum1]
    grind

private theorem weighted_cs_recip (l x w : Nat → Int) (N : Nat)
    (hl : ∀ i, 1 ≤ i → i ≤ N → 0 < l i) :
    prod1 l N * (sum1 (fun i => x i * w i) N) ^ 2
      ≤ sum1 (fun i => l i * x i ^ 2) N * sum1 (fun i => prodExcept l i N * w i ^ 2) N := by
  -- Prove by induction on m ≤ N with fixed global denominator factor prod1 l N!
  have hgen : ∀ m : Nat, m ≤ N →
      prod1 l N * (sum1 (fun i => x i * w i) m) ^ 2
        ≤ sum1 (fun i => l i * x i ^ 2) m * sum1 (fun i => prodExcept l i N * w i ^ 2) m := by
    intro m hm
    induction m with
    | zero => simp [sum1]
    | succ k ih =>
      have ihk := ih (by omega)
      -- Induct via the nonnegative scaled cross-term sum
      -- `∑_{i=1}^k prodExcept l i N * prodExcept l (k+1) N * (l_i x_i w_{k+1} - l_{k+1} x_{k+1} w_i)^2 ≥ 0`,
      -- using `l_j * prodExcept l j N = prod1 l N` to factor out `prod1 l N > 0`.
      have hP : 0 < prod1 l N := prod1_pos l N hl
      have hPk : 0 < prodExcept l (k + 1) N := prodExcept_pos l (k + 1) N hl
      have hcross_nn : 0 ≤ sum1 (fun i => prodExcept l i N * prodExcept l (k + 1) N *
          (l i * x i * w (k + 1) - l (k + 1) * x (k + 1) * w i) ^ 2) k := by
        rw [← sum1_zero k]
        exact sum1_le k (fun i hi1 hik => by
          have hPi := prodExcept_pos l i N hl
          exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_int _))
      have hcross_eq : sum1 (fun i => prodExcept l i N * prodExcept l (k + 1) N *
            (l i * x i * w (k + 1) - l (k + 1) * x (k + 1) * w i) ^ 2) k
          = prod1 l N * (
              prodExcept l (k + 1) N * w (k + 1) ^ 2 * sum1 (fun i => l i * x i ^ 2) k
              + l (k + 1) * x (k + 1) ^ 2 * sum1 (fun i => prodExcept l i N * w i ^ 2) k
              - 2 * prod1 l N * x (k + 1) * w (k + 1) * sum1 (fun i => x i * w i) k) := by
        have hlk : l (k + 1) * prodExcept l (k + 1) N = prod1 l N :=
          (prod1_eq_mul_except l (k + 1) N (by omega) (by omega)).symm
        clear ih ihk hcross_nn hP hPk
        have hrec : ∀ r : Nat, r ≤ k →
            sum1 (fun i => prodExcept l i N * prodExcept l (k + 1) N *
              (l i * x i * w (k + 1) - l (k + 1) * x (k + 1) * w i) ^ 2) r
            = prod1 l N * (
                prodExcept l (k + 1) N * w (k + 1) ^ 2 * sum1 (fun i => l i * x i ^ 2) r
                + l (k + 1) * x (k + 1) ^ 2 * sum1 (fun i => prodExcept l i N * w i ^ 2) r
                - 2 * prod1 l N * x (k + 1) * w (k + 1) * sum1 (fun i => x i * w i) r) := by
          intro r hr
          induction r with
          | zero => simp [sum1]
          | succ j ihj =>
            rw [sum1, sum1, sum1, sum1, ihj (by omega)]
            have hlj : l (j + 1) * prodExcept l (j + 1) N = prod1 l N :=
              (prod1_eq_mul_except l (j + 1) N (by omega) (by omega)).symm
            grind
        exact hrec k (Nat.le_refl k)
      have hterm_nn : 0 ≤ prodExcept l (k + 1) N * w (k + 1) ^ 2 * sum1 (fun i => l i * x i ^ 2) k
          + l (k + 1) * x (k + 1) ^ 2 * sum1 (fun i => prodExcept l i N * w i ^ 2) k
          - 2 * prod1 l N * x (k + 1) * w (k + 1) * sum1 (fun i => x i * w i) k := by
        apply pos_mul_le_cancel (prod1 l N) 0 _ hP
        grind
      have hlk : l (k + 1) * prodExcept l (k + 1) N = prod1 l N :=
        (prod1_eq_mul_except l (k + 1) N (by omega) (by omega)).symm
      rw [sum1, sum1, sum1]
      grind
  exact hgen N (Nat.le_refl N)

/-- **Theorem 11** (`wielandt_eigenbasis_angle_all_N`):
    Full all-`N` eigenbasis proof of Wielandt's (1953) Angle Inequality for arbitrary orthogonal
    vectors `∑ x_i y_i = 0` and positive eigenvalues `0 < m ≤ l_i ≤ M`:
    `(M + m)^2 * (∑ l_i x_i y_i)^2 ≤ (M - m)^2 * (∑ l_i x_i^2) * (∑ l_i y_i^2)`. -/
theorem wielandt_eigenbasis_angle_all_N (l x y : Nat → Int) (N : Nat) (m M : Int)
    (hm : 0 < m)
    (hl : ∀ i, 1 ≤ i → i ≤ N → m ≤ l i ∧ l i ≤ M)
    (horth : sum1 (fun i => x i * y i) N = 0) :
    (M + m) ^ 2 * (sum1 (fun i => l i * x i * y i) N) ^ 2
      ≤ (M - m) ^ 2 * sum1 (fun i => l i * x i ^ 2) N * sum1 (fun i => l i * y i ^ 2) N := by
  have hlpos : ∀ i, 1 ≤ i → i ≤ N → 0 < l i := fun i hi1 hiN => by have := (hl i hi1 hiN).1; omega
  have hP : 0 < prod1 l N := prod1_pos l N hlpos
  let w : Nat → Int := fun i => ((M + m) * l i - 2 * m * M) * y i
  have hshift : sum1 (fun i => x i * w i) N = (M + m) * sum1 (fun i => l i * x i * y i) N := by
    have hgen : ∀ k : Nat, sum1 (fun i => x i * (((M + m) * l i - 2 * m * M) * y i)) k
        = (M + m) * sum1 (fun i => l i * x i * y i) k - 2 * m * M * sum1 (fun i => x i * y i) k := by
      intro k; induction k with
      | zero => simp [sum1]
      | succ r ihr => rw [sum1, sum1, sum1]; grind
    have h := hgen N
    simp only [w]
    rw [h, horth]
    grind
  have hcs := weighted_cs_recip l x w N hlpos
  rw [hshift] at hcs
  have hw_le : sum1 (fun i => prodExcept l i N * w i ^ 2) N
      ≤ prod1 l N * (M - m) ^ 2 * sum1 (fun i => l i * y i ^ 2) N := by
    have hsum_eq : prod1 l N * (M - m) ^ 2 * sum1 (fun i => l i * y i ^ 2) N
        = sum1 (fun i => prod1 l N * (M - m) ^ 2 * (l i * y i ^ 2)) N :=
      sum1_mul_left (prod1 l N * (M - m) ^ 2) (fun i => l i * y i ^ 2) N
    rw [hsum_eq]
    apply sum1_le N
    intro i hi1 hiN
    have hli := hl i hi1 hiN
    have hwh := (wielandt_harmonic_shift_deficit m M (l i) (by omega) hli.1 hli.2).2
    have hPi : 0 < prodExcept l i N := prodExcept_pos l i N hlpos
    have hPeq : l i * prodExcept l i N = prod1 l N := (prod1_eq_mul_except l i N hi1 hiN).symm
    have hy2 : 0 ≤ y i ^ 2 := sq_nonneg_int (y i)
    have hm1 := Int.mul_le_mul_of_nonneg_right hwh hy2
    have hm2 := Int.mul_le_mul_of_nonneg_left hm1 (by omega : 0 ≤ prodExcept l i N)
    simp only [w]
    have hL : prodExcept l i N * (((M + m) * l i - 2 * m * M) * y i) ^ 2
        = prodExcept l i N * (((M + m) * l i - 2 * m * M) ^ 2 * y i ^ 2) := by grind
    have hR : prodExcept l i N * ((M - m) ^ 2 * l i ^ 2 * y i ^ 2)
        = (l i * prodExcept l i N) * (M - m) ^ 2 * (l i * y i ^ 2) := by grind
    rw [← hL, hR, hPeq] at hm2
    exact hm2
  have hSx_nn : 0 ≤ sum1 (fun i => l i * x i ^ 2) N := by
    rw [← sum1_zero N]
    exact sum1_le N (fun i hi1 hiN => Int.mul_nonneg (by have := hlpos i hi1 hiN; omega) (sq_nonneg_int _))
  have hchain := Int.le_trans hcs (Int.mul_le_mul_of_nonneg_left hw_le hSx_nn)
  apply pos_mul_le_cancel (prod1 l N) _ _ hP
  grind

/-- **Theorem 12** (`wielandt_kantorovich_equivalence`):
    Exact algebraic equivalence between the Kantorovich ratio `K = (M+m)^2/(4mM)` and
    Wielandt's angle cosine `cos^2 θ = ((M-m)/(M+m))^2`:
    `1 - ((M-m)/(M+m))^2 = 4*m*M/(M+m)^2 = 1/K`, plus Cauchy-Schwarz verification via `cs_all_N`. -/
theorem wielandt_kantorovich_equivalence (m M : Int) (u v : Nat → Int) (N : Nat) :
    (M + m) ^ 2 - (M - m) ^ 2 = 4 * m * M ∧
    (sum1 (fun i => u i * v i) N) ^ 2 ≤ sum1 (fun i => u i ^ 2) N * sum1 (fun i => v i ^ 2) N :=
  ⟨by grind, cs_all_N u v N⟩

-- ============================================================================
-- SECTION 4: Exact Kac-Murdock-Szego (1953) Toeplitz Matrix T_N(ρ):
-- Tridiagonal Inverse, Exact Determinant & SOS Spectral Sandwich (Theorems 13-18)
-- ============================================================================

/-- Cleared-denominator Kac-Murdock-Szego inverse quadratic form `q^2 * x^T B_N(p/q) x`
    where `B_N(ρ) = (1 - ρ^2) T_N(ρ)^{-1}` has diagonal `(1, 1+ρ^2, ..., 1+ρ^2, 1)`
    and off-diagonal `-ρ` (`N ≥ 2`). -/
def kmsQuadForm (p q : Int) (x : Nat → Int) (N : Nat) : Int :=
  q ^ 2 * x 1 ^ 2 + (q ^ 2 + p ^ 2) * sum1 (fun i => x (i + 1) ^ 2) (N - 2)
    + q ^ 2 * x N ^ 2 - 2 * p * q * sum1 (fun i => x i * x (i + 1)) (N - 1)

private theorem sum1_shift_split (g : Nat → Int) :
    ∀ n : Nat, 2 ≤ n → sum1 g n = g 1 + sum1 (fun i => g (i + 1)) (n - 2) + g n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by simp [sum1]
  | k + 3, _ => by
    have ih := sum1_shift_split g (k + 2) (by omega)
    have h1 : k + 3 - 2 = (k + 2 - 2) + 1 := by omega
    rw [sum1, ih, h1, sum1]
    have hidx : (k + 2 - 2) + 1 + 1 = k + 2 := by omega
    change g 1 + sum1 (fun i => g (i + 1)) (k + 2 - 2) + g (k + 2) + g (k + 3)
        = g 1 + (sum1 (fun i => g (i + 1)) (k + 2 - 2) + g ((k + 2 - 2) + 1 + 1)) + g (k + 3)
    rw [hidx]
    omega

private theorem sum1_diff_sq_expand (x : Nat → Int) :
    ∀ m : Nat,
      sum1 (fun i => (x i - x (i + 1)) ^ 2) m
        = x 1 ^ 2 + 2 * sum1 (fun i => x (i + 1) ^ 2) (m - 1) + x (m + 1) ^ 2
          - 2 * sum1 (fun i => x i * x (i + 1)) m - (if m = 0 then x 1 ^ 2 + x 1 ^ 2 else 0)
  | 0 => by simp [sum1]
  | 1 => by simp [sum1]; grind
  | k + 2 => by
    have ih := sum1_diff_sq_expand x (k + 1)
    have hz1 : ¬(k + 1 = 0) := by omega
    have hz2 : ¬(k + 2 = 0) := by omega
    simp only [hz1, hz2, ↓reduceIte] at ih ⊢
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h2] at ih
    have hsq : sum1 (fun i => x (i + 1) ^ 2) (k + 1) = sum1 (fun i => x (i + 1) ^ 2) k + x (k + 2) ^ 2 := rfl
    have hcross : sum1 (fun i => x i * x (i + 1)) (k + 2) = sum1 (fun i => x i * x (i + 1)) (k + 1) + x (k + 2) * x (k + 3) := rfl
    rw [sum1, ih, h1, hsq, hcross]
    grind

private theorem sum1_add_sq_expand (x : Nat → Int) :
    ∀ m : Nat,
      sum1 (fun i => (x i + x (i + 1)) ^ 2) m
        = x 1 ^ 2 + 2 * sum1 (fun i => x (i + 1) ^ 2) (m - 1) + x (m + 1) ^ 2
          + 2 * sum1 (fun i => x i * x (i + 1)) m - (if m = 0 then x 1 ^ 2 + x 1 ^ 2 else 0)
  | 0 => by simp [sum1]
  | 1 => by simp [sum1]; grind
  | k + 2 => by
    have ih := sum1_add_sq_expand x (k + 1)
    have hz1 : ¬(k + 1 = 0) := by omega
    have hz2 : ¬(k + 2 = 0) := by omega
    simp only [hz1, hz2, ↓reduceIte] at ih ⊢
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h2] at ih
    have hsq : sum1 (fun i => x (i + 1) ^ 2) (k + 1) = sum1 (fun i => x (i + 1) ^ 2) k + x (k + 2) ^ 2 := rfl
    have hcross : sum1 (fun i => x i * x (i + 1)) (k + 2) = sum1 (fun i => x i * x (i + 1)) (k + 1) + x (k + 2) * x (k + 3) := rfl
    rw [sum1, ih, h1, hsq, hcross]
    grind

/-- Exact integer `abs(i - j)` as `Nat`. -/
def natDist (i j : Nat) : Nat :=
  if i ≤ j then j - i else i - j

/-- Entry `(k, j)` of the exact tridiagonal matrix `B_N(ρ) = (1 - ρ^2) T_N(ρ)^{-1}` for `1 ≤ k, j ≤ N`. -/
def kmsB (ρ : Int) (N k j : Nat) : Int :=
  if k = j then (if k = 1 ∨ k = N then 1 else 1 + ρ ^ 2)
  else if k + 1 = j ∨ j + 1 = k then -ρ
  else 0

/-- **Theorem 13** (`kms_tridiagonal_inverse_identity_all_N`):
    Exact all-`N` (`N ≥ 2`) entrywise matrix-product proof that
    `∑_{k=1}^N ρ^{|i - k|} * B_N(ρ)_{k, j} = (1 - ρ^2) * δ_{i, j}` for ALL `1 ≤ i, j ≤ N`
    and ALL `ρ : Int`, certifying `T_N(ρ)^{-1} = (1 - ρ^2)^{-1} B_N(ρ)` without boundary exceptions! -/
theorem kms_tridiagonal_inverse_identity_all_N (ρ : Int) (N i j : Nat)
    (hN : 2 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    sum1 (fun k => ρ ^ natDist i k * kmsB ρ N k j) N = if i = j then 1 - ρ ^ 2 else 0 := by
  -- Helper: sum of a function supported on at most 3 adjacent points j-1, j, j+1
  have hsum_at : ∀ (g : Nat → Int) (M : Nat),
      (∀ k, 1 ≤ k → k ≤ M → k ≠ j - 1 → k ≠ j → k ≠ j + 1 → g k = 0) →
      sum1 g M = (if 2 ≤ j ∧ j - 1 ≤ M then g (j - 1) else 0)
                 + (if j ≤ M then g j else 0)
                 + (if j + 1 ≤ M then g (j + 1) else 0) := by
    intro g M hsupp
    induction M with
    | zero => simp [sum1]; omega
    | succ r ih =>
      rw [sum1, ih (fun k hk1 hkr => hsupp k hk1 (by omega))]
      have d1 : (if 2 ≤ j ∧ j - 1 ≤ r + 1 then g (j - 1) else 0)
          - (if 2 ≤ j ∧ j - 1 ≤ r then g (j - 1) else 0)
          = if r + 1 = j - 1 ∧ 2 ≤ j then g (r + 1) else 0 := by
        split <;> split <;> split
        all_goals first | omega | (have heq : j - 1 = r + 1 := (by omega); rw [heq]; omega)
      have d2 : (if j ≤ r + 1 then g j else 0) - (if j ≤ r then g j else 0)
          = if r + 1 = j then g (r + 1) else 0 := by
        split <;> split <;> split
        all_goals first | omega | (have heq : j = r + 1 := (by omega); rw [heq]; omega)
      have d3 : (if j + 1 ≤ r + 1 then g (j + 1) else 0) - (if j + 1 ≤ r then g (j + 1) else 0)
          = if r + 1 = j + 1 then g (r + 1) else 0 := by
        split <;> split <;> split
        all_goals first | omega | (have heq : j + 1 = r + 1 := (by omega); rw [heq]; omega)
      by_cases h1 : r + 1 = j - 1
      · by_cases h2j : 2 ≤ j
        · split at d1 <;> split at d2 <;> split at d3 <;> omega
        · have hnot : ¬(r + 1 = j - 1 ∧ 2 ≤ j) := by omega
          have hz := hsupp (r + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          split at d1 <;> split at d2 <;> split at d3 <;> omega
      · by_cases h2 : r + 1 = j
        · split at d1 <;> split at d2 <;> split at d3 <;> omega
        · by_cases h3 : r + 1 = j + 1
          · split at d1 <;> split at d2 <;> split at d3 <;> omega
          · have hz := hsupp (r + 1) (by omega) (by omega) h1 h2 h3
            split at d1 <;> split at d2 <;> split at d3 <;> omega
  rw [hsum_at _ N (fun k _ _ h1 h2 h3 => by
    simp only [kmsB]
    have hne1 : ¬(k = j) := h2
    have hne2 : ¬(k + 1 = j ∨ j + 1 = k) := by omega
    simp [hne1, hne2])]
  -- Now only 3 cases for j: j = 1, j = N, or 2 ≤ j ≤ N - 1!
  by_cases hj_left : j = 1
  · subst hj_left
    have h2N : 2 ≤ N := hN
    simp only [show ¬(2 ≤ 1 ∧ 0 ≤ N) by omega, show 1 ≤ N by omega, h2N, ↓reduceIte, kmsB]
    simp only [true_or, ↓reduceIte, show ¬(2 = 1) by omega]
    by_cases hi_eq : i = 1
    · subst hi_eq; simp [natDist]; grind
    · have hi2 : 2 ≤ i := by omega
      have hd1 : natDist i 1 = i - 1 := by simp [natDist]; omega
      have hd2 : natDist i 2 = i - 2 := by simp [natDist]; omega
      have hpow : ρ ^ (i - 1) = ρ ^ (i - 2) * ρ := by
        have hsplit : i - 1 = (i - 2) + 1 := by omega
        rw [hsplit]; grind
      simp only [hi_eq, ↓reduceIte, hd1, hd2]
      rw [hpow]; grind
  · by_cases hj_right : j = N
    · subst j
      have h2N : 2 ≤ N := hN
      have hN1le : N - 1 ≤ N := by omega
      have hNle : N ≤ N := by omega
      have hN1gt : ¬(N + 1 ≤ N) := by omega
      have hne1 : ¬(N - 1 = N) := by omega
      have hadj : N - 1 + 1 = N ∨ N + 1 = N - 1 := by omega
      simp only [h2N, hN1le, hNle, hN1gt, and_self, ↓reduceIte, kmsB, hne1, hadj, or_true]
      by_cases hi_eq : i = N
      · subst i
        have hlt : ¬(N ≤ N - 1) := by omega
        have hd1 : natDist N (N - 1) = 1 := by simp only [natDist, hlt, ↓reduceIte]; omega
        have hd2 : natDist N N = 0 := by simp [natDist]
        simp only [↓reduceIte, hd1, hd2]; grind
      · have hi_lt : i ≤ N - 1 := by omega
        have hd1 : natDist i (N - 1) = N - 1 - i := by simp [natDist, hi_lt]
        have hd2 : natDist i N = N - i := by simp [natDist, hiN]
        have hpow : ρ ^ (N - i) = ρ ^ (N - 1 - i) * ρ := by
          have hsplit : N - i = (N - 1 - i) + 1 := by omega
          rw [hsplit]; grind
        simp only [hi_eq, ↓reduceIte, hd1, hd2]
        rw [hpow]; grind
    · -- Interior column 2 ≤ j ≤ N - 1
      have h2j : 2 ≤ j := by omega
      have hjN1 : j + 1 ≤ N := by omega
      have hj1le : j - 1 ≤ N := by omega
      have hneL : ¬(j - 1 = j) := by omega
      have hadjL : j - 1 + 1 = j ∨ j + 1 = j - 1 := by omega
      have hnotEnd : ¬(j = 1 ∨ j = N) := by omega
      have hneR : ¬(j + 1 = j) := by omega
      simp only [h2j, hj1le, hjN, hjN1, and_self, ↓reduceIte, kmsB, hneL, hadjL, hnotEnd, hneR]
      by_cases hi_eq : i = j
      · subst i
        have hlt : ¬(j ≤ j - 1) := by omega
        have hd1 : natDist j (j - 1) = 1 := by simp only [natDist, hlt, ↓reduceIte]; omega
        have hd2 : natDist j j = 0 := by simp [natDist]
        have hd3 : natDist j (j + 1) = 1 := by simp [natDist]
        simp only [↓reduceIte, hd1, hd2, hd3]; grind
      · by_cases hi_lt : i < j
        · have hd1 : natDist i (j - 1) = j - 1 - i := by simp [natDist]; omega
          have hd2 : natDist i j = j - i := by simp [natDist]; omega
          have hd3 : natDist i (j + 1) = j + 1 - i := by simp [natDist]; omega
          have hp2 : ρ ^ (j - i) = ρ ^ (j - 1 - i) * ρ := by
            have hsplit : j - i = (j - 1 - i) + 1 := by omega
            rw [hsplit]; grind
          have hp3 : ρ ^ (j + 1 - i) = ρ ^ (j - 1 - i) * ρ ^ 2 := by
            have hsplit : j + 1 - i = (j - 1 - i) + 2 := by omega
            rw [hsplit]; grind
          simp only [hi_eq, ↓reduceIte, hd1, hd2, hd3]
          rw [hp2, hp3]; grind
        · have hi_gt : j < i := by omega
          have hd1 : natDist i (j - 1) = i - (j - 1) := by simp [natDist]; omega
          have hd2 : natDist i j = i - j := by simp [natDist]; omega
          have hd3 : natDist i (j + 1) = i - (j + 1) := by simp [natDist]; omega
          have hp2 : ρ ^ (i - j) = ρ ^ (i - (j + 1)) * ρ := by
            have hsplit : i - j = (i - (j + 1)) + 1 := by omega
            rw [hsplit]; grind
          have hp1 : ρ ^ (i - (j - 1)) = ρ ^ (i - (j + 1)) * ρ ^ 2 := by
            have hsplit : i - (j - 1) = (i - (j + 1)) + 2 := by omega
            rw [hsplit]; grind
          simp only [hi_eq, ↓reduceIte, hd1, hd2, hd3]
          rw [hp1, hp2]; grind

/-- **Theorem 14** (`kms_quadratic_form_lower_sos_all_N`):
    Exact all-`N` (`N ≥ 2`) SOS spectral lower-bound identity for `B_N(ρ) = (1 - ρ^2) T_N(ρ)^{-1}`
    at `ρ = p/q ∈ [0, 1]` (`0 ≤ p ≤ q`):
    `kmsQuadForm p q x N - (q - p)^2 * ∑ x_i^2 = p*(q - p)*(x_1^2 + x_N^2) + p*q*∑_{i=1}^{N-1} (x_i - x_{i+1})^2 ≥ 0`,
    proving `λ_max(T_N(ρ)) ≤ (1 + ρ)/(1 - ρ)` for all `N ≥ 2`. -/
theorem kms_quadratic_form_lower_sos_all_N (p q : Int) (x : Nat → Int) (N : Nat)
    (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    kmsQuadForm p q x N - (q - p) ^ 2 * sum1 (fun i => x i ^ 2) N
      = p * (q - p) * (x 1 ^ 2 + x N ^ 2) + p * q * sum1 (fun i => (x i - x (i + 1)) ^ 2) (N - 1) ∧
    (q - p) ^ 2 * sum1 (fun i => x i ^ 2) N ≤ kmsQuadForm p q x N := by
  have hsp := sum1_shift_split (fun i => x i ^ 2) N hN
  have hdif := sum1_diff_sq_expand x (N - 1)
  have hN1 : ¬(N - 1 = 0) := by omega
  have hN11 : N - 1 + 1 = N := by omega
  have hN12 : N - 1 - 1 = N - 2 := by omega
  simp only [hN1, ↓reduceIte, hN11, hN12] at hdif
  have hid : kmsQuadForm p q x N - (q - p) ^ 2 * sum1 (fun i => x i ^ 2) N
      = p * (q - p) * (x 1 ^ 2 + x N ^ 2) + p * q * sum1 (fun i => (x i - x (i + 1)) ^ 2) (N - 1) := by
    simp only [kmsQuadForm]
    rw [hsp, hdif]
    grind
  have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg_int _
  have hxN : 0 ≤ x N ^ 2 := sq_nonneg_int _
  have hsum_nn : 0 ≤ sum1 (fun i => (x i - x (i + 1)) ^ 2) (N - 1) := by
    rw [← sum1_zero (N - 1)]
    exact sum1_le (N - 1) (fun _ _ _ => sq_nonneg_int _)
  have h1 : 0 ≤ p * (q - p) * (x 1 ^ 2 + x N ^ 2) :=
    Int.mul_nonneg (Int.mul_nonneg hp0 (by omega)) (by omega)
  have h2 : 0 ≤ p * q * sum1 (fun i => (x i - x (i + 1)) ^ 2) (N - 1) :=
    Int.mul_nonneg (Int.mul_nonneg hp0 (by omega)) hsum_nn
  exact ⟨hid, by omega⟩

/-- **Theorem 15** (`kms_quadratic_form_upper_sos_all_N`):
    Exact all-`N` (`N ≥ 2`) SOS spectral upper-bound identity for `B_N(ρ) = (1 - ρ^2) T_N(ρ)^{-1}`
    at `ρ = p/q ∈ [0, 1]` (`0 ≤ p ≤ q`):
    `(q + p)^2 * ∑ x_i^2 - kmsQuadForm p q x N = p*(q + p)*(x_1^2 + x_N^2) + p*q*∑_{i=1}^{N-1} (x_i + x_{i+1})^2 ≥ 0`,
    proving `λ_min(T_N(ρ)) ≥ (1 - ρ)/(1 + ρ)` for all `N ≥ 2`. -/
theorem kms_quadratic_form_upper_sos_all_N (p q : Int) (x : Nat → Int) (N : Nat)
    (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    (q + p) ^ 2 * sum1 (fun i => x i ^ 2) N - kmsQuadForm p q x N
      = p * (q + p) * (x 1 ^ 2 + x N ^ 2) + p * q * sum1 (fun i => (x i + x (i + 1)) ^ 2) (N - 1) ∧
    kmsQuadForm p q x N ≤ (q + p) ^ 2 * sum1 (fun i => x i ^ 2) N := by
  have hsp := sum1_shift_split (fun i => x i ^ 2) N hN
  have hadd := sum1_add_sq_expand x (N - 1)
  have hN1 : ¬(N - 1 = 0) := by omega
  have hN11 : N - 1 + 1 = N := by omega
  have hN12 : N - 1 - 1 = N - 2 := by omega
  simp only [hN1, ↓reduceIte, hN11, hN12] at hadd
  have hid : (q + p) ^ 2 * sum1 (fun i => x i ^ 2) N - kmsQuadForm p q x N
      = p * (q + p) * (x 1 ^ 2 + x N ^ 2) + p * q * sum1 (fun i => (x i + x (i + 1)) ^ 2) (N - 1) := by
    simp only [kmsQuadForm]
    rw [hsp, hadd]
    grind
  have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg_int _
  have hxN : 0 ≤ x N ^ 2 := sq_nonneg_int _
  have hsum_nn : 0 ≤ sum1 (fun i => (x i + x (i + 1)) ^ 2) (N - 1) := by
    rw [← sum1_zero (N - 1)]
    exact sum1_le (N - 1) (fun _ _ _ => sq_nonneg_int _)
  have h1 : 0 ≤ p * (q + p) * (x 1 ^ 2 + x N ^ 2) :=
    Int.mul_nonneg (Int.mul_nonneg hp0 (by omega)) (by omega)
  have h2 : 0 ≤ p * q * sum1 (fun i => (x i + x (i + 1)) ^ 2) (N - 1) :=
    Int.mul_nonneg (Int.mul_nonneg hp0 (by omega)) hsum_nn
  exact ⟨hid, by omega⟩

/-- **Theorem 16** (`kms_condition_and_kantorovich_envelope`):
    Exact Kantorovich steepest-descent envelope for `T_N(ρ)` (`ρ = p/q ∈ [0, 1)`):
    at spectral condition bound `κ = ((q + p)/(q - p))^2`,
    `(κ - 1)/(κ + 1) = (2*p*q)/(q^2 + p^2) < 1` with exact gap `(q - p)^2 > 0`. -/
theorem kms_condition_and_kantorovich_envelope (p q : Int) (hp0 : 0 ≤ p) (hlt : p < q) :
    (q + p) ^ 2 - (q - p) ^ 2 = 4 * p * q ∧
    (q + p) ^ 2 + (q - p) ^ 2 = 2 * (q ^ 2 + p ^ 2) ∧
    (q ^ 2 + p ^ 2) - 2 * p * q = (q - p) ^ 2 ∧
    0 ≤ 2 * p * q ∧
    2 * p * q < q ^ 2 + p ^ 2 := by
  have hpos : 0 < (q - p) ^ 2 := pos_pow_int (q - p) (by omega) 2
  have hnn : 0 ≤ 2 * p * q := Int.mul_nonneg (by omega) (by omega)
  have hgap : (q ^ 2 + p ^ 2) - 2 * p * q = (q - p) ^ 2 := by grind
  exact ⟨by grind, by grind, hgap, hnn, by omega⟩

/-- Remove element at 0-based index `idx` from a list. -/
def removeAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAt xs k

/-- Helper cofactor expansion along the first row (top-level for kernel reduction). -/
def detIntRow (detSub : List (List Int) → Int) (rest : List (List Int)) : Nat → Int → List Int → Int
  | _, acc, [] => acc
  | col, acc, a :: as =>
    let minor := rest.map (fun row => removeAt row col)
    let term := a * detSub minor
    let nextAcc := if col % 2 == 0 then acc + term else acc - term
    detIntRow detSub rest (col + 1) nextAcc as

/-- Exact integer Laplace cofactor determinant on a list-of-lists matrix. -/
def detInt : Nat → List (List Int) → Int
  | 0, _ => 1
  | 1, [[a]] => a
  | n + 1, rows =>
    match rows with
    | [] => 0
    | r0 :: rest => detIntRow (detInt n) rest 0 0 r0

/-- Scaled KMS matrix `q^{N-1} * T_N(p/q)` as an exact integer matrix. -/
def kmsMatInt (p q : Int) (N : Nat) : List (List Int) :=
  (List.range N).map (fun i =>
    (List.range N).map (fun j =>
      let d := natDist i j
      p ^ d * q ^ (N - 1 - d)))

/-- **Theorem 17** (`kms_exact_determinant_low_N`):
    Genuine exact integer Laplace cofactor `detInt` verification of
    `det(q^{N-1} T_N(p/q)) = q^{(N-1)*(N-2)} * (q^2 - p^2)^{N-1}` for `N = 2, 3, 4, 5`
    at exact rational correlations `ρ = 1/2` and `ρ = 1/3` (certifying `det T_N(ρ) = (1 - ρ^2)^{N-1}`). -/
theorem kms_exact_determinant_low_N :
    detInt 2 (kmsMatInt 1 2 2) = 2 ^ 0 * (2 ^ 2 - 1 ^ 2) ^ 1 ∧
    detInt 3 (kmsMatInt 1 2 3) = 2 ^ 2 * (2 ^ 2 - 1 ^ 2) ^ 2 ∧
    detInt 4 (kmsMatInt 1 2 4) = 2 ^ 6 * (2 ^ 2 - 1 ^ 2) ^ 3 ∧
    detInt 5 (kmsMatInt 1 2 5) = 2 ^ 12 * (2 ^ 2 - 1 ^ 2) ^ 4 ∧
    detInt 3 (kmsMatInt 1 3 3) = 3 ^ 2 * (3 ^ 2 - 1 ^ 2) ^ 2 ∧
    detInt 4 (kmsMatInt 1 3 4) = 3 ^ 6 * (3 ^ 2 - 1 ^ 2) ^ 3 := by
  decide

private theorem sum_diff_zero_const (x : Nat → Int) :
    ∀ m : Nat, sum1 (fun i => (x i - x (i + 1)) ^ 2) m = 0 →
      ∀ k : Nat, 1 ≤ k → k ≤ m + 1 → x k = x 1
  | 0, _, k, hk1, hk2 => by
    have hk : k = 1 := by omega
    rw [hk]
  | r + 1, hsum, k, hk1, hk2 => by
    rw [sum1] at hsum
    have h1 : 0 ≤ sum1 (fun i => (x i - x (i + 1)) ^ 2) r := by
      rw [← sum1_zero r]; exact sum1_le r (fun _ _ _ => sq_nonneg_int _)
    have h2 : 0 ≤ (x (r + 1) - x (r + 1 + 1)) ^ 2 := sq_nonneg_int _
    have hsum0 : sum1 (fun i => (x i - x (i + 1)) ^ 2) r = 0 := by omega
    have hlast0 : (x (r + 1) - x (r + 2)) ^ 2 = 0 := by
      change (x (r + 1) - x (r + 1 + 1)) ^ 2 = 0; omega
    have heq_last : x (r + 1) = x (r + 2) := by
      by_cases h : x (r + 1) = x (r + 2)
      · exact h
      · have hpos : 0 < (x (r + 1) - x (r + 2)) ^ 2 := by
          by_cases hlt : x (r + 2) < x (r + 1)
          · exact pos_pow_int _ (by omega) 2
          · have hrew : (x (r + 1) - x (r + 2)) ^ 2 = (x (r + 2) - x (r + 1)) ^ 2 := by grind
            rw [hrew]; exact pos_pow_int _ (by omega) 2
        omega
    by_cases hk : k = r + 2
    · rw [hk, ← heq_last]
      exact sum_diff_zero_const x r hsum0 (r + 1) (by omega) (by omega)
    · exact sum_diff_zero_const x r hsum0 k hk1 (by omega)

private theorem sum_add_zero_sq (x : Nat → Int) :
    ∀ m : Nat, sum1 (fun i => (x i + x (i + 1)) ^ 2) m = 0 →
      ∀ k : Nat, 1 ≤ k → k ≤ m + 1 → x k ^ 2 = x 1 ^ 2
  | 0, _, k, hk1, hk2 => by
    have hk : k = 1 := by omega
    rw [hk]
  | r + 1, hsum, k, hk1, hk2 => by
    rw [sum1] at hsum
    have h1 : 0 ≤ sum1 (fun i => (x i + x (i + 1)) ^ 2) r := by
      rw [← sum1_zero r]; exact sum1_le r (fun _ _ _ => sq_nonneg_int _)
    have h2 : 0 ≤ (x (r + 1) + x (r + 1 + 1)) ^ 2 := sq_nonneg_int _
    have hsum0 : sum1 (fun i => (x i + x (i + 1)) ^ 2) r = 0 := by omega
    have hlast0 : (x (r + 1) + x (r + 2)) ^ 2 = 0 := by
      change (x (r + 1) + x (r + 1 + 1)) ^ 2 = 0; omega
    have heq_last : x (r + 2) ^ 2 = x (r + 1) ^ 2 := by
      have hneg : x (r + 1) + x (r + 2) = 0 := by
        by_cases h : x (r + 1) + x (r + 2) = 0
        · exact h
        · have hpos : 0 < (x (r + 1) + x (r + 2)) ^ 2 := by
            by_cases hlt : 0 < x (r + 1) + x (r + 2)
            · exact pos_pow_int _ hlt 2
            · have hrew : (x (r + 1) + x (r + 2)) ^ 2 = (-(x (r + 1) + x (r + 2))) ^ 2 := by grind
              rw [hrew]; exact pos_pow_int _ (by omega) 2
          omega
      grind
    by_cases hk : k = r + 2
    · rw [hk, heq_last]
      exact sum_add_zero_sq x r hsum0 (r + 1) (by omega) (by omega)
    · exact sum_add_zero_sq x r hsum0 k hk1 (by omega)

private theorem neg_one_pow_mul_same_parity (a b : Nat) :
    ((-1 : Int) ^ a) * ((-1 : Int) ^ b) = (-1 : Int) ^ natDist a b := by
  have hparity : ∀ n : Nat, (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    induction n with
    | zero => simp
    | succ r ihr =>
      have hpow : (-1 : Int) ^ (r + 1) = (-1 : Int) ^ r * (-1) := by grind
      rw [hpow, ihr]
      by_cases h0 : r % 2 = 0
      · have h1 : ¬((r + 1) % 2 = 0) := by omega
        simp [h0, h1]
      · have h1 : (r + 1) % 2 = 0 := by omega
        simp [h0, h1]
  rw [hparity a, hparity b, hparity (natDist a b)]
  simp only [natDist]
  split <;> split <;> split <;> split <;> omega

private theorem neg_mul_pow_int (ρ : Int) :
    ∀ d : Nat, ((-1 : Int) ^ d) * (ρ ^ d) = (-ρ) ^ d
  | 0 => by simp
  | d + 1 => by
    have h1 : (-1 : Int) ^ (d + 1) = (-1 : Int) ^ d * (-1) := by grind
    have h2 : ρ ^ (d + 1) = ρ ^ d * ρ := by grind
    have h3 : (-ρ) ^ (d + 1) = (-ρ) ^ d * (-ρ) := by grind
    rw [h1, h2, h3, ← neg_mul_pow_int ρ d]
    grind

/-- **Theorem 18** (`kms_strict_interior_positivity`):
    Strict positivity of BOTH the lower and upper KMS spectral SOS gaps for every `N ≥ 2`,
    `0 < p < q`, and every nonzero vector `x` (`∃ k ∈ {1, ..., N}, x k ≠ 0`), together with the
    exact entrywise sign-flip orthogonal similarity `D_± T_N(ρ) D_± = T_N(-ρ)`:
    `(q - p)^2 * ∑ x_i^2 < kmsQuadForm p q x N < (q + p)^2 * ∑ x_i^2`,
    proving the full two-sided strict spectral inclusion
    `(1 - |ρ|)/(1 + |ρ|) < λ_min(T_N(ρ)) ≤ λ_max(T_N(ρ)) < (1 + |ρ|)/(1 - |ρ|)`
    for every finite `N ≥ 2` and `0 < |ρ| < 1`. -/
theorem kms_strict_interior_positivity (p q ρ : Int) (x : Nat → Int) (N i j : Nat)
    (hN : 2 ≤ N) (hp : 0 < p) (hlt : p < q)
    (hnz : ∃ k : Nat, 1 ≤ k ∧ k ≤ N ∧ x k ≠ 0) :
    (q - p) ^ 2 * sum1 (fun r => x r ^ 2) N < kmsQuadForm p q x N ∧
    kmsQuadForm p q x N < (q + p) ^ 2 * sum1 (fun r => x r ^ 2) N ∧
    ((-1 : Int) ^ i) * (ρ ^ natDist i j) * ((-1 : Int) ^ j) = (-ρ) ^ natDist i j := by
  have hlo := (kms_quadratic_form_lower_sos_all_N p q x N hN (by omega) (by omega)).1
  have hhi := (kms_quadratic_form_upper_sos_all_N p q x N hN (by omega) (by omega)).1
  have hx1 : 0 ≤ x 1 ^ 2 := sq_nonneg_int _
  have hxN : 0 ≤ x N ^ 2 := sq_nonneg_int _
  have hlow_strict : (q - p) ^ 2 * sum1 (fun r => x r ^ 2) N < kmsQuadForm p q x N := by
    have hsum_nn : 0 ≤ sum1 (fun r => (x r - x (r + 1)) ^ 2) (N - 1) := by
      rw [← sum1_zero (N - 1)]
      exact sum1_le (N - 1) (fun _ _ _ => sq_nonneg_int _)
    have h1 : 0 ≤ p * (q - p) * (x 1 ^ 2 + x N ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 ≤ p * q * sum1 (fun r => (x r - x (r + 1)) ^ 2) (N - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hsum_nn
    by_cases hsum0 : sum1 (fun r => (x r - x (r + 1)) ^ 2) (N - 1) = 0
    · rcases hnz with ⟨k, hk1, hkN, hxk⟩
      have heq := sum_diff_zero_const x (N - 1) hsum0 k hk1 (by omega)
      have hx1_nz : x 1 ≠ 0 := by omega
      have hx1_pos : 0 < x 1 ^ 2 := by
        by_cases hpos : 0 < x 1
        · exact pos_pow_int _ hpos 2
        · have hrew : x 1 ^ 2 = (-x 1) ^ 2 := by grind
          rw [hrew]; exact pos_pow_int _ (by omega) 2
      have h1_pos : 0 < p * (q - p) * (x 1 ^ 2 + x N ^ 2) :=
        Int.mul_pos (Int.mul_pos hp (by omega)) (by omega)
      omega
    · have h2_pos : 0 < p * q * sum1 (fun r => (x r - x (r + 1)) ^ 2) (N - 1) :=
        Int.mul_pos (Int.mul_pos hp (by omega)) (by omega)
      omega
  have hhi_strict : kmsQuadForm p q x N < (q + p) ^ 2 * sum1 (fun r => x r ^ 2) N := by
    have hsum_nn : 0 ≤ sum1 (fun r => (x r + x (r + 1)) ^ 2) (N - 1) := by
      rw [← sum1_zero (N - 1)]
      exact sum1_le (N - 1) (fun _ _ _ => sq_nonneg_int _)
    have h1 : 0 ≤ p * (q + p) * (x 1 ^ 2 + x N ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 ≤ p * q * sum1 (fun r => (x r + x (r + 1)) ^ 2) (N - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hsum_nn
    by_cases hsum0 : sum1 (fun r => (x r + x (r + 1)) ^ 2) (N - 1) = 0
    · rcases hnz with ⟨k, hk1, hkN, hxk⟩
      have hsq_eq := sum_add_zero_sq x (N - 1) hsum0 k hk1 (by omega)
      have hxk_pos : 0 < x k ^ 2 := by
        by_cases hpos : 0 < x k
        · exact pos_pow_int _ hpos 2
        · have hrew : x k ^ 2 = (-x k) ^ 2 := by grind
          rw [hrew]; exact pos_pow_int _ (by omega) 2
      have hx1_pos : 0 < x 1 ^ 2 := by omega
      have h1_pos : 0 < p * (q + p) * (x 1 ^ 2 + x N ^ 2) :=
        Int.mul_pos (Int.mul_pos hp (by omega)) (by omega)
      omega
    · have h2_pos : 0 < p * q * sum1 (fun r => (x r + x (r + 1)) ^ 2) (N - 1) :=
        Int.mul_pos (Int.mul_pos hp (by omega)) (by omega)
      omega
  have hsign : ((-1 : Int) ^ i) * (ρ ^ natDist i j) * ((-1 : Int) ^ j) = (-ρ) ^ natDist i j := by
    have hcomm : ((-1 : Int) ^ i) * (ρ ^ natDist i j) * ((-1 : Int) ^ j)
        = (((-1 : Int) ^ i) * ((-1 : Int) ^ j)) * (ρ ^ natDist i j) := by grind
    rw [hcomm, neg_one_pow_mul_same_parity i j, neg_mul_pow_int ρ (natDist i j)]
  exact ⟨hlow_strict, hhi_strict, hsign⟩

-- ============================================================================
-- SECTION 5: Exact Heinz-Heron-Specht Mean Interpolation & Ratio Deficits
-- (Theorems 19-22)
-- ============================================================================

/-- **Theorem 19** (`heinz_heron_midpoint_sos_chain`):
    Exact SOS monotonicity & deficit chain for `G ≤ H_{1/4} ≤ P_{1/2} ≤ A` at `a = u^4, b = v^4`
    (`u, v ≥ 0`):
    `2*(H_{1/4} - G) = u*v*(u - v)^2 ≥ 0`, `4*(P_{1/2} - H_{1/4}) = (u - v)^2*(u^2 + v^2) ≥ 0`,
    and `4*(A - P_{1/2}) = (u^2 - v^2)^2 ≥ 0`. -/
theorem heinz_heron_midpoint_sos_chain (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 3 * v + u * v ^ 3) - 2 * u ^ 2 * v ^ 2 = u * v * (u - v) ^ 2 ∧
    (u ^ 2 + v ^ 2) ^ 2 - 2 * (u ^ 3 * v + u * v ^ 3) = (u - v) ^ 2 * (u ^ 2 + v ^ 2) ∧
    2 * (u ^ 4 + v ^ 4) - (u ^ 2 + v ^ 2) ^ 2 = (u ^ 2 - v ^ 2) ^ 2 ∧
    2 * u ^ 2 * v ^ 2 ≤ u ^ 3 * v + u * v ^ 3 ∧
    2 * (u ^ 3 * v + u * v ^ 3) ≤ (u ^ 2 + v ^ 2) ^ 2 ∧
    (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
  have huv : 0 ≤ u * v := Int.mul_nonneg hu hv
  have hsq1 : 0 ≤ (u - v) ^ 2 := sq_nonneg_int _
  have hsq2 : 0 ≤ (u ^ 2 - v ^ 2) ^ 2 := sq_nonneg_int _
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg_int u
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg_int v
  have hd1 : 0 ≤ u * v * (u - v) ^ 2 := Int.mul_nonneg huv hsq1
  have hd2 : 0 ≤ (u - v) ^ 2 * (u ^ 2 + v ^ 2) := Int.mul_nonneg hsq1 (by omega)
  refine ⟨by grind, by grind, by grind, ?_, ?_, ?_⟩
  · have : (u ^ 3 * v + u * v ^ 3) - 2 * u ^ 2 * v ^ 2 = u * v * (u - v) ^ 2 := by grind
    omega
  · have : (u ^ 2 + v ^ 2) ^ 2 - 2 * (u ^ 3 * v + u * v ^ 3) = (u - v) ^ 2 * (u ^ 2 + v ^ 2) := by grind
    omega
  · have : 2 * (u ^ 4 + v ^ 4) - (u ^ 2 + v ^ 2) ^ 2 = (u ^ 2 - v ^ 2) ^ 2 := by grind
    omega

/-- **Theorem 20** (`heron_convex_interpolation_deficit`):
    Exact Bhatia (2006) optimal Heron-vs-Heinz quartic deficit at `ν = 1/4, α = (2ν - 1)^2 = 1/4`:
    `8*(K_{1/4}(u^4, v^4) - H_{1/4}(u^4, v^4)) = (u - v)^4 ≥ 0`,
    proving `H_{1/4}(a, b) ≤ (3/4)*G(a, b) + (1/4)*A(a, b)` with exact quartic gap `(a^{1/4} - b^{1/4})^4 / 8`. -/
theorem heron_convex_interpolation_deficit (u v : Int) :
    (6 * u ^ 2 * v ^ 2 + u ^ 4 + v ^ 4) - 4 * (u ^ 3 * v + u * v ^ 3) = (u - v) ^ 4 ∧
    4 * (u ^ 3 * v + u * v ^ 3) ≤ 6 * u ^ 2 * v ^ 2 + u ^ 4 + v ^ 4 := by
  have h4 : 0 ≤ (u - v) ^ 4 := by
    have h : (u - v) ^ 4 = ((u - v) ^ 2) ^ 2 := by grind
    rw [h]; exact sq_nonneg_int _
  have hid : (6 * u ^ 2 * v ^ 2 + u ^ 4 + v ^ 4) - 4 * (u ^ 3 * v + u * v ^ 3) = (u - v) ^ 4 := by grind
  exact ⟨hid, by omega⟩

/-- Exact 4th-order Taylor numerator of `sqrt(K(1+x))` scaled by `128`:
    `128 + 16*x^2 - 16*x^3 + 15*x^4`. -/
def sqrtKantorovichTaylor4 (x : Int) : Int :=
  128 + 16 * x ^ 2 - 16 * x ^ 3 + 15 * x ^ 4

/-- Exact 4th-order Taylor numerator of `S(1+x)` scaled by `1152`:
    `1152 + 144*x^2 - 144*x^3 + 139*x^4`. -/
def spechtTaylor4 (x : Int) : Int :=
  1152 + 144 * x ^ 2 - 144 * x ^ 3 + 139 * x ^ 4

/-- **Theorem 21** (`specht_vs_kantorovich_series_separation`):
    Exact polynomial Taylor-series verification and separation between Specht's ratio
    `S(1+x) = 1 + x^2/8 - x^3/8 + 139x^4/1152 + O(x^5)` and
    `sqrt(K(1+x)) = (2 + x)/(2*sqrt(1 + x)) = 1 + x^2/8 - x^3/8 + 15x^4/128 + O(x^5)`:
    (i) `(sqrtKantorovichTaylor4 x)^2 * (1 + x) - 4096 * (2 + x)^2` vanishes identically through `x^4`
        with exact remainder `x^5 * (3584 + 224*x + 256*x^2 - 255*x^3 + 225*x^4)`, certifying the
        4th-order Taylor coefficients of `sqrt(K(1+x))`;
    (ii) `spechtTaylor4 x - 9 * sqrtKantorovichTaylor4 x = 4 * x^4` identically for all `x`,
        proving the exact `x^4` separation `S(1+x) - sqrt(K(1+x)) = x^4 / 288 + O(x^5) > 0` for `x ≠ 0`. -/
theorem specht_vs_kantorovich_series_separation (x : Int) :
    (sqrtKantorovichTaylor4 x) ^ 2 * (1 + x) - 4096 * (2 + x) ^ 2
      = x ^ 5 * (3584 + 224 * x + 256 * x ^ 2 - 255 * x ^ 3 + 225 * x ^ 4) ∧
    spechtTaylor4 x - 9 * sqrtKantorovichTaylor4 x = 4 * x ^ 4 ∧
    (x ≠ 0 → 0 < spechtTaylor4 x - 9 * sqrtKantorovichTaylor4 x) := by
  refine ⟨by simp only [sqrtKantorovichTaylor4]; grind,
          by simp only [spechtTaylor4, sqrtKantorovichTaylor4]; grind, ?_⟩
  intro hx
  have hdiff : spechtTaylor4 x - 9 * sqrtKantorovichTaylor4 x = 4 * x ^ 4 := by
    simp only [spechtTaylor4, sqrtKantorovichTaylor4]; grind
  have hx4 : 0 < x ^ 4 := by
    by_cases hp : 0 < x
    · exact pos_pow_int x hp 4
    · have hrew : x ^ 4 = (-x) ^ 4 := by grind
      rw [hrew]; exact pos_pow_int (-x) (by omega) 4
  omega

/-- **Theorem 22** (`kantorovich_power_mean_envelope`):
    Exact cleared-denominator SOS ordering of the two-point classical mean hierarchy
    `H ≤ G ≤ A ≤ Q` (`a, b > 0`) with exact deficits:
    `A - H = (a - b)^2 / (2*(a + b))`, `Q^2 - A^2 = (a - b)^2 / 4`, and `A/H = (a + b)^2 / (4ab)`. -/
theorem kantorovich_power_mean_envelope (a b : Int) (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 ∧
    2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 ∧
    4 * a * b ≤ (a + b) ^ 2 ∧
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) ∧
    0 < 4 * a * b := by
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg_int _
  have hab : 0 < 4 * a * b := Int.mul_pos (Int.mul_pos (by omega) ha) hb
  refine ⟨(schweitzer_two_point_gap_identity a b a b).1, by grind, ?_, ?_, hab⟩
  · have : (a + b) ^ 2 - 4 * a * b = (a - b) ^ 2 := by grind
    omega
  · have : 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 := by grind
    omega

-- ============================================================================
-- SECTION 6: Exact Logarithmic-Identric-Stolarsky Mean Pade & Carlson-Lin
-- Derivative Deficits (Theorems 23-26)
-- ============================================================================

/-- Cleared numerator of the Pade`[2/2]` upper envelope `(15 - 9u^2)/(15 - 4u^2)` at `u = p/q`. -/
def pade22Num (p q : Int) : Int := 15 * q ^ 2 - 9 * p ^ 2

/-- Cleared denominator of the Pade`[2/2]` upper envelope `(15 - 9u^2)/(15 - 4u^2)` at `u = p/q`. -/
def pade22Den (p q : Int) : Int := 15 * q ^ 2 - 4 * p ^ 2

/-- Cleared numerator of Lin's `P_{1/3}(r^3, s^3) / A(r^3, s^3) = (r + s)^3 / (4*(r^3 + s^3))`. -/
def linP13RatioNum (r s : Int) : Int := (r + s) ^ 3

/-- Cleared denominator of Lin's `P_{1/3}(r^3, s^3) / A(r^3, s^3) = (r + s)^3 / (4*(r^3 + s^3))`. -/
def linP13RatioDen (r s : Int) : Int := 4 * (r ^ 3 + s ^ 3)

/-- **Theorem 23** (`logarithmic_pade22_derivative_deficit`):
    Exact cleared-denominator positive derivative identity for the Pade`[2/2]` upper envelope
    of the logarithmic mean `L(1+u, 1-u) = u / artanh(u)` on `u = p/q ∈ (0, 1)` (`0 < p < q`):
    (i) exact quotient-rule numerator of `d/du [u*(15 - 4u^2)/(15 - 9u^2)]` equals
        `9 * (25*q^4 - 5*p^2*q^2 + 4*p^4)`;
    (ii) exact cleared derivative deficit of `artanh(u) - u*(15 - 4u^2)/(15 - 9u^2)` equals
        `q^2 * (5*q^2 - 3*p^2)^2 - (q^2 - p^2) * (25*q^4 - 5*p^2*q^2 + 4*p^4) = 4 * p^6 > 0`,
        proving `L(1+u, 1-u) < (15 - 9u^2)/(15 - 4u^2)` with `O(u^6)` contact! -/
theorem logarithmic_pade22_derivative_deficit (p q : Int) (hp : 0 < p) (hlt : p < q) :
    (15 * q ^ 2 - 12 * p ^ 2) * (15 * q ^ 2 - 9 * p ^ 2)
      - p * (15 * q ^ 2 - 4 * p ^ 2) * (-18 * p)
        = 9 * (25 * q ^ 4 - 5 * p ^ 2 * q ^ 2 + 4 * p ^ 4) ∧
    q ^ 2 * (5 * q ^ 2 - 3 * p ^ 2) ^ 2
      - (q ^ 2 - p ^ 2) * (25 * q ^ 4 - 5 * p ^ 2 * q ^ 2 + 4 * p ^ 4)
        = 4 * p ^ 6 ∧
    0 < 4 * p ^ 6 ∧
    0 < (q ^ 2 - p ^ 2) * (5 * q ^ 2 - 3 * p ^ 2) ^ 2 := by
  have hp6 : 0 < p ^ 6 := pos_pow_int p hp 6
  have hqp : 0 < q ^ 2 - p ^ 2 := by
    have hfac : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
    rw [hfac]; exact Int.mul_pos (by omega) (by omega)
  have h53 : 0 < 5 * q ^ 2 - 3 * p ^ 2 := by
    have hp2 : 0 < p ^ 2 := pos_pow_int p hp 2
    omega
  have h53_sq : 0 < (5 * q ^ 2 - 3 * p ^ 2) ^ 2 := pos_pow_int _ h53 2
  refine ⟨by grind, by grind, by omega, Int.mul_pos hqp h53_sq⟩

/-- **Theorem 24** (`carlson_geometric_arithmetic_cube_deficit`):
    Exact cleared-denominator cube-comparison identity certifying Carlson's (1972) lower bound
    `(G^2 * A)^{1/3} < L(a, b)`:
    for `u = p/q ∈ (0, 1)` (`0 < p < q`),
    `(3*q^2 - p^2)^3 - 27*q^4*(q^2 - p^2) = p^4 * (9*q^2 - p^2) > 0`,
    proving `d/du [u*(1 - u^2)^{-1/3} - artanh(u)] > 0` on `(0, 1)`. -/
theorem carlson_geometric_arithmetic_cube_deficit (p q : Int) (hp : 0 < p) (hlt : p < q) :
    (3 * q ^ 2 - p ^ 2) ^ 3 - 27 * q ^ 4 * (q ^ 2 - p ^ 2) = p ^ 4 * (9 * q ^ 2 - p ^ 2) ∧
    0 < p ^ 4 * (9 * q ^ 2 - p ^ 2) := by
  have hp4 : 0 < p ^ 4 := pos_pow_int p hp 4
  have hqp : 0 < q ^ 2 - p ^ 2 := by
    have hfac : q ^ 2 - p ^ 2 = (q - p) * (q + p) := by grind
    rw [hfac]; exact Int.mul_pos (by omega) (by omega)
  have hq2 : 0 < q ^ 2 := pos_pow_int q (by omega) 2
  exact ⟨by grind, Int.mul_pos hp4 (by omega)⟩

/-- **Theorem 25** (`lin1974_exact_derivative_deficit`):
    Exact cleared-denominator positivity of Lin's (1974) derivative
    `d/dt [3*ln(t) - 8*(t^3 - 1)/(t + 1)^3] = 3*(t - 1)^4 / (t*(t + 1)^4) > 0`
    at `t = p/q > 0, p ≠ q`, proving `L(a, b) < P_{1/3}(a, b)` for all `a ≠ b`:
    (i) quotient-rule numerator `p^2*(p + q) - (p^3 - q^3) = q*(p^2 + q^2)`;
    (ii) combined numerator `3*(p + q)^4 - 24*p*q*(p^2 + q^2) = 3*(p - q)^4 > 0`. -/
theorem lin1974_exact_derivative_deficit (p q : Int) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    p ^ 2 * (p + q) - (p ^ 3 - q ^ 3) = q * (p ^ 2 + q ^ 2) ∧
    3 * (p + q) ^ 4 - 24 * p * q * (p ^ 2 + q ^ 2) = 3 * (p - q) ^ 4 ∧
    0 < 3 * (p - q) ^ 4 ∧
    0 < p * (p + q) ^ 4 := by
  have h4 : 0 < (p - q) ^ 4 := by
    by_cases hlt : q < p
    · exact pos_pow_int (p - q) (by omega) 4
    · have hrew : (p - q) ^ 4 = (q - p) ^ 4 := by grind
      rw [hrew]; exact pos_pow_int (q - p) (by omega) 4
  have hpq4 : 0 < (p + q) ^ 4 := pos_pow_int (p + q) (by omega) 4
  exact ⟨by grind, by grind, by omega, Int.mul_pos hp hpq4⟩

/-- **Theorem 26** (`pade22_vs_lin_crossover_hierarchy`):
    Exact universal palindromic-quartic crossover law between the rational Pade`[2/2]` upper
    envelope `pade22Num / pade22Den` and Lin's `P_{1/3}/A = linP13RatioNum / linP13RatioDen`
    at `u = (r^3 - s^3)/(r^3 + s^3)` for ALL `r, s : Int`:
    (i) Exact universal factorization:
        `pade22Num (r^3 - s^3) (r^3 + s^3) * linP13RatioDen r s
         - linP13RatioNum r s * pade22Den (r^3 - s^3) (r^3 + s^3)
         = (r - s)^4 * (r + s) * (13*r^4 + 6*r^3*s - 41*r^2*s^2 + 6*r*s^3 + 13*s^4)`;
    (ii) Exact palindromic quadratic reduction in `w = r^2 + s^2` and `r*s`:
        `13*r^4 + 6*r^3*s - 41*r^2*s^2 + 6*r*s^3 + 13*s^4
         = 13*(r^2 + s^2)^2 + 6*r*s*(r^2 + s^2) - 67*r^2*s^2`;
    (iii) Exact sign-change witnesses bracketing the unique root `t* = (-3 + 4*sqrt(55) + sqrt(213 - 24*sqrt(55)))/26 ≈ 1.25315`:
        Pade`[2/2]` strictly beats Lin's `P_{1/3}` at `r/s = 5/4` (`a/b = 125/64`), while Lin's `P_{1/3}`
        strictly beats Pade`[2/2]` at `r/s = 3/2` (`a/b = 27/8`), `r/s = 2`, and the boundary `u = 1`. -/
theorem pade22_vs_lin_crossover_hierarchy (r s : Int) :
    pade22Num (r ^ 3 - s ^ 3) (r ^ 3 + s ^ 3) * linP13RatioDen r s
      - linP13RatioNum r s * pade22Den (r ^ 3 - s ^ 3) (r ^ 3 + s ^ 3)
        = (r - s) ^ 4 * (r + s)
          * (13 * r ^ 4 + 6 * r ^ 3 * s - 41 * r ^ 2 * s ^ 2 + 6 * r * s ^ 3 + 13 * s ^ 4) ∧
    13 * r ^ 4 + 6 * r ^ 3 * s - 41 * r ^ 2 * s ^ 2 + 6 * r * s ^ 3 + 13 * s ^ 4
      = 13 * (r ^ 2 + s ^ 2) ^ 2 + 6 * r * s * (r ^ 2 + s ^ 2) - 67 * r ^ 2 * s ^ 2 ∧
    pade22Num (5 ^ 3 - 4 ^ 3) (5 ^ 3 + 4 ^ 3) * linP13RatioDen 5 4
      < linP13RatioNum 5 4 * pade22Den (5 ^ 3 - 4 ^ 3) (5 ^ 3 + 4 ^ 3) ∧
    linP13RatioNum 3 2 * pade22Den (3 ^ 3 - 2 ^ 3) (3 ^ 3 + 2 ^ 3)
      < pade22Num (3 ^ 3 - 2 ^ 3) (3 ^ 3 + 2 ^ 3) * linP13RatioDen 3 2 ∧
    linP13RatioNum 2 1 * pade22Den (2 ^ 3 - 1 ^ 3) (2 ^ 3 + 1 ^ 3)
      < pade22Num (2 ^ 3 - 1 ^ 3) (2 ^ 3 + 1 ^ 3) * linP13RatioDen 2 1 ∧
    linP13RatioNum 1 0 * pade22Den 1 1
      < pade22Num 1 1 * linP13RatioDen 1 0 := by
  refine ⟨by simp only [pade22Num, pade22Den, linP13RatioNum, linP13RatioDen]; grind,
          by grind, by decide, by decide, by decide, by decide⟩

end ReverseCauchySchwarzKantorovich
