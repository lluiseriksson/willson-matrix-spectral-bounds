/-
  WillsonBounds.lean
  Pure-Init Lean 4.36.0 formalization accompanying:
  "Exact Quotient Reduction, Spectral Degree Bounds, and Sharp Lower-Bound
   Classification for Willson Transfer Matrices over F_p[x]"
  by Lluis Eriksson (2026).

  Zero Mathlib, zero sorry, zero axiom, zero native_decide.
  All axioms lie inside {propext, Classical.choice, Quot.sound}.
-/

namespace WillsonBounds

/-! ## 1. Universal degree and dimension bounds over F_p[x] -/

theorem decimation_degree_bound (p d : Nat) (hp : 2 ≤ p) (hd : 1 ≤ d) :
    ((d - 1) + (p - 1) * d) / p = d - 1 := by
  have h1 : (d - 1) + (p - 1) * d = (p - 1) + p * (d - 1) := by
    have hmul : (p - 1) * d = p * d - d := by simpa using Nat.sub_mul p 1 d
    have hdist : p * (d - 1) = p * d - p := by simpa using Nat.mul_sub p d 1
    have hp_le_pd : p ≤ p * d := by
      simpa using Nat.mul_le_mul_left p hd
    have hd_le_pd : d ≤ p * d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ p by omega)
    omega
  rw [h1]
  have hp_pos : 0 < p := by omega
  have hrem : (p - 1) < p := by omega
  rw [Nat.add_mul_div_left _ _ hp_pos]
  simp [Nat.div_eq_of_lt hrem]

theorem shift_last_residue_bound (p d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    ((d - 2) + (p - 1) * d - (p - 1)) / p = d - 2 := by
  have h1 : (d - 2) + (p - 1) * d - (p - 1) = (p - 1) + p * (d - 2) := by
    have hmul : (p - 1) * d = p * d - d := by simpa using Nat.sub_mul p 1 d
    have hdist : p * (d - 2) = p * d - 2 * p := by
      simpa [Nat.mul_comm] using Nat.mul_sub p d 2
    have h2p_le_pd : 2 * p ≤ p * d := by
      have := Nat.mul_le_mul_left p hd
      omega
    have hd_le_pd : d ≤ p * d := by
      simpa using Nat.mul_le_mul_right d (show 1 ≤ p by omega)
    omega
  rw [h1]
  have hp_pos : 0 < p := by omega
  have hrem : (p - 1) < p := by omega
  rw [Nat.add_mul_div_left _ _ hp_pos]
  simp [Nat.div_eq_of_lt hrem]

theorem shift_index_split (p j : Nat) (hp : 1 ≤ p) :
    (j + 1) % p = 0 ∨ (j + 1) % p = j % p + 1 := by
  have h := Nat.add_mod j 1 p
  have hlt : j % p < p := Nat.mod_lt j (by omega)
  by_cases hpe : p = 1
  · subst hpe; left; omega
  · have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, h1]
    by_cases hlast : j % p + 1 = p
    · left; rw [hlast, Nat.mod_self]
    · right; exact Nat.mod_eq_of_lt (by omega)

theorem nat_pow_ge_one (p n : Nat) (hp : 1 ≤ p) : 1 ≤ p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    calc 1 = 1 * 1 := by simp
      _ ≤ p ^ k * p := Nat.mul_le_mul ih hp

theorem quotient_dim_le_full (p d : Nat) (hp : 2 ≤ p) (hd : 1 ≤ d) :
    p ^ (d - 1) ≤ p ^ d - 1 := by
  have hpow : p ^ d = p ^ (d - 1) * p := by
    conv => lhs; rw [show d = (d - 1) + 1 by omega]
    rw [Nat.pow_succ]
  have hge1 : 1 ≤ p ^ (d - 1) := nat_pow_ge_one p (d - 1) (by omega)
  have h2 : p ^ (d - 1) * 2 ≤ p ^ (d - 1) * p := Nat.mul_le_mul_left _ hp
  omega

theorem quotient_dim_lt_full_of_d_ge_2 (p d : Nat) (hp : 2 ≤ p) (hd : 2 ≤ d) :
    p ^ (d - 1) < p ^ d - 1 := by
  have hpow : p ^ d = p ^ (d - 1) * p := by
    conv => lhs; rw [show d = (d - 1) + 1 by omega]
    rw [Nat.pow_succ]
  have hge2 : 2 ≤ p ^ (d - 1) := by
    have hsplit : p ^ (d - 1) = p ^ (d - 2) * p := by
      conv => lhs; rw [show d - 1 = (d - 2) + 1 by omega]
      rw [Nat.pow_succ]
    have h1 : 1 ≤ p ^ (d - 2) := nat_pow_ge_one p (d - 2) (by omega)
    rw [hsplit]
    calc 2 = 1 * 2 := by simp
      _ ≤ p ^ (d - 2) * p := Nat.mul_le_mul h1 hp
  have h2 : p ^ (d - 1) * 2 ≤ p ^ (d - 1) * p := Nat.mul_le_mul_left _ hp
  omega

theorem row_sum_bounds_p2 (a b c d : Nat)
    (ha : a = 1) (hc : c = 1)
    (hb : b = 0 ∨ b = 1) (hd : d = 0 ∨ d = 1)
    (hnsq : b = 1 ∨ d = 1) :
    3 ≤ a + b + c + d ∧ a + b + c + d ≤ 4 := by
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

theorem row_sum_bound_p (p : Nat) :
    p * (p + 1) / 2 ≤ p * p := by
  have h : p * (p + 1) ≤ 2 * (p * p) := by
    have : p * (p + 1) = p * p + p := by rw [Nat.mul_add, Nat.mul_one]
    have hle : p ≤ p * p := Nat.le_mul_self p
    omega
  omega

theorem sum_1px_p_formula (p : Nat) :
    2 * (p * (p + 1) / 2) = p * (p + 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      have ha : (k + 1) * (k + 2) = k * (k + 2) + 1 * (k + 2) := Nat.add_mul k 1 (k + 2)
      have hb : k * (k + 2) = k * (k + 1) + k * 1 := Nat.mul_add k (k + 1) 1
      omega
    have hdiv : (k * (k + 1) + 2 * (k + 1)) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [Nat.mul_comm 2 (k + 1)]
      exact Nat.add_mul_div_right _ _ (by omega)
    rw [show k + 1 + 1 = k + 2 by omega, hstep, hdiv, Nat.mul_add, ih]

/-! ## 2. Exact F_2[x] decimation bitmask identities and descent -/

def evenPart : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + 2 * evenPart ((n + 1) / 4)
termination_by n => n
decreasing_by
  omega

def oddPart : Nat → Nat
  | 0 => 0
  | n + 1 => ((n + 1) / 2) % 2 + 2 * oddPart ((n + 1) / 4)
termination_by n => n
decreasing_by
  omega

def normX : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then normX ((n + 1) / 2)
    else n + 1
termination_by n => n
decreasing_by
  omega

theorem evenPart_zero : evenPart 0 = 0 := by unfold evenPart; rfl
theorem oddPart_zero : oddPart 0 = 0 := by unfold oddPart; rfl
theorem normX_zero : normX 0 = 0 := by unfold normX; rfl

theorem evenPart_eq (n : Nat) :
    evenPart n = n % 2 + 2 * evenPart (n / 4) := by
  cases n with
  | zero => simp [evenPart_zero]
  | succ k => rw [evenPart]

theorem oddPart_eq (n : Nat) :
    oddPart n = (n / 2) % 2 + 2 * oddPart (n / 4) := by
  cases n with
  | zero => simp [oddPart_zero]
  | succ k => rw [oddPart]

theorem evenPart_div2 (u : Nat) : evenPart (u / 2) = oddPart u := by
  induction u using Nat.strongRecOn with
  | _ u ih =>
    by_cases hu : u = 0
    · subst hu; simp [evenPart_zero, oddPart_zero]
    · rw [evenPart_eq (u / 2), oddPart_eq u]
      have hd : u / 2 / 4 = u / 4 / 2 := by omega
      rw [hd, ih (u / 4) (by omega)]

theorem evenPart_shift (u : Nat) : evenPart (2 * u) = 2 * oddPart u := by
  rw [evenPart_eq (2 * u)]
  have h1 : (2 * u) % 2 = 0 := by omega
  have h2 : (2 * u) / 4 = u / 2 := by omega
  rw [h1, h2, evenPart_div2]
  omega

theorem oddPart_shift (u : Nat) : oddPart (2 * u) = evenPart u := by
  rw [oddPart_eq (2 * u), evenPart_eq u]
  have h1 : (2 * u) / 2 = u := by omega
  have h2 : (2 * u) / 4 = u / 2 := by omega
  have h3 : u / 4 = (u / 2) / 2 := by omega
  rw [h1, h2, h3, evenPart_div2 (u / 2)]

theorem normX_shift (u : Nat) : normX (2 * u) = normX u := by
  cases u with
  | zero => simp [normX_zero]
  | succ k =>
    cases h : 2 * (k + 1) with
    | zero => omega
    | succ m =>
      rw [normX]
      have hmod : (m + 1) % 2 = 0 := by omega
      have hdiv : (m + 1) / 2 = k + 1 := by omega
      rw [ite_eq_left hmod, hdiv]

theorem normX_evenPart_shift (u : Nat) :
    normX (evenPart (2 * u)) = normX (oddPart u) := by
  rw [evenPart_shift, normX_shift]

theorem normX_oddPart_shift (u : Nat) :
    normX (oddPart (2 * u)) = normX (evenPart u) := by
  rw [oddPart_shift]

theorem normX_le (n : Nat) : normX n ≤ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [normX_zero]
    | succ k =>
      rw [normX]
      split
      · have hle := ih ((k + 1) / 2) (by omega)
        omega
      · exact Nat.le_refl _

theorem evenPart_le (n : Nat) : evenPart n ≤ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => simp [evenPart_zero]
    | succ k =>
      rw [evenPart]
      have hle := ih ((k + 1) / 4) (by omega)
      omega

theorem evenPart_lt_of_ge_two (n : Nat) (hn : 2 ≤ n) : evenPart n < n := by
  rw [evenPart_eq n]
  have hle := evenPart_le (n / 4)
  omega

theorem normX_evenPart_lt_of_ge_two (n : Nat) (hn : 2 ≤ n) :
    normX (evenPart n) < n := by
  exact Nat.lt_of_le_of_lt (normX_le (evenPart n)) (evenPart_lt_of_ge_two n hn)

/-! ## 3. Exact characteristic-polynomial & witness certificates -/

def r1px : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * r1px k

theorem r1px_eq_pow (k : Nat) : r1px k = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp [r1px, ih, Nat.pow_succ, Nat.mul_comm]

def mat2Step (v : Int × Int) : Int × Int :=
  (2 * v.1 + v.2, 4 * v.1)

def mat2Iter : Nat → Int × Int → Int × Int
  | 0, v => v
  | k + 1, v => mat2Iter k (mat2Step v)

theorem mat2_charpoly (v : Int × Int) :
    let w1 := mat2Step v
    let w2 := mat2Step w1
    w2.1 - 2 * w1.1 - 4 * v.1 = 0 ∧ w2.2 - 2 * w1.2 - 4 * v.2 = 0 := by
  simp [mat2Step]
  constructor <;> omega

theorem mat2_r_values :
    (mat2Iter 0 (1, 2)).1 = 1 ∧
    (mat2Iter 1 (1, 2)).1 = 4 ∧
    (mat2Iter 2 (1, 2)).1 = 12 ∧
    (mat2Iter 3 (1, 2)).1 = 40 ∧
    (mat2Iter 4 (1, 2)).1 = 128 ∧
    (mat2Iter 5 (1, 2)).1 = 416 := by
  decide

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq

def mat4Step (v : Vec4) : Vec4 :=
  { x0 := 2 * v.x0 + v.x1
  , x1 := 3 * v.x0 + v.x2
  , x2 := 2 * v.x0 + v.x1 + v.x3
  , x3 := 2 * v.x1 + v.x3 }

theorem mat4_row_sums_in_3_4 :
    (2 + 1 + 0 + 0 = 3) ∧
    (3 + 0 + 1 + 0 = 4) ∧
    (2 + 1 + 0 + 1 = 4) ∧
    (0 + 2 + 0 + 1 = 3) := by
  decide

theorem mat4_cayley_hamilton (v : Vec4) :
    let v1 := mat4Step v
    let v2 := mat4Step v1
    let v3 := mat4Step v2
    let v4 := mat4Step v3
    v4.x0 - 3 * v3.x0 - 2 * v2.x0 + 2 * v1.x0 + 4 * v.x0 = 0 ∧
    v4.x1 - 3 * v3.x1 - 2 * v2.x1 + 2 * v1.x1 + 4 * v.x1 = 0 ∧
    v4.x2 - 3 * v3.x2 - 2 * v2.x2 + 2 * v1.x2 + 4 * v.x2 = 0 ∧
    v4.x3 - 3 * v3.x3 - 2 * v2.x3 + 2 * v1.x3 + 4 * v.x3 = 0 := by
  cases v
  simp [mat4Step]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

def qMod3 (t : Fin 3) : Nat :=
  (t.val ^ 4 + t.val ^ 2 + 2 * t.val + 1) % 3

theorem qMod3_no_roots : ∀ t : Fin 3, qMod3 t ≠ 0 := by
  decide

def quadMulCoeffMod3 (a b c d : Fin 3) : Nat × Nat × Nat × Nat :=
  let s3 := (a.val + c.val) % 3
  let s2 := (b.val + d.val + a.val * c.val) % 3
  let s1 := (a.val * d.val + b.val * c.val) % 3
  let s0 := (b.val * d.val) % 3
  (s3, s2, s1, s0)

theorem qMod3_no_quad_factor :
    ∀ a b c d : Fin 3, quadMulCoeffMod3 a b c d ≠ (0, 1, 2, 1) := by
  decide

structure Vec3 where
  x0 : Int
  x1 : Int
  x2 : Int
deriving DecidableEq

def mat3p3Step (v : Vec3) : Vec3 :=
  { x0 := 4 * v.x0 + 2 * v.x2
  , x1 := 4 * v.x0 + v.x1 + 2 * v.x2
  , x2 := 2 * v.x0 + 4 * v.x2 }

def mat3p3Iter : Nat → Vec3 → Vec3
  | 0, v => v
  | k + 1, v => mat3p3Iter k (mat3p3Step v)

theorem mat3p3_r_values :
    (mat3p3Iter 0 ⟨1, 2, 2⟩).x0 = 1 ∧
    (mat3p3Iter 1 ⟨1, 2, 2⟩).x0 = 8 ∧
    (mat3p3Iter 2 ⟨1, 2, 2⟩).x0 = 52 ∧
    (mat3p3Iter 3 ⟨1, 2, 2⟩).x0 = 320 := by
  decide

theorem mat3p3_eig_6 :
    mat3p3Step ⟨5, 6, 5⟩ = ⟨30, 36, 30⟩ := by
  decide

theorem mat3p3_charpoly (v : Vec3) :
    let v1 := mat3p3Step v
    let v2 := mat3p3Step v1
    let v3 := mat3p3Step v2
    v3.x0 - 9 * v2.x0 + 20 * v1.x0 - 12 * v.x0 = 0 ∧
    v3.x1 - 9 * v2.x1 + 20 * v1.x1 - 12 * v.x1 = 0 ∧
    v3.x2 - 9 * v2.x2 + 20 * v1.x2 - 12 * v.x2 = 0 := by
  cases v
  simp [mat3p3Step]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end WillsonBounds

#print axioms WillsonBounds.decimation_degree_bound
#print axioms WillsonBounds.shift_last_residue_bound
#print axioms WillsonBounds.shift_index_split
#print axioms WillsonBounds.nat_pow_ge_one
#print axioms WillsonBounds.quotient_dim_le_full
#print axioms WillsonBounds.quotient_dim_lt_full_of_d_ge_2
#print axioms WillsonBounds.row_sum_bounds_p2
#print axioms WillsonBounds.row_sum_bound_p
#print axioms WillsonBounds.sum_1px_p_formula
#print axioms WillsonBounds.evenPart_zero
#print axioms WillsonBounds.oddPart_zero
#print axioms WillsonBounds.normX_zero
#print axioms WillsonBounds.evenPart_eq
#print axioms WillsonBounds.oddPart_eq
#print axioms WillsonBounds.evenPart_div2
#print axioms WillsonBounds.evenPart_shift
#print axioms WillsonBounds.oddPart_shift
#print axioms WillsonBounds.normX_shift
#print axioms WillsonBounds.normX_evenPart_shift
#print axioms WillsonBounds.normX_oddPart_shift
#print axioms WillsonBounds.normX_le
#print axioms WillsonBounds.evenPart_le
#print axioms WillsonBounds.evenPart_lt_of_ge_two
#print axioms WillsonBounds.normX_evenPart_lt_of_ge_two
#print axioms WillsonBounds.r1px_eq_pow
#print axioms WillsonBounds.mat2_charpoly
#print axioms WillsonBounds.mat2_r_values
#print axioms WillsonBounds.mat4_row_sums_in_3_4
#print axioms WillsonBounds.mat4_cayley_hamilton
#print axioms WillsonBounds.qMod3_no_roots
#print axioms WillsonBounds.qMod3_no_quad_factor
#print axioms WillsonBounds.mat3p3_r_values
#print axioms WillsonBounds.mat3p3_eig_6
#print axioms WillsonBounds.mat3p3_charpoly
