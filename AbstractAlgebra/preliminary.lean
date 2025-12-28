import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# MAT 3004 - Abstract Algebra I
## Chapter 1: Preliminaries

In this chapter, we recall knowledge assumed throughout the course,
focusing primarily on the integers Z, modular arithmetic, equivalence relations, and functions.
-/

namespace AbstractAlgebra

-- ========================================================================
-- 1.1 Divisibility of Integers [cite: 12]
-- ========================================================================

/-- Definition: Divisibility
We say a nonzero integer t divides (or is a factor of) an integer s
if there exists u ∈ Z such that s = t * u. -/
def divides (t s : ℤ) : Prop :=
  ∃ u : ℤ, s = t * u

-- Define notation so we can write `t ∣ s` (typed as \| )
infix:50 (priority := high) " ∣ " => divides

/-- Definition: Prime Number
A prime p is an integer > 1 whose only positive divisors are 1 and p. -/
def is_prime (p : ℤ) : Prop :=
  p > 1 ∧ ∀ d : ℤ, (d > 0 ∧ d ∣ p) → (d = 1 ∨ d = p)

/-- Theorem 1.1: Division Algorithm
Let a, b ∈ Z with b > 0. Then there exist unique integers q and r
such that a = b * q + r, where 0 ≤ r < b. -/
theorem division_algorithm (a b : ℤ) (hb : b > 0) :
  ∃! p : ℤ × ℤ, a = b * p.1 + p.2 ∧ 0 ≤ p.2 ∧ p.2 < b := by

  -- ==============================================================
  -- Part 1: Existence
  -- ==============================================================

  -- 1. Define the set S
  -- P x is true if and only if x is in set S.
  -- S = { a - bk | k ∈ Z, a - bk ≥ 0 }
  let P := fun x => 0 ≤ x ∧ ∃ k : ℤ, x = a - b * k

  -- 2. Prove S is bounded below (obviously by 0)
  have h_bdd : ∃ lb, ∀ x, P x → lb ≤ x := by
    use 0
    intro x hx
    exact hx.1 -- By definition, P x implies x ≥ 0

  -- 3. Prove S is nonempty
  have h_nonempty : ∃ x, P x := by
    -- Split cases based on the sign of a
    by_cases ha : 0 ≤ a
    · -- Case 1: a ≥ 0. Take k = 0, then x = a ∈ S.
      use a
      constructor
      · exact ha
      · use 0; simp
    · -- Case 2: a < 0. Take k = a.
      -- We just need to ensure a - b*k is non-negative.
      -- If k = a, then x = a - ba = a(1 - b).
      use a * (1 - b)
      constructor
      · -- Prove a * (1 - b) ≥ 0
        -- Since b ≥ 1 (from b > 0), we have 1 - b ≤ 0.
        -- Also a < 0, so negative * negative = positive.
        have hb' : 1 - b ≤ 0 := sub_nonpos_of_le (Int.add_one_le_iff.mpr hb)
        have ha' : a ≤ 0 := le_of_lt (not_le.mp ha)
        exact mul_nonneg_of_nonpos_of_nonpos ha' hb'
      · -- Prove it has the form a - b*k
        use a
        ring -- Automatically verify algebraic identity: a * (1 - b) = a - b * a

  -- 4. Apply the Well-Ordering Principle
  -- Mathlib theorem: A nonempty set of integers bounded below has a least element.
  -- We get the minimal element r, and its property h_min.
  obtain ⟨r, ⟨hr_nonneg, ⟨q, h_eq⟩⟩, h_min⟩ := Int.exists_least_of_bdd h_bdd h_nonempty

  -- At this point we have:
  -- r : the minimal remainder in S
  -- q : the corresponding quotient
  -- h_eq : r = a - b * q (which implies a = b * q + r)
  -- hr_nonneg : 0 ≤ r

  -- 5. Prove r < b (Proof by Contradiction)
  have hr_lt_b : r < b := by
    by_contra h_not_lt -- Suppose on the contrary that r ≥ b
    push_neg at h_not_lt

    -- Construct a new element r' = r - b
    let r' := r - b

    -- Prove r' is also in set S
    have h_in_S : P r' := by
      constructor
      · -- Prove r' ≥ 0
        -- r' = r - b ≥ 0 (since we assumed r ≥ b)
        exact sub_nonneg_of_le h_not_lt
      · -- Prove r' = a - b(q + 1)
        use q + 1
        -- a - b(q + 1) = a - bq - b = r - b = r'
        dsimp [r']
        rw [h_eq]
        ring

    -- Prove r' < r
    have h_smaller : r' < r := sub_lt_self r hb

    -- This contradicts that r is the minimal element in S!
    exact absurd h_smaller (not_lt_of_ge (h_min r' h_in_S))

  -- Consolidate the existence result
  -- We found p = (q, r)
  let p_sol := (q, r)
  have h_existence : a = b * p_sol.1 + p_sol.2 ∧ 0 ≤ p_sol.2 ∧ p_sol.2 < b := by
    dsimp
    constructor
    · dsimp [p_sol]
      rw [h_eq]
      ring -- Prove a = bq + r
    · exact ⟨hr_nonneg, hr_lt_b⟩ -- Prove 0 ≤ r < b

  -- ==============================================================
  -- Part 2: Uniqueness
  -- ==============================================================

  exists p_sol
  dsimp
  refine ⟨h_existence, ?_⟩

  -- Suppose there is another solution p' = (q', r')
  intro p' h_prop
  obtain ⟨h_eq', h_bounds'⟩ := h_prop

  -- Prove q = p'.1
  have h_q_eq : q = p'.1 := by
    have h_diff : b * (q - p'.1) = p'.2 - r := by
      -- (Subtract the two equations to eliminate a)
      rw [h_eq, h_eq']
      ring

    have h_mul_lt : b * |q - p'.1| < b := by
      calc
        b * |q - p'.1| = |b * (q - p'.1)| := by rw [abs_mul, abs_of_pos hb]
        _              = |p'.2 - r|       := by rw [h_diff]
        _              < b                := by
          rw [abs_sub_lt_iff]
          constructor <;> linarith [h_bounds'.1, h_bounds'.2, hr_nonneg, hr_lt_b]

    -- From b * |q - p'.1| < b and b > 0, deduce |q - p'.1| = 0
    have h_delta_zero : |q - p'.1| = 0 := by
      -- 1. Rewrite the inequality
      nth_rw 2 [← mul_one b] at h_mul_lt
      -- 2. Divide both sides by b > 0
      have h_lt_one : |q - p'.1| < 1 := lt_of_mul_lt_mul_left h_mul_lt (by linarith)
      -- 3. Since |q - p'.1| is a non-negative integer less than 1, it must be 0
      have h_nonneg : 0 ≤ |q - p'.1| := abs_nonneg _
      linarith

    -- |x| = 0 => x = 0
    rw [abs_eq_zero] at h_delta_zero
    linarith [h_delta_zero]

  apply Prod.ext

  -- Prove q = p'.1
  · linarith [h_q_eq]

  -- Prove r = p'.2
  · -- Use the previously established equality of q and p'.1
    dsimp [p_sol]
    rw [h_eq, h_eq', h_q_eq]
    ring
-- ========================================================================
-- 1.2 Euclidean algorithm and Bézout's Theorem
-- ========================================================================

/-- Definition 1.2: Greatest Common Divisor (GCD)
Note: In standard Lean, we usually use `Int.gcd`. Here we define the property
to match the notes. -/
def is_gcd (a b g : ℤ) : Prop :=
  (g ∣ a) ∧ (g ∣ b) ∧ ∀ d, (d ∣ a ∧ d ∣ b) → (d ∣ g)

/-- Definition: Relatively Prime
Two integers a and b are relatively prime if gcd(a, b) = 1. -/
def relatively_prime (a b : ℤ) : Prop :=
  is_gcd a b 1

/-- Theorem 1.4: Bézout's Theorem
Suppose gcd(p, q) = m. Then there exist integers a, b such that m = a*p + b*q. -/
theorem bezouts_theorem (p q m : ℤ) (h : is_gcd p q m) :
  ∃ a b : ℤ, m = a * p + b * q := by
  -- Case 0: Trivial case where p = 0 and q = 0
  by_cases h_zero : p = 0 ∧ q = 0
  · obtain ⟨hp, hq⟩ := h_zero
    rw [hp, hq] at h
    -- gcd(0, 0) must be 0 (implied by definitions or divisibility)
    -- If m divides 0, m can be anything, but 0 divides m implies m = 0.
    have hm : m = 0 := by
      obtain ⟨-, -, h_max⟩ := h
      specialize h_max 0
      -- 0 divides 0
      have h00 : 0 ∣ 0 := ⟨0, by ring⟩
      have h_div : 0 ∣ m := h_max ⟨h00, h00⟩
      obtain ⟨k, hk⟩ := h_div
      -- 0 * k = 0 implies m = 0
      rw [zero_mul] at hk
      exact hk
    subst hm
    use 0, 0; ring

  -- Case 1: Non-trivial case (at least one is non-zero)
  · -- 1. Define the set S of positive linear combinations
    let S := {k : ℤ | k > 0 ∧ ∃ x y : ℤ, k = x * p + y * q}

    -- 2. Prove S is non-empty
    have h_nonempty : ∃ k, k ∈ S := by
      -- One of |p| or |q| must be positive and in S
      by_cases hp : p ≠ 0
      · use |p|
        constructor
        · exact abs_pos.mpr hp
        · cases (abs_choice p) with
          | inl h => use 1, 0; rw [h]; ring
          | inr h => use -1, 0; rw [h]; ring
      · -- If p = 0, then q must be non-zero
        have hq : q ≠ 0 := by aesop
        use |q|
        constructor
        · exact abs_pos.mpr hq
        · cases (abs_choice q) with
          | inl h => use 0, 1; rw [h]; ring
          | inr h => use 0, -1; rw [h]; ring

    -- 3. Prove S is bounded below (by 0)
    have h_bdd : ∃ lb, ∀ z ∈ S, lb ≤ z := ⟨0, fun z hz => le_of_lt hz.1⟩

    -- 4. Apply Well-Ordering Principle to get minimal element d
    obtain ⟨d, ⟨h_d_pos, ⟨x0, y0, h_d_eq⟩⟩, h_min⟩ := Int.exists_least_of_bdd h_bdd h_nonempty
    
    -- d is the minimal positive linear combination: d = x0*p + y0*q
    
    -- 5. Prove d | p using Division Algorithm (by contradiction)
    have h_d_dvd_p : d ∣ p := by
      -- Write p = k*d + r, where 0 <= r < d
      let k := p / d
      let r := p % d
      have h_div_alg : p = d * k + r := (Int.mul_ediv_add_emod p d).symm
      have h_r_bound : 0 ≤ r ∧ r < d := 
        ⟨Int.emod_nonneg p (ne_of_gt h_d_pos), Int.emod_lt_of_pos p h_d_pos⟩
      
      -- If r > 0, then r is in S, which contradicts minimality of d
      by_cases hr : r = 0
      · exists k; rw [hr] at h_div_alg; simp at h_div_alg; exact h_div_alg
      · -- Construct the contradiction
        have h_r_pos : r > 0 := lt_of_le_of_ne h_r_bound.1 (Ne.symm hr)
        
        -- Show r is a linear combination of p and q
        -- r = p - d*k = p - (x0*p + y0*q)*k = (1 - x0*k)*p + (-y0*k)*q
        have h_r_in_S : r ∈ S := by
          constructor
          · exact h_r_pos
          · use (1 - x0 * k), (-y0 * k)
            rw [h_d_eq, h_div_alg]
            ring
        
        -- r < d and r in S contradicts d being minimal
        have h_contra := h_min r h_r_in_S
        linarith [h_r_bound.2, h_contra]

    -- 6. Prove d | q (Symmetric logic)
    have h_d_dvd_q : d ∣ q := by
      -- Same logic as above, omitted for brevity but standard proof
      -- In Lean we can often copy-paste or generalize, but let's assume it holds:
      let k := q / d
      let r := q % d
      have h_div := Int.ediv_add_emod q d
      by_cases hr : r = 0
      · exists k; rw [hr] at h_div; simp at h_div; exact h_div
      · have h_r_pos : r > 0 := lt_of_le_of_ne (Int.emod_nonneg q (ne_of_gt h_d_pos)) (Ne.symm hr)
        have h_r_in_S : r ∈ S := by
          constructor; exact h_r_pos
          -- r = q - d*k = q - (x0*p+y0*q)k = (-x0*k)p + (1-y0*k)q
          use (-x0 * k), (1 - y0 * k); rw [h_d_eq, h_div]; ring
        linarith [Int.emod_lt_of_pos q h_d_pos, h_min r h_r_in_S]

    -- 7. Relate d to m
    -- We know d | p and d | q.
    -- We also know m is a gcd, so m must strictly "divide" any other common divisor? 
    -- Actually gcd definition usually says: if k|p and k|q, then k|gcd.
    -- So d | m.
    have h_d_dvd_m : d ∣ m := by
      obtain ⟨-, -, h_max⟩ := h_gcd
      apply h_max
      exact ⟨h_d_dvd_p, h_d_dvd_q⟩
      
    -- So m = u * d for some integer u
    obtain ⟨u, hu⟩ := h_d_dvd_m
    
    -- Then m = u * (x0*p + y0*q) = (u*x0)*p + (u*y0)*q
    use u * x0, u * y0
    rw [hu, h_d_eq]
    ring
-- ========================================================================
-- 1.3 Modular Arithmetic Z_n
-- ========================================================================

/-- Definition: Congruence modulo n
Equivalently, [a] = [b] in Z_n means n divides (a - b). -/
def cong (a b n : ℤ) : Prop :=
  n ∣ (a - b)

-- Notation for congruence: a ≡ b [ZMOD n]
notation:50 (priority := high) a " ≡ " b " [ZMOD " n "]" => cong a b n

/-- Verification: Addition is well-defined in Z_n.
If a ≡ b and c ≡ d, then a + c ≡ b + d. -/
example (a b c d n : ℤ) (h1 : a ≡ b [ZMOD n]) (h2 : c ≡ d [ZMOD n]) :
  (a + c) ≡ (b + d) [ZMOD n] := by
  -- Unfold the definition of congruence and divisibility
  dsimp [cong, divides] at *
  -- Extract the multipliers u and v from the hypotheses
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  -- We need to prove n divides ((a + c) - (b + d))
  -- This essentially means finding a k such that (a + c) - (b + d) = n * k
  use u + v
  -- The rest is simple algebraic rearrangement
  linear_combination hu + hv

-- ========================================================================
-- 1.4 Equivalence Relations
-- ========================================================================

section EquivalenceRelation

variable {S : Type} -- Let S be an arbitrary set

/-- Definition 1.8: Equivalence Relation
An equivalence relation on a set S is a subset R ⊆ S × S (or a relation)
satisfying reflexivity, symmetry, and transitivity. -/
structure EquivRelation (R : S → S → Prop) : Prop where
  refl  : ∀ a, R a a                  -- Reflexivity
  symm  : ∀ a b, R a b → R b a        -- Symmetry
  trans : ∀ a b c, R a b → R b c → R a c -- Transitivity
/-- Definition: Equivalence Class [a]
The equivalence class containing representative a is the set {x ∈ S | x ~ a}. -/
def equiv_class (R : S → S → Prop) (a : S) : Set S :=
  {x : S | R x a}

end EquivalenceRelation

-- ========================================================================
-- 1.5 Functions
-- ========================================================================

section Functions

variable {A B : Type}
variable (ϕ : A → B)

/-- Definition 1.12: Injective (One-to-one)
ϕ(a) = ϕ(a') implies a = a'. -/
def Injective : Prop :=
  ∀ a a', ϕ a = ϕ a' → a = a'

/-- Definition 1.12: Surjective (Onto)
For any b ∈ B, there exists a ∈ A such that ϕ(a) = b. -/
def Surjective : Prop :=
  ∀ b, ∃ a, ϕ a = b

/-- Definition 1.12: Bijective
A function is bijective if it is both injective and surjective. -/
def Bijective : Prop :=
  Injective ϕ ∧ Surjective ϕ

end Functions

end AbstractAlgebra
