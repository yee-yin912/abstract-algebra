import Mathlib.Tactic

namespace AbstractAlgebra

-- ========================================================================
-- Chapter 2: Groups
-- 2.1 Basic Definitions
-- ========================================================================

/-- Definition 2.4: Group
A group G is a set along with a binary operation satisfying associativity, 
identity, and inverse properties.
-/
class Group (G : Type) where
  -- 1. Binary operation *
  op : G → G → G
  
  -- 2. Identity element e
  id : G
  
  -- 3. Inverse function
  inv : G → G
  
  -- 4. Group Axioms
  /-- Associativity of the operation -/
  mul_assoc : ∀ a b c : G, op (op a b) c = op a (op b c)
  
  /-- Identity is a left identity -/
  one_mul   : ∀ a : G, op id a = a
  /-- Identity is a right identity -/
  mul_one   : ∀ a : G, op a id = a
  
  /-- Inverse is a left inverse -/
  mul_left_inv  : ∀ a : G, op (inv a) a = id
  /-- Inverse is a right inverse -/
  mul_right_inv : ∀ a : G, op a (inv a) = id

-- Set notation
-- This allows us to write a * b, a⁻¹, and e (for identity)
infixl:70 " * "   => Group.op
postfix:max "⁻¹"  => Group.inv
notation "e"      => Group.id 

/-- Definition 2.8: Abelian Group
A group is called abelian if its operation is commutative.
-/
class AbelianGroup (G : Type) extends Group G where
  mul_comm : ∀ a b : G, a * b = b * a

-- ========================================================================
-- Proposition 2.10: Basic Properties of Groups
-- ========================================================================

namespace Group

-- In the following proofs, assume G is a group, and a, b, c are elements of G
variable {G : Type} [Group G]
variable (a b c : G)

/-- Proposition 2.10 (3): Left Cancellation Law
If a * b = a * c, then b = c.
-/
theorem mul_left_cancel (h : a * b = a * c) : b = c := by
  -- Proof idea: Multiply by a⁻¹ on the left on both sides
  -- b = e * b = (a⁻¹ * a) * b = a⁻¹ * (a * b) = a⁻¹ * (a * c) = ... = c
  calc
    b = e * b           := by rw [one_mul]
    _ = (a⁻¹ * a) * b   := by rw [mul_left_inv]
    _ = a⁻¹ * (a * b)   := by rw [mul_assoc]
    _ = a⁻¹ * (a * c)   := by rw [h]
    _ = (a⁻¹ * a) * c   := by rw [←mul_assoc] -- Use associativity in reverse
    _ = e * c           := by rw [mul_left_inv]
    _ = c               := by rw [one_mul]

/-- Proposition 2.10 (3): Right Cancellation Law
If b * a = c * a, then b = c.
-/
theorem mul_right_cancel (h : b * a = c * a) : b = c := by
  -- Similarly, multiply by a⁻¹ on the right
  calc
    b = b * e           := by rw [mul_one]
    _ = b * (a * a⁻¹)   := by rw [mul_right_inv]
    _ = (b * a) * a⁻¹   := by rw [←mul_assoc]
    _ = (c * a) * a⁻¹   := by rw [h]
    _ = c * (a * a⁻¹)   := by rw [mul_assoc]
    _ = c * e           := by rw [mul_right_inv]
    _ = c               := by rw [mul_one]

/-- Proposition 2.10 (1): Uniqueness of Identity
The identity element e is unique.
(If f is another element acting as identity, then f = e)
-/
theorem unique_identity (f : G) (h_left : ∀ g, f * g = g) : f = e := by
  -- Idea: Compute f * e
  -- On one hand f * e = e (since f is an identity)
  -- On the other hand f * e = f (since e is an identity)
  calc
    f = f * e := by rw [mul_one]  -- Use property of e (as identity)
    _ = e     := by rw [h_left]   -- Use property of f (as identity)

/-- Proposition 2.10 (2): Uniqueness of Inverses
For each a, its inverse a⁻¹ is unique.
(If b is an inverse of a, then b = a⁻¹)
-/
theorem unique_inverse (b : G) (h : a * b = e) : b = a⁻¹ := by
  -- We use the left cancellation law: a * b = e = a * a⁻¹ => b = a⁻¹
  apply mul_left_cancel a
  rw [h]
  rw [mul_right_inv] -- e = a * a⁻¹

end Group

-- ========================================================================
-- 2.4 Subgroups
-- ========================================================================

namespace Group

-- Assume G is a group for this section
variable {G : Type} [Group G]

/-- Definition 2.15: Subgroup
Let (G, *) be a group. A subset H ⊆ G is a subgroup if (H, *) is itself a group
under the operation of G restricted to H.
In Lean, we define this as a structure bundling the set 'carrier'
with proofs of closure properties.
-/
structure Subgroup (G : Type) [Group G] where
  carrier : Set G
  -- 1. Identity element e is in H (implies H is non-empty)
  one_mem : e ∈ carrier
  -- 2. Closed under multiplication
  mul_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  -- 3. Closed under inverses
  inv_mem : ∀ {a}, a ∈ carrier → a⁻¹ ∈ carrier

-- Enable the notation `x ∈ H` instead of `x ∈ H.carrier`
instance : Membership G (Subgroup G) where
  mem x H := x ∈ Subgroup.carrier H

-- ========================================================================
-- Proposition 2.16: Subgroup Test
-- A subset H is a subgroup if and only if:
-- 1. H is non-empty
-- 2. H is closed under multiplication
-- 3. H is closed under inverses
-- ========================================================================

/-- Proposition 2.16 (Standard Subgroup Test)
Constructs a Subgroup from a non-empty set that is closed under multiplication and inverses.
-/
def create_subgroup_from_test (H : Set G) 
  (h_nonempty : H.Nonempty)
  (h_mul : ∀ a b, a ∈ H → b ∈ H → a * b ∈ H)
  (h_inv : ∀ a, a ∈ H → a⁻¹ ∈ H) : Subgroup G := 
  {
    carrier := H
    
    -- Proof that e ∈ H
    one_mem := by
      -- Since H is non-empty, there exists some x ∈ H
      obtain ⟨x, hx⟩ := h_nonempty
      -- Since H is closed under inverses, x⁻¹ ∈ H
      have hx_inv := h_inv x hx
      -- Since H is closed under multiplication, x * x⁻¹ ∈ H
      have h_one := h_mul x (x⁻¹) hx hx_inv
      -- Since x * x⁻¹ = e, we have e ∈ H
      rwa [mul_right_inv] at h_one

    -- Closure properties are given directly by assumptions
    mul_mem := h_mul
    inv_mem := h_inv
  }

/-- One-Step Subgroup Test
A subset H is a subgroup if and only if H is non-empty and 
for all a, b ∈ H, a * b⁻¹ ∈ H.
-/
def one_step_subgroup_test (H : Set G) 
  (h_nonempty : H.Nonempty)
  (h_one_step : ∀ a b, a ∈ H → b ∈ H → a * b⁻¹ ∈ H) : Subgroup G := 
  {
    carrier := H
    
    -- 1. Prove Identity: e ∈ H
    one_mem := by
      obtain ⟨x, hx⟩ := h_nonempty
      -- Let a = x, b = x. Then x * x⁻¹ = e ∈ H
      have := h_one_step x x hx hx
      rwa [mul_right_inv] at this
      
    -- 2. Prove Inverse: a⁻¹ ∈ H
    inv_mem := by
      intro a ha
      -- We proved e ∈ H above. Let's retrieve it locally.
      obtain ⟨x, hx⟩ := h_nonempty
      have he : e ∈ H := by 
        rw [←mul_right_inv x]
        apply h_one_step x x hx hx
      -- Let a = e, b = a. Then e * a⁻¹ = a⁻¹ ∈ H
      have := h_one_step e a he ha
      rwa [one_mul] at this

    -- 3. Prove Multiplication: a * b ∈ H
    mul_mem := by
      intro a b ha hb
      -- We need to prove a * b ∈ H.
      -- From step 2 logic, we know b⁻¹ ∈ H.
      have hb_inv : b⁻¹ ∈ H := by
         obtain ⟨x, hx⟩ := h_nonempty
         have he : e ∈ H := by rw [←mul_right_inv x]; exact h_one_step x x hx hx
         rw [←one_mul (b⁻¹)]
         exact h_one_step e b he hb
      
      -- Apply the one-step condition to a and b⁻¹:
      -- a * (b⁻¹)⁻¹ ∈ H
      have := h_one_step a (b⁻¹) ha hb_inv
      
      -- We need to show (b⁻¹)⁻¹ = b.
      -- Proof: b⁻¹ * (b⁻¹)⁻¹ = e = b⁻¹ * b. By cancellation, (b⁻¹)⁻¹ = b.
      have inv_inv : (b⁻¹)⁻¹ = b := by
        apply mul_left_cancel (b⁻¹)
        rw [mul_right_inv, mul_left_inv]
        
      rwa [inv_inv] at this
  }

end Group
end AbstractAlgebra