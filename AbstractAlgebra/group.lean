import Mathlib.Data.Int.Basic
import Mathlib.Tactic

-- Group definition
class MyGroup (G : Type) where
  -- Binary operation
  op : G → G → G

  -- Associative
  op_assoc : ∀ a b c : G, op (op a b) c = op a (op b c)

  -- Identity
  e : G
  op_identity : ∀ a : G, op a e = a ∧ op e a = a
  -- Inverse
  inv : G → G
  op_inverse : ∀ a : G, op a (inv a) = e ∧ op (inv a) a = e

infixl:70 "⋆" => MyGroup.op
-- Example (a): (Z, +) is a group
instance : MyGroup Int where
  op := Int.add
  op_assoc := Int.add_assoc

  e := 0
  -- Prove：a + 0 = a ∧ 0 + a = a
  op_identity := by
    intro a
    constructor
    · apply Int.add_zero
    · apply Int.zero_add

  inv := Int.neg
  -- Prove: a + (-a) = 0 ∧ (-a) + a = 0
  op_inverse := by
    intro a
    constructor
    · apply Int.add_right_neg
    · apply Int.add_left_neg

-- (Z, -) is not a group, associativity fails
example : ∃ a b c : Int, (a - b) - c ≠ a - (b - c) := by
  use 1, 1, 1
  -- left = -1，right = 1
  norm_num

-- (Z, *) is not a group, inverse fails
theorem int_mult_not_group : ¬ (∀ a : Int, ∃ b : Int, a * b = 1) := by
  intro h
  specialize h 2
  rcases h with ⟨b, hb⟩
  have : (2 : ℤ) ∣ (2 * b) := ⟨b, rfl⟩
  rw [hb] at this
  norm_num at this
