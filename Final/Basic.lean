import Mathlib
set_option linter.style.header false

namespace Final

-- def permutation on set X = bijection from X to X
-- a couple examples
-- def 2.6 group = set G and axioms
#check Group
structure Group (T : Type) where
  op : T -> T -> T
  one : T
  assoc (a b c : T) : op (op a b) c = op a (op b c)
  ident (g : T) : op one g = g ∧ op g one = g
  inv (g : T) : ∃ g' : T, op g g' = one ∧ op g' g = one

-- (ℤ, +)
def ints : Group ℤ :=
{ op := Int.add
  one := 0
  assoc := Int.add_assoc
  ident := by aesop
  inv := by intro g; apply Exists.intro (-g); aesop }

-- prop 2.9 - unique identity, unique inverses, inverse, double inverse
theorem unique_identity {T} (G : Group T) (one : T)
  (ident : ∀ g : T, G.op one g = g ∧ G.op g one = g)
: one = G.one := by
  let ident_one := ident G.one
  let G_ident := G.ident one
  exact Eq.trans (Eq.symm G_ident.right) ident_one.left

theorem unique_inverses {T} (G : Group T) (g h1 h2 : T)
  (h1_inv : G.op h1 g = G.one ∧ G.op g h1 = G.one)
  (h2_inv : G.op h2 g = G.one ∧ G.op g h2 = G.one)
  : h1 = h2 := by
  calc h1
  _ = G.op h1 G.one := G.ident h1 |> And.right |> .symm
  _ = G.op h1 (G.op g h2) := by rw [h2_inv.right]
  _ = G.op (G.op h1 g) h2 := G.assoc h1 g h2 |> .symm
  _ = G.op G.one h2 := by rw [h1_inv.left]
  _ = h2 := G.ident h2 |> And.left
-- haven't done parts c and d

-- prop 2.10 - cancellation rule
theorem left_cancel {T} (G : Group T) (g h k : T) :
  G.op g h = G.op g k -> h = k := by
  intro heq
  apply Exists.elim <| G.inv g
  intro g' g'inv
  calc h
  _ = G.op G.one h := G.ident h |> And.left |> symm
  _ = G.op (G.op g' g) h := by rw [g'inv.right]
  _ = G.op g' (G.op g h) := G.assoc _ _ _
  _ = G.op g' (G.op g k) := by rw [heq]
  _ = G.op (G.op g' g) k := G.assoc _ _ _ |> symm
  _ = G.op G.one k := by rw [g'inv.right]
  _ = k := G.ident k |> And.left

theorem right_cancel {T} (G : Group T) (g h k : T) :
  G.op h g = G.op k g -> h = k := by
  intro heq
  apply Exists.elim <| G.inv g
  intro g' g'inv
  calc h
  _ = G.op h G.one := G.ident h |> And.right |> symm
  _ = G.op h (G.op g g') := by rw [g'inv.left]
  _ = G.op (G.op h g) g' := G.assoc _ _ _ |> symm
  _ = G.op (G.op k g) g' := by rw [heq]
  _ = G.op k (G.op g g') := G.assoc _ _ _
  _ = G.op k G.one := by rw [g'inv.left]
  _ = k := G.ident k |> And.right

-- def order and exponent notation
-- can also try Fintype.card and looking at https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coset/Card.html
noncomputable def order_group {T} (_ : Group T) := Nat.card T

def pow {T} (G : Group T) (g : T) (n : ℕ) :=
  match n with
  | 0 => G.one
  | n + 1 => G.op g <| pow G g n
#eval pow ints 1 3

theorem pow_mul {T} (G : Group T) (g : T) (a b) :
  pow G g (a * b) = pow G (pow G g a) b := by
  sorry
theorem pow_add {T} (G : Group T) (g : T) (a b) :
  pow G g (a + b) = G.op (pow G g a) (pow G g b) := by
  sorry

theorem pow_one {T} (G : Group T) (n) : pow G G.one n = G.one := by
  cases n with
  | zero => rfl
  | succ m =>
    calc pow G G.one (m + 1)
    _ = G.op (pow G G.one m) (pow G G.one 1) := by rw [pow_add]
    _ = G.op (pow G G.one m) G.one := by
      have h : pow G G.one 1 = G.one := by
        unfold pow
        rw [pow_one G 0]
        exact G.ident G.one |> And.left
      rw [h]
    _ = pow G G.one m := G.ident (pow G G.one m) |> And.right
    _ = G.one := pow_one G m


-- can't figure out decidability stuff
-- both ∃ n, ... and ... aren't decidable
-- and idk how to like branch on whether ∃ n, ... is true
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Find.html#Nat.find

open Classical in
noncomputable def order_elem {T} (G : Group T) (g : T) :=
  -- have _ : DecidablePred (fun n => pow G g n = G.one) := by sorry
  if h : ∃ n, pow G g n = G.one then
    Option.some <| Nat.find h
  else
    Option.none

-- prop 2.13 - order divides exponent
-- https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Dvd.dvd
theorem order_divides_exp {T} (G : Group T) (g : T)
  (e : ℕ) (epow : pow G g e = G.one)
  : ∃ o, order_elem G g = some o ∧ o ∣ e := by
  have e_exists : ∃ e, pow G g e = G.one := Exists.intro e epow
  classical let o := Nat.find e_exists
  apply Exists.intro o
  apply And.intro
  · unfold order_elem
    split_ifs
    rw [Option.some.injEq]
  · unfold o
    let q := e / o
    let r := e % o
    have e_div_o : e = o * q + r := by simp [q, r, Nat.div_add_mod]
    have rpow : G.one = pow G g r :=
      calc G.one
      _ = pow G g e := by rw [epow]
      _ = pow G g (o * q + r) := by rw [e_div_o]
      _ = G.op (pow G g (o * q)) (pow G g r) := by rw [pow_add]
      _ = G.op (pow G (pow G g o) q) (pow G g r) := by rw [pow_mul]
      _ = G.op (pow G G.one q) (pow G g r) := by classical rw [Nat.find_spec e_exists]
      _ = G.op G.one (pow G g r) := by rw [pow_one]
      _ = pow G g r := And.left <| G.ident <| pow G g r
    have _ : r < o := by apply Nat.mod_lt -- needs proof o > 0
    have _ : r = 0 := by sorry


-- 2.3 a bunch of examples of groups
-- cyclic groups

-- 2.4 groups homs
-- prop 2.25 - identity and inverse under hom
-- def isom
-- remark 2.32 - some properties under isom

-- 2.5 subgroups, cosets, lagrange
-- define subgroups using lean subtypes?
-- a bunch of examples of subgroups
-- prop 2.44 - kernel - subgroup and injective
-- define cosets using lean sets?
structure coset {T} (G : Group T) (H : Subgroup G) (g : Elem G) where
  -- subtype?? like subtype of T that satisfies ∃ h ∈ G, gh
  -- it looks like mathlib doesn't even define a coset type,
  -- it just defines functions that take in a g and an H
  -- https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coset/Basic.html#Cosets
-- prop 2.47 - nice properties of cosets
-- thm 2.48 - lagrange
theorem lagrange {T} (G : FiniteGroup T) (H : Subgroup G) : Cardinality G = (Cardinality H) * (number of cosets) := by
  sorry
-- then some corollaries of lagrange

end Final
