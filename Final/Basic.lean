import Mathlib
set_option linter.style.header false

namespace Final

-- def 2.6 group
#check Group
structure Group (T : Type) where
  op : T -> T -> T
  one : T
  inv : T -> T
  hassoc (a b c : T) : op (op a b) c = op a (op b c)
  hident (g : T) : op one g = g ∧ op g one = g
  hinv (g : T) : op g (inv g) = one ∧ op (inv g) g = one

-- (ℤ, +)
def ints : Group ℤ := {
  op := Int.add
  one := 0
  inv := Int.neg
  hassoc := Int.add_assoc
  hident := by aesop
  hinv := by
    intro g
    apply And.intro
    · apply Int.add_right_neg
    · apply Int.add_left_neg
}

-- prop 2.9 - unique identity, unique inverses, inverse of product, double inverse
theorem unique_identity {T} (G : Group T) (one : T)
  (hident : ∀ g : T, G.op one g = g ∧ G.op g one = g)
: one = G.one := by
  let hident_one := hident G.one
  let G_ident := G.hident one
  exact Eq.trans (Eq.symm G_ident.right) hident_one.left

theorem unique_inverses {T} (G : Group T) (g h : T)
  (h_inv : G.op h g = G.one ∧ G.op g h = G.one)
  : h = G.inv g := by
  calc h
  _ = G.op h G.one := G.hident h |> And.right |> .symm
  _ = G.op h (G.op g (G.inv g)) := by rw [(G.hinv g).left]
  _ = G.op (G.op h g) (G.inv g) := G.hassoc h g (G.inv g) |> .symm
  _ = G.op G.one (G.inv g) := by rw [h_inv.left]
  _ = (G.inv g) := G.hident (G.inv g) |> And.left

theorem inv_of_prod {T} (G : Group T) (g h : T) :
  G.inv (G.op g h) = G.op (G.inv h) (G.inv g) :=
  sorry

theorem double_inverse {T} (G : Group T) (g : T) :
  G.inv (G.inv g) = g :=
  unique_inverses G (G.inv g) g (G.hinv g) |> .symm


-- prop 2.10 - cancellation rule
theorem left_cancel {T} (G : Group T) (g h k : T) :
  G.op g h = G.op g k -> h = k := by
  intro heq
  let g' := G.inv g
  calc h
  _ = G.op G.one h := G.hident h |> And.left |> symm
  _ = G.op (G.op g' g) h := by rw [(G.hinv g).right]
  _ = G.op g' (G.op g h) := G.hassoc _ _ _
  _ = G.op g' (G.op g k) := by rw [heq]
  _ = G.op (G.op g' g) k := G.hassoc _ _ _ |> symm
  _ = G.op G.one k := by rw [(G.hinv g).right]
  _ = k := G.hident k |> And.left

theorem right_cancel {T} (G : Group T) (g h k : T) :
  G.op h g = G.op k g -> h = k := by
  intro heq
  let g' := G.inv g
  calc h
  _ = G.op h G.one := G.hident h |> And.right |> symm
  _ = G.op h (G.op g g') := by rw [(G.hinv g).left]
  _ = G.op (G.op h g) g' := G.hassoc _ _ _ |> symm
  _ = G.op (G.op k g) g' := by rw [heq]
  _ = G.op k (G.op g g') := G.hassoc _ _ _
  _ = G.op k G.one := by rw [(G.hinv g).left]
  _ = k := G.hident k |> And.right

-- def order and exponent notation
-- can also try Fintype.card and looking at https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coset/Card.html
noncomputable def order_group {T} (_ : Group T) := Nat.card T

def Group.pow {T} (G : Group T) (g : T) (n : ℕ) :=
  match n with
  | 0 => G.one
  | n + 1 => G.op g <| G.pow g n
#eval ints.pow 1 3
#eval ints.pow (ints.inv 1) 3

theorem pow_mul {T} (G : Group T) (g : T) (a b) :
  G.pow g (a * b) = G.pow (G.pow g a) b := by
  sorry
theorem pow_add {T} (G : Group T) (g : T) (a b) :
  G.pow g (a + b) = G.op (G.pow g a) (G.pow g b) := by
  sorry

theorem pow_one {T} (G : Group T) (n) : G.pow G.one n = G.one := by
  cases n with
  | zero => rfl
  | succ m =>
    calc G.pow G.one (m + 1)
    _ = G.op (G.pow G.one m) (G.pow G.one 1) := by rw [pow_add]
    _ = G.op (G.pow G.one m) G.one := by
      have h : G.pow G.one 1 = G.one := by
        unfold Group.pow
        rw [pow_one G 0]
        exact G.hident G.one |> And.left
      rw [h]
    _ = G.pow G.one m := G.hident (G.pow G.one m) |> And.right
    _ = G.one := pow_one G m


-- can't figure out decidability stuff
-- both ∃ n, ... and ... aren't decidable
-- and idk how to like branch on whether ∃ n, ... is true
-- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Find.html#Nat.find

open Classical in
noncomputable def order_elem {T} (G : Group T) (g : T) :=
  if h : ∃ n, G.pow g n = G.one then
    Option.some <| Nat.find h
  else
    Option.none

-- prop 2.13 - order divides exponent
-- https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Dvd.dvd
theorem order_divides_exp {T} (G : Group T) (g : T)
  (e : ℕ) (epow : G.pow g e = G.one)
  : ∃ o, order_elem G g = some o ∧ o ∣ e := by
  have e_exists : ∃ e, G.pow g e = G.one := Exists.intro e epow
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
    have rpow : G.one = G.pow g r :=
      calc G.one
      _ = G.pow g e := by rw [epow]
      _ = G.pow g (o * q + r) := by rw [e_div_o]
      _ = G.op (G.pow g (o * q)) (G.pow g r) := by rw [pow_add]
      _ = G.op (G.pow (G.pow g o) q) (G.pow g r) := by rw [pow_mul]
      _ = G.op (G.pow G.one q) (G.pow g r) := by classical rw [Nat.find_spec e_exists]
      _ = G.op G.one (G.pow g r) := by rw [pow_one]
      _ = G.pow g r := And.left <| G.hident <| G.pow g r
    have _ : r < o := by apply Nat.mod_lt -- needs proof o > 0
    have _ : r = 0 := by sorry


-- 2.3 a bunch of examples of groups
-- cyclic groups
-- idk how i'm gonna represent dihedral groups
-- symm groups can be just a permutation of 1-n

-- 2.4 groups homs
-- prop 2.25 - identity and inverse under hom
-- def isom
-- remark 2.32 - some properties under isom

-- 2.5 subgroups, cosets, lagrange
-- define subgroups using lean subtypes?

def Subgroup {T} {p : T -> Prop} (_ : Group T) := Group (@Subtype T p)

def Subgroup.mk {T} {p : T -> Prop} (G : Group T)
  (pclosed : ∀ g h : Subtype p, G.op g h |> p)
  (pone : p G.one)
  (pinv : ∀ g : Subtype p, G.inv g |> p)
  : @Subgroup T p G :=
{ op := fun a b => ⟨G.op a b, pclosed a b⟩
  one := ⟨G.one, pone⟩
  inv := fun g => ⟨G.inv g, pinv g⟩
  hassoc := by intro a b c; simp [G.hassoc a b c]
  hident := by intro g; simp [G.hident g]
  hinv := by intro g; have _ := G.hinv g; aesop }

def even_ints : Subgroup (p := fun n => n % 2 = 0) ints := Subgroup.mk
  ints
  (pclosed := by intro g h; simp [ints]; omega)
  (pone := by rfl)
  (pinv := by
    intro ⟨n, hn⟩
    simp only [EuclideanDomain.mod_eq_zero]
    apply dvd_neg.mpr
    exact Int.dvd_of_emod_eq_zero hn)
#eval even_ints.one
#eval even_ints.op ⟨2, by rfl⟩ ⟨4, by rfl⟩
#check_failure even_ints.op ⟨3, by rfl⟩ ⟨4, by rfl⟩
#eval even_ints.pow ⟨2, by rfl⟩ 4

def trivial_subgroup {T} (G : Group T) := Subgroup.mk
  (p := fun g => g = G.one)
  G
  (pclosed := by have _ := G.hident G.one; aesop)
  (pone := by rfl)
  (pinv := by
    have _ : G.inv G.one = G.one := ()
    aesop)

def entire_subgroup {T} (G : Group T) := Subgroup.mk
  (p := fun g => true)
  G
  (pclosed := by aesop)
  (pone := by rfl)
  (pinv := by aesop)

-- idk if i need this
theorem subgroup_one_eq {T p} (G : Group T) (H : @Subgroup T p G) :
  H.one = G.one := by
  have h1 : p G.one := sorry
  have h2 : H.one = ⟨G.one, h1⟩ := by
    apply unique_identity H ⟨G.one, h1⟩ ?_ |> symm
    intro g
    unfold Subgroup at H
    sorry
    -- simp [G.hident g]
    -- let h1 := H.hident g
  sorry


def cyclic_subgroup {T} (G : Group T) (g : T) :
  Subgroup (p := fun h => (∃ n, h = G.pow g n) ∨ (∃ n, h = G.pow (G.inv g) n)) G
  := Subgroup.mk G
    sorry
    sorry
    sorry

-- prop 2.44 - kernel - subgroup and injective

-- for inspiration: https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Coset/Basic.html#Cosets
def Group.coset {T p} (G : Group T) (g : T) (_ : @Subgroup T p G) :=
  {gh : T | ∃ h : Subtype p, gh = G.op g h}

-- this is noncomputable
#check ints.coset 1 even_ints |> Set.ncard
-- TODO: get a finite group example

-- prop 2.47 - nice properties of cosets
theorem every_elem_in_coset {T p} (G : Group T) (H : @Subgroup T p G) :
  ∀ g' : T, ∃ g : T, g' ∈ G.coset g H := by
  intro g'
  unfold Group.coset
  apply Exists.intro g'
  simp_all only [Subtype.exists, exists_prop, Set.mem_ofPred_eq]
  apply Exists.intro G.one
  apply And.intro
  · have h1 : G.one = H.one := ()
    rw [h1]
    apply H.one.property
  · apply (G.hident g').right |> symm

theorem cosets_same_size {T p} (G : Group T) (H : @Subgroup T p G) :
  ∀ g : T, Set.ncard (G.coset g H) = Set.ncard (G.coset G.one H) := by
  intro g
  let f := fun h => G.op g h
  apply Set.BijOn.ncard_eq (f := f)
  unfold Set.BijOn
  sorry

theorem cosets_equal_or_disjoint {T p} (G : Group T) (H : @Subgroup T p G)
  (g1 g2 : T) :
  (G.coset g1 H) = (G.coset g2 H) ∨ Disjoint (G.coset g1 H) (G.coset g2 H) := by
  let g1H := G.coset g1 H
  let g2H := G.coset g2 H
  change g1H = g2H ∨ Disjoint g1H g2H
  by_cases heq : g1H = g2H
  · exact Or.inl heq
  apply Or.inr
  apply Set.disjoint_iff.mpr
  -- want to show g1H ∩ g2H ⊆ ∅


-- thm 2.48 - lagrange
theorem lagrange {T} (G : FiniteGroup T) (H : Subgroup G) : Cardinality G = (order_group H) * (number of cosets) := by
  sorry
-- then some corollaries of lagrange

end Final
