import Mathlib
set_option linter.style.header false

namespace Final

/- Section 1
Definition of a group, example and basic propositions
-/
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
#eval ints.op 1 2 -- 1 + 2 = 3
#eval ints.op (ints.inv (ints.op 3 5)) ints.one -- -(3 + 5) + 0 = -8

theorem unique_identity {T} (G : Group T) (one : T)
  (hident : ∀ g : T, G.op one g = g ∧ G.op g one = g)
  : one = G.one := by
  let hident_one := hident G.one
  let G_ident := G.hident one
  exact Eq.trans (Eq.symm G_ident.right) hident_one.left

theorem unique_inverses {T} (G : Group T) (g h : T)
  (hinv : G.op h g = G.one ∧ G.op g h = G.one)
  : h = G.inv g := by
  calc h
  _ = G.op h G.one := G.hident h |> And.right |> .symm
  _ = G.op h (G.op g (G.inv g)) := by rw [(G.hinv g).left]
  _ = G.op (G.op h g) (G.inv g) := G.hassoc h g (G.inv g) |> .symm
  _ = G.op G.one (G.inv g) := by rw [hinv.left]
  _ = (G.inv g) := G.hident (G.inv g) |> And.left

theorem double_inverse {T} (G : Group T) (g : T) :
  G.inv (G.inv g) = g :=
  unique_inverses G (G.inv g) g (G.hinv g) |> .symm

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

/- Section 2
Exponentiation and order
-/
def Group.pow {T} (G : Group T) (g : T) (n : ℕ) :=
  match n with
  | 0 => G.one
  | n + 1 => G.op (G.pow g n) g
#eval ints.pow 1 3 -- 3
#eval ints.pow (ints.inv 1) 3 -- -3

theorem pow_add {T} (G : Group T) (g : T) (a b) :
  G.pow g (a + b) = G.op (G.pow g a) (G.pow g b) := by
  cases b with
  | zero => simp [Group.pow, G.hident]
  | succ b =>
    symm
    calc _
    _ = G.op (G.op (G.pow g a) (G.pow g b)) g := by
      simp [Group.pow, G.hassoc]
    _ = G.op (G.pow g (a + b)) g := by
      simp [pow_add G g a b]
    _ = G.pow g ((a + b) + 1) := by
      simp [Group.pow]

theorem pow_mul {T} (G : Group T) (g : T) (a b) :
  G.pow g (a * b) = G.pow (G.pow g a) b := by
  cases b with
  | zero => rfl
  | succ n =>
    calc G.pow g (a * (n + 1))
    _ = G.pow g ((a * n) + a) := by aesop
    _ = G.op (G.pow g (a * n)) (G.pow g a) := pow_add _ _ _ _
    _ = G.op (G.pow (G.pow g a) n) (G.pow g a) := by rw [pow_mul]
    _ = G.op (G.pow (G.pow g a) n) (G.pow (G.pow g a) 1) := by simp [Group.pow, G.hident]
    _ = G.pow (G.pow g a) (n + 1) := by simp [pow_add]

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

noncomputable def order_group {T} (_ : Group T) := Set.ncard <| @Set.univ T

open Classical in
noncomputable def order_elem {T} (G : Group T) (g : T) :=
  if h : ∃ n : ℕ+, G.pow g n = G.one then
    Option.some <| PNat.find h
  else
    Option.none

-- if g^e = 1 then the order of g divides e
theorem order_divides_exp {T} (G : Group T) (g : T)
  (e : ℕ+) (epow : G.pow g e = G.one)
  : ∃ o, order_elem G g = some o ∧ o ∣ e := by
  have e_exists : ∃ e : ℕ+, G.pow g e = G.one := Exists.intro e epow
  classical let o := PNat.find e_exists
  apply Exists.intro o
  apply And.intro
  { unfold order_elem
    split_ifs
    rw [Option.some.injEq] }
  let q : ℕ := e / o
  let r : ℕ := e % o
  have e_div_o : e = o * q + r := by simp [q, r, Nat.div_add_mod]
  have hr0 : r = 0 := by
    by_contra hr0
    let rpos : ℕ+ := ⟨r, by omega⟩
    have e_div_o : e = o * q + rpos := by simp [q, rpos, r, Nat.div_add_mod]
    have rpow : G.one = G.pow g rpos :=
      calc G.one
      _ = G.pow g e := by rw [epow]
      _ = G.pow g (o * q + rpos) := by rw [e_div_o]
      _ = G.op (G.pow g (o * q)) (G.pow g rpos) := by rw [pow_add]
      _ = G.op (G.pow (G.pow g o) q) (G.pow g rpos) := by rw [pow_mul]
      _ = G.op (G.pow G.one q) (G.pow g rpos) := by classical rw [PNat.find_spec e_exists]
      _ = G.op G.one (G.pow g rpos) := by rw [pow_one]
      _ = G.pow g rpos := And.left <| G.hident <| G.pow g rpos
    have r_lt_o : rpos < o := Nat.mod_lt _ o.property
    classical let o_le_r := PNat.find_min' e_exists (m := rpos) (by simp [rpos, rpow])
    classical rw [show PNat.find e_exists = o by rfl] at o_le_r
    exact not_lt.mpr o_le_r r_lt_o
  simp only [hr0, add_zero] at e_div_o
  simp only [PNat.dvd_iff]
  rw [e_div_o]
  exact Nat.dvd_mul_right o q

/- Section 3
Subgroups and examples
-/
structure Subgroup {T} {p : T -> Prop} (G : Group T) extends (Group (Subtype p)) where
  private raw_mk ::
  heq_op : ∀ g h : Subtype p, op g h = G.op g h
  heq_one : one = G.one
  heq_inv : ∀ h : Subtype p, inv h = G.inv h

def Subgroup.mk {T} {p : T -> Prop} (G : Group T)
  (pclosed : ∀ g h : Subtype p, G.op g h |> p)
  (pone : p G.one)
  (pinv : ∀ g : Subtype p, G.inv g |> p)
  : @Subgroup T p G :=
{
  op := fun a b => ⟨G.op a b, pclosed a b⟩
  one := ⟨G.one, pone⟩
  inv := fun g => ⟨G.inv g, pinv g⟩
  hassoc := by intro a b c; simp [G.hassoc a b c]
  hident := by intro g; simp [G.hident g]
  hinv := by intro g; have _ := G.hinv g; aesop
  heq_op := by aesop
  heq_one := rfl
  heq_inv := by aesop
}

def even_ints : Subgroup (p := fun n => n % 2 = 0) ints := Subgroup.mk
  (pclosed := by intro g h; simp [ints]; omega)
  (pone := by rfl)
  (pinv := by
    intro ⟨n, hn⟩
    simp only [EuclideanDomain.mod_eq_zero]
    apply dvd_neg.mpr
    exact Int.dvd_of_emod_eq_zero hn)
#eval even_ints.one -- 0
#eval even_ints.op ⟨2, rfl⟩ ⟨4, rfl⟩ -- 2 + 4 = 6
#check_failure even_ints.op ⟨3, rfl⟩ ⟨4, rfl⟩
#eval even_ints.pow ⟨2, rfl⟩ 4 -- 8
-- even_ints doesn't coerce to a group here for some reason,
-- even though it coerces just fine in even_ints.pow
#check_failure unique_identity even_ints
#check unique_identity even_ints.toGroup

def trivial_subgroup {T} (G : Group T) := Subgroup.mk
  (p := fun g => g = G.one)
  G
  (pclosed := by have := G.hident G.one; aesop)
  (pone := rfl)
  (pinv := by
    have : G.inv G.one = G.one :=
      symm <| unique_inverses G G.one G.one (G.hident G.one)
    aesop)

def entire_subgroup {T} (G : Group T) := Subgroup.mk
  (p := fun g => true)
  G
  (pclosed := by aesop)
  (pone := by rfl)
  (pinv := by aesop)

/- Section 4
Cosets and Lagrange's Theorem
-/
def Group.coset {T p} (G : Group T) (g : T) (_ : @Subgroup T p G) :=
  {G.op g h | h : Subtype p}

def Group.cosets {T p} (G : Group T) (H : @Subgroup T p G) :=
  {G.coset g H | g : T}

example : ints.coset 1 even_ints = {n : ℤ | n % 2 = 1} := by
  ext x
  apply Iff.intro
  · simp [Group.coset, ints]
    omega
  · simp only [Set.mem_ofPred_eq, Group.coset, ints, Int.add_def, Subtype.exists,
    EuclideanDomain.mod_eq_zero, exists_prop]
    intro
    apply Exists.intro (x - 1)
    omega

theorem every_elem_in_coset {T p} (G : Group T) (H : @Subgroup T p G) :
  ∀ g' : T, ∃ g : T, g' ∈ G.coset g H := by
  intro g'
  unfold Group.coset
  apply Exists.intro g'
  simp_all only [Subtype.exists, exists_prop, Set.mem_ofPred_eq]
  apply Exists.intro G.one
  apply And.intro
  · rw [<-H.heq_one]
    exact H.one.property
  · exact (G.hident g').right

theorem cosets_same_size {T p} (G : Group T) (H : @Subgroup T p G) :
  ∀ g : T, Set.ncard (G.coset g H) = Set.ncard (G.coset G.one H) := by
  intro g
  let f := fun h => G.op g h
  symm
  apply Set.BijOn.ncard_eq (f := f)
  unfold Set.BijOn Group.coset
  apply And.intro
  · intro gh hgh
    simp only [Subtype.exists, exists_prop, Set.mem_ofPred_eq, f]
    have := G.hident
    aesop
  apply And.intro
  · intro h1 h1coset h2 h2coset heq
    apply left_cancel G g h1 h2 heq
  · intro gh ghcoset
    simp only [Subtype.exists, exists_prop, Set.mem_image, Set.mem_ofPred_eq, ↓existsAndEq,
      and_true]
    apply Exists.elim ghcoset
    intro h gh_eq
    apply Exists.intro ↑h
    apply And.intro h.property
    simp only [G.hident, f]
    exact gh_eq

theorem cosets_equal_or_disjoint {T p} (G : Group T) (H : @Subgroup T p G)
  (g1 g2 : T) (hfinite : Finite T) :
  (G.coset g1 H) = (G.coset g2 H) ∨ Disjoint (G.coset g1 H) (G.coset g2 H) := by
  by_cases hdisj : Disjoint (G.coset g1 H) (G.coset g2 H)
  · exact Or.inr hdisj
  apply Exists.elim <| Set.not_disjoint_iff.mp hdisj
  unfold Group.coset
  intro g hg
  simp at hg
  apply Exists.elim hg.left
  intro h1 g1h1
  apply Exists.elim hg.right
  intro h2 g2h2
  have ghgh : G.op g1 h1 = G.op g2 h2 :=
    Eq.trans g1h1.right g2h2.right.symm

  apply Or.inl
  simp only [Subtype.exists, exists_prop, Set.ofPred.injEq]
  ext gh
  apply Iff.intro
  · intro h
    apply Exists.elim h
    intro h hh
    apply Exists.intro <| G.op (G.op h2 (G.inv h1)) h
    apply And.intro
    · show p (G.op (G.op h2 (G.inv h1)) h)
      -- true b/c H is closed
      sorry
    · rw [<-hh.right]
      sorry
  · intro h
    apply Exists.elim h
    intro h hh
    rw [<-hh.right]
    suffices ∃ h' : Subtype p, G.op g1 h' = G.op g2 h from by
      simp at this; assumption
    -- opposite inclusion is symmetrical
    sorry

theorem cosets_finite {T p} (G : Group T) (H : @Subgroup T p G) (hfinite : Finite T) :
  Finite (G.cosets H) := by
  let f := fun g => G.coset g H
  have eq_image: f '' Set.univ = G.cosets H := by aesop
  apply Set.Finite.finite_of_encard_le <| @Set.finite_univ T hfinite
  rw [<-eq_image]
  apply Set.encard_image_le f <| @Set.univ T

theorem coset_finite {T p} (G : Group T) (H : @Subgroup T p G) (hfinite : Finite T) :
  ∀ g, G.coset g H |> Finite := by
  intro g
  apply Set.toFinite

theorem lagrange {T p} (hfinite : Finite T) (G : Group T) (H : @Subgroup T p G) :
  order_group G = (order_group H.toGroup) * (Set.ncard (G.cosets H)) := by
  let cosets := @Set.toFinset (Set T) (G.cosets H) <|
    @Fintype.ofFinite _ (cosets_finite G H hfinite)
  rw [show G.cosets H = cosets by aesop]
  have hunion : @Set.univ T = (⋃ c ∈ cosets, c) := by
    have := every_elem_in_coset G H
    ext x
    apply Iff.intro
    · intro
      simp only [Group.cosets, Set.mem_iUnion, exists_prop, cosets]
      apply Exists.intro <| G.coset x H
      apply And.intro
      set_option linter.tacticCheckInstances true in
      · -- simp [Set.mem_ofPred]
        -- G.coset x H ∈ {x | ∃ g, G.coset g H = x}.toFinset
        sorry
      -- · aesop?
      · unfold Group.coset
        simp_all only [Set.mem_univ, Subtype.exists, exists_prop, Set.mem_ofPred_eq]
        apply Exists.intro ↑H.one
        apply And.intro H.one.property
        · simp only [H.heq_one, G.hident]
    · intro a
      simp_all only [Set.mem_toFinset, Set.mem_iUnion, exists_prop, Set.mem_univ, cosets]

  have order_eq_sum : order_group G = cosets.sum (fun gH => gH.ncard) := by
    have := every_elem_in_coset G H
    rw [show order_group G = Set.ncard (@Set.univ T) by rfl]
    -- have h2 := Finset.card_biUnion (show (↑cosets).PairwiseDisjoint id by sorry)
    sorry

  have order_eq_product : order_group G = (G.coset G.one H).ncard * cosets.card := by
    have coset_size_eq: ∀ c ∈ cosets, c.ncard = (G.coset G.one H).ncard := by
      unfold cosets Group.cosets
      have := cosets_same_size G H
      aesop
    have rw_sum := Finset.sum_congr (rfl) (
      show ∀ c ∈ cosets, c.ncard = (G.coset G.one H).ncard by aesop
    )
    rw [rw_sum] at order_eq_sum
    simp only [Finset.sum_const (G.coset G.one H).ncard, smul_eq_mul] at order_eq_sum
    calc _ = _ := order_eq_sum
    _ = _ := Nat.mul_comm _ _

  have coset_size_eq_H : (G.coset G.one H).ncard = order_group H.toGroup := by
    simp only [Group.coset, Subtype.exists, exists_prop, order_group, Set.ncard_univ]
    apply Set.BijOn.ncard_eq (f := id)
    simp [Set.BijOn, Set.MapsTo, Set.SurjOn, G.hident]


  rw [coset_size_eq_H] at order_eq_product

  simp [order_eq_product]

end Final
