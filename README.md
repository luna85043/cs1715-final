# CS1715 Final Project: Group Theory

Github link: https://github.com/luna85043/cs1715-final

This project formalizes basic group theory from first principles, without using any Mathlib group theory. I followed Chapter 2 of *Silverman - Abstract Algebra: An Integrated Approach*. This project defines groups, order, subgroups, and cosets, and provides several examples and theorems for each. It also includes a partial proof of Lagrange's theorem, which I didn't have time to finish.

## Groups

I defined a group using a type, binary operation, identity element, inverse function, and the typical group axioms.
```lean
structure Group (T : Type) where
  op : T -> T -> T
  one : T
  inv : T -> T
  hassoc : ...
  hident : ...
  hinv : ...
```
I also proved that the identity and inverses are unique, and a few other basic properties.

A fundamental difference between my Lean implementation and the textbook is that typically we define a group using a set, whereas in Lean I defined it using a type. As far as I can tell, this is equivalent—Lean types seem to have all the properties we would expect from a set, such as subsets (subtypes), cardinality, etc.

I originally considered defining groups without the `one` and `inv` fields, only the property that such elements exist (this is closer to the textbook's definition). But this made later proofs difficult, because whenever I wanted the inverse of some element, I needed to extract the witness out of the existence statement and then combine it with my proof that inverses are unique. I found it much easier to include a "canonical" identity/inverse function in the definition, and prove separately that every identity/inverse is equal to the canonical one.

For most group properties, I proved them using long `calc` chains invoking the group axioms. While somewhat tedious, this method follows the textbook proofs pretty closely.

## Exponentiation and Order
I defined exponentiation using standard recursion: for any `g ∈ G`, `g^0 = 1` and `g^e = g^(e-1)·g` for any `e : ℕ+`.

Interestingly, defining `g^e = g^(e-1)·g` led to easier proofs than `g^e = g·g^(e-1)` (which was my original definition), even though they're equivalent due to associativity. This is because the group operation isn't necessarily commutative. My proof of `pow_add` (`g^(a + b) = g^a + g^b`) needed the first definition, so with the second definition I would've needed to additionally prove that powers of the same element commute.

To define the order of a group, I get the universal set of the group's type (`@Set.univ T`), and then use `Set.ncard`. Mathlib seems to have multiple notions of the cardinality of a type: there's also `Set.encard`, `Nat.card`, `Fintype.card`, etc., but for finite types they're all basically equivalent. I chose `Set.ncard` because it was more convenient later when working with cosets (which I define using Lean sets) and Lagrange's theorem.

To define the order of an element, I used `PNat.find`, which takes in a proof that there exists some `e : ℕ+` satisfying `g^e = 1`, then returns the smallest `o : ℕ+` satisfying the same predicate `g^o = 1`. I needed to `open classical` to define this, because the existence of an `e : ℕ+` such that `g^e = 1` is undecidable.

I then proved a more difficult theorem that if `g^e = 1` then the order of `g` divides `e`. 
```lean
theorem order_divides_exp {T} (G : Group T) (g : T)
  (e : ℕ+) (epow : G.pow g e = G.one)
  : ∃ o, order_elem G g = some o ∧ o ∣ e
```
The main idea was the same as the textbook's proof: divide `e = o * q + r`, then we can show that `r = 0`. The most difficult part was the amount of converting between `ℕ+` and `ℕ`—both exponents `o` and `e` are positive integers, but Lean's division and remainder are defined differently in `ℕ+`, so I needed to make sure to divide in `ℕ` then cast back to `ℕ+`. This, combined with the `PNat.find` API, allowed me to prove `r = 0`.

## Subgroups
I define subgroups as a group on some subtype, with the additional constraints that the subgroup inherits the same operation, identity, and inverses as its parent group. Lean provides the `structure Subgroup extends Group` syntax, so that all theorems I prove for groups can automatically be applied to subgroups.

## Cosets and Lagrange's Theorem
I define a coset as a Lean set, using the exact textbook definition.
```lean
def Group.coset {T p} (G : Group T) (g : T) (_ : @Subgroup T p G) :=
  {G.op g h | h : Subtype p}
```
The textbook then proves Lagrange's theorem using the following three properties: Given a finite group `G` with subgroup `H`,
1. Every element is in some coset of H
2. Every coset of H has the same number of elements.
3. Two cosets of H are either equal or disjoint.

Unfortunately, I wasn't able to finish the proof of property (3) or Lagrange's theorem. The approach involves a union of all the cosets, and a long summation, and I had trouble specifying those in Lean.
