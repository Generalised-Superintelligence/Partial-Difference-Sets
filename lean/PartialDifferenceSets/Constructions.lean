import PartialDifferenceSets.Check
import PartialDifferenceSets.Data

/-!
# The four constructions of GSI-R-0021

Let `H = ⟨z⟩` and let `X` be a set of `t` elements `x^a` of `ℤ/n`. The set `D = X H X⁻¹ - e`
consists of the elements `x^a z^c x^(-b)` with `a, b ∈ X`, other than the `t` identities with
`c = 0` and `a = b`. For the five pairs `(X, f)` of the paper's table it is a regular partial
difference set with parameters `(m n, m t² - t, t² + (m - 2) t - 1, t²)`; this file checks each one
at every element of the group. Each set also equals the set listed in the data file.
-/

namespace PartialDifferenceSets

open Semidirect

/-- `X H X⁻¹ - e`: the products `x^a z^c x^(-b)` for `a, b ∈ X` and `c < m`, without the
identities `c = 0`, `a = b`. -/
def steiner (G : Semidirect) (X : List Nat) : List (Nat × Nat) :=
  (List.range G.m).flatMap fun c => X.flatMap fun a =>
    (X.filter fun b => c != 0 || a != b).map fun b => G.mul (G.mul (a, 0) (0, c)) (G.inv (b, 0))

/-- The action `z x z⁻¹ = x^f` fixes no element of `ℤ/n` other than `0`, nor does any power
`z^c`, `0 < c < m`: `f^c - 1` is a unit modulo `n`. -/
def FixedPointFree (G : Semidirect) : Prop :=
  ∀ c, c < G.m → 0 < c → Nat.gcd (G.f ^ c - 1) G.n = 1

/-- Two lists of elements of `G` contain the same elements. -/
def sameB (G : Semidirect) (L L' : List (Nat × Nat)) : Bool :=
  L.all (fun x => decide (G.Elem x) && (mask (L'.map G.idx)).testBit (G.idx x)) &&
    L'.all (fun x => decide (G.Elem x) && (mask (L.map G.idx)).testBit (G.idx x))

theorem same_of (G : Semidirect) {L L' : List (Nat × Nat)} (h : sameB G L L' = true)
    (x : Nat × Nat) : x ∈ L ↔ x ∈ L' := by
  simp only [sameB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 : ∀ y ∈ L, G.Elem y := fun y hy => (h.1 y hy).1
  have h2 : ∀ y ∈ L', G.Elem y := fun y hy => (h.2 y hy).1
  constructor
  · intro hx
    have := (h.1 x hx).2
    rwa [testBit_mem h2 (h1 x hx), decide_eq_true_eq] at this
  · intro hx
    have := (h.2 x hx).2
    rwa [testBit_mem h1 (h2 x hx), decide_eq_true_eq] at this

/-! ## `(505, 120, 39, 25)` in `ℤ/101 ⋊ ℤ/5`, `f = 95`, two classes -/

/-- `ℤ/101 ⋊ ℤ/5` with `z x z⁻¹ = x^95`. -/
def G505 : Semidirect := ⟨101, 5, 95⟩

theorem G505_group : G505.IsGroup := ⟨by decide, by decide, by decide⟩
theorem G505_fpf : FixedPointFree G505 := by unfold FixedPointFree G505; decide

theorem pds505a : IsPDS G505 505 120 39 25 (steiner G505 [0, 1, 3, 25, 40]) :=
  isPDS_of G505_group (by decide +kernel)

theorem pds505b : IsPDS G505 505 120 39 25 (steiner G505 [0, 1, 4, 16, 41]) :=
  isPDS_of G505_group (by decide +kernel)

/-! ## `(755, 174, 53, 36)` in `ℤ/151 ⋊ ℤ/5`, `f = 59` -/

/-- `ℤ/151 ⋊ ℤ/5` with `z x z⁻¹ = x^59`. -/
def G755 : Semidirect := ⟨151, 5, 59⟩

theorem G755_group : G755.IsGroup := ⟨by decide, by decide, by decide⟩
theorem G755_fpf : FixedPointFree G755 := by unfold FixedPointFree G755; decide

theorem pds755 : IsPDS G755 755 174 53 36 (steiner G755 [0, 1, 12, 33, 83, 90]) :=
  isPDS_of G755_group (by decide +kernel)

/-! ## `(273, 102, 41, 36)` in the two groups `ℤ/91 ⋊ ℤ/3`, `f = 16` and `f = 9` -/

/-- `ℤ/91 ⋊ ℤ/3` with `z x z⁻¹ = x^16`. -/
def G273a : Semidirect := ⟨91, 3, 16⟩

/-- `ℤ/91 ⋊ ℤ/3` with `z x z⁻¹ = x^9`. -/
def G273b : Semidirect := ⟨91, 3, 9⟩

theorem G273a_group : G273a.IsGroup := ⟨by decide, by decide, by decide⟩
theorem G273b_group : G273b.IsGroup := ⟨by decide, by decide, by decide⟩
theorem G273a_fpf : FixedPointFree G273a := by unfold FixedPointFree G273a; decide
theorem G273b_fpf : FixedPointFree G273b := by unfold FixedPointFree G273b; decide

theorem pds273a : IsPDS G273a 273 102 41 36 (steiner G273a [0, 1, 3, 7, 25, 38]) :=
  isPDS_of G273a_group (by decide +kernel)

theorem pds273b : IsPDS G273b 273 102 41 36 (steiner G273b [0, 1, 6, 28, 40, 48]) :=
  isPDS_of G273b_group (by decide +kernel)

/-! ## The sets of the data file -/

theorem lists_eq :
    (∀ x, x ∈ steiner G505 [0, 1, 3, 25, 40] ↔ x ∈ list505a) ∧
    (∀ x, x ∈ steiner G505 [0, 1, 4, 16, 41] ↔ x ∈ list505b) ∧
    (∀ x, x ∈ steiner G755 [0, 1, 12, 33, 83, 90] ↔ x ∈ list755) ∧
    (∀ x, x ∈ steiner G273a [0, 1, 3, 7, 25, 38] ↔ x ∈ list273a) ∧
    (∀ x, x ∈ steiner G273b [0, 1, 6, 28, 40, 48] ↔ x ∈ list273b) :=
  ⟨same_of G505 (by decide +kernel), same_of G505 (by decide +kernel),
    same_of G755 (by decide +kernel), same_of G273a (by decide +kernel),
    same_of G273b (by decide +kernel)⟩

end PartialDifferenceSets
