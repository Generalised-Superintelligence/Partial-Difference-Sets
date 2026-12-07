import PartialDifferenceSets.Constructions

/-!
# The two groups `ℤ/91 ⋊ ℤ/3` are not isomorphic

In `G273a` (`f = 16`) the element `t = z` satisfies `t x t⁻¹ = x²` for `x` of order 7 and
`t y t⁻¹ = y³` for `y` of order 13, since `16 ≡ 2 (mod 7)` and `16 ≡ 3 (mod 13)`. No element of
`G273b` (`f = 9`) acts in this way, since `9 ≡ 2 (mod 7)` but `9 ≢ 3 (mod 13)` and `9² ≢ 2 (mod 7)`.
The property is stated with products only, so an isomorphism would carry it from one group to the
other.
-/

namespace PartialDifferenceSets

open Semidirect

namespace Semidirect

variable (G : Semidirect)

/-- `x^k`. -/
def pow (x : Nat × Nat) : Nat → Nat × Nat
  | 0 => one
  | k + 1 => G.mul (pow x k) x

/-- `G` has elements `x ≠ e` with `x⁷ = e`, `y ≠ e` with `y¹³ = e`, and `t` with `t x = x² t` and
`t y = y³ t`. -/
def Config : Prop :=
  ∃ t x y, G.Elem t ∧ G.Elem x ∧ G.Elem y ∧ x ≠ one ∧ G.pow x 7 = one ∧ y ≠ one ∧
    G.pow y 13 = one ∧ G.mul t x = G.mul (G.mul x x) t ∧ G.mul t y = G.mul (G.mul (G.mul y y) y) t

/-- The elements of `G`, by index. -/
def elems : List (Nat × Nat) := (List.range (G.n * G.m)).map G.elt

/-- The search for `Config`: `x` first, then `t`, then `y`. -/
def configB : Bool :=
  G.elems.any fun x => decide (x ≠ one ∧ G.pow x 7 = one) &&
    G.elems.any fun t => decide (G.mul t x = G.mul (G.mul x x) t) &&
      G.elems.any fun y => decide (y ≠ one ∧ G.pow y 13 = one ∧
        G.mul t y = G.mul (G.mul (G.mul y y) y) t)

variable {G}

theorem mem_elems {x : Nat × Nat} (hx : G.Elem x) : x ∈ G.elems :=
  List.mem_map.mpr ⟨G.idx x, List.mem_range.mpr (idx_lt hx), elt_idx hx⟩

theorem configB_of (h : G.Config) : G.configB = true := by
  obtain ⟨t, x, y, ht, hx, hy, hx1, hx7, hy1, hy13, htx, hty⟩ := h
  simp only [configB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨x, mem_elems hx, ⟨hx1, hx7⟩, t, mem_elems ht, htx, y, mem_elems hy, hy1, hy13, hty⟩

theorem pow_elem (hG : G.IsGroup) (x : Nat × Nat) (k : Nat) : G.Elem (G.pow x k) := by
  cases k with
  | zero => exact one_elem hG
  | succ k => exact mul_elem hG _ _

end Semidirect

/-- `φ` is an isomorphism from `G` onto `H`. -/
structure IsIso (G H : Semidirect) (φ : Nat × Nat → Nat × Nat) : Prop where
  elem : ∀ x, G.Elem x → H.Elem (φ x)
  map_mul : ∀ x y, G.Elem x → G.Elem y → φ (G.mul x y) = H.mul (φ x) (φ y)
  inj : ∀ x y, G.Elem x → G.Elem y → φ x = φ y → x = y
  surj : ∀ y, H.Elem y → ∃ x, G.Elem x ∧ φ x = y

/-- In a group, `a a = a` forces `a = e`. -/
theorem eq_one_of_mul_self {H : Semidirect} (hH : H.IsGroup) {a : Nat × Nat} (ha : H.Elem a)
    (h : H.mul a a = a) : a = one := by
  have := mul_assoc hH (H.inv a) a a
  rw [h, inv_mul hH ha, one_mul ha] at this
  exact this

theorem IsIso.map_one {G H : Semidirect} (hG : G.IsGroup) (hH : H.IsGroup)
    {φ : Nat × Nat → Nat × Nat} (hφ : IsIso G H φ) : φ one = one := by
  apply eq_one_of_mul_self hH (hφ.elem _ (one_elem hG))
  rw [← hφ.map_mul _ _ (one_elem hG) (one_elem hG), one_mul (one_elem hG)]

theorem IsIso.map_pow {G H : Semidirect} (hG : G.IsGroup) (hH : H.IsGroup)
    {φ : Nat × Nat → Nat × Nat} (hφ : IsIso G H φ) {x : Nat × Nat} (hx : G.Elem x) (k : Nat) :
    φ (G.pow x k) = H.pow (φ x) k := by
  induction k with
  | zero => exact hφ.map_one hG hH
  | succ k ih => rw [Semidirect.pow, hφ.map_mul _ _ (pow_elem hG x k) hx, ih]; rfl

/-- An isomorphism carries `Config` from `G` to `H`. -/
theorem IsIso.config {G H : Semidirect} (hG : G.IsGroup) (hH : H.IsGroup)
    {φ : Nat × Nat → Nat × Nat} (hφ : IsIso G H φ) (h : G.Config) : H.Config := by
  obtain ⟨t, x, y, ht, hx, hy, hx1, hx7, hy1, hy13, htx, hty⟩ := h
  have hne : ∀ w, G.Elem w → w ≠ one → φ w ≠ one := fun w hw hw1 e =>
    hw1 (hφ.inj _ _ hw (one_elem hG) (e.trans (hφ.map_one hG hH).symm))
  have m := hφ.map_mul
  refine ⟨φ t, φ x, φ y, hφ.elem _ ht, hφ.elem _ hx, hφ.elem _ hy, hne x hx hx1, ?_,
    hne y hy hy1, ?_, ?_, ?_⟩
  · rw [← hφ.map_pow hG hH hx, hx7, hφ.map_one hG hH]
  · rw [← hφ.map_pow hG hH hy, hy13, hφ.map_one hG hH]
  · rw [← m _ _ ht hx, htx, m _ _ (mul_elem hG _ _) ht, m _ _ hx hx]
  · rw [← m _ _ ht hy, hty, m _ _ (mul_elem hG _ _) ht, m _ _ (mul_elem hG _ _) hy, m _ _ hy hy]

theorem G273a_config : G273a.Config :=
  ⟨(0, 1), (13, 0), (7, 0), by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

theorem G273b_not_config : ¬ G273b.Config := fun h => by
  have := configB_of h
  revert this
  decide +kernel

/-- **The two groups are different.** `ℤ/91 ⋊ ℤ/3` with `f = 16` and with `f = 9` are not
isomorphic. -/
theorem G273_not_isomorphic : ¬ ∃ φ, IsIso G273a G273b φ := fun ⟨_, hφ⟩ =>
  G273b_not_config (hφ.config G273a_group G273b_group G273a_config)

end PartialDifferenceSets
