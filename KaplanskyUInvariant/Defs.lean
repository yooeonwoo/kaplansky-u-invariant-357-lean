module

/- The definitions and theorem statements are copyright 2026 The Formal Conjectures
Authors, licensed under the Apache License, Version 2.0. -/

public import KaplanskyUInvariant.Main

@[expose] public section

namespace QuadraticForm

variable (F : Type*) [Field F]

/-- The set of `n` such that there is a nondegenerate anisotropic quadratic form on `Fin n → F`.
Its greatest element, when it exists, is the $u$-invariant of `F`; the set is not bounded above
exactly when the $u$-invariant of `F` is infinite. -/
def anisotropicDims : Set ℕ :=
  {n | ∃ Q : QuadraticForm F (Fin n → F), Q.Anisotropic ∧ Q.Nondegenerate}

end QuadraticForm

namespace KaplanskyUInvariant

open QuadraticForm

/-- `IsUInvariant n` means that some field of characteristic not `2` has $u$-invariant $n$, i.e.
$n$ is the largest dimension of an anisotropic quadratic form over that field.

The field is taken in `Type` (universe $0$), which loses nothing. A quadratic form in $m$
variables is given by finitely many coefficients, so for fixed $n$ the property "characteristic
not $2$ and $u$-invariant $n$" is one first-order sentence in the language of rings: $1 + 1 \ne 0$,
some form in $n$ variables is anisotropic, and every form in $n + 1$ variables is isotropic (then
so is every form in more variables). By the downward Löwenheim–Skolem theorem, a field with this
property in any universe has a countable elementary subfield, which has the same property and is
isomorphic to a field in `Type`. Conversely, `ULift` moves a field in `Type` to any universe. -/
def IsUInvariant (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NeZero (2 : F)), IsGreatest (anisotropicDims F) n

open KaplanskyUInvariant.Algebra in
private theorem exclude {n : ℕ}
    (h : ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Vec F n),
      Aniso a → Above F n → False) : ¬ IsUInvariant n := by
  rintro ⟨F, instF, instTwo, hg⟩
  obtain ⟨Q, hQ, _⟩ := hg.1
  obtain ⟨a, ⟨e⟩⟩ := diagonalize Q (n := n) (by simp)
  apply h F a
  · intro v hv
    apply e.symm.toLinearEquiv.map_eq_zero_iff.mp
    apply hQ
    change Q (e.symm v) = 0
    rw [e.symm.map_app, diag_apply, hv]
  · intro m hm b hb
    have hB : (Diag b).Anisotropic := fun x hx ↦ hb x ((diag_apply b x).symm.trans hx)
    exact (Nat.not_le_of_lt hm) (hg.2 ⟨Diag b, hB, nondeg_of_aniso hB⟩)

theorem u_invariant_values.variants.not_three : ¬ IsUInvariant 3 := by
  exact exclude fun _ _ _ ↦ Algebra.exclude_three

theorem u_invariant_values.variants.not_five : ¬ IsUInvariant 5 := by
  exact exclude fun _ _ _ ↦ Algebra.exclude_five

theorem u_invariant_values.variants.not_seven : ¬ IsUInvariant 7 := by
  exact exclude fun _ _ _ ↦ Algebra.exclude_seven

end KaplanskyUInvariant
