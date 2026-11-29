module

public import KaplanskyUInvariant.Diagonal
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic

@[expose] public section

namespace KaplanskyUInvariant.Algebra

open QuadraticMap

variable {F M N : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N]

theorem equivalent_anisotropic {Q : QuadraticForm F M} {P : QuadraticForm F N}
    (e : Q.IsometryEquiv P) : Q.Anisotropic ↔ P.Anisotropic := by
  constructor
  · intro h x hx
    exact e.symm.toLinearEquiv.map_eq_zero_iff.mp (h _ (by simpa using hx))
  · intro h x hx
    exact e.toLinearEquiv.map_eq_zero_iff.mp (h _ (by simpa using hx))

theorem equivalent_represents {Q : QuadraticForm F M} {P : QuadraticForm F N}
    (e : Q.IsometryEquiv P) (c : F) :
    (∃ x ≠ 0, Q x = c) ↔ ∃ y ≠ 0, P y = c := by
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨e x, fun he ↦ hx (e.toLinearEquiv.map_eq_zero_iff.mp he), (e.map_app x).trans h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨e.symm y, fun he ↦ hy (e.symm.toLinearEquiv.map_eq_zero_iff.mp he),
      (e.symm.map_app y).trans h⟩

private theorem norm_sub (Q : QuadraticForm F M) (x y : M) :
    Q (x-y) = Q x + Q y - polar Q x y := by
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg, polar_neg_right]
  abel

private theorem reflect_difference (Q : QuadraticForm F M) {x y : M}
    (he : Q x = Q y) (hn : Q (x-y) ≠ 0) : ∃ e : Q.IsometryEquiv Q, e x = y := by
  let u := x-y
  let f := (Q u)⁻¹ • Q.polarBilin u
  have hu : Q u ≠ 0 := hn
  have hf (z) : f z = (Q u)⁻¹ * polar Q u z := rfl
  have hfu : f u = 2 := by
    rw [hf, polar_self, nsmul_eq_mul]
    push_cast
    field_simp
  let e := Module.reflection hfu
  have hh (z) : Q (e z) = Q z := by
    rw [show e z = z - f z • u from Module.reflection_apply z hfu, norm_sub,
      Q.map_smul, polar_smul_right, polar_comm Q z u, hf]
    simp only [smul_eq_mul]
    field_simp [hu]
    ring
  refine ⟨⟨e, hh⟩, ?_⟩
  change e x = y
  rw [show e x = x-f x • u from Module.reflection_apply x hfu]
  have hp : polar Q u x = Q u := by
    dsimp [u]
    rw [polar_sub_left, polar_self, norm_sub, polar_comm Q y x, he, nsmul_eq_mul]
    push_cast
    ring
  rw [hf, hp, inv_mul_cancel₀ hu, one_smul]
  dsimp [u]
  abel

theorem transitive_on_value [NeZero (2 : F)] (Q : QuadraticForm F M) {x y : M}
    (he : Q x = Q y) (hn : Q x ≠ 0) : ∃ e : Q.IsometryEquiv Q, e x = y := by
  by_cases hd : Q (x-y) ≠ 0
  · exact reflect_difference Q he hd
  · have hplus : Q (x - -y) ≠ 0 := by
      intro hz
      have hd' := not_ne_iff.mp hd
      rw [norm_sub] at hd'
      rw [sub_neg_eq_add, QuadraticMap.map_add Q] at hz
      have h4 : (2:F)*2*Q x = 0 := by linear_combination (norm := ring) hd' + hz + 2*he
      exact (mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) hn) h4
    obtain ⟨e, h⟩ := reflect_difference Q (he.trans (Q.map_neg y).symm) hplus
    let g : Q.IsometryEquiv Q := ⟨LinearEquiv.neg F, Q.map_neg⟩
    exact ⟨e.trans g, by change -(e x) = y; rw [h, neg_neg]⟩

def line (c : F) : QuadraticForm F F := c • QuadraticMap.sq

@[simp] theorem line_apply (c x : F) : line c x = c * (x*x) := rfl

private theorem fixed_line_fst {c : F} (hc : c ≠ 0) [NeZero (2 : F)]
    {Q : QuadraticForm F M} {P : QuadraticForm F N}
    (e : ((line c).prod Q).IsometryEquiv ((line c).prod P))
    (he : e (1,0) = (1,0)) (x : M) : (e (0,x)).1 = 0 := by
  have h := e.map_app ((1,0) + (0,x))
  rw [map_add, he] at h
  have h' := e.map_app (0,x)
  simp [prod_apply, line_apply] at h h'
  apply (mul_eq_zero.mp (show (2*c)*(e (0,x)).1 = 0 by linear_combination h - h')).resolve_left
  exact mul_ne_zero two_ne_zero hc

/-- Cancellation of a common nonsingular line in an orthogonal sum. -/
theorem cancel_line [NeZero (2 : F)] {c : F} (hc : c ≠ 0)
    {Q : QuadraticForm F M} {P : QuadraticForm F N}
    (he : ((line c).prod Q).Equivalent ((line c).prod P)) : Q.Equivalent P := by
  obtain ⟨e⟩ := he
  obtain ⟨g,hg⟩ := transitive_on_value ((line c).prod P) (x := e (1,0)) (y := (1,0))
    (by simp) (by simpa using hc)
  let j := e.trans g
  have hj : j (1,0) = (1,0) := hg
  have hj' : j.symm (1,0) = (1,0) := j.symm_apply_eq.mpr hj.symm
  let f := (LinearMap.snd F F N).comp (j.toLinearEquiv.toLinearMap.comp (LinearMap.inr F F M))
  let k := (LinearMap.snd F F M).comp (j.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr F F N))
  have hf (x : M) : (0,f x) = j (0,x) := Prod.ext (fixed_line_fst hc j hj x).symm rfl
  have hk (y : N) : (0,k y) = j.symm (0,y) := Prod.ext (fixed_line_fst hc j.symm hj' y).symm rfl
  let iso : M ≃ₗ[F] N := LinearEquiv.ofLinearMap f k
    (by ext y; change (j (0,k y)).2 = y; rw [hk, j.apply_symm_apply])
    (by ext x; change (j.symm (0,f x)).2 = x; rw [hf, j.symm_apply_apply])
  refine ⟨⟨iso, fun x ↦ ?_⟩⟩
  have H := j.map_app (0,x)
  rw [← hf] at H
  simpa [iso] using H

end KaplanskyUInvariant.Algebra
