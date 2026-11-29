module

public import KaplanskyUInvariant.Diagonal
import Mathlib.Tactic

@[expose] public section

namespace KaplanskyUInvariant.Algebra

open Finset

variable {F : Type*} [Field F]

def pfister (a b : F) : Vec F 4 := ![1, a, b, a*b]

def quaternionMul (a b : F) (x y : Vec F 4) : Vec F 4 :=
  ![x 0*y 0 - a*x 1*y 1 - b*x 2*y 2 - a*b*x 3*y 3,
    x 0*y 1 + x 1*y 0 + b*x 2*y 3 - b*x 3*y 2,
    x 0*y 2 - a*x 1*y 3 + x 2*y 0 + a*x 3*y 1,
    x 0*y 3 + x 1*y 2 - x 2*y 1 + x 3*y 0]

theorem norm_mul (a b : F) (x y : Vec F 4) :
    value (pfister a b) (quaternionMul a b x y) =
      value (pfister a b) x * value (pfister a b) y := by
  simp [value, pfister, quaternionMul, Fin.sum_univ_four]
  ring

/-- Left multiplication by an element of nonzero norm is a similarity. Its
conjugate gives a left inverse after division by the norm, including for split quaternions. -/
theorem pfister_round (a b : F) {r : F} (hr : r ≠ 0) {w : Vec F 4}
    (hw : value (pfister a b) w = r) :
    (r • Diag (pfister a b)).Equivalent (Diag (pfister a b)) := by
  let f : Vec F 4 →ₗ[F] Vec F 4 := {
    toFun := quaternionMul a b w
    map_add' := by intro x y; ext i; fin_cases i <;> simp [quaternionMul] <;> ring
    map_smul' := by intro c x; ext i; fin_cases i <;> simp [quaternionMul] <;> ring }
  let w' : Vec F 4 := ![w 0, -w 1, -w 2, -w 3]
  have hconj (x : Vec F 4) : quaternionMul a b w' (f x) = r • x := by
    rw [← hw]
    funext i
    fin_cases i <;> simp [w', f, quaternionMul, value, pfister, Fin.sum_univ_four] <;> ring
  have hfi : Function.Injective f := by
    intro x y h
    have he := congrArg (quaternionMul a b w') h
    rw [hconj, hconj] at he
    exact (smul_right_injective _ hr) he
  refine ⟨⟨LinearEquiv.ofInjectiveEndo f hfi, fun x ↦ ?_⟩⟩
  change Diag (pfister a b) (quaternionMul a b w x) = r * Diag (pfister a b) x
  rw [diag_apply, norm_mul, hw, diag_apply]

/-- A regular isotropic diagonal form represents each field element along an affine line
through a coordinate vector. -/
theorem isotropic_represents [NeZero (2 : F)] {n : ℕ} {a : Vec F n}
    (ha : ∀ i, a i ≠ 0) (h : ¬ Aniso a) (r : F) : ∃ v, value a v = r := by
  classical
  simp only [Aniso, not_forall] at h
  obtain ⟨x, hx, hn⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hn
  let w : Vec F n := Pi.single i 1
  let t := (r - a i) / (2 * a i * x i)
  refine ⟨w + t • x, ?_⟩
  have hw : value a w = a i := by simp [value, w, Pi.single_apply, apply_ite]
  have hb : dot a w (t • x) = a i * (t*x i) := by
    simp [dot, w, Pi.single_apply, apply_ite, ite_mul]
  rw [value_add, value_smul, hx, hw, hb]
  dsimp [t]
  field_simp [ha i, hi, two_ne_zero]
  ring

/-- The quotient of two nonzero values of an anisotropic quaternion norm is a norm. -/
theorem pfister_universal [NeZero (2 : F)] {n : ℕ} (hu : Above F n) (hn : n < 8)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (r : F) :
    ∃ v, value (pfister a b) v = r := by
  classical
  let p := pfister a b
  by_cases hp : Aniso p
  · let w := Fin.append p (fun i ↦ -r * p i)
    have hi := hu 8 hn w
    simp only [Aniso, not_forall] at hi
    obtain ⟨v, hv, hne⟩ := hi
    let x : Vec F 4 := fun i ↦ v (i.castAdd 4)
    let y : Vec F 4 := fun i ↦ v (i.natAdd 4)
    have he : value p x + -r * value p y = 0 := by
      unfold value at hv ⊢
      rw [Fin.sum_univ_add (a := 4) (b := 4) (fun i ↦ w i * v i ^ 2)] at hv
      simpa only [w, x, y, Fin.append_left, Fin.append_right, mul_sum, mul_assoc] using hv
    have hy : value p y ≠ 0 := by
      intro h
      have hys := hp _ h
      have hxs := hp x (by simpa [h] using he)
      apply hne
      funext j
      exact Fin.addCases (motive := fun i ↦ v i = 0) (fun i ↦ congrFun hxs i) (fun i ↦ congrFun hys i) j
    refine ⟨(value p y)⁻¹ • quaternionMul a b x y, ?_⟩
    rw [value_smul, norm_mul]
    change (value p y)⁻¹ ^ 2 * (value p x * value p y) = r
    field_simp [hy]
    linear_combination he
  · apply isotropic_represents (a := p) _ hp r
    intro i
    fin_cases i <;> simp [p, pfister, ha, hb]

/-- A four-dimensional diagonal form of square determinant is similar to a quaternion norm. -/
theorem four_universal [NeZero (2 : F)] {n : ℕ} (hu : Above F n) (hn : n < 8)
    {a b c d s : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0)
    (hdet : a*b*c*d = s^2) (r : F) :
    ∃ w x y z : F, a*w^2 + b*x^2 + c*y^2 + d*z^2 = r := by
  obtain ⟨v, hv⟩ := pfister_universal hu hn (div_ne_zero hb ha) (div_ne_zero hc ha) (r/a)
  refine ⟨v 0, v 1, v 2, (b*c/s) * v 3, ?_⟩
  simp [value, pfister, Fin.sum_univ_four] at hv
  have hcoef : d * (b*c/s)^2 = b*c/a := by
    field_simp [ha, hs]
    linear_combination hdet
  rw [mul_pow, ← mul_assoc, hcoef]
  field_simp [ha] at hv ⊢
  linear_combination hv

end KaplanskyUInvariant.Algebra
