module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace KaplanskyUInvariant.Algebra

open QuadraticMap Finset Module

variable {F : Type*} [Field F] {n : ℕ}

abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

def value (a x : Vec F n) : F := ∑ i, a i * x i ^ 2

abbrev Diag (a : Vec F n) := weightedSumSquares F a

def Aniso (a : Vec F n) : Prop := ∀ x, value a x = 0 → x = 0

def Above (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∀ m, n < m → ∀ a : Vec F m, ¬ Aniso a

theorem diag_apply (a x : Vec F n) : Diag a x = value a x := by
  simp [weightedSumSquares_apply, value, pow_two]

theorem value_cons (c : F) (a : Vec F n) (x : Vec F (n+1)) :
    value (Fin.cons c a) x = c * x 0 ^ 2 + value a (fun i ↦ x i.succ) := by
  simp [value, Fin.sum_univ_succ]

theorem coeff_ne_zero {a : Vec F n} (h : Aniso a) (i : Fin n) : a i ≠ 0 := by
  intro hi
  have hz := h (Pi.single i 1) (by simp [value, Pi.single_apply, apply_ite, hi])
  simpa using congrFun hz i

theorem nondeg_of_aniso [NeZero (2 : F)] {M : Type*} [AddCommGroup M] [Module F M]
    {Q : QuadraticForm F M} (h : Q.Anisotropic) : Q.Nondegenerate := by
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  apply QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
  exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ h x (mem_radical_iff'.mp hx).1

theorem diagonalize [NeZero (2 : F)] {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] (Q : QuadraticForm F M) (hd : finrank F M = n) :
    ∃ a : Vec F n, Q.Equivalent (Diag a) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  subst n
  exact Q.equivalent_weightedSumSquares

theorem maximal_represents {a : Vec F n} (ha : Aniso a) (hu : Above F n) (d : F) :
    ∃ v, value a v = d := by
  classical
  have hi := hu (n+1) (by omega) (Fin.cons (-d) a)
  simp only [Aniso, not_forall] at hi
  obtain ⟨v, hv, hn⟩ := hi
  rw [value_cons] at hv
  let w : Vec F n := fun i ↦ v i.succ
  change -d * v 0 ^ 2 + value a w = 0 at hv
  have h0 : v 0 ≠ 0 := by
    intro hz
    have hw := ha w (by simpa [hz] using hv)
    apply hn
    funext i
    exact Fin.cases hz (fun j ↦ congrFun hw j) i
  refine ⟨fun i ↦ w i / v 0, ?_⟩
  have he : value a (fun i ↦ w i / v 0) = value a w / v 0 ^ 2 := by
    simp [value, div_pow, mul_div_assoc, sum_div]
  rw [he, div_eq_iff (pow_ne_zero _ h0)]
  linear_combination hv

def dot (a x y : Vec F n) : F := ∑ i, a i * x i * y i

theorem value_add (a x y : Vec F n) :
    value a (x+y) = value a x + value a y + 2 * dot a x y := by
  simp only [value, dot, Pi.add_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem value_smul (a x : Vec F n) (r : F) : value a (r • x) = r^2 * value a x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

def pairing (a x : Vec F n) : Vec F n →ₗ[F] F where
  toFun := dot a x
  map_add' y z := by simp [dot, mul_add, sum_add_distrib]
  map_smul' r y := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring

theorem dot_self (a x : Vec F n) : dot a x x = value a x := by
  simp [dot, value, pow_two, mul_assoc]

theorem discr_diag [Invertible (2 : F)] (a : Vec F n) :
    QuadraticForm.discr' (Diag a) = ∏ i, a i := by
  suffices he : QuadraticForm.toMatrix' (Diag a) = Matrix.diagonal a by
    simp [QuadraticForm.discr', he]
  ext i j
  rw [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, QuadraticMap.associated_apply]
  simp only [diag_apply, value_add]
  by_cases h : i = j
  · subst j
    simp [dot, Pi.single_apply, apply_ite]
    field_simp
    ring
  · simp [dot, Pi.single_apply, apply_ite, h, Ne.symm h]

variable [NeZero (2 : F)]

/-- Split off a represented line by diagonalizing the kernel of its pairing.
The determinant of the coordinate change records the square in the discriminant. -/
theorem split_line {a : Vec F (n+1)} {d : F} (hd : d ≠ 0)
    {v : Vec F (n+1)} (hv : value a v = d) :
    ∃ (b : Vec F n) (s : F), s ≠ 0 ∧
      (Diag (Fin.cons d b)).Equivalent (Diag a) ∧
      d * ∏ i, b i = (∏ i, a i) * s ^ 2 := by
  classical
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  let L := pairing a v
  have hLv : L v = d := (dot_self a v).trans hv
  have hL : L ≠ 0 := fun h ↦ hd (by simpa [h] using hLv.symm)
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  have hr' : finrank F (LinearMap.ker L) = n := by simpa using hr
  let K := LinearMap.ker L
  obtain ⟨b, ⟨e⟩⟩ := diagonalize ((Diag a).comp K.subtype) hr'
  let tail : Vec F (n+1) →ₗ[F] Vec F n := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
  let f : Vec F (n+1) →ₗ[F] Vec F (n+1) :=
    (LinearMap.proj (R := F) (φ := fun _ : Fin (n+1) ↦ F) 0).smulRight v +
      K.subtype.comp (e.symm.toLinearEquiv.toLinearMap.comp tail)
  have hf (x) : f x = x 0 • v + (e.symm (tail x) : K).val := rfl
  have ht (x : Vec F (n+1)) (i) : tail x i = x i.succ := rfl
  have hfi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot.mp ·)
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [hf] at hx
    have h0 : x 0 = 0 := by
      have hz := congrArg L hx
      rw [map_add, map_smul, map_zero, hLv, smul_eq_mul] at hz
      have hk := (e.symm (tail x) : K).property
      change L _ = 0 at hk
      rw [hk, add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_right hd
    rw [h0, zero_smul, zero_add] at hx
    have hz : tail x = 0 := e.symm.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext hx)
    exact funext (Fin.cases h0 (fun i ↦ (ht x i).symm.trans (congrFun hz i)))
  let g := LinearEquiv.ofInjectiveEndo f hfi
  have hval (x) : Diag a (f x) = Diag (Fin.cons d b) x := by
    rw [hf, diag_apply, value_add, value_smul, hv, diag_apply, value_cons]
    have hrest := e.symm.map_app (tail x)
    change Diag a _ = Diag b _ at hrest
    simp only [diag_apply] at hrest
    have hz : dot a (x 0 • v) (e.symm (tail x) : K).val = 0 := by
      have hk := (e.symm (tail x) : K).property
      change dot a v _ = 0 at hk
      rw [← mul_zero (x 0), ← hk]
      simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    change value a (e.symm (tail x) : K).val = value b (tail x) at hrest
    rw [hz, hrest]
    change _ + _ + 2 * 0 = d * x 0 ^ 2 + value b (tail x)
    ring
  have heq : (Diag a).comp f = Diag (Fin.cons d b) := QuadraticMap.ext hval
  let s := f.toMatrix'.det
  have hs : s ≠ 0 := by
    rw [show s = LinearMap.det f from LinearMap.det_toMatrix' f]
    exact LinearEquiv.isUnit_det' g |>.ne_zero
  refine ⟨b, s, hs, ⟨⟨g, hval⟩⟩, ?_⟩
  have H := congrArg QuadraticForm.discr' heq
  rw [QuadraticForm.discr'_comp, discr_diag, discr_diag, Fin.prod_univ_succ (Fin.cons d b)] at H
  simpa [s, pow_two, mul_comm, mul_left_comm, mul_assoc] using H.symm

end KaplanskyUInvariant.Algebra
