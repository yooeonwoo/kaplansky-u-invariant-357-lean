module

public import KaplanskyUInvariant.Witt
public import KaplanskyUInvariant.Pfister
import Mathlib.Tactic

@[expose] public section

namespace KaplanskyUInvariant.Algebra

open Finset

variable {F : Type*} [Field F] [NeZero (2 : F)] {n : ℕ}

/-- Prescribe the signed discriminant as the first coefficient. Maximality supplies
a representing vector, and the remaining determinant has the specified square class. -/
theorem signed_split {a : Vec F (n+1)} (ha : Aniso a) (hu : Above F (n+1))
    (ε : F) (hε : ε^2 = 1) :
    ∃ (d : F) (b : Vec F n) (s : F), s ≠ 0 ∧ (∀ i, b i ≠ 0) ∧
      Aniso (Fin.cons d b) ∧ (∏ i, b i) = ε * s^2 := by
  classical
  let D := ∏ i, a i
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ ↦ coeff_ne_zero ha i)
  have he : ε ≠ 0 := by intro h; simp [h] at hε
  obtain ⟨v, hv⟩ := maximal_represents ha hu (ε*D)
  obtain ⟨b, s, hs, ⟨e⟩, hb⟩ := split_line (mul_ne_zero he hD) hv
  have hc : Aniso (Fin.cons (ε*D) b) := by
    intro x hx
    apply e.toLinearEquiv.map_eq_zero_iff.mp
    apply ha
    change value a (e x) = 0
    rw [← diag_apply, e.map_app, diag_apply, hx]
  refine ⟨ε*D, b, s, hs, fun i ↦ coeff_ne_zero hc i.succ, hc, ?_⟩
  change ε*D * _ = D * s^2 at hb
  apply mul_left_cancel₀ hD
  linear_combination ε*hb - (D*(∏ i, b i))*hε

theorem exclude_three (a : Vec F 3) (ha : Aniso a) (hu : Above F 3) : False := by
  obtain ⟨d, b, s, hs, _, hc, h⟩ := signed_split ha hu (-1) (by ring)
  rw [Fin.prod_univ_two] at h
  let x : Vec F 3 := Fin.cons 0 ![s, b 0]
  have hz : value (Fin.cons d b) x = 0 := by
    rw [value_cons]
    simp [x, value, Fin.sum_univ_two]
    linear_combination b 0*h
  exact hs (congrFun (hc x hz) 1)

theorem exclude_five (a : Vec F 5) (ha : Aniso a) (hu : Above F 5) : False := by
  obtain ⟨d, b, s, hs, hb, hc, h⟩ := signed_split ha hu 1 (by ring)
  simp only [Fin.prod_univ_four, one_mul] at h
  obtain ⟨w,x,y,z,hr⟩ := four_universal hu (by decide) (hb 0) (hb 1) (hb 2) hs h (-d)
  let v : Vec F 5 := Fin.cons 1 ![w,x,y,z]
  have hz : value (Fin.cons d b) v = 0 := by
    rw [value_cons]
    simp [v, value, Fin.sum_univ_four]
    linear_combination hr
  exact one_ne_zero (congrFun (hc v hz) 0)

omit [NeZero (2 : F)] in
private theorem ternary_orthogonal {a : F} (ha : a ≠ 0) (b c x y z : F) :
    ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ a*x*u + b*y*v + c*z*w = 0 := by
  by_cases hx : x = 0
  · exact ⟨1,0,0, Or.inl one_ne_zero, by simp [hx]⟩
  · exact ⟨-(b*y),a*x,0, Or.inr (Or.inl (mul_ne_zero ha hx)), by ring⟩

/-- Complete the two ternary blocks to universal four-dimensional forms with opposite
last coefficients. Orthogonality makes the cross term vanish when the two
representations are combined. -/
theorem exclude_seven (a : Vec F 7) (ha : Aniso a) (hu : Above F 7) : False := by
  obtain ⟨d, b, s, hs, hb, hc, h⟩ := signed_split ha hu (-1) (by ring)
  simp only [Fin.prod_univ_six, neg_one_mul] at h
  let t := b 0*b 1*b 2
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (hb 0) (hb 1)) (hb 2)
  have h₁ : b 0*b 1*b 2*t = t^2 := by dsimp [t]; ring
  have h₂ : b 3*b 4*b 5*(-t) = s^2 := by dsimp [t]; linear_combination -h
  obtain ⟨x,y,z,l,hl⟩ := four_universal hu (by decide) (hb 0) (hb 1) (hb 2) ht h₁ (-d)
  have test (k X Y Z U V W : F)
      (H : d*k^2 + b 0*X^2 + b 1*Y^2 + b 2*Z^2 + b 3*U^2 + b 4*V^2 + b 5*W^2 = 0) :
      k = 0 ∧ X = 0 ∧ Y = 0 ∧ Z = 0 := by
    let v : Vec F 7 := Fin.cons k ![X,Y,Z,U,V,W]
    have hz : value (Fin.cons d b) v = 0 := by
      rw [value_cons]
      simpa [v, value, Fin.sum_univ_six, add_assoc] using H
    have hv := hc v hz
    exact ⟨congrFun hv 0, congrFun hv 1, congrFun hv 2, congrFun hv 3⟩
  by_cases hzero : l = 0
  · have he := test 1 x y z 0 0 0 (by simp [hzero] at hl ⊢; linear_combination hl)
    exact one_ne_zero he.1
  obtain ⟨u,v,w,hn,ho⟩ := ternary_orthogonal (hb 0) (b 1) (b 2) x y z
  obtain ⟨U,V,W,q,hq⟩ := four_universal hu (by decide) (hb 3) (hb 4) (hb 5) hs h₂
    (-(b 0*u^2 + b 1*v^2 + b 2*w^2))
  let k := q / l
  have hk : k*l = q := div_mul_cancel₀ _ hzero
  obtain ⟨hK,hX,hY,hZ⟩ := test k (k*x+u) (k*y+v) (k*z+w) U V W (by
    rw [← hk] at hq
    linear_combination k^2*hl + 2*k*ho + hq)
  simp only [hK, zero_mul, zero_add] at hX hY hZ
  rcases hn with H | H | H
  · exact H hX
  · exact H hY
  · exact H hZ

end KaplanskyUInvariant.Algebra
