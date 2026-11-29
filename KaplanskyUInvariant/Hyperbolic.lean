module

public import KaplanskyUInvariant.Witt
public import KaplanskyUInvariant.Pfister
import Mathlib.Tactic

@[expose] public section

namespace KaplanskyUInvariant.Algebra

open Finset QuadraticMap

variable {F : Type*} [Field F] {n : ℕ}

theorem diag_aniso {a : Vec F n} : (Diag a).Anisotropic ↔ Aniso a := by
  simp only [Anisotropic, Aniso, diag_apply]

theorem cons_product (d : F) (a : Vec F n) :
    ((line d).prod (Diag a)).Equivalent (Diag (Fin.cons d a)) := by
  refine ⟨⟨Fin.consLinearEquiv F (fun _ ↦ F), fun x ↦ ?_⟩⟩
  change Diag (Fin.cons d a) (Fin.cons x.1 x.2) = _
  rw [diag_apply, value_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, QuadraticMap.prod_apply, line_apply, diag_apply, pow_two]

theorem cons_congr (d : F) {a b : Vec F n} (he : (Diag a).Equivalent (Diag b)) :
    (Diag (Fin.cons d a)).Equivalent (Diag (Fin.cons d b)) :=
  (cons_product d a).symm.trans (((Equivalent.refl (line d)).prod he).trans (cons_product d b))

theorem cancel_hyperbolic [NeZero (2 : F)] {a b : Vec F n}
    (he : (Diag (Fin.cons 1 (Fin.cons (-1) a))).Equivalent
      (Diag (Fin.cons 1 (Fin.cons (-1) b)))) : (Diag a).Equivalent (Diag b) := by
  have cancel (d : F) (hd : d ≠ 0) {m : ℕ} (u v : Vec F m)
      (h : (Diag (Fin.cons d u)).Equivalent (Diag (Fin.cons d v))) :
      (Diag u).Equivalent (Diag v) :=
    cancel_line hd ((cons_product d u).trans (h.trans (cons_product d v).symm))
  exact cancel (-1) (neg_ne_zero.mpr one_ne_zero) a b
    (cancel 1 one_ne_zero _ _ he)

theorem equivalent_discriminants [Invertible (2 : F)] {Q P : QuadraticForm F (Vec F n)}
    (he : Q.Equivalent P) :
    ∃ s : F, s ≠ 0 ∧ Q.discr' = P.discr' * s^2 := by
  obtain ⟨e⟩ := he
  let f := e.toLinearEquiv.toLinearMap
  have h : P.comp f = Q := QuadraticMap.ext e.map_app
  have H := congrArg QuadraticForm.discr' h
  rw [QuadraticForm.discr'_comp] at H
  refine ⟨f.toMatrix'.det, ?_, by rw [← H]; ring⟩
  rw [LinearMap.det_toMatrix']
  exact e.toLinearEquiv.isUnit_det'.ne_zero

theorem discr_equivalent [Invertible (2 : F)] {a b : Vec F n}
    (he : (Diag a).Equivalent (Diag b)) :
    ∃ s : F, s ≠ 0 ∧ (∏ i, a i) = (∏ i, b i)*s^2 := by
  simpa only [discr_diag] using equivalent_discriminants he

/-- Nondegenerate forms admit diagonal coefficients in the multiplicative group. -/
theorem regular_diagonal [NeZero (2 : F)] {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {Q : QuadraticForm F M} (hQ : Q.Nondegenerate)
    (hn : Module.finrank F M = n) :
    ∃ a : Vec F n, (∀ i, a i ≠ 0) ∧ Q.Equivalent (Diag a) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  subst n
  obtain ⟨w, hw⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate'
    (nondegenerate_associated_iff.mpr hQ).1
  refine ⟨fun i ↦ (w i : F), fun i ↦ (w i).ne_zero, ?_⟩
  exact hw

/-- A regular isotropic diagonal form contains a hyperbolic plane as an orthogonal summand. -/
theorem split_hyperbolic [NeZero (2 : F)] {a : Vec F (n+2)} (ha : ∀ i, a i ≠ 0)
    (hi : ¬ Aniso a) : ∃ b : Vec F n,
    (Diag a).Equivalent (Diag (Fin.cons 1 (Fin.cons (-1) b))) := by
  obtain ⟨v,hv⟩ := isotropic_represents ha hi 1
  obtain ⟨c,s,hs,e,hd⟩ := split_line one_ne_zero hv
  have hprod : (∏ i, a i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ ha i
  have hc : ∀ i, c i ≠ 0 := by
    have h : (∏ i, c i) ≠ 0 := by simpa [← hd] using mul_ne_zero hprod (pow_ne_zero 2 hs)
    exact fun i ↦ prod_ne_zero_iff.mp h i (mem_univ _)
  have hrep : ∃ w, value c w = -1 := by
    by_cases hc' : Aniso c
    · obtain ⟨iso⟩ := e
      have hnot : ¬ Aniso (Fin.cons 1 c) := fun h ↦ hi
        (diag_aniso.mp ((equivalent_anisotropic iso).mp (diag_aniso.mpr h)))
      simp only [Aniso, not_forall] at hnot
      obtain ⟨x,hx,hn⟩ := hnot
      rw [value_cons, one_mul] at hx
      let w : Vec F (n+1) := fun i ↦ x i.succ
      have hx0 : x 0 ≠ 0 := by
        intro hz
        have h := hc' w (by simpa [hz, w] using hx)
        exact hn (funext (fun i ↦ Fin.cases hz (fun j ↦ congrFun h j) i))
      refine ⟨(x 0)⁻¹ • w, ?_⟩
      rw [value_smul]
      change x 0 ^ 2 + value c w = 0 at hx
      field_simp [hx0]
      linear_combination hx
    · exact isotropic_represents hc hc' (-1)
  obtain ⟨w,hw⟩ := hrep
  obtain ⟨b,_,_,e',_⟩ := split_line (neg_ne_zero.mpr one_ne_zero) hw
  exact ⟨b, e.symm.trans (cons_congr 1 e'.symm)⟩

/-- A represented nonzero scalar gives the first coefficient of a diagonalization. -/
theorem represented_decomposition [NeZero (2 : F)] {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {Q : QuadraticForm F M} (hn : Module.finrank F M = n+1)
    {d : F} (hd : d ≠ 0) {x : M} (hx : Q x = d) :
    ∃ b : Vec F n, Q.Equivalent (Diag (Fin.cons d b)) := by
  obtain ⟨a,⟨e⟩⟩ := diagonalize Q hn
  have hv : value a (e x) = d := by rw [← diag_apply, e.map_app, hx]
  obtain ⟨b,_,_,he,_⟩ := split_line hd hv
  exact ⟨b, Equivalent.trans ⟨e⟩ he.symm⟩

theorem isotropic_decomposition [NeZero (2 : F)] {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {Q : QuadraticForm F M} (hQ : Q.Nondegenerate)
    (hi : ¬ Q.Anisotropic) (hn : Module.finrank F M = n+2) :
    ∃ b : Vec F n, Q.Equivalent (Diag (Fin.cons 1 (Fin.cons (-1) b))) := by
  obtain ⟨a,ha,⟨e⟩⟩ := regular_diagonal hQ hn
  obtain ⟨b,hb⟩ := split_hyperbolic ha
    (fun h ↦ hi ((equivalent_anisotropic e).mpr (diag_aniso.mpr h)))
  exact ⟨b, Equivalent.trans ⟨e⟩ hb⟩

theorem split_binary [NeZero (2 : F)] {a : Vec F 2} (ha : ∀ i, a i ≠ 0)
    (hi : ¬ Aniso a) : (Diag a).Equivalent (Diag ![(1:F),-1]) := by
  obtain ⟨b,h⟩ := split_hyperbolic (n := 0) ha hi
  have hb : b = ![] := Subsingleton.elim _ _
  simpa [hb] using h

theorem hyperbolic_isotropic {c : F} : ¬ Aniso ![c,-c] := by
  intro h
  have hz := h ![1,1] (by simp [value, Fin.sum_univ_two])
  exact one_ne_zero (congrFun hz 0)

theorem hyperbolic_scale [NeZero (2 : F)] {c : F} (hc : c ≠ 0) :
    (Diag ![c,-c]).Equivalent (Diag ![(1:F),-1]) :=
  split_binary (fun i ↦ by fin_cases i <;> simp [hc]) hyperbolic_isotropic

theorem hyperbolic_round [NeZero (2 : F)] {c : F} (hc : c ≠ 0) :
    (c • Diag ![(1:F),-1]).Equivalent (Diag ![(1:F),-1]) := by
  have h : c • Diag ![(1:F),-1] = Diag ![c,-c] := by
    apply QuadraticMap.ext
    intro x
    change c * Diag ![(1:F),-1] x = Diag ![c,-c] x
    simp [Fin.sum_univ_two]
    ring
  rw [h]
  exact hyperbolic_scale hc

theorem all_pfister_similarities [NeZero (2 : F)] {m : ℕ} (hu : Above F m) (hm : m < 8)
    {a b r : F} (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) :
    (r • Diag (pfister a b)).Equivalent (Diag (pfister a b)) := by
  obtain ⟨w,hw⟩ := pfister_universal hu hm ha hb r
  exact pfister_round a b hr hw

theorem hyperbolic_universal [NeZero (2 : F)] (r : F) :
    ∃ v, value ![(1:F),-1] v = r :=
  isotropic_represents (fun i ↦ by fin_cases i <;> simp) hyperbolic_isotropic r

/-- The square determinant forces the remaining binary summand of an isotropic
quaternion norm to be hyperbolic too. -/
theorem pfister_hyperbolic [NeZero (2 : F)] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hi : ¬ Aniso (pfister a b)) :
    (Diag (pfister a b)).Equivalent (Diag ![(1:F),-1,1,-1]) := by
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨c,he⟩ := split_hyperbolic (n := 2)
    (fun i ↦ by fin_cases i <;> simp [pfister, ha, hb]) hi
  obtain ⟨s,hs,hd⟩ := discr_equivalent he
  simp [pfister, Fin.prod_univ_four] at hd
  have h : c 0 * c 1 = -(a*b/s)^2 := by
    field_simp [hs]
    linear_combination hd
  have hab := div_ne_zero (mul_ne_zero ha hb) hs
  have hc : ∀ i, c i ≠ 0 := by
    have h' : c 0*c 1 ≠ 0 := h ▸ neg_ne_zero.mpr (pow_ne_zero 2 hab)
    intro i
    fin_cases i
    · exact left_ne_zero_of_mul h'
    · exact right_ne_zero_of_mul h'
  have hbad : ¬ Aniso c := by
    intro hani
    have hz := hani ![a*b/s, c 0] (by
      simp [value, Fin.sum_univ_two]
      linear_combination c 0*h)
    exact hab (congrFun hz 0)
  exact he.trans (cons_congr 1 (cons_congr (-1) (split_binary hc hbad)))

end KaplanskyUInvariant.Algebra
