import Target
import KdVRegularity

open Polynomial KdV

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a4 a3 a2 a1 a0
  dsimp only
  intro hroots
  let c := quintic a4 a3 a2 a1 a0
  have hm : c.Monic := quintic_monic ..
  have hd : c.natDegree=5 := quintic_degree ..
  have hcoeff : c.coeff 0 = a0 ∧ c.coeff 1 = a1 ∧ c.coeff 2 = a2 ∧
      c.coeff 3=a3 ∧ c.coeff 4=a4 := by
    norm_num [c,quintic,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X]
  obtain ⟨e0,e1,e2,e3,e4⟩ := hcoeff
  have hEval (x : ℝ) : c.eval x = x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0 := by
    simp [c,quintic]
  have hEvalC (x : ℂ) : (c.map (algebraMap ℝ ℂ)).eval x =
      x^5+(a4:ℂ)*x^4+(a3:ℂ)*x^3+(a2:ℂ)*x^2+(a1:ℂ)*x+(a0:ℂ) := by
    simp [c,quintic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  have hDerivC (x : ℂ) : (c.map (algebraMap ℝ ℂ)).derivative.eval x =
      5*x^4+4*(a4:ℂ)*x^3+3*(a3:ℂ)*x^2+2*(a2:ℂ)*x+a1 := by
    simp [c,quintic,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      derivative_add,derivative_mul,derivative_pow]
    ring
  obtain ⟨r₁,r₂,r₃,r₄,_,h₁,h₂,h₃,_,hr₁,hr₂,hr₃,hr₄,_⟩ := hroots
  have hreal := KdV.two_second_derivative_roots c h₁ h₂ h₃
    (by rw [hEval]; exact hr₁) (by rw [hEval]; exact hr₂)
    (by rw [hEval]; exact hr₃) (by rw [hEval]; exact hr₄)
  have hn (x : KdV.Tuple) : x.1^2-4*x.2.1 < 0 →
      Function.Surjective (fderiv ℝ (KdV.tuple c) x) :=
    KdV.tuple_regular c hm hd hreal x
  have noRoot (E J : ℝ) (r : ℂ) (hnr : r.im ≠ 0) :=
    KdV.no_affine_multiple c hm hd hreal E J r hnr
  simp only [hEvalC,hDerivC] at noRoot
  have ht : KdV.tuple c = fun x : KdV.Tuple =>
      let w := x.1
      let z := x.2.1
      let p₁ := x.2.2.1
      let p₂ := x.2.2.2
      ((2*p₁*p₂+w*p₂^2)/2+
        (w^4-3*w^2*z+z^2+a4*(-w^3+2*w*z)+a3*(w^2-z)-a2*w+a1),
        (-(p₁^2)-2*w*p₁*p₂+(z-w^2)*p₂^2)/2-
        (w^3*z-2*w*z^2+a4*(-w^2*z+z^2)+a3*w*z-a2*z+a0)) := by
    funext x
    unfold KdV.tuple KdVMomentum.momentum KdVMomentum.reduced
    rw [e0,e1,e2,e3,e4]
    rfl
  rw [ht] at hn
  refine ⟨?_,?_,?_⟩
  · intro x v
    constructor
    · rintro ⟨⟨hx,hc⟩,_⟩
      exact (hc (hn x hx)).elim
    · rintro ⟨r,hr,hroot,_⟩
      exact (noRoot v.1 v.2 r hr.ne' hroot).elim
  · intro v
    constructor
    · rintro ⟨x,⟨hx,hc⟩,_⟩
      exact (hc (hn x hx)).elim
    · rintro ⟨r,hr,hroot⟩
      exact (noRoot v.1 v.2 r hr hroot).elim
  · rintro x ⟨hx,hc⟩
    exact hc (hn x hx)
