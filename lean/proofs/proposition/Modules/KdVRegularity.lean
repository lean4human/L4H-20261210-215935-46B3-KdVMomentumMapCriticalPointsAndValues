import Target

namespace KdV

open Polynomial Complex

private theorem derivative_root_between (p : Polynomial ℝ) {x y : ℝ}
    (hxy : x < y) (hx : p.eval x = 0) (hy : p.eval y = 0) :
    ∃ t ∈ Set.Ioo x y, p.derivative.eval t = 0 := by
  obtain ⟨t,ht,hd⟩ := exists_deriv_eq_zero hxy p.continuous.continuousOn (hx.trans hy.symm)
  exact ⟨t,ht,p.deriv ▸ hd⟩

theorem two_second_derivative_roots (p : Polynomial ℝ) {x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄)
    (e₁ : p.eval x₁ = 0) (e₂ : p.eval x₂ = 0) (e₃ : p.eval x₃ = 0) (e₄ : p.eval x₄ = 0) :
    ∃ r s : ℝ, r < s ∧ p.derivative.derivative.eval r = 0 ∧ p.derivative.derivative.eval s = 0 := by
  obtain ⟨x,hx,ex⟩ := derivative_root_between p h₁ e₁ e₂
  obtain ⟨y,hy,ey⟩ := derivative_root_between p h₂ e₂ e₃
  obtain ⟨z,hz,ez⟩ := derivative_root_between p h₃ e₃ e₄
  obtain ⟨r,hr,er⟩ := derivative_root_between p.derivative (hx.2.trans hy.1) ex ey
  obtain ⟨s,hs,es⟩ := derivative_root_between p.derivative (hy.2.trans hz.1) ey ez
  exact ⟨r,s,hr.2.trans hs.1,er,es⟩

private theorem cubic_unique (b d : ℝ) (hb : 0 < b) :
    Set.Subsingleton {x : ℝ | 5*x^3-3*d*x^2+3*b*x-d*b=0} := by
  let f (x : ℝ) := x*(5*x^2+3*b)/(3*x^2+b)
  have hp (x : ℝ) : 0 < 3*x^2+b := by positivity
  have hd (x : ℝ) :
      HasDerivAt f ((15*x^4+6*b*x^2+3*b^2)/(3*x^2+b)^2) x := by
    have h := hasDerivAt_id x
    have hn := h.mul (((h.pow 2).const_mul 5).add_const (3*b))
    have hm := ((h.pow 2).const_mul 3).add_const b
    convert hn.div hm (hp x).ne' using 1
    · rfl
    · simp
      ring
  have hmono : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    positivity
  intro x hx y hy
  apply hmono.injective
  have eq_d (t : ℝ) (ht : 5*t^3-3*d*t^2+3*b*t-d*b=0) : f t=d := by
    apply (div_eq_iff (hp t).ne').2
    linear_combination ht
  exact (eq_d x hx).trans (eq_d y hy).symm

private theorem conjugate_eval (p : Polynomial ℝ) (r : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (star r) = star ((p.map (algebraMap ℝ ℂ)).eval r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, star_add, hp, hq]
  | monomial n a => simp

private theorem no_multiple (p : Polynomial ℝ) (hm : p.Monic) (hd : p.natDegree=5)
    (hreal : ∃ x y : ℝ, x < y ∧ p.derivative.derivative.eval x = 0 ∧
      p.derivative.derivative.eval y = 0)
    (r : ℂ) (hi : r.im ≠ 0) :
    ¬ ((p.map (algebraMap ℝ ℂ)).IsRoot r ∧
      (p.map (algebraMap ℝ ℂ)).derivative.IsRoot r) := by
  intro ⟨hR,hD⟩
  let M := p.map (algebraMap ℝ ℂ)
  have hM : M ≠ 0 := (hm.map (algebraMap ℝ ℂ)).ne_zero
  have hR' : M.IsRoot (star r) := by
    change M.eval (star r) = 0
    rw [conjugate_eval]
    simp [hR.eq_zero]
  have hD' : M.derivative.IsRoot (star r) := by
    change M.derivative.eval (star r) = 0
    rw [show M.derivative = p.derivative.map (algebraMap ℝ ℂ) by simp [M, derivative_map],
      conjugate_eval, ← derivative_map]
    exact star_eq_zero.mpr hD.eq_zero
  have hsep : r ≠ star r := by
    intro h
    have hx := congrArg Complex.im h
    change r.im = -r.im at hx
    exact hi (by linarith)
  have hCoprime : IsCoprime ((X-C r)^2) ((X-C (star r))^2) :=
    ((isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hsep).isUnit).pow_left).pow_right
  have hdiv (z : ℂ) (hz : M.IsRoot z) (hzd : M.derivative.IsRoot z) : (X-C z)^2 ∣ M := by
    rw [← le_rootMultiplicity_iff hM]
    have h := (one_lt_rootMultiplicity_iff_isRoot hM).2 ⟨hz,hzd⟩
    omega
  have hdiv' := hCoprime.mul_dvd (hdiv r hR hD) (hdiv (star r) hR' hD')
  let Q : Polynomial ℝ := (X-C r.re)^2+C (r.im^2)
  have hQ : Q.map (algebraMap ℝ ℂ) = (X-C r)*(X-C (star r)) := by
    have he : r + star r = ((2 * r.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    have hm : r * star r = ((r.re^2+r.im^2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
        simp [Complex.mul_re]
        ring
      · rw [Complex.ofReal_im]
        simp [Complex.mul_im]
        ring
    calc
      _ = X^2-C (r+star r)*X+C (r*star r) := by
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
          map_X, map_C, he, hm, RCLike.algebraMap_eq_ofReal, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
          map_add, map_mul, map_pow, map_ofNat]
        ring_nf
        rfl
      _ = _ := by simp only [map_add,map_mul]; ring
  have hdvd : Q^2 ∣ p := by
    apply (map_dvd_map' (algebraMap ℝ ℂ)).mp
    rw [Polynomial.map_pow, hQ, mul_pow]
    exact hdiv'
  obtain ⟨S,hS⟩ := hdvd
  have hQm : Q.Monic := by
    apply Monic.add_of_left ((monic_X_sub_C r.re).pow 2)
    rw [degree_pow, degree_X_sub_C]
    exact degree_C_le.trans_lt (by norm_num)
  have hQd : Q.natDegree=2 := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hS0 : S ≠ 0 := by intro he; rw [he,mul_zero] at hS; exact hm.ne_zero hS
  have hSm : S.Monic := by
    have hh := hm.leadingCoeff
    rw [hS,leadingCoeff_mul,(hQm.pow 2).leadingCoeff,one_mul] at hh
    exact hh
  have hSd : S.natDegree=1 := by
    rw [hS,natDegree_mul (pow_ne_zero _ hQm.ne_zero) hS0,natDegree_pow,hQd] at hd
    omega
  let d := -(S.coeff 0)-r.re
  have hfactor : p = Q^2*(X-C (d+r.re)) := by
    rw [hS,hSm.eq_X_add_C hSd]
    simp [d,sub_eq_add_neg]
  have hform (x : ℝ) : p.derivative.derivative.eval x =
      4*(5*(x-r.re)^3-3*d*(x-r.re)^2+3*r.im^2*(x-r.re)-d*r.im^2) := by
    rw [hfactor]
    unfold Q
    simp [derivative_mul, derivative_pow, derivative_add, derivative_sub]
    ring
  obtain ⟨x,y,hxy,hx,hy⟩ := hreal
  rw [hform] at hx hy
  have hxy' : x-r.re = y-r.re := cubic_unique (r.im^2) d (sq_pos_of_ne_zero hi)
    (show 5*(x-r.re)^3-3*d*(x-r.re)^2+3*r.im^2*(x-r.re)-d*r.im^2=0 by linarith)
    (show 5*(y-r.re)^3-3*d*(y-r.re)^2+3*r.im^2*(y-r.re)-d*r.im^2=0 by linarith)
  linarith

end KdV

namespace KdVMomentum

open Polynomial Complex
open scoped Topology

abbrev Phase := Fin 4 → ℝ

noncomputable def root (x : Phase) : ℂ :=
  ⟨-(x 0)/2, Real.sqrt (4*x 1-(x 0)^2)/2⟩

noncomputable def reduced (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  let w := x 0
  let z := x 1
  (w^4-3*w^2*z+z^2+c.coeff 4*(-w^3+2*w*z)+c.coeff 3*(w^2-z)-c.coeff 2*w+c.coeff 1,
    w^3*z-2*w*z^2+c.coeff 4*(-w^2*z+z^2)+c.coeff 3*w*z-c.coeff 2*z+c.coeff 0)

noncomputable def momentum (c : Polynomial ℝ) (x : Phase) : ℝ × ℝ :=
  ((2*x 2*x 3+x 0*(x 3)^2)/2+(reduced c x).1,
    (-(x 2)^2-2*x 0*x 2*x 3+(x 1-(x 0)^2)*(x 3)^2)/2-(reduced c x).2)

noncomputable def momentumCoordinate (x : Phase) : ℂ :=
  (x 2 : ℂ) + ((x 0 : ℂ) + root x) * (x 3 : ℂ)

theorem root_im_pos (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    0 < (root x).im := div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)

private theorem root_quadratic (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    root x ^ 2 + (x 0 : ℂ) * root x + (x 1 : ℂ) = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*x 1-(x 0)^2 by linarith)
  apply Complex.ext
  · simp [root, pow_two, Complex.mul_re]
    simp only [pow_two] at hs
    linear_combination -hs / 4
  · simp [root, pow_two, Complex.mul_im]
    ring

private theorem reduce_eval (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    (c.map (algebraMap ℝ ℂ)).eval (root x) =
      ((reduced c x).1 : ℂ)*root x + ((reduced c x).2 : ℂ) := by
  let r := root x
  let Cc := c.map (algebraMap ℝ ℂ)
  have hdeg : Cc.natDegree < 6 := by simp [Cc, hd]
  have h5 : c.coeff 5=1 := hd ▸ hm.coeff_natDegree
  change Cc.eval r = _
  rw [eval_eq_sum_range' hdeg]
  simp only [Cc, coeff_map, Finset.sum_range_succ, Finset.sum_range_zero, h5, map_one,
    RCLike.algebraMap_eq_ofReal]
  change _ = ((reduced c x).1 : ℂ)*r + ((reduced c x).2 : ℂ)
  unfold reduced
  push_cast
  let w : ℂ := x 0
  let z : ℂ := x 1
  linear_combination
    (r^3+(c.coeff 4-w)*r^2+(c.coeff 3-c.coeff 4*w+w^2-z)*r+
      (c.coeff 2-c.coeff 3*w+c.coeff 4*w^2-w^3+2*w*z-c.coeff 4*z))*root_quadratic x hx

theorem separation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ((momentum c x).1 : ℂ)*root x - ((momentum c x).2 : ℂ) =
      (c.map (algebraMap ℝ ℂ)).eval (root x) + (momentumCoordinate x)^2/2 := by
  rw [reduce_eval c hm hd x hx]
  unfold momentum momentumCoordinate
  push_cast
  linear_combination -((x 3 : ℂ)^2 / 2) * root_quadratic x hx

private theorem root_diff (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    DifferentiableAt ℝ root x := by
  have he : root = fun y : Phase =>
      ((-(y 0)/2 : ℝ) : ℂ) + ((Real.sqrt (4*y 1-(y 0)^2)/2 : ℝ) : ℂ)*I := by
    funext y
    apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im]
  rw [he]
  have hs : DifferentiableAt ℝ (fun y : Phase => Real.sqrt (4*y 1-(y 0)^2)) x := by
    apply DifferentiableAt.sqrt
    · fun_prop
    · linarith
  fun_prop

private theorem directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Phase → F} {x : Phase} (hf : DifferentiableAt ℝ f x) (v : Phase) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem coord_line (x v : Phase) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => ((x+t • v) i : ℂ)) (v i : ℂ) 0 := by
  have h : HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem remaining_in_region (x v : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ((x+t • v) 0)^2 - 4*(x+t • v) 1 < 0 := by
  have he : ContinuousAt (fun t : ℝ => ((x+t • v) 0)^2 - 4*(x+t • v) 1) 0 := by
    fun_prop
  apply he.eventually_lt continuousAt_const
  simpa using hx

private theorem root_derivative_relation (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    (2*root x + (x 0 : ℂ)) * fderiv ℝ root x v =
      -((v 0 : ℂ)*root x + (v 1 : ℂ)) := by
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hZ := coord_line x v 1
  have h := ((hR.pow 2).add (hW.mul hR)).add hZ
  have he : (fun t : ℝ => root (x+t • v)^2 + ((x+t • v) 0 : ℂ)*root (x+t • v) +
      ((x+t • v) 1 : ℂ)) =ᶠ[𝓝 0] (fun _ => (0:ℂ)) :=
    (remaining_in_region x v hx).mono fun t ht => root_quadratic (x+t • v) ht
  have hz := h.congr_of_eventuallyEq he.symm
  have hzero := hz.deriv
  simp only [deriv_const, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hzero
  linear_combination -hzero

private theorem momentum_derivative_relation (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) (v : Phase) :
    let R := fderiv ℝ root x v
    let D := fderiv ℝ (momentum c) x v
    let q := momentumCoordinate x
    ((D.1 : ℝ) : ℂ)*root x - (D.2 : ℂ) =
      ((c.map (algebraMap ℝ ℂ)).derivative.eval (root x) - ((momentum c x).1 : ℂ))*R +
      q*((v 2 : ℂ) + ((x 0 : ℂ)+root x)*(v 3 : ℂ) +
        ((v 0 : ℂ)+R)*(x 3 : ℂ)) := by
  dsimp only
  let Cc := c.map (algebraMap ℝ ℂ)
  let line (t : ℝ) := x+t • v
  have hmom : DifferentiableAt ℝ (momentum c) x := by
    unfold momentum reduced
    dsimp only
    fun_prop
  have hM := directional hmom v
  have hM₁ : HasDerivAt (fun t => (momentum c (line t)).1)
      (fderiv ℝ (momentum c) x v).1 0 := by
    simpa [line] using hM.hasFDerivAt.fst.hasDerivAt
  have hM₂ : HasDerivAt (fun t => (momentum c (line t)).2)
      (fderiv ℝ (momentum c) x v).2 0 := by
    simpa [line] using hM.hasFDerivAt.snd.hasDerivAt
  have hE := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₁
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hM₂
  have hR := directional (root_diff x hx) v
  have hW := coord_line x v 0
  have hP := coord_line x v 2
  have hQ := coord_line x v 3
  have hq := hP.add ((hW.add hR).mul hQ)
  have hc := ((Cc.hasDerivAt (root x)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt_of_eq 0 hR (by simp)
  have hLeft := (hE.mul hR).sub hJ
  have hRight := hc.add ((hq.pow 2).div_const 2)
  have he : (fun t : ℝ => ((momentum c (line t)).1 : ℂ)*root (line t) -
      ((momentum c (line t)).2 : ℂ)) =ᶠ[𝓝 0]
      (fun t => Cc.eval (root (line t)) + (momentumCoordinate (line t))^2/2) :=
    (remaining_in_region x v hx).mono fun t ht => separation c hm hd (line t) ht
  have heq := (hLeft.congr_of_eventuallyEq he.symm).unique hRight
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, line, zero_smul, add_zero,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at heq
  have hc' :
      ((ContinuousLinearMap.toSpanSingleton ℂ (Cc.derivative.eval (root x))).restrictScalars ℝ)
          (fderiv ℝ root x v) =
        fderiv ℝ root x v * Cc.derivative.eval (root x) := by
    rfl
  rw [hc'] at heq
  unfold momentumCoordinate
  linear_combination heq

private theorem real_span (r : ℂ) (hi : r.im ≠ 0) (z : ℂ) :
    ∃ a b : ℝ, (a : ℂ)*r + (b : ℂ) = z := by
  refine ⟨z.im/r.im, z.re-(z.im/r.im)*r.re, ?_⟩
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im, hi]

private theorem real_pair_inj (r : ℂ) (hi : r.im ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => (p.1 : ℂ)*r - (p.2 : ℂ)) := by
  intro p q h
  have he := congrArg Complex.im h
  simp [Complex.mul_im] at he
  have hp : p.1 = q.1 := he.resolve_right hi
  have hj := congrArg Complex.re h
  simp [Complex.mul_re, hp] at hj
  exact Prod.ext hp hj

private theorem momentum_zero (x : Phase) (hi : (root x).im ≠ 0) :
    momentumCoordinate x = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have hz := congrArg Complex.im h
    simp [momentumCoordinate, Complex.mul_im] at hz
    have hp := hz.resolve_left hi
    exact ⟨by simpa [momentumCoordinate, hp] using congrArg Complex.re h, hp⟩
  · rintro ⟨hp,hq⟩
    simp [momentumCoordinate, hp, hq]

theorem classify_rank (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (x : Phase) (hx : (x 0)^2 - 4*x 1 < 0) :
    let d := (c.map (algebraMap ℝ ℂ)).derivative.eval (root x)
    let E := (momentum c x).1
    let T := fderiv ℝ (momentum c) x
    (¬ Function.Surjective T ↔ momentumCoordinate x = 0 ∧ d = (E : ℂ)) ∧
      (momentumCoordinate x = 0 ∧ d = (E : ℂ) → T = 0) := by
  dsimp only
  let r := root x
  let q := momentumCoordinate x
  let D := (c.map (algebraMap ℝ ℂ)).derivative.eval r - ((momentum c x).1 : ℂ)
  let T := fderiv ℝ (momentum c) x
  have hri : r.im ≠ 0 := (root_im_pos x hx).ne'
  have hA : 2*r + (x 0 : ℂ) ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    norm_num [Complex.mul_im] at hh
    exact hri hh
  have hdiff (v : Phase) := momentum_derivative_relation c hm hd x hx v
  have hbase (v : Phase) := root_derivative_relation x hx v
  have hzero (hq : q = 0) (hD : D = 0) : T = 0 := by
    ext v : 1
    apply real_pair_inj r hri
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = (0:ℂ)*r-0
    have he := hdiff v
    change _ = D * _ + q * _ at he
    simpa [hq,hD] using he
  have hsurj_q (hq : q ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    obtain ⟨a,b,hab⟩ := real_span ((x 0 : ℂ)+r) (by simpa using hri) (z/q)
    let v : Phase := ![0,0,b,a]
    have hroot0 : fderiv ℝ root x v = 0 := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((0:ℂ)*r+0) at hh
      exact (mul_eq_zero.mp (by simpa using hh)).resolve_left hA
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v +
      q*((b : ℂ) + ((x 0 : ℂ)+r)*(a : ℂ) +
        ((0 : ℂ)+fderiv ℝ root x v)*(x 3 : ℂ)) at he
    rw [hroot0] at he
    simp only [zero_add, mul_zero, zero_mul, add_zero] at he
    have hab' : (b:ℂ) + ((x 0 : ℂ)+r)*(a:ℂ) = z/q := by
      rw [add_comm, mul_comm ((x 0 : ℂ)+r), hab]
    rw [hab', mul_div_cancel₀ _ hq] at he
    exact he
  have hsurj_D (hq : q = 0) (hD : D ≠ 0) : Function.Surjective T := by
    intro y
    let z := (y.1 : ℂ)*r - (y.2 : ℂ)
    let want := z/D
    obtain ⟨a,b,hab⟩ := real_span r hri (-(2*r+(x 0 : ℂ))*want)
    let v : Phase := ![a,b,0,0]
    have hroot : fderiv ℝ root x v = want := by
      have hh := hbase v
      change (2*r+(x 0 : ℂ))*fderiv ℝ root x v = -((a:ℂ)*r+(b:ℂ)) at hh
      rw [hab, neg_mul, neg_neg] at hh
      exact (mul_right_inj' hA).mp hh
    refine ⟨v, real_pair_inj r hri ?_⟩
    change ((T v).1 : ℂ)*r - ((T v).2 : ℂ) = z
    have he := hdiff v
    change _ = D * fderiv ℝ root x v + q * _ at he
    rw [hroot,hq,zero_mul,add_zero,mul_div_cancel₀ _ hD] at he
    exact he
  change (¬ Function.Surjective T ↔ q=0 ∧ _) ∧ (q=0 ∧ _ → T=0)
  refine ⟨⟨fun hc => ?_, fun h => ?_⟩, fun h => hzero h.1 (sub_eq_zero.mpr h.2)⟩
  · have hq : q=0 := by by_contra h; exact hc (hsurj_q h)
    have hD : D=0 := by by_contra h; exact hc (hsurj_D hq h)
    exact ⟨hq, sub_eq_zero.mp hD⟩
  · rw [hzero h.1 (sub_eq_zero.mpr h.2)]
    intro hs
    obtain ⟨v,hv⟩ := hs (1,0)
    have he := congrArg Prod.fst hv
    norm_num at he

end KdVMomentum


namespace KdV
open Polynomial Complex

noncomputable def quintic (a4 a3 a2 a1 a0 : ℝ) : Polynomial ℝ :=
  X^5 + C a4*X^4 + C a3*X^3 + C a2*X^2 + C a1*X + C a0

theorem quintic_monic (a4 a3 a2 a1 a0 : ℝ) : (quintic a4 a3 a2 a1 a0).Monic := by
  unfold quintic
  monicity!

theorem quintic_degree (a4 a3 a2 a1 a0 : ℝ) : (quintic a4 a3 a2 a1 a0).natDegree = 5 := by
  unfold quintic
  compute_degree!

theorem no_affine_multiple (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree=5)
    (hreal : ∃ x y : ℝ, x < y ∧ c.derivative.derivative.eval x = 0 ∧
      c.derivative.derivative.eval y = 0)
    (E J : ℝ) (r : ℂ) (hi : r.im ≠ 0) :
    ¬ (r * (E : ℂ) - (J : ℂ) - (c.map (algebraMap ℝ ℂ)).eval r = 0 ∧
      (E : ℂ) - (c.map (algebraMap ℝ ℂ)).derivative.eval r = 0) := by
  let p := c - (C E*X - C J)
  have hdeg_c : c.degree = 5 := by rw [degree_eq_natDegree hm.ne_zero,hd]; rfl
  have hdeg_l : (C E*X - C J : Polynomial ℝ).degree < 5 := by compute_degree!
  have hpm : p.Monic := hm.sub_of_left (hdeg_c ▸ hdeg_l)
  have hpd : p.natDegree=5 := by
    have he : p.degree=5 := (degree_sub_eq_left_of_degree_lt (hdeg_c ▸ hdeg_l)).trans hdeg_c
    exact natDegree_eq_of_degree_eq_some he
  have hpp : p.derivative.derivative = c.derivative.derivative := by
    simp [p,derivative_sub,derivative_mul]
  intro ⟨h₁,h₂⟩
  apply no_multiple p hpm hpd (hpp ▸ hreal) r hi
  constructor
  · change (p.map (algebraMap ℝ ℂ)).eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, eval_sub, eval_mul,
      eval_C, eval_X]
    linear_combination -h₁
  · change (p.map (algebraMap ℝ ℂ)).derivative.eval r = 0
    simp only [p, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X,
      derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, mul_one,
      zero_add, sub_zero, eval_sub, eval_C]
    linear_combination -h₂

abbrev Tuple := ℝ × ℝ × ℝ × ℝ

noncomputable def tuple (c : Polynomial ℝ) (x : Tuple) : ℝ × ℝ :=
  KdVMomentum.momentum c ![x.1,x.2.1,x.2.2.1,x.2.2.2]

private noncomputable def toTuple : KdVMomentum.Phase →L[ℝ] Tuple :=
  (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod
    ((ContinuousLinearMap.proj 2).prod (ContinuousLinearMap.proj 3)))

theorem tuple_regular (c : Polynomial ℝ) (hm : c.Monic) (hd : c.natDegree = 5)
    (hreal : ∃ x y : ℝ, x < y ∧ c.derivative.derivative.eval x = 0 ∧
      c.derivative.derivative.eval y = 0)
    (x : Tuple) (hx : x.1^2-4*x.2.1<0) :
    Function.Surjective (fderiv ℝ (tuple c) x) := by
  by_contra hs
  let v : KdVMomentum.Phase := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  have he : toTuple v = x := rfl
  have hvc : (v 0)^2-4*v 1<0 := hx
  have htuple : DifferentiableAt ℝ (tuple c) x := by
    unfold tuple KdVMomentum.momentum KdVMomentum.reduced
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change DifferentiableAt ℝ (fun y : Tuple =>
      let w := y.1
      let z := y.2.1
      let p := y.2.2.1
      let q := y.2.2.2
      ((2*p*q+w*q^2)/2+
        (w^4-3*w^2*z+z^2+c.coeff 4*(-w^3+2*w*z)+c.coeff 3*(w^2-z)-c.coeff 2*w+c.coeff 1),
       (-p^2-2*w*p*q+(z-w^2)*q^2)/2-
        (w^3*z-2*w*z^2+c.coeff 4*(-w^2*z+z^2)+c.coeff 3*w*z-c.coeff 2*z+c.coeff 0))) x
    fun_prop
  have hcomp : tuple c ∘ toTuple = KdVMomentum.momentum c := by
    funext y
    change KdVMomentum.momentum c ![y 0,y 1,y 2,y 3] = KdVMomentum.momentum c y
    congr 1
    ext i
    fin_cases i <;> rfl
  have hchain : fderiv ℝ (KdVMomentum.momentum c) v =
      (fderiv ℝ (tuple c) x).comp toTuple := by
    rw [← hcomp, fderiv_comp]
    · rw [he, ContinuousLinearMap.fderiv]
    · simpa [he] using htuple
    · exact toTuple.differentiableAt
  have hn : ¬ Function.Surjective (fderiv ℝ (KdVMomentum.momentum c) v) := by
    rw [hchain]
    intro h
    apply hs
    intro y
    obtain ⟨u,hu⟩ := h y
    exact ⟨toTuple u,hu⟩
  obtain ⟨hq,hE⟩ := (KdVMomentum.classify_rank c hm hd v hvc).1.mp hn
  let r := KdVMomentum.root v
  let E := (KdVMomentum.momentum c v).1
  let J := (KdVMomentum.momentum c v).2
  have hsep := KdVMomentum.separation c hm hd v hvc
  rw [hq] at hsep
  exact no_affine_multiple c hm hd hreal E J r (KdVMomentum.root_im_pos v hvc).ne'
    ⟨by dsimp [E,J,r]; linear_combination hsep,
      by dsimp [E,r]; rw [hE]; ring⟩

end KdV
