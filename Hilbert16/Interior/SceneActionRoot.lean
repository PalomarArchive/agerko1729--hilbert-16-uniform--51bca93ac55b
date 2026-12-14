module

public import Hilbert16.Interior.SceneActionFrame

@[expose] public section

/-! # Logarithmic action for a large weighted damping term -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.ActionRoot
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
    (D : Root.Normal r l f p y) {U : Generic (RegularField d)}
    {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {b : Bool} (A : Action.Data D.clock U a B t)

def clock (x : Point (RegularField d)) :=
  sign (!A.e)*(Real.log (A.k x.1)+(l:ℝ)*D.clock.time (a x.1) (t x))

theorem action {x : Point (RegularField d)} (hp : 0 < A.k x.1) :
    Additive.action (!A.e) (clock D A x) = A.w x := by
  have he (e : Bool) (t : ℝ) : Additive.slope e (sign e*t) = t := by cases e <;> simp [Additive.slope,sign]
  rw [Additive.action,clock,he,Real.exp_add,Real.exp_log hp]
  rfl

def initial (x : RegularField d) : Space Q n :=
  ((a x).1,fun i => (a x).2 i * Real.exp (-(r i/l:ℚ)*Real.log (A.k x)))

def weights (i : Fin n) := orient (!A.e) (r i / l)

theorem weight_ne (hr : ∀ i, r i ≠ 0) (i : Fin n) : weights D A i ≠ 0 :=
  orient_ne (div_ne_zero (hr i) A.active) _

theorem profiles (x : Point (RegularField d)) :
    monomials (weights D A) (initial D A x.1) (clock D A x) =
      warp r D.clock.g (Damping.arg r a t x) := by
  unfold Damping.arg
  rw [warp_monomials]
  unfold weights clock
  rw [orient_profiles]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [monomials,Correction.time,initial,mul_assoc,← Real.exp_add,Rat.cast_div]
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast A.active
  congr 2
  field_simp
  ring

theorem dt {x : Point (RegularField d)} (ht : Smooth t x)
    (h : D.clock.At (Damping.arg r a t x)) (v : Plane) :
    speed (clock D A) x v = sign (!A.e)*(l:ℝ)*D.clock.rate (Damping.arg r a t x)*speed t x v := by
  have he := ((((D.clock.time_deriv h).const_mul (l:ℝ)).const_add (Real.log (A.k x.1))).const_mul (sign (!A.e)))
  have hh := ht.change (v := v)
    (f := fun u s => sign (!A.e)*(Real.log (A.k u)+(l:ℝ)*D.clock.time (a u) s)) he
  unfold clock Damping.arg
  simpa only [mul_assoc] using hh

variable [FiniteDimensional ℝ Q]

theorem realized (ht : Realized U t) : Realized U (clock D A) := by
  have hc := Damping.represent_time D true ht A.point
  have hp := Realized.parameter U (fun x => Real.log (A.k x))
  have he := (hp.pair hc).map (v := fun x : Plane => sign (!A.e)*(x.1+(l:ℝ)*x.2))
    ((Bridge.Code.const _).mul (Bridge.Code.first.add ((Bridge.Code.const _).mul .second)))
    fun _ => analyticAt_const.mul (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd))
  exact he.congr (.of_forall fun x => by simp [clock,Damping.time,Damping.clock,sign])

theorem frame (H : LocalFrame U t z b) (hs : Tendsto z U.tested (𝓝 y))
    (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x) :
    ∃ i, LocalFrame U (clock D A) (Damping.state D a t z) i := by
  obtain ⟨i,hi⟩ := Action.sign_positive (mul_ne_zero (Action.sign_nonzero (!A.e)) (show (l:ℝ) ≠ 0 by exact_mod_cast A.active))
  have hj := Damping.frame D H A.point hs ht true
  have hh := A.point.eventually D.clock.near
  refine ⟨Damping.flip i b,realized D A H.clock,hj.state,H.vertical,?_,?_⟩
  · filter_upwards [ht,hh,H.inc] with x hx he hp
    rw [dt D A hx.1 he,Damping.flipped]
    convert mul_pos (mul_pos hi he.positive) hp using 1; ring
  filter_upwards [ht,hh,hj.cross] with x hx he hc
  obtain ⟨v,hv,hz⟩ := hc
  rw [Damping.dt D true hx.1 he] at hv
  have h₀ := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (Action.sign_nonzero _) he.positive.ne')
  exact ⟨v,by rw [dt D A hx.1 he,h₀,mul_zero],hz⟩

end Hilbert16.Interior.Scene.ActionRoot
