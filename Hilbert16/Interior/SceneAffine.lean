module

public import Hilbert16.Interior.SceneLineData

@[expose] public section

/-! # Passages with a positive affine speed parameter and vanishing residual -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Affine
open Dulac Diagonal TwoClock

variable {Q : Type} {m n : ℕ}

theorem slide_zero (u : Fin m → ℚ) (β : Fin n → ℚ) (x : W Q m n) : slide u β x 0 = x := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;> simp [slide,monomials]

theorem near_anchor [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : Q} {O : Domain Q} (ho : p ∈ O.U) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ w : W Q m n in 𝓝 ((p,0),0), w.1.1 ∈ O.U ∧ ‖w.1.2‖ < d ∧ ‖w.2‖ < δ := by
  have h := (tendsto_id : Tendsto id (𝓝 (((p,0),0) : W Q m n)) (𝓝 (((p,0),0) : W Q m n)))
  exact (h.fst_nhds.fst_nhds.eventually (O.isOpen.mem_nhds ho)).and
    ((h.fst_nhds.snd_nhds.norm.eventually_lt_const (by simpa using hd)).and
     (h.snd_nhds.norm.eventually_lt_const (by simpa using hδ)))

variable {d : ℕ} (U : Generic (RegularField d))

structure Data where
  t : Reading d
  v : Reading d
  b : Bool
  frame : LocalFrame U t v b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : RegularField d → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (v x)) U.tested (𝓝 ((p,0),0))
  σ : ℝ
  c : RegularField d → ℝ
  l : ℝ
  positive : ∀ᶠ x in U.tested, 0 < c x.1
  speed_limit : Tendsto (fun x => c x.1) U.tested (𝓝 l)
  active : σ ≠ 0
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, (r i:ℝ)+(β i:ℝ)*σ*l ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let w := current u r β (a x.1) (t x) (v x)
    speed v x (x.1.V x.2) = (σ*c x.1+(F w-F (reset w)))*speed t x (x.1.V x.2)

namespace Data
variable {U} (A : Data U)

def C := cone A.u A.r A.β A.σ A.l A.quick
def atPoint (x : Point (RegularField d)) := current A.u A.r A.β (A.a x.1) (A.t x) (A.v x)
def err (x : Point (RegularField d)) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
def angle (p : RegularField d) := A.σ*A.c p
def dev := residual A.t A.v A.angle 0
def w (x : Point (RegularField d)) := oriented A.b x.1.V x.2

theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr

theorem relation : ∀ᶠ x in U.tested, speed A.v x (A.w x) = (A.angle x.1+A.err x)*speed A.t x (A.w x) :=
  A.motion.mono fun _ h => orient_speed h A.b

theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.w x) = A.err x*speed A.t x (A.w x) := by
  filter_upwards [A.smooth,A.relation] with x hs he
  refine ⟨hs.1.residual _ _ hs.2,?_⟩
  rw [dev,speed_residual _ _ hs.1 hs.2,he]
  ring

theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.w x)| ≤ speed g x (A.w x) := by
  let z := fun x => speed A.t x (A.w x)
  have h := (A.speed_limit.const_mul A.σ).add A.error_limit
  rw [add_zero] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.w x)+(A.β i:ℝ)*speed A.v x (A.w x))/z x) U.tested (𝓝 l) := by
    refine ⟨_,A.quick i,?_⟩
    have hh := (h.const_mul (A.β i:ℝ)).const_add (A.r i:ℝ)
    rw [← mul_assoc] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.frame.inc] with x hx hz
    rw [hx,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.v A.limit.snd_nhds
    ((A.smooth.and A.frame.inc).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.t x (A.w x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2

end Data
end Hilbert16.Interior.Scene.Affine

