module

public import Hilbert16.Interior.SceneStraight

@[expose] public section

/-! # Damped terminal labels at simple roots with constant gain -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ}

namespace Damping
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) {a : RegularField d → Space Q n} {b : Bool}
  (H : LocalFrame U t z b) (hl : Tendsto (arg r a t) U.tested (𝓝 (p,0)))
  (hs : Tendsto z U.tested (𝓝 y)) (ht : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x)

def flip (e b : Bool) := if e then b else !b

theorem flipped (e b : Bool) (x : Point (RegularField d)) :
    speed t x (oriented (flip e b) x.1.V x.2) = sign e*speed t x (oriented b x.1.V x.2) := by
  cases e <;> cases b <;> simp [flip,oriented,speed_neg,sign]

include H hl hs ht in
theorem frame (e : Bool) : LocalFrame U (time D e a t) (state D a t z) (flip e b) := by
  have hg := hl.prodMk_nhds hs
  have ha := hg.eventually D.near
  refine ⟨represent_time D e H.clock hl,represent_state D H.clock H.state hl hs,H.vertical,?_,?_⟩
  · filter_upwards [ha,ht,H.inc] with x h hh hp
    rw [dt D e hh.1 h.regular,flipped]
    cases e <;> simpa [sign] using mul_pos h.regular.positive hp
  filter_upwards [ha,ht,H.cross,hg.eventually (change_cross D.root)] with x h hh hv he
  exact cross D e hh.1 hh.2 h hv he

include H hl hs ht D in
theorem cover (hr : ∀ i, r i ≠ 0) {B : RegularField d → ℝ} (hp : ∀ᶠ x in U.tested, 0 < B x.1)
    (h : l = 0)
    (he : ∀ᶠ x in U.tested, speed z x (x.1.V x.2) =
      (B x.1*Real.exp ((l:ℝ)*t x))*f (arg r a t x,z x)*speed t x (x.1.V x.2)) : covered U := by
  obtain ⟨e,h₀⟩ := orientation D
  obtain ⟨R,hR⟩ := invariant_at D.clock
  let q := fun x => ((a x).1,(a x).2,amount e l (B x) (R (a x)))
  let F := damp D hr e
  let T := time D e a t
  let Z := state D a t z
  have hc : ∀ᶠ x in U.tested, D.clock.invariant 1 (a x.1) (t x) = R (a x.1) :=
    (hl.eventually hR).mono fun x h => h (a x.1) (t x) rfl
  have hk := (hl.prodMk_nhds hs).eventually D.near
  have hm : ∀ᶠ x in U.tested, 0 < (q x.1).2.2 := by
    have hd := ((D.clock.analytic_unit.continuousAt.tendsto.comp hl).const_mul (-sign e)).eventually_const_lt h₀
    filter_upwards [hc,hp,hd] with x hc hp hd
    change 0 < amount e l (B x.1) (R (a x.1))
    rw [amount,ite_eq_left h,← hc,zero_invariant D h]
    exact mul_pos hp hd
  have hz : Tendsto Z U.tested (𝓝 0) := by
    rw [← change_anchor D.root]
    exact D.root.hψ.continuousAt.tendsto.comp (hl.prodMk_nhds hs)
  have hw := (analytic_warp r D.clock.analytic_g).continuousAt.tendsto.comp hl
  rw [warp_zero] at hw
  have hi : Tendsto (argument F.toBox q T Z) U.tested (𝓝 (p,0,0)) := by
    refine (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds hz)).congr' (.of_forall fun x => ?_)
    exact Prod.ext rfl (Prod.ext (input D hr e (a x.1) _ (t x)).symm rfl)
  have hb : F.weighted = false := by simp [F,damp,box,h,orient]
  refine (frame D H hl hs ht e).root F q (box_grid _ (fun i => orient_ne (hr i) e) (orient e l) (force D e)) (analytic_force D e) (analytic_unit D e) (unit_positive D e h₀) hi hm hb ?_
  filter_upwards [hk,hc,ht,he,hl.fst_nhds.eventually D.zero] with x h hc ht he hz
  change speed Z x _ = (damp D hr e).velocity ((a x.1).1,(a x.1).2,amount e l (B x.1) (R (a x.1)))
    (clock D e (a x.1) (t x)) (Z x)*speed T x _
  rw [velocity D hr e _ _ _ _ _ h.regular hc (hz (Z x) 0).2]
  exact relation D e ht.1 ht.2 h _ he

end Damping

end Hilbert16.Interior.Scene
