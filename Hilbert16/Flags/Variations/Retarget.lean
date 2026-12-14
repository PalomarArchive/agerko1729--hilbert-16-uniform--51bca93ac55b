module

public import Hilbert16.Flags.Segment.Drift
public import Hilbert16.Flags.Segment.Lens
public import Hilbert16.Flags.FrozenRing

@[expose] public section

/-! A single independent target family records every vector
displacement up to a high power of the imaginary height. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
  {P : L.TargetFamily m B («Y»:=ι→ℂ)} {Q : β → Gaussian.Request ι d}
  [l.NeBot] (hc : L.FreezeContext M y bg)
attribute [local irreducible] sampleBorder

open Asymptotics
namespace TargetFamily
variable (P bg) (w : β → (ι→ℂ))

def retarget : L.TargetFamily m B («Y»:=ι→ℂ) :=
  { P with ord := w
           background := fun x j z => if z=P.place x ∧ z.im ≠ 0 then bg j (w x) else P.background x j z }

local notation "U" => P.retarget bg w
def alter (Q : β → Gaussian.Request ι d) (x : β) := { Q x with target := w x }

omit [l.NeBot] [Fintype ι] in
lemma retarget_real (x : β) (j : Fin (n+1)) (t : ℝ) : (U).background x j t = P.background x j t := by
  simp [retarget]

variable {P bg w}
omit [l.NeBot] in
lemma Reaches.retarget {x : β} {u v : Y} (h : P.Reaches bg x u v)
    (h₀ : (P.place x).im = 0 → w x = P.ord x) : (U).Reaches bg x u v := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_⟩
  · by_cases hz : (P.place x).im = 0
    · simpa [TargetFamily.retarget,hz,h₀ hz] using h.target j hj
    simp [TargetFamily.retarget,hz]
  · rw [P.retarget_real];exact h.center j hj
  rw [funext (P.retarget_real bg w x j)];exact h.speed j hj

include hc
theorem TargetJets.retarget (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
    {k : ℕ} (hd : d ≤ k) (hw : ∀ᶠ x in m,‖w x-P.ord x‖ ≤ |(P.place x).im|^(k+3)) :
    (U).TargetJets bg (alter w Q) ∧ Gaussian.Request.Receding (alter w Q) y (C+1) m ∧
      P.Shift U k ∧ (U).point =ᶠ[m] fun x => L.rebuild bg ((P.point x).1,w x) := by
  have hr : ∀ᶠ x in m,(U).Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)) := by
    filter_upwards [h.reach,hw] with x hx hw
    refine hx.retarget fun hz => ?_
    rw [hz,abs_zero,zero_pow (by omega)] at hw
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hw)
  have hv : ((U).ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)) :=
    IsBigO.of_bound 1 (by
      filter_upwards [hw] with x hx
      simpa [TargetFamily.retarget,Real.norm_eq_abs] using hx)
  refine ⟨⟨h.pos,h.place,.of_forall fun _ => rfl,hr⟩,⟨ht.value,ht.jets,ht.height,?_⟩,h.compare_shift («U»:=P.retarget bg w) ht hc.analytic rfl rfl hr k hv,?_⟩
  · have hz := ht.height.abs
    rw [abs_zero] at hz
    filter_upwards [hw,h.place,h.target,ht.accurate,hz.eventually_le_const one_pos] with x hw he hu ha hb
    change ‖w x-(Q x).taylor‖ ≤ (C+1)*|(Q x).place.im|^(d+3)
    rw [← he,← hu] at hw
    have hh := hw.trans (pow_le_pow_of_le_one (abs_nonneg _) hb (Nat.add_le_add_right hd 3))
    rw [add_mul,one_mul,add_comm (C*_)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh ha)
  filter_upwards [hr,h.reach] with x hx hy
  have hh : L.Balanced bg ((U).point x) := by rw [hx.point];exact L.joint_balanced _ _ _
  refine hh.unique (L.rebuild_balanced _ _) rfl fun j hj => ?_
  change Complex.exp (L.path (P.anchor x) ((U).background x) j (P.place x)) = _
  rw [L.free_path_independent _ _ (P.background x) _ hj]
  exact (L.regenerated_free bg hj ((P.point x).1,w x)).symm

end TargetFamily
end Hilbert16.Flags.Layout



