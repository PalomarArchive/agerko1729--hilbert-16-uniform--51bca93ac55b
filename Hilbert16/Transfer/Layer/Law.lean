module

public import Hilbert16.Transfer.Layer.Region

@[expose] public section

/-! The speed of the resonant drift is an independent parameter.
It will be specialized to q exp(-q) along actual trajectories. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}

structure Law (P : Type*) where
  input : P → ℂ
  step : P → ℂ
  vel : P → ℂ
  field : Phase P × ℂ → ℂ
  width : ℝ
  radius : ℝ
  wpos : 0 < width
  wle : width ≤ 1
  rpos : 0 < radius

namespace Law

variable {L : Law P}

structure Valid (L : Law P) (p : P) : Prop where
  initial : AnalyticAt ℂ L.input p
  analytic : AnalyticAt ℂ L.step p
  current : AnalyticAt ℂ L.vel p
  small : ‖L.input p‖ ≤ L.radius/4
  vmax : ‖L.vel p‖ ≤ 2
  hol : ∀ {s a b z}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius →
    AnalyticAt ℂ L.field (((p,s),a,b),z)
  bound : ∀ {s a b z}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius →
    ‖L.field (((p,s),a,b),z)‖ ≤ L.radius/200
  origin : ∀ {s z}, s ∈ tube L.width → ‖z‖ ≤ L.radius → L.field (((p,s),0,0),z) = 0
  lip : ∀ {s a b z w}, s ∈ tube L.width → Good a b → ‖z‖ ≤ L.radius → ‖w‖ ≤ L.radius →
    ‖L.field (((p,s),a,b),z)-L.field (((p,s),a,b),w)‖ ≤ ‖z-w‖/200

def feed (L : Law P) (f : Phase P → ℂ) (x : Phase P) := L.field (x,f x)
def forcing (L : Law P) (f : Phase P → ℂ) (x : Phase P) := L.step x.1.1 * speed f x

def resonant (L : Law P) (f g : Phase P → ℂ) (x : Phase P) :=
  L.input x.1.1 - solve g ((x.1.1,0),1,x.2.1*x.2.2) + L.vel x.1.1 * drift f ((x.1.1,x.2.1*x.2.2),x.1.2)
def lift (L : Law P) (f g : Phase P → ℂ) := solve g + L.resonant f g
def picard (L : Law P) (U f : Phase P → ℂ) := L.lift (L.feed f) (L.feed f-U)
def next (L : Law P) (U : Phase P → ℂ) := AnalyticSeries.solution (L.picard U)

lemma lift_initial : L.lift f g ((p,0),1,b) = L.input p := by
  simp [lift,resonant,drift,line]

variable (h : L.Valid p) (hr : r ≤ L.width)
include h hr

lemma feed_good (hf : room p r L.radius f) : room p r (L.radius/200) (L.feed f) := by
  intro s hs
  have ht := Slow.tube_mono hr hs
  exact ⟨fun hu => (h.hol ht hu ((hf hs).bound hu)).comp_of_eq (analyticAt_id.prod ((hf hs).hol hu)) rfl,
    fun hu => h.bound ht hu ((hf hs).bound hu)⟩

lemma feed_diff (hf : room p r L.radius f) (hg : room p r L.radius g) (he : room p r M (f-g)) :
    room p r (M/200) (L.feed f-L.feed g) := fun _ hs =>
  ⟨((feed_good h hr hf).sub (feed_good h hr hg) hs).hol,fun hu =>
    (h.lip (Slow.tube_mono hr hs) hu ((hf hs).bound hu) ((hg hs).bound hu)).trans
    (div_le_div_of_nonneg_right ((he hs).bound hu) (by norm_num))⟩

lemma feed_zero (hf : room p r L.radius f) (hs : s ∈ tube r) : L.feed f ((p,s),0,0) = 0 :=
  h.origin (Slow.tube_mono hr hs) ((hf hs).bound (Good.unit (by norm_num) (by norm_num)))

variable (hp : 0 < r) (hf : room p r M f) (hg : room p r N g)
include hp hf hg

lemma resonant_good : room p r (L.radius/4+16*N+8*M) (L.resonant f g) := by
  intro s hs
  have hi := hg (Slow.tube_zero hp)
  constructor
  · intro a b ht
    have he : AnalyticAt ℂ (fun x : Phase P => x.1.1) ((p,s),a,b) := analyticAt_fst.comp analyticAt_fst
    have hv : AnalyticAt ℂ (fun x : Phase P => x.2.1*x.2.2) ((p,s),a,b) :=
      (analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd)
    exact ((h.initial.comp_of_eq he rfl).sub ((hi.inverse.hol ht.base).comp_of_eq
      ((he.prod analyticAt_const).prod (analyticAt_const.prod hv)) rfl)).add
      ((h.current.comp_of_eq he rfl).mul ((hf.drift_hol hs ht.both).comp_of_eq
        ((he.prod hv).prod (analyticAt_snd.comp analyticAt_fst)) rfl))
  intro a b ht
  unfold resonant
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h.small (hi.inverse.bound ht.base))) ?_)
  rw [norm_mul]
  exact (mul_le_mul h.vmax (hf.drift_bound (hr.trans L.wle) hs ht.both) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

lemma lift_good : room p r (L.radius/4+32*N+8*M) (L.lift f g) := by
  intro s hs
  have hi := resonant_good h hr hp hf hg hs
  exact ⟨fun ht => ((hg hs).inverse.hol ht).add (hi.hol ht),
    fun ht => (norm_add_le _ _).trans ((add_le_add ((hg hs).inverse.bound ht) (hi.bound ht)).trans_eq (by ring))⟩

theorem lift_diff {f' g' : Phase P → ℂ} {M' N' d e : ℝ}
    (hf' : room p r M' f') (hg' : room p r N' g') (hu : room p r d (f-f')) (hv : room p r e (g-g')) :
    room p r (32*e+8*d) (L.lift f g - L.lift f' g') := by
  intro s hs
  refine ⟨((lift_good h hr hp hf hg).sub (lift_good h hr hp hf' hg') hs).hol,?_⟩
  intro a b ht
  have hz := Slow.tube_zero hp
  have he : (L.lift f g - L.lift f' g') ((p,s),a,b) =
      (solve (g-g') ((p,s),a,b)-solve (g-g') ((p,0),1,a*b)) + L.vel p*drift (f-f') ((p,a*b),s) := by
    rw [(hg hs).solve_sub (hg' hs) ht,(hg hz).solve_sub (hg' hz) ht.base,hf.drift_sub hf' hs ht.both]
    simp only [lift,resonant,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le _ _).trans ((add_le_add ((hv hs).inverse.bound ht) ((hv hz).inverse.bound ht.base)).trans_eq (by ring))
  rw [norm_mul]
  exact (mul_le_mul h.vmax (hu.drift_bound (hr.trans L.wle) hs ht.both) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end Law
end Hilbert16.Transfer.Layer

