module

public import Hilbert16.Transfer.Layer.Divide

@[expose] public section

/-! Parameterwise estimates for differentiation and periodic integration. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
open AnalyticSeries (Bounded)

abbrev Phase (P : Type*) := Space (P × ℂ)
def box (U : Set P) (r : ℝ) := {w : Phase P | w.1.1 ∈ U ∧ w.1.2 ∈ tube r ∧ Good w.2.1 w.2.2}

lemma good_open : IsOpen {w : ℂ × ℂ | Good w.1 w.2} := by
  have he : {w : ℂ × ℂ | Good w.1 w.2} =
      {w | ‖w.1‖ < 2} ∩ ({w | ‖w.2‖ < 2} ∩ {w | ‖w.1*w.2‖ < 2}) := by
    ext w; exact ⟨fun h => ⟨h.lhs,h.rhs,h.both⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [he]
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_fst.mul continuous_snd).norm continuous_const))

omit [NormedSpace ℂ P] in
lemma box_open {U : Set P} (ho : IsOpen U) (r) : IsOpen (box U r) :=
  (ho.preimage (continuous_fst.comp continuous_fst)).inter
    (((Slow.tube_open r).preimage (continuous_snd.comp continuous_fst)).inter (good_open.preimage continuous_snd))

def speed (f : Phase P → ℂ) (w : Phase P) := fderiv ℂ f w ((0,1),0)
def slice (f : Phase P → ℂ) (w : (P × ℂ) × ℂ) := divided f ((w.1.1,w.2),w.1.2)
def drift (f : Phase P → ℂ) := ODE.line (slice f)
def room (p : P) (r M : ℝ) (f : Phase P → ℂ) := ∀ ⦃s⦄, s ∈ tube r → Fibre (p,s) M f

variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}

lemma speed_hol {w : Phase P} (h : AnalyticAt ℂ f w) : AnalyticAt ℂ (speed f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ (((0,1),0):Phase P)).analyticAt _).comp h.fderiv

lemma speed_deriv (h : AnalyticAt ℂ f ((p,s),a,b)) :
    HasDerivAt (fun t => f ((p,t),a,b)) (speed f ((p,s),a,b)) s :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_const s p).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s (a,b)))

lemma speed_sub {w : Phase P} (h : AnalyticAt ℂ f w) (k : AnalyticAt ℂ g w) :
    speed (f-g) w = speed f w-speed g w := by
  simp [speed,fderiv_sub h.differentiableAt k.differentiableAt]

lemma avg_speed (h : Fibre (p,s) M f) (ht : Good a b) :
    speed (avg f) ((p,s),a,b) = avg (speed f) ((p,s),a,b) := by
  have he : read (speed f) ((p,s),a,b) = fderiv ℂ (read f) ((p,s),a,b) ((0,1),0) := by
    refine read_congr (fun t => speed_hol (h.spin ht t)) _ (fun t => ?_)
    rw [read_deriv (h.spin ht)]
    simp [speed,rotate_apply]
    rfl
  rw [speed,avg,mean_deriv (h.spin ht),avg,mean,he]

lemma room_box {U : Set P} : (∀ p ∈ U, room p r M f) ↔ Bounded (box U r) M f := by
  constructor
  · intro h
    exact ⟨fun _ ht => (h _ ht.1 ht.2.1).hol ht.2.2,fun _ ht => (h _ ht.1 ht.2.1).bound ht.2.2⟩
  exact fun h _ hp _ hs => ⟨fun ht => h.hol _ ⟨hp,hs,ht⟩,fun ht => h.norm _ ⟨hp,hs,ht⟩⟩

namespace room
variable (h : room p r M f)
include h

lemma widen (hm : M ≤ N) : room p r N f :=
  fun _ hs => ⟨(h hs).hol,fun ht => ((h hs).bound ht).trans hm⟩

lemma restrict {d : ℝ} (hd : d ≤ r) : room p d M f := fun _ hs => h (Slow.tube_mono hd hs)

lemma sub (k : room p r N g) : room p r (M+N) (f-g) := fun _ hs => (h hs).sub (k hs)

lemma nonneg (hr : 0 < r) : 0 ≤ M := (h (Slow.tube_zero hr)).nonneg

lemma speeds {c d : ℝ} (hd : 0 < d) (he : c+d ≤ r) : room p c (M/d) (speed f) := by
  intro s hs
  have hv := h (Slow.tube_mono (by linarith) hs)
  refine ⟨fun ht => speed_hol (hv.hol ht),fun ht => ?_⟩
  rw [← (speed_deriv (hv.hol ht)).deriv]
  exact Slow.cauchy hd fun _ hz => ⟨(speed_deriv ((h (Slow.tube_loss he hs hz)).hol ht)).differentiableAt,
    (h (Slow.tube_loss he hs hz)).bound ht⟩

lemma slice_hol (hs : s ∈ tube r) (hb : ‖b‖ < 2) : AnalyticAt ℂ (slice f) ((p,b),s) :=
  ((h hs).divided_hol hb).comp_of_eq
    (((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod (analyticAt_snd.comp analyticAt_fst)) rfl

lemma drift_hol (hs : s ∈ tube r) (hb : ‖b‖ < 2) : AnalyticAt ℂ (drift f) ((p,b),s) :=
  line_hol (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)

lemma drift_deriv (hs : s ∈ tube r) (hb : ‖b‖ < 2) :
    HasDerivAt (fun s => drift f ((p,b),s)) (divided f ((p,s),b)) s :=
  line_deriv (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)

lemma drift_bound (hr : r ≤ 1) (hs : s ∈ tube r) (hb : ‖b‖ < 2) : ‖drift f ((p,b),s)‖ ≤ 4*M := by
  have he := line_bound (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb)
    (fun t => (h (Slow.tube_mul_time hs t)).divided_bound hb)
  exact he.trans ((mul_le_mul_of_nonneg_right (Slow.tube_bound hr hs) (mul_nonneg (by norm_num) (h hs).nonneg)).trans_eq (by ring))

lemma drift_sub (k : room p r N g) (hs : s ∈ tube r) (hb : ‖b‖ < 2) :
    drift (f-g) ((p,b),s) = drift f ((p,b),s)-drift g ((p,b),s) := by
  have he : pull clock (slice (f-g)) ((p,b),s) = pull clock (slice f) ((p,b),s)-pull clock (slice g) ((p,b),s) := by
    refine ContinuousMap.ext fun t => ?_
    rw [ContinuousMap.sub_apply,pull_eq (fun t => (h.sub k).slice_hol (Slow.tube_mul_time hs t) hb),
      pull_eq (fun t => h.slice_hol (Slow.tube_mul_time hs t) hb),pull_eq (fun t => k.slice_hol (Slow.tube_mul_time hs t) hb)]
    exact (h (Slow.tube_mul_time hs t)).divided_sub (k (Slow.tube_mul_time hs t)) hb
  simp [drift,line,ODE.mean,he,mul_sub]

end room
end Hilbert16.Transfer.Layer

