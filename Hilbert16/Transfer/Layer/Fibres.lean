module

public import Hilbert16.Transfer.Layer.Rotate

@[expose] public section

/-! The disc with a separate bound on the product is invariant
under rotation and admits the initial section (1,ab). -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

structure Good (a b : ℂ) : Prop where
  lhs : ‖a‖ < 2
  rhs : ‖b‖ < 2
  both : ‖a*b‖ < 2

variable {p : P} {M N : ℝ} {f g : Space P → ℂ} {a b : ℂ}

lemma Good.unit (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : Good a b :=
  ⟨ha.trans_lt (by norm_num),hb.trans_lt (by norm_num),by
    rw [norm_mul]; exact ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb).trans_lt (by norm_num)⟩

lemma Good.one (hb : ‖b‖ < 2) : Good 1 b := ⟨by norm_num,hb,by simpa using hb⟩
lemma Good.base (h : Good a b) : Good 1 (a*b) := .one h.both

lemma rotate_prod (a b : ℂ) (t : Time) : (a*reverse t)*(b*circle t) = a*b := by
  rw [mul_mul_mul_comm,reverse_circle,mul_one]

lemma Good.rotate (h : Good a b) (t : Time) : Good (a*reverse t) (b*circle t) :=
  ⟨by simpa using h.lhs,by simpa using h.rhs,by rw [rotate_prod]; exact h.both⟩

structure Fibre (p : P) (M : ℝ) (f : Space P → ℂ) : Prop where
  hol : ∀ {a b}, Good a b → AnalyticAt ℂ f (p,a,b)
  bound : ∀ {a b}, Good a b → ‖f (p,a,b)‖ ≤ M

lemma read_congr {x : Space P} (h : ∀ t, AnalyticAt ℂ f (rotate x t)) (u : Arc)
    (he : ∀ t, f (rotate x t) = u t) : read f x = u :=
  ContinuousMap.ext fun t => (read_eq h t).trans (he t)

lemma read_sub {x : Space P} (h : ∀ t, AnalyticAt ℂ f (rotate x t))
    (k : ∀ t, AnalyticAt ℂ g (rotate x t)) : read (f-g) x = read f x-read g x :=
  read_congr (fun t => (h t).sub (k t)) _ fun t => by rw [ContinuousMap.sub_apply,read_eq h,read_eq k]; rfl

lemma mean_sub {x : Space P} {v : Arc} (h : ∀ t, AnalyticAt ℂ f (rotate x t))
    (k : ∀ t, AnalyticAt ℂ g (rotate x t)) : mean v (f-g) x = mean v f x-mean v g x := by
  rw [mean,read_sub h k,mul_sub,map_sub]; rfl

lemma constant {f : ℝ → ℂ} (h : ∀ t : Time, HasDerivAt f 0 (t:ℝ)) (t : Time) : f t = f 0 := by
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (t:ℝ)) (f := f)
    (f' := fun _ => (0:ℂ)) (fun s hs => by
      rw [uIcc_of_le t.2.1] at hs
      exact h ⟨s,hs.1,hs.2.trans t.2.2⟩) intervalIntegrable_const
  simpa [sub_eq_zero] using hd.symm

namespace Fibre
variable (h : Fibre p M f)
include h

lemma nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bound (Good.one (b := 0) (by norm_num)))

lemma sub (k : Fibre p N g) : Fibre p (M+N) (f-g) :=
  ⟨fun h' => (h.hol h').sub (k.hol h'),fun h' => (norm_sub_le _ _).trans (add_le_add (h.bound h') (k.bound h'))⟩

lemma spin (hs : Good a b) (t : Time) : AnalyticAt ℂ f (rotate (p,a,b) t) := h.hol (hs.rotate t)

lemma weighted (v : Arc) (hv : ∀ t, ‖v t‖ ≤ N) : Fibre p (N*M) (mean v f) := by
  refine ⟨fun hs => mean_hol (h.spin hs),fun hs => ?_⟩
  have hn := (norm_nonneg _).trans (hv left)
  refine (integral_bound _).trans ((ContinuousMap.norm_le _ (mul_nonneg hn h.nonneg)).mpr fun t => ?_)
  rw [ContinuousMap.mul_apply,read_eq (h.spin hs),norm_mul]
  exact mul_le_mul (hv t) (h.bound (hs.rotate t)) (norm_nonneg _) hn

lemma average : Fibre p M (avg f) := by
  simpa [avg] using h.weighted 1 (N := 1) (by simp)

lemma primitive : Fibre p (8*M) (raw f) := by
  refine h.weighted _ (fun t => ?_)
  rw [ContinuousMap.smul_apply,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ramp t)).trans norm_turn

lemma inverse : Fibre p (16*M) (solve f) := by
  rw [show 16*M=8*M+8*M by ring]
  exact h.primitive.sub h.primitive.average

lemma invariant {q : ℂ} (hs : ∀ t : Time, Good (a*Complex.exp (-q*t)) (b*Complex.exp (q*t))) (t : Time) :
    avg f (flow q (p,a,b) t) = avg f (p,a,b) := by
  have hd (w : Time) : HasDerivAt (fun s : ℝ => avg f (flow q (p,a,b) s)) 0 (w:ℝ) := by
    have hi := along (q := q) (x := (p,a,b)) (t := w) (h.average.hol (hs w))
    have he : lie (avg f) (flow q (p,a,b) w) = 0 := avg_lie (h.spin (hs w))
    rwa [he,mul_zero] at hi
  simpa using constant hd t

lemma stationary (hs : Good a b) (t : Time) : avg f (rotate (p,a,b) t) = avg f (p,a,b) := by
  rw [← flow_rotate]
  refine h.invariant (fun w => ?_) t
  simpa [circle,reverse,wave_apply] using hs.rotate w

lemma idempotent (hs : Good a b) : avg (avg f) (p,a,b) = avg f (p,a,b) := by
  have he : read (avg f) (p,a,b) = ContinuousMap.const Time (avg f (p,a,b)) :=
    read_congr (h.average.spin hs) _ (h.stationary hs)
  change integral (1*_) = _
  rw [he,one_mul,integral_const]

lemma solve_avg (hs : Good a b) : avg (solve f) (p,a,b) = 0 := by
  rw [avg,solve,mean_sub (h.primitive.spin hs) (h.primitive.average.spin hs)]
  exact sub_eq_zero.mpr (h.primitive.idempotent hs).symm

lemma solve_lie (hs : Good a b) : lie (solve f) (p,a,b) = f (p,a,b)-avg f (p,a,b) := by
  rw [lie,solve,fderiv_sub (h.primitive.hol hs).differentiableAt (h.primitive.average.hol hs).differentiableAt,sub_apply]
  change lie (raw f) _ - lie (avg (raw f)) _ = _
  rw [avg_lie (h.primitive.spin hs),raw_lie (h.spin hs),sub_zero]

lemma solve_sub (k : Fibre p N g) (hs : Good a b) :
    solve (f-g) (p,a,b) = solve f (p,a,b)-solve g (p,a,b) := by
  have hr {a b} (ht : Good a b) : raw (f-g) (p,a,b) = raw f (p,a,b)-raw g (p,a,b) :=
    mean_sub (h.spin ht) (k.spin ht)
  have hp : read (raw (f-g)) (p,a,b) = read (raw f) (p,a,b)-read (raw g) (p,a,b) := by
    refine read_congr ((h.sub k).primitive.spin hs) _ (fun t => ?_)
    rw [ContinuousMap.sub_apply,read_eq (h.primitive.spin hs),read_eq (k.primitive.spin hs)]
    exact hr (hs.rotate t)
  simp only [solve,Pi.sub_apply,avg,mean,one_mul,hr hs,hp,map_sub]
  ring

end Fibre
end Hilbert16.Transfer.Layer

