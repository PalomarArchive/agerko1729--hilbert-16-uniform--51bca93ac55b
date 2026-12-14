module

public import Hilbert16.Transfer.Layer.Order

@[expose] public section

/-! On a true layer orbit, integrating the resonant equation cancels
the projected forcing exactly. Only the last slow derivative remains. -/

noncomputable section
namespace Hilbert16.Transfer.Layer
open Set Filter Topology ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
open Slow (tube)
variable {p : P} {M N r : ℝ} {f g : Phase P → ℂ} {s a b : ℂ}

def path (p : P) (q : ℂ) (t : ℂ) := flow q ((p,t),1,Complex.exp (-q)) t

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_eq (p : P) (q t : ℂ) : path p q t = ((p,t),Complex.exp (-q*t),Complex.exp (-q*(1-t))) := by
  simp [path,flow,← Complex.exp_add,mul_sub]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_prod (p : P) (q t : ℂ) : (path p q t).2.1*(path p q t).2.2 = Complex.exp (-q) := by
  rw [path_eq,← Complex.exp_add]
  congr 1
  ring

variable {q : ℂ}

lemma layer_norm (q : ℂ) (t : ℝ) : ‖Complex.exp (-q*(t:ℂ))‖ = Real.exp (-q.re*t) := by
  simp [Complex.norm_exp,Complex.mul_re]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_unit (hq : 0 ≤ q.re) (t : Time) : ‖(path p q t).2.1‖ ≤ 1 ∧ ‖(path p q t).2.2‖ ≤ 1 := by
  rw [path_eq,show (1:ℂ)-(t:ℝ) = ↑(1-(t:ℝ)) by push_cast; rfl,layer_norm,layer_norm]
  simp only [Real.exp_le_one_iff]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) t.2.1,
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr t.2.2)⟩

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma path_good (hq : 0 ≤ q.re) (t : Time) : Good (path p q t).2.1 (path p q t).2.2 :=
  .unit (path_unit hq t).1 (path_unit hq t).2

lemma path_deriv {t : ℝ} (hf : AnalyticAt ℂ f (path p q t)) :
    HasDerivAt (fun t : ℝ => f (path p q t)) (speed f (path p q t)+q*lie f (path p q t)) t := by
  have hv : HasDerivAt (path p q) (((0,1),0)+q • dir (path p q t)) (t:ℂ) := by
    refine (((hasDerivAt_const (t:ℂ) p).prodMk (hasDerivAt_id' (t:ℂ))).prodMk
      (((((hasDerivAt_id' (t:ℂ)).const_mul (-q)).cexp).const_mul 1).prodMk
      ((((hasDerivAt_id' (t:ℂ)).const_mul q).cexp).const_mul (Complex.exp (-q))))).congr_deriv ?_
    simp [dir,path,flow,mul_comm,mul_assoc]
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) hv
  exact (hd.comp_of_eq t (ofReal_deriv t) rfl).congr_deriv (by simp [speed,lie])

namespace Law

variable {L : Law P}
namespace Order
variable {j : ℕ} (h : L.Order p j) (hq : 0 ≤ q.re) (hv : L.vel p = q*Complex.exp (-q))
include h hq hv

lemma drift_path (t : Time) :
    avg (speed (L.profile j)) (path p q t) = q*avg (L.feed (L.profile j)) (path p q t) := by
  have ht := path_good (p := p) hq t
  have hs := Slow.tube_time (half_pos L.wpos) t
  have he := feed_good h.valid (half_le_self L.wpos.le) h.bound hs
  have hi := he.invariant (q := q) (a := 1) (b := Complex.exp (-q)) (fun w => path_good (p := p) hq w) t
  have hd := he.divided_eq ht.both
  rw [feed_zero h.valid (half_le_self L.wpos.le) h.bound hs,sub_zero,path_prod,cross,← hi] at hd
  have hh := h.drift_eq hs ht
  rw [path_prod,hv,mul_assoc,hd] at hh
  exact hh

variable (hi : q*L.step p = 1)
include hi

lemma path_identity (t : Time) :
    HasDerivAt (fun t : ℝ => L.profile j (path p q t))
      (q*L.feed (L.profile j) (path p q t) +
        (speed (L.profile j-L.stage j) (path p q t)-avg (speed (L.profile j-L.stage j)) (path p q t))) (t:ℝ) := by
  let x := path p q t
  have ht := path_good (p := p) hq t
  have hs := Slow.tube_time (half_pos L.wpos) t
  have hf := h.bound hs
  have hg := h.first hs
  have he : lie (L.profile j) x = L.feed (L.profile j) x - avg (L.feed (L.profile j)) x -
      L.step p*(speed (L.stage j) x - avg (speed (L.stage j)) x) := h.lie_eq hs ht
  have hh : read (speed (L.profile j-L.stage j)) x = read (speed (L.profile j)) x - read (speed (L.stage j)) x := by
    refine read_congr (fun u => speed_hol ((h.diff hs).spin ht u)) _ fun u => ?_
    rw [ContinuousMap.sub_apply,read_eq (x := x) (fun u => speed_hol (hf.spin ht u)),
      read_eq (x := x) (fun u => speed_hol (hg.spin ht u))]
    exact speed_sub (hf.spin ht u) (hg.spin ht u)
  have hp : avg (speed (L.profile j-L.stage j)) x = avg (speed (L.profile j)) x - avg (speed (L.stage j)) x := by
    simp only [avg,mean,hh,one_mul,map_sub]
  refine (path_deriv (p := p) (q := q) (t := (t:ℝ)) (hf.hol ht)).congr_deriv ?_
  change speed (L.profile j) x + q*lie (L.profile j) x = q*L.feed (L.profile j) x +
    (speed (L.profile j-L.stage j) x - avg (speed (L.profile j-L.stage j)) x)
  have hv' : avg (speed (L.profile j)) x = q*avg (L.feed (L.profile j)) x := h.drift_path hq hv t
  rw [he,hp,speed_sub (w := x) (hf.hol ht) (hg.hol ht),hv']
  linear_combination (avg (speed (L.stage j)) x-speed (L.stage j) x)*hi

theorem approximate :
    ∃ u : Arc, ‖u‖ ≤ 8*L.radius/L.width*L.scale j p^j ∧
      let f := fun t : ℝ => L.profile j (path p q t)
      f 0 = L.input p ∧ ∀ t : Time, ‖f t‖ ≤ 3*L.radius/4 ∧
        HasDerivAt f (q*L.field (path p q t,f t)+u t) (t:ℝ) := by
  have hd : 0 < L.width/4 := by linarith [L.wpos]
  let F := speed (L.profile j - L.stage j)
  have hf := h.diff.speeds (c := L.width/4) hd (by linarith)
  have hh (t : Time) := hf (Slow.tube_time hd t)
  have he (t : Time) : AnalyticAt ℂ (F-avg F) (path p q t) :=
    ((hh t).sub (hh t).average).hol (path_good hq t)
  let u : Arc := ⟨fun t => (F-avg F) (path p q t),continuous_iff_continuousAt.mpr fun t =>
    (path_deriv (he t)).continuousAt.comp continuous_subtype_val.continuousAt⟩
  have hp := L.rpos
  have hw := L.wpos
  have hk := L.scale_nonneg j p
  refine ⟨u,(ContinuousMap.norm_le _ (by positivity)).mpr (fun t => ?_),?_,fun t =>
    ⟨(h.small (Slow.tube_time (half_pos hw) t)).bound (path_good hq t),h.path_identity hq hv hi t⟩⟩
  · exact (((hh t).sub (hh t).average).bound (path_good hq t)).trans_eq (by ring)
  have hz := (path_good (p := p) hq left).rhs
  simpa [left,path] using h.initial (b := Complex.exp (-q)) (by simpa [left,path] using hz)

end Order
end Law
end Hilbert16.Transfer.Layer

