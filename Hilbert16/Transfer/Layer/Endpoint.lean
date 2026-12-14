module

public import Hilbert16.Transfer.Layer.Data

@[expose] public section

/-! The weighted contraction gives a holomorphic endpoint for
the two opposing layers with quantitative approximation error. -/

noncomputable section

namespace Hilbert16.Transfer.Layer

open Set Filter Topology Metric ODE
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
namespace Data

variable {J : Set Y} (D : Data J) {y : Y} {z w : ℂ}
variable {q : ℂ}

def error (q : ℂ) (j : ℕ) := 16*D.L.radius/D.L.width*(1/2:ℝ)^j * Real.exp (16*‖q‖/q.re)

def localWeight (q : ℂ) (h : 0 < q.re) := weight (2*‖q‖) (q.re/2) (by positivity) (half_pos h)

lemma local_max (h : 0 < q.re) : (localWeight q h).max = Real.exp (16*‖q‖/q.re) := by
  unfold localWeight weight
  dsimp
  congr 1
  ring

lemma local_lip (hq : 0 < q.re) (h : ∀ᶠ v in 𝓝 (arg (q,y)), D.L.Valid v) :
    ∀ᶠ v in 𝓝 (q,y), Undamped D.velocity D.input D.L.radius (localWeight q hq) v := by
  have hn : q ≠ 0 := by intro he; simp [he] at hq
  have hg := (arg_hol (y := y) hn).continuousAt.eventually h
  have hh : ContinuousAt (fun x : ℂ × Y => ‖x.1‖) (q,y) := continuousAt_fst.norm
  have he : ContinuousAt (fun x : ℂ × Y => x.1.re) (q,y) := Complex.continuous_re.continuousAt.comp continuousAt_fst
  filter_upwards [hg,hh.eventually_lt continuousAt_const (show ‖q‖ < 2*‖q‖ by linarith [norm_pos_iff.mpr hn]),
    continuousAt_const.eventually_lt he (half_lt_self hq)] with v hv hl hr
  exact D.undamped hv _ _ hl.le hr.le

structure Endpoint (D : Data J) (q : ℂ) (y : Y) : Prop where
  pos : 0 < q.re
  valid : D.L.Valid (arg (q,y))
  hol : AnalyticAt ℂ D.arc (q,y)
  bound : ‖D.arc (q,y)‖ ≤ D.L.radius
  fixed : operator D.velocity D.input ((q,y),D.arc (q,y)) = D.arc (q,y)

namespace Endpoint
variable {D} (h : D.Endpoint q y)
include h

lemma lip : Undamped D.velocity D.input D.L.radius (localWeight q h.pos) (q,y) :=
  D.undamped h.valid _ _ (by linarith [norm_nonneg q]) (half_le_self h.pos.le)

lemma analytic : AnalyticAt ℂ D.endpt (q,y) :=
  ((ContinuousMap.evalCLM ℂ right : Arc →L[ℂ] ℂ).analyticAt _).comp h.hol

lemma norm : ‖D.endpt (q,y)‖ ≤ D.L.radius := ((D.arc (q,y)).norm_coe_le_norm _).trans h.bound

theorem actual : ∃ f : ℝ → ℂ, f 0 = D.input (q,y) ∧ f 1 = D.endpt (q,y) ∧ ∀ t : Time,
    ‖f t‖ ≤ D.L.radius ∧ HasDerivAt f (D.velocity ((q,y),clock t,f t)) (t:ℝ) := by
  obtain ⟨f,hf,hd⟩ := h.lip.actual h.bound h.fixed
  exact ⟨f,hf,(hd right).1,fun t => ⟨by rw [(hd t).1]; exact ((D.arc (q,y)).norm_coe_le_norm t).trans h.bound,(hd t).2⟩⟩

theorem eq {f : ℝ → ℂ} (hf : f 0 = D.input (q,y)) (hb : ∀ t : Time, ‖f t‖ ≤ D.L.radius)
    (hd : ∀ t : Time, HasDerivAt f (D.velocity ((q,y),clock t,f t)) (t:ℝ)) :
    D.endpt (q,y) = f 1 := by
  obtain ⟨v,hv,he,hh⟩ := h.lip.arc (r := 0) hf hb le_rfl (by simpa using hd)
  have ht : operator D.velocity D.input ((q,y),v) = v := by simpa [sub_eq_zero] using he
  rw [endpt,arc,h.lip.select_eq hv ht,hh]
  rfl

end Endpoint

theorem estimate [CompleteSpace Y] (hq : 0 < q.re) (hy : y ∈ J) (hz : ‖q*Complex.exp (-q)‖ ≤ 1)
    {j : ℕ} (hs : D.family.scale j*‖q⁻¹‖ ≤ 1/2) (he : D.error q j < D.L.radius/4) :
    D.Endpoint q y ∧
      ‖D.endpt (q,y)-D.read j (((y,q*Complex.exp (-q)),Complex.exp (-q)),q⁻¹)‖ ≤ D.error q j := by
  let p := arg (q,y)
  have hn : q ≠ 0 := by intro h; simp [h] at hq
  have hp : p.1 ∈ ext J := ⟨hy,mem_closedBall_zero_iff.mpr hz⟩
  have hv : ∀ᶠ x in 𝓝 p, D.L.Valid x := D.valid hp (hs.trans (by norm_num))
  have h := D.local_lip hq hv
  have ho : D.L.scale j p ≤ 1/2 := (D.scale j).trans hs
  have hj := Law.order hv (ho.trans (by norm_num))
  have hk : q*D.L.step p = 1 := by rw [D.step]; exact mul_inv_cancel₀ hn
  obtain ⟨u,hu,ha,hd⟩ := hj.approximate hq.le (by rw [D.vel]; rfl) hk
  let W := localWeight q hq
  have hw := W.max_pos
  have hR := D.L.rpos
  have hW := D.L.wpos
  have hR' : 3*D.L.radius/4 ≤ D.L.radius := by linarith
  obtain ⟨v,hv',ht,hf⟩ := h.self_of_nhds.arc (r := u) ha (fun t => (hd t).1) hR' (fun t => (hd t).2)
  have hi : 2*W.max*‖operator D.velocity D.input ((q,y),v)-v‖ ≤ D.error q j := by
    refine (mul_le_mul_of_nonneg_left (ht.trans hu) (by positivity)).trans ?_
    calc
      _ ≤ 2*W.max*(8*D.L.radius/D.L.width*(1/2:ℝ)^j) := by gcongr; exact D.L.scale_nonneg _ _
      _ = _ := by unfold W error; rw [local_max]; ring
  obtain ⟨he',hb',hk'⟩ := Undamped.near (u := v) h (by change ‖v‖+2*W.max*_ < _; linarith)
  refine ⟨⟨hq,hj.valid,he',hb',hk'⟩,?_⟩
  have he'' := (h.self_of_nhds.compare hb' hk' (hv'.trans hR')).trans hi
  have hl := ((D.arc (q,y)-v).norm_coe_le_norm right).trans he''
  rw [ContinuousMap.sub_apply,hf] at hl
  simpa [read,path_eq,right,endpt,p,arg] using hl

end Data
end Hilbert16.Transfer.Layer

