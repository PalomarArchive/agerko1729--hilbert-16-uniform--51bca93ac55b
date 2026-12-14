module

public import Hilbert16.Transfer.ODE.Undamped

@[expose] public section

/-! A sufficiently accurate approximate trajectory supplies a nearby
classical solution jointly analytic in all complex parameters. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory
open Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {g : State P → ℂ} {a : P → ℂ} {R : ℝ} {W : Weight} {p : P} {u v : Arc}
namespace Undamped

def adjust (W : Weight) (u v : Arc) := u + W.up v
def centered (g : State P → ℂ) (a : P → ℂ) (W : Weight) (u : Arc) (x : P × Arc) :=
  W.down (operator g a (x.1,adjust W u x.2) - u)

lemma adjust_bound {r : ℝ} (hs : ‖u‖+W.max*r ≤ R) (hv : ‖v‖ ≤ r) : ‖adjust W u v‖ ≤ R :=
  ((norm_add_le _ _).trans (add_le_add_right ((W.up_bound v).trans
    (mul_le_mul_of_nonneg_left hv W.max_pos.le)) _)).trans hs

lemma centered_lip (h : Undamped g a R W p) {r : ℝ} (hs : ‖u‖+W.max*r ≤ R)
    {z w : Arc} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    dist (centered g a W u (p,z)) (centered g a W u (p,w)) ≤ dist z w/2 := by
  have hi := h.bound (adjust_bound hs hz) (adjust_bound hs hw)
  rw [show adjust W u z-adjust W u w = W.up (z-w) by simp [adjust],W.down_up] at hi
  simpa [centered,dist_eq_norm] using hi

lemma contraction {U : Set P} (ho : IsOpen U) {r : ℝ} (hr : 0 < r) (hs : ‖u‖+W.max*r ≤ R)
    (h : ∀ p ∈ U, Undamped g a R W p) (he : ∀ p ∈ U, ‖operator g a (p,u)-u‖ < r/2) :
    Contraction (centered g a W u) U r := by
  refine ⟨ho,hr,?_,?_,fun p hp _ _ hx hy => (h p hp).centered_lip hs hx hy⟩
  · rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hh := (h p hp).analytic (adjust_bound hs (mem_closedBall_zero_iff.mp hv))
    have ht : AnalyticAt ℂ (fun x : P × Arc => (x.1,adjust W u x.2)) (p,v) :=
      analyticAt_fst.prod (analyticAt_const.add ((W.up_hol _).comp analyticAt_snd))
    exact (W.down_hol _).comp ((hh.comp_of_eq ht rfl).sub analyticAt_const)
  intro p hp z hz
  let F := fun z => centered g a W u (p,z)
  have hf : ‖F 0‖ < r/2 := by
    simp only [F,centered,adjust,Weight.up_zero,add_zero]
    exact (W.down_bound _).trans_lt (he _ hp)
  have hi := (h p hp).centered_lip hs hz (w := 0) (by simpa using hr.le)
  change dist (F z) (F 0) ≤ dist z 0/2 at hi
  simp only [dist_eq_norm,sub_zero] at hi
  change ‖F z‖ < _
  linarith [norm_sub_norm_le (F z) (F 0)]

theorem near [CompleteSpace P] (h : ∀ᶠ v in 𝓝 p, Undamped g a R W v)
    (he : ‖u‖+2*W.max*‖operator g a (p,u)-u‖ < R) :
    AnalyticAt ℂ (select g a R) p ∧ ‖select g a R p‖ ≤ R ∧ operator g a (p,select g a R p) = select g a R p := by
  have hp := W.max_pos
  have hu : ‖u‖ < R := (le_add_of_nonneg_right (by positivity)).trans_lt he
  let r := (R-‖u‖)/W.max
  have hr : 0 < r := div_pos (sub_pos.mpr hu) hp
  have hs : ‖u‖+W.max*r ≤ R := by unfold r; rw [mul_div_cancel₀ _ hp.ne']; linarith
  have hx : ‖operator g a (p,u)-u‖ < r/2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (lt_div_iff₀ hp).mpr (by linarith)
  have ht : ContinuousAt (fun p => ‖operator g a (p,u)-u‖) p :=
    (((h.self_of_nhds.analytic hu.le).continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).sub continuousAt_const).norm
  obtain ⟨U,hU,ho,hp'⟩ := _root_.mem_nhds_iff.mp (h.and (ht.eventually_lt continuousAt_const hx))
  obtain ⟨f,hf,hg⟩ := (contraction ho hr hs (fun _ h => (hU h).1) (fun _ h => (hU h).2)).analytic_solution
  let V := fun x => adjust W u (f x)
  have ha : AnalyticAt ℂ V p := analyticAt_const.add ((W.up_hol _).comp (hf _ hp'))
  have hb (x) (hx : x ∈ U) : ‖V x‖ ≤ R := adjust_bound hs (hg x hx).1.le
  have hk (x) (hx : x ∈ U) : operator g a (x,V x) = V x := by
    have hj := congrArg W.up (hg x hx).2
    rw [centered,W.up_down] at hj
    exact sub_eq_iff_eq_add'.mp hj
  have hi (x) (hx : x ∈ U) : select g a R x = V x := (hU hx).1.select_eq (hb x hx) (hk x hx)
  refine ⟨ha.congr ((ho.eventually_mem hp').mono fun x hx => (hi x hx).symm),?_⟩
  rw [hi _ hp']
  exact ⟨hb _ hp',hk _ hp'⟩

end Undamped
end Hilbert16.Transfer.ODE

