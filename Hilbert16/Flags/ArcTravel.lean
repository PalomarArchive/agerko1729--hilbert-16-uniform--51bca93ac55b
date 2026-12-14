module

public import Hilbert16.Flags.ArcLocal
public import Hilbert16.Flags.AnalyticExpJets

@[expose] public section

/-! Any vanishing displacement of the real center preserves
the analytic-arc assumptions and the negligibility of its jets. -/

noncomputable section
open Function Set Filter Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {φ : β → ℂ → ι → ℂ}

lemma iterated_disk {g : ℂ → ι → ℂ} {a : ℂ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall a r,AnalyticAt ℂ g z ∧ ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall a (r/2)) (j : ℕ) :
    ‖iteratedDeriv j g z - iteratedDeriv j g a‖ ≤
      ((j+1).factorial:ℝ)*M/(r/2)^(j+1)*dist z a := by
  have hh (b : ℂ) (hb : b ∈ closedBall a (r/2)) (t : ℂ) (ht : t ∈ closedBall b (r/2)) :
      AnalyticAt ℂ g t ∧ ‖g t‖ ≤ M :=
    h t ((dist_triangle t b a).trans ((add_le_add ht hb).trans_eq (add_halves _)))
  have ha (b : ℂ) (hb : b ∈ closedBall a (r/2)) (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k g) b := by
    induction k with
    | zero => rw [iteratedDeriv_zero];exact (hh b hb b (mem_closedBall_self (half_pos hr).le)).1
    | succ k ih => rw [iteratedDeriv_succ];exact ih.deriv
  have hb (b : ℂ) (hb : b ∈ closedBall a (r/2)) :
      ‖deriv (iteratedDeriv j g) b‖ ≤ ((j+1).factorial:ℝ)*M/(r/2)^(j+1) := by
    have hv : DiffContOnCl ℂ g (ball b (r/2)) :=
      ⟨fun _ hx => (hh b hb _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt,
        fun _ hx => (hh b hb _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt⟩
    rw [← iteratedDeriv_succ]
    exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (half_pos hr) hv
      (fun _ hx => (hh b hb _ (sphere_subset_closedBall hx)).2)
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le
    (fun b h => (ha b h j).differentiableAt) hb (mem_closedBall_self (half_pos hr).le) hz

lemma Around.transport (h : P.Around φ) {z : β → ℂ} (hz : Tendsto (fun x => dist (z x) (P.u x:ℂ)) m (𝓝 0))
    (j : ℕ) {b : ι → ℂ} (hj : Tendsto (fun x => iteratedDeriv j (φ x) (P.u x:ℂ)) m (𝓝 b)) :
    Tendsto (fun x => iteratedDeriv j (φ x) (z x)) m (𝓝 b) := by
  obtain ⟨r,hr,K,_,hh⟩ := h
  let A := ((j+1).factorial:ℝ)*K/(r/2)^(j+1)
  have hA := hz.const_mul A
  rw [mul_zero] at hA
  have ht : Tendsto (fun x => iteratedDeriv j (φ x) (z x) - iteratedDeriv j (φ x) (P.u x:ℂ)) m (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hA
    filter_upwards [hh,hz.eventually_le_const (half_pos hr.1)] with x hx hu
    exact iterated_disk hr.1 hx hu j
  simpa only [zero_add,sub_add_cancel] using ht.add hj

lemma propagate_real {g : ℂ → ι → ℂ} {a r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall (a:ℂ) r,AnalyticAt ℂ g z)
    (hg : ∀ᶠ u : ℝ in 𝓝 a,lift (retract (g u)) = g u) :
    ∀ u ∈ ball a r,lift (retract (g u)) = g u := by
  have ha : AnalyticOnNhd ℝ (g ∘ ofReal) (ball a r) := by
    intro x hx
    have hz : (x:ℂ) ∈ closedBall (a:ℂ) r := by
      rw [mem_closedBall,dist_eq_norm,← ofReal_sub,norm_real,← dist_eq_norm];exact (mem_ball.mp hx).le
    exact ((h _ hz).restrictScalars (𝕜:=ℝ)).comp (ofRealCLM.analyticAt x)
  have hb : AnalyticOnNhd ℝ (lift ∘ retract ∘ g ∘ ofReal) (ball a r) := by
    intro x hx
    refine AnalyticAt.pi fun i => ?_
    let A := ofRealCLM.comp (reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℂ) i))
    exact (A.analyticAt _).comp (ha _ hx)
  exact hb.eqOn_of_preconnected_of_eventuallyEq ha (convex_ball _ _).isPreconnected (mem_ball_self hr) hg

variable {s : β → ℝ} (ha : P.Data φ) (hb : P.Around φ) (hs : Tendsto (s-P.u) m (𝓝 0))
omit [Fintype ι] in
include hs in
lemma travel_dist : Tendsto (fun x => dist (s x:ℂ) (P.u x:ℂ)) m (𝓝 0) := by
  simpa only [dist_eq_norm,← ofReal_sub,norm_real,norm_zero,Pi.sub_apply] using hs.norm

include ha hb hs

def Data.travel : L.ArcCenters m (B+1) y where
  a := P.a
  far := P.far
  u := s
  lower := by
    filter_upwards [P.lower,hs.eventually_const_le (by norm_num : (-1:ℝ)<0)] with x hx ht
    rw [Pi.sub_apply] at ht;linarith
  val x := retract (φ x (s x))
  near := by
    have ht : Tendsto (fun x => φ x (P.u x)) m (𝓝 (lift y)) := by
      have h : Continuous (Complexify.lift (I:=ι)) := by unfold Complexify.lift;fun_prop
      exact (h.continuousAt.tendsto.comp P.near).congr' (ha.center.mono fun _ h => h.symm)
    have hu := hb.transport (travel_dist hs) 0 (by simpa only [iteratedDeriv_zero] using ht)
    have hr : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
    simp only [iteratedDeriv_zero] at hu
    exact hr.continuousAt.tendsto.comp hu

lemma Around.travel : (ha.travel hb hs).Around φ := by
  obtain ⟨r,hr,K,hK,hh⟩ := hb
  refine ⟨r/2,⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩,K,hK,?_⟩
  filter_upwards [hh,(travel_dist hs).eventually_le_const (half_pos hr.1)] with x hx ht z hz
  exact hx z ((dist_triangle z (s x:ℂ) _).trans ((add_le_add hz ht).trans_eq (add_halves _)))

lemma Data.travels : (ha.travel hb hs).Data φ := by
  have hh : ∀ᶠ x in m,AnalyticAt ℂ (φ x) (s x:ℂ) ∧ ∀ᶠ u : ℝ in 𝓝 (s x),lift (retract (φ x u)) = φ x u := by
    obtain ⟨r,hr,_,_,hh⟩ := hb
    filter_upwards [hh,ha.real,(travel_dist hs).eventually_lt_const hr.1] with x hx ht hu
    have hz : s x ∈ ball (P.u x) r := by simpa only [mem_ball,dist_eq_norm,← ofReal_sub,norm_real] using hu
    exact ⟨(hx _ hu.le).1,Eventually.mono (isOpen_ball.mem_nhds hz)
      (propagate_real hr.1 (fun z h => (hx z h).1) ht)⟩
  exact ⟨hh.mono (fun _ h => h.1),hh.mono (fun _ h => h.2),hh.mono (fun _ h => h.2.self_of_nhds.symm),
    fun j hj => hb.transport (travel_dist hs) j (ha.negligible j hj)⟩

end Hilbert16.Flags.Layout.ArcCenters


