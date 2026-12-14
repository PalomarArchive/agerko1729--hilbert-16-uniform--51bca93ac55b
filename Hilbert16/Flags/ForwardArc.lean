module

public import Hilbert16.Flags.TestBranch

@[expose] public section

/-! Ordinary data holomorphic and uniformly approaching a fixed
center throughout the standard forward strip. -/

noncomputable section
open Function Filter Set Topology Complex Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {φ : β → ℂ → ι → ℂ}

structure ForwardArc (m : Filter β) (B : ℝ) (y : ι → ℝ) (φ : β → ℂ → ι → ℂ) : Prop where
  analytic : ∀ᶠ x in m,∀ z ∈ window B,AnalyticAt ℂ (φ x) z
  reflection : ∀ᶠ x in m,∀ z ∈ window B,φ x (conj z) = conj ∘ φ x z
  small : ∃ A : β → ℝ,Tendsto A m (𝓝 0) ∧ ∀ᶠ x in m,∀ z ∈ window B,‖φ x z - lift y‖ ≤ A x

namespace ForwardArc
variable (h : ForwardArc m B y φ)
include h
lemma reindex {γ : Type} {k : Filter γ} {s : γ → β} (hs : Tendsto s k m) : ForwardArc k B y (φ ∘ s) := by
  obtain ⟨A,ht,hb⟩ := h.small
  exact ⟨hs.eventually h.analytic,hs.eventually h.reflection,A ∘ s,ht.comp hs,hs.eventually hb⟩

lemma limit {z : β → ℂ} (hz : ∀ᶠ x in m,z x ∈ window B) :
    Tendsto (fun x => φ x (z x)) m (𝓝 (lift y)) := by
  obtain ⟨A,ht,hb⟩ := h.small
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ((hb.and hz).mono fun x h => h.1 _ h.2) ht)

lemma real : ∀ᶠ x in m,∀ u : ℝ,-B-1 < u → lift (retract (φ x u)) = φ x u := by
  filter_upwards [h.reflection] with x hx u hu
  have he := hx (u:ℂ) ⟨hu,by simp⟩
  rw [conj_ofReal] at he
  funext i
  exact conj_eq_iff_re.mp (congrFun he.symm i)

variable {a : β → α} {u : β → ℝ} (ha : Tendsto a m l) (hu : ∀ᶠ x in m,-B ≤ u x)
include hu
lemma recedes : Tendsto (fun x => retract (φ x (u x))) m (𝓝 y) := by
  have hq : Continuous (retract (ι:=ι)) := by unfold retract;fun_prop
  exact hq.continuousAt.tendsto.comp (h.limit (hu.mono fun _ h => ⟨by simpa using (sub_one_lt (-B)).trans_le h,by simp⟩))

def centers (L : Layout f l n) (ha : Tendsto a m l) (hu : ∀ᶠ x in m,-B ≤ u x) : L.ArcCenters m B y :=
  ⟨a,ha,u,hu,_,h.recedes hu⟩

lemma cauchy (k : ℕ) (hk : 0 < k) : Tendsto (fun x => iteratedDeriv k (φ x) (u x:ℂ)) m (𝓝 0) := by
  obtain ⟨A,ht,hb⟩ := h.small
  have hq := (ht.const_mul (k.factorial:ℝ)).div_const ((1/4:ℝ)^k)
  rw [mul_zero,zero_div] at hq
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [hu,h.analytic,hb] with x hx ha hb
  have hz := disc_in_window (z:=(u x:ℂ)) hx (by simp)
  let F := fun t => lift y-φ x t
  have hd : DifferentiableOn ℂ F (window B) := fun z h => (analyticAt_const.sub (ha z h)).differentiableAt.differentiableWithinAt
  have hs : ∀ z ∈ sphere (u x:ℂ) (1/4),‖F z‖ ≤ A x := fun z h => (norm_sub_rev _ _).trans_le (hb z (hz (sphere_subset_closedBall h)))
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) (hd.diffContOnCl_ball hz) hs
  unfold F at this
  rw [iteratedDeriv_const_sub hk,iteratedDeriv_neg,norm_neg] at this
  exact this

include ha in
theorem equipped (L : Layout f l n) : (h.centers L ha hu).Data φ ∧ (h.centers L ha hu).Around φ := by
  obtain ⟨A,ht,hb⟩ := h.small
  have he : ∀ᶠ x in m,-B-1 < u x := hu.mono fun _ hx => lt_of_lt_of_le (by linarith) hx
  refine ⟨⟨?_,?_,?_,h.cauchy hu⟩,1/4,by norm_num,1+‖lift y‖,by positivity,?_⟩
  · filter_upwards [he,h.analytic] with x hx hg
    exact hg (u x:ℂ) ⟨hx,by simp⟩
  · filter_upwards [he,h.real] with x hx hg
    exact (eventually_gt_nhds hx).mono fun t ht => hg t ht
  · filter_upwards [he,h.real] with x hx hg
    exact (hg _ hx).symm
  filter_upwards [hu,h.analytic,hb,ht.eventually_le_const one_pos] with x hx ha hb ht z hz
  have hZ := disc_in_window (z:=(u x:ℂ)) hx (by simp) hz
  refine ⟨ha _ hZ,?_⟩
  linarith [norm_sub_norm_le (φ x z) (lift y),hb _ hZ]

end ForwardArc
end Hilbert16.Flags.Layout


