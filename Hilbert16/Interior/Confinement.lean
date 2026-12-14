module

public import Hilbert16.Interior.Passage

@[expose] public section

/-!
# Passing from equations in the working strip to exact physical matching

The actual state may be centred at a moving endpoint.
A first-exit comparison shows it cannot leave the strip
when the independent transfer stays strictly inside.
-/

namespace Hilbert16.Interior

open Dulac Set Filter Function Assembly
open scoped Topology

noncomputable section

theorem no_escape {u z : ℝ → ℝ} {T R : ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hz : ∀ t ∈ Icc 0 T, |z t| < R) (hi : u 0 = z 0)
    (he : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, |u s| ≤ R) → u t = z t) : EqOn u z (Icc 0 T) := by
  have h₀ : |u 0| < R := hi ▸ hz 0 (left_mem_Icc.mpr hT)
  let S := Icc 0 T ∩ (fun s => |u s|) ⁻¹' {R}
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hu.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hit (t : ℝ) (ht : t ∈ Icc 0 T) (hg : R ≤ |u t|) : ∃ v ∈ S, v ≤ t := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht.1 (hu.abs.mono hsub) ⟨h₀.le,hg⟩
    exact ⟨v,⟨hsub hv,hv'⟩,hv.2⟩
  have hn : ¬ S.Nonempty := by
    intro h
    obtain ⟨v,⟨hv,heq⟩,hm⟩ := hk.exists_isLeast h
    change |u v| = R at heq
    have hd (s) (hs : s ∈ Icc 0 v) : |u s| ≤ R := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact heq.le
      by_contra! hg
      obtain ⟨w,hw,hws⟩ := hit s ⟨hs.1,hs.2.trans hv.2⟩ hg.le
      exact (hws.trans_lt hlt).not_ge (hm hw)
    rw [he _ hv hd] at heq
    exact (hz _ hv).ne heq
  intro t ht
  apply he t ht
  intro s hs
  by_contra! hg
  obtain ⟨v,hv,_⟩ := hit s ⟨hs.1,hs.2.trans ht.2⟩ hg.le
  exact hn ⟨v,hv⟩

namespace Frame

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {D : Frame P} {p : P} {V : Plane → Plane} {U : Set Plane} {x y : Plane}
  {F : Q × Plane → ℝ} {q : Q} {R : ℝ}

theorem Regular.exact_bounded (h : D.Regular p V U) (hr : Surface.Runs V U x y)
    (hv : (q,D.state p x) ∈ valid F)
    (hb : ∀ t ∈ Time, |solution F (q,D.state p x) t| < R)
    (he : ∀ u ∈ U, D.clock p (x,y) u ∈ Time → |D.state p u| ≤ R →
      let a := (q,D.clock p (x,y) u,D.state p u)
      D.length p (x,y) * fderiv ℝ (D.state p) u (V u) = F a * D.speed p V u ∧ AnalyticAt ℝ F a) :
    endpoint F (q,D.state p x) = D.state p y := by
  let L := D.length p (x,y)
  have hL : 0 < L := h.positive hr
  let k := D.clock p (x,y)
  let v := fun u => D.speed p V u/L
  have hk : AnalyticOnNhd ℝ k U := fun u hu => ((h.time u hu).sub analyticAt_const).div analyticAt_const hL.ne'
  have hvel : AnalyticOnNhd ℝ v U := fun u hu => (h.speed u hu).div analyticAt_const hL.ne'
  obtain ⟨T,γ,hT,hx,hy,hγ⟩ := hr
  let c := k ∘ γ
  let u := D.state p ∘ γ
  have h₀ : c 0 = 0 := by simp [c,k,clock,hx]
  have h₁ : c T = 1 := by
    change (D.time p (γ T)-D.time p x)/L = 1
    rw [hy]
    exact div_self hL.ne'
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt c (v (γ t)) t := by
    have hp := (h.time _ (hγ _ ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ _ ht).1
    exact (hp.sub_const (D.time p x)).div_const L
  have hs (t) (ht : t ∈ Icc 0 T) : HasDerivAt u (fderiv ℝ (D.state p) (γ t) (V (γ t))) t :=
    (h.state _ (hγ _ ht).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ _ ht).1
  have hm : StrictMonoOn c (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.symm ▸ div_pos (h.inc _ (hγ t (interior_subset ht)).2) hL)
  have hi (t) (ht : t ∈ Icc 0 T) : c t ∈ Time :=
    ⟨h₀ ▸ hm.monotoneOn (left_mem_Icc.mpr hT.le) ht ht.1,
      h₁ ▸ hm.monotoneOn ht (right_mem_Icc.mpr hT.le) ht.2⟩
  have hi' : u 0 = D.state p x := by simp [u,hx]
  have hz : EqOn u (solution F (q,D.state p x) ∘ c) (Icc 0 T) := by
    refine no_escape hT.le (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
      (fun _ ht => hb _ (hi _ ht)) (by simp [hi',h₀,(solves hv).1]) ?_
    intro t ht ht'
    have hh : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    refine trace_prefix hv h.av hk hvel h₀ hi' (fun s hs => hγ s (hh hs)) (fun s ht => hd s (hh ht))
      (fun s hs => hi s (hh hs)) ?_ t (right_mem_Icc.mpr ht.1)
    intro s hs'
    obtain ⟨hE,hF⟩ := he _ (hγ s (hh hs')).2 (hi s (hh hs')) (ht' s hs')
    refine ⟨(hs s (hh hs')).congr_deriv ?_,hF⟩
    unfold v
    rw [← mul_div_assoc,eq_div_iff hL.ne',mul_comm]
    exact hE
  simpa [endpoint,u,hy,h₁] using (hz (right_mem_Icc.mpr hT.le)).symm

end Frame
end
end Hilbert16.Interior
