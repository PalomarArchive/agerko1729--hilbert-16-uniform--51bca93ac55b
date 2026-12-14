module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.Differentiate.Frozen

@[expose] public section

/-! On each sufficiently distant real point the sector and the
side inequality have strict margins. Each such point may have
its own open neighbourhood. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

theorem late.near_axis {U : β × ℂ → Prop} (hB : B < B') (h : ∀ᶠ x in late m B',U x) :
    ∀ᶠ x in Ω,∀ᶠ t in 𝓝 (x.2.re:ℂ),U (x.1,t) := by
  rw [late,inf_right_comm,eventually_inf_principal] at h
  obtain ⟨u,hu,v,hv,he⟩ := mem_inf_iff.mp h
  obtain ⟨U',hU,hu⟩ := mem_comap.mp hu
  obtain ⟨V,hV,hv⟩ := mem_comap.mp hv
  filter_upwards [late.far.eventually hU,late.low] with x hx hl
  have hh : ∀ᶠ t in 𝓝 (x.2.re:ℂ),-B' ≤ t.re := continuous_re.continuousAt.tendsto.eventually_const_le
    (show -B' < (x.2.re:ℂ).re by rw [ofReal_re]; linarith)
  filter_upwards [continuous_im.continuousAt.tendsto.eventually hV,hh] with t ht hh
  have hr : (x.1,t) ∈ u ∩ v := ⟨hu hx,hv ht⟩
  rw [← he] at hr;exact hr hh

theorem Draft.axis_side [l.NeBot] (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (i : Fin (n+1)) :
    ∀ᶠ x in Ω,0 < (L.path (D.a x.1) ((b) x.1) i x.2.re).re ∧
      (L.path (D.a x.1) ((b) x.1) i x.2.re).im = 0 ∧
      0 < (L.sideFn (D.a x.1) ((b) x.1) i A p x.2.re).re := by
  rcases (Ω).eq_or_neBot with hm | hm
  · simp [hm]
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨_,S,_⟩ := hQ.fixedTest hr hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  let T := S.family
  have ht := T.every.mp (T.side_lower i 0 (show (0:ℝ)<1 by norm_num))
  filter_upwards [late.axis.eventually S.same,late.axis.eventually S.stage,late.axis.eventually ht] with x ha hb hh
  let u := x.2.re
  let r := (x.1,(u:ℂ))
  let R := T.D r
  have hl : -S.backstep ≤ u := (T.back 0 r).le.trans hb
  have he : L.path (D.a x.1) ((b) x.1) i u = L.path (T.a r) (T.b r) i u := by
    rw [ha.1];exact (ha.2.1.path i).symm
  have hs : L.sideFn (D.a x.1) ((b) x.1) i A p u = L.sideFn (T.a r) (T.b r) i A p u := by
    rw [ha.1];exact (ha.2.1.side i).symm
  have hp' := hh (u:ℂ) (R.ray_sector i hl) hb (R.ray_margin i hl) p hp
  have hv : 0 < (R.Z i u).re := by rw [R.scale_ray i hl,ofReal_re];exact Real.exp_pos _
  change 0 < (L.path _ _ _ u).re ∧ (L.path _ _ _ u).im = 0 ∧ 0 < (L.sideFn _ _ _ _ _ u).re
  rw [he,hs,R.ray i u hl,ofReal_re,ofReal_im]
  exact ⟨lt_of_lt_of_le (by norm_num) (R.rates i u hl).large,rfl,(half_pos hv).trans_le hp'⟩

end Hilbert16.Flags.Layout.Deck
