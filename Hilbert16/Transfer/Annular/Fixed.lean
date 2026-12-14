module

public import Hilbert16.Transfer.Annular.Patch

@[expose] public section

/-! A fixed finite defect list yields a pointwise cost
when viewed as a moving test on its own forward ray. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
open Gluing

variable {O : Set ℂ} {F G : ℂ → ℂ}

lemma moving_lift {P : ℂ → Prop} (hp : ∀ᶠ z in far O, P z) :
    ∀ᶠ x in D.moving.points 0 (fun _ => O), P x.2 := by
  obtain ⟨u,h⟩ := eventually_far.mp hp
  refine D.moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop u] with v hv z hz hu
  exact h _ hz (hv.trans ((le_max_right _ _).trans ((D.moving.stage_start 0 _).trans hu)))

variable {D}

lemma Listed.moving (h : D.Listed i O F) : D.moving.Costs i 0 (fun _ => O) (F ∘ Prod.snd) := by
  classical
  obtain ⟨ε,he,S,hs,r,hr,ht⟩ := h
  have hw := (hs.grows he).weaken (half_lt_self hr) (S.card:ℝ)
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [D.moving_lift hs,D.moving_lift ht,D.moving_lift hw] with x hs ht hw
  by_cases hh : F x.2 = 0
  · exact .inl hh
  have hp := norm_pos_iff.mpr hh
  have ha : S.Nonempty := by
    by_contra! hn
    simp [hn,Gluing.envelope] at ht
    contradiction
  obtain ⟨t,ht',hv⟩ := Finset.exists_max_image S (fun t => t.bound (r/2) x.2) ha
  have hf : ‖F x.2‖ ≤ t.bound (r/2) x.2 := by
    have hb := Finset.sum_le_sum (s := S) (fun s hh => hv s hh)
    rw [Finset.sum_const,nsmul_eq_mul] at hb
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha.card_pos : (0:ℝ)<S.card)
    exact ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hw).trans hb
  have hc : x.2 ∈ t.support := by
    by_contra hj
    rw [Term.bound,indicator_of_notMem hj] at hf
    linarith
  rw [Term.bound,indicator_of_mem hc] at hf
  exact .inr ⟨_,hs t ht' hc,hf⟩

lemma Regular.moving (h : D.Regular i O G) :
    D.moving.Regular i 0 (fun _ => O) (G ∘ Prod.snd) := by
  obtain ⟨C,hC,K,hK,hg⟩ := h.growth
  exact ⟨D.moving_lift h.smooth,⟨C,hC,K,hK,D.moving_lift hg⟩,h.defects.moving⟩

theorem patch_poles (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : D.Regular i (D.core i ε) G)
    (hf : D.moving.PoleRegular (prev i) 0 (D.moving.rim i) (F ∘ Prod.snd))
    (hs : Expansion.Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    D.Regular (prev i) (D.zone (prev i)) (D.patch i ε G F) := by
  obtain ⟨c,hc,K,hs⟩ := hs
  have ht := D.moving.patch_poles hi he hg.moving hf ⟨c,hc,K,D.moving_lift hs⟩
  obtain ⟨x,hx⟩ := ht.fixed.exists
  exact hx

end Hilbert16.Flags.Layout.TestPath
