module

public import Hilbert16.Flags.Variations.RayPilot
public import Hilbert16.Flags.DeckEcho
public import Hilbert16.Flags.ProfilePull

@[expose] public section

/-! Bounded height error alone gives a matched active site.
The auxiliary real germ is that of the draft. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ}
  {B B' A M p δ : ℝ} {y : ι→ℝ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "b" => background bg D.seed

open Profile Response Asymptotics
local notation "e" => D.active bg B i A p δ
local notation "X" => D.sample bg B
local notation "E" => D.echo bg B i
local notation "sub" => (tendsto_id.mono_left TargetFamily.part_le : Tendsto id e Ω)

def Accurate (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (B A p : ℝ) (d : ℕ) (i : Fin (n+1)) (δ : ℝ) :=
  ∃ C,∀ᶠ x in D.active bg B i A p δ,‖D.row i x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)

theorem Accurate.sampled [l.NeBot] (hu : D.Accurate bg B A p d i δ)
    (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ Q : L.TargetFamily e B (Y:=ι→ℂ),Q.Sampling bg y d ∧ e ≤ Q.part A (p+1) i 1 ∧
      Q.anchor = D.a ∘ Prod.fst ∧ Q.place = Prod.snd ∧ Q.point =ᶠ[e] D.raw bg i := by
  obtain ⟨C,ht⟩ := hu
  have hh : ∀ᶠ x in e,(E).ord x = D.row i x.1 x.2 ∧ (E).point x = D.raw bg i x := by
    filter_upwards [ht] with x ht
    have he : D.echoRow i x.1 x.2 = D.row i x.1 x.2 := by
      unfold echoRow
      split
      · rename_i hv
        rw [hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero] at ht
        exact ht.symm
      rfl
    refine ⟨he,?_⟩
    rw [echo,scene_point,point,he]
    rfl
  have h₁ : ((E).reindex sub).Sampling bg y d ∧ ((X).reindex sub).Shift ((E).reindex sub) d := by
    refine (h.sampling.reindex sub).retarget hc.analytic rfl rfl (.of_forall fun _ _ _ => rfl)
      (.of_forall fun x j _ => Filter.Eventually.of_forall fun t => ?_) (IsBigO.of_bound C ?_)
    · change bg j (D.echoRow i x.1 t) = bg j (D.seed x.1 t)
      rw [echoRow,ofReal_im,ite_eq_left rfl]
    filter_upwards [ht,hh] with x ht hh
    change ‖(E).ord x-D.seed x.1 x.2‖ ≤ C*‖|x.2.im|^(d+3)‖
    rwa [hh.1,Real.norm_of_nonneg (by positivity)]
  obtain ⟨S⟩ := h.sampling.attains hc.analytic hc.symm
  have hw := h₁.2.active (S.reindex sub) (by linarith [hc.fixed.large] : 0 ≤ A) hp (lt_add_one _) hd
    hδ.1.le hδ.2 (TargetFamily.part_here («P»:=X) (i:=i))
  exact ⟨(E).reindex sub,h₁.1,le_inf le_rfl (le_principal_iff.mpr hw),rfl,rfl,hh.mono fun _ h => h.2⟩

theorem Accurate.site [l.NeBot] (hu : D.Accurate bg B A p d i δ)
    (h : D.Draft bg B y d) (hc : L.FreezeContext M y bg)
    (hA : M ≤ A) (hp : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hδ : δ ∈ Ioo (0:ℝ) 1)
    {g : β → ℂ → ι→ℂ} {r K : ℝ} (hr : 0 < r)
    (hg : ∀ᶠ x in e,∀ z ∈ Metric.closedBall x.2 r,AnalyticAt ℂ (g x.1) z ∧ ‖g x.1 z‖ ≤ K) :
    ∃ H : Site L i (D.raw bg i) Prod.snd e, Active H bg (lift y) ∧ RayPilot H (D.a ∘ Prod.fst) (g ∘ Prod.fst) := by
  obtain ⟨Q,hQ,hp',ha,ht,hz⟩ := hu.sampled h hc hA hp hd hδ
  have h₂ : 2 ≤ p+1 := by linarith
  obtain ⟨q,C,hr',hq⟩ := hQ
  obtain ⟨H,hH⟩ := active_site hc.analytic hc.symm hc.fixed hA hq hr' h₂ i ⟨one_pos,le_rfl⟩
  rw [← ht,← ha]
  let G := reindex_site (z:=Q.point) (t:=Q.place) (tendsto_id.mono_left hp') hz (u':=Q.place) .rfl H
  refine ⟨G,reindex_active (z:=Q.point) (t:=Q.place) (tendsto_id.mono_left hp') hz .rfl hH,
    RayPilot.of_close hc hA h₂ ⟨one_pos,le_rfl⟩ ⟨q,C,hr',hq⟩ hp' ?_ ?_ ?_⟩
  · filter_upwards [hz] with x hx
    rw [hx];exact (lt_add_one _).le
  · rw [ht];exact hg.mono fun _ h => (h _ (Metric.mem_closedBall_self hr.le)).1
  intro N
  refine ExpJets.disc (M:=K) G.masks.large hr ?_
  rw [ht];exact hg

end Hilbert16.Flags.Layout.Deck





