module

public import Hilbert16.Flags.Segment.Contact

@[expose] public section

/-! The reached active sector provides the fixed local extremal
weights needed for differentiating a regenerated row. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Response
variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h hc hA hp

theorem MasterTrial.site {δ : ℝ} (he : δ ∈ Ioc (0:ℝ) (1/2)) :
    ∃ H : Response.Site L i g Prod.snd (T.points 0 (T.active i δ)),Response.Active H bg (lift y) := by
  have hf : 2*δ ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  obtain ⟨X,_,_,_,hq,hr,hx,ht,hu⟩ := h.reaches_active hc hA hp
  obtain ⟨H,hH⟩ := active_site hc.analytic hc.symm hc.fixed hA hq hr (hp.trans (lt_add_one U).le) i hf
  have hv := hu δ ⟨he.1,by linarith [he.2]⟩
  have hs := T.active_zone i δ 0
  have hx := hx.filter_mono hs
  have ht := ht.filter_mono hs
  have hd : Response.cost i X.point X.place =ᶠ[T.points 0 (T.active i δ)] Response.cost i g Prod.snd := by
    filter_upwards [hx,ht] with x hx ht
    rw [Response.cost,Response.cost,hx,ht]
  have G : Response.Site L i g Prod.snd (T.points 0 (T.active i δ)) := by
    refine ⟨(H.large.mono_left hv).congr' hd,fun C => ?_⟩
    filter_upwards [(H.cover C).filter_mono hv,hx,ht] with x hy hx ht
    rwa [hx,ht] at hy
  refine ⟨G,?_,fun j hj => ?_,(hH.base.mono_left hv).congr' (hx.fun_comp Prod.snd),hc.analytic⟩
  · filter_upwards [hH.exacts.filter_mono hv,hx] with x he hx
    rwa [hx] at he
  obtain ⟨C,hC⟩ := hH.scales j hj
  refine ⟨C,?_⟩
  filter_upwards [hC.filter_mono hv,hx,hd] with x he hx hd
  change ‖(X.point x).1 j‖ ≤ Real.exp (C*Response.cost i X.point X.place x) at he
  rwa [hd,hx] at he

end Hilbert16.Flags.Layout.Moving
