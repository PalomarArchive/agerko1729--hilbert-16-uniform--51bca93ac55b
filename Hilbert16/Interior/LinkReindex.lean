module

public import Hilbert16.Flags.StrongModel

@[expose] public section

/-! # Analytic reparametrization of ordinary inputs of a one-rate transfer -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type*} {Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {B : Fin (n+1) → Z → ℂ} {J : Set Z} (P : L.Model B J)
  {bg : Fin (n+1) → Y → ℂ} {I : Set Y} {k : Y → Z} {a : Y → ℂ}
  (hb : ∀ i, AnalyticOnNhd ℂ (bg i) I) (ha : AnalyticOnNhd ℂ a I)
  (hk : AnalyticOnNhd ℂ k I) (hm : MapsTo k I J)

def reindex : L.Model bg I where
  r := P.r
  c := P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := P.dep
  support := P.support
  a := a
  endpt := fun w => P.endpt (w.1,k w.2)
  g := fun v u m => P.g v u m ∘ k
  E := P.E
  background := hb
  affine := ha
  analytic v u h m t ht := (P.analytic v u h m _ (hm ht)).comp (hk t ht)
  bound v u h m _ ht := P.bound v u h m _ (hm ht)
  endpoint u Q hq h := by
    obtain ⟨K,hK,hc,hr⟩ := h
    have hs : k '' K ⊆ J := by rintro _ ⟨x,hx,rfl⟩; exact hm (hK hx)
    obtain ⟨⟨C,hC⟩,ht⟩ := P.endpoint (k ∘ u) Q hq
      ⟨_,hs,hc.image_of_continuousOn (hk.continuousOn.mono hK),hr.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ht⟩
    filter_upwards [hC,hr] with t ht hr
    have hu : AnalyticAt ℂ (fun w : ℂ × Y => (w.1,k w.2)) (Q t,u t) :=
      analyticAt_fst.prod ((hk (u t) (hK hr)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩

end Hilbert16.Flags.Layout.Model

