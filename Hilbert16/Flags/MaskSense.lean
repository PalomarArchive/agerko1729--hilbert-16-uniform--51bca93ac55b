module

public import Hilbert16.Flags.MaskRebuild
public import Hilbert16.Flags.MaskPosition
public import Hilbert16.Flags.Sense

@[expose] public section

/-! Differentiating a prepared row after regeneration of the
active dependent slots. The derivative reads the original
balanced line even at inputs with arbitrary inactive slots. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}

open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {L i z t} (v : Point n Y) {H : Site L i z t l} {y : Y}
local notation "𝒳" => lowerPoint i ∘ z
local notation "M" => H.masks
local notation "R" => reset L i bg

def differentiated (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (v : Point n Y) (S : RowFormula n Y) : RowFormula n Y where
  live := partialValue v (S.live ∘ reset L i bg)
  frozen p := pin (lowerPoint i p) (partialValue v (S.live ∘ reset L i bg))
    (partialValue v (S.frozen p ∘ reset L i bg))

omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem sense_reads {p a : Point n Y}
    (hb : L.Balanced bg a) (ha : lowerPoint i a = p)
    (hh : ∀ᶠ w in 𝓝 p,∀ b,L.Balanced bg b → lowerPoint i b = w → F b = S.live w)
    (hr : ContinuousAt R p) (hs : DifferentiableAt ℝ (S.live ∘ R) p) :
    sense L bg v F a = (differentiated L i bg v S).live p := by
  let u := fun t : ℝ => p+t • v
  have hu : u 0 = p := by simp [u]
  have hd : HasDerivAt u v 0 := by
    simpa [u] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have ht : Tendsto (R ∘ u) (𝓝 0) (𝓝 p) := by
    have he : R p = p := by rw [← ha]; exact reset_here hb
    simpa only [he] using hr.tendsto.comp (hu ▸ hd.continuousAt.tendsto)
  have he : (F ∘ line L bg v a) =ᶠ[𝓝 0] (S.live ∘ R) ∘ u := by
    filter_upwards [ht.eventually hh] with t h
    apply h _ (L.rebuild_balanced _ _)
    apply L.lower_rebuild
    · intro j hj _
      simp only [u,← ha,lowerPoint,Prod.fst_add,Pi.add_apply,ite_eq_left hj]
    simp only [u,← ha,lowerPoint,Prod.snd_add]
  exact he.deriv_eq.trans (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hu.symm).deriv

theorem Active.sense (h : Active H bg y) (hv : samples L i z t bg F S l) :
    samples L i z t bg (sense L bg v F) (differentiated L i bg v S) l := by
  obtain ⟨hs,he⟩ := H.equivalent.mp hv
  have hb : (𝒳) =ᶠ[l] Reexpansion.read (fun _ => R) (𝒳) := h.exacts.mono fun _ h => (reset_here h).symm
  have hc := (hs.shift hb).comp (f := fun _ => R) (x := 𝒳) h.reset
  apply H.restore (hc.dir v)
  filter_upwards [he,(h.reset.pair 1).exp.regular,(hc.pair 1).exp.regular] with a ha hr hd
  filter_upwards [eventually_eventually_nhds.mpr ha,hr.eventually (by simp),hd.eventually (by simp)] with w hw hr hd p hp he
  exact sense_reads v hp he hw hr.continuousAt (hd.differentiableAt (by simp))


end Hilbert16.Flags.Response
