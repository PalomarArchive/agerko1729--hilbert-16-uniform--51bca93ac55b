module

public import Hilbert16.Flags.ZoneIdentity

@[expose] public section

/-! Propagation of real transverse readings on the
fixed-side filter of independently prescribed targets. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {F G : Point n (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)} {k : ℕ}

lemma Staged.composed [m.NeBot] (h : L.Staged bg F k A J)
    {U : ℝ} (T : L.Moving m A B U p) {ord : β × ℂ → ι → ℂ} (hi : T.Inputs bg J K ord) :
    ∀ᶠ x in T.points k (T.zone (Fin.last n)),AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord F)) x.2 := by
  have hZ := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) k).filter_mono (T.sectors k _)
  filter_upwards [h T hi,hZ,(hi.band.higher (Fin.zero_le (Fin.last n))).hol.filter_mono (T.later (Nat.zero_le k))]
    with x hf hz ho
  exact hf.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs

theorem SameAxis.zone (he : L.SameAxis bg y F G) (ha : L.Continued bg y F) (hb : L.Continued bg y G) :
    ∀ᶠ A in atTop,F =ᶠ[L.zoneFilter y bg A] G := by
  obtain ⟨J,hj,k,hk⟩ := ha
  obtain ⟨O,ho,s,hh⟩ := hb
  let t := k+s+1
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [hk,hh,eventually_ge_atTop M] with A hk hh hA β m _ d B C p P Q hP
  obtain ⟨_,U,hU⟩ := hP.testing hg hs hM hA (inter_mem hj ho) t
  let T := U.family
  let φ := fun x => (Q x).path y 1 0
  let S : L.ArcCenters m B y :=
    ⟨P.anchor,hP.far,fun x => (P.place x).re,P.lower,fun x => (Q x).center,hP.recedes.value⟩
  have hS : S.Data φ := ArcCenters.requests hP.recedes S (hP.jets.place.mono fun _ h => ⟨congrArg re h,rfl⟩)
  have hv := U.zone _ hP.zone
  have hr : ∀ᶠ x in T.points 0 (T.core (Fin.last n) 1),
      T.point U.line x = L.jointPoint bg (P.anchor x.1) (x.2,φ x.1 x.2) := by
    have hm := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono hm,(T.anchor _ _).eventually U.same] with x hb he
    have he' : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    rw [he',he.1,hU]
  have hw := hv.eventually (Moving.at_ray hr (show 0 < t by unfold t;omega))
  have h₁ := (hk.composed T (U.inputs.mono inter_subset_left)).filter_mono (T.later (show k ≤ t by unfold t;omega))
  have h₂ := (hh.composed T (U.inputs.mono inter_subset_right)).filter_mono (T.later (show s ≤ t by unfold t;omega))
  filter_upwards [U.same_point,hv.eventually (T.here _ _),T.every.mp (h₁.and h₂),he.germ hS,hw]
    with x h₀ hx ha he hw
  have hh : ∀ᶠ u : ℝ in 𝓝 (P.place x).re,T.eval U.line F (x,u) = T.eval U.line G (x,u) := by
    filter_upwards [he,continuous_ofReal.continuousAt.eventually hw] with u he hu
    change T.point U.line (x,u) = _ at hu
    change F (T.point U.line (x,u)) = G (T.point U.line (x,u))
    rw [hu]
    exact he
  have hu := (T.D x).vertical_identity (F := Moving.sectionAt x (T.eval U.line F))
    (G := Moving.sectionAt x (T.eval U.line G)) hx.1 (fun z hz hu => ha z hz (by rw [hu];exact hx.2)) hh
  rw [← h₀]
  exact hu

end Hilbert16.Flags.Layout
