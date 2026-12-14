module

public import Hilbert16.Flags.Freezing.One
public import Hilbert16.Flags.Freezing.Assign
public import Hilbert16.Flags.SignedChange
public import Hilbert16.Flags.CoreContact

@[expose] public section

/-! Replacing a background by its germ preserves all frozen jets. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ} {g : Y → ℂ}

lemma LocalJetResolved.change {D : Tree n Y (n+1)} (hd : L.LocalJetResolved bg y D)
    (he : ∀ᶠ u in 𝓝 y, ∀ i,L.dep i → bg i u = bh i u) : L.LocalJetResolved bh y D := by
  obtain ⟨J,hJ,hD⟩ := hd
  let E := {u | ∀ i,L.dep i → bg i u = bh i u}
  have hs := hD.restrict (K := J ∩ interior E) inter_subset_left
  obtain ⟨k,M,hf⟩ := hs.frozen
  exact ⟨_,inter_mem hJ (interior_mem_nhds.mpr he),hs.signed.change (fun _ hx => interior_subset hx.2),
    hs.clean,k,M,hf.change (fun _ hx => mem_interior_iff_mem_nhds.mp hx.2)⟩

lemma JetTrace.change (h : L.JetTrace bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.JetTrace bh y F g := by
  obtain ⟨D,hD,hf,hg⟩ := h
  exact ⟨D,hD.change he,hf.filter_mono (interiorFilter_change he),hg⟩

lemma JetDisplaced.change (h : L.JetDisplaced bg y F g) (he : ∀ᶠ z in 𝓝 y, ∀ i,L.dep i → bg i z = bh i z) :
    L.JetDisplaced bh y F g :=
  JetTrace.change h ((continuous_fst.tendsto (y,(0:Point n Y))).eventually he)

variable [IsScalarTower ℝ ℂ Y]

theorem Model.jetDisplaced [l.NeBot] {J : Set Y} (P : L.Model bg J) (hj : J ∈ 𝓝 y) :
    L.JetDisplaced bg y P.value P.base := by
  let Q := P.shift.restrict interior_subset
  obtain ⟨M,hM⟩ := eventually_atTop.mp Q.safe
  obtain ⟨D,hD,hr,hc,hs,hf⟩ := Q.freezing_family isOpen_interior hM
  refine ⟨D,⟨_,interior_mem_nhds.mpr (shiftDomain_mem hj),hD.development hs,hD.clean,0,M,hf.since 0⟩,?_,?_⟩
  · change D.root = P.shift.value at hr
    rw [hr]
    refine .of_forall fun x => ?_
    rw [Model.value,P.shift_action]
    rfl
  rw [hc]
  rfl

end Hilbert16.Flags.Layout
