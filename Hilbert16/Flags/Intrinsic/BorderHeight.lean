module

public import Hilbert16.Transfer.Tree.Sign
public import Hilbert16.Flags.RegisterVisit
public import Hilbert16.Flags.Segment.Overlap

@[expose] public section

/-! Incoming transitions avoid the real axis, on either side. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ} [l.NeBot]
  {L : Layout f l n} {M : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}

theorem FreezeContext.off_axis (hc : L.FreezeContext M y bg) (i : Fin (n+1)) (side : Bool) :
    ∀ᶠ x in L.sampleBorder y bg i side,(x.1 0).im ≠ 0 := by
  intro β m hm d B C p P Q h ht hp
  obtain ⟨A,hA⟩ := L.exists_fixed
  obtain ⟨_,T,_⟩ := h.fixedTest ht hc.analytic hc.symm hA le_rfl univ_mem 0 hp
  have he := T.same_point.filter_mono (P.border_le p i side)
  have hb : map P.select (P.border p i side) ≤ T.family.points 0 (T.family.active i 1) := (T.joins i side).1.upper 1 ⟨one_pos,le_rfl⟩
  have hl := (((hb.trans (T.family.active_zone i 1 0)).trans (T.family.zone_le (Fin.zero_le i) 0)).trans (T.family.sectors 0 0))
  filter_upwards [he,(h.border_height ht hc.analytic hc.symm hp i side).2,
    eventually_map.mp ((T.family.Z_sign 0 0).filter_mono hl)] with x he hx hu
  change ((P.point x).1 0).im ≠ 0
  rw [← he]
  exact mt hu.2.mp hx

end Hilbert16.Flags.Layout
