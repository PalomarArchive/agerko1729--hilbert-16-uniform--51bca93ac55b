module

public import Hilbert16.Flags.Drifting.Smooth
public import Hilbert16.Flags.Drifting.Jets
public import Hilbert16.Dynamic.Shape

@[expose] public section

/-! Side contours and path regularity for the moving background. -/

noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  (L : Layout f l n) (B W Y : ℝ) {C A ε : ℝ}

theorem drift_slab (hC : C ≤ W) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ L.driftWindow a b B W ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, ContDiffAt ℝ 2 (L.path a b j) (point u v) := by
  let R := L.driftRay B W Y
  have h := L.drift_smooth B W Y
  have hw := h.width C i
  have hs := L.drift_cover (B := B) (Y := Y) hC i
  have hb := hs.controlled i
  have ha := h.no_poles hw hb
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := L.driftPackets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with a ha b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,L.path_smooth (fun j _ => hb.smooth _ hs j) ha⟩

theorem drift_shape (hC : C ≤ W) (hc : Real.pi/2 < C) (ha : 0 ≤ A)
    (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y → ∀ K ∈ Icc 2 U,
      L.ShapeGeometry a b i B C A K ε := by
  have h := L.drift_smooth (B+1) W Y
  have hs := L.drift_cover (B := B+1) (Y := Y) hC i
  have hd := L.driftPackets_iff.mp (h.side_segment hc (hs.controlled i) he ha U)
  filter_upwards [L.drift_slab (B+1) W Y hC i,hd,L.eventually_ready] with a hw hd ha b hb K hk
  refine ⟨fun u hu => hd b hb u hu K hk,?_,?_,?_⟩
  · intro u hu v hv
    have hp := hw b hb u hu v hv
    exact ⟨hp.2.1,fun j hj => (hp.2.2 j hj).of_le (by norm_num)⟩
  · exact fun u hu v hv => hb.symmetric _ (hw b hb u hu v hv).1
  exact fun u hu => (hb.rate_seam ha (by linarith) i).contDiffAt

end Hilbert16.Flags.Layout
