module

public import Hilbert16.Transfer.Freeze.Geometric

@[expose] public section

/-! Transfer of ambient geometric bounds to every order of freezing. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i j : Fin (n+1)} {δ a C M : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ}
  {W : Bool → ℕ → Point n Y → ℂ} {tag : Point n Y → Bool}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

set_option maxHeartbeats 800000 in
theorem FreezingOn.shifted (hM : 0 < M) (hj : L.dep j) (ho : i < j) (hc : L.child j ≤ i)
    (hg : AnalyticOnNhd ℂ (bg j) J) (hδ : 0 < δ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (ht : ∀ z y,tag (z,y) = tag (z,0))
    (hr : ∀ z,L.Balanced bg z → F z = Gevrey.realize (fun w => L.depRadius bg j δ w-a)
      (W (tag (lowerPoint i z))) (lowerPoint i z))
    (hw : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ D ≥ (0:ℝ),∀ᶠ x in T.points 0 (T.active i e),let z := T.point ord x
        (tag =ᶠ[𝓝 (lowerPoint i z)] fun _ => tag z) ∧ ∀ k : ℕ,(k:ℝ) ≤ δ*‖T.Z j x‖ →
          Bound (W (tag z) k) (lowerPoint i z) (Real.exp (-(D*(1+T.re i x)))) (Gevrey.geom C k)) :
    L.FreezingOn M bg J i F := by
  let V := fun w => L.depRadius bg j δ w - a
  refine ⟨.shifted j δ a tag V W,?_,?_⟩
  · intro z y
    unfold RowFormula.shifted
    dsimp only
    rw [ht z y];rfl
  intro A hA β m _ B U p T ord K h
  filter_upwards [hw T hA h] with e hw N
  obtain ⟨D,hD,hb⟩ := hw
  obtain ⟨E,hE⟩ := h.radius_jets e (hM.trans_le hA) hc hg hδ N
  apply T.Frozen_price
  refine T.freeze_geometric (W:=W) (tag:=tag) (V:=V) (D:=E) hj ho hc hδ hD ha hC hr ?_ (hb.mono fun _ hx => hx.1) ?_ N ?_
  · filter_upwards [h.active_balanced i e] with x hx
    unfold V
    rw [depRadius,hx.depScale hj hc]
    simp [compensated]
  · filter_upwards [hb] with x hx k hk
    simp only [compensated,Option.elim_none,mul_one,Moving.point,Gevrey.upper] at hk
    exact hx.2 k ((Nat.cast_le.mpr (Nat.le_of_lt_succ hk)).trans (Nat.floor_le (by positivity)))
  filter_upwards [hE] with x hx
  refine ⟨hx.1.sub contDiffAt_const,fun k hk hk' => ?_⟩
  unfold V
  rw [Gevrey.jet_sub_const hx.1 hk' (by omega)]
  exact hx.2 k hk'

end Hilbert16.Flags.Layout
