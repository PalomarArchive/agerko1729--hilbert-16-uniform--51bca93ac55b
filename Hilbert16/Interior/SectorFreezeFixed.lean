module

public import Hilbert16.Interior.SectorHalo
public import Hilbert16.Transfer.Freeze.Lateral

@[expose] public section

/-! Uniform freezing of fixed-charge lateral coefficients. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Canvas
open Transfer AnalyticSeries Sector Moving
variable {α β Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i r t : Fin (n+1)} {A B U p M b s : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {J' : Set Z} {g : Y → Z}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable [CompleteSpace Z] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem Carrier.fixed_freezing (D : Carrier J) (P : L.Canvas bg J) (H : Row J' b s) (j : ℕ)
    (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J') (hi : t ≤ i) (hu : i < Fin.last n)
    (ho : IsOpen J') (_hM : ∀ A ≥ M,P.SafeBook A) :
    L.FreezingOn M bg J i (fun w => H.fn (Tree.sign w) j (D.arg t w,g w.2)) := by
  let G := fun σ w => H.fn σ j (D.arg t w,g w.2)
  refine FreezingOn.lateral (G:=G) (C:=H.B*(1/16)^j) hu ?_ ?_
  · intro z σ; unfold G; rw [D.lower_arg hi];rfl
  intro β m _ A B U p T ord K _ h e
  filter_upwards [D.halo hi h e b j,ordinary_halo ha hg ho h i e] with v hv hy
  have hh := H.hol (T.tag v.1) j (D.arg t v.2,g v.2.2) ⟨hv.2.1,hy.2⟩
  have hb := H.bound (T.tag v.1) j hv.2.1 hy.2
  simp only [growth,max_eq_left (div_le_one_of_le₀ hv.2.2.1 (norm_nonneg _)),Real.log_one,mul_zero,Real.exp_zero,mul_one] at hb
  exact ⟨hh.comp_of_eq (hv.1.prod (hy.1.comp_of_eq analyticAt_snd rfl)) rfl,hb⟩

end Hilbert16.Flags.Layout.Canvas
