module

public import Hilbert16.Flags.WideTaylor

@[expose] public section

/-! The outermost patch preserves any requested positive
core margin. At the flank it agrees with the incoming row. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {δ : ℝ}
  [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}

theorem Leaf.extend_outer (hl : T.Leaf R μ c c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hi : i ≠ 0) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ F,T.CenterExtension i (k+d) (μ 0) c G F ∧ F =ᶠ[T.points (k+d) (T.core i δ)] G ∧
      F =ᶠ[T.flank i (k+d)] child R w 0 := by
  cases hl with
  | terminal => exact (hi rfl).elim
  | step i w I hi hb d ht =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters (by linarith [hδ.1] : 0 < δ/4)).and
      (hg.advance_eventually hi hb h)).exists
    have he' : ε ∈ Ioc (0:ℝ) (1/4) := ⟨he.1,by linarith [hδ.2,he.2]⟩
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul] at hP
    have hd := hd.patch he' hP.regular.costs (by omega)
    obtain ⟨F,hF⟩ := ht.extend_center hh h hP hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    let j := k+3*I.card+1+d
    have hf : F =ᶠ[T.points j (T.sector i)] T.patch i ε G (child R w (μ i)) :=
      (hF.germ.filter_mono (sector_in_core hi)).mono fun _ h => h.eq_of_nhds
    refine ⟨F,⟨hF.smooth,hF.defect,hF.limit,?_⟩,?_,?_⟩
    · filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
      exact hf.trans (T.patch_germ he' ((T.back _ _).trans_le hx.2) hx.1)
    · filter_upwards [hf.filter_mono (T.core_sector _ _ hδ),T.here _ _] with x hf hx
      obtain ⟨hu,hm⟩ := ((T.D x.1).core_iff hδ).mp hx.1
      have hB : T.blend i ε x = 1 :=
        ((T.D x.1).blend_one (TestPath.full he') hu ((T.back _ _).trans_le hx.2) (by linarith [he.2,hδ.1])).eq_of_nhds
      exact hf.trans (T.patch_inner hB)
    rw [hh i hi] at hf
    exact (hf.filter_mono ((T.flank_le _ _).trans (T.sectors _ _))).trans (T.flank_patch _ _ (TestPath.full he'))

end Hilbert16.Flags.Layout.Moving

