module

public import Hilbert16.Flags.HeightDefect

@[expose] public section

/-! Along a zero chain the patched representative extends
to the lowest scale and agrees as a germ on the top core. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ}

structure CenterExtension (i : Fin (n+1)) (k : ℕ) (v : ℝ) (c : ℂ) (G F : β × ℂ → ℂ) : Prop where
  smooth : T.Regular 0 k (T.zone 0) F
  defect : T.ThinDefect k (T.zone 0) F
  limit : Tendsto (weight (T.Z 0) v * F) (T.points k (T.core 0 1)) (𝓝 c)
  germ : ∀ᶠ x in T.points k (T.core i 1),sectionAt x.1 F =ᶠ[𝓝 x.2] sectionAt x.1 G

variable {T} [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ} {Y : Type} [Zero Y]
  {R : β → TestPath.Bands Y} {w : List ℝ}

theorem Leaf.extend_center {T : L.Moving m A B U p} (hl : T.Leaf R μ c c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0)
    (h : T.Expands R) (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) :
    ∃ F,T.CenterExtension i (k+d) (μ 0) c G F := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    have he := (Leaf.terminal w I hb hc hc').normalized h hg
    rw [T.factors_zero] at he
    exact ⟨G,(hg.later (Nat.le_add_right _ _)).regular,hd.restrict (T.later (Nat.le_add_right _ _)),he.2,
      .of_forall fun _ => .rfl⟩
  | step i w I hi hb d ht ih =>
    obtain ⟨ε,he,hP⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.advance_eventually hi hb h)).exists
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul] at hP
    have hd := hd.patch he hP.regular.costs (by omega)
    obtain ⟨F,hF⟩ := ih hP hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine ⟨F,hF.smooth,hF.defect,hF.limit,?_⟩
    filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
    exact hf.trans (T.patch_germ he ((T.back _ _).trans_le hx.2) hx.1)

end Hilbert16.Flags.Layout.Moving
