module

public import Hilbert16.Interior.SectorHalo
public import Hilbert16.Transfer.Freeze.Lateral

@[expose] public section

/-! The two kinds of ordinary argument in a lateral transfer and
their uniform continuation from each nonterminal active point. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Canvas
open Transfer AnalyticSeries Sector Moving
variable {α β Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i r t : Fin (n+1)} {A B U p M b s : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {J' : Set Z} {g : Y → Z}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

def Mode (J : Set Y) (t : Fin (n+1)) (b : ℝ) (arg : Point n Y → ℂ) (tag : Point n Y → Bool) :=
  (∃ v ≤ t,∃ D : Carrier J,arg = D.arg v ∧ tag = Tree.sign) ∨
    ∃ (F : Y → ℂ) (e : Bool),arg = F ∘ Prod.snd ∧ tag = (fun _ => e) ∧ AnalyticOnNhd ℂ F J ∧
      ∀ y ∈ J,F y ∈ (half e b).region ∧ 1 ≤ ‖F y‖

namespace Mode
variable {arg : Point n Y → ℂ} {tag : Point n Y → Bool} (hm : Mode J t b arg tag)
include hm

lemma lower (hi : t ≤ i) (z : Point n Y) : arg (lowerPoint i z) = arg z ∧ tag (lowerPoint i z) = tag z := by
  rcases hm with ⟨v,hv,D,rfl,rfl⟩ | ⟨F,j,rfl,rfl,_⟩
  · exact ⟨D.lower_arg (hv.trans hi) z,lower_sign i z⟩
  exact ⟨rfl,rfl⟩

lemma stationary (z : Fin (n+1) → ℂ) (y : Y) : tag (z,y) = tag (z,0) := by
  rcases hm with ⟨v,hv,D,rfl,rfl⟩ | ⟨F,j,rfl,rfl,_⟩ <;> rfl

lemma tag_at (hu : i < Fin.last n) {e : ℝ} (he : e ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in T.points 0 (T.active i e),tag =ᶠ[𝓝 (lowerPoint i (T.point ord x))] fun _ => tag (T.point ord x) := by
  rcases hm with ⟨v,hv,D,rfl,rfl⟩ | ⟨F,j,rfl,rfl,_⟩
  · exact T.lower_tag ord hu he
  exact .of_forall fun _ => .rfl

lemma around (hi : t ≤ i) (h : T.Inputs bg J K ord) (e : ℝ) :
    ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ arg v.2 ∧
      arg v.2 ∈ (half (tag (T.point ord v.1)) b).region ∧ 1/2 ≤ ‖arg v.2‖ ∧
        ‖arg (T.point ord v.1)‖ ≤ 5/4*‖arg v.2‖ := by
  rcases hm with ⟨v,hv,D,rfl,rfl⟩ | ⟨F,j,rfl,rfl,hF,hb⟩
  · exact D.halo (hv.trans hi) h e b (1/2)
  have ha := ordinary_halo hF (fun _ hy => (hb _ hy).1) (half j b).isOpen h i e
  have hg := ((h.ord_change i e hF).gap (T.halo_large ord i e)).norm
  rw [norm_zero] at hg
  filter_upwards [ha,hg.eventually_le_const (by norm_num : (0:ℝ)<1/10),
    (T.halo_zone ord i e).eventually (h.band.higher (Fin.zero_le _)).mem] with v ha hg hy
  have ht := (hb _ (h.subset hy)).2
  have hs := norm_sub_norm_le (F (ord v.1)) (F v.2.2)
  rw [norm_sub_rev] at hs
  change ‖F v.2.2 - F (ord v.1)‖ ≤ 1/10 at hg
  exact ⟨ha.1.comp_of_eq analyticAt_snd rfl,ha.2,by change 1/2 ≤ ‖F v.2.2‖; linarith,
    by change ‖F (ord v.1)‖ ≤ 5/4*‖F v.2.2‖; linarith⟩

end Mode
end Hilbert16.Flags.Layout.Canvas
