module

public import Hilbert16.Flags.Spans.Follow

@[expose] public section

/-! An extension to the widest strip after subtraction of the shared terminal pilot. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

variable {T W} {P : β × ℂ → ℂ} {c : ℂ} [m.NeBot]
  (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP

theorem ZeroLine.extend (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) :
    ∃ (F : β × ℂ → ℂ) (v : ℝ),0 < v ∧ T.CenterExtension i (k+d) v 0 (G-P) (F-P) := by
  induction hl generalizing k G with
  | base w I hb hs hpilot =>
    obtain ⟨hr,ht⟩ := hP.subtract hg.regular hd
    have hc := hg.base_collar hw he hb hpilot
    have hz : k ≤ k+3*I.card := Nat.le_add_right _ _
    obtain ⟨v,hv,h⟩ := (hr.restrict (T.later hz)).base_extension hc (ht.restrict (T.later hz))
    exact ⟨G,v,hv,by rwa [← Nat.add_assoc]⟩
  | step i w I hi hb hs d hh ih =>
    obtain ⟨ε,hε,hg⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have ht := hd.patch hε hg.regular.costs (by omega)
    obtain ⟨F,v,hv,hF⟩ := ih hg ht
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    refine ⟨F,v,hv,hF.smooth,hF.defect,hF.limit,?_⟩
    filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
    exact hf.trans ((T.patch_germ hε ((T.back _ _).trans_le hx.2) hx.1).sub .rfl)

theorem ZeroLine.outer (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G) (hi : i ≠ 0) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∃ (F : β × ℂ → ℂ) (v : ℝ),0 < v ∧ T.CenterExtension i (k+d) v 0 (G-P) (F-P) ∧
      F =ᶠ[T.points (k+d) (T.core i δ)] G ∧ F =ᶠ[T.flank i (k+d)] child R w 0 := by
  cases hl with
  | base => exact (hi rfl).elim
  | step i w I hi hb hs d ht =>
    obtain ⟨ε,hε,hg'⟩ := ((TestPath.small_parameters (by linarith [hδ.1] : 0 < δ/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have he' : ε ∈ Ioc (0:ℝ) (1/4) := ⟨hε.1,by linarith [hδ.2,hε.2]⟩
    have hd := hd.patch he' hg'.regular.costs (by omega)
    obtain ⟨F,v,hv,hF⟩ := ht.extend hw he hP hg' hd
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega]
    let j := k+3*I.card+1+d
    have hf : F =ᶠ[T.points j (T.sector i)] T.patch i ε G (child R w 0) :=
      (hF.germ.filter_mono (sector_in_core hi)).mono fun _ h => sub_left_inj.mp h.eq_of_nhds
    refine ⟨F,v,hv,⟨hF.smooth,hF.defect,hF.limit,?_⟩,?_,?_⟩
    · filter_upwards [hF.germ.filter_mono (T.inner hi _),T.here _ _] with x hf hx
      exact hf.trans ((T.patch_germ he' ((T.back _ _).trans_le hx.2) hx.1).sub .rfl)
    · filter_upwards [hf.filter_mono (T.core_sector _ _ hδ),T.here _ _] with x hf hx
      obtain ⟨hu,hm⟩ := ((T.D x.1).core_iff hδ).mp hx.1
      have hB : T.blend i ε x = 1 :=
        ((T.D x.1).blend_one (TestPath.full he') hu ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hδ.1])).eq_of_nhds
      exact hf.trans (T.patch_inner hB)
    exact (hf.filter_mono ((T.flank_le _ _).trans (T.sectors _ _))).trans (T.flank_patch _ _ (TestPath.full he'))

end Hilbert16.Flags.Layout.Moving
