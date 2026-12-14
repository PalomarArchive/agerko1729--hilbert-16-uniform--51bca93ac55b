module

public import Hilbert16.Flags.Spans.Whole

@[expose] public section

/-! All active prefixes share the vertical Taylor germ of the highest representative. -/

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

variable {T W} {P H₀ : β × ℂ → ℂ} {c : ℂ}

lemma TraceTo.remove_patch (h : T.TraceTo k j (T.patch i ε G H₀ - fun _ => c) F)
    (he : ε ∈ Ioc (0:ℝ) (1/4)) : T.TraceTo k j (G - fun _ => c) F := by
  filter_upwards [h] with δ h N ξ hx
  filter_upwards [h N ξ hx,T.here _ _] with x h hx ha
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hz : (x.2.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  have hh : sectionAt x.1 (T.patch i ε G H₀ - fun _ => c) =ᶠ[𝓝 (x.2.re:ℂ)]
      sectionAt x.1 (G - fun _ => c) := (T.patch_germ (x:=(x.1,x.2.re)) he hu hz).sub .rfl
  exact (h (ha.congr hh.symm)).congr hh rfl

variable [m.NeBot] (hw : T.Weights W) (he : T.Selections W R) (hP : T.Pilot P c)
include hw he hP

theorem ZeroLine.trace (hl : T.ZeroLine W R P i w d)
    (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
    (hs : T.Shadows k i G (raw R w)) (hj : j ≤ i) :
    T.TraceTo (k+d+1) j (G - fun _ => c) (raw R (w++List.replicate (i.val-j.val) 0) - fun _ => c) := by
  induction hl generalizing k G with
  | base w I hb hv hu =>
    have hj' := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using (ZeroLine.base w I hb hv hu).trace_here hw he hP hg hd hs
  | step i w I hi hb hv d hu ih =>
    rcases hj.eq_or_lt with rfl|hj
    · simpa using (ZeroLine.step _ _ _ hi hb hv _ hu).trace_here hw he hP hg hd hs
    obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.follow_zero hw he hi hb)).exists
    have hd := hd.patch hδ hg.regular.costs (by omega)
    have hj' : j ≤ prev i := by change j.val ≤ i.val-1;omega
    have ht := ih hg hd (T.patch_shadow hi hδ) hj'
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,center_cons hi hj']
    exact ht.remove_patch hδ

end Hilbert16.Flags.Layout.Moving
