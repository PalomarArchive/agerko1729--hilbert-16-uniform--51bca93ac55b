module

public import Hilbert16.Transfer.Freeze.RapidSoft
public import Hilbert16.Transfer.Rapid.Drop

@[expose] public section

/-! Iterating slow release and slope release through
the lower analytic bands. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
open Gevrey Relative
variable {δ : ℝ} {o : Prop} {g : Y → ℂ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]
    {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (hB : P.Window t C) (hδ : Room S.speed C δ t.val)
include S ht hB hδ

lemma Saturated.rapid_term (hh : P.s ≤ t) (hk : L.child t < P.s) (hq : q < P.s) (a j : ℕ) :
    P.Supports (P.degreeTerm (fun j b => P.smoothAt t q δ (S.jet a j b)) j)
      P.s.isLt.le (j=0∧a=0) S.origin := by
  have hi := (prev_lt P.slow_ne).trans_le hh
  refine supports_degree fun b => ?_
  let X := S.jetColumn a j b
  have hd := ht.supports_smooth hB (le_prev hk) hi (le_prev hq) X (room_down hδ hi.le)
  refine hd.change (fun _ => trivial) ?_
  rintro ⟨rfl,rfl,rfl⟩
  rfl

lemma Saturated.rapid_inner (hh : P.s ≤ L.child t) (hq : q ≤ L.child t) (a : ℕ) :
    P.Supports (P.rapidSoft S t q δ a) (L.child t).isLt (a=0) S.origin := by
  let X := S.column a
  have hu := L.child_lt ht.dep
  let g := fun k y => S.jetPacket a k (0,y)
  have hg (k) : (P.book (L.child t)).Plain J (L.proper bg) (P.rapidJet S a k) (g k) :=
    P.base_plain hh (fun _ hy => X.hol k _ ⟨by simp,by simp,hy⟩)
  have hc (hz : a=0) : g 0 = S.origin := by
    subst a
    exact funext (S.at_origin 0 0)
  have hf : P.Coefficients t (L.child t) (P.scaled t q (P.rapidJet S a)) X.C (X.K*C) :=
    ht.rapid_columns S hB hh le_rfl hu hq
  have hv : P.Valid (L.child t) (P.rapidSoft S t q δ a) := ht.rapid_soft_valid S hB hh le_rfl hu hq hδ a
  have hl (hz : a=0) : P.Converges (L.child t) (P.rapidSoft S t q δ a) (g 0) := by
    rw [hc hz]; exact ht.rapid_soft_limit S hB hh le_rfl hu hq hδ hz
  have hd := supports_collect (fun _ hfr => ht.freezing_rapidSoft S hfr hB le_rfl hu hq hδ hh a) hv hl (L.coeff_pos ht.dep)
    (ht.collect_cutoff hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one hf) (ht.shifted le_rfl hq hg)
  exact hd.change id hc

theorem Saturated.rapid_soft (hh : P.s ≤ i) (hk : L.child t ≤ i) (hu : i < t) (hq : q ≤ L.child t) (a : ℕ) :
    P.Supports (P.rapidSoft S t q δ a) i.isLt (a=0) S.origin := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hk.eq_or_lt with rfl|hk
    · exact ht.rapid_inner S hB hδ hh hq a
    have hv : P.Valid i (P.rapidSoft S t q δ a) := ht.rapid_soft_valid S hB hh hk.le hu (hq.trans hk.le) hδ a
    have hl : (a=0) → P.Converges i (P.rapidSoft S t q δ a) S.origin :=
      ht.rapid_soft_limit S hB hh hk.le hu (hq.trans hk.le) hδ
    rcases hh.eq_or_lt with rfl|hh
    · exact supports_index (fun _ hfr => ht.freezing_rapidSoft S hfr hB hk.le hu (hq.trans hk.le) hδ le_rfl a) 0 P.slow_origin P.slow_pos hv hl
        (ht.rapid_drop S hB hδ hu.le hk.le (hq.trans hk.le) a)
        (ht.rapid_term S hB hδ hu.le hk (hq.trans_lt hk) a)
    have hn := ((Fin.zero_le _).trans_lt hk).ne'
    exact supports_lift (fun _ hfr => ht.freezing_rapidSoft S hfr hB hk.le hu (hq.trans hk.le) hδ hh.le a) hv hl (Supports.lower hn (ih _ (prev_lt hn) (le_prev hh) (le_prev hk) ((prev_lt hn).trans hu)))

end SmallSlope
end Hilbert16.Flags.Layout
