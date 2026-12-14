module

public import Hilbert16.Transfer.Release.Columns

@[expose] public section

/-! Smooth packets retain the damping as an analytic argument
at every level which sees the slow clock. -/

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

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}


variable {e C : ℝ} {o : Prop} {g : Y → ℂ}


open Metric

def packetJet (a b k : ℕ) (x : Point n Y) := P.admits.jetPacket (P.admits.count a) a b k (P.damp x,x.2)
def soft (t q : Fin (n+1)) (δ : ℝ) (a b : ℕ) := cutoff t δ (P.scaled t q (P.packetJet a b))

omit [m.NeBot] in
lemma soft_eq (x : β × ℂ) : T.eval ord (P.soft t q δ a b) x =
    approx (δ*T.modulus t x) (P.admits.jetPacket (P.admits.count a) a b)
      (T.eval ord (P.slopeAt t q) x,(T.eval ord P.damp x,ord x)) := by rw [T.modulus_eq]; rfl

variable {P} (h : T.Inputs bg J K ord) (hs : P.Prepared A) (hh : P.s ≤ i)
include h hs hh

lemma damp_mem : ∀ᶠ x in T.points 0 (T.annulus i),
    (T.eval ord P.damp x,ord x) ∈ ball 0 (1/2) ×ˢ J := by
  filter_upwards [(damp_zero h hs hh).eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2)),
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x ha hy
  exact ⟨ha,h.subset hy⟩

omit h hs
variable (ht : P.Saturated t) (hB : P.Window t B') (he : F.Reach e) (hk : L.child t ≤ i) (hu : i < t) (hq : q ≤ i)
include ht hB he hk hu hq

lemma Saturated.soft_columns : P.Coefficients t i (P.scaled t q (P.packetJet a b))
    (4*P.admits.total (P.admits.count a) e) (P.admits.speed e*B') := by
  let X := P.admits.packetColumn he a b
  intro β m _ A B U p T ord K h hs
  filter_upwards [ht.window hB h hs.1 (hu.trans ht.lt) hq,ht.slope_hol h hs.1 (hu.trans ht.lt) hk hq,
    damp_hol h hh, damp_mem h hs.1 hh] with x hx hz hd hy j
  exact ⟨((X.hol j _ hy).comp_of_eq (hd.prod analyticAt_snd) rfl).mul (hz.pow j),
    X.bound_at hx hy (Real.exp_pos _) j⟩

variable (hδ : Room (P.admits.speed e) B' δ t.val)
include hδ

lemma Saturated.converges_soft (hz : a=0∧b=0) : P.Converges i (P.soft t q δ a b) F.zeroth := by
  obtain ⟨rfl,rfl⟩ := hz
  let X := P.admits.packetColumn he 0 0
  intro β m _ A B U p T ord K h hs
  refine ht.limit_cutoff hk hu (ht.soft_columns (a := 0) (b := 0) hh hB he hk hu hq) hδ.pos X.pref
    (mul_nonneg X.base hB.1.le) hδ.one ?_ T h hs
  intro β m _ A B U p T ord K h hs k h₀ y hy ho
  have hp := (X.hol 0 (0,y) ⟨by simp,h.subset hy⟩).continuousAt.tendsto.comp
    (((damp_zero h hs.1 hh).mono_left h₀).prodMk_nhds ho)
  rw [P.admits.count_zero,P.admits.packet_origin] at hp
  refine hp.congr' (.of_forall fun x => ?_)
  simp [eval,packetJet,scaled]; rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma Saturated.valid_soft (a b : ℕ) : P.Valid i (P.soft t q δ a b) := by
  let X := P.admits.packetColumn he a b
  intro β m _ A B U p T ord K h hs
  exact ht.valid_cutoff hk hu (ht.soft_columns (a := a) (b := b) hh hB he hk hu hq) hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one T h hs

end SmallSlope
end Hilbert16.Flags.Layout
