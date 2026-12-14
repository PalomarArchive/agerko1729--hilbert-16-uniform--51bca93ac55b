module

public import Hilbert16.Flags.IntermediateTrace

@[expose] public section

/-! Descent down the zero branch uses one common
real implicit jet on all active annuli. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {i j : Fin (n+1)} {k d : ℕ} {G F H : β × ℂ → ℂ} {ε : ℝ}
  {Y : Type} {R : β → TestPath.Bands Y} {w : List ℝ}

lemma TraceTo.unpatch (h : T.TraceTo k j (T.patch i ε G H) F) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.TraceTo k j G F := by
  filter_upwards [h] with δ h N ξ hx
  filter_upwards [h N ξ hx,T.here _ _] with x h hx ha
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hz : (x.2.re:ℂ) ∈ D.core i 1 :=
    (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  have hh := T.patch_germ (x := (x.1,x.2.re)) (G := G) (F := H) he hu hz
  exact (h (ha.congr hh.symm)).congr hh rfl

variable [m.NeBot] {μ : Fin (n+1) → ℝ} {c' : ℂ} [Zero Y]
  (hl : T.Leaf R μ 0 c' i w d) (hh : ∀ j,j ≠ 0 → μ j = 0) (hv : 0 < μ 0) (h : T.Expands R)
  (hg : T.Passable R i k w G) (hd : T.ThinDefect k (T.zone i) G)
  (ht : T.CenterTails R k w i) (hs : T.Shadows k i G (raw R w))
include hl hh hv h hg hd ht hs

lemma Leaf.trace_here : T.TraceTo (k+d+1) i G (raw R w) := by
  have hf : T.FastTail R i k w (raw R w) := by simpa using ht i le_rfl
  have hu (ε : ℝ) := hl.whole_trace (ε := ε) hh hv h hg hd (hf.congr_shadow hs)
  filter_upwards [hs] with δ hs N ε he
  filter_upwards [(hu ε N he).filter_mono (T.active_zone i δ _),hs.filter_mono (T.later (show k ≤ k+d+1 by omega))]
    with x hu hs ha
  exact (hu ha).span.congr .rfl hs

theorem Leaf.trace_branch (hj : j ≤ i) :
    T.TraceTo (k+d+1) j G (raw R (w++List.replicate (i.val-j.val) 0)) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    have hj' := le_antisymm hj (Fin.zero_le _)
    subst j
    simpa using (Leaf.terminal w I hb hc hc').trace_here hh hv h hg hd ht hs
  | step i w I hi hb d hu ih =>
    rcases hj.eq_or_lt with rfl|hj
    · simpa using (Leaf.step _ _ _ hi hb _ hu).trace_here hh hv h hg hd ht hs
    obtain ⟨δ,he,hP⟩ := ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and
      (hg.advance_eventually hi hb h)).exists
    have hz : weight (T.Z i) (μ i) = 1 := by ext x;simp [weight,hh i hi]
    rw [hz,one_mul,hh i hi] at hP
    rw [hh i hi] at ih
    have hd := hd.patch he hP.regular.costs (by omega)
    have hj' : j ≤ prev i := by change j.val ≤ i.val-1;omega
    have he' := ih hP hd (ht.lower hi (by omega)) (T.patch_shadow hi he) hj'
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,center_cons hi hj']
    exact he'.unpatch he

end Hilbert16.Flags.Layout.Moving


