module

public import Hilbert16.Flags.Drifting.Line
public import Hilbert16.Flags.Drifting.Background
public import Hilbert16.Defects.Vertical

@[expose] public section

/-! The real and vertical jets of the logarithmic paths on
the moving strip. -/

noncomputable section
open Filter Asymptotics Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α γ : Type*} {l : Filter α} {q : Filter γ} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {B W Y C : ℝ} {i j r : Fin (n+1)} {w : L.DriftPacket B W Y → ℝ}

def DriftCover (w : L.DriftPacket B W Y → ℝ) : Prop :=
  ∀ᶠ p in slab (L.driftPackets B W Y) w, point p.1.2.2.val p.2 ∈ L.driftWindow p.1.1 p.1.2.1.val B W

theorem drift_cover [l.NeBot] (hC : C ≤ W) (i : Fin (n+1)) :
    L.DriftCover ((L.driftRay B W Y).strip i C) := by
  let R := L.driftRay B W Y
  have hs := L.drift_smooth B W Y
  filter_upwards [slab_width,slab_fst.eventually (hs.rate_order (Fin.zero_le i)),
    slab_fst.eventually ((hs.D_grows i).eventually_gt_atTop 0)] with p hp ho hd
  simp only [driftWindow,mem_ofPred_eq,point_re,point_im]
  exact ⟨L.drift_lower _,(mul_le_mul_of_nonneg_left ho (abs_nonneg _)).trans (((le_div_iff₀ hd).mp hp).trans hC)⟩

lemma drift_cover_zero : L.DriftCover (B := B) (W := W) (Y := Y) 0 := by
  filter_upwards [slab_width] with p hp
  rw [abs_nonpos_iff.mp hp,point_zero]
  exact p.1.2.1.2.mem (L.drift_lower _)

variable {L}
lemma DriftCover.test (h : L.DriftCover w) (S : (L.driftRay B W Y).Slice w q) (hj : L.dep j) :
    Jet 2 q S.time (S.test j) 1 1 := by
  refine S.real_test (Y := Y) ?_
  filter_upwards [S.far.eventually h] with p hp
  exact ⟨(S.idx p).2.1.2.smooth _ hp j hj,(S.idx p).2.1.2.size _ hp j hj⟩

lemma DriftCover.controlled (h : L.DriftCover w) (i : Fin (n+1)) :
    (L.driftRay B W Y).Controlled w i := by
  let R := L.driftRay B W Y
  have hh : ∀ᶠ p in slab (L.driftPackets B W Y) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ Y := by
    filter_upwards [h] with p hp j hj
    have hf := (p.1.2.1.2.smooth _ hp j hj).differentiableAt (by norm_num)
    have hd := hf.hasFDerivAt.comp_hasDerivAt _ (point_deriv _ _)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv]
    exact p.1.2.1.2.derivative hp hj _ norm_I
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound Y ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one,mul_one]
  exact (hp j hj).2

variable [l.NeBot]

lemma DriftCover.bounds (h : L.DriftCover w) (S : (L.driftRay B W Y).Slice w q)
    (hw : Width (L.driftPackets B W Y) w ((L.driftRay B W Y).D i)) :
    S.Bounds 2 i :=
  S.bounds (L.drift_smooth B W Y) i hw (h.controlled i) (fun _ _ hj => h.test S hj)

lemma DriftCover.taylor (h : L.DriftCover w) (hr : L.dep r)
    (hw : Width (L.driftPackets B W Y) w ((L.driftRay B W Y).D (L.child r))) :
    ∀ᶠ p in slab (L.driftPackets B W Y) w, |(sample ((L.driftRay B W Y).P r) p).re - (L.driftRay B W Y).F r p.1|
      ≤ (L.driftRay B W Y).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := L.driftRay B W Y
  refine (L.drift_smooth B W Y).child_taylor hr hw (h.controlled _) (fun _ hi => h.test (R.vertical w) hi) ?_
  refine Eventually.of_forall fun a => ?_
  have hc : Continuous (fun v : ℝ => |v| * R.D 0 a) := continuous_abs.mul continuous_const
  have hh : |(0:ℝ)| * R.D 0 a < W := by simpa using a.2.1.2.positive
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with v hv
  have hu : point (R.height a) v ∈ L.driftWindow a.1 a.2.1.val B W := by
    simp only [driftWindow,mem_ofPred_eq,point_re,point_im]
    exact ⟨L.drift_lower a,hv.le⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)

variable (L) (B W Y : ℝ)
theorem drift_rates :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := L.driftRay B W Y
  have h := L.drift_smooth B W Y
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    L.drift_cover_zero.bounds R.horizontal (zero_width _ _)
  have hp : ∀ᶠ p in L.driftPackets B W Y, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact L.driftPackets_iff.mp hp
end Hilbert16.Flags.Layout
