module

public import Hilbert16.Flags.Journey.Test
public import Hilbert16.Flags.TargetShape
public import Hilbert16.Realization.Moving.Prepare
public import Hilbert16.Transfer.Tree.Universal

@[expose] public section

/-! Testing at independently attained targets on a padded
forward range. The attaining paths need only stay in the
ordinary box on a fixed strip around the real line. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ}

lemma Moving.narrow_strip {drift : Option ℝ} (T : L.Moving m A B U p drift) {δ : ℝ} (hd : 0 < δ) (i : Fin (n+1)) (k : ℕ) :
    ∀ᶠ x in T.points k (T.zone i),|x.2.im| ≤ δ := by
  filter_upwards [T.here k (T.zone i),(T.val_large i k _).eventually_ge_atTop (4/δ)] with x hx ht
  have hu := (T.back k x.1).le.trans hx.2
  have hz := ((T.D x.1).zone_sector i hx.1).2.1
  have hl : T.val i x / 2 ≤ L.rate (T.a x.1) (T.b x.1) i x.2.re := ((T.D x.1).rates _ _ hu).lower
  have hv := (div_le_iff₀ hd).mp ht
  have he := mul_le_mul_of_nonneg_right hl hd.le
  have hp := (T.D x.1).rate_pos i hu
  apply le_of_mul_le_mul_right _ hp
  linarith

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

structure TargetFamily (L : Layout f l n) (m : Filter β) (B : ℝ) where
  anchor : β → α
  place : β → ℂ
  far : L.Approach m anchor (fun x => (place x).re)
  lower : ∀ᶠ x in m,-B ≤ (place x).re
  background : β → Fin (n+1) → ℂ → ℂ
  ord : β → Y

namespace TargetFamily
variable (P : L.TargetFamily m B (Y := Y))

def point (x : β) : Transfer.Point n Y :=
  (fun i => Complex.exp (L.path (P.anchor x) (P.background x) i (P.place x)),P.ord x)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
def front : L.Horizon m where
  a := P.anchor
  B := fun x => min B (1-(P.place x).re)
  limit := B
  upper := .of_forall fun _ => min_le_left ..
  far := P.far.forward (C:=1) (.of_forall fun x => by
    change (P.place x).re-1 ≤ -min B (1-(P.place x).re)
    linarith [min_le_right B (1-(P.place x).re)])

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma step {x : β} {u : ℝ} (hl : -B ≤ u) (hu : (P.place x).re-1 ≤ u) :
    -P.front.B x ≤ u := by
  change -min B (1-(P.place x).re) ≤ u
  have h : -u ≤ min B (1-(P.place x).re) := le_min (by linarith) (by linarith)
  linarith

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_lower : ∀ᶠ x in m,-P.front.B x ≤ (P.place x).re :=
  P.lower.mono fun _ hx => P.step hx (sub_le_self _ zero_le_one)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_test {M : ℝ} {b : Fin (n+1) → ℂ → ℂ} {x : β} (hb : L.Holo B M b) :
    L.Holo (P.front.B x) M b := hb.on_smaller (min_le_left ..)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_strip [l.NeBot] (M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in m, ∀ b, L.Holo B M b → -B ≤ (P.place x).re → ∀ v, |v| ≤ C / L.rate (P.anchor x) b i (P.place x).re →
      Flags.point (P.place x).re v ∈ window B ∧ 0 < (L.path (P.anchor x) b i (Flags.point (P.place x).re v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path (P.anchor x) b j) (Flags.point (P.place x).re v) := by
  filter_upwards [P.front.holomorphic_strip M C i,P.front.upper] with x hx hh b hb hu v hv
  obtain ⟨hw,hs⟩ := hx b (P.front_test hb) _ (P.step hu (sub_le_self _ zero_le_one)) v hv
  change P.front.B x ≤ B at hh
  exact ⟨⟨by linarith [hw.1],hw.2⟩,hs⟩

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_packets {M : ℝ} {H : P.front.Packet M → Prop} (he : ∀ᶠ p in P.front.packets M,H p) :
    ∀ᶠ x in m,∀ b (hb : L.Holo B M b) (hu : -B ≤ (P.place x).re),
      H ⟨x,⟨b,P.front_test hb⟩,⟨(P.place x).re,P.step hu (sub_le_self _ zero_le_one)⟩⟩ :=
  (P.front.packets_iff.mp he).mono fun _ h _ hb hu => h _ (P.front_test hb) _ (P.step hu (sub_le_self _ zero_le_one))

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_estimate [l.NeBot] (M C : ℝ) (k : ℕ) {i r : Fin (n+1)} (hi : i ≤ r) :
    ∃ K : ℝ,0 < K ∧ ∀ ε > 0,∀ᶠ x in m,∀ b,L.Holo B M b → P.place x ∈ L.angularStrip (P.anchor x) b r B C →
      Estimate (L.path (P.anchor x) b i) (P.place x) (L.realPath (P.anchor x) b i (P.place x).re)
        (L.rate (P.anchor x) b i (P.place x).re) k K ε := by
  obtain ⟨K,hK,he⟩ := P.front.forward_estimate M C k hi
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [he ε hε,P.front_lower] with x hx hu b hb hz
  exact hx b (P.front_test hb) _ ⟨hu,hz.2⟩

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma front_scale_estimate [l.NeBot] (M C : ℝ) (k : ℕ) {i r : Fin (n+1)} (hi : i ≤ r) :
    ∀ᶠ x in m,∀ b,L.Holo B M b → P.place x ∈ L.angularStrip (P.anchor x) b r B C →
      ‖iteratedDeriv k (Complex.exp ∘ L.path (P.anchor x) b i) (P.place x)‖ ≤
        Real.exp (2*L.realPath (P.anchor x) b i (P.place x).re) := by
  filter_upwards [P.front.forward_scale_estimate M C k hi,P.front_lower] with x hx hu b hb hz
  exact hx b (P.front_test hb) _ ⟨hu,hz.2⟩

structure Attains (bg : Fin (n+1) → Y → ℂ) (K : Set Y) where
  test : β → Fin (n+1) → ℂ → ℂ
  line : β × ℂ → Y
  real : ∀ x i,L.dep i → ∀ t : ℝ,(test x i t).im = 0
  control : ∀ d : ℝ,∃ M,∀ᶠ x in m,L.Holo d M (test x)
  margin : ∃ δ > 0,∀ᶠ x in m,∀ z : ℂ,|z.im| ≤ δ →
    line (x,z) ∈ K ∧ AnalyticAt ℂ (fun w => line (x,w)) z ∧ ∀ i,L.dep i → bg i (line (x,z)) = test x i z
  matchAt : ∀ᶠ x in m,L.Matches (test x) (P.background x) (P.place x) ∧ line (x,P.place x) = P.ord x

def pad (B : ℝ) (k : ℕ) := B+10*k+1

structure Tested (bg : Fin (n+1) → Y → ℂ) (J K : Set Y) (k : ℕ) (A U p : ℝ) where
  backstep : ℝ
  family : L.Moving m A backstep U p
  line : β × ℂ → Y
  inputs : family.Inputs bg J K line
  stage : ∀ᶠ x in m,family.stage k x ≤ (P.place x).re
  same : ∀ᶠ x in m,family.a x = P.anchor x ∧ L.Matches (family.b x) (P.background x) (P.place x) ∧
    line (x,P.place x) = P.ord x

variable {P} (h : P.Attains bg K) [l.NeBot] [m.NeBot]

include h in
private lemma Attains.prepare {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∃ (C N : ℝ) (T : L.Moving m A C U p), (∀ᶠ x in m,L.Holo (C+1) N (h.test x)) ∧
      (∀ᶠ x in m,T.a x = P.anchor x ∧ T.b x = h.test x) ∧ (∀ᶠ x in m,T.stage k x ≤ (P.place x).re) := by
  rcases P.far with ha|⟨b,hb,he,hu⟩
  · let C := pad B k
    obtain ⟨N,hN⟩ := h.control (C+1)
    have hb (i) (hi : L.dep i) : (fun x => (h.test x i (↑(1-C):ℂ)).re) =O[m] (fun _ => (1:ℝ)) := by
      refine IsBigO.of_bound N ?_
      filter_upwards [hN] with x hx
      rw [Real.norm_eq_abs,norm_one,mul_one]
      exact (abs_re_le_norm _).trans (hx.bounded _ (real_mem_window (by linarith)) i hi)
    let R : L.Ray m := ⟨P.anchor,fun _ => 1-C,.inl ha,C,.of_forall fun _ => by linarith,h.test,
      fun x i hi => h.real x i hi (1-C),hb⟩
    obtain ⟨T,_,hd,hT⟩ := hM.moving hA hp R (fun _ => show -C < 1-C by linarith) ha hN
    refine ⟨C,N,T,hN,hT,?_⟩
    filter_upwards [P.lower] with x hx
    change T.d x + 10*k ≤ _
    rw [hd]
    change 1-(B+10*k+1)+10*k ≤ _
    linarith
  obtain ⟨N,hN⟩ := h.control 1
  obtain ⟨q,hq⟩ := exists_nat_gt (U+1)
  obtain ⟨C,hC,hD⟩ := ((eventually_le_atBot (0:ℝ)).and
    ((Horizon.fixed hb).testPath_common hM hA U N hq)).exists
  have hv : ∀ᶠ x in m,L.Holo (C+1) N (h.test x) :=
    hN.mono fun x hx => hx.on_smaller (by linarith)
  let d := fun x => max (1-C) ((P.place x).re-10*k)
  have hd (x) : -C < d x := (by linarith : -C < 1-C) |>.trans_le (le_max_left ..)
  let R : L.Ray m := {
    anchor := P.anchor
    height := d
    far := P.far.forward (C:=10*k) (.of_forall fun _ => le_max_right ..)
    backstep := C
    lower := .of_forall fun x => (hd x).le
    test := h.test
    real := fun x i hi => h.real x i hi (d x)
    bounded := fun i hi => IsBigO.of_bound N (hv.mono fun x hx => by
      rw [Real.norm_eq_abs,norm_one,mul_one]
      exact (abs_re_le_norm _).trans (hx.bounded _ (real_mem_window (by linarith [hd x])) i hi)) }
  have hg : ∀ᶠ x in m,∃ D : L.TestPath (R.anchor x) (R.test x) A C U p,D.M=M ∧ D.N=q := by
    filter_upwards [he,hv] with x he hx
    rw [show R.anchor x = b from he]
    exact hD _ hx p hp
  obtain ⟨T,_,hd',hT⟩ := R.prepared hd hg
  refine ⟨C,N,T,hv,hT,?_⟩
  filter_upwards [hu.eventually_ge_atTop (1-C+10*k)] with x hx
  change T.d x + 10*k ≤ _
  rw [hd']
  change max (1-C) ((P.place x).re-10*k)+10*k ≤ _
  rw [max_eq_right (by linarith)]
  linarith

include h in
theorem Attains.tested_fixed {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∃ T : P.Tested bg J K k A U p,T.line = h.line := by
  obtain ⟨C,N,T,hN,hT,hs⟩ := h.prepare hM hA k hp
  obtain ⟨δ,hδ,hm⟩ := h.margin
  have hw : ∀ᶠ x in T.points 0 (T.zone 0),h.line x ∈ K ∧ AnalyticAt ℂ (fun w => h.line (x.1,w)) x.2 ∧
      ∀ i,L.dep i → bg i (h.line x) = T.b x.1 i x.2 := by
    filter_upwards [(T.anchor _ _).eventually hm,T.narrow_strip hδ _ _,(T.anchor _ _).eventually hT] with x hx hu ht
    rw [ht.2]
    exact hx _ hu
  have hv : ∀ᶠ x in m,L.Holo C N (T.b x) := by
    filter_upwards [hT,hN] with x ht hn
    rw [ht.2]
    exact hn.on_smaller (by linarith)
  have hi : T.Inputs bg J K h.line :=
    ⟨hj,⟨hk,hw.mono fun _ hx => hx.1,hw.mono fun _ hx => hx.2.1⟩,hw.mono fun _ hx => hx.2.2,N,hv⟩
  refine ⟨⟨C,T,h.line,hi,hs,?_⟩,rfl⟩
  filter_upwards [hT,h.matchAt] with x hx hm
  exact ⟨hx.1,hx.2.symm ▸ hm.1,hm.2⟩

include h in
theorem Attains.tested_line (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∀ᶠ A in atTop,∃ T : P.Tested bg J K k A U p,T.line = h.line := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  filter_upwards [eventually_ge_atTop M] with A hA
  exact h.tested_fixed hM hA hk hj k hp

include h in
theorem Attains.tested (hk : IsCompact K) (hj : K ⊆ J) (k : ℕ) (hp : p ∈ Icc 2 U) :
    ∀ᶠ A in atTop,Nonempty (P.Tested bg J K k A U p) :=
  (h.tested_line hk hj k hp).mono fun _ ⟨T,_⟩ => ⟨T⟩

end TargetFamily
end Hilbert16.Flags.Layout


