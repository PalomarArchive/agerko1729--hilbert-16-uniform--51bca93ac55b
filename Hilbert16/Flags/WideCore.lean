module

public import Hilbert16.Flags.CoreLeaf

@[expose] public section

/-! Uniform pivot recovery up to every fixed positive margin. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i : Fin (n+1)} {k d : ℕ} {G : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {s t : ℝ} {I : Finset ℝ} {w : List ℝ}

lemma Budget.lower (h : T.Budget R i w t I) (hs : s ∈ I) (hle : s ≤ t) : T.Budget R i w s I :=
  ⟨hs,h.remainder.imp fun _ hu => ⟨hle.trans_lt hu.1,hu.2⟩,h.next,fun hi b hb hu => h.earlier hi b hb (hu.trans_le hle),
    h.bounded,fun hi b hb hu => h.zero hi b hb (hu.trans_le hle)⟩

lemma cores_le (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.core i δ) ≤ T.points k (T.core i ε) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  obtain ⟨hs,hm⟩ := ((T.D x.1).core_iff hd).mp hx.1
  exact ((T.D x.1).core_iff he).mpr ⟨hs,h.trans hm⟩

lemma sector_in_core (hi : i ≠ 0) : T.points k (T.sector i) ≤ T.points k (T.core (prev i) 1) := by
  refine T.points_le le_rfl ?_
  exact (T.here _ _).mono fun x hx => (T.D x.1).core_nested (prev_lt hi) hx.1

variable [m.NeBot] {μ : Fin (n+1) → ℝ} {c c' : ℂ}

lemma Passable.advance_eventually [Driven drift] (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Budget R i w t I)
    (h : T.Expands R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), T.Passable R (prev i) (k+3*I.card+1) (w ++ [t])
      (T.patch i ε (weight (T.Z i) t * G) (child R w t)) := by
  have hh := hb.later (show k ≤ k+3*I.card by omega)
  obtain ⟨hv,hF⟩ := ha.next hi t ha.mem
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4),hh.isolation (hb.isolate ha h),hF.extend] with ε hε he hf
  have hu := prev_lt hi
  refine ⟨?_,hv,hf hε (hh.normalize (TestPath.full hε) t) he,T.patch_same hu.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hu
  omega

theorem Leaf.fixed_margin [Driven drift] (hl : T.Leaf R μ c c' i w d) (h : T.Expands R) (hg : T.Passable R i k w G)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto (T.factors μ i * G) (T.points (k+d) (T.core i δ)) (𝓝 c) := by
  cases hl with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.isolation (hg.isolate hb h)
    obtain ⟨ε,hε,hi,h₁,h₂⟩ := ((TestPath.small_parameters hd.1).and (hi.and (hc.and hc'))).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.trans hd.2⟩
    have hm := (hh.normalize he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [T.factors_zero,← Nat.add_assoc]
    exact hm.2.mono_left (cores_le he hd hε.2)
  | step i w I hi hb d ht =>
    obtain ⟨ε,hε,hP⟩ := ((TestPath.small_parameters (half_pos hd.1)).and (hg.advance_eventually hi hb h)).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,by linarith [hε.2,hd.2]⟩
    have hm := (ht.normalized h hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,T.factors_next μ hi,mul_assoc]
    refine (hm.mono_left ((T.core_sector _ _ hd).trans (sector_in_core hi))).congr' ?_
    filter_upwards [T.here _ _] with x hx
    obtain ⟨hz,hb⟩ := ((T.D x.1).core_iff hd).mp hx.1
    have hB : T.blend i ε x = 1 :=
      ((T.D x.1).blend_one he hz ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hd.1])).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]

end Hilbert16.Flags.Layout.Moving
