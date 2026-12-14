module

public import Hilbert16.Dynamic.Coordinates
public import Hilbert16.Transfer.Tree.Generated

@[expose] public section

/-! Convergent expressions on tests with nonholomorphic backgrounds. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated
open scoped Classical
variable {α β : Type*} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y I P' : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
  [Fintype P'] [Fintype I] {J : Set Y} {ord : β × ℂ → Y}
  {H : P' → Space Y I ℂ → ℂ}

theorem regular_read_motion [Driven drift] (a : Generators (q+1) P' I) (z : q+1 ≤ n+1)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend z (a.step j)))
    (ho : T.OnBand ord J (top z)) (hs : T.RegularInput (top z) 0 (T.zone (top z)) ord)
    (h : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Regular (top z) 0 (T.zone (top z)) (T.read z a H ord) := by
  let χ := character (T.stack z)
  let R := a.inputs χ
  let i := top z
  have hr : Tendsto R (T.points 0 (T.zone i)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => T.character_small z hA (a.pos j) (hb j) 0
  have hn := (T.re_large i 0).eventually_ge_atTop 0
  have hu : T.RegularInput i 0 (T.zone i) R :=
    RegularInput.pi (fun j => T.character_motion z hA (a.step j) 0) hn
  have ht : T.read z a H ord = ∑ u, χ (.ofAdd (a.shift u)) * (fun x => H u (ord x,R x)) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [ht]
  refine Regular.sum ?_ hn
  intro u _
  exact (T.character_motion z hA (a.shift u) 0).mul ((hs.prod hu hn).comp_small ho.compact ho.mem hr (fun _ hy => h _ hy u))

theorem fits_generated_motion [Driven drift] (h : q ≤ n+1) (a : Generators q P' I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (hs : ∀ i, T.RegularInput i 0 (T.zone i) ord) (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) :
    T.Fits ord (Tree.generated h a H) h := by
  induction q generalizing P' I with
  | zero => trivial
  | succ q ih =>
    have ht := ho.higher (Fin.zero_le (top h))
    rw [Tree.generated,Fits,FitsOn]
    refine ⟨(T.regular_read_motion a h hA hb ht (hs _) ha).row,fun t => ?_,fun d ε he => ?_⟩
    · split
      · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
        intro j
        change Buffers A (extend _ (Exponent.tail (a.step j.val)))
        rw [extend_tail h j.2]
        exact hb j.val
      exact T.fits_zero _ _
    have hz := T.extraction_read a h ht ha he d
    have hh : T.partialSum ord (top h) (a.cut d) (fun t =>
        if t ∈ range a.level then Tree.generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0) =
        ∑ t ∈ a.cut d, Expansion.weight (T.Z (top h)) (-t) *
          T.read ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) ord := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [ite_eq_left (a.mem_cut.mp ht).1,T.generated_eval]
    rw [← hh] at hz
    exact hz

end Hilbert16.Flags.Layout.Moving
