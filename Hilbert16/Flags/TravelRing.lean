module

public import Hilbert16.Flags.Crossing
public import Hilbert16.Flags.TreeTravel

@[expose] public section

/-! Sums and products preserve receding expansions.
A bounded phase change still tends to infinity on shrinking collars. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable {T W X} [m.NeBot]

theorem Similar.narrow_large (hs : T.Similar W) (i k) : Tendsto (fun x => (W i x).re) (T.narrow i k) atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ᶠ x in T.points k (T.collar i ε),b ≤ (W i x).re
  filter_upwards [hs.later i k 1,tiny] with ε ht he
  obtain ⟨C,hC⟩ := ht
  have hz := (T.re_large i k).mono_left (T.collar_zone i k he)
  filter_upwards [hC,hz.eventually_ge_atTop (b+C)] with x hx hz
  rw [norm_weight,Real.exp_le_exp,Pi.sub_apply,Complex.sub_re,one_mul,zero_mul,sub_zero] at hx
  change (T.Z i x).re - (W i x).re ≤ C at hx
  change b+C ≤ (T.Z i x).re at hz
  linarith

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {E : Tree n Y q} {h : q ≤ n+1}

theorem Travel.sum {I : Type*} (s : Finset I) {D : I → Tree n Y q}
    (hl : ∀ i ∈ s, (D i).Legal J) (hf : ∀ i ∈ s, T.Travel W X (D i) h) :
    T.Travel W X (Tree.sum s D) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,fun t => ih (fun i hi => (hl i hi).unroll.2 t) (fun i hi => (hf i hi).2.1 t),?_⟩
    · rw [Tree.sum_at]
      exact NearRow.sum fun i hi => (hf i hi).1
    exact Tree.Crossing.sum _ hl (fun i hi => (hf i hi).2.2)

theorem Travel.product (hs : T.Similar W) (hd : T.Travel W X D h) (he : T.Travel W X E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.Travel W X (D.product E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨hd.1.mul he.1,fun t => ?_,Tree.Crossing.product hd.2.2 he.2.2 ((hs.narrow_large (top h) 0).eventually_ge_atTop 0)⟩
    exact sum _ (fun u _ => (hv.unroll.2 _).product (hw.unroll.2 _))
      (fun u _ => ih (hd.2.1 _) (he.2.1 _) (hv.unroll.2 _) (hw.unroll.2 _))

theorem Travel.plus (hd : T.Travel W X D h) (he : T.Travel W X E h) (hv : D.Legal J) (hw : E.Legal J) :
    T.Travel W X (D.plus E) h := by
  unfold Tree.plus
  apply sum (J := J) <;> intro t _ <;> cases t <;> assumption



end Hilbert16.Flags.Layout.Moving
