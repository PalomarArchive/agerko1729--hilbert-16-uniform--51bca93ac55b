module

public import Hilbert16.Interior.LinkActionSlice

@[expose] public section

/-! # A normalized one-rate annular law on every short relative span -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} {m n : ℕ} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    (f : KernelArg (Q × Amplitudes m) n → ℝ)

def localH (x : Phase (Ordinary Q m) n) :=
  let y := x.1.1.2.2
  rateH y x.1.2 * f ((x.1.1.1,scale S true (weights S true) x.1.1.2.1 y x.1.2),
    scale E true β x.2.1 y x.1.2,x.2.2)

def cutH (x : Wide Q m n) (u d : ℝ) (i : Fin n) := fastH E β x (u+d*start (E.endAt i)) i

theorem shifted (x : Wide Q m n) (u d : ℝ) :
    cutH E β x u d = transmit E true β ((four E).cut x.1.2.1 (length x.1.2.2) u d) (Y x) u d := by
  funext i
  simp only [cutH,fastH,transmit,values,Profile.cut]
  have h (e : Bool) : u+d*start e = if e then u else u+d := by cases e <;> simp [start]
  rw [h]
  rfl

theorem quick_cut (x : Wide Q m n) {u d t : ℝ} (hy : Region (Y x))
    (hu : u ∈ Time) (hd : 0 ≤ d) (hv : u+d ∈ Time) (ht : t ∈ Time) :
    scale E true β ((four E).val (cutH E β x u d) (d*length x.1.2.2) t) (cut (Y x) u d) t =
      fastH E β x (u+d*t) := by
  rw [shifted]
  let L := length x.1.2.2
  let b := (four E).cut x.1.2.1 L u d
  have he : (four E).val (transmit E true β b (Y x) u d) (d*L) t =
      transmit E true β ((four E).val b (d*L) t) (Y x) u d := by
    funext i
    simp only [Profile.val,transmit,values]
    ring
  rw [he,show (four E).val b (d*L) t = _ from (four E).val_cut x.1.2.1 L u d t]
  exact restrict_profiles E true β _ hy hu hd hv ht

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (p : Q)

abbrev LawH := Passage (space Q m) (four E) (localH S E β f) (p,0,0)

theorem listed_four (h : Bridge.listed E) : Bridge.listed (four E) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ⟨4*a,by simp [four,ha]⟩

theorem lawH (h : Bridge.listed E) (hf : AnalyticAt ℝ f ((p,0),0,0)) : Nonempty (LawH S E β f p) := by
  refine passage _ (listed_four E h) (fun t ht => ?_)
  let P := Phase (Ordinary Q m) n
  let x : P := (((p,0,0),t),0,0)
  have hi : AnalyticAt ℝ (fun w : P => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : P => w.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hy := analyticAt_snd.comp (analyticAt_snd.comp hi)
  have ha := analytic_scale S true (weights S true) hy neutral (analyticAt_fst.comp (analyticAt_snd.comp hi)) hs ht
  have hb := analytic_scale E true β hy neutral (analyticAt_fst.comp analyticAt_snd) hs ht
  exact (analyticH hy neutral hs ht).mul
    (hf.comp_of_eq (((analyticAt_fst.comp hi).prod ha).prod (hb.prod (analyticAt_snd.comp analyticAt_snd)))
      (by simp [x,scale_zero]))

end Hilbert16.Interior.Links.Action
