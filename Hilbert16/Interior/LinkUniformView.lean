module

public import Hilbert16.Interior.LinkStrongComparable
public import Hilbert16.Flags.Extensible

@[expose] public section

/-! # Placing clock expansions on a larger ordered scale list -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
    {L : Layout f l n} {H : Layout g m q} (R : L.RateMap H)
    {Y X : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {bg : Fin (n+1) → Y → ℂ} {c : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
    {r : Fin (n+1)} {V : L.View bg J r} {W : H.View c K (R.index r)}
    {p : X → Y} (hp : AnalyticOnNhd ℂ p K) (hk : MapsTo p K J) {s : Fin (n+1)} (hs : s ≤ r)

def View.Clock.embed (A : V.Clock) : W.Clock where
  c := R.weights s A.c
  a := A.a ∘ p
  analytic _ hx := (A.analytic _ (hk hx)).comp (hp _ hx)
  dep _ _ h := R.weights_dep (fun j hj => A.dep j (hj.trans_le hs)) h

theorem View.Clock.embed_low (A : V.Clock) (x : Point q X) :
    (A.embed (W := W) R hp hk hs).low (R.index s) x = A.low s (R.project p x) := by
  unfold low
  change (∑ j ∈ Finset.Iio (R.index s), (R.weights s A.c j:ℂ)*x.1 j) + A.a (p x.2) = _
  rw [R.weights_sum]
  rfl

theorem View.Clock.embed_high (A : V.Clock) (t : ℝ) (x : Point q X) :
    (A.embed (W := W) R hp hk hs).high (R.index s) t x = A.high s t (R.project p x) := by
  unfold high
  rw [A.embed_low (W := W) R hp hk hs]
  rfl

def cleanBG (H : Layout g m q) (c : Fin (q+1) → X → ℂ) (i : Fin (q+1)) : X → ℂ := by
  classical
  exact if H.dep i then c i else 0

omit [NormedAddCommGroup X] [NormedSpace ℂ X] in
lemma cleanBG_dep (i : Fin (q+1)) (h : H.dep i) : cleanBG H c i = c i := by
  simp [cleanBG,h]

theorem analytic_clean {x : X} (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x) (i) :
    AnalyticAt ℂ (cleanBG H c i) x := by
  unfold cleanBG
  split
  · exact hc _ ‹_›
  exact analyticAt_const

theorem window_view {x : X} (ht : L.dep r) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {K : Set X} (hx : K ∈ 𝓝 x) : ∃ I ∈ 𝓝 x, IsOpen I ∧ I ⊆ K ∧ H.View (cleanBG H c) I (R.index r) := by
  let I := interior {x | x ∈ K ∧ ∀ i,AnalyticAt ℂ (cleanBG H c i) x}
  exact ⟨I,interior_mem_nhds.mpr (Filter.Eventually.and hx (eventually_all.mpr
    fun i => (analytic_clean hc i).eventually_analyticAt)),isOpen_interior,fun _ h => (interior_subset h).1,
    R.dep _ ht,fun i _ h => (interior_subset h).2 i⟩

end Hilbert16.Flags.Layout
