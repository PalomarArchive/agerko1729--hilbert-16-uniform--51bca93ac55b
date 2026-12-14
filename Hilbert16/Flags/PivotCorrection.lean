module

public import Hilbert16.Flags.IncomingProbe

@[expose] public section

/-! Exact analytic branches with prescribed independent
ordinary data through the nearest real solution. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℝ} {F : Point n (ι → ℂ) → ℂ}
  {φ : β → ℂ → ι → ℂ} {c : ℝ}

def translate (φ : β → ℂ → ι → ℂ) (w : ι → ℝ) (s : β → ℝ) (x : β) :=
  prolong (φ x) (lift w) (fun _ => (s x:ℂ))

theorem Data.moved (ha : P.Data φ) (w : ι → ℝ) (s : β → ℝ) (ht : Tendsto s m (𝓝 0)) :
    (P.moved w s ht).Data (translate φ w s) := by
  refine ⟨ha.analytic.mono (fun _ h => h.add analyticAt_const),?_,?_,?_⟩
  · filter_upwards [ha.real] with x hr
    filter_upwards [hr] with u hu
    unfold translate prolong
    rw [← hu,← lift_move,retract_lift]
  · filter_upwards [ha.center] with x hc
    change φ x (P.u x)+(s x:ℂ) • lift w = _
    rw [hc,← lift_move];rfl
  intro j hj
  refine (ha.negligible j hj).congr' ?_
  filter_upwards [ha.analytic] with x ha
  change _ = iteratedDeriv j (prolong (φ x) (lift w) (fun _ => (s x:ℂ))) (P.u x:ℂ)
  rw [prolong_jet ha analyticAt_const,iteratedDeriv_const,ite_eq_right hj.ne',zero_smul,add_zero]

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
include hg hs hp hi

theorem Data.branch (ha : P.Data φ) :
    ∃ g,(P.solved hg hs hp).Corrects bg w F (translate φ w (P.move bg w F)) g := by
  let Q := P.solved hg hs hp
  have hr := Q.arrives hg hs hp hi
  have hv := P.solved_eq hg hs hp hr
  have hr' : Q.Data (translate φ w (P.move bg w F)) := ha.moved _ _ (P.real_solve hg hs hp).1
  exact hr'.correct hg hs hp hv hr

end Hilbert16.Flags.Layout.ArcCenters

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar} {A : B.Axis} {u : A.rest.Scalar}
  (ht : G.AdmitsAnchors) (hs : D.M.TestTerm bg (incline B.Y B.b) F)
  (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hr : A.RootGraph f u)
include h ht hs he hr

theorem Linked.branch {β : Type} {m : Filter β} {b : ℝ}
    {P : D.M.ArcCenters m b (realCoords B.Y B.b)} {φ : β → ℂ → ComplexSpace B.Y} (ha : P.Data φ) :
    ∃ c : ℝ,∃ hp : D.M.PivotProfile (realCoords B.Y B.b) bg (incline B.Y A.dir) F c,
      ∃ g,(P.solved h.analytic h.symmetric hp).Corrects bg (realCoords B.Y A.dir) F
        (ArcCenters.translate φ (realCoords B.Y A.dir) (P.move bg (realCoords B.Y A.dir) F)) g := by
  obtain ⟨c,hc⟩ := h.complex_pivot hs he hr
  exact ⟨c,hc,ha.branch h.analytic h.symmetric hc (h.incoming ht he)⟩

end Hilbert16.Insertion.StateGraph


