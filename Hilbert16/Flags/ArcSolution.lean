module

public import Hilbert16.Flags.PivotArcs

@[expose] public section

/-! The jets of the exact real root provide the
compatibility conditions on all finite-order trials. -/

noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters.RootArc
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {w : ι → ℂ} {F : Point n (ι → ℂ) → ℂ} {c : ℂ}
  (R : P.RootArc bg w F) (v : β → ℝ) (t : β → ι → ℂ)

def request (d : ℕ) (x : β) : Gaussian.Request ι d :=
  { P.sample R.jets d x with place := Flags.point (P.u x) (v x),target := t x }

def target (d : ℕ) : L.TargetFamily m B (Y := ι → ℂ) :=
  L.requestFamily bg y (R.request v t d) P.far (by simpa only [request,point_re] using P.lower)

lemma jet (x : β) (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    iteratedDeriv k ((R.request v t d x).path y 1 0) (P.u x:ℂ) = lift (R.jets k x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Gaussian.Request.complexJet]
  have hh := (R.request v t d x).jet y 1 one_ne_zero ⟨j,hd⟩
  rw [show (R.request v t d x).place.re = P.u x from point_re _ _] at hh
  exact hh

variable {v t} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp

theorem recedes {C : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.request v t d x).close C) :
    Gaussian.Request.Receding (R.request v t d) y C m := by
  refine ⟨P.near,tendsto_pi_nhds.mpr (fun j => (R.limits hg hs hp _ (by omega)).2),?_,ht⟩
  simpa only [request,point_im] using hv

theorem vanishes : (R.target v t d).Vanishes (R.request v t d) y bg F (d+1) := by
  have hv : ∀ᶠ x in m,∀ j : Fin d,iteratedDeriv (j.val+1) (R.path x) (P.u x:ℂ) = lift (R.jets (j.val+1) x) :=
    eventually_all.mpr fun j => R.deriv _ (by omega)
  filter_upwards [P.regular hg hs hp,R.regular,R.value,R.equation,hv] with x hr ha he hK hv j hj
  let Q := R.request v t d x
  let S := Q.path y 1 0
  have hq : Q.place.re = P.u x := point_re _ _
  change iteratedDeriv j (L.onPath bg F (P.a x) S) (Q.place.re:ℂ) = 0
  rw [hq]
  have ha' : S (P.u x:ℂ) = R.path x (P.u x:ℂ) := by
    rw [he,← hq]
    exact Q.first _ _
  have hi (k : ℕ) (hk : k ≤ d) : iteratedDeriv k S (P.u x:ℂ) = iteratedDeriv k (R.path x) (P.u x:ℂ) := by
    cases k with
    | zero => simpa using ha'
    | succ k => exact (R.jet _ _ _ _ (by omega) hk).trans (hv ⟨k,hk⟩).symm
  have hk : iteratedDeriv j (L.onPath bg F (P.a x) (R.path x)) (P.u x:ℂ) = 0 := by
    rw [hK.iteratedDeriv_eq];simp
  rw [← hk]
  by_cases hj' : j=0
  · simp only [hj',iteratedDeriv_zero,onPath,ha']
  have hc : AnalyticAt ℂ (P.field bg F x) ((P.u x:ℂ),R.path x (P.u x:ℂ)) := by rw [he];exact hr.1
  have ht := arc_contact (Q.analytic y 1 0 _) ha hc (Nat.pos_of_ne_zero hj') (fun k hk => hi _ (by omega))
  rw [hi j (by omega),sub_self,Prod.mk_zero_zero,map_zero,sub_eq_zero] at ht
  exact ht

omit hp in
theorem buffered (hp : L.PivotProfile y bg w F c) (hd : 0 < d) {C ε : ℝ} (hv : Tendsto v m (𝓝 0)) (ht : ∀ᶠ x in m,(R.request v t (d+2) x).close C)
    (he : 0 < ε) (hc : ∀ᶠ x in m,Flags.point (P.u x) (v x) ∈
      L.targetCore (P.a x) ((R.target v t (d+2)).background x) B (Fin.last n) (1+ε)) :
    ∃ s,(R.target v t (d+2)).Solves y bg w F s (d+3) := by
  have hr := R.recedes hg hs hp hv ht
  have hq : (R.target v t (d+2)).TargetJets bg (R.request v t (d+2)) := request_jets P.far _ hg hr (by omega)
  exact TargetFamily.solve_buffered hg hs hp hd hq hr he hc (R.vanishes hg hs hp)

end Hilbert16.Flags.Layout.ArcCenters.RootArc
