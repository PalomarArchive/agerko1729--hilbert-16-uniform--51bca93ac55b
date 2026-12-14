module

public import Hilbert16.Insertion.CoreRoot
public import Hilbert16.Insertion.ShiftRoot

@[expose] public section

/-! Bounded mixed derivatives in derivative-pivot coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Core
open Flags Elimination
variable {V P E F : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l : Filter V} {f : V → E}

theorem const (x : E) : Core l (fun _ => x) :=
  of_rates (Eventually.of_forall fun _ => analyticAt_const) (fun _ _ _ hu _ => JetRate.const hu x)

theorem clm (L : V →L[ℝ] E) {x : E} (ht : Tendsto L l (𝓝 x)) : Core l L :=
  of_rates (Eventually.of_forall fun _ => L.analyticAt _) (fun _ hp _ hu _ =>
    JetRate.clm hu L (Implicit.Rate.bounded hu ((ht.mono_left hp).norm.eventually (eventually_le_nhds (lt_add_one _)))))

theorem pre [CompleteSpace E] [CompleteSpace F] (L : V →L[ℝ] E) {p : Filter E} {g : E → F}
    (hg : Core p g) (ht : Tendsto L l p) : Core l (g ∘ L) := by
  simpa only [add_zero] using hg.along L (const (l := l) 0) (by simpa only [add_zero] using ht)

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [CompleteSpace F]
  {p : Filter P} {K : P × E → E} {x : E}

theorem coordinate (C : Coordinate p K x) (hk : Core (p ×ˢ 𝓝 x) K) :
    Core (p ×ˢ 𝓝 0) C.box.root := by
  let r := (p ×ˢ 𝓝 (0:E)) ×ˢ 𝓝 x
  let π := ContinuousLinearMap.fst ℝ (P × E) E
  let a := ((ContinuousLinearMap.fst ℝ P E).comp π).prod (ContinuousLinearMap.snd ℝ (P × E) E)
  let b := (ContinuousLinearMap.snd ℝ P E).comp π
  have ha : Tendsto a r (p ×ˢ 𝓝 x) := (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have hb : Tendsto b r (𝓝 0) := tendsto_snd.comp tendsto_fst
  have h : Core r (Elimination.target K) := by
    have hh := (hk.pre a ha).add ((clm b hb).map (-ContinuousLinearMap.id ℝ E))
    change Core r (fun z => K (z.1.1,z.2) + - z.1.2) at hh
    simp only [← sub_eq_add_neg] at hh
    exact hh
  exact root C.box C.large C.limit h

theorem restore {g : P × E → F} (C : Coordinate p K x) (hk : Core (p ×ˢ 𝓝 x) K)
    (hg : Core (p ×ˢ 𝓝 x) g) : Core (p ×ˢ 𝓝 0) (g ∘ C.restore) := by
  let L := (ContinuousLinearMap.inl ℝ P E).comp (ContinuousLinearMap.fst ℝ P E)
  let J := ContinuousLinearMap.inr ℝ P E
  have he : (fun z => L z + J (C.box.root z)) = C.restore := by
    funext z; simp [L,J,Coordinate.restore]
  rw [← he]
  apply hg.along L ((coordinate C hk).map J)
  change Tendsto (fun z => L z + J (C.box.root z)) _ _
  rw [he]; exact tendsto_fst.prodMk C.limit

variable {B : Box} {A : B.Axis} {g : B.X × B.Y → F}

theorem put (h : Core B.ranges g) : Core (A.rest.ranges ×ˢ 𝓝 A.t) (g ∘ A.put) := by
  have he : (fun z => A.turn z + (0,A.origin)) = A.put := by
    funext z; exact Prod.ext (add_zero _) (add_comm _ _)
  rw [← he]
  exact h.along A.turn (const _) (by rw [he]; exact A.put_limit)

theorem realize {f : B.Scalar} {m : ℕ} (C : A.Contacts f m)
    (hk : Core B.ranges (pivot C)) (hg : Core B.ranges g) :
    Core (A.rest.ranges ×ˢ 𝓝 0) (g ∘ Insertion.realize C) := by
  have ht := hk.put (A := A)
  rw [pivot,A.jets] at ht
  exact restore C.chart ht hg.put

end Hilbert16.Insertion.Core
