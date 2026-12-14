module

public import Hilbert16.Interior.LocusGraph
public import Hilbert16.Interior.RankIncrease
public import Hilbert16.Geometry

@[expose] public section

/-! # Planar images of regular analytic loci with empty interior -/

noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open GlobalGraph TangentDirections

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : X → Y} {s : Set X} {u : X → Plane} {i : Bool} {V : Plane → Plane}

theorem eq_of_axes {a b : Plane} (i : Bool) (h : axis i a = axis i b)
    (h' : axis (!i) a = axis (!i) b) : a = b := by
  cases i
  · exact Prod.ext h' h
  exact Prod.ext h h'

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem one_kernel {A : X →L[ℝ] Y} {D : X →L[ℝ] Plane}
    (h : Surjective (A.prod ((axis i).comp D))) (hi : ¬ Surjective (A.prod D))
    {v : X} (hv : A v = 0) (hw : axis i (D v) = 0) : D v = 0 := by
  apply eq_of_axes i (by simpa using hw)
  rw [map_zero]
  by_contra hn
  apply hi
  have H := prod_surjective h (u := v) (b := (axis (!i)).comp D) (Prod.ext hv hw) hn
  rintro ⟨y,t⟩
  obtain ⟨w,h⟩ := H ((y,axis i t),axis (!i) t)
  exact ⟨w,Prod.ext (congrArg (fun z => z.1.1) h)
    (eq_of_axes i (congrArg (fun z => z.1.2) h) (congrArg Prod.snd h))⟩

def Active (F : X → Y) (u : X → Plane) (i : Bool) (x : X) :=
  ∃ v, fderiv ℝ F x v = 0 ∧ axis i (fderiv ℝ u x v) ≠ 0

def Crossing (F : X → Y) (u : X → Plane) (V : Plane → Plane) (x : X) :=
  ∃ v, fderiv ℝ F x v = 0 ∧ det (V (u x)) (fderiv ℝ u x v) ≠ 0

def LowRank (F : X → Y) (u : X → Plane) (x : X) :=
  ¬ Surjective ((fderiv ℝ F x).prod (fderiv ℝ u x))

theorem lowRank_at_edge (h : Locus F s) (hu : AnalyticOnNhd ℝ u s) {x : X} (hx : x ∈ s)
    (he : u x ∉ interior (u '' s)) : LowRank F u x := by
  intro h'
  obtain ⟨g,_,_,he'⟩ := h.lift hx (hu x hx) h'
  exact he (mem_interior_iff_mem_nhds.mpr (he'.mono fun t h => ⟨g t,h⟩))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem projects_of_lowRank (h : Locus F s) (hu : AnalyticOnNhd ℝ u s)
    (hi : ∀ x ∈ s, Active F u i x) (he : ∀ x ∈ s, LowRank F u x) :
    Projects F s ((axis i) ∘ u) u := by
  have hd (x) (hx : x ∈ s) : fderiv ℝ ((axis i) ∘ u) x = (axis i).comp (fderiv ℝ u x) :=
    ((axis i).hasFDerivAt.comp x (hu x hx).differentiableAt.hasFDerivAt).fderiv
  have hr (x) (hx : x ∈ s) : Surjective ((fderiv ℝ F x).prod ((axis i).comp (fderiv ℝ u x))) := by
    obtain ⟨v,hv,hw⟩ := hi x hx
    exact prod_surjective (h.regular _ hx) hv hw
  refine ⟨h,fun x hx => ((axis i).analyticAt _).comp (hu x hx),hu,
    fun x hx => by rw [hd x hx]; exact hr x hx,?_⟩
  intro x hx v hv hw
  rw [hd x hx] at hw
  exact one_kernel (hr x hx) (he x hx) hv hw

theorem det_smul_right (a b : Plane) (r : ℝ) : det a (r • b) = r * det a b := by
  change a.1*(r*b.2)-a.2*(r*b.1) = r*(a.1*b.2-a.2*b.1)
  ring

theorem crossing_graph {t : X → ℝ} {g : ℝ → Plane} (h : Projects F s t u)
    (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s) :
    Crossing F u V x ↔ det (V (g (t x))) (deriv g (t x)) ≠ 0 := by
  rw [← he x hx]
  constructor
  · rintro ⟨v,hv,hd⟩ hz
    rw [h.factors_derivative he hx hv,det_smul_right,hz,mul_zero] at hd
    exact hd rfl
  intro hd
  obtain ⟨v,hv,_,hu⟩ := h.tangent he hx
  exact ⟨v,hv,hu.symm ▸ hd⟩

def Kind (V : Plane → Plane) (U : Set Plane) :=
  U.Subsingleton ∨ (∀ x ∈ U, V x = 0) ∨ TransversePiece V U ∨ TangentPiece V U

def UniformTest (s : Set X) (f : X → Prop) := (∀ x ∈ s, f x) ∨ (∀ x ∈ s, ¬ f x)

theorem image_kind (h : Locus F s) (hu : AnalyticOnNhd ℝ u s) (he : ∀ x ∈ s, LowRank F u x)
    (ha : ∀ i, UniformTest s (Active F u i)) (hz : UniformTest s (fun x => V (u x) = 0))
    (hc : UniformTest s (Crossing F u V)) : Kind V (u '' s) := by
  rcases hz with hz|hz
  · exact Or.inr (Or.inl (by rintro _ ⟨x,hx,rfl⟩; exact hz x hx))
  by_cases hi : ∃ i, ∀ x ∈ s, Active F u i x
  swap
  · left
    apply h.constant hu
    intro x hx v hv
    have hk (i) : axis i (fderiv ℝ u x v) = 0 := by
      by_contra hd
      exact ((ha i).resolve_left (fun h => hi ⟨i,h⟩)) x hx ⟨v,hv,hd⟩
    exact Prod.ext (hk true) (hk false)
  obtain ⟨i,hi⟩ := hi
  have hh := projects_of_lowRank h hu hi he
  obtain ⟨S,hS,hs⟩ := hh.graph
  have he : u '' s = S.f '' S.I := by
    rw [hS,image_image]
    exact image_congr hs
  have hd : ∀ x ∈ S.I, HasDerivAt S.f (deriv S.f x) x := fun x hx => (S.analytic x hx).differentiableAt.hasDerivAt
  have hdn : ContinuousOn (deriv S.f) S.I := fun x hx => (S.analytic x hx).deriv.continuousAt.continuousWithinAt
  right
  right
  rcases hc with hc|hc
  · refine Or.inl ⟨S.I,S.f,deriv S.f,he,S.intv,hd,hdn,?_⟩
    rw [hS]
    rintro _ ⟨x,hx,rfl⟩
    exact (crossing_graph hh hs hx).mp (hc x hx)
  refine Or.inr ⟨S.I,S.f,deriv S.f,he,S.op,S.intv,hd,hdn,?_⟩
  rw [hS]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨(hs x hx) ▸ hz x hx,not_ne_iff.mp fun h' => hc x hx ((crossing_graph hh hs hx).mpr h')⟩

end Hilbert16.Geometry
