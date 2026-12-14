module

public import Hilbert16.Transfer.Tree.Holo

@[expose] public section

/-! Interpret a single coefficient tree at the ordinary
targets of an elimination box. The set where a terminal
function is tested for zero may be a real slice. -/

noncomputable section

namespace Hilbert16.Elimination.Flagged

open Set Filter Topology Flags Layout Transfer

variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : C.box.Y → Y} {bg : Fin (C.n+1) → Y → ℂ} {J : Set C.box.Y}
  {D : Tree C.n Y (C.n+1)} {g : C.box.Scalar} {A : ℝ} {y : C.box.Y}

def coordsAt (ξ : C.box.Y → Y) (w : (ℕ × C.box.Y) × ℂ) := ξ w.1.2

def pointAt (ξ : C.box.Y → Y) (w : C.box.X × C.box.Y) : Point C.n Y :=
  (fun i => (C.weights.Z i.rev w:ℂ),ξ w.2)

structure Reading (ξ : C.box.Y → Y) (bg : Fin (C.n+1) → Y → ℂ) (J : Set C.box.Y)
    (D : Tree C.n Y (C.n+1)) (g : C.box.Scalar) : Prop where
  isOpen : IsOpen J
  conn : IsPreconnected J
  mem : C.box.b ∈ J
  analytic : AnalyticOnNhd ℝ ξ J
  background : ∀ w : ℕ × C.box.Y, w.2 ∈ J → ∀ i, C.layout.dep i → bg i (ξ w.2) = C.bg i w
  value : ∀ y ∈ J, ∀ᶠ w in C.sample y, D.root (C.pointAt ξ (C.input w)) = g (C.input w)
  tree : C.layout.Certified bg (ξ '' J) D le_rfl
  holo : ∀ᶠ A in atTop, C.layout.HoloAll A bg (ξ '' J) D.root

variable {C}

omit [IsScalarTower ℝ ℂ Y] in
lemma Reading.probe (h : C.Reading ξ bg J D g) (hy : y ∈ J) (d : ℕ) :
    ∃ (A B : ℝ) (T : C.layout.Moving (C.sample y) A B 2 2) (K : Set Y),
      C.layout.FitsAll A bg (ξ '' J) D le_rfl ∧ C.layout.HoloAll A bg (ξ '' J) D.root ∧
      T.Inputs bg (ξ '' J) K (C.coordsAt ξ) ∧ Tendsto (C.coordsAt ξ) (T.points 0 (T.zone 0)) (𝓝 (ξ y)) ∧
      (∀ᶠ w in C.sample y, T.eval (C.coordsAt ξ) D.root (w,0) = g (C.input w)) ∧
      (∀ᶠ w in C.sample y, T.stage d w ≤ 0) ∧
      ∀ᶠ w in C.sample y, ∀ i, (T.D w).scale i 0 = C.weights.Z i.rev (C.input w) := by
  obtain ⟨M,hM⟩ := C.layout.exists_fixed
  obtain ⟨A,hA,hf,hh⟩ := ((eventually_ge_atTop M).and (h.tree.fits.and h.holo)).exists
  let B := 10*(d:ℝ)+1
  obtain ⟨T,_,hs,he,hc⟩ := C.ordinary_tests (B := B) hM hA (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩ y d le_rfl
  obtain ⟨W,hW,hW',hj⟩ := exists_compact_subset h.isOpen hy
  obtain ⟨P,hP⟩ := C.ordinary_holo y B
  let K := ξ '' W
  have ht : Tendsto (fun w : (ℕ × C.box.Y) × ℂ => w.1.2) (T.points 0 (T.zone 0)) (𝓝 y) :=
    tendsto_snd.comp (T.anchor _ _)
  have hz := ht.eventually (mem_interior_iff_mem_nhds.mp hW')
  refine ⟨A,B,T,K,hf,hh,?_,(h.analytic _ hy).continuousAt.tendsto.comp ht,?_,Eventually.of_forall hs,hc⟩
  · refine ⟨image_mono hj,⟨hW.image_of_continuousOn (h.analytic.continuousOn.mono hj),
      hz.mono (fun _ hw => mem_image_of_mem _ hw),Eventually.of_forall fun w => (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ξ w.1.2) w.2)⟩,?_,P,?_⟩
    · filter_upwards [hz,(T.anchor _ _).eventually he] with w hw he i hi
      rw [he.2]
      exact h.background _ (hj hw) _ hi
    filter_upwards [he,hP] with w he hP
    rw [he.2]
    exact hP.on_smaller (by linarith)
  filter_upwards [hc,h.value y hy] with w hc hv
  unfold Moving.eval
  rw [← hv]
  congr 1
  refine Prod.ext (funext fun i => ?_) rfl
  exact ((T.D w).scale_ray _ ((T.back d w).le.trans (hs w))).trans (congrArg Complex.ofReal (hc i))

end Hilbert16.Elimination.Flagged

