module

public import Hilbert16.Flags.Variations.OrdinaryCapture
public import Hilbert16.Flags.TotallyReal

@[expose] public section

/-! A splitting of the ordinary coordinates into independent
parameters and the displacements of the solved equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  (P : Profile n ι) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Y" => (ι→ℂ)

structure Columns where
  inc : ComplexSpace E →L[ℂ] Y
  prj : Y →L[ℂ] ComplexSpace E
  left : LeftInverse prj inc
  ker : ∀ w,w ∈ P.offsets ↔ prj w=0
  real : ∀ w,lift (retract (inc (incline E w)))=inc (incline E w)
  reality : ∀ v,∃ w,prj (lift v)=incline E w

namespace Columns
def start : Columns (Profile.empty : Profile n (Fin (Module.finrank ℝ E))) E where
  inc := ContinuousLinearMap.id ℂ _
  prj := ContinuousLinearMap.id ℂ _
  left _ := rfl
  ker _ := Iff.rfl
  real _ := rfl
  reality v := ⟨(realCoords E).symm v,(congrArg lift ((realCoords E).apply_symm_apply v)).symm⟩

variable {E P} (C : Columns P E) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ)

def window (w : ComplexSpace E) := lift y + C.inc (w-C.prj (lift y))

def embed := P.ordinary L bg ∘ C.window y

omit [Fintype ι] in
lemma window_center : C.window y (C.prj (lift y)) = lift y := by simp [window]
lemma window_analytic (w : ComplexSpace E) : AnalyticAt ℂ (C.window y) w :=
  analyticAt_const.add ((C.inc.analyticAt _).comp (analyticAt_id.sub analyticAt_const))

omit [Fintype ι] in
lemma window_left : LeftInverse C.prj (C.window y) := fun w => by rw [window,map_add,C.left,add_sub_cancel]
omit [Fintype ι] in
lemma window_real (w : E) : lift (retract (C.window y (incline E w))) = C.window y (incline E w) := by
  obtain ⟨z,hz⟩ := C.reality y
  rw [window,hz,← map_sub,← C.real (w-z)]
  ext j; exact Complex.ofReal_add _ _

variable {y L bg} (h : P.OrdinaryReady (lift y))
include h
lemma center : C.embed L bg y (C.prj (lift y)) = lift y := by
  rw [embed,comp_apply,window_center,h.value]

lemma analytic : AnalyticAt ℂ (C.embed L bg y) (C.prj (lift y)) :=
  h.analytic.comp_of_eq (C.window_analytic y _) (C.window_center y)

lemma ordinary_prj : C.prj ∘ P.ordinary L bg =ᶠ[𝓝 (lift y)] C.prj := by
  filter_upwards [h.near (L:=L) (bg:=bg)] with w hw
  exact sub_eq_zero.mp ((map_sub ..).symm.trans ((C.ker _).mp hw.1))

theorem onto : C.embed L bg y ∘ C.prj =ᶠ[𝓝 (lift y)] P.ordinary L bg := by
  have ht : Tendsto (C.window y ∘ C.prj) (𝓝 (lift y)) (𝓝 (lift y)) := by
    conv_rhs => rw [← C.window_center y]
    exact (C.window_analytic y _).continuousAt.tendsto.comp (C.prj.continuous.tendsto _)
  have hu : Tendsto (P.ordinary L bg) (𝓝 (lift y)) (𝓝 (lift y)) :=
    by simpa only [h.value] using (h.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  have hv := (h.section (L:=L) (bg:=bg) (x:=(0,lift y))).1.graph
  filter_upwards [((tendsto_const_nhds (x:=0)).prodMk_nhds ht |>.prodMk_nhds hu).eventually hv,
    C.ordinary_prj (L:=L) (bg:=bg) h,h.near (L:=L) (bg:=bg)] with u he hp hw
  refine (he.mp ⟨(C.ker _).mpr ?_,hw.2⟩).symm
  change C.prj (P.ordinary L bg u - C.window y (C.prj u)) = 0
  change C.prj (P.ordinary L bg u)=_ at hp
  rw [map_sub,C.window_left,hp,sub_self]

lemma domain {O : Set (ComplexSpace E)} (ho : O ∈ 𝓝 (C.prj (lift y))) :
    P.ordinary L bg ⁻¹' (C.embed L bg y '' O) ∈ 𝓝 (lift y) := by
  filter_upwards [(C.prj.continuous.tendsto _).eventually ho,C.onto (L:=L) (bg:=bg) h] with u hu he
  exact ⟨_,hu,he⟩

end Columns
end Hilbert16.Flags.Layout.Profile
