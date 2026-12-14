module

public import Hilbert16.Flags.Intrinsic.Columns

@[expose] public section

/-! One solved scalar removes the last independent parameter.
Its ambient direction and the dual functional are real. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile.Columns
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {P : Profile n ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : Columns P (E × ℝ)) (D : Tree n (ι→ℂ) (n+1))
local notation "Y" => (ι→ℂ)
local notation "U" => (E × ℝ)
local notation "ι₀" => (extendArrow (ContinuousLinearMap.inl ℝ E ℝ))
local notation "r" => (extendArrow (ContinuousLinearMap.fst ℝ E ℝ))
local notation "t" => (extendMap (E × ℝ) (ContinuousLinearMap.snd ℝ E ℝ))
local notation "v" => (incline (E × ℝ) (0,1))

private lemma split_real (w : E × ℝ) :
    incline U w=ι₀ (r (incline U w))+(t (incline U w)) • v := by
  rw [extendArrow_eq,extendArrow_eq,extendMap_eq]
  change _ = incline U (w.1,0) + w.2 • v
  rw [← map_smul,← map_add]
  simp

theorem split_complex (w : ComplexSpace U) : w=ι₀ (r w)+(t w) • v := by
  rw [← line_I U w,line]
  simp only [map_add,map_smul]
  conv_lhs => rw [split_real (project U Complex.reCLM w),split_real (project U Complex.imCLM w)]
  simp only [smul_eq_mul,add_smul,smul_add,mul_smul]
  abel

def vertical := retract (C.inc v)
def slot := (extendMap U (ContinuousLinearMap.snd ℝ E ℝ)).comp C.prj
omit [Fintype ι] in
lemma direction : lift C.vertical = C.inc v := C.real _
omit [Fintype ι] in
lemma unit : C.slot (lift C.vertical)=1 := by rw [direction,slot,ContinuousLinearMap.comp_apply,C.left,extendMap_eq];rfl

omit [Fintype ι] in
lemma extend_offset (z : Y) (hz : z ∈ (P.step (lift C.vertical) D).offsets) :
    z - C.slot z • lift C.vertical ∈ P.offsets := by
  obtain ⟨s,hs⟩ := hz
  have he := (C.ker _).mp hs
  rw [map_sub,map_smul,direction,C.left,sub_eq_zero] at he
  have : C.slot z=s := by
    rw [slot,ContinuousLinearMap.comp_apply,he,map_smul,extendMap_eq]
    simp
  rwa [this]

def step : Columns (P.step (lift C.vertical) D) E where
  inc := C.inc.comp ι₀
  prj := (r).comp C.prj
  left w := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,C.left]
    rw [← line_I E w,line]
    simp only [map_add,map_smul,extendArrow_eq]
    rfl
  ker w := by
    change (∃ c : ℂ,w-c • lift C.vertical ∈ P.offsets) ↔ r (C.prj w)=0
    simp only [C.ker,direction,map_sub,map_smul,C.left v,sub_eq_zero]
    constructor
    · rintro ⟨s,hs⟩
      rw [hs,map_smul,extendArrow_eq]
      simp
    intro h
    refine ⟨C.slot w,?_⟩
    nth_rw 1 [split_complex (C.prj w)]
    rw [h,map_zero,zero_add]
    rfl
  real w := by simp only [ContinuousLinearMap.comp_apply,extendArrow_eq,C.real]
  reality x := by
    obtain ⟨w,hw⟩ := C.reality x
    exact ⟨w.1,by rw [ContinuousLinearMap.comp_apply,hw,extendArrow_eq];rfl⟩

omit [Fintype ι] in
lemma step_center {y : ι→ℝ} {e : E} {c : ℝ} (h : C.prj (lift y) = incline U (e,c)) :
    (C.step D).prj (lift y)=incline E e := by
  rw [step,ContinuousLinearMap.comp_apply,h,extendArrow_eq]
  rfl

omit [Fintype ι] in
lemma window_factor (y : ι→ℝ) (w : ComplexSpace U) :
    C.window y w=(C.step D).window y (r w)+(t (w-C.prj (lift y))) • lift C.vertical := by
  change lift y + C.inc (w-C.prj (lift y)) = lift y + C.inc (ι₀ (r w - r (C.prj (lift y)))) + _ • _
  nth_rw 1 [split_complex (w-C.prj (lift y))]
  rw [map_add,map_smul,add_assoc,direction,map_sub r]

end Hilbert16.Flags.Layout.Profile.Columns
