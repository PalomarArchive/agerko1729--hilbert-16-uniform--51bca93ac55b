module

public import Hilbert16.Interior.ClockBin

@[expose] public section

/-!
# Prepared units with vanishing nonconstant time profiles (§12.8)

The chosen clock is compatible throughout open parameter
fibres. An active profile is replaced by one vanishing
relative displacement and ordinary parameter coordinates.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α ι : Type} [Fintype ι] {U : Generic α}

structure Scheme (C : Clock U) (f : ι → ScalarAt α) where
  J : Type
  [count : Fintype J]
  input : J → Term α
  point : J → ℂ
  converges : ∀ j, Tendsto (C.value (input j)) U.line (𝓝 (point j))
  output : ι → Term α
  shape : (J → ℂ) → ι → ℂ
  analytic : AnalyticAt ℝ shape point
  margin : ∀ i, shape point i ≠ 0
  formula : ∀ᶠ z in U.base, ∀ i, f i z = C.value (output i) z * shape (fun j => C.value (input j) z) i

attribute [instance] Scheme.count

namespace Scheme
variable {C : Clock U} {f : ι → ScalarAt α} (S : Scheme C f)

def vanishes := ∀ j, (S.input j).weight ≠ 0 → S.point j = 0

theorem raw (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ Nonempty (Scheme C f) := by
  obtain ⟨A,hA⟩ := Controlled.compatible h old zero_lt_one
  let C : Clock U := ⟨A.center,A.direction,hA.mono fun _ h => h.1.1⟩
  let v : Line α → A.chart.index → ℂ := fun z j => C.value (A.chart.input j) z
  have hx : closedBall A.chart.center A.chart.radius ∈ U.line.map v := by
    change ∀ᶠ z in U.line, v z ∈ _
    exact (hA.filter_mono U.line_le).mono fun _ h =>
      ball_subset_closedBall (ball_subset_ball (half_le_self A.chart.pos.le) h.1.2)
  obtain ⟨p,hp,hv⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' _ hx
  refine ⟨C,hA.mono (fun _ h => h.2.1),⟨⟨A.chart.index,A.chart.input,p,
    tendsto_pi_nhds.mp (show Tendsto v U.line (𝓝 p) from hv),A.chart.lead,A.chart.shape,
    A.chart.analytic _ hp,?_,hA.mono fun _ h i => (h.2.2 i).symm⟩⟩⟩
  intro i hi
  have h := A.chart.margin _ hp i
  simp [hi] at h

include S in
theorem rebase (b : Bin C) : ∃ T : Scheme b.clock f, (∀ i, (T.output i).weight = 0) ∧ T.vanishes := by
  let K := Option S.J
  let q : K → ℂ := fun i => i.elim 0 S.point
  let t : K → Term α := fun i => i.elim b.variableAt (fun j => b.freeze (S.input j))
  let restore := fun (w : K → ℂ) i => w (some i) * Bin.factor (S.input i).weight (w none)
  let shape := fun (w : K → ℂ) i => Bin.factor (S.output i).weight (w none) * S.shape (restore w) i
  have h₀ : restore q = S.point := by ext; simp [restore,q]
  have h₁ : shape q = S.shape S.point := by ext; simp [shape,h₀,q]
  have hp (i : K) : AnalyticAt ℝ (fun w : K → ℂ => w i) q :=
    (ContinuousLinearMap.proj i : (K → ℂ) →L[ℝ] ℂ).analyticAt _
  have hq (r : ℚ) : AnalyticAt ℝ (fun w : K → ℂ => Bin.factor r (w none)) q :=
    (Bin.analytic_factor r).comp_of_eq (hp none) rfl
  have h₂ : AnalyticAt ℝ restore q := AnalyticAt.pi fun i => (hp (some i)).mul (hq _)
  have h₃ := S.analytic.comp_of_eq h₂ h₀
  have h₄ : AnalyticAt ℝ shape q := AnalyticAt.pi fun i => (hq _).mul (analyticAt_pi_iff.mp h₃ i)
  have ht (i) : Tendsto (b.clock.value (t i)) U.line (𝓝 (q i)) := by
    cases i with
    | none => exact b.variable_limit
    | some i => exact b.freeze_limit (S.converges i)
  have he : ∀ᶠ z in U.base, ∀ i, f i z =
      b.clock.value (b.freeze (S.output i)) z * shape (fun j => b.clock.value (t j) z) i := by
    have hi := eventually_all.mpr fun i => b.recover (S.input i)
    have ho := eventually_all.mpr fun i => b.recover (S.output i)
    filter_upwards [S.formula,hi,ho] with z he hi ho i
    have hr : (fun j => C.value (S.input j) z) = restore (fun j => b.clock.value (t j) z) := funext hi
    rw [he i,hr,ho i,mul_assoc]
    rfl
  let T : Scheme b.clock f :=
    ⟨K,t,q,ht,fun i => b.freeze (S.output i),shape,h₄,by rw [h₁]; exact S.margin,he⟩
  refine ⟨T,fun _ => rfl,?_⟩
  rintro (_|i) h
  · rfl
  exact (h rfl).elim

theorem prepare (h : ∀ i, Controlled U (f i)) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ ∃ T : Scheme C f, T.vanishes := by
  obtain ⟨C,hc,⟨S⟩⟩ := raw h old
  by_cases he : S.vanishes
  · exact ⟨C,hc,S,he⟩
  unfold vanishes at he
  push Not at he
  obtain ⟨j,hj,hp⟩ := he
  obtain ⟨b⟩ := C.bin hj hp (S.converges j)
  obtain ⟨T,_,ht⟩ := S.rebase b
  exact ⟨b.clock,(b.nearer.and hc).mono (fun _ h => h.1.trans h.2),T,ht⟩

end Scheme
end Hilbert16.Interior.Scene
